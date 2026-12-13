import OMAStatements.S_mo_155125
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
We work with graphs throughout, so the domain of the square enters both
self-adjointness assertions explicitly. Orthogonal projection in the Hilbert
direct sum yields surjectivity of I + (T - rI)² for every real scalar r.
-/

open OMA.S_mo_155125 RCLike LinearPMap WithLp
open scoped ComplexConjugate

namespace QuadraticPerturbation

variable {𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

private def negSq (T : E →ₗ.[𝕜] E) (s : ℝ) : Submodule 𝕜 (E × E) where
  carrier := {p | ∃ y z : E, (p.1, y) ∈ T.graph ∧ (y, z) ∈ T.graph ∧
    p.2 = -z - (s : 𝕜) • p.1}
  zero_mem' := ⟨0, 0, T.graph.zero_mem, T.graph.zero_mem, by simp⟩
  add_mem' := by
    rintro p q ⟨y,z,hy,hz,hp⟩ ⟨u,v,hu,hv,hq⟩
    refine ⟨y + u, z + v, T.graph.add_mem hy hu, T.graph.add_mem hz hv, ?_⟩
    rw [Prod.fst_add, Prod.snd_add, hp, hq]
    module
  smul_mem' := by
    rintro c p ⟨y,z,hy,hz,hp⟩
    refine ⟨c • y, c • z, T.graph.smul_mem c hy, T.graph.smul_mem c hz, ?_⟩
    rw [Prod.smul_fst, Prod.smul_snd, hp]
    module

private lemma exists_negSq (T : E →ₗ.[𝕜] E) (s : ℝ) :
    ∃ B : E →ₗ.[𝕜] E, ∀ x u : E, (x, u) ∈ B.graph ↔
      ∃ y z : E, (x, y) ∈ T.graph ∧ (y, z) ∈ T.graph ∧ u = -z - (s : 𝕜) • x := by
  refine ⟨(negSq T s).toLinearPMap, fun x u => ?_⟩
  have h : ∀ p ∈ negSq T s, p.1 = 0 → p.2 = 0 := by
    rintro p ⟨y,z,hy,hz,hp⟩ h0
    have hy0 := T.graph_fst_eq_zero_snd hy h0
    have hz0 := T.graph_fst_eq_zero_snd hz hy0
    simp [hp, h0, hz0]
  rw [Submodule.toLinearPMap_graph_eq _ h]
  rfl

private lemma sum_graph (A B : E →ₗ.[𝕜] E) (x w : E) :
    (x,w) ∈ (A+B).graph ↔ ∃ y z : E, (x,y) ∈ A.graph ∧ (x,z) ∈ B.graph ∧ w = y + z := by
  constructor
  · intro h
    have hx := mem_domain_of_mem_graph h
    exact ⟨A ⟨x,hx.1⟩, B ⟨x,hx.2⟩, (image_iff hx.1).mp rfl, (image_iff hx.2).mp rfl,
      (image_iff hx).mpr h⟩
  · rintro ⟨y,z,hy,hz,rfl⟩
    have ha := mem_domain_of_mem_graph hy
    have hb := mem_domain_of_mem_graph hz
    exact (image_iff (f := A + B) (x := x) ⟨ha,hb⟩).mp
      (congrArg₂ (· + ·) ((image_iff ha).mpr hy) ((image_iff hb).mpr hz))

variable [CompleteSpace E]

/-- The maximal graph identity also forces density of the domain. -/
private lemma sa_iff (A : E →ₗ.[𝕜] E) : IsSelfAdjoint A ↔
    ∀ x y : E, (x,y) ∈ A.graph ↔
      ∀ u v : E, (u,v) ∈ A.graph → inner 𝕜 v x = inner 𝕜 u y := by
  constructor
  · intro h x y
    have hgr := adjoint_graph_eq_graph_adjoint h.dense_domain
    rw [isSelfAdjoint_def.mp h] at hgr
    simpa only [← hgr, sub_eq_zero] using (Submodule.mem_adjoint_iff A.graph (x,y))
  · intro h
    have horth : A.domainᗮ = ⊥ := by
      apply le_bot_iff.mp
      intro w hw
      apply (Submodule.mem_bot 𝕜).mpr
      apply A.graph_fst_eq_zero_snd (x := 0) _ rfl
      apply (h 0 w).mpr
      intro u v huv
      rw [inner_zero_right, (A.domain.mem_orthogonal w).mp hw u (mem_domain_of_mem_graph huv)]
    have hd : Dense (A.domain : Set E) := by
      rw [dense_iff_closure_eq]
      change (A.domain.topologicalClosure : Set E) = Set.univ
      rw [← Submodule.orthogonal_orthogonal_eq_closure, horth, Submodule.bot_orthogonal_eq_top]
      rfl
    apply isSelfAdjoint_def.mpr
    apply eq_of_eq_graph
    rw [adjoint_graph_eq_graph_adjoint hd]
    ext ⟨x,y⟩
    simpa only [Submodule.mem_adjoint_iff, sub_eq_zero] using (h x y).symm

/-- A real shift with full range suffices for a symmetric graph. -/
private lemma sa_of_range (A : E →ₗ.[𝕜] E) (c : 𝕜) (hc : conj c = c)
    (hsym : ∀ x y : E, (x,y) ∈ A.graph →
      ∀ u v : E, (u,v) ∈ A.graph → inner 𝕜 v x = inner 𝕜 u y)
    (hrange : ∀ w : E, ∃ a b : E, (a,b) ∈ A.graph ∧ c • a - b = w) :
    IsSelfAdjoint A := by
  apply (sa_iff A).mpr
  intro x y
  refine ⟨hsym x y, fun hx => ?_⟩
  obtain ⟨a,b,hab,he⟩ := hrange (c • x - y)
  obtain ⟨u,v,huv,hv⟩ := hrange (x - a)
  have hz : x - a = 0 := by
    apply (inner_self_eq_zero (𝕜 := 𝕜)).mp
    calc
      inner 𝕜 (x-a) (x-a) = inner 𝕜 (c • u - v) (x-a) := by rw [hv]
      _ = inner 𝕜 u (c • x - y) - inner 𝕜 u (c • a - b) := by
        simp only [inner_sub_left, inner_smul_left, hc, inner_sub_right, inner_smul_right,
          hx u v huv, hsym a b hab u v huv]
      _ = 0 := by rw [he, sub_self]
  have hxa := sub_eq_zero.mp hz
  subst a
  have hby := sub_right_inj.mp he
  rwa [← hby]

/-- Project (w,0) onto the graph of T - rI. If (a,b) is its projection,
then b = (T - rI)a and (T - rI)b = w - a. -/
private lemma project (T : E →ₗ.[𝕜] E) (hT : IsSelfAdjoint T)
    (r : 𝕜) (hr : conj r = r) (w : E) :
    ∃ a b : E, (a, b + r • a) ∈ T.graph ∧ (b, w - a + r • b) ∈ T.graph := by
  let L : WithLp 2 (E × E) →ₗ[𝕜] (E × E) :=
    { toFun := fun p => ((ofLp p).1, (ofLp p).2 + r • (ofLp p).1)
      map_add' := by
        intro x y
        refine Prod.ext rfl ?_
        change (ofLp x).2 + (ofLp y).2 + r • ((ofLp x).1 + (ofLp y).1) =
          ((ofLp x).2 + r • (ofLp x).1) + ((ofLp y).2 + r • (ofLp y).1)
        module
      map_smul' := by
        intro c x
        refine Prod.ext rfl ?_
        change c • (ofLp x).2 + r • (c • (ofLp x).1) = c • ((ofLp x).2 + r • (ofLp x).1)
        module }
  let K := T.graph.comap L
  have hcont : Continuous L := by
    have hp := prod_continuous_ofLp 2 E E
    exact hp.fst.prodMk (hp.snd.add (continuous_const.smul hp.fst))
  have hclosed : IsClosed (K : Set (WithLp 2 (E × E))) :=
    (show IsClosed (T.graph : Set (E × E)) from hT.isClosed).preimage hcont
  let _ : CompleteSpace K := hclosed.completeSpace_coe
  obtain ⟨z,hz,hort⟩ := Submodule.HasOrthogonalProjection.exists_orthogonal
    (K := K) (toLp 2 (w,0))
  let a := (ofLp z).1
  let b := (ofLp z).2
  refine ⟨a, b, hz, ((sa_iff T).mp hT b _).mpr ?_⟩
  intro u v huv
  have hm : toLp 2 (u, v - r • u) ∈ K := by
    change (u, v - r • u + r • u) ∈ T.graph
    rwa [sub_add_cancel]
  have hi := (K.mem_orthogonal _).mp hort _ hm
  change inner 𝕜 u (w-a) + inner 𝕜 (v-r • u) (0-b) = 0 at hi
  rw [zero_sub, inner_neg_right, inner_sub_left, inner_smul_left, hr] at hi
  rw [inner_add_right, inner_smul_right]
  linear_combination -hi

/-- Complete the square at a real scalar r. -/
private lemma sa_quad (T A : E →ₗ.[𝕜] E) (hT : IsSelfAdjoint T)
    (r : 𝕜) (hr : conj r = r) (s : ℝ)
    (hgraph : ∀ x q : E, (x,q) ∈ A.graph ↔ ∃ y z : E,
      (x,y) ∈ T.graph ∧ (y,z) ∈ T.graph ∧ q = (r+r) • y - z - (s : 𝕜) • x) :
    IsSelfAdjoint A := by
  apply sa_of_range A (1+r^2-(s : 𝕜)) (by simp [hr])
  · intro x q hx u p hu
    obtain ⟨y,z,hxy,hyz,rfl⟩ := (hgraph x q).mp hx
    obtain ⟨v,w,huv,hvw,rfl⟩ := (hgraph u p).mp hu
    have ht := (sa_iff T).mp hT
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      _root_.map_add, hr, conj_ofReal, (ht x y).mp hxy _ _ huv, (ht x y).mp hxy _ _ hvw,
      (ht y z).mp hyz _ _ huv]
  · intro w
    obtain ⟨a,b,hab,hb⟩ := project T hT r hr w
    have h2 : (b+r • a, (w-a+r • b) + r • (b+r • a)) ∈ T.graph :=
      T.graph.add_mem hb (T.graph.smul_mem r hab)
    refine ⟨a, _, (hgraph _ _).mpr ⟨_, _, hab, h2, rfl⟩, ?_⟩
    module

private lemma form_identity (T : E →ₗ.[𝕜] E) (hT : IsSelfAdjoint T)
    (s : ℝ) (x y z : E) (hxy : (x,y) ∈ T.graph) (hyz : (y,z) ∈ T.graph) :
    re (inner 𝕜 x (-z - (s : 𝕜) • x)) = -‖y‖^2 - s * ‖x‖^2 := by
  have hy := ((sa_iff T).mp hT y z).mp hyz x y hxy
  rw [inner_sub_right, inner_neg_right, inner_smul_right, ← hy,
    _root_.map_sub, _root_.map_neg, re_ofReal_mul, inner_self_eq_norm_sq, inner_self_eq_norm_sq]

private lemma nonpos (T B : E →ₗ.[𝕜] E) (hT : IsSelfAdjoint T)
    (s : ℝ) (hs : 0 ≤ s)
    (hb : ∀ x u : E, (x,u) ∈ B.graph ↔
      ∃ y z : E, (x,y) ∈ T.graph ∧ (y,z) ∈ T.graph ∧ u = -z - (s : 𝕜) • x) :
    NonpositiveForm B := by
  intro x
  have hx : ((x : E), B x) ∈ B.graph := (image_iff x.property).mp rfl
  obtain ⟨y,z,hxy,hyz,h⟩ := (hb _ _).mp hx
  rw [h, form_identity T hT s _ _ _ hxy hyz]
  exact sub_nonpos.mpr ((neg_nonpos.mpr (sq_nonneg _)).trans (mul_nonneg hs (sq_nonneg _)))

omit [CompleteSpace E] in
private lemma nonpos_sum (T B : E →ₗ.[𝕜] E) (hT : NonpositiveForm T)
    (hB : NonpositiveForm B) : NonpositiveForm (T+B) := by
  intro x
  rw [LinearPMap.add_apply, inner_add_right, _root_.map_add]
  exact add_nonpos (hT ⟨x,x.property.1⟩) (hB ⟨x,x.property.2⟩)

/-- The graph inequality for a relative bound controls ‖Tx‖ quadratically. -/
private lemma estimate (a b x y : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x)
    (h : y^2 ≤ x * (a*x+b*y)) : y ≤ (a+b+1)*x := by
  by_contra! hlarge
  have hyx : x ≤ y := by nlinarith [mul_nonneg (add_nonneg ha hb) hx]
  have hy0 : 0 < y := lt_of_le_of_lt (by positivity) hlarge
  have hlt : (a+b)*x < y := by linarith
  have : y^2 < y^2 := calc
    y^2 ≤ x * (a*x+b*y) := h
    _ ≤ x * (a*y+b*y) := mul_le_mul_of_nonneg_left
      (add_le_add_left (mul_le_mul_of_nonneg_left hyx ha) _) hx
    _ = ((a+b)*x)*y := by ring
    _ < y*y := mul_lt_mul_of_pos_right hlt hy0
    _ = y^2 := by ring
  exact lt_irrefl _ this

private lemma relative_iff (T B : E →ₗ.[𝕜] E) (hT : IsSelfAdjoint T)
    (s : ℝ) (hs : 0 ≤ s)
    (hb : ∀ x u : E, (x,u) ∈ B.graph ↔
      ∃ y z : E, (x,y) ∈ T.graph ∧ (y,z) ∈ T.graph ∧ u = -z - (s : 𝕜) • x) :
    RelativelyBounded B T ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x : T.domain, ‖T x‖ ≤ C * ‖(x : E)‖ := by
  constructor
  · rintro ⟨hdom,a,b,ha,hb0,hbound⟩
    refine ⟨a+b+1, by positivity, fun x => ?_⟩
    have hxy : ((x : E), T x) ∈ T.graph := (image_iff x.property).mp rfl
    obtain ⟨u,hu⟩ := mem_domain_iff.mp (hdom x.property)
    have hn := hbound _ _ _ hxy hu
    obtain ⟨y,z,hxy',hyz,rfl⟩ := (hb _ _).mp hu
    have he := T.mem_graph_snd_inj hxy' hxy rfl
    subst y
    apply estimate a b _ _ ha hb0 (norm_nonneg _)
    calc
      ‖T x‖^2 ≤ re (-inner 𝕜 (x : E) (-z - (s : 𝕜) • (x : E))) := by
        rw [_root_.map_neg, form_identity T hT s _ _ _ hxy hyz]
        linarith [mul_nonneg hs (sq_nonneg ‖(x : E)‖)]
      _ ≤ ‖-inner 𝕜 (x : E) (-z - (s : 𝕜) • (x : E))‖ := re_le_norm _
      _ ≤ ‖(x : E)‖ * ‖-z - (s : 𝕜) • (x : E)‖ := by
        rw [norm_neg]
        exact norm_inner_le_norm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hn (norm_nonneg _)
  · rintro ⟨C,hC,hbound⟩
    have hall (x : E) : x ∈ T.domain := by
      have hc : Continuous fun y : T.domain => T y := (T.toFun.mkContinuous C hbound).continuous
      have hx := (T.mem_adjoint_domain_iff x).mpr
        (show Continuous (fun y : T.domain => inner 𝕜 x (T y)) from continuous_const.inner hc)
      rwa [isSelfAdjoint_def.mp hT] at hx
    constructor
    · intro x hx
      obtain ⟨y,hy⟩ := mem_domain_iff.mp hx
      obtain ⟨z,hz⟩ := mem_domain_iff.mp (hall y)
      exact mem_domain_iff.mpr ⟨_, (hb _ _).mpr ⟨y,z,hy,hz,rfl⟩⟩
    · refine ⟨s,C,hs,hC,?_⟩
      intro x y u hxy hu
      obtain ⟨y',z,hxy',hyz,rfl⟩ := (hb _ _).mp hu
      have he := T.mem_graph_snd_inj hxy' hxy rfl
      subst y'
      have hz : ‖z‖ ≤ C * ‖y‖ := by
        rw [(image_iff (hall y)).mpr hyz]
        exact hbound ⟨y,hall y⟩
      calc
        ‖-z - (s : 𝕜) • x‖ ≤ ‖-z‖ + ‖(s : 𝕜) • x‖ := norm_sub_le _ _
        _ = s * ‖x‖ + ‖z‖ := by
          rw [norm_neg, norm_smul, norm_ofReal, abs_of_nonneg hs, add_comm]
        _ ≤ _ := add_le_add_right hz _

end QuadraticPerturbation

open QuadraticPerturbation

theorem OMA.solution : type_of% @OMA.S_mo_155125.main := by
  intro 𝕜 E _ _ _ _ T hT s hs
  obtain ⟨B,hB⟩ := exists_negSq T s
  have hn := nonpos T B hT s hs hB
  refine ⟨B,hB,?_,hn,?_,fun A ha => nonpos_sum A B ha hn,relative_iff T B hT s hs hB⟩
  · apply sa_quad T B hT 0 (by simp) s
    intro x u
    simpa only [add_zero, zero_smul, zero_sub] using hB x u
  · apply sa_quad T (T+B) hT (1/2) (by simp [map_ofNat]) s
    intro x u
    rw [sum_graph]
    have hr : (1/2 : 𝕜) + 1/2 = 1 := by ring
    simp only [hr, one_smul]
    constructor
    · rintro ⟨y,v,hxy,hv,rfl⟩
      obtain ⟨y',z,hxy',hyz,rfl⟩ := (hB x v).mp hv
      have he := T.mem_graph_snd_inj hxy' hxy rfl
      subst y'
      exact ⟨y,z,hxy,hyz,by module⟩
    · rintro ⟨y,z,hxy,hyz,rfl⟩
      exact ⟨y,_,hxy,(hB _ _).mpr ⟨y,z,hxy,hyz,rfl⟩,by module⟩

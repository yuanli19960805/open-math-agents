import OMAStatements.S_mo_469838

/-!
# Two irreducible families for the capped prism

Source: https://mathoverflow.net/questions/469838

The three side faces say that the three joining lines are pairwise
coplanar. Choose two nonparallel directions. Their lines meet at a
point o. A third edge outside their plane must lie on a line through o,
by Cramer's rule. This proof includes zero-length edges. If all edge
directions are parallel, send a finite center to infinity.

Linear interpolation in the parameters of each family yields polynomial
paths. The identity principle for polynomials in one real variable gives
irreducibility. The determinant of the three direction vectors and a
concurrency test on the projection to the first two coordinates separate
the two components.
-/

namespace OMA.S_mo_469838

open Set

private lemma vol_scale (t : ℝ) (u v w : Pt) :
    vol (t • u) (t • v) (t • w) = t ^ 3 * vol u v w := by
  simp only [vol,Pi.smul_apply,smul_eq_mul]
  ring

private lemma space_contractible (V : Type) (faces : Set (Set V)) :
    ContractibleSpace (space faces) := by
  have hs (x : space faces) (t : ℝ) : t • x.val ∈ space faces := by
    intro s h a ha b hb c hc d hd
    simp only [Pi.smul_apply, ← smul_sub, vol_scale, x.property s h a ha b hb c hc d hd, mul_zero]
  have hzero : (0 : V → Pt) ∈ space faces := by
    intro s _ a _ b _ c _ d _
    simp [vol]
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨⟨0,hzero⟩,⟨{
    toFun := fun p => ⟨(1 - p.1.val) • p.2.val,hs _ _⟩
    continuous_toFun := ?_
    map_zero_left := ?_
    map_one_left := ?_
  }⟩⟩
  · apply Continuous.subtype_mk
    fun_prop
  · intro x
    apply Subtype.ext
    simp
  · intro x
    apply Subtype.ext
    simp

private lemma tetra_split : ¬ IsPreconnected tetra := by
  let f (x : Fin 4 → Pt) := vol (x 1 - x 0) (x 2 - x 0) (x 3 - x 0)
  have hf : Continuous f := by unfold f vol; fun_prop
  intro h
  rcases h.mapsTo_Ioi_or_Iio hf.continuousOn (b := (0:ℝ)) (fun _ hx => hx) with h|h
  · let x : Fin 4 → Pt := ![0,![1,0,0],![0,0,1],![0,1,0]]
    have hx : f x = -1 := by norm_num [f,x,vol,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail]
    have hp : 0 < f x := h (show f x ≠ 0 by rw [hx]; norm_num)
    norm_num [hx] at hp
  · let x : Fin 4 → Pt := ![0,![1,0,0],![0,1,0],![0,0,1]]
    have hx : f x = 1 := by norm_num [f,x,vol,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail]
    have hp : f x < 0 := h (show f x ≠ 0 by rw [hx]; norm_num)
    norm_num [hx] at hp

section Polynomials

open Polynomial

private def Uni (f : ℝ → ℝ) : Prop := ∃ p : ℝ[X], ∀ t, p.eval t = f t

private lemma Uni.const (c : ℝ) : Uni (fun _ => c) := ⟨C c,fun _ => eval_C⟩
private lemma Uni.id : Uni (fun t => t) := ⟨X,fun _ => eval_X⟩

private lemma Uni.add {f g : ℝ → ℝ} (hf : Uni f) (hg : Uni g) : Uni (fun t => f t + g t) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p+q,fun t => by rw [eval_add,hp,hq]⟩

private lemma Uni.sub {f g : ℝ → ℝ} (hf : Uni f) (hg : Uni g) : Uni (fun t => f t - g t) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p-q,fun t => by rw [eval_sub,hp,hq]⟩

private lemma Uni.mul {f g : ℝ → ℝ} (hf : Uni f) (hg : Uni g) : Uni (fun t => f t * g t) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p*q,fun t => by rw [eval_mul,hp,hq]⟩

private def PathPoly (γ : ℝ → Config) : Prop :=
  (∀ i j, Uni (fun t => (γ t).p i j)) ∧ (∀ i j, Uni (fun t => (γ t).d i j)) ∧
  (∀ j, Uni (fun t => (γ t).k j))

private lemma restrict {γ : ℝ → Config} (h : PathPoly γ)
    {f : Config → ℝ} (hf : Poly f) : Uni (fun t => f (γ t)) := by
  induction hf with
  | const a => exact Uni.const _
  | pos i j => exact h.1 _ _
  | dir i j => exact h.2.1 _ _
  | cap j => exact h.2.2 _
  | add _ _ a b => exact a.add b
  | sub _ _ a b => exact a.sub b
  | mul _ _ a b => exact a.mul b

private lemma subset_zcl (S : Set Config) : S ⊆ zcl S :=
  fun y hy _ _ hf => hf y hy

/-- A polynomial path joining every pair of family members suffices
for irreducibility of the Zariski closure. -/
private lemma paths_irred {S : Set Config} (hs : S.Nonempty)
    (h : ∀ x ∈ S, ∀ y ∈ S, ∃ γ, PathPoly γ ∧ γ 0 = x ∧ γ 1 = y ∧ ∀ t, γ t ∈ S) :
    Irred (zcl S) := by
  refine ⟨hs.mono (subset_zcl S),?_⟩
  intro f g hf hg hz
  by_cases h0 : ∀ x ∈ S, f x = 0
  · exact Or.inl (fun _ hy => hy f hf h0)
  push Not at h0
  obtain ⟨x,hx,hfx⟩ := h0
  right
  intro z hzs
  apply hzs g hg
  intro y hy
  obtain ⟨γ,hγ,hx',hy',hmem⟩ := h x hx y hy
  obtain ⟨p,hp⟩ := restrict hγ hf
  obtain ⟨q,hq⟩ := restrict hγ hg
  dsimp only at hp hq
  have hpq : p * q = 0 := by
    apply Polynomial.funext
    intro t
    rw [eval_mul,hp,hq,eval_zero]
    exact hz _ (subset_zcl _ (hmem t))
  rcases mul_eq_zero.mp hpq with e|e
  · exact (hfx (by rw [← hx',← hp,e,eval_zero])).elim
  · rw [← hy',← hq,e,eval_zero]

private lemma dense_limit {S : Set Config} {γ : ℝ → Config} (h : PathPoly γ)
    (hs : ∀ t ≠ 0, γ t ∈ S) : γ 0 ∈ zcl S := by
  intro f hf hz
  obtain ⟨p,hp⟩ := restrict h hf
  dsimp only at hp
  have he : p = 0 := p.eq_zero_of_infinite_isRoot
    (((finite_singleton (0:ℝ)).infinite_compl).mono fun t ht => by
      change p.eval t = 0
      rw [hp]
      exact hz _ (hs t ht))
  rw [← hp,he,eval_zero]

private noncomputable def mix {E : Type} [AddCommGroup E] [Module ℝ E]
    (x y : E) (t : ℝ) := x + t • (y - x)

@[simp] private lemma mix_zero {E : Type} [AddCommGroup E] [Module ℝ E]
    (x y : E) : mix x y 0 = x := by simp [mix]

@[simp] private lemma mix_one {E : Type} [AddCommGroup E] [Module ℝ E]
    (x y : E) : mix x y 1 = y := by simp [mix]

private lemma mix_real (x y : ℝ) : Uni (mix x y) :=
  (Uni.const x).add (Uni.id.mul (Uni.const (y-x)))

private lemma mix_pt (x y : Pt) (j : Fin 3) : Uni (fun t => mix x y t j) :=
  mix_real _ _

end Polynomials

private lemma cfg_ext {x y : Config} (hp : ∀ i, x.p i = y.p i)
    (hd : ∀ i, x.d i = y.d i) (hk : x.k = y.k) : x = y := by
  cases x
  cases y
  simp only [Config.mk.injEq]
  exact ⟨funext hp,funext hd,hk⟩

private lemma flat_irred (hs : flat.Nonempty) : Irred (zcl flat) := by
  apply paths_irred hs
  rintro x ⟨o,u,v,a,b,c,d,hx⟩ y ⟨o',u',v',a',b',c',d',hy⟩
  let γ (t : ℝ) : Config :=
    ⟨fun i => mix o o' t + mix (a i) (a' i) t • mix u u' t +
        mix (b i) (b' i) t • mix v v' t,
      fun i => mix (c i) (c' i) t • mix u u' t + mix (d i) (d' i) t • mix v v' t,
      mix x.k y.k t⟩
  refine ⟨γ,?_,?_,?_,?_⟩
  · refine ⟨fun i j => ?_,fun i j => ?_,mix_pt x.k y.k⟩
    · exact ((mix_pt o o' j).add ((mix_real (a i) (a' i)).mul (mix_pt u u' j))).add
        ((mix_real (b i) (b' i)).mul (mix_pt v v' j))
    · exact ((mix_real (c i) (c' i)).mul (mix_pt u u' j)).add
        ((mix_real (d i) (d' i)).mul (mix_pt v v' j))
  · apply cfg_ext
    · intro i
      simpa only [γ,mix_zero] using (hx i).1.symm
    · intro i
      simpa only [γ,mix_zero] using (hx i).2.symm
    · exact mix_zero _ _
  · apply cfg_ext
    · intro i
      simpa only [γ,mix_one] using (hy i).1.symm
    · intro i
      simpa only [γ,mix_one] using (hy i).2.symm
    · exact mix_one _ _
  · intro t
    exact ⟨mix o o' t,mix u u' t,mix v v' t,fun i => mix (a i) (a' i) t,
      fun i => mix (b i) (b' i) t,fun i => mix (c i) (c' i) t,
      fun i => mix (d i) (d' i) t,fun _ => ⟨rfl,rfl⟩⟩

private lemma pencil_irred (hs : pencil.Nonempty) : Irred (zcl pencil) := by
  apply paths_irred hs
  rintro x ⟨o,v,a,b,hx⟩ y ⟨o',v',a',b',hy⟩
  let γ (t : ℝ) : Config :=
    ⟨fun i => mix o o' t + mix (a i) (a' i) t • mix (v i) (v' i) t,
      fun i => mix (b i) (b' i) t • mix (v i) (v' i) t,
      mix x.k y.k t⟩
  refine ⟨γ,?_,?_,?_,?_⟩
  · refine ⟨fun i j => ?_,fun i j => ?_,mix_pt x.k y.k⟩
    · exact (mix_pt o o' j).add ((mix_real (a i) (a' i)).mul (mix_pt (v i) (v' i) j))
    · exact (mix_real (b i) (b' i)).mul (mix_pt (v i) (v' i) j)
  · apply cfg_ext
    · intro i
      simpa only [γ,mix_zero] using (hx i).1.symm
    · intro i
      simpa only [γ,mix_zero] using (hx i).2.symm
    · exact mix_zero _ _
  · apply cfg_ext
    · intro i
      simpa only [γ,mix_one] using (hy i).1.symm
    · intro i
      simpa only [γ,mix_one] using (hy i).2.symm
    · exact mix_one _ _
  · intro t
    exact ⟨mix o o' t,fun i => mix (v i) (v' i) t,
      fun i => mix (a i) (a' i) t,fun i => mix (b i) (b' i) t,fun _ => ⟨rfl,rfl⟩⟩

/-- Send a finite center to infinity to recover parallel joining edges. -/
private lemma parallel_pencil (x : Config) (u : Pt) (a : Fin 3 → ℝ)
    (h : ∀ i, x.d i = a i • u) : x ∈ zcl pencil := by
  let γ (t : ℝ) : Config :=
    ⟨x.p,fun i => a i • (u - t • x.p i),x.k⟩
  have hp : PathPoly γ :=
    ⟨fun _ _ => Uni.const _, fun i j => (Uni.const (a i)).mul
      ((Uni.const (u j)).sub (Uni.id.mul (Uni.const (x.p i j)))),fun _ => Uni.const _⟩
  have he : γ 0 = x :=
    cfg_ext (fun _ => rfl) (fun i => by simp [γ,h i]) rfl
  rw [← he]
  apply dense_limit hp
  intro t ht
  refine ⟨t⁻¹ • u,fun i => x.p i - t⁻¹ • u,fun _ => 1,fun i => -(a i * t),?_⟩
  intro i
  constructor
  · simp [γ]
  · funext j
    simp only [γ,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
    field_simp
    ring

private lemma swap (u v w : Pt) : vol v u w = -vol u v w := by
  unfold vol
  ring

private lemma rotate (u v w : Pt) : vol u v w = vol v w u := by
  unfold vol
  ring

/-- Coordinate expansion in a frame of three independent vectors. -/
private lemma cramer {u v w : Pt} (h : vol u v w ≠ 0) (z : Pt) :
    z = (vol v w z / vol u v w) • u + (vol w u z / vol u v w) • v +
      (vol u v z / vol u v w) • w := by
  funext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  field_simp
  fin_cases i <;> simp [vol] <;> ring

private lemma in_plane {u v w z : Pt} (h : vol u v w ≠ 0) (hz : vol u v z = 0) :
    ∃ a b : ℝ, z = a • u + b • v := by
  refine ⟨vol v w z / vol u v w,vol w u z / vol u v w,?_⟩
  simpa only [hz,zero_div,zero_smul,add_zero] using cramer h z

private lemma along_axis {u v w z : Pt} (h : vol u v w ≠ 0)
    (hu : vol u w z = 0) (hv : vol v w z = 0) : ∃ a : ℝ, z = a • w := by
  refine ⟨vol u v z / vol u v w,?_⟩
  simpa only [hv,swap u w z,hu,neg_zero,zero_div,zero_smul,zero_add] using cramer h z

private lemma frame {w : Pt} (hw : w ≠ 0) : ∃ u v, vol u v w ≠ 0 := by
  let e : Pt := ![1,0,0]
  let f : Pt := ![0,1,0]
  let g : Pt := ![0,0,1]
  by_contra! he
  apply hw
  funext i
  fin_cases i
  · simpa [e,f,g,vol,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] using he f g
  · simpa [e,f,g,vol,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] using he g e
  · simpa [e,f,g,vol,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] using he e f

private lemma rank_one (x : Config) (h : ∀ i j w, vol (x.d i) (x.d j) w = 0) :
    x ∈ zcl pencil := by
  by_cases hall : ∀ i, x.d i = 0
  · apply parallel_pencil x 0 (fun _ => 0)
    intro i
    simp [hall]
  push Not at hall
  obtain ⟨i,hi⟩ := hall
  obtain ⟨u,v,huv⟩ := frame hi
  have hdir (j : Fin 3) : ∃ a : ℝ, x.d j = a • x.d i :=
    along_axis huv ((rotate _ _ _).trans (h i j u)) ((rotate _ _ _).trans (h i j v))
  choose a ha using hdir
  exact parallel_pencil x (x.d i) a ha

private def through (o p d : Pt) : Prop :=
  ∃ v : Pt, ∃ a b : ℝ, p = o + a • v ∧ d = b • v

private lemma shift (x : Config) (hx : x ∈ prism) (i j : Fin 3) (o : Pt)
    (a : ℝ) (he : o = x.p i + a • x.d i) :
    vol (x.d i) (x.d j) (x.p j - o) = 0 := by
  rw [he]
  have eq : vol (x.d i) (x.d j) (x.p j - (x.p i + a • x.d i)) =
      vol (x.d i) (x.d j) (x.p j - x.p i) := by
    simp only [vol,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  exact eq.trans (hx i j)

/-- Given two nonparallel intersecting lines with directions u, v,
the third joining edge lies in their plane or passes through the
same center. This includes a collapsed third edge. -/
private lemma line_split (u v o p d : Pt)
    (hu : vol u d (p-o) = 0) (hv : vol v d (p-o) = 0)
    (hn : ¬ (vol u v (p-o) = 0 ∧ vol u v d = 0)) :
    through o p d := by
  by_cases hd : vol u v d = 0
  · have hp : vol u v (p-o) ≠ 0 := fun he => hn ⟨he,hd⟩
    have h₁ : vol u (p-o) d = 0 := by
      rw [rotate,swap d (p-o) u,← rotate u d (p-o),hu,neg_zero]
    have h₂ : vol v (p-o) d = 0 := by
      rw [rotate,swap d (p-o) v,← rotate v d (p-o),hv,neg_zero]
    obtain ⟨a,ha⟩ := along_axis hp h₁ h₂
    exact ⟨p-o,1,a,by simp,ha⟩
  · obtain ⟨a,ha⟩ := along_axis hd hu hv
    exact ⟨d,a,1,by rw [← ha]; simp, by simp⟩

private lemma index_cover :
    ∀ i j k l : Fin 3, i ≠ j → k ≠ i → k ≠ j → l = i ∨ l = j ∨ l = k := by
  decide

private lemma through_self (p d : Pt) (a : ℝ) : through (p + a • d) p d :=
  ⟨d,-a,1,by simp, by simp⟩

private lemma rank_many (x : Config) (hx : x ∈ prism) (i j : Fin 3) (w : Pt)
    (hw : vol (x.d i) (x.d j) w ≠ 0) : x ∈ flat ∨ x ∈ pencil := by
  have hij : i ≠ j := by
    intro he
    subst j
    apply hw
    unfold vol
    ring
  obtain ⟨a,b,he⟩ := in_plane hw (hx i j)
  let o := x.p i + a • x.d i
  have hj : o = x.p j + (-b) • x.d j := by
    funext t
    have h := congrArg (fun z : Pt => z t) he
    simp only [o,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at *
    linear_combination -h
  let F (k : Fin 3) :=
    vol (x.d i) (x.d j) (x.p k - o) = 0 ∧ vol (x.d i) (x.d j) (x.d k) = 0
  by_cases hall : ∀ k, F k
  · left
    have hp (k) := in_plane hw (hall k).1
    have hd (k) := in_plane hw (hall k).2
    choose A B hab using hp
    choose C D hcd using hd
    refine ⟨o,x.d i,x.d j,A,B,C,D,fun k => ⟨?_,hcd k⟩⟩
    rw [add_assoc,← hab k,add_sub_cancel]
  · right
    push Not at hall
    obtain ⟨k,hk⟩ := hall
    have hki : k ≠ i := by
      intro he'
      subst k
      apply hk
      simp only [F,o,vol,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      constructor <;> ring
    have hkj : k ≠ j := by
      intro he'
      subst k
      apply hk
      simp only [F,hj,vol,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      constructor <;> ring
    have all (l : Fin 3) : through o (x.p l) (x.d l) := by
      rcases index_cover i j k l hij hki hkj with rfl|rfl|rfl
      · exact through_self _ _ _
      · rw [hj]
        exact through_self _ _ _
      · exact line_split _ _ _ _ _ (shift x hx i _ o a rfl) (shift x hx j _ o (-b) hj) hk
    unfold through at all
    choose v A B hv using all
    exact ⟨o,v,A,B,hv⟩

private lemma classify (x : Config) (hx : x ∈ prism) : x ∈ zcl flat ∪ zcl pencil := by
  by_cases h : ∀ i j w, vol (x.d i) (x.d j) w = 0
  · exact Or.inr (rank_one x h)
  push Not at h
  obtain ⟨i,j,w,hw⟩ := h
  exact (rank_many x hx i j w hw).imp (subset_zcl _ ·) (subset_zcl _ ·)

private lemma vol_poly (u v w : Config → Pt) (hu : ∀ j, Poly (fun x => u x j))
    (hv : ∀ j, Poly (fun x => v x j)) (hw : ∀ j, Poly (fun x => w x j)) :
    Poly (fun x => vol (u x) (v x) (w x)) :=
  (((hu 0).mul (((hv 1).mul (hw 2)).sub ((hv 2).mul (hw 1)))).sub
    ((hu 1).mul (((hv 0).mul (hw 2)).sub ((hv 2).mul (hw 0))))).add
    ((hu 2).mul (((hv 0).mul (hw 1)).sub ((hv 1).mul (hw 0))))

private lemma side_poly (i j : Fin 3) :
    Poly (fun x => vol (x.d i) (x.d j) (x.p j - x.p i)) :=
  vol_poly _ _ _ (Poly.dir i) (Poly.dir j) (fun k => (Poly.pos j k).sub (Poly.pos i k))

private lemma flat_volume (u v : Pt) (a b c d e f : ℝ) :
    vol (a • u + b • v) (c • u + d • v) (e • u + f • v) = 0 := by
  simp only [vol,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

private lemma flat_sub : flat ⊆ prism := by
  rintro x ⟨o,u,v,a,b,c,d,h⟩ i j
  have he : x.p j - x.p i = (a j - a i) • u + (b j - b i) • v := by
    rw [(h j).1,(h i).1]
    funext k
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [(h i).2,(h j).2,he]
  exact flat_volume _ _ _ _ _ _ _ _

private lemma pencil_sub : pencil ⊆ prism := by
  rintro x ⟨o,v,a,b,h⟩ i j
  rw [(h i).2,(h j).2,(h i).1,(h j).1]
  simp only [vol,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

private lemma prism_closed {S : Set Config} (h : S ⊆ prism) : zcl S ⊆ prism :=
  fun _ hx i j => hx _ (side_poly i j) (fun _ hy => h hy i j)

private lemma decomposition : prism = zcl flat ∪ zcl pencil :=
  Subset.antisymm (fun x => classify x) (union_subset (prism_closed flat_sub)
    (prism_closed pencil_sub))

/-- A polynomial detecting nonconcurrency of the three projected
lines in the first two coordinates. -/
private noncomputable def row (x : Config) (i : Fin 3) : Pt :=
  ![x.d i 0, x.d i 1, x.p i 0 * x.d i 1 - x.p i 1 * x.d i 0]

private noncomputable def test (x : Config) := vol (row x 0) (row x 1) (row x 2)

private lemma test_poly : Poly test := by
  have hr (i j : Fin 3) : Poly (fun x => row x i j) := by
    fin_cases j
    · exact Poly.dir i 0
    · exact Poly.dir i 1
    · exact ((Poly.pos i 0).mul (Poly.dir i 1)).sub ((Poly.pos i 1).mul (Poly.dir i 0))
  exact vol_poly _ _ _ (hr 0) (hr 1) (hr 2)

private lemma test_zero : ∀ x ∈ pencil, test x = 0 := by
  rintro x ⟨o,v,a,b,h⟩
  have hr (i) : row x i 2 = o 0 * row x i 1 - o 1 * row x i 0 := by
    change x.p i 0 * x.d i 1 - x.p i 1 * x.d i 0 = o 0 * x.d i 1 - o 1 * x.d i 0
    rw [(h i).1,(h i).2]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  unfold test vol
  rw [hr,hr,hr]
  ring

private noncomputable def flat_example : Config where
  p := ![![0,0,0],![1,3,0],![4,1,0]]
  d := ![![1,0,0],![0,1,0],![1,1,0]]
  k := ![0,0,1]

private noncomputable def pencil_example : Config where
  p := ![![1,0,0],![0,1,0],![0,0,1]]
  d := ![![1,0,0],![0,1,0],![0,0,1]]
  k := ![1,1,1]

private lemma proper_flat : ∃ x ∈ flat, spanning x ∧ x ∉ zcl pencil := by
  refine ⟨flat_example,?_,?_,?_⟩
  · refine ⟨0,![1,0,0],![0,1,0],fun i => flat_example.p i 0,fun i => flat_example.p i 1,
      fun i => flat_example.d i 0,fun i => flat_example.d i 1,?_⟩
    intro i
    fin_cases i <;> constructor <;> funext j <;> fin_cases j <;>
      norm_num [flat_example, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  · norm_num [spanning,vol,flat_example,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  · intro h
    have hn := h _ test_poly test_zero
    norm_num [test,row,vol,flat_example,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] at hn

private lemma proper_pencil : ∃ x ∈ pencil, spanning x ∧ x ∉ zcl flat := by
  refine ⟨pencil_example,?_,?_,?_⟩
  · refine ⟨0,pencil_example.p,fun _ => 1,fun _ => 1,?_⟩
    intro i
    simp [pencil_example]
  · norm_num [spanning,vol,pencil_example,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  · intro h
    have hp : Poly (fun x => vol (x.d 0) (x.d 1) (x.d 2)) :=
      vol_poly _ _ _ (Poly.dir 0) (Poly.dir 1) (Poly.dir 2)
    have hz : ∀ x ∈ flat, vol (x.d 0) (x.d 1) (x.d 2) = 0 := by
      rintro x ⟨o,u,v,a,b,c,d,he⟩
      rw [(he 0).2,(he 1).2,(he 2).2]
      exact flat_volume _ _ _ _ _ _ _ _
    have hn := h _ hp hz
    norm_num [vol,pencil_example,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] at hn

private lemma one_family {T : Set Config} (h : T ⊆ prism) (hi : Irred T) :
    T ⊆ zcl flat ∨ T ⊆ zcl pencil := by
  by_cases h₁ : T ⊆ zcl flat
  · exact Or.inl h₁
  right
  by_contra h₂
  obtain ⟨x,hx,hx'⟩ := not_subset.mp h₁
  obtain ⟨y,hy,hy'⟩ := not_subset.mp h₂
  change ¬ ∀ f, Poly f → (∀ z ∈ flat, f z = 0) → f x = 0 at hx'
  change ¬ ∀ f, Poly f → (∀ z ∈ pencil, f z = 0) → f y = 0 at hy'
  push Not at hx' hy'
  obtain ⟨f,hf,hf₀,hf₁⟩ := hx'
  obtain ⟨g,hg,hg₀,hg₁⟩ := hy'
  have hprod (z) (hz : z ∈ T) : f z * g z = 0 := by
    rcases classify _ (h hz) with h|h
    · rw [h f hf hf₀,zero_mul]
    · rw [h g hg hg₀,mul_zero]
  rcases hi.2 f g hf hg hprod with h|h
  · exact hf₁ (h x hx)
  · exact hg₁ (h y hy)

private lemma components (C : Set Config) :
    Component prism C ↔ C = zcl flat ∨ C = zcl pencil := by
  obtain ⟨x,hx,_,hx'⟩ := proper_flat
  obtain ⟨y,hy,_,hy'⟩ := proper_pencil
  have hf := flat_irred ⟨x,hx⟩
  have hp := pencil_irred ⟨y,hy⟩
  have hfs := prism_closed flat_sub
  have hps := prism_closed pencil_sub
  constructor
  · rintro ⟨hC,hI,hmax⟩
    rcases one_family hC hI with h|h
    · exact Or.inl (Subset.antisymm h (hmax _ hfs hf h))
    · exact Or.inr (Subset.antisymm h (hmax _ hps hp h))
  · rintro (rfl|rfl)
    · refine ⟨hfs,hf,?_⟩
      intro T ht hi h
      exact (one_family ht hi).resolve_right fun he => hx' (he (h (subset_zcl _ hx)))
    · refine ⟨hps,hp,?_⟩
      intro T ht hi h
      exact (one_family ht hi).resolve_left fun he => hy' (he (h (subset_zcl _ hy)))

private lemma result :
    (∀ (V : Type) (faces : Set (Set V)), ContractibleSpace (space faces)) ∧
    ¬ IsPreconnected tetra ∧
    prism = zcl flat ∪ zcl pencil ∧
    (∀ C : Set Config, Component prism C ↔ C = zcl flat ∨ C = zcl pencil) ∧
    (∃ x ∈ flat, spanning x ∧ x ∉ zcl pencil) ∧
    (∃ x ∈ pencil, spanning x ∧ x ∉ zcl flat) := by
  exact ⟨space_contractible, tetra_split, decomposition, components, proper_flat, proper_pencil⟩

end OMA.S_mo_469838

theorem OMA.solution : type_of% @OMA.S_mo_469838.main :=
  OMA.S_mo_469838.result

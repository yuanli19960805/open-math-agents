import OMAStatements.S_mo_296970

namespace OMA.S_mo_296970

open Metric Filter Topology MeasureTheory
open scoped Classical

noncomputable section
variable {X : Type}

private lemma grid_root (o : X) (L : Level X) : o ∈ grid o L := by
  simp [grid]

private lemma grid_insert {o z : X} {L L' : Level X}
    (h : L'.points = z :: L.points) :
    grid o L' = insert z (grid o L) := by
  simp [grid, h, Finset.insert_comm]

private lemma zero_energy {o : X} {L : Level X} (h : valid o L) (u : X → ℝ) :
    energy o L u = 0 ↔ ∀ x ∈ grid o L, u x = u o := by
  have hw := h.2.2.2.2.2.1
  have hn : ∀ x ∈ grid o L, ∀ y ∈ grid o L, 0 ≤ L.w x y * (u x - u y)^2 := by
    intro x hx y hy
    by_cases he : x = y
    · simp [he]
    · exact mul_nonneg (hw x hx y hy he).le (sq_nonneg _)
  unfold energy
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun x hx => Finset.sum_nonneg (hn x hx))]
  constructor
  · intro he x hx
    by_cases eq : x = o
    · rw [eq]
    have hs := (Finset.sum_eq_zero_iff_of_nonneg (hn x hx)).mp (he x hx) o (grid_root o L)
    have hsq := (mul_eq_zero.mp hs).resolve_left (hw x hx o (grid_root o L) eq).ne'
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · intro he x hx
    exact Finset.sum_eq_zero fun y hy => by simp [he x hx, he y hy]

private lemma shift_density (o : X) (L : Level X) (u : X → ℝ) (b : ℝ) :
    density o L (fun x => u x + b) = density o L u := by
  simp [density, energy]

private lemma rectangle (V : Finset X) (f g : X → ℝ) :
    (∑ x ∈ V, ∑ y ∈ V, f x * g y) =
    (∑ x ∈ V, f x) * (∑ y ∈ V, g y) := by
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]

/-- Expansion of the weighted variance, with the star center still free. -/
private lemma pair_sum (V : Finset X) (k u : X → ℝ) (t : ℝ) :
    (∑ x ∈ V, ∑ y ∈ V, k x * k y * (u x - u y)^2) =
      2 * (∑ x ∈ V, k x) * (∑ x ∈ V, k x * (t - u x)^2) -
      2 * ((∑ x ∈ V, k x) * t - (∑ x ∈ V, k x * u x))^2 := by
  let A := fun x => k x * (t - u x)^2
  let B := fun x => k x * (t - u x)
  have hb : (∑ x ∈ V, B x) = (∑ x ∈ V, k x) * t - (∑ x ∈ V, k x * u x) := by
    simp only [B, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
  calc
    _ = (∑ x ∈ V, ∑ y ∈ V, A x * k y) +
        (∑ x ∈ V, ∑ y ∈ V, k x * A y) -
        2 * (∑ x ∈ V, ∑ y ∈ V, B x * B y) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      unfold A B
      ring
    _ = _ := by
      rw [rectangle, rectangle, rectangle, hb]
      unfold A
      ring

/-- For each old pair subtract the effective conductance contributed by the star. -/
private def newWeight (w : X → X → ℝ) (z : X) (k : X → ℝ) (a s : ℝ) (x y : X) : ℝ :=
  if x = y then 0 else
  if x = z then a * k y else
  if y = z then a * k x else
  w x y - a * k x * k y / s

private def enlarge (o : X) (L : Level X) (z : X) (k : X → ℝ) (a : ℝ) : Level X :=
  let s := ∑ x ∈ grid o L, k x
  ⟨z :: L.points, newWeight L.w z k a s,
    L.c / Real.sqrt (Real.pi / (a * s / 2))⟩

private lemma new_symm {w : X → X → ℝ} (hw : ∀ x y, w x y = w y x)
    (z : X) (k : X → ℝ) (a s : ℝ) (x y : X) :
    newWeight w z k a s x y = newWeight w z k a s y x := by
  by_cases hxy : x = y
  · rw [hxy]
  by_cases hx : x = z
  · subst x
    simp [newWeight, hxy, Ne.symm hxy]
  by_cases hy : y = z
  · subst y
    simp [newWeight, hx, Ne.symm hx]
  simp only [newWeight, if_neg hxy, if_neg (Ne.symm hxy), if_neg hx, if_neg hy, hw x y]
  ring

private lemma star_energy (o : X) (L : Level X) (z : X) (hz : z ∉ grid o L)
    (k : X → ℝ) (a : ℝ) (hs : 0 < ∑ x ∈ grid o L, k x) (u : X → ℝ) (t : ℝ) :
    energy o (enlarge o L z k a) (Function.update u z t) =
      energy o L u + 2 * a * (∑ x ∈ grid o L, k x) *
        (t - (∑ x ∈ grid o L, k x * u x) / (∑ x ∈ grid o L, k x))^2 := by
  let V := grid o L
  let s := ∑ x ∈ V, k x
  let P := ∑ x ∈ V, k x * (t - u x)^2
  let D := ∑ x ∈ V, ∑ y ∈ V, k x * k y * (u x - u y)^2
  let v := Function.update u z t
  let F := fun x y => newWeight L.w z k a s x y * (v x - v y)^2
  have hne : ∀ x ∈ V, x ≠ z := fun x hx h => hz (h ▸ hx)
  have hrow : (∑ y ∈ V, F z y) = a * P := by
    unfold P
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y hy
    simp [F, v, newWeight, Ne.symm (hne y hy), hne y hy, mul_assoc]
  have hcol : (∑ x ∈ V, F x z) = a * P := by
    unfold P
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    simp [F, v, newWeight, hne x hx]
    ring
  have hold : (∑ x ∈ V, ∑ y ∈ V, F x y) = energy o L u - a / s * D := by
    unfold energy D V
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    apply Finset.sum_congr rfl
    intro y hy
    by_cases hxy : x = y
    · subst y
      simp [F]
    simp [F, v, newWeight, hxy, hne x hx, hne y hy]
    ring
  have hg : grid o (enlarge o L z k a) = insert z V := grid_insert rfl
  have hs' : s ≠ 0 := hs.ne'
  calc
    _ = (F z z + ∑ y ∈ V, F z y) +
        ((∑ x ∈ V, F x z) + ∑ x ∈ V, ∑ y ∈ V, F x y) := by
      unfold energy
      rw [hg]
      change (∑ x ∈ insert z V, ∑ y ∈ insert z V, F x y) = _
      simp only [Finset.sum_insert (show z ∉ V from hz), Finset.sum_add_distrib]
    _ = _ := by
      have hzero : F z z = 0 := by simp [F]
      rw [hzero, hrow, hcol, hold]
      unfold D
      rw [pair_sum V k u t]
      change 0 + a * P + (a * P + (energy o L u -
        a / s * (2 * s * P - 2 * (s * t - ∑ x ∈ V, k x * u x)^2))) =
        energy o L u + 2 * a * s * (t - (∑ x ∈ V, k x * u x) / s)^2
      field_simp
      ring

/-- The Schur complement identity makes the conditional density a translated
one-dimensional Gaussian with precision a times the sum of the kernel weights. -/
private lemma new_marginal (o : X) (L : Level X) (z : X) (hz : z ∉ grid o L)
    (k : X → ℝ) {a : ℝ} (ha : 0 < a) (hs : 0 < ∑ x ∈ grid o L, k x)
    (u : X → ℝ) :
    (∫ t : ℝ, density o (enlarge o L z k a) (Function.update u z t)) = density o L u := by
  let b := a * (∑ x ∈ grid o L, k x) / 2
  let m := (∑ x ∈ grid o L, k x * u x) / (∑ x ∈ grid o L, k x)
  let Z := Real.sqrt (Real.pi / b)
  have hb : 0 < b := by unfold b; positivity
  have hZ : 0 < Z := Real.sqrt_pos.mpr (div_pos Real.pi_pos hb)
  have hg : (∫ t : ℝ, Real.exp (-b * (t-m)^2)) = Z :=
    (integral_sub_right_eq_self (μ := volume) (fun t : ℝ => Real.exp (-b * t^2)) m).trans
      (integral_gaussian b)
  have hf : ∀ t : ℝ, density o (enlarge o L z k a) (Function.update u z t) =
      (density o L u / Z) * Real.exp (-b * (t-m)^2) := by
    intro t
    unfold density
    rw [star_energy o L z hz k a hs]
    change L.c / Z * Real.exp _ = _
    rw [show -(energy o L u + 2 * a * (∑ x ∈ grid o L, k x) * (t-m)^2) / 4 =
        -energy o L u / 4 + -b * (t-m)^2 by unfold b; ring, Real.exp_add]
    ring
  simp_rw [hf]
  rw [integral_const_mul, hg, div_mul_cancel₀ _ hZ.ne']

/-- There is enough room to subtract all the Schur terms at once, since
there are just finitely many old edges and each conductance is positive. -/
private lemma choose_size {o : X} {L : Level X} (h : valid o L) (k : X → ℝ)
    (hk : ∀ x, 0 < k x) {s : ℝ} (hs : 0 < s) :
    ∃ a : ℝ, 0 < a ∧ ∀ x ∈ grid o L, ∀ y ∈ grid o L, x ≠ y →
      0 < L.w x y - a * k x * k y / s := by
  let E := ((grid o L) ×ˢ (grid o L)).filter fun e => e.1 ≠ e.2
  let f := fun e : X × X => L.w e.1 e.2 * s / (k e.1 * k e.2)
  have hpos : ∀ e ∈ E, 0 < f e := by
    intro e he
    obtain ⟨hmem, hne⟩ := Finset.mem_filter.mp he
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hmem
    exact div_pos (mul_pos (h.2.2.2.2.2.1 _ hx _ hy hne) hs) (mul_pos (hk _) (hk _))
  have lower : ∃ a : ℝ, 0 < a ∧ ∀ e ∈ E, a < f e := by
    by_cases he : E.Nonempty
    · obtain ⟨e, hem, hmin⟩ := E.exists_min_image f he
      have hp := hpos e hem
      exact ⟨f e / 2, half_pos hp, fun d hd => (half_lt_self hp).trans_le (hmin d hd)⟩
    · exact ⟨1, one_pos, fun e he' => (he ⟨e, he'⟩).elim⟩
  obtain ⟨a, ha, ha'⟩ := lower
  refine ⟨a, ha, ?_⟩
  intro x hx y hy hne
  have ht : a < L.w x y * s / (k x * k y) :=
    ha' (x,y) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hne⟩)
  rw [sub_pos, div_lt_iff₀ hs, mul_assoc]
  exact (lt_div_iff₀ (mul_pos (hk x) (hk y))).mp ht

private lemma valid_enlarge {o : X} {L : Level X} (h : valid o L) {z : X}
    (hz : z ∉ grid o L) (k : X → ℝ) (hk : ∀ x, 0 < k x)
    (hs : 0 < ∑ x ∈ grid o L, k x) {a : ℝ} (ha : 0 < a)
    (ha' : ∀ x ∈ grid o L, ∀ y ∈ grid o L, x ≠ y →
      0 < L.w x y - a * k x * k y / (∑ x ∈ grid o L, k x)) :
    valid o (enlarge o L z k a) := by
  have hne : ∀ x ∈ grid o L, x ≠ z := fun x hx e => hz (e ▸ hx)
  have hn : z ∉ L.points := fun hh => hz (by simp [grid, hh])
  have ho := hne o (grid_root o L)
  obtain ⟨hnodup, hor, hc, hsymm, _, _, hmass⟩ := h
  refine ⟨List.nodup_cons.mpr ⟨hn, hnodup⟩, ?_, ?_, new_symm hsymm z k a _,
    ?_, ?_, ?_⟩
  · change o ∉ z :: L.points
    simp [ho, hor]
  · exact div_pos hc (Real.sqrt_pos.mpr (div_pos Real.pi_pos
      (div_pos (mul_pos ha hs) (by norm_num))))
  · intro x
    simp [enlarge, newWeight]
  · rw [grid_insert (L := L) (z := z) rfl]
    intro x hx y hy hxy
    rcases Finset.mem_insert.mp hx with rfl | hx
    · simpa [enlarge, newWeight, hxy] using mul_pos ha (hk y)
    rcases Finset.mem_insert.mp hy with rfl | hy
    · simpa [enlarge, newWeight, hxy] using mul_pos ha (hk x)
    simpa [enlarge, newWeight, hxy, hne x hx, hne y hy] using ha' x hx y hy hxy
  · change mass (z :: L.points) _ = 1
    rw [mass, funext (new_marginal o L z hz k ha hs), hmass]

variable [MetricSpace X]

private lemma one_step [CompactSpace X] (o : X) (L : Level X) (h : valid o L) :
    ∃ z : X, ∃ L' : Level X, valid o L' ∧ refines o L L' z := by
  obtain ⟨z, _, hmax⟩ := isCompact_univ.exists_isMaxOn
    (show (Set.univ : Set X).Nonempty from ⟨o, Set.mem_univ o⟩) (continuous_infDist_pt (grid o L : Set X)).continuousOn
  have hmax' : ∀ x, radius o L x ≤ radius o L z := fun _ => hmax (Set.mem_univ _)
  by_cases hz : z ∈ grid o L
  · exact ⟨z, L, h, hmax', by rw [if_pos hz]⟩
  have hr : 0 < radius o L z :=
    ((grid o L).finite_toSet.isClosed.notMem_iff_infDist_pos
       ⟨o, grid_root o L⟩).mp hz
  let k := kernel (radius o L z) z
  have hk : ∀ x, 0 < k x := fun _ => Real.exp_pos _
  have hs : 0 < ∑ x ∈ grid o L, k x :=
    Finset.sum_pos (fun x _ => hk x) ⟨o, grid_root o L⟩
  obtain ⟨a, ha, ha'⟩ := choose_size h k hk hs
  refine ⟨z, enlarge o L z k a, valid_enlarge h hz k hk hs ha ha', hmax', ?_⟩
  rw [if_neg hz]
  refine ⟨hr, rfl, ⟨a, ha, ?_, ?_⟩, new_marginal o L z hz k ha hs⟩
  · intro x hx
    have hxz : z ≠ x := fun he => hz (he.symm ▸ hx)
    simp [enlarge, newWeight, hxz, k]
  · intro x hx y hy hxy
    have hne : ∀ x ∈ grid o L, x ≠ z := fun x hx he => hz (he ▸ hx)
    simp [enlarge, newWeight, hxy, hne x hx, hne y hy, k]

private lemma step_grid {o z : X} {L L' : Level X} (h : refines o L L' z) :
    grid o L' = insert z (grid o L) := by
  obtain ⟨_, h⟩ := h
  by_cases hz : z ∈ grid o L
  · rw [if_pos hz] at h
    rw [h, Finset.insert_eq_of_mem hz]
  · rw [if_neg hz] at h
    exact grid_insert h.2.1

private lemma nested {o : X} {L : ℕ → Level X} {z : ℕ → X}
    (h : ∀ n, refines o (L n) (L (n+1)) (z n)) :
    Monotone (fun n => grid o (L n)) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [step_grid (h n)]
  exact Finset.subset_insert _ _

private lemma shrinking {o : X} {L : ℕ → Level X} {z : ℕ → X}
    (h : ∀ n, refines o (L n) (L (n+1)) (z n)) :
    Antitone (fun n => radius o (L n) (z n)) := by
  intro m n hmn
  have hsub : (grid o (L m) : Set X) ⊆ grid o (L n) := nested h hmn
  exact (infDist_le_infDist_of_subset hsub ⟨o, grid_root o (L m)⟩).trans
    ((h m).1 (z n))

private lemma separated {o : X} {L : ℕ → Level X} {z : ℕ → X}
    (h0 : (L 0).points = []) (h : ∀ n, refines o (L n) (L (n+1)) (z n)) :
    ∀ n, ∀ x ∈ grid o (L n), ∀ y ∈ grid o (L n), x ≠ y →
      radius o (L n) (z n) ≤ dist x y := by
  intro n
  induction n with
  | zero => simp [grid, h0]
  | succ n ih =>
    rw [step_grid (h n)]
    intro x hx y hy hxy
    apply (shrinking h (Nat.le_succ n)).trans
    rcases Finset.mem_insert.mp hx with he | hx <;>
      rcases Finset.mem_insert.mp hy with hf | hy
    · exact (hxy (he.trans hf.symm)).elim
    · rw [he]
      exact infDist_le_dist_of_mem hy
    · rw [hf, dist_comm]
      exact infDist_le_dist_of_mem hx
    · exact ih x hx y hy hxy

variable [CompactSpace X]

/-- Consecutive points of a convergent subsequence are close. Each earlier
point belongs to the grid when the later point is selected. -/
private lemma mesh_limit {o : X} {L : ℕ → Level X} {z : ℕ → X}
    (h : ∀ n, refines o (L n) (L (n+1)) (z n)) :
    Tendsto (fun n => radius o (L n) (z n)) atTop (𝓝 0) := by
  obtain ⟨p, φ, hφ, hp⟩ := CompactSpace.tendsto_subseq z
  have hd : Tendsto (fun i => dist (z (φ (i+1))) (z (φ i))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, dist_self] using
      (hp.comp (tendsto_add_atTop_nat 1)).dist hp
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨i, hi⟩ := (hd.eventually (gt_mem_nhds hε)).exists
  have hi' : dist (z (φ (i+1))) (z (φ i)) < ε := hi
  have hm : z (φ i) ∈ grid o (L (φ (i+1))) := by
    have hlt : φ i + 1 ≤ φ (i+1) := hφ (Nat.lt_succ_self i)
    apply (show grid o (L (φ i + 1)) ⊆ grid o (L (φ (i+1))) from nested h hlt)
    rw [step_grid (h (φ i))]
    exact Finset.mem_insert_self _ _
  filter_upwards [eventually_ge_atTop (φ (i+1))] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (show 0 ≤ radius o (L n) (z n) from infDist_nonneg)]
  exact ((shrinking h hn).trans (infDist_le_dist_of_mem hm)).trans_lt hi'

private lemma assemble (o : X) :
    ∃ (L : ℕ → Level X) (z : ℕ → X),
      (L 0).points = [] ∧ (∀ n, valid o (L n)) ∧
      (∀ n, refines o (L n) (L (n+1)) (z n)) := by
  let B : Level X := ⟨[], fun _ _ => 0, 1⟩
  have hb : valid o B := by
    simp [valid, B, mass, density, energy, grid]
  let S := {L : Level X // valid o L}
  have step : ∀ s : S, ∃ z : X, ∃ s' : S, refines o s.val s'.val z := by
    intro s
    obtain ⟨z, L, hL, hz⟩ := one_step o s.val s.property
    exact ⟨z, ⟨L, hL⟩, hz⟩
  choose z f hf using step
  let state : ℕ → S := Nat.rec ⟨B, hb⟩ (fun _ s => f s)
  exact ⟨fun n => (state n).val, fun n => z (state n), rfl,
    fun n => (state n).property, fun n => hf (state n)⟩
end
end OMA.S_mo_296970
open OMA.S_mo_296970
theorem OMA.solution : type_of% @OMA.S_mo_296970.main := by
  intro X _ _ o
  obtain ⟨L, z, h0, h, hs⟩ := assemble o
  exact ⟨L, z, h0, h, hs, nested hs, mesh_limit hs, separated h0 hs,
    fun n => zero_energy (h n), fun n => shift_density o (L n)⟩

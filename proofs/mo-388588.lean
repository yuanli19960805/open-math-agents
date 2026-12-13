import OMAStatements.S_mo_388588
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.MetricSpace.HausdorffAlexandroff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity.Basic

/-!
In a radial direction (x,y,z) the surface of the pyramid has equation
max (abs x) (abs y) + z = 1. Both changes of radius are uniformly
bounded away from zero. This gives control of spacing even at the pole.
-/

open OMA.S_mo_388588

namespace HemisphereCurve
noncomputable section

def height (u : Square) : ℝ := 1 - max |u.1.val| |u.2.val|
def radius (u : Square) : ℝ :=
  Real.sqrt (u.1.val ^ 2 + u.2.val ^ 2 + height u ^ 2)

lemma abs_axis (x : Axis) : |x.val| ≤ 1 := abs_le.mpr x.property

lemma height_nonneg (u : Square) : 0 ≤ height u :=
  sub_nonneg.mpr (max_le (abs_axis _) (abs_axis _))

lemma height_le (u : Square) : |height u| ≤ 1 := by
  rw [abs_of_nonneg (height_nonneg u)]
  exact sub_le_self _ ((abs_nonneg _).trans (le_max_left _ _))

lemma radius_sq (u : Square) :
    radius u ^ 2 = u.1.val ^ 2 + u.2.val ^ 2 + height u ^ 2 :=
  Real.sq_sqrt (by positivity)

lemma radius_lower (u : Square) : 1 / 2 ≤ radius u := by
  have hr : 0 ≤ radius u := Real.sqrt_nonneg _
  have ha : |u.1.val| ≤ radius u := by
    apply le_of_sq_le_sq _ hr
    rw [sq_abs, radius_sq]
    linarith [sq_nonneg u.2.val, sq_nonneg (height u)]
  have hb : |u.2.val| ≤ radius u := by
    apply le_of_sq_le_sq _ hr
    rw [sq_abs, radius_sq]
    linarith [sq_nonneg u.1.val, sq_nonneg (height u)]
  have hc : height u ≤ radius u := by
    apply le_of_sq_le_sq _ hr
    rw [radius_sq]
    linarith [sq_nonneg u.1.val, sq_nonneg u.2.val]
  unfold height at hc
  linarith [max_le ha hb]

lemma radius_pos (u : Square) : 0 < radius u := by linarith [radius_lower u]

def forward (u : Square) : Hemisphere :=
  ⟨project u, by
    change (u.1.val / radius u) ^ 2 + (u.2.val / radius u) ^ 2 +
      (height u / radius u) ^ 2 = 1 ∧ 0 ≤ height u / radius u
    constructor
    · rw [div_pow, div_pow, div_pow, ← add_div, ← add_div, ← radius_sq]
      exact div_self (pow_ne_zero _ (radius_pos u).ne')
    · exact div_nonneg (height_nonneg u) (radius_pos u).le⟩

def scale (p : Hemisphere) : ℝ := max |p.val.1| |p.val.2.1| + p.val.2.2

lemma scale_bounds (p : Hemisphere) :
    |p.val.1| ≤ scale p ∧ |p.val.2.1| ≤ scale p ∧ p.val.2.2 ≤ scale p := by
  have h := le_add_of_nonneg_right (a := max |p.val.1| |p.val.2.1|) p.property.2
  exact ⟨(le_max_left _ _).trans h, (le_max_right _ _).trans h,
    le_add_of_nonneg_left ((abs_nonneg _).trans (le_max_left _ _))⟩

lemma scale_lower (p : Hemisphere) : 1 / 2 ≤ scale p := by
  obtain ⟨hx, hy, hz⟩ := scale_bounds p
  have hn := (abs_nonneg _).trans hx
  have hx' := (sq_le_sq₀ (abs_nonneg _) hn).mpr hx
  have hy' := (sq_le_sq₀ (abs_nonneg _) hn).mpr hy
  rw [sq_abs] at hx' hy'
  have hz' := (sq_le_sq₀ p.property.2 hn).mpr hz
  apply le_of_sq_le_sq _ hn
  linarith [p.property.1]

lemma scale_pos (p : Hemisphere) : 0 < scale p := by linarith [scale_lower p]

lemma axis_div {r x : ℝ} (hr : 0 < r) (hx : |x| ≤ r) : x / r ∈ Set.Icc (-1 : ℝ) 1 := by
  apply abs_le.mp
  rw [abs_div, abs_of_pos hr]
  exact (div_le_iff₀ hr).mpr (by simpa)

def backward (p : Hemisphere) : Square :=
  (⟨p.val.1 / scale p, axis_div (scale_pos p) (scale_bounds p).1⟩,
   ⟨p.val.2.1 / scale p, axis_div (scale_pos p) (scale_bounds p).2.1⟩)

lemma scale_forward (u : Square) : scale (forward u) = 1 / radius u := by
  change max |u.1.val / radius u| |u.2.val / radius u| + height u / radius u = _
  rw [abs_div, abs_div, abs_of_pos (radius_pos u), max_div_div_right (radius_pos u).le,
    ← add_div, height, add_sub_cancel]

lemma backward_forward (u : Square) : backward (forward u) = u := by
  have hr := (radius_pos u).ne'
  apply Prod.ext <;> apply Subtype.ext
  · change u.1.val / radius u / scale (forward u) = u.1.val
    rw [scale_forward]
    field_simp
  · change u.2.val / radius u / scale (forward u) = u.2.val
    rw [scale_forward]
    field_simp

lemma height_backward (p : Hemisphere) : height (backward p) = p.val.2.2 / scale p := by
  change 1 - max |p.val.1 / scale p| |p.val.2.1 / scale p| = _
  rw [abs_div, abs_div, abs_of_pos (scale_pos p), max_div_div_right (scale_pos p).le]
  apply sub_eq_iff_eq_add.mpr
  rw [← add_div, add_comm, show max |p.val.1| |p.val.2.1| + p.val.2.2 = scale p from rfl,
    div_self (scale_pos p).ne']

lemma radius_backward (p : Hemisphere) : radius (backward p) = 1 / scale p := by
  have h : radius (backward p) ^ 2 = (1 / scale p) ^ 2 := by
    rw [radius_sq, height_backward]
    change (p.val.1 / scale p) ^ 2 + (p.val.2.1 / scale p) ^ 2 +
      (p.val.2.2 / scale p) ^ 2 = _
    rw [div_pow, div_pow, div_pow, ← add_div, ← add_div, p.property.1, div_pow, one_pow]
  have hp := one_div_pos.mpr (scale_pos p)
  exact le_antisymm (le_of_sq_le_sq h.le hp.le)
    (le_of_sq_le_sq h.ge (radius_pos _).le)

lemma forward_backward (p : Hemisphere) : forward (backward p) = p := by
  have hs := (scale_pos p).ne'
  apply Subtype.ext
  change (p.val.1 / scale p / radius (backward p),
    p.val.2.1 / scale p / radius (backward p), height (backward p) / radius (backward p)) = p.val
  rw [radius_backward, height_backward]
  apply Prod.ext
  · change p.val.1 / scale p / (1 / scale p) = p.val.1
    field_simp
  · apply Prod.ext
    · change p.val.2.1 / scale p / (1 / scale p) = p.val.2.1
      field_simp
    · change p.val.2.2 / scale p / (1 / scale p) = p.val.2.2
      field_simp

lemma square_dist (u v : Square) :
    dist u v = max |u.1.val - v.1.val| |u.2.val - v.2.val| := by
  rw [Prod.dist_eq, Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]

lemma hemi_dist (p q : Hemisphere) :
    dist p q = max |p.val.1 - q.val.1|
      (max |p.val.2.1 - q.val.2.1| |p.val.2.2 - q.val.2.2|) := by
  rw [Subtype.dist_eq, Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]

lemma max_change {x y x' y' d : ℝ} (hx : |x - x'| ≤ d) (hy : |y - y'| ≤ d) :
    abs (max |x| |y| - max |x'| |y'|) ≤ d :=
  (abs_max_sub_max_le_max _ _ _ _).trans <|
    max_le ((abs_abs_sub_abs_le_abs_sub _ _).trans hx)
      ((abs_abs_sub_abs_le_abs_sub _ _).trans hy)

lemma height_change (u v : Square) : |height u - height v| ≤ dist u v := by
  rw [height, height, sub_sub_sub_cancel_left, abs_sub_comm, square_dist]
  exact max_change (le_max_left _ _) (le_max_right _ _)

lemma scale_change (p q : Hemisphere) : |scale p - scale q| ≤ 2 * dist p q := by
  obtain ⟨hx, hy, hz⟩ : |p.val.1 - q.val.1| ≤ dist p q ∧
      |p.val.2.1 - q.val.2.1| ≤ dist p q ∧ |p.val.2.2 - q.val.2.2| ≤ dist p q := by
    simp only [hemi_dist, ← max_le_iff]
    exact le_rfl
  rw [scale, scale, add_sub_add_comm, two_mul]
  exact (abs_add_le _ _).trans (add_le_add (max_change hx hy) hz)

lemma square_change {x y d : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hd : |x - y| ≤ d) :
    |x ^ 2 - y ^ 2| ≤ 2 * d := by
  rw [sq_sub_sq, abs_mul]
  have h : |x + y| ≤ 2 := by linarith [abs_add_le x y]
  exact mul_le_mul h hd (abs_nonneg _) zero_le_two

lemma radius_change (u v : Square) : |radius u - radius v| ≤ 6 * dist u v := by
  have hx : |u.1.val - v.1.val| ≤ dist u v := by rw [square_dist]; exact le_max_left _ _
  have hy : |u.2.val - v.2.val| ≤ dist u v := by rw [square_dist]; exact le_max_right _ _
  have h := square_change (abs_axis _) (abs_axis _) hx
  have k := square_change (abs_axis _) (abs_axis _) hy
  have l := square_change (height_le u) (height_le v) (height_change u v)
  have hsum : 1 ≤ radius u + radius v := by linarith [radius_lower u, radius_lower v]
  calc
    _ ≤ |radius u ^ 2 - radius v ^ 2| := by
      rw [sq_sub_sq, abs_mul, abs_of_nonneg (show 0 ≤ radius u + radius v by linarith)]
      exact le_mul_of_one_le_left (abs_nonneg _) hsum
    _ ≤ 6 * dist u v := by
      rw [radius_sq, radius_sq, add_sub_add_comm, add_sub_add_comm]
      apply (abs_add_le _ _).trans
      apply (add_le_add ((abs_add_le _ _).trans (add_le_add h k)) l).trans
      linarith

/-- Control one coordinate under a change of scale. -/
lemma ratio_change {r s x y d k : ℝ} (hr : 1 / 2 ≤ r) (hs : 0 < s)
    (hy : |y / s| ≤ 1) (hd : |x - y| ≤ d) (hk : |r - s| ≤ k) :
    |x / r - y / s| ≤ 2 * (d + k) := by
  have hr' : 0 < r := by linarith
  have he : r * (x / r - y / s) = x - y + y / s * (s - r) := by
    field_simp
    ring
  have hb : r * |x / r - y / s| ≤ d + k := by
    calc
      _ = |r * (x / r - y / s)| := by rw [abs_mul, abs_of_pos hr']
      _ ≤ |x - y| + |y / s * (s - r)| := he ▸ abs_add_le _ _
      _ ≤ d + k := by
        rw [abs_mul, abs_sub_comm s r]
        exact add_le_add hd ((mul_le_mul_of_nonneg_right hy (abs_nonneg _)).trans
          (by simpa using hk))
  linarith [mul_le_mul_of_nonneg_right hr (abs_nonneg (x / r - y / s))]

lemma unit_bounds (p : Hemisphere) :
    |p.val.1| ≤ 1 ∧ |p.val.2.1| ≤ 1 ∧ |p.val.2.2| ≤ 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> apply le_of_sq_le_sq _ zero_le_one <;> rw [sq_abs] <;>
    linarith [p.property.1, sq_nonneg p.val.1, sq_nonneg p.val.2.1, sq_nonneg p.val.2.2]

lemma forward_bound (u v : Square) : dist (forward u) (forward v) ≤ 14 * dist u v := by
  have hx : |u.1.val - v.1.val| ≤ dist u v := by rw [square_dist]; exact le_max_left _ _
  have hy : |u.2.val - v.2.val| ≤ dist u v := by rw [square_dist]; exact le_max_right _ _
  obtain ⟨ha, hb, hc⟩ := unit_bounds (forward v)
  rw [hemi_dist, show 14 * dist u v = 2 * (dist u v + 6 * dist u v) by ring]
  have he {x y : ℝ} (hy' : |y / radius v| ≤ 1) (hd : |x - y| ≤ dist u v) :=
    ratio_change (radius_lower u) (radius_pos v) hy' hd (radius_change u v)
  exact max_le (he ha hx) (max_le (he hb hy) (he hc (height_change u v)))

lemma backward_bound (p q : Hemisphere) : dist (backward p) (backward q) ≤ 6 * dist p q := by
  have hx : |p.val.1 - q.val.1| ≤ dist p q := by rw [hemi_dist]; exact le_max_left _ _
  have hy : |p.val.2.1 - q.val.2.1| ≤ dist p q := by
    rw [hemi_dist]
    exact (le_max_left _ _).trans (le_max_right _ _)
  rw [square_dist, show 6 * dist p q = 2 * (dist p q + 2 * dist p q) by ring]
  have he {x y : ℝ} (hy' : |y / scale q| ≤ 1) (hd : |x - y| ≤ dist p q) :=
    ratio_change (scale_lower p) (scale_pos q) hy' hd (scale_change p q)
  exact max_le (he (abs_axis (backward q).1) hx) (he (abs_axis (backward q).2) hy)

lemma forward_continuous : Continuous forward := by
  refine Metric.continuous_iff.mpr fun v ε hε => ⟨ε / 14, by positivity, ?_⟩
  intro u hu
  linarith [forward_bound u v]

/-- Extend one bounded coordinate off the Cantor set without leaving the interval. -/
lemma extend_axis (f : cantorSet → Axis) (hf : Continuous f) :
    ∃ g : ℝ → Axis, Continuous g ∧ ∀ x : cantorSet, g x.val = f x := by
  let F : C(cantorSet, ℝ) := ⟨fun x => (f x).val, hf.subtype_val⟩
  obtain ⟨g, hg, he⟩ := F.exists_restrict_eq_forall_mem_of_closed
    (t := Set.Icc (-1 : ℝ) 1) (fun x => (f x).property)
    (Set.nonempty_Icc.mpr (by norm_num)) isClosed_cantorSet
  exact ⟨fun t => ⟨g t, hg t⟩, g.continuous.subtype_mk _, fun x =>
    Subtype.ext (ContinuousMap.congr_fun he x)⟩

lemma square_filling :
    ∃ c : unitInterval → Square, Continuous c ∧ Function.Surjective c := by
  let z : Axis := ⟨0, by constructor <;> norm_num⟩
  let : Nonempty Square := ⟨(z, z)⟩
  obtain ⟨f, hf, honto⟩ := exists_nat_bool_continuous_surjective_of_compact Square
  let g := f ∘ cantorSetHomeomorphNatToBool
  have hg : Continuous g := hf.comp cantorSetHomeomorphNatToBool.continuous
  obtain ⟨a, ha, ea⟩ := extend_axis (fun x => (g x).1) hg.fst
  obtain ⟨b, hb, eb⟩ := extend_axis (fun x => (g x).2) hg.snd
  refine ⟨fun t => (a t.val, b t.val), (ha.prodMk hb).comp continuous_subtype_val, ?_⟩
  intro u
  obtain ⟨x, hx⟩ := honto.comp cantorSetHomeomorphNatToBool.surjective u
  refine ⟨⟨x.val, cantorSet_subset_unitInterval x.property⟩, ?_⟩
  change (a x.val, b x.val) = u
  rw [ea, eb]
  exact hx

end
end HemisphereCurve

open HemisphereCurve

theorem OMA.solution : type_of% @OMA.S_mo_388588.main := by
  have hs : Function.Surjective forward := fun p => ⟨backward p, forward_backward p⟩
  refine ⟨square_filling, forward, fun _ => rfl, forward_continuous, hs, ?_, ?_⟩
  · intro u v
    have h := backward_bound (forward u) (forward v)
    rw [backward_forward, backward_forward] at h
    exact ⟨h, forward_bound u v⟩
  · intro c hc hsc
    exact ⟨forward_continuous.comp hc, hs.comp hsc⟩

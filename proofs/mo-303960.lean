import OMAStatements.S_mo_303960
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Group.Nat.Range
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The comparison at local scales is motivated by Nick Cook's answer on
MathOverflow. The general Prouhet doubling and spike ideas also appear
in desk note #2443478 by @PianothShaveck. Here a partition of a single
grid gives an explicit estimate at every height 1/(tN), t ≥ 4.
-/

namespace SpectralComparison
open OMA.S_mo_303960 Finset

private lemma shifted (s : Finset ℕ) (n j : ℕ) :
    (∑ i ∈ s.map (addLeftEmbedding n), (i : ℝ)^j) =
    (∑ m ∈ range j, (∑ i ∈ s, (i : ℝ)^m) * (n : ℝ)^(j-m) * j.choose m) +
      ∑ i ∈ s, (i : ℝ)^j := by
  rw [sum_map]
  simp_rw [addLeftEmbedding_apply, Nat.cast_add, add_comm (n : ℝ), add_pow]
  rw [sum_comm, sum_range_succ]
  simp [← sum_mul]

/-- Swapping the two halves on the translated grid increases the order of
moment agreement by one. The original zero always stays on the first side. -/
private lemma partition (k : ℕ) :
    ∃ s u : Finset ℕ, s.card = 2^k ∧ u.card = 2^k ∧ Disjoint s u ∧
      s ∪ u = range (2*2^k) ∧ 0 ∈ s ∧
      ∀ j : ℕ, j ≤ k → (∑ i ∈ s, (i : ℝ)^j) = ∑ i ∈ u, (i : ℝ)^j := by
  induction k with
  | zero =>
    refine ⟨{0}, {1}, rfl, rfl, by decide, by decide, by simp, ?_⟩
    intro j hj
    simp [show j = 0 by omega]
  | succ k ih =>
    obtain ⟨s,u,hs,hu,hd,hgrid,h0,hm⟩ := ih
    let n := 2*2^k
    let e := addLeftEmbedding n
    have hs' (v : Finset ℕ) : Disjoint s (v.map e) := by
      apply (disjoint_range_addLeftEmbedding n v).mono_left
      rw [show range n = s ∪ u from hgrid.symm]
      exact subset_union_left
    have hu' (v : Finset ℕ) : Disjoint u (v.map e) := by
      apply (disjoint_range_addLeftEmbedding n v).mono_left
      rw [show range n = s ∪ u from hgrid.symm]
      exact subset_union_right
    refine ⟨s ∪ u.map e, u ∪ s.map e, ?_, ?_, ?_, ?_, mem_union_left _ h0, ?_⟩
    · rw [card_union_of_disjoint (hs' u), card_map, hs, hu, pow_succ, mul_two]
    · rw [card_union_of_disjoint (hu' s), card_map, hu, hs, pow_succ, mul_two]
    · rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
      exact ⟨⟨hd, hs' s⟩, (hu' u).symm, (disjoint_map e).mpr hd.symm⟩
    · have he : 2*2^(k+1) = n+n := by dsimp [n]; ring
      rw [he, Finset.range_add, show range n = s ∪ u from hgrid.symm, map_union]
      change s ∪ u.map e ∪ (u ∪ s.map e) = s ∪ u ∪ (s.map e ∪ u.map e)
      ac_rfl
    · intro j hj
      rw [sum_union (hs' u), sum_union (hu' s)]
      dsimp [e]
      rw [shifted, shifted]
      have hl : (∑ m ∈ range j, (∑ i ∈ u, (i : ℝ)^m) * (n : ℝ)^(j-m) * j.choose m) =
          (∑ m ∈ range j, (∑ i ∈ s, (i : ℝ)^m) * (n : ℝ)^(j-m) * j.choose m) := by
        apply sum_congr rfl
        intro m hmem
        have hlt := mem_range.mp hmem
        rw [hm m (by omega)]
      rw [hl]
      ac_rfl

private noncomputable def weight (t : ℝ) (i : ℕ) :=
  4*t / (t^2 * (i : ℝ)^2 + 4)

private lemma local_im (s : Finset ℕ) {n : ℕ} (hn : 0 < n) (hs : s.card = n)
    (t : ℝ) (ht : 0 < t) :
    (stieltjes s (grid n) (Complex.I / ((t * n : ℝ) : ℂ))).im =
      ∑ i ∈ s, weight t i := by
  unfold stieltjes
  rw [hs, ← Complex.ofReal_natCast, Complex.div_ofReal_im, Complex.im_sum, sum_div]
  apply sum_congr rfl
  intro i _
  simp only [Complex.inv_im, Complex.sub_im, Complex.ofReal_im, Complex.div_ofReal_im,
    Complex.I_im, Complex.normSq_apply, Complex.sub_re, Complex.ofReal_re,
    Complex.div_ofReal_re, Complex.I_re, zero_div, sub_zero, zero_sub, neg_neg, neg_mul_neg,
    grid, weight]
  field_simp
  ring

private lemma reciprocal_squares (n : ℕ) :
    (∑ i ∈ range n, (1 : ℝ) / (1 + (i : ℝ))^2) ≤ 2 := by
  have bound (m : ℕ) :
      (∑ i ∈ range (m+1), (1 : ℝ) / (1 + (i : ℝ))^2) ≤ 2 - 1 / (1 + (m : ℝ)) := by
    induction m with
    | zero => simp; norm_num
    | succ m ih =>
      rw [sum_range_succ, Nat.cast_succ]
      apply (add_le_add_left ih _).trans
      field_simp
      linarith
  cases n with
  | zero => simp
  | succ n => exact (bound n).trans (sub_le_self _ (by positivity))

private lemma upper (u : Finset ℕ) (n : ℕ) (hu : u ⊆ range (2*n)) (h0 : 0 ∉ u)
    (t : ℝ) (ht : 0 < t) :
    (∑ i ∈ u, weight t i) ≤ 8/t := by
  have hsub : u ⊆ (range (2*n)).map (addLeftEmbedding 1) := by
    intro i hi
    have hlt := mem_range.mp (hu hi)
    have hne : i ≠ 0 := by rintro rfl; exact h0 hi
    refine mem_map.mpr ⟨i-1, mem_range.mpr (by omega), ?_⟩
    rw [addLeftEmbedding_apply]
    omega
  calc
    (∑ i ∈ u, weight t i) ≤ ∑ i ∈ (range (2*n)).map (addLeftEmbedding 1), weight t i :=
      sum_le_sum_of_subset_of_nonneg hsub (by intros; unfold weight; positivity)
    _ ≤ ∑ i ∈ range (2*n), (4/t) * (1 / (1+(i : ℝ))^2) := by
      rw [sum_map]
      apply sum_le_sum
      intro i _
      rw [addLeftEmbedding_apply, weight, Nat.cast_add, Nat.cast_one]
      field_simp
      nlinarith
    _ ≤ 4/t * 2 := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (reciprocal_squares (2*n)) (by positivity)
    _ = 8/t := by ring

private lemma spike (n : ℕ) (hn : 0 < n) (M : ℝ) (hM : 0 ≤ M) :
    ∃ x y : ℕ → ℝ,
      (∀ j : ℕ, 1 ≤ j → M ≤ moment (range n) x j - moment (range n) y j) ∧
      (∀ h : ℝ, 0 < h → ∀ z : ℂ, h ≤ z.im →
        ‖stieltjes (range n) x z - stieltjes (range n) y z‖ ≤ 2 / (n*h)) := by
  let a : ℝ := 1 + (n : ℝ)*M
  let x : ℕ → ℝ := fun i => if i = 0 then a else 0
  have h0 : 0 ∈ range n := mem_range.mpr hn
  have ha : 1 ≤ a := le_add_of_nonneg_right (by positivity)
  refine ⟨x, fun _ => 0, ?_, ?_⟩
  · intro j hj
    unfold moment
    rw [card_range, ← sub_div, ← sum_sub_distrib, sum_eq_single_of_mem 0 h0]
    · simp only [x, if_true, zero_pow (by omega : j ≠ 0), sub_zero]
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < n)]
      have hpow := pow_le_pow_right₀ ha hj
      rw [pow_one] at hpow
      exact le_trans (by dsimp [a]; linarith) hpow
    · intro i _ hi
      simp [x, hi]
  · intro h hh z hz
    have hinv (b : ℝ) : ‖((b : ℂ) - z)⁻¹‖ ≤ 1/h := by
      have hlow : h ≤ ‖(b : ℂ) - z‖ := by
        apply le_trans _ (Complex.abs_im_le_norm _)
        rw [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg]
        exact hz.trans (le_abs_self _)
      rw [norm_inv, ← one_div]
      exact one_div_le_one_div_of_le hh hlow
    unfold stieltjes
    rw [card_range, ← sub_div, ← sum_sub_distrib, sum_eq_single_of_mem 0 h0]
    · rw [norm_div, Complex.norm_natCast]
      calc
        _ ≤ (1/h + 1/h) / (n : ℝ) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact (norm_sub_le _ _).trans (add_le_add (hinv _) (hinv _))
        _ = _ := by ring
    · intro i _ hi
      simp [x, hi]

end SpectralComparison

open SpectralComparison OMA.S_mo_303960 Finset

theorem OMA.solution : type_of% @OMA.S_mo_303960.main := by
  refine ⟨?_, spike⟩
  intro k
  let n : ℕ := 2^k
  have hn : 0 < n := by unfold n; positivity
  obtain ⟨s,u,hs,hu,hd,hg,h0,hm⟩ := partition k
  refine ⟨s,u,hs,hu,hd,hg,?_,?_⟩
  · intro j hj
    simp only [moment, grid, div_pow, ← sum_div, hs, hu, hm j hj]
  · intro t ht
    have ht0 : 0 < t := by linarith
    have hlow : t ≤ ∑ i ∈ s, weight t i := by
      calc
        t = weight t 0 := by simp [weight]
        _ ≤ _ := single_le_sum (f := weight t) (by intros; unfold weight; positivity) h0
    have hsub : u ⊆ range (2*n) := by
      rw [show range (2*n) = s ∪ u from hg.symm]
      exact subset_union_right
    have hhigh := upper u n hsub (disjoint_left.mp hd h0) t ht0
    change t - 8/t ≤ (stieltjes s (grid n) _).im - (stieltjes u (grid n) _).im
    rw [local_im s hn hs t ht0, local_im u hn hu t ht0]
    exact sub_le_sub hlow hhigh

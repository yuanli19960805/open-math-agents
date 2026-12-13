import OMAStatements.S_mo_226485
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Every tail of every dense observation sequence produces a dense open
set of targets. A countable intersection still has full packing dimension
by the Baire theorem. In contrast, one orbit suffices to give arbitrarily
fine Hausdorff covers with uniformly bounded positive-dimensional costs.
-/

namespace Shrinking

open OMA.S_mo_226485 Set Metric MeasureTheory Filter
open scoped ENNReal NNReal MeasureTheory Topology

private lemma example_shift :
    Continuous shift ∧ ∃ x : ℕ → ℝ, DenseRange (fun n : ℕ => (shift^[n] x) 0) := by
  obtain ⟨x, hx⟩ := TopologicalSpace.exists_dense_seq ℝ
  have he (n i : ℕ) : (shift^[n] x) i = x (n+i) := by
    induction n generalizing i with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', shift, ih, show n+(i+1) = n.succ+i by omega]
  refine ⟨continuous_pi (fun i => continuous_apply (i+1)), x, ?_⟩
  simpa only [he, Nat.add_zero] using (show DenseRange x from hx)

private lemma residual_targets {c : ℕ → ℕ → ℝ} (hc : ∀ j, DenseRange (c j)) :
    targets c ∈ residual ℝ := by
  refine countable_iInter_mem.mpr (fun j => countable_iInter_mem.mpr (fun N => ?_))
  refine residual_of_dense_open (isOpen_iUnion (fun _ => isOpen_eball)) ?_
  have hd : Dense (range (c j)) := hc j
  refine Dense.mono ?_ (hd.sdiff_finite ((finite_Iio N).image (c j)))
  rintro _ ⟨⟨n, rfl⟩, hn⟩
  have hle : N ≤ n := le_of_not_gt (fun h => hn ⟨n, h, rfl⟩)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  exact mem_iUnion.mpr ⟨k, mem_eball_self
    (ENNReal.pow_pos (ENNReal.inv_pos.mpr (by finiteness)) _)⟩

private lemma diam_estimate (x : ℝ) (n : ℕ) :
    ediam (eball x ((2 : ℝ≥0∞)⁻¹ ^ (n+1))) ≤ (2 : ℝ≥0∞)⁻¹ ^ n := by
  refine ediam_eball_le.trans (le_of_eq ?_)
  rw [pow_succ', ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by finiteness), one_mul]

private lemma hausdorff_zero (c : ℕ → ℕ → ℝ) : dimH (targets c) = 0 := by
  let q : ℝ≥0∞ := 2⁻¹
  have hq : q < 1 := ENNReal.inv_lt_one.mpr ENNReal.one_lt_two
  let B (n k : ℕ) := eball (c 0 (n+k)) (q^(n+k+1))
  have hd (n k : ℕ) : ediam (B n k) ≤ q^(n+k) :=
    diam_estimate (c 0 (n+k)) (n+k)
  apply le_antisymm _ bot_le
  apply dimH_le
  intro d htop
  by_contra! hp
  have hdpos := NNReal.coe_pos.mpr (ENNReal.coe_pos.mp hp)
  have hsum : (∑' k : ℕ, (q ^ (d : ℝ))^k) < ⊤ := by
    rw [ENNReal.tsum_geometric, ENNReal.inv_lt_top]
    exact tsub_pos_of_lt (ENNReal.rpow_lt_one hq hdpos)
  have hb : μH[(d : ℝ)] (targets c) ≤
      liminf (fun n => ∑' k, ediam (B n k) ^ (d : ℝ)) atTop := by
    apply Measure.hausdorffMeasure_le_liminf_tsum (ι := fun _ : ℕ => ℕ)
      (d : ℝ) (targets c) (fun n => q^n)
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq) B
    · exact Eventually.of_forall (fun n k => (hd n k).trans
        (pow_le_pow_of_le_one bot_le hq.le (Nat.le_add_right n k)))
    · exact Eventually.of_forall (fun n => (iInter_subset _ (0 : ℕ)).trans (iInter_subset _ n))
  have hlt : μH[(d : ℝ)] (targets c) < ⊤ := by
    refine lt_of_le_of_lt (hb.trans ?_) hsum
    refine liminf_le_of_frequently_le ?_
    apply Frequently.of_forall
    intro n
    refine ENNReal.tsum_le_tsum (fun k => ?_)
    rw [← ENNReal.rpow_mul_natCast, mul_comm (d : ℝ), ENNReal.rpow_natCast_mul]
    exact ENNReal.rpow_le_rpow ((hd n k).trans (pow_le_pow_of_le_one bot_le hq.le
      (Nat.le_add_left k n))) hdpos.le
  exact hlt.ne htop

private lemma grid (j : ℕ) : boxBound 1 (Icc (-(j : ℝ)) j) := by
  refine ⟨2*j+1, by positivity, ?_⟩
  intro k hk
  have hkp : 0 < (k : ℝ) := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  refine ⟨2*j*k+1, fun i => (i.val : ℝ)/k-j, ?_, ?_⟩
  · rw [Real.rpow_one]
    push_cast
    linarith
  rintro x ⟨hx, hy⟩
  let t := (x+j) * (k : ℝ)
  have ht : 0 ≤ t := mul_nonneg (by linarith) hkp.le
  have hf : ⌊t⌋₊ ≤ 2*j*k := by
    apply Nat.floor_le_of_le
    push_cast
    exact mul_le_mul_of_nonneg_right (by linarith) hkp.le
  refine mem_iUnion.mpr ⟨⟨⌊t⌋₊, Nat.lt_succ_of_le hf⟩, ?_⟩
  rw [mem_closedBall, Real.dist_eq]
  change |x - ((⌊t⌋₊ : ℝ)/k - j)| ≤ 1 / (k : ℝ)
  have hlow := Nat.floor_le ht
  have hhigh := Nat.lt_floor_add_one t
  unfold t at hlow hhigh
  rw [abs_le]
  constructor <;> field_simp <;> linarith

private lemma one_admissible (E : Set ℝ) : 1 ∈ coverExponents E := by
  refine ⟨zero_le_one, fun j => Icc (-(j : ℝ)) j, ?_, grid⟩
  intro x _
  obtain ⟨j, hj⟩ := exists_nat_ge |x|
  exact mem_iUnion.mpr ⟨j, abs_le.mp hj⟩

/-- A covering bound below exponent one forces the closure to have
empty interior, since closed balls cover the closure at the same cost. -/
private lemma thin {s : ℝ} (hs : s < 1) {A : Set ℝ} (hA : boxBound s A) :
    Dense (closure A)ᶜ := by
  obtain ⟨C, hC, hc⟩ := hA
  rw [← interior_eq_empty_iff_dense_compl, eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  have hlim : Tendsto (fun k : ℕ => 2*C * (k : ℝ)^(s-1)) atTop (𝓝 0) := by
    have ht := ((tendsto_rpow_neg_atTop (sub_pos.mpr hs)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (2*C)
    simpa only [neg_sub, Function.comp_def, mul_zero] using ht
  obtain ⟨k, hk, hsmall⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (hlim.eventually_lt_const (by positivity : 0 < 2*r))).exists
  have hkp : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨m, c, hm, hcov⟩ := hc k hk
  let B (i : Fin m) := closedBall (c i) (1/(k : ℝ))
  have hcompact : IsCompact (⋃ i, B i) := isCompact_iUnion (fun _ => isCompact_closedBall _ _)
  have hin : ball x r ⊆ ⋃ i, B i :=
    hsub.trans (interior_subset.trans (closure_minimal hcov hcompact.isClosed))
  have hv := (measureReal_mono (μ := volume) hin hcompact.measure_lt_top.ne).trans
    (measureReal_iUnion_fintype_le B)
  simp only [Real.volume_real_ball hr.le, B,
    Real.volume_real_closedBall (by positivity : 0 ≤ 1 / (k : ℝ)),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hv
  have hup := hv.trans (mul_le_mul_of_nonneg_right hm (by positivity))
  rw [Real.rpow_sub hkp, Real.rpow_one] at hsmall
  exact hsmall.not_ge (hup.trans_eq (by ring))

private lemma full {E : Set ℝ} (he : E ∈ residual ℝ) : packingDim E = 1 := by
  apply IsLeast.csInf_eq
  refine ⟨one_admissible E, ?_⟩
  rintro s ⟨_, A, hcov, hA⟩
  by_contra! hs
  have hg : (⋂ j, (closure (A j))ᶜ) ∈ residual ℝ :=
    countable_iInter_mem.mpr (fun j =>
      residual_of_dense_open isClosed_closure.isOpen_compl (thin hs (hA j)))
  obtain ⟨x, hx, havoid⟩ := (dense_of_mem_residual (inter_mem he hg)).nonempty
  obtain ⟨j, hj⟩ := mem_iUnion.mp (hcov hx)
  exact (mem_iInter.mp havoid j) (subset_closure hj)

end Shrinking

open Shrinking in
theorem OMA.solution : type_of% @OMA.S_mo_226485.main := by
  refine ⟨example_shift, ?_⟩
  intro X _ T f x _ _ hc
  have hr := residual_targets (c := fun j n => f (T^[n] (x j))) hc
  exact ⟨hr, full hr, hausdorff_zero _⟩

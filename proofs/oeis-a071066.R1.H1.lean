import OMAReductions.R_oeis_a071066_R1
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
The partial geometric sums S(0),...,S(p) collide modulo p. Cancelling
a power of d gives p ∣ S(t) for 1 ≤ t ≤ p, including the case d ≡ 1.
The affine recurrence admits an integral identity for d*x(t), so the
same t works for every choice of the two forcing coefficients.
-/
open Finset

private lemma geometric_hit (p d : ℕ) (hp : p.Prime) (hd : ¬ p ∣ d) :
    ∃ t, 0 < t ∧ t ≤ p ∧ p ∣ ∑ i ∈ range t, d^i := by
  let s (j : ℕ) := ∑ i ∈ range j, d^i
  let f (i : Fin (p+1)) : Fin p := ⟨s i.val % p, Nat.mod_lt _ hp.pos⟩
  obtain ⟨a,b,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  obtain ⟨i,j,lt,eq⟩ : ∃ i j, i < j ∧ f i = f j := by
    rcases lt_or_gt_of_ne ne with h | h
    · exact ⟨a,b,h,e⟩
    · exact ⟨b,a,h,e.symm⟩
  have ij : i.val < j.val := lt
  let t := j.val - i.val
  have ht : i.val + t = j.val := Nat.add_sub_of_le ij.le
  have em : s j.val ≡ s i.val [MOD p] := congrArg Fin.val eq.symm
  have split : s j.val = s i.val + d^i.val * s t := by
    unfold s
    rw [← ht, sum_range_add, mul_sum]
    simp only [pow_add]
  rw [split] at em
  have div : p ∣ d^i.val * s t := by
    apply Nat.modEq_zero_iff_dvd.mp
    exact (Nat.ModEq.refl (n:=p) (s i.val)).add_left_cancel (by simpa using em)
  exact ⟨t, by omega, by omega, (hp.dvd_mul.mp div).resolve_left
    (fun h => hd (hp.dvd_of_dvd_pow h))⟩

theorem OMA.solution : OMA.R_oeis_a071066_R1.H1 := by
  intro p d u v x hp hd h0 recu
  let s (j : ℕ) := ∑ i ∈ range j, d^i
  have right (j : ℕ) : s (j+1) = s j + d^j := sum_range_succ _ _
  have left (j : ℕ) : s (j+1) = d * s j + 1 := by
    unfold s
    rw [sum_range_succ',mul_sum]
    simp only [pow_succ', pow_zero]
  have formula (j : ℕ) (hj : j ≤ p) :
      d*x j = d^(j+1)*p + (u*d^j + d*v)*s j := by
    induction j with
    | zero => simp [s,h0]
    | succ j ih =>
      rw [recu j hj,Nat.mul_add, Nat.mul_add,ih (by omega)]
      rw [Nat.add_mul (u*d^(j+1)) (d*v),right j]
      rw [show d*v*(s j + d^j) = d*v*(d*s j + 1) by rw [← right, left]]
      rw [← pow_mul, Nat.mul_comm 2 j, pow_mul, pow_succ d (j+1), pow_succ d j]
      ring
  obtain ⟨t,ht,le,div⟩ := geometric_hit p d hp hd
  have h : p ∣ d * x t := by
    rw [formula t le]
    exact dvd_add (dvd_mul_left p _) (dvd_mul_of_dvd_right div _)
  exact ⟨t,ht,le,(hp.dvd_mul.mp h).resolve_left hd⟩

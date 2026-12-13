import OMAStatements.S_oeis_a071066
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring

/-!
# A071066: a finite forbidden pattern for palindromic prime pyramids

Credit: @yuanli19960805
Based on the geometric sum observation in Left to Solve note 2441310.
The obstruction applies locally at any row, with p consecutive copies
sufficient, without assuming an eventually periodic infinite path.

H1 is a modular recurrence lemma with arbitrary coefficients. H2 asks
for a finite depth at which no branch avoids all the forbidden words.
An outer word has 3*k digits on each side and may start at any row i > 0.
If that word occurs p times in succession around a row of value p, the
sparse subsequence of rows i, i+k, ... obeys the recurrence in H1.
-/

namespace OMA.R_oeis_a071066_R1
open OMA.S_oeis_a071066

/-- An affine recurrence with a geometric forcing term returns to zero
modulo its prime initial value in at most p steps. -/
def H1 : Prop :=
  ∀ (p d u v : ℕ) (x : ℕ → ℕ), p.Prime → ¬ p ∣ d → x 0 = p →
    (∀ j < p, x (j+1) = d * x j + u * (d^2)^j + v) →
    ∃ j, 0 < j ∧ j ≤ p ∧ p ∣ x j

/-- Finite tree problem. Every sufficiently deep candidate has some
positive starting index i and some block length k with row i repeats. -/
def H2 : Prop :=
  ∃ N : ℕ, ∀ row : ℕ → ℕ, row 0 = 2 →
    (∀ n ≤ N, (row n).Prime ∧ (Nat.toDigits 10 (row n)).reverse = Nat.toDigits 10 (row n)) →
    (∀ n < N, PyramidStep (row n) (row (n+1))) →
    ∃ i k : ℕ, 0 < i ∧ 0 < k ∧ i+k*row i ≤ N ∧
      ∃ A B : List Char, A.length = 3*k ∧ B.length = 3*k ∧
        ∀ j < row i, Nat.toDigits 10 (row (i+k*(j+1))) =
          A ++ Nat.toDigits 10 (row (i+k*j)) ++ B

private lemma value_append (s t : List Char) :
    Nat.ofDigitChars 10 (s ++ t) 0 =
      10 ^ t.length * Nat.ofDigitChars 10 s 0 + Nat.ofDigitChars 10 t 0 := by
  rw [Nat.ofDigitChars_append]
  exact Nat.ofDigitChars_eq_ofDigitChars_zero

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a071066.main := by
  rintro hret ⟨N,cover⟩ ⟨row,h0,hp,hs⟩
  have len (n : ℕ) : (Nat.toDigits 10 (row n)).length = 1 + 6*n := by
    induction n with
    | zero => rw [h0]; decide
    | succ n ih => rw [(hs n).1,ih]; omega
  obtain ⟨i,k,hi,hk,_,A,B,_,lb,wrap⟩ :=
    cover row h0 (fun n _ => hp n) (fun n _ => hs n)
  have cop : ¬ row i ∣ 10 ^ (3*k) := by
    intro h
    have hle := Nat.le_of_dvd (by decide : 0 < 10) ((hp i).1.dvd_of_dvd_pow h)
    have hne : row i ≠ 10 := fun e => (by decide : ¬ Nat.Prime 10) (e ▸ (hp i).1)
    have sl := len i
    rw [Nat.toDigits_of_lt_base (by omega : row i < 10), List.length_singleton] at sl
    omega
  let x := fun j : ℕ => row (i+k*j)
  let d := 10^(3*k)
  let u := d * 10^(1+6*i) * Nat.ofDigitChars 10 A 0
  let v := Nat.ofDigitChars 10 B 0
  have step (j : ℕ) (hj : j < row i) : x (j+1) = d*x j + u*(d^2)^j + v := by
    have eq := congrArg (fun w => Nat.ofDigitChars 10 w 0) (wrap j hj)
    rw [Nat.ofDigitChars_ten_toDigits,value_append,value_append,
        Nat.ofDigitChars_ten_toDigits,lb,len] at eq
    have pw : 10^(1 + 6*(i+k*j)) = 10^(1+6*i) * ((10^(3*k))^2)^j := by
      rw [← pow_mul, ← pow_mul, ← pow_add]
      congr 1
      ring
    rw [pw] at eq
    dsimp only [x,u,v,d]
    rw [eq]
    ring
  obtain ⟨j,hj,_,hd⟩ := hret _ d u v x (hp i).1 cop (by simp [x]) step
  have eq : row i = row (i+k*j) :=
    ((Nat.dvd_prime (hp (i+k*j)).1).mp hd).resolve_left (hp i).1.ne_one
  have hlen := congrArg (fun n => (Nat.toDigits 10 n).length) eq
  rw [len,len] at hlen
  have : 0 < k*j := Nat.mul_pos hk hj
  omega

end OMA.R_oeis_a071066_R1

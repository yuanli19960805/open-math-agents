import OMAStatements.S_mo_83468

/-!
The argument uses compactness of the finite congruence constraints in the form
of the ultrafilter extension theorem. A product of moduli serves as common
period, so every compatible finite subsystem has arbitrarily large solutions.
Undecidability then follows from Rice's theorem.
-/

open Nat.Partrec Nat.Partrec.Code Filter
open OMA.S_mo_83468

namespace MO83468

private theorem period_pos (s : Finset ℕ) : 0 < ∏ i ∈ s, modulus i :=
  Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => by
    unfold modulus
    omega)

private theorem recorded (e : Code) (i : ℕ) :
    (eval e i).Dom ↔ ∃ t v : ℕ, v ∈ evaln t e i := by
  rw [Part.dom_iff_mem]
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨t, ht⟩ := evaln_complete.mp hv
    exact ⟨t, v, ht⟩
  · rintro ⟨t, v, hv⟩
    exact ⟨v, evaln_sound hv⟩

/-- Any solution gives a solution in the first common period. -/
private theorem no_extension (e : Code) (h : certificate e) : ¬ extendsToFree e := by
  rintro ⟨U, _, hU⟩
  obtain ⟨s, hs, htest⟩ := h
  have hmem : ∀ᶠ x in (U : Filter ℕ), ∀ i ∈ s, x ∈ residue i :=
    (eventually_all_finset s).mpr fun i hi => hU i ((recorded e i).mpr (hs i hi))
  obtain ⟨x, hx⟩ := hmem.exists
  obtain ⟨i, hi, hbad⟩ := htest _ (Nat.mod_lt x (period_pos s))
  apply hbad
  change (x % ∏ j ∈ s, modulus j) % modulus i = _
  rw [Nat.mod_mod_of_dvd x (Finset.dvd_prod_of_mem modulus hi)]
  exact hx i hi

/-- Translate a solution through as many periods as are needed. -/
private theorem large_solution (e : Code) (h : ¬ certificate e)
    (s : Finset ℕ) (hs : ∀ i ∈ s, (eval e i).Dom) (b : ℕ) :
    ∃ x : ℕ, b ≤ x ∧ ∀ i ∈ s, x ∈ residue i := by
  have hsmall : ∃ x : ℕ, ∀ i ∈ s, x ∈ residue i := by
    by_contra! hnone
    exact h ⟨s, fun i hi => (recorded e i).mp (hs i hi), fun x _ => hnone x⟩
  obtain ⟨x, hx⟩ := hsmall
  refine ⟨x + b * ∏ j ∈ s, modulus j,
    (Nat.le_mul_of_pos_right b (period_pos s)).trans (Nat.le_add_left _ _), ?_⟩
  intro i hi
  obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem modulus hi
  change (x + b * ∏ j ∈ s, modulus j) % modulus i = _
  rw [hk, Nat.mul_comm (modulus i), ← Nat.mul_assoc, Nat.add_mul_mod_self_right]
  exact hx i hi

/-- A member contains the sufficiently large solutions of some finite subsystem. -/
private def systemFilter (e : Code) : Filter ℕ where
  sets := {A | ∃ (s : Finset ℕ) (b : ℕ), (∀ i ∈ s, (eval e i).Dom) ∧
    ∀ x : ℕ, b ≤ x → (∀ i ∈ s, x ∈ residue i) → x ∈ A}
  univ_sets := ⟨∅, 0, by simp, fun _ _ _ => Set.mem_univ _⟩
  sets_of_superset := by
    rintro A B ⟨s, b, hs, hA⟩ hAB
    exact ⟨s, b, hs, fun x hb hx => hAB (hA x hb hx)⟩
  inter_sets := by
    rintro A B ⟨s, b, hs, hA⟩ ⟨t, c, ht, hB⟩
    refine ⟨s ∪ t, max b c, ?_, ?_⟩
    · intro i hi
      exact (Finset.mem_union.mp hi).elim (hs i) (ht i)
    · intro x hbc hx
      exact ⟨hA x (le_of_max_le_left hbc)
          (fun i hi => hx i (Finset.mem_union.mpr (.inl hi))),
        hB x (le_of_max_le_right hbc)
          (fun i hi => hx i (Finset.mem_union.mpr (.inr hi)))⟩

private theorem make_extension (e : Code) (h : ¬ certificate e) : extendsToFree e := by
  have : (systemFilter e).NeBot := by
    rw [neBot_iff, ne_eq, ← empty_mem_iff_bot]
    rintro ⟨s, b, hs, hbad⟩
    obtain ⟨x, hb, hx⟩ := large_solution e h s hs b
    exact hbad x hb hx
  obtain ⟨U, hU⟩ := Ultrafilter.exists_le (systemFilter e)
  refine ⟨U, hU.trans (le_trans ?_ atTop_le_cofinite), ?_⟩
  · intro A hA
    obtain ⟨b, hb⟩ := mem_atTop_sets.mp hA
    exact ⟨∅, b, by simp, fun x hx _ => hb x hx⟩
  · intro i hi
    apply hU
    exact ⟨{i}, 0, by simpa, fun x _ hx => hx i (Finset.mem_singleton_self i)⟩

private theorem criterion (e : Code) : ¬ extendsToFree e ↔ certificate e :=
  ⟨fun h => by_contra fun hn => h (make_extension e hn), no_extension e⟩

/-- The everywhere-defined program includes both parity classes. -/
private theorem full_fails : ¬ ∃ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ cofinite ∧
    ∀ i : ℕ, ((pure 0 : ℕ →. ℕ) i).Dom → residue i ∈ (U : Filter ℕ) := by
  rintro ⟨U, _, hU⟩
  have h0 : ∀ᶠ x in (U : Filter ℕ), x ∈ residue 0 := hU 0 trivial
  have h1 : ∀ᶠ x in (U : Filter ℕ), x ∈ residue 1 := hU 1 trivial
  obtain ⟨x, he, ho⟩ := (h0.and h1).exists
  change x % 2 = 0 at he
  change x % 2 = 1 at ho
  exact Nat.zero_ne_one (he.symm.trans ho)

private theorem undecidable : ¬ ComputablePred (fun e => ¬ extendsToFree e) := by
  intro hc
  let C : Set (ℕ →. ℕ) := {f | ¬ ∃ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ cofinite ∧
    ∀ i : ℕ, (f i).Dom → residue i ∈ (U : Filter ℕ)}
  have h := ComputablePred.rice C hc Nat.Partrec.zero Nat.Partrec.none full_fails
  obtain ⟨U, hU⟩ := Ultrafilter.exists_le (cofinite : Filter ℕ)
  exact h ⟨U, hU, fun _ hnone => False.elim hnone⟩

end MO83468

theorem OMA.solution : type_of% @OMA.S_mo_83468.main := by
  refine ⟨MO83468.criterion, MO83468.undecidable, ?_⟩
  intro provable accept sound h
  exact MO83468.undecidable (h.of_eq fun e =>
    ⟨sound e, fun he => accept e ((MO83468.criterion e).mp he)⟩)

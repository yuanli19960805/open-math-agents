import OMAStatements.S_mo_203476

/-! A cover is equivalent to leaving no critical pair in its complement.
If both unchosen parts have at least two vertices, the pair itself is critical.
On either side, at most one isolated row can be left, and the remaining
unchosen rows are peelable. Conversely the two padded rows rule out
any critical pair with a singleton first component, and similarly for columns.
This lets us leave one isolated vertex on each side in addition to a peelable set. -/

open OMA.S_mo_203476

namespace CriticalPairs

variable {A B : Type} {R : A → B → Prop} {X U : Finset A} {Y W : Finset B}

lemma exchange (h : critical R X Y) : critical (flip R) Y X :=
  ⟨h.1.symm, h.2.2, h.2.1⟩

lemma not_single (hp : padded R) (h : critical R X Y) : X.card ≠ 1 := by
  intro hc
  obtain ⟨a, a', hne, ha, ha'⟩ := hp
  have hin (x : A) (hx : ∀ b, ¬ R x b) : x ∈ X := by
    by_contra hout
    exact h.2.1 x hout (Or.inl ⟨hc, fun b _ => hx b⟩)
  exact hne (Finset.card_le_one.mp hc.le a (hin a ha) a' (hin a' ha'))

lemma two_large (hx : 1 < X.card) (hy : 1 < Y.card) : critical R X Y := by
  have nx := Finset.card_pos.mp (Nat.zero_lt_of_lt hx)
  have ny := Finset.card_pos.mp (Nat.zero_lt_of_lt hy)
  exact ⟨Or.inl nx, fun _ _ h => h.elim (fun e => hx.ne' e.1) (fun e => nx.ne_empty e.1),
    fun _ _ h => h.elim (fun e => hy.ne' e.1) (fun e => ny.ne_empty e.1)⟩

lemma has_one (h : ¬ critical R X ∅) (hx : 1 < X.card) : ∃ b, one R X b := by
  by_contra hn
  have nx := Finset.card_pos.mp (Nat.zero_lt_of_lt hx)
  refine h ⟨Or.inl nx, fun _ _ v => v.elim (fun e => hx.ne' e.1) (fun e => nx.ne_empty e.1),
    fun b _ v => ?_⟩
  rcases v with h0 | h1
  · exact Nat.zero_ne_one h0.1
  · exact hn ⟨b, h1.2⟩

lemma peel_from_free (h : ∀ X ⊆ U, ¬ critical R X ∅) :
    ∃ P : Finset A, peel R P ∧ U.card ≤ P.card + 1 := by
  classical
  let P := U.filter fun a => ∃ b, R a b
  have hsub : P ⊆ U := Finset.filter_subset _ _
  refine ⟨P, ?_, ?_⟩
  · intro X hx nx
    by_cases hs : 1 < X.card
    · exact has_one (h X (Finset.Subset.trans hx hsub)) hs
    obtain ⟨a, ha⟩ := nx
    obtain ⟨b, hb⟩ := (Finset.mem_filter.mp (hx ha)).2
    exact ⟨b, a, ha, hb, fun z hz _ => Finset.card_le_one.mp (Nat.le_of_not_gt hs) z hz a ha⟩
  · have hsmall : (U \ P).card ≤ 1 := by
      by_contra hlarge
      obtain ⟨b, a, ha, hab, _⟩ :=
        has_one (h (U \ P) Finset.sdiff_subset) (Nat.lt_of_not_ge hlarge)
      obtain ⟨hu, hp⟩ := Finset.mem_sdiff.mp ha
      exact hp (Finset.mem_filter.mpr ⟨hu, b, hab⟩)
    rw [Finset.card_sdiff_of_subset hsub] at hsmall
    omega

lemma free_from_peel (ha : padded R) (hb : padded (flip R)) (hp : peel R U) :
    ∃ (V : Finset A) (Z : Finset B),
      (∀ X ⊆ V, ∀ Y ⊆ Z, ¬ critical R X Y) ∧ U.card + 2 ≤ V.card + Z.card := by
  classical
  have hpa := ha
  have hpb := hb
  obtain ⟨a, _, _, ha0, _⟩ := ha
  obtain ⟨b, _, _, _, _⟩ := hb
  have hau : a ∉ U := by
    intro hu
    obtain ⟨c, z, hz, hzc, _⟩ := hp {a} (Finset.singleton_subset_iff.mpr hu)
      (Finset.singleton_nonempty _)
    exact ha0 c ((Finset.mem_singleton.mp hz) ▸ hzc)
  refine ⟨insert a U, {b}, ?_, by rw [Finset.card_insert_of_notMem hau, Finset.card_singleton]⟩
  intro X hx Y hy h
  have ex := not_single hpa h
  have ey := not_single hpb (exchange h)
  have cy : Y.card ≤ 1 := (Finset.card_le_card hy).trans_eq (Finset.card_singleton _)
  have ye : Y = ∅ := Finset.card_eq_zero.mp (by omega)
  subst Y
  have nx := h.1.resolve_right (by simp)
  have nx' : (X.erase a).Nonempty := by
    apply Finset.card_pos.mp
    have := Finset.pred_card_le_card_erase (s := X) (a := a)
    have := Finset.card_pos.mpr nx
    omega
  have xs : X.erase a ⊆ U := by
    intro z hz
    have hza := Finset.mem_erase.mp hz
    exact (Finset.mem_insert.mp (hx hza.2)).resolve_left hza.1
  obtain ⟨c, z, hz, hzc, huniq⟩ := hp _ xs nx'
  refine h.2.2 c (by simp) (Or.inr ⟨rfl, z, (Finset.mem_erase.mp hz).2, hzc, ?_⟩)
  intro w hw hwc
  exact huniq w (Finset.mem_erase.mpr ⟨fun e => ha0 c (e ▸ hwc), hw⟩) hwc

lemma cover_symm (h : cover R U W) : cover (flip R) W U :=
  fun _ _ hc => (h _ _ (exchange hc)).symm

lemma cover_complement [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (h : ∀ X ⊆ U, ∀ Y ⊆ W, ¬ critical R X Y) : cover R Uᶜ Wᶜ := by
  intro X Y hcrit
  by_contra hn
  apply h X _ Y _ hcrit
  · intro a ha
    by_contra hout
    exact hn (Or.inl ⟨a, ha, Finset.mem_compl.mpr hout⟩)
  · intro b hb
    by_contra hout
    exact hn (Or.inr ⟨b, hb, Finset.mem_compl.mpr hout⟩)

lemma from_row [Fintype A] [Fintype B] {k : ℕ}
    (ha : padded R) (hb : padded (flip R)) (hp : peel R U) (hk : k ≤ U.card) :
    ∃ S T, cover R S T ∧ S.card + T.card + k + 2 ≤ Fintype.card A + Fintype.card B := by
  classical
  obtain ⟨V, Z, hf, hc⟩ := free_from_peel ha hb hp
  refine ⟨Vᶜ, Zᶜ, cover_complement hf, ?_⟩
  have := Finset.card_add_card_compl V
  have := Finset.card_add_card_compl Z
  omega

lemma free_complement [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (h : cover R U W) : ∀ X ⊆ Uᶜ, ∀ Y ⊆ Wᶜ, ¬ critical R X Y := by
  intro X hx Y hy hc
  rcases h X Y hc with ⟨a, ha, ha'⟩ | ⟨b, hb, hb'⟩
  · exact (Finset.mem_compl.mp (hx ha)) ha'
  · exact (Finset.mem_compl.mp (hy hb)) hb'

end CriticalPairs

open CriticalPairs

theorem OMA.solution : type_of% @OMA.S_mo_203476.main := by
  classical
  intro A B _ _ R ha hb k
  constructor
  · rintro ⟨S, T, h, hk⟩
    have hf := free_complement h
    have hs := Finset.card_add_card_compl S
    have ht := Finset.card_add_card_compl T
    by_cases hT : Tᶜ.card ≤ 1
    · obtain ⟨P, hp, hc⟩ := peel_from_free (U := Sᶜ) (R := R)
        (fun X hx => hf X hx ∅ (Finset.empty_subset _))
      exact Or.inl ⟨P, hp, by omega⟩
    · have hS : Sᶜ.card ≤ 1 := by
        by_contra hn
        exact hf Sᶜ (Finset.Subset.refl _) Tᶜ (Finset.Subset.refl _)
          (two_large (Nat.lt_of_not_ge hn) (Nat.lt_of_not_ge hT))
      obtain ⟨Q, hq, hc⟩ := peel_from_free (U := Tᶜ) (R := flip R)
        (fun Y hy hcy => hf ∅ (Finset.empty_subset _) Y hy (exchange hcy))
      exact Or.inr ⟨Q, hq, by omega⟩
  · rintro (⟨P, hp, hk⟩ | ⟨Q, hq, hk⟩)
    · exact from_row ha hb hp hk
    · obtain ⟨T, S, h, hs⟩ := from_row hb ha hq hk
      exact ⟨S, T, cover_symm h, by omega⟩

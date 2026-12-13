import OMAStatements.S_mo_359195

/-!
The idea is to construct two presentations on four labels. If P holds,
the first identifies three labels and the second identifies two pairs.
The free groups are always isomorphic by changing one generator. A
bijection of the underlying quotients, on the other hand, decides P.
No test of P, even implicitly through classical choice, is used.
-/

namespace ConstructiveRank

inductive Label where
  | a | b | c | d

open Label

def left : Label → Bool
  | d => true
  | _ => false

def right : Label → Bool
  | a | b => false
  | c | d => true

def rel (P : Prop) (f : Label → Bool) : Setoid Label where
  r i j := i = j ∨ (P ∧ f i = f j)
  iseqv := by
    refine ⟨fun _ => Or.inl rfl, ?_, ?_⟩
    · intro i j h
      rcases h with h | ⟨p, e⟩
      · exact Or.inl h.symm
      · exact Or.inr ⟨p, e.symm⟩
    · intro i j k h h'
      rcases h with rfl | ⟨p, e⟩
      · exact h'
      rcases h' with rfl | ⟨_, e'⟩
      · exact Or.inr ⟨p, e⟩
      · exact Or.inr ⟨p, e.trans e'⟩

abbrev X (P : Prop) := Quotient (rel P left)
abbrev Y (P : Prop) := Quotient (rel P right)

def x (P : Prop) (i : Label) : X P := Quotient.mk (rel P left) i
def y (P : Prop) (i : Label) : Y P := Quotient.mk (rel P right) i

lemma xeq {P : Prop} {i j : Label} (p : P) (e : left i = left j) :
    x P i = x P j :=
  Quotient.sound (show i = j ∨ (P ∧ left i = left j) from Or.inr ⟨p, e⟩)

lemma yeq {P : Prop} {i j : Label} (p : P) (e : right i = right j) :
    y P i = y P j :=
  Quotient.sound (show i = j ∨ (P ∧ right i = right j) from Or.inr ⟨p, e⟩)

def Xg (P : Prop) (i : Label) := FreeGroup.of (x P i)
def Yg (P : Prop) (i : Label) := FreeGroup.of (y P i)

-- Change c to c d⁻¹ a, with inverse change c to c a⁻¹ d.
def f (P : Prop) : Label → FreeGroup (Y P)
  | c => Yg P c * (Yg P d)⁻¹ * Yg P a
  | i => Yg P i

def g (P : Prop) : Label → FreeGroup (X P)
  | c => Xg P c * (Xg P a)⁻¹ * Xg P d
  | i => Xg P i

lemma f_under {P : Prop} (p : P) (i : Label) :
    f P i = if left i then Yg P d else Yg P a := by
  cases i with
  | a => rfl
  | b => exact congrArg FreeGroup.of (yeq (i := b) (j := a) p rfl)
  | c =>
    change Yg P c * (Yg P d)⁻¹ * Yg P a = Yg P a
    have h : Yg P c = Yg P d := congrArg FreeGroup.of (yeq p rfl)
    rw [h, mul_inv_cancel, one_mul]
  | d => rfl

lemma g_under {P : Prop} (p : P) (i : Label) :
    g P i = if right i then Xg P d else Xg P a := by
  cases i with
  | a => rfl
  | b => exact congrArg FreeGroup.of (xeq (i := b) (j := a) p rfl)
  | c =>
    change Xg P c * (Xg P a)⁻¹ * Xg P d = Xg P d
    have h : Xg P c = Xg P a := congrArg FreeGroup.of (xeq p rfl)
    rw [h, mul_inv_cancel, one_mul]
  | d => rfl

def F (P : Prop) : FreeGroup (X P) →* FreeGroup (Y P) :=
  FreeGroup.lift (Quotient.lift (f P) (by
    intro i j h
    change i = j ∨ (P ∧ left i = left j) at h
    rcases h with rfl | ⟨p, e⟩
    · rfl
    · rw [f_under p i, f_under p j, e]))

def G (P : Prop) : FreeGroup (Y P) →* FreeGroup (X P) :=
  FreeGroup.lift (Quotient.lift (g P) (by
    intro i j h
    change i = j ∨ (P ∧ right i = right j) at h
    rcases h with rfl | ⟨p, e⟩
    · rfl
    · rw [g_under p i, g_under p j, e]))

lemma F_apply (P : Prop) (i : Label) : F P (Xg P i) = f P i := by
  unfold F Xg
  rw [FreeGroup.lift_apply_of]
  rfl

lemma G_apply (P : Prop) (i : Label) : G P (Yg P i) = g P i := by
  unfold G Yg
  rw [FreeGroup.lift_apply_of]
  rfl

def iso (P : Prop) : FreeGroup (X P) ≃* FreeGroup (Y P) := by
  refine MonoidHom.toMulEquiv (F P) (G P) ?_ ?_
  · apply FreeGroup.ext_hom
    intro u
    refine Quotient.inductionOn u ?_
    intro i
    change G P (F P (Xg P i)) = Xg P i
    rw [F_apply]
    cases i with
    | a => exact G_apply P a
    | b => exact G_apply P b
    | d => exact G_apply P d
    | c =>
      change G P (Yg P c * (Yg P d)⁻¹ * Yg P a) = Xg P c
      rw [map_mul, map_mul, map_inv, G_apply, G_apply, G_apply]
      change Xg P c * (Xg P a)⁻¹ * Xg P d * (Xg P d)⁻¹ * Xg P a = Xg P c
      rw [mul_inv_cancel_right, inv_mul_cancel_right]
  · apply FreeGroup.ext_hom
    intro u
    refine Quotient.inductionOn u ?_
    intro i
    change F P (G P (Yg P i)) = Yg P i
    rw [G_apply]
    cases i with
    | a => exact F_apply P a
    | b => exact F_apply P b
    | d => exact F_apply P d
    | c =>
      change F P (Xg P c * (Xg P a)⁻¹ * Xg P d) = Yg P c
      rw [map_mul, map_mul, map_inv, F_apply, F_apply, F_apply]
      change Yg P c * (Yg P d)⁻¹ * Yg P a * (Yg P a)⁻¹ * Yg P d = Yg P c
      rw [mul_inv_cancel_right, inv_mul_cancel_right]

lemma recover {P : Prop} {u v : Label} (hne : u ≠ v) (h : x P u = x P v) : P := by
  have hv : u = v ∨ (P ∧ left u = left v) := Quotient.exact h
  exact (hv.resolve_left hne).1

lemma color_of_eq {P : Prop} {i j : Label} (h : y P i = y P j) :
    right i = right j := by
  have hv : i = j ∨ (P ∧ right i = right j) := Quotient.exact h
  rcases hv with rfl | ⟨_, e⟩
  · rfl
  · exact e

-- Every fiber of right has just two labels. Only the labels are compared,
-- so this does not need decidable equality on either quotient.
lemma classify (i j k : Label) :
    i = j ∨ i = k ∨ j = k ∨ ¬ (right i = right j ∧ right j = right k) := by
  cases i <;> cases j <;> cases k <;>
    first
    | exact Or.inl rfl
    | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr (Or.inl rfl))
    | exact Or.inr (Or.inr (Or.inr (by decide)))

lemma decide_of_equiv (P : Prop) (e : X P ≃ Y P) : P ∨ ¬ P := by
  -- Eliminate only three existential quantifiers into a proposition.
  obtain ⟨i, hi⟩ := Quotient.exists_rep (e (x P a))
  obtain ⟨j, hj⟩ := Quotient.exists_rep (e (x P b))
  obtain ⟨k, hk⟩ := Quotient.exists_rep (e (x P c))
  change y P i = e (x P a) at hi
  change y P j = e (x P b) at hj
  change y P k = e (x P c) at hk
  rcases classify i j k with rfl | rfl | rfl | h
  · exact Or.inl (recover (u := a) (v := b) (by intro h; cases h)
      (e.injective (hi.symm.trans hj)))
  · exact Or.inl (recover (u := a) (v := c) (by intro h; cases h)
      (e.injective (hi.symm.trans hk)))
  · exact Or.inl (recover (u := b) (v := c) (by intro h; cases h)
      (e.injective (hj.symm.trans hk)))
  · refine Or.inr (fun p => h ⟨color_of_eq (P := P) ?_, color_of_eq (P := P) ?_⟩)
    · rw [hi, hj, xeq (i := a) (j := b) p rfl]
    · rw [hj, hk, xeq (i := b) (j := c) p rfl]

end ConstructiveRank

open ConstructiveRank

theorem OMA.solution : type_of% @OMA.S_mo_359195.main := by
  constructor
  · rintro X Y ⟨e⟩
    exact ⟨FreeGroup.freeGroupCongr e⟩
  · intro h P
    obtain ⟨e⟩ := h (X P) (Y P) ⟨iso P⟩
    exact decide_of_equiv P e

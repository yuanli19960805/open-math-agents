import OMAStatements.S_mo_289296

/-!
Use a countable polynomial ring A and the skew monoid algebra B of all
its ring endomorphisms acting on A. Write [g] for the monoid generator.
The coproduct of r[g] is r[g] ⊗ [g] and its counit is r.

The substitution Q sending Xᵢ to X₂ᵢ₊₁ has a family of left inverses Tᵤ
which can send the unused even variables independently to zero or one.
For a nonzero element v of a right module, v[Tᵤ] cannot vanish since
[Tᵤ][Q] = 1. Right multiplication by X₂ᵢ on v[Tᵤ] reads the i-th bit.
Hence a nonzero right module cannot have countable underlying set.
-/

namespace OMA.P_mo_289296

open OMA.S_mo_289296

-- Isolate the given module structure from the regular right action on B.
private theorem facts (A M : Type) [Ring A] [AddCommGroup M] [Module A M] (m : M) :
    (1 : A) • m = m ∧ (0 : A) • m = 0 ∧
    (∀ a b : A, (a+b) • m = a • m + b • m) ∧
    (∀ a b : A, (a*b) • m = a • b • m) :=
  ⟨one_smul A m, zero_smul A m, fun a b => add_smul a b m, fun a b => mul_smul a b m⟩

/-- Naturality against right multiplication on the regular module recovers
a single ring map from the opposite ring. Restriction of scalars is the converse. -/
private theorem criterion (B : Type) [Ring B] :
    CanTurn B ↔ Nonempty (Bᵐᵒᵖ →+* B) := by
  constructor
  · rintro ⟨T, hT⟩
    let localMod := T B
    obtain ⟨h1, h0, ha, hm⟩ := @facts Bᵐᵒᵖ B _ _ localMod 1
    have action (b : Bᵐᵒᵖ) (x : B) : b • x = (b • (1 : B)) * x := by
      let f : B →ₗ[B] B :=
        { toFun := fun z => z * x
          map_add' := fun z w => add_mul z w x
          map_smul' := fun c z => mul_assoc c z x }
      have h := hT B B f b 1
      change (b • (1 : B)) * x = b • ((1 : B) * x) at h
      rw [one_mul] at h
      exact h.symm
    exact ⟨{ toFun := fun b => b • (1 : B)
             map_one' := h1
             map_zero' := h0
             map_add' := ha
             map_mul' := fun b c => (hm b c).trans (action b _) }⟩
  · rintro ⟨φ⟩
    refine ⟨fun M _ _ => Module.compHom M φ, ?_⟩
    intro M N _ _ _ _ f b m
    exact f.map_smul (φ b) m

namespace ShiftExample
open SkewMonoidAlgebra

noncomputable section

abbrev A := MvPolynomial ℕ ℤ
abbrev G := A →+* A
abbrev B := SkewMonoidAlgebra A G

def src : A →+* B := singleOneRingHom
def atom (g : G) : B := single g 1

lemma atom_mul (g h : G) : atom g * atom h = atom (g * h) := by
  simp only [atom, single_mul_single, smul_one, mul_one]

lemma slide (g : G) (r : A) : atom g * src r = src (g r) * atom g := by
  change single g (1 : A) * single (1 : G) r = single (1 : G) (g r) * single g 1
  rw [single_mul_single, single_mul_single, one_mul, mul_one, one_mul, one_smul, mul_one]
  rfl

def shift : G := MvPolynomial.eval₂Hom MvPolynomial.C (fun i => MvPolynomial.X (2*i+1))

def retract (U : Set ℕ) : G := by
  classical
  exact MvPolynomial.eval₂Hom MvPolynomial.C
    (fun j => if j % 2 = 1 then MvPolynomial.X (j/2)
      else if j/2 ∈ U then 1 else 0)

lemma retract_shift (U : Set ℕ) : retract U * shift = 1 := by
  classical
  apply MvPolynomial.ringHom_ext
  · intro a
    change retract U (shift (MvPolynomial.C a)) = MvPolynomial.C a
    rw [shift, MvPolynomial.eval₂Hom_C, retract, MvPolynomial.eval₂Hom_C]
  · intro i
    change retract U (shift (MvPolynomial.X i)) = MvPolynomial.X i
    rw [shift, MvPolynomial.eval₂Hom_X', retract, MvPolynomial.eval₂Hom_X']
    rw [if_pos (show (2*i+1)%2 = 1 by omega), show (2*i+1)/2 = i by omega]

lemma retract_even (U : Set ℕ) (i : ℕ) [Decidable (i ∈ U)] :
    retract U (MvPolynomial.X (2*i)) = if i ∈ U then 1 else 0 := by
  classical
  rw [retract, MvPolynomial.eval₂Hom_X', if_neg (show ¬ (2*i)%2 = 1 by omega)]
  by_cases h : i ∈ U <;> simp [h]

open MulOpposite

/-- A right module would contain distinct nonzero joint eigenvectors indexed
by all subsets of ℕ. This is impossible on the countable additive group A. -/
theorem no_right : ¬ Nonempty (Module Bᵐᵒᵖ A) := by
  classical
  rintro ⟨inst⟩
  let _ : Module Bᵐᵒᵖ A := inst
  let v : Set ℕ → A := fun U => op (atom (retract U)) • (1 : A)
  have nz (U : Set ℕ) : v U ≠ 0 := by
    have t : op (atom shift) • v U = (1 : A) := by
      unfold v
      rw [← mul_smul, ← op_mul, atom_mul, retract_shift]
      change (1 : Bᵐᵒᵖ) • (1 : A) = _
      rw [one_smul]
    intro h
    rw [h, smul_zero] at t
    exact zero_ne_one t
  have bit (U : Set ℕ) (i : ℕ) :
      op (src (MvPolynomial.X (2*i))) • v U = if i ∈ U then v U else 0 := by
    unfold v
    rw [← mul_smul, ← op_mul, slide, retract_even]
    by_cases h : i ∈ U
    · rw [if_pos h, if_pos h, map_one, one_mul]
    · rw [if_neg h, if_neg h, map_zero, zero_mul, op_zero]
      exact zero_smul Bᵐᵒᵖ (1 : A)
  have inj : Function.Injective v := by
    intro U V h
    ext i
    have b := bit U i
    rw [h, bit] at b
    by_cases hu : i ∈ U <;> by_cases hv : i ∈ V <;> simp [hu, hv, nz V, (nz V).symm] at b ⊢
  have hcard : Cardinal.mk A ≤ Cardinal.mk ℕ := by simp [A]
  obtain ⟨e⟩ := hcard
  exact Function.cantor_injective (e ∘ v) (e.injective.comp inj)

def left : A →+* AddMonoid.End A where
  toFun := AddMonoid.End.mulLeft
  map_zero' := map_zero _
  map_add' := map_add _
  map_one' := by apply AddMonoidHom.ext; intro x; exact one_mul x
  map_mul' := by intro x y; apply AddMonoidHom.ext; intro t; exact mul_assoc x y t

def act : G →* AddMonoid.End A where
  toFun := fun f => f.toAddMonoidHom
  map_one' := rfl
  map_mul' := fun _ _ => rfl

def rep : B →+* AddMonoid.End A :=
  liftNCRingHom left act (by
    intro a g
    apply AddMonoidHom.ext
    intro t
    exact (map_mul g a t).symm)

lemma rep_single (g : G) (r t : A) : (rep (single g r)) t = r * g t := by
  change (liftNC left.toAddMonoidHom (fun h => act h) (single g r)) t = _
  rw [liftNC_single]
  rfl

def eps : B →+ A := AddMonoidHom.mk' (fun b => rep b 1)
  (by intro x y; rw [map_add]; rfl)

lemma eps_single (g : G) (r : A) : eps (single g r) = r := by
  change (rep (single g r)) 1 = r
  rw [rep_single, map_one, mul_one]

lemma source_apply (r t : A) : rep (src r) t = r * t := rep_single 1 r t

lemma eps_mul (b c : B) : eps (b * c) = rep b (eps c) := by
  change rep (b * c) 1 = _
  rw [map_mul]
  rfl

theorem canonical : ∃ _ : Module B A, ∀ (b : B) (r : A), b • r = eps (b * src r) := by
  refine ⟨Module.compHom A rep, ?_⟩
  intro b r
  rw [eps_mul]
  change rep b r = rep b (rep (src r) 1)
  rw [source_apply, mul_one]

def delta (b : B) : List (B × B) :=
  b.support.toList.map (fun g => (single g (b.coeff g), atom g))

variable {D : Type} [AddCommGroup D]

def pair (f : B → B → D) (b : B) := ((delta b).map (fun p => f p.1 p.2)).sum

lemma pair_def (f : B → B → D) (b : B) :
    pair f b = b.sum (fun g r => f (single g r) (atom g)) := by
  classical
  unfold pair delta
  rw [List.map_map, ← List.sum_toFinset _ (Finset.nodup_toList _), Finset.toList_toFinset]
  rfl

lemma pair_single (f : B → B → D) (hz : ∀ y, f 0 y = 0) (g : G) (r : A) :
    pair f (single g r) = f (single g r) (atom g) := by
  rw [pair_def]
  apply sum_single_index
  rw [single_zero, hz]

lemma pair_add (f : B → B → D)
    (ha : ∀ x y z, f (x + y) z = f x z + f y z) (a b : B) :
    pair f (a + b) = pair f a + pair f b := by
  simp only [pair_def]
  apply sum_add_index'
  · intro i
    rw [single_zero]
    exact (add_left_cancel (show f 0 (atom i) + f 0 (atom i) = f 0 (atom i) + 0 by
      rw [← ha, add_zero, add_zero]))
  · intro i x y
    rw [single_add, ha]

lemma src_single (r : A) (g : G) (t : A) :
    src r * single g t = single g (r * t) := by
  change single (1 : G) r * single g t = _
  rw [single_mul_single, one_mul, one_smul]

lemma counits (b : B) :
    pair (fun x y => src (eps x) * y) b = b ∧
    pair (fun x y => src (eps y) * x) b = b := by
  induction b using SkewMonoidAlgebra.induction_on' with
  | single g r =>
    constructor
    · rw [pair_single _ (by simp), eps_single, atom, src_single, mul_one]
    · rw [pair_single _ (by simp), atom, eps_single, map_one, one_mul]
  | add a b ha hb =>
    constructor
    · rw [pair_add _ (by simp [add_mul]), ha.1, hb.1]
    · rw [pair_add _ (by simp [mul_add]), ha.2, hb.2]

lemma coassoc (g : B →+ B →+ B →+ D) (b : B) :
    pair (fun x y => pair (fun a c => g a c y) x) b =
    pair (fun x y => pair (fun a c => g x a c) y) b := by
  classical
  rw [pair_def, pair_def]
  apply SkewMonoidAlgebra.sum_congr
  intro h _
  rw [pair_single _ (by simp), atom, pair_single _ (by simp)]
  rfl

variable (f : B →+ B →+ D)

def pairing : B →+ D :=
  AddMonoidHom.mk' (pair fun x y => f x y)
    (fun a b => pair_add _ (by simp) a b)

lemma scalar (r : A) (b : B) :
    pair (fun x y => f x y) (src r * b) =
    pair (fun x y => f (src r * x) y) b := by
  induction b using SkewMonoidAlgebra.induction_on' with
  | single g t =>
    rw [src_single, pair_single _ (by simp), pair_single _ (by simp), src_single]
  | add a b ha hb =>
    rw [mul_add, pair_add _ (by simp), ha, hb, pair_add _ (by simp [mul_add])]

lemma takeuchi (bal : ∀ r a b, f (src r * a) b = f a (src r * b))
    (b : B) (r : A) :
    pair (fun x y => f (x * src r) y) b =
    pair (fun x y => f x (y * src r)) b := by
  rw [pair_def, pair_def]
  apply SkewMonoidAlgebra.sum_congr
  intro h _
  rw [slide, ← bal, src_single, mul_comm (h r)]
  change f (single h (b.coeff h) * single (1 : G) r) (atom h) =
    f (single h (b.coeff h * h r)) (atom h)
  rw [single_mul_single, mul_one]
  rfl

lemma factorwise (b c : B) :
    pair (fun x y => f x y) (b * c) =
    pair (fun x y => pair (fun z t => f (x * z) (y * t)) c) b := by
  change pairing f (b * c) = _
  rw [SkewMonoidAlgebra.mul_def, SkewMonoidAlgebra.map_sum, pair_def]
  apply SkewMonoidAlgebra.sum_congr
  intro g _
  rw [SkewMonoidAlgebra.map_sum, pair_def]
  apply SkewMonoidAlgebra.sum_congr
  intro h _
  rw [single_mul_single, atom_mul]
  exact pair_single (fun x y => f x y) (by simp) _ _

lemma eval_one : pair (fun x y => f x y) 1 = f 1 1 := by
  change pair (fun x y => f x y) (single (1 : G) 1) = _
  exact pair_single (fun x y => f x y) (by simp) 1 1


theorem bialgebroid : IsLeftBialgebroid src eps delta := by
  refine ⟨?_, ?_, ?_, counits, fun C _ g _ _ => coassoc g, ?_⟩
  · exact eps_single 1 1
  · intro b c
    rw [eps_mul, eps_mul]
    change rep b (eps c) = rep b (rep (src (eps c)) 1)
    rw [source_apply, mul_one]
  · intro r b
    rw [eps_mul, source_apply]
  · intro C _ f bal
    exact ⟨(pairing f).map_add, scalar f, eval_one f, takeuchi f bal, factorwise f⟩

end
end ShiftExample
end OMA.P_mo_289296

open OMA.P_mo_289296 OMA.P_mo_289296.ShiftExample in
theorem OMA.solution : type_of% @OMA.S_mo_289296.main := by
  exact ⟨criterion, A, B, inferInstance, inferInstance, src, eps, delta,
    bialgebroid, canonical, no_right⟩

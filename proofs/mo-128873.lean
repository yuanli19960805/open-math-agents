import OMAStatements.S_mo_128873

-- Source: https://mathoverflow.net/questions/128873
-- Credit: @yuanli19960805
-- Inspired by N. Jacobson, Structure and Representations of Jordan
-- Algebras, p. 342, Exercise 1, cited in the MathOverflow answer.
-- We keep the rank-one span to handle arbitrary dimension.

namespace OMA.P_mo_128873
open OMA.S_mo_128873
variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]
variable (f : LinearMap.BilinForm F V)

-- Basic facts about the extended space and its form.
def ep : Space F V := (1, 0, 0)
def em : Space F V := (0, 0, 1)
def inc (x : Spin F V) : Space F V := (0, x, 0)
def bar (x : Spin F V) : Spin F V := (x.1, -x.2)
def unit : Spin F V := (1, 0)
def g (x y : Spin F V) : F := x.1 * y.1 - f x.2 y.2

omit [Field F] [Module F V] in
@[simp] theorem bar_bar (x : Spin F V) : bar (bar x) = x := by simp [bar]
omit [Module F V] in
@[simp] theorem bar_unit : bar (unit : Spin F V) = unit := by simp [bar, unit]
@[simp] theorem g_unit : g f unit unit = 1 := by simp [g, unit]
theorem g_symm (hs : f.IsSymm) (x y : Spin F V) : g f x y = g f y x := by
  unfold g
  rw [mul_comm, hs.eq x.2 y.2]
theorem g_bar (x y : Spin F V) : g f (bar x) y = g f x (bar y) := by simp [g, bar]

theorem g_sep (hn : f.Nondegenerate) (z : Spin F V) (hz : ∀ x, g f x z = 0) :
    z = 0 := by
  apply Prod.ext
  · simpa [g, unit] using hz unit
  · apply hn.2
    intro v
    simpa [g] using hz (0, v)

theorem form_symm (hs : f.IsSymm) (u v : Space F V) : form f u v = form f v u := by
  unfold form
  rw [hs.eq u.2.1.2 v.2.1.2]
  ring
theorem form_add (u v w : Space F V) :
    form f (u + v) w = form f u w + form f v w := by simp [form]; ring
theorem form_add' (u v w : Space F V) :
    form f u (v + w) = form f u v + form f u w := by simp [form]; ring
theorem form_smul (a : F) (u v : Space F V) :
    form f (a • u) v = a * form f u v := by simp [form]; ring
theorem form_smul' (a : F) (u v : Space F V) :
    form f u (a • v) = a * form f u v := by simp [form]; ring
theorem form_sub (u v w : Space F V) :
    form f (u - v) w = form f u w - form f v w := by simp [form]; ring
theorem form_sub' (u v w : Space F V) :
    form f u (v - w) = form f u v - form f u w := by simp [form]; ring
theorem form_sep (hn : f.Nondegenerate) (z : Space F V) (hz : ∀ x, form f x z = 0) :
    z = 0 := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simpa [form, em] using hz em
  · apply g_sep f hn
    intro x
    have ht := hz (inc x)
    simp [form, inc] at ht
    exact sub_eq_zero.mpr (sub_eq_zero.mp ht).symm
  · simpa [form, ep] using hz ep

theorem triple_formula (hs : f.IsSymm) (x y z : Spin F V) :
    triple f x y z = g f x (bar y) • z + g f (bar y) z • x - g f x z • bar y := by
  apply Prod.ext
  · simp [triple, jordan, g, bar, hs.eq z.2 y.2, hs.eq z.2 x.2, hs.eq y.2 x.2]
    ring
  · simp [triple, jordan, g, bar, hs.eq z.2 y.2]
    module

-- The associative algebra and the adjoint operation.
theorem op_one : (1 : Mat F V) ∈ operators f :=
  Submodule.subset_span (Set.mem_insert _ _)
theorem op_rank (u v : Space F V) : rankOne f u v ∈ operators f :=
  Submodule.subset_span (Set.mem_insert_of_mem _ ⟨(u, v), rfl⟩)
theorem op_mul (a : Mat F V) (ha : a ∈ operators f) (b : Mat F V)
    (hb : b ∈ operators f) : a * b ∈ operators f := by
  induction hb using Submodule.span_induction with
  | mem t ht =>
    rcases ht with rfl | ⟨⟨u, v⟩, rfl⟩
    · simpa using ha
    · have h : a * rankOne f u v = rankOne f (a u) v := by
        apply LinearMap.ext
        intro w
        exact map_smul a _ _
      rw [h]
      exact op_rank f _ _
  | zero => simp
  | add b c _ _ hb hc => rw [mul_add]; exact (operators f).add_mem hb hc
  | smul r b _ hb => rw [mul_smul_comm]; exact (operators f).smul_mem r hb

theorem adj_swap (hs : f.IsSymm) (a b : Mat F V) (h : adj f a b) : adj f b a := by
  intro u v
  rw [form_symm f hs, ← h, form_symm f hs]
theorem adj_mul (a b c d : Mat F V) (h : adj f a b) (k : adj f c d) :
    adj f (a * c) (d * b) := by
  intro u v
  rw [Module.End.mul_apply, Module.End.mul_apply, h, k]
theorem adj_add {a b c d : Mat F V} (h : adj f a b) (k : adj f c d) :
    adj f (a + c) (b + d) := by
  intro u v
  rw [LinearMap.add_apply, LinearMap.add_apply, form_add, form_add', h, k]
theorem adj_smul {a b : Mat F V} (h : adj f a b) (r : F) :
    adj f (r • a) (r • b) := by
  intro u v
  rw [LinearMap.smul_apply, LinearMap.smul_apply, form_smul, form_smul', h]
theorem adj_zero : adj f 0 0 := by intro u v; simp [form]
theorem adj_one : adj f 1 1 := by intro u v; rfl
theorem adj_rank (hs : f.IsSymm) (u v : Space F V) :
    adj f (rankOne f u v) (rankOne f v u) := by
  intro z w
  change form f (form f v z • u) w = form f z (form f u w • v)
  rw [form_smul, form_smul', form_symm f hs v z, mul_comm]
theorem adj_unique (hn : f.Nondegenerate) {a b c : Mat F V}
    (hb : adj f a b) (hc : adj f a c) : b = c := by
  apply LinearMap.ext
  intro v
  apply sub_eq_zero.mp
  apply form_sep f hn
  intro u
  rw [form_sub', ← hb, ← hc, sub_self]

def skewSpace : Submodule F (Mat F V) where
  carrier := skew f
  zero_mem' := ⟨(operators f).zero_mem, by rw [neg_zero]; exact adj_zero f⟩
  add_mem' := by
    rintro a b ⟨ha, h⟩ ⟨hb, k⟩
    exact ⟨(operators f).add_mem ha hb, by rw [neg_add]; exact adj_add f h k⟩
  smul_mem' := by
    rintro r a ⟨ha, h⟩
    exact ⟨(operators f).smul_mem r ha, by rw [← smul_neg]; exact adj_smul f h r⟩

theorem br_mem {a b : Mat F V} (ha : a ∈ skewSpace f) (hb : b ∈ skewSpace f) :
    br a b ∈ skewSpace f := by
  refine ⟨(operators f).sub_mem (op_mul f a ha.1 b hb.1) (op_mul f b hb.1 a ha.1), ?_⟩
  have h := adj_mul f _ _ _ _ ha.2 hb.2
  have k := adj_mul f _ _ _ _ hb.2 ha.2
  have mm (u v : Mat F V) : (-u) * (-v) = u * v := by
    apply LinearMap.ext
    intro z
    simp only [Module.End.mul_apply, LinearMap.neg_apply, map_neg, neg_neg]
  rw [mm] at h k
  intro u v
  rw [br, neg_sub, LinearMap.sub_apply, LinearMap.sub_apply, form_sub, form_sub', h, k]

def wedge (u v : Space F V) : Mat F V := rankOne f u v - rankOne f v u
theorem wedge_apply (u v w : Space F V) :
    wedge f u v w = form f v w • u - form f u w • v := rfl
theorem wedge_skew (hs : f.IsSymm) (u v : Space F V) : wedge f u v ∈ skewSpace f := by
  refine ⟨(operators f).sub_mem (op_rank f u v) (op_rank f v u), ?_⟩
  intro x y
  rw [wedge, neg_sub, LinearMap.sub_apply, LinearMap.sub_apply, form_sub, form_sub',
    adj_rank f hs u v, adj_rank f hs v u]

theorem bracket_wedge {a : Mat F V} (ha : adj f a (-a)) (u v : Space F V) :
    br a (wedge f u v) = wedge f (a u) v + wedge f u (a v) := by
  apply LinearMap.ext
  intro w
  have h (x : Space F V) : form f (a x) w = -form f x (a w) := by
    rw [ha, LinearMap.neg_apply]
    simpa only [neg_one_smul, neg_mul, one_mul] using form_smul' f (-1) x (a w)
  simp only [br, Module.End.mul_apply, LinearMap.sub_apply, LinearMap.add_apply,
    wedge_apply, map_sub, map_smul, h]
  module

-- The two extreme grades are wedges with the two isotropic vectors.
theorem w_swap (u v : Space F V) : wedge f u v = -wedge f v u := by
  rw [wedge, wedge, neg_sub]
theorem w_self (u : Space F V) : wedge f u u = 0 := sub_self _
theorem w_add (u v w : Space F V) :
    wedge f u (v + w) = wedge f u v + wedge f u w := by
  apply LinearMap.ext
  intro z
  rw [wedge_apply, form_add, LinearMap.add_apply, wedge_apply, wedge_apply, add_smul, smul_add]
  abel
theorem w_smul (u v : Space F V) (a : F) :
    wedge f u (a • v) = a • wedge f u v := by
  apply LinearMap.ext
  intro z
  rw [wedge_apply, form_smul, LinearMap.smul_apply, wedge_apply]
  module
theorem w_smul' (u v : Space F V) (a : F) :
    wedge f (a • u) v = a • wedge f u v := by
  rw [w_swap, w_smul, w_swap f v u, smul_neg, neg_neg]
theorem w_zero (u : Space F V) : wedge f 0 u = 0 := by
  simpa using w_smul' f u u 0

def X : Spin F V →ₗ[F] Mat F V where
  toFun x := wedge f ep (inc x)
  map_add' x y := by
    rw [show inc (x + y) = inc x + inc y by simp [inc], w_add]
  map_smul' a x := by
    rw [show inc (a • x) = a • inc x by simp [inc], w_smul]; rfl
def Y : Spin F V →ₗ[F] Mat F V where
  toFun y := wedge f em (inc (bar y))
  map_add' x y := by
    rw [show inc (bar (x + y)) = inc (bar x) + inc (bar y) by simp [inc, bar, add_comm], w_add]
  map_smul' a x := by
    rw [show inc (bar (a • x)) = a • inc (bar x) by simp [inc, bar], w_smul]; rfl

theorem X_ep (x : Spin F V) : X f x ep = 0 := by
  change wedge f ep (inc x) ep = 0
  simp [wedge_apply, form, ep, inc]
theorem X_em (x : Spin F V) : X f x em = -inc x := by
  change wedge f ep (inc x) em = _
  simp [wedge_apply, form, ep, em, inc]
theorem X_inc (x z : Spin F V) : X f x (inc z) = (-g f x z) • ep := by
  change wedge f ep (inc x) (inc z) = _
  simp [wedge_apply, form, g, ep, inc]
theorem Y_ep (y : Spin F V) : Y f y ep = -inc (bar y) := by
  change wedge f em (inc (bar y)) ep = _
  simp [wedge_apply, form, ep, em, inc]
theorem Y_em (y : Spin F V) : Y f y em = 0 := by
  change wedge f em (inc (bar y)) em = 0
  simp [wedge_apply, form, em, inc]
theorem Y_inc (y z : Spin F V) : Y f y (inc z) = (-g f (bar y) z) • em := by
  change wedge f em (inc (bar y)) (inc z) = _
  simp [wedge_apply, form, g, em, inc]

def M (x y : Spin F V) := br (X f x) (Y f y)
theorem M_ep (x y : Spin F V) : M f x y ep = g f x (bar y) • ep := by
  simp only [M, br, LinearMap.sub_apply, Module.End.mul_apply, Y_ep, X_ep, map_neg,
    X_inc, map_zero, sub_zero, neg_smul, neg_neg]
theorem M_em (hs : f.IsSymm) (x y : Spin F V) :
    M f x y em = (-g f x (bar y)) • em := by
  simp only [M, br, LinearMap.sub_apply, Module.End.mul_apply, Y_em, X_em, map_neg,
    Y_inc, map_zero, zero_sub, neg_neg, g_symm f hs (bar y) x]
theorem M_inc (x y z : Spin F V) :
    M f x y (inc z) = inc (g f (bar y) z • x - g f x z • bar y) := by
  rw [M, br, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
    Y_inc, X_inc, map_smul, map_smul, X_em, Y_ep]
  simp [inc]

theorem M_wedge (hs : f.IsSymm) (x y : Spin F V) :
    M f x y = -wedge f (inc x) (inc (bar y)) + g f x (bar y) • wedge f ep em := by
  change br (X f x) (wedge f em (inc (bar y))) = _
  have hx : X f x ∈ skewSpace f := wedge_skew f hs _ _
  rw [bracket_wedge f hx.2, X_em, X_inc, ← neg_one_smul F (inc x),
    w_smul', w_smul, w_swap f em ep, neg_one_smul F (wedge f (inc x) (inc (bar y)))]
  module

theorem abelian (hs : f.IsSymm) (x y : Spin F V) :
    br (X f x) (X f y) = 0 ∧ br (Y f x) (Y f y) = 0 := by
  have hx : X f x ∈ skewSpace f := wedge_skew f hs _ _
  have hy : Y f x ∈ skewSpace f := wedge_skew f hs _ _
  constructor
  · change br (X f x) (wedge f ep (inc y)) = 0
    rw [bracket_wedge f hx.2, X_ep, w_zero, X_inc, w_smul, w_self, smul_zero, add_zero]
  · change br (Y f x) (wedge f em (inc (bar y))) = 0
    rw [bracket_wedge f hy.2, Y_em, w_zero, Y_inc, w_smul, w_self, smul_zero, add_zero]

-- The mixed double commutators realize the spin factor triple product.
theorem mixed (hs : f.IsSymm) (x y z : Spin F V) :
    br (M f x y) (X f z) = X f (triple f x y z) ∧
    br (M f x y) (Y f z) = -Y f (triple f y x z) := by
  have hx : X f x ∈ skewSpace f := wedge_skew f hs _ _
  have hy : Y f y ∈ skewSpace f := wedge_skew f hs _ _
  have hm : M f x y ∈ skewSpace f := br_mem f hx hy
  constructor
  · change br (M f x y) (wedge f ep (inc z)) = _
    rw [bracket_wedge f hm.2, M_ep, M_inc, w_smul']
    change g f x (bar y) • X f z + X f (g f (bar y) z • x - g f x z • bar y) = _
    rw [triple_formula f hs, map_sub, map_sub, map_add]
    simp only [map_smul]
    abel
  · change br (M f x y) (wedge f em (inc (bar z))) = _
    rw [bracket_wedge f hm.2, M_em f hs, M_inc, w_smul', g_bar, bar_bar,
      ← g_bar f x z]
    have heq : g f y z • x - g f (bar x) z • bar y =
        bar (g f y z • bar x - g f (bar x) z • y) := by
      apply Prod.ext <;> simp [bar, sub_eq_add_neg, add_comm]
    rw [heq]
    change (-g f x (bar y)) • Y f z + Y f (g f y z • bar x - g f (bar x) z • y) = _
    rw [triple_formula f hs, g_symm f hs y (bar x), g_bar f x y,
      map_sub, map_sub, map_add]
    simp only [map_smul]
    module

def grades : Submodule F (Mat F V) :=
  LinearMap.range (X f) ⊔ middle (X f) (Y f) ⊔ LinearMap.range (Y f)

theorem X_mem (x : Spin F V) : X f x ∈ grades f :=
  (show LinearMap.range (X f) ≤ grades f from le_sup_left.trans le_sup_left) ⟨x, rfl⟩
theorem Y_mem (y : Spin F V) : Y f y ∈ grades f :=
  (show LinearMap.range (Y f) ≤ grades f from le_sup_right) ⟨y, rfl⟩
theorem M_mem (x y : Spin F V) : M f x y ∈ grades f :=
  (show middle (X f) (Y f) ≤ grades f from le_sup_right.trans le_sup_left)
    (Submodule.subset_span ⟨(x, y), rfl⟩)

theorem grades_skew (hs : f.IsSymm) : grades f ≤ skewSpace f := by
  refine sup_le (sup_le ?_ (Submodule.span_le.mpr ?_)) ?_
  · rintro _ ⟨x, rfl⟩
    exact wedge_skew f hs _ _
  · rintro _ ⟨⟨x, y⟩, rfl⟩
    exact br_mem f (wedge_skew f hs _ _) (wedge_skew f hs _ _)
  · rintro _ ⟨y, rfl⟩
    exact wedge_skew f hs _ _

theorem extend_wedge (u : Space F V) (hp : wedge f u ep ∈ grades f)
    (hm : wedge f u em ∈ grades f)
    (hi : ∀ x, wedge f u (inc x) ∈ grades f) (v : Space F V) :
    wedge f u v ∈ grades f := by
  have d : v = v.1 • ep + inc v.2.1 + v.2.2 • em := by simp [ep, em, inc]
  rw [d, w_add, w_add, w_smul, w_smul]
  exact (grades f).add_mem ((grades f).add_mem ((grades f).smul_mem _ hp) (hi _))
    ((grades f).smul_mem _ hm)

-- Each wedge is in the three-grade sum. This uses only the two hyperbolic
-- directions and individual vectors, with no basis or dimension argument.
theorem wedge_mem (hs : f.IsSymm) (u v : Space F V) : wedge f u v ∈ grades f := by
  have hpm : wedge f ep em ∈ grades f := by
    simpa only [M_wedge f hs, bar_unit, w_self, neg_zero, zero_add, g_unit, one_smul]
      using M_mem f unit unit
  have hp : ∀ t, wedge f ep t ∈ grades f :=
    extend_wedge f ep (by rw [w_self]; exact (grades f).zero_mem) hpm (X_mem f)
  have hm : ∀ t, wedge f em t ∈ grades f := by
    apply extend_wedge
    · rw [w_swap]; exact (grades f).neg_mem hpm
    · rw [w_self]; exact (grades f).zero_mem
    · intro x
      have h : wedge f em (inc (bar (bar x))) ∈ grades f := Y_mem f (bar x)
      rwa [bar_bar] at h
  have hi (x : Spin F V) : ∀ t, wedge f (inc x) t ∈ grades f := by
    apply extend_wedge
    · rw [w_swap]; exact (grades f).neg_mem (hp _)
    · rw [w_swap]; exact (grades f).neg_mem (hm _)
    · intro y
      have h := M_mem f x (bar y)
      rw [M_wedge f hs, bar_bar] at h
      have e := (grades f).sub_mem h ((grades f).smul_mem (g f x y) hpm)
      rw [add_sub_cancel_right] at e
      exact (grades f).neg_mem_iff.mp e
  apply extend_wedge
  · rw [w_swap]; exact (grades f).neg_mem (hp _)
  · rw [w_swap]; exact (grades f).neg_mem (hm _)
  · intro x; rw [w_swap]; exact (grades f).neg_mem (hi x _)

-- Extend the adjoint graph from rank-one operators. At the same time
-- track the skew difference in the sum of the three graded pieces.
theorem mirror (hs : f.IsSymm) (a : Mat F V) (ha : a ∈ operators f) :
    ∃ b ∈ operators f, adj f a b ∧ a - b ∈ grades f := by
  induction ha using Submodule.span_induction with
  | mem t ht =>
    rcases ht with rfl | ⟨⟨u, v⟩, rfl⟩
    · exact ⟨1, op_one f, adj_one f, by rw [sub_self]; exact (grades f).zero_mem⟩
    · exact ⟨_, op_rank f v u, adj_rank f hs u v, wedge_mem f hs u v⟩
  | zero =>
    exact ⟨0, (operators f).zero_mem, adj_zero f, by rw [sub_self]; exact (grades f).zero_mem⟩
  | add a c _ _ ha hc =>
    obtain ⟨b, hb, h, hab⟩ := ha
    obtain ⟨d, hd, k, hcd⟩ := hc
    refine ⟨_, (operators f).add_mem hb hd, adj_add f h k, ?_⟩
    rw [show a + c - (b + d) = a - b + (c - d) by abel]
    exact (grades f).add_mem hab hcd
  | smul r a _ ha =>
    obtain ⟨b, hb, h, hab⟩ := ha
    refine ⟨_, (operators f).smul_mem r hb, adj_smul f h r, ?_⟩
    rw [← smul_sub]
    exact (grades f).smul_mem r hab

theorem skew_eq (hs : f.IsSymm) (hn : f.Nondegenerate) (h2 : (2 : F) ≠ 0) :
    skew f = ↑(grades f) := by
  apply Set.Subset.antisymm
  · rintro a ⟨ha, h⟩
    obtain ⟨b, _, k, hk⟩ := mirror f hs a ha
    rw [adj_unique f hn k h, sub_neg_eq_add, ← two_smul F a] at hk
    exact (grades f).smul_mem_iff h2 |>.mp hk
  · exact fun _ h => grades_skew f hs h

theorem middle_preserves (hs : f.IsSymm) (d : Mat F V)
    (hd : d ∈ middle (X f) (Y f)) : (d ep).2.1 = 0 ∧ (d em).2.1 = 0 := by
  induction hd using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨⟨x, y⟩, rfl⟩ := ht
    change (M f x y ep).2.1 = 0 ∧ (M f x y em).2.1 = 0
    rw [M_ep, M_em f hs]
    simp [ep, em]
  | zero => simp
  | add a b _ _ ha hb => simp [ha.1, ha.2, hb.1, hb.2]
  | smul r a _ ha => simp [ha.1, ha.2]

theorem direct (hs : f.IsSymm) (x y : Spin F V) (d : Mat F V)
    (hd : d ∈ middle (X f) (Y f)) (h : X f x + d + Y f y = 0) :
    x = 0 ∧ y = 0 ∧ d = 0 := by
  obtain ⟨hp, hm⟩ := middle_preserves f hs d hd
  have hx := congrArg (fun a : Mat F V => (a em).2.1) h
  have hy := congrArg (fun a : Mat F V => (a ep).2.1) h
  have x0 : x = 0 := by simpa [X_em, Y_em, hm, inc] using hx
  have y0 : bar y = 0 := by simpa [X_ep, Y_ep, hp, inc] using hy
  have y1 : y = 0 := by
    rw [← bar_bar y, y0]
    simp [bar]
  exact ⟨x0, y1, by simpa [x0, y1] using h⟩

-- The common kernel of the negative operators is just the negative
-- isotropic line. The positive operators generate the space from it.
theorem common_kernel (hn : f.Nondegenerate) (t : Space F V)
    (h : ∀ y, Y f y t = 0) : t = t.2.2 • em := by
  have Y_apply (y : Spin F V) :
      Y f y t = ((0, -(t.1 • bar y), -g f (bar y) t.2.1) : Space F V) := by
    change wedge f em (inc (bar y)) t = _
    simp [wedge_apply, form, g, em, inc]
  have ht : t.1 = 0 := by
    have h1 := h unit
    rw [Y_apply, bar_unit] at h1
    simpa [unit] using congrArg (fun v : Space F V => v.2.1.1) h1
  have hz : t.2.1 = 0 := by
    apply g_sep f hn
    intro x
    have h1 := h (bar x)
    rw [Y_apply, bar_bar] at h1
    simpa using congrArg (fun v : Space F V => v.2.2) h1
  exact Prod.ext (by simp [em, ht]) (Prod.ext (by simp [em, hz]) (by simp [em]))

theorem centerless (hs : f.IsSymm) (hn : f.Nondegenerate) (h2 : (2 : F) ≠ 0)
    (a : Mat F V) (ha : a ∈ skew f) (hc : ∀ b ∈ skew f, br a b = 0) : a = 0 := by
  have commute (b : Mat F V) (hb : b ∈ skewSpace f) (t : Space F V) :
      a (b t) = b (a t) :=
    congrArg (fun q : Mat F V => q t) (sub_eq_zero.mp (hc b hb))
  let r := (a em).2.2
  have hm : a em = r • em := by
    apply common_kernel f hn
    intro y
    rw [← commute (Y f y) (wedge_skew f hs _ _), Y_em, map_zero]
  have hi (x : Spin F V) : a (inc x) = r • inc x := by
    have h := commute (X f x) (wedge_skew f hs _ _) em
    rw [X_em, map_neg, hm, map_smul, X_em, smul_neg, neg_inj] at h
    exact h
  have hp : a ep = r • ep := by
    have h := commute (X f unit) (wedge_skew f hs _ _) (inc unit)
    rw [hi, map_smul (X f unit), X_inc, g_unit, neg_one_smul F ep,
      map_neg, smul_neg, neg_inj] at h
    exact h
  have hr : r = 0 := by
    have h := ha.2 ep em
    rw [hp, LinearMap.neg_apply, hm] at h
    have he : r = -r := by simpa [form, ep, em] using h
    have hzero : (2 : F) * r = 0 := by
      rw [two_mul, ← sub_neg_eq_add, sub_eq_zero]
      exact he
    exact (mul_eq_zero.mp hzero).resolve_left h2
  apply LinearMap.ext
  intro t
  have d : t = t.1 • ep + inc t.2.1 + t.2.2 • em := by simp [ep, em, inc]
  rw [d, map_add, map_add, map_smul, map_smul, hp, hm, hi, hr]
  simp

theorem obstruction (ht : TKK f (skew f)) : (2 : F) ≠ 0 := by
  intro h2
  obtain ⟨_, _, _, _, _, _, hz⟩ := ht
  have hneg (r : F) : r = -r := by
    apply sub_eq_zero.mp
    rw [sub_neg_eq_add, ← two_mul, h2, zero_mul]
  have h1 : (1 : Mat F V) ∈ skew f := by
    refine ⟨op_one f, ?_⟩
    intro u v
    change form f u v = form f u (-v)
    rw [← neg_one_smul F v, form_smul', neg_one_mul]
    exact hneg _
  have h := hz 1 h1 (fun b _ => by simp [br])
  have bad := congrArg (fun b : Mat F V => (b ep).1) h
  simp [ep] at bad

end OMA.P_mo_128873

open OMA.P_mo_128873 in
theorem OMA.solution : type_of% @OMA.S_mo_128873.main := by
  intro F V _ _ _ f hs hn
  refine ⟨op_one f, op_mul f, ?_, adj_swap f hs, adj_mul f, obstruction f, ?_⟩
  · intro a ha
    obtain ⟨b, hb, h, _⟩ := mirror f hs a ha
    exact ⟨b, ⟨hb, h⟩, fun c hc => adj_unique f hn hc.2 h⟩
  · intro h2
    exact ⟨X f, Y f, skew_eq f hs hn h2, direct f hs, abelian f hs, mixed f hs,
      centerless f hs hn h2⟩

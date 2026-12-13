import OMAStatements.S_mo_180443

/-! First condition on the fixed observation history. The tower property removes
all later process disturbances. The effect of a newly received innovation is the
difference of two noiseless trajectories with identical inputs. -/

open MeasureTheory OMA.S_mo_180443

namespace MO180443

variable {Ω E U V : Type*} [m : MeasurableSpace Ω]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [MeasurableSpace V]

omit m in
private theorem history_mono (y : ℕ → Ω → V) {s t : ℕ} (h : s ≤ t) :
    history y s ≤ history y t := by
  unfold history
  exact iSup_le fun k => iSup_le fun hk =>
    le_iSup_of_le k (le_iSup_of_le (hk.trans h) le_rfl)

private theorem history_le {y : ℕ → Ω → V} (hy : ∀ t, Measurable (y t)) (s : ℕ) :
    history y s ≤ m :=
  iSup_le fun t => iSup_le fun _ => measurable_iff_comap_le.mp (hy t)

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {A : E →L[ℝ] E} {B : U →L[ℝ] E}
  {u : ℕ → U} {x w : ℕ → Ω → E} {y : ℕ → Ω → V}

private theorem noise_past (hy : ∀ t, Measurable (y t))
    (hw : ∀ t, μ[w t | history y t] =ᵐ[μ] 0) {s t : ℕ} (hst : s ≤ t) :
    μ[w t | history y s] =ᵐ[μ] 0 := by
  have ht := condExp_condExp_of_le (μ := μ) (f := w t)
    (history_mono y hst) (history_le hy t)
  exact ht.symm.trans (by simpa only [condExp_zero] using
    (condExp_congr_ae (m := history y s) (hw t)))

omit [CompleteSpace E] in
private theorem state_integrable (hx : Integrable (x 0) μ)
    (hw : ∀ t, Integrable (w t) μ)
    (hs : ∀ t, x (t + 1) =ᵐ[μ] fun ω => A (x t ω) + B (u t) + w t ω) (t : ℕ) :
    Integrable (x t) μ := by
  induction t with
  | zero => exact hx
  | succ n ih =>
    exact (integrable_congr (hs n)).mpr
      (((A.integrable_comp ih).add (integrable_const (B (u n)))).add (hw n))

private theorem estimate_step (hx : Integrable (x 0) μ)
    (hw : ∀ t, Integrable (w t) μ) (hy : ∀ t, Measurable (y t))
    (hs : ∀ t, x (t + 1) =ᵐ[μ] fun ω => A (x t ω) + B (u t) + w t ω)
    (s n : ℕ) :
    estimate μ x y s (n + 1) =ᵐ[μ] fun ω =>
      A (estimate μ x y s n ω) + B (u (s + n)) + μ[w (s + n) | history y s] ω := by
  let t := s + n
  have hi := state_integrable hx hw hs t
  have hp : Integrable (fun ω => A (x t ω) + B (u t)) μ :=
    (A.integrable_comp hi).add (integrable_const _)
  have he := (condExp_congr_ae (m := history y s) (hs t)).trans
    (condExp_add hp (hw t) (history y s))
  have ha := A.comp_condExp_add_const_comm (history_le hy s) hi (B (u t))
  filter_upwards [he, ha] with ω he ha
  change μ[x (t + 1) | history y s] ω =
    A (μ[x t | history y s] ω) + B (u t) + μ[w t | history y s] ω
  rw [he, Pi.add_apply, ← ha]

private theorem adjusted_eq (hx : Integrable (x 0) μ)
    (hw : ∀ t, Integrable (w t) μ) (hy : ∀ t, Measurable (y t))
    (hs : ∀ t, x (t + 1) =ᵐ[μ] fun ω => A (x t ω) + B (u t) + w t ω)
    (s n : ℕ) :
    estimate μ x y s n =ᵐ[μ] fun ω => adjusted A B u
      (fun t => μ[w t | history y s] ω) s n (estimate μ x y s 0 ω) := by
  induction n with
  | zero => exact Filter.EventuallyEq.rfl
  | succ n ih =>
    filter_upwards [estimate_step hx hw hy hs s n, ih] with ω he hi
    rw [he, adjusted, hi]

private theorem forecast_eq (hx : Integrable (x 0) μ)
    (hw : ∀ t, Integrable (w t) μ) (hy : ∀ t, Measurable (y t))
    (hs : ∀ t, x (t + 1) =ᵐ[μ] fun ω => A (x t ω) + B (u t) + w t ω)
    (hc : ∀ t, μ[w t | history y t] =ᵐ[μ] 0) (s n : ℕ) :
    estimate μ x y s n =ᵐ[μ] fun ω => forecast A B u s n (estimate μ x y s 0 ω) := by
  induction n with
  | zero => exact Filter.EventuallyEq.rfl
  | succ n ih =>
    have hz := noise_past hy hc (Nat.le_add_right s n)
    filter_upwards [estimate_step hx hw hy hs s n, ih, hz] with ω he hi hz
    rw [he, forecast, hi, hz, Pi.zero_apply, add_zero]

omit [CompleteSpace E] in
private theorem shifted_forecast (A : E →L[ℝ] E) (B : U →L[ℝ] E) (u : ℕ → U)
    (s n : ℕ) (v q : E) :
    forecast A B u (s + 1) n q = A (forecast A B u s n v) + B (u (s + n)) +
      A^[n] (q - (A v + B (u s))) := by
  induction n with
  | zero => simp [forecast]
  | succ n ih =>
    rw [forecast, forecast, ih, Function.iterate_succ_apply', map_add,
      show s + 1 + n = s + (n + 1) by omega]
    abel

end MO180443

open MO180443

theorem OMA.solution : type_of% @OMA.S_mo_180443.main := by
  intro Ω E U V _ _ _ _ _ _ _ _ _ _ μ _ A B C u x w z y hx hw hy hs D prior
  refine ⟨adjusted_eq hx hw hy hs, ?_⟩
  intro hc
  have hp := forecast_eq hx hw hy hs hc
  have hd (s N : ℕ) : D (s + 1) N =ᵐ[μ] fun ω =>
      A (D s N ω) + B (u (s + N)) + A^[N] (D (s + 1) 0 ω - prior s ω) := by
    filter_upwards [hp (s + 1) N, hp s N] with ω he hf
    change D (s + 1) N ω = forecast A B u (s + 1) N (D (s + 1) 0 ω) at he
    change D s N ω = forecast A B u s N (D s 0 ω) at hf
    rw [he, hf]
    exact shifted_forecast A B u s N (D s 0 ω) (D (s + 1) 0 ω)
  refine ⟨hp, hd, ?_⟩
  intro K hK s N
  filter_upwards [hd s N, hK s] with ω he hk
  rw [he, hk, add_sub_cancel_left]

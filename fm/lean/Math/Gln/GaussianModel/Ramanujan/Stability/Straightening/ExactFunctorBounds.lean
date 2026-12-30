import Gln.GaussianModel.Ramanujan.Stability.Mass
import Gln.GaussianModel.Ramanujan.Stability.Straightening.StabilityCondition
import Mathlib.Analysis.Real.Pi.Bounds

namespace RamanujanBound
open CategoryTheory Limits Real Set Slicing Straightening

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {D' : Type*} [Category D'] [Preadditive D'] [HasZeroObject D'] [HasShift D' ℤ] [∀ n : ℤ, (shiftFunctor D' n).Additive] [Pretriangulated D']
  {ρ : Slicing D} {U : D ⥤ D'} [U.CommShift ℤ] [U.IsTriangulated] {η θ a w c : ℝ} {A B E : D} {μ : D → ℝ}

namespace Slicing.Turns
variable {τ : Slicing D'}

theorem isZero_map_hi (t : ρ.Turns τ U.obj η) (h : τ.below a (U.obj E)) (l : η ≤ π / 2 := by angles) (l' : a + η ≤ θ := by angles) :
    IsZero (U.obj (ρ.hi θ E)) :=
  (((ρ.isExt θ E).map U).below₃ (θ := θ - η) (t.1 (ρ.below_lo θ E)) h.mono).isZero (t.2 (ρ.above_hi θ E))

theorem isZero_map_lo (t : ρ.Turns τ U.obj η) (h : τ.above a (U.obj E)) (l : η ≤ π / 2 := by angles) (l' : θ + η ≤ a := by angles) :
    IsZero (U.obj (ρ.lo θ E)) :=
  (t.1 (ρ.below_lo θ E)).isZero (((ρ.isExt θ E).map U).above₁ (θ := θ + η) h.mono (t.2 (ρ.above_hi θ E)))

end Slicing.Turns

theorem Straightening.Closed.and {P Q : D → Prop} (p : Closed μ P) (q : Closed μ Q) : Closed μ fun E => P E ∧ Q E where
  ext t a b := ⟨p.ext t a.1 b.1, q.ext t a.2 b.2⟩
  limit h := ⟨p.limit fun ε e => (h ε e).imp fun _ k => ⟨k.1.1, k.2⟩, q.limit fun ε e => (h ε e).imp fun _ k => ⟨k.1.2, k.2⟩⟩

theorem Straightening.Closed.comap {ν : D' → ℝ} {P : D' → Prop} (p : Closed ν P) (o : 0 < c) (l : ∀ E, ν (U.obj E) ≤ c * μ E) :
    Closed μ fun E => P (U.obj E) where
  ext t := p.ext (t.map U)
  limit h := p.limit fun ε e => by
    obtain ⟨A, a, k⟩ := h _ (div_pos e o)
    have m {A B : D} : (∃ f : A ⟶ B, ConeLE μ f (ε / c)) → ∃ f : U.obj A ⟶ U.obj B, ConeLE ν f ε :=
      fun ⟨_, k⟩ => ⟨_, (k.map U o.le l).mono (mul_div_cancel₀ _ o.ne').le⟩
    exact ⟨_, a, k.imp m m⟩

variable [IsTriangulated D] [IsTriangulated D']

namespace Stability
variable (σ : Stability D) {τ : Stability D'}

theorem re_Z : re θ (σ.Z E) = σ.proj θ E := rfl

theorem closed_below (a : ℝ) : Closed σ.mass (σ.below a) :=
  ⟨IsExt.below₂, fun h => σ.below_of_approx fun ε e => (h ε e).imp fun _ k => ⟨k.1.mono, k.2⟩⟩

theorem closed_above (a : ℝ) : Closed σ.mass fun E => ∀ b < a, σ.above b E :=
  ⟨fun t h k b l => t.above₂ (h b l) (k b l), fun h _ => σ.above_of_approx fun ε e => (h ε e).imp fun _ k => ⟨k.1 _ (by angles), k.2⟩⟩

theorem proj_le_of_thin (h : σ.Between (θ - w) (θ + w) E) (a : ℝ) : σ.proj a E ≤ (cos (θ - a) + w) * σ.mass E := by
  have := le_of_abs_le ((abs_re_le (θ := a)).trans (σ.norm_Z_sub_le h))
  rw [sub_eq_add_neg, re_add, re_neg, re_polar, re_Z] at this
  linarith

theorem proj_lo_le (t : IsExt A E B) (h : σ.below (a + π) A) (k : σ.above (a - π) B) : σ.proj (a + π / 2) (σ.lo a E) ≤ σ.proj (a + π / 2) A := by
  have c := σ.cuts a A
  obtain ⟨W, u, v⟩ := c.1.assoc t
  have p := σ.proj_nonneg (θ := a + π / 2) (h.between_hi a).mono
  have q := σ.proj_nonneg (θ := a + π / 2 - π) ((v.above₂ c.3.mono k).between_lo a).mono
  rw [proj_sub_pi] at q
  linarith [σ.proj_additive (a + π / 2) c.1, σ.proj_additive (a + π / 2) (u.lo_of_below c.2).1]

variable {σ}

theorem rk_le_map (t : σ.Turns τ U.obj η) (l : η ≤ π) (z : ∀ E, σ.Z E = τ.Z (U.obj E)) (θ : ℝ) (E : D) : σ.rk θ E ≤ τ.rk θ (U.obj E) := by
  have k (a b) (e : b = a + π / 2) : τ.proj b (τ.lo a (U.obj E)) ≤ σ.proj b (σ.lo a E) := by
    rw [← σ.re_Z, z, e]
    exact τ.proj_lo_le ((σ.isExt a E).map U) (t.1 (σ.below_lo a E)).mono (t.2 (σ.above_hi a E)).mono
  have := k (θ + π / 2) (θ + π) (by ring)
  simp only [proj_add_pi, rk_eq_sub] at this ⊢
  linarith [k (θ - π / 2) θ (by ring)]

theorem mass_le_map (t : σ.Turns τ U.obj η) (l : η ≤ π / 2) (z : ∀ E, σ.Z E = τ.Z (U.obj E)) (E : D) : σ.mass E ≤ τ.mass (U.obj E) := by
  simpa [integral_rk] using MeasureTheory.integral_mono (σ.integrable_rk E) (τ.integrable_rk _) fun θ => rk_le_map t (by angles) z θ E

theorem mass_map_le (t : σ.Turns τ U.obj η) (l : η ≤ 1) (z : ∀ E, σ.Z E = τ.Z (U.obj E)) (E : D) : τ.mass (U.obj E) ≤ 2 * σ.mass E := by
  have := σ.mass_le_of_turns (c := 1) (fun _ _ _ t => t.map U) (t.mono l) ⟨zero_le_one, by linarith [pi_gt_three]⟩
    (fun E => by simpa [z] using σ.norm_Z_le E) E
  nlinarith [one_sub_sq_div_two_le_cos (x := 1), τ.mass_nonneg (U.obj E)]

end Stability

namespace Straightening.Sketch
variable {S : Sketch D} (W : ∀ θ, S.Window θ)

theorem raises : S.ρ.Raises (stability W) id S.φ := fun θ _ h =>
  Stability.below_of_forall_gt _ fun a _ => ((turns W (β := a - θ) (by angles)).1 h).mono

theorem le_mass (E : D) : S.μ E * cos S.φ ≤ (stability W).mass E := by
  obtain ⟨p, _, _⟩ := S.gap_spec
  have c : 0 < cos S.φ := cos_pos_of_mem_Ioo ⟨by angles, by angles⟩
  have c' : 0 < cos (S.φ + S.gap) := cos_pos_of_mem_Ioo ⟨by angles, by angles⟩
  have := le_of_small (f := fun _ => S.μ E * cos S.φ * cos (S.φ + S.gap)) (g := fun w => (cos (S.φ + S.gap) + w) * (stability W).mass E) p
    fun w x y => (stability W).le_mass_of_thin (φ := fun E => S.μ E * cos S.φ * cos (S.φ + S.gap)) x
      (fun _ _ _ _ t => by grw [S.isNorm.le_add t.1]; linarith) (fun θ E h =>
        (High.le_re h.1 (Low.below h.2 (by angles)) (by angles) (by angles)).trans
          (((stability W).proj_le_of_thin (θ := θ) (w := w) h.mono _).trans_eq (by rw [sub_add_cancel_left, cos_neg]))) E
  exact le_of_mul_le_mul_right (by linarith) c'

end Straightening.Sketch
end RamanujanBound

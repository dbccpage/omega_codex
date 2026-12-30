import Gln.GaussianModel.SteinbergRankThree.Coordinates.Values.Steps
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Values.ThinFilter

noncomputable section

namespace SteinbergRankThree.Coordinates
open Filter Topology GaussianFoundations GaussianFoundations.Galois Maass Maass.Adic Half Set

variable [Datum] {F : Type} [NontriviallyNormedField F] [NormedAlgebra ℚ_[ℓ] F] [IsUltrametricDist F] {σ : Scale} {K : Lin} [Tensor K] [Complete K]
  [IsRich K] (p : Pattern K) (𝒜 : Adic σ F K) {z : Fin 3 → F} {B ε τ : ℝ} {β : Addr → ℝ} {S : Set Site}

omit [IsUltrametricDist F] [IsRich K] in
variable {𝒜} in
theorem step_congr {F' : Type} [NontriviallyNormedField F'] [NormedAlgebra ℚ_[ℓ] F'] {𝒜' : Adic σ F' K} {z' w w' M M'}
    (h : ∀ β Y, IsThickness β → (count 𝒜 z w (insert ⟨0, β, Y⟩ M) = count 𝒜 z w M ↔ count 𝒜' z' w' (insert ⟨0, β, Y⟩ M') = count 𝒜' z' w' M')) :
    step 𝒜 z w M = step 𝒜' z' w' M' :=
  congrArg sInf <| Set.ext fun Y => exists_congr fun β => and_congr_right fun b => and_congr_right' (h β Y b)

namespace Pattern

variable {p} in
theorem IsThin.excess_stepAt_le_readingAt (h : p.IsThin B ε β) (hz : HasBoundedDistortion z B) (ζ) (t : ε ≤ τ) (Y) :
    exc (p.stepAt 𝒜 z ζ (τ - ε)) Y ≤ p.readingAtParameter 𝒜 z ζ τ β Y :=
  (h.margin (sub_nonneg.2 t) (sub_add_cancel ..).le ζ).exc_step_le_reading 𝒜 hz Y

variable {p} in
theorem IsThin.readingAt_le_excess_stepAt (h : p.IsThin B ε β) (hz : HasBoundedDistortion z B) (ζ) (t : 0 ≤ τ) (Y) :
    p.readingAtParameter 𝒜 z ζ τ β Y ≤ exc (p.stepAt 𝒜 z ζ (τ + ε)) Y := (h.margin t le_rfl ζ).reading_le_exc_step 𝒜 hz Y

variable (hz : LinearIndependent ℚ_[ℓ] z) (ζ : Fin 3 → F)
include hz

theorem stepAt_le {q : Pattern K} {τ'} (d : p.degreeAt τ ≤ q.degreeAt τ')
    (h : ∀ b, ∃ a, p.sub a ≤ q.sub b ∧ ∀ u, q.thickAt τ' b u ≤ max (p.thickAt τ a u) 0) : p.stepAt 𝒜 z ζ τ ≤ q.stepAt 𝒜 z ζ τ' :=
  step_mono 𝒜 hz (p.degreeAt_pos τ) (p.isProblem ..) (q.isProblem ..) (forall_mem_range.2 fun b => let ⟨a, s, t⟩ := h b; ⟨_, ⟨a, rfl⟩, rfl, t, s⟩) d

theorem stepAt_mono : Monotone (p.stepAt 𝒜 z ζ) := fun _ _ l =>
  p.stepAt_le 𝒜 hz ζ (p.degreeAt_mono l) fun a => ⟨a, le_rfl, fun u => le_max_of_le_left (p.thickAt_anti l a u)⟩

theorem on_stepAt (o : ∀ a, On S (p.sub a)) (τ) : On S (p.stepAt 𝒜 z ζ τ) := on_step 𝒜 hz (p.degreeAt_pos τ) (p.isProblem τ ζ) (forall_mem_range.2 o)

theorem hasIntegral : p.label.HasIntegral (p.stepAt 𝒜 z ζ) (p.valueOver 𝒜 z ζ) :=
  let ⟨_, _, _, _, d, a, b⟩ := p.apart
  Label.hasIntegral_of_monotone (p.stepAt_mono 𝒜 hz ζ) fun τ => b.off_of_disjoint d (p.on_stepAt 𝒜 hz ζ a τ)

theorem on_valueOver (o : p.In (On S)) : On S (p.valueOver 𝒜 z ζ) := (p.hasIntegral 𝒜 hz ζ).mem (On.closed S) o.label (p.on_stepAt 𝒜 hz ζ o.sub)

theorem map_stepAt {K' : Lin} [Tensor K'] [Complete K'] (j : SitedFieldEmbedding K K') (τ) : j (p.stepAt 𝒜 z ζ τ) = (p.map j).stepAt (𝒜.map j) z ζ τ :=
  (map_step 𝒜 j hz (p.degreeAt_pos τ) (p.isProblem τ ζ)).trans (congrArg _ (range_comp ..).symm)

theorem map_valueOver {K' : Lin} [Tensor K'] [Complete K'] (j : SitedFieldEmbedding K K') : j (p.valueOver 𝒜 z ζ) = (p.map j).valueOver (𝒜.map j) z ζ := by
  have := (p.hasIntegral 𝒜 hz ζ).image j
  simp only [p.map_stepAt 𝒜 hz] at this; exact this.eq.symm

theorem stepAt_smul {c : F} (hc : c ≠ 0) : p.stepAt 𝒜 (c • z) (c • ζ) = p.stepAt 𝒜 z ζ := funext fun τ => step_congr fun β Y => by
  have k {M} (h) := count_smul 𝒜 (z := z) (w := p.degreeAt τ) (M := M) h hc
  intro b; rw [← k (p.isProblem τ ζ), ← k ((p.isProblem τ ζ).insert (μ := ⟨0, β, Y⟩) b)]
  simp only [image_insert_eq, problem, ← range_comp', smul_zero]

theorem valueOver_smul {c : F} (hc : c ≠ 0) : p.valueOver 𝒜 (c • z) (c • ζ) = p.valueOver 𝒜 z ζ := congrArg p.label.integral (p.stepAt_smul 𝒜 hz ζ hc)

theorem stepAt_rename (g : Addrˣ) (u) (a : D) : (p.pull g (u + addr a * g)).stepAt 𝒜 z (ζ + site z (matL a)) = (p.pull g u).stepAt 𝒜 z ζ :=
  funext fun τ => step_congr fun β Y _ => by
    let μ (b : Fin p.n) : Mark F K := ⟨ζ, fun x => p.thickAt τ b (x * g + u), p.sub b⟩
    have e : (p.pull g (u + addr a * g)).problem τ (ζ + site z (matL a)) =
        range fun b => ⟨ζ + site z (matL a), fun x => (μ b).thick (x + addr a), p.sub b⟩ := by
      simp only [μ, add_mul, add_assoc, add_comm (addr a * g) u]; rfl
    have h := count_rename 𝒜 (z := z) (w := p.degreeAt τ) μ (fun _ => a) univ
    have k := count_rename 𝒜 (z := z) (w := p.degreeAt τ) (Option.elim · ⟨0, β, Y⟩ μ) (Option.elim · 0 fun _ => a) univ
    simp only [image_univ, Option.range_eq, Option.elim, map_zero, add_zero] at h k
    rw [e]; exact Eq.congr k h

theorem valueOver_rename (g : Addrˣ) (u) (a : D) :
    (p.pull g (u + addr a * g)).valueOver 𝒜 z (ζ + site z (matL a)) = (p.pull g u).valueOver 𝒜 z ζ :=
  congrArg p.label.integral (p.stepAt_rename 𝒜 hz ζ g u a)

theorem stepAt_units (δ : Dˣ) : (p.translate (unitAddr δ)).stepAt 𝒜 (site z (matL δ)) ζ = p.stepAt 𝒜 z ζ := funext fun τ => by
  let f (μ : Mark F K) : Mark F K := ⟨μ.shift, fun u => μ.thick (u * addr δ), μ.sub⟩
  have d : (p.translate (unitAddr δ)).degreeAt τ = p.degreeAt τ / modulus (unitAddr δ) := by
    simp [translate, Real.exp_neg, Real.exp_log (modulus_pos _), inv_mul_eq_div]
  have e : (p.translate (unitAddr δ)).problem τ ζ = f '' p.problem τ ζ := by
    refine .trans ?_ (range_comp f _)
    refine congrArg range (funext fun a => Mark.ext rfl (funext fun x => ?_) rfl)
    show Real.exp 0 * p.height * (p.thick a (x * addr δ + 0) - _) = _
    rw [Real.exp_zero, one_mul, add_zero]; rfl
  have k {M} (h : IsProblem M) : count 𝒜 _ _ (f '' M) = _ := count_units 𝒜 hz (p.degreeAt_pos τ) h δ
  have k {β} (Y) (b : IsThickness β) := (Eq.congr (k ((p.isProblem τ ζ).insert (μ := ⟨0, β, Y⟩) b)) (k (p.isProblem τ ζ))).trans
    (div_left_inj' (pow_pos (modulus_pos _) 3).ne')
  simp only [image_insert_eq] at k
  rw [stepAt, d, e]
  refine congrArg sInf (Set.ext fun Y => ⟨fun ⟨β, b, q, h⟩ => ?_, fun ⟨β, b, q, h⟩ => ⟨_, b.comp_mul (unitAddr δ), by simpa, (k Y b).2 h⟩⟩)
  have c := b.comp_mul (unitAddr δ)⁻¹
  exact ⟨_, c, by simpa, (k Y c).1 (by simpa only [f, ← val_unitAddr, Units.mul_inv_cancel_right] using h)⟩

theorem valueOver_units (δ : Dˣ) : (p.translate (unitAddr δ)).valueOver 𝒜 (site z (matL δ)) ζ = p.valueOver 𝒜 z ζ :=
  congrArg p.label.integral (p.stepAt_units 𝒜 hz ζ δ)

end SteinbergRankThree.Coordinates.Pattern

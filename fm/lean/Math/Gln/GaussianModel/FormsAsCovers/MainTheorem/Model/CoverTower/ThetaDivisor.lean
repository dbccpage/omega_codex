import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Base.EffectiveThetas

noncomputable section
namespace FormsAsCovers.Summit.Cover
open GaussianFoundations GaussianFoundations.Integers Grand FormsAsCovers.Graph FormsAsCovers.Period FormsAsCovers.Powers.Bands FormsAsCovers.Close FormsAsCovers.Cover FormsAsCovers.Cover.Link FormsAsCovers.Cover.GraphMeasures Real Filter Topology MeasureTheory NumberField
open Grand.Limit (Divisors units)
open FormsAsCovers.Period.Fast (incl)

variable {L L' : Lin} [World L] [Arith L] [World L'] [GaussianFoundations.Sheaves L'] [GaussianFoundations.Places L'] {Z : GaussianFoundations.Flow} {N : Integers.Cover (thetaCode L) Z} {R : Realisation N L'}
  {n : ℕ} [HasField n] {Γ : LanglandsGroupTheory.Labels N (Fld n)} {θ ψ : flow Γ → ℝ} {Θ : ℝ → ℝ} {ε : ℝ} {𝓕 : Set (flow Γ → ℝ)} {𝔼 : Submodule ℝ (Triple L' Z)}
variable [NeZero n] [IsGauss (Fld n)] [IsPrincipalIdealRing (𝓞 (Fld n))] [RankOne n] {P : Type} [Divisors P] {c : P → Chain n} {τ : P → (Z → ℝ) →ₗ[ℝ] ℝ}
  {w : P → Triple L' Z →ₗ[ℝ] ℝ}

variable (c) in
def IsTight {Y : GaussianFoundations.Flow} (τ : P → (Y → ℝ) →ₗ[ℝ] ℝ) (ψ : Y → ℝ) (ε : ℝ) (u : P → ℝ) (a b : ℝ) : Prop := letI E (p) := u p + (a * (c p).z + b * (c p).mirror.z)
  0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ E ∧ |b - ∫ y, ψ y| ≤ ε ∧ ∃ e, ∃ b' ≤ ε, IsThetaClass c e b' ∧ ∃ θ ∈ mild Y, ∀ p, (c p).z = 0 → e p = τ p θ ∧ τ p ψ ≤ E p ∧ E p ≤ τ p ψ + e p

theorem AreOrders.exists_tight (h : AreOrders R Γ 𝔼 c τ w) (half : IsHalf Γ.group) (r : Ready R (trueEquationBands R n 𝔼) 𝓕 Θ)
    (wide : ∃ Ω ∈ trueEquationBands R n 𝔼 ⊓ (mild _).map (profileDivisor Γ), IsTheta R.curve.square Ω ∧ ∀ u ∈ Γ.group, slow Z 1 u ≤ Ω u) (a : Profile ψ) (e : 0 < ε) :
    ∃ f ∈ trueEquationBands R n 𝔼, profileDivisor Γ ψ ≤ f ∧
      IsTight c (τ · ∘ₗ profileDivisor Γ) ψ ε (fun p => w p (f, 0, 0) - (Rules.mass f * (c p).z + Rules.comass f * (c p).mirror.z)) (Rules.mass f) (Rules.comass f) := by
  have key {f} (m : f ∈ trueEquationBands R n 𝔼) (pos : 0 ≤ f) : IsThetaClass c (w · (f, 0, 0)) (Rules.comass f) :=
    let ⟨u, unit, e⟩ := h.exists_unit m
    ⟨(h.nonneg · m pos), integral_nonneg fun u => mul_nonneg (Z.exp_pos u).le (pos u), Rules.mass f, integral_nonneg pos,
      Set.mem_of_eq_of_mem (funext fun p => by linarith [e p]) unit⟩
  have above {θ} (m co) := GraphMeasures.Covers.exists_comass (R := R) (Θ := Θ) (θ := θ) (𝓔 := trueEquationBands R n 𝔼 ⊓ (mild _).map (profileDivisor Γ))
    ⟨r.1, fun m => ⟨⟨(r.signed m).1.mem, _, mem_mild_of_weightDominated (r.signed m).2, rfl⟩, (r.signed m).2⟩,
    r.fast, r.pos, fun j => ⟨⟨(r.bump j).1, _, fast_mild (r.fast.move j)⟩, (r.bump j).2⟩, wide⟩ inf_le_left half m co (half_pos e)
  obtain ⟨⟨f, x, l, near⟩, g, y, k, near'⟩ := And.intro (above (mem_weightDominated a) a.2) (above (neg_mem (mem_weightDominated a)) a.2.neg)
  obtain ⟨named, θ, m, eq⟩ := add_mem x y
  rw [integral_neg'] at near'
  have pos : 0 ≤ f := l.trans' (by simpa using profileDivisor_mono (Γ := Γ) (φ := 0) a.1)
  refine ⟨f, x.1, l, ?_⟩
  simp only [IsTight, sub_add_cancel]
  refine ⟨integral_nonneg pos, (key x.1 pos).2.1, (key x.1 pos).1, by linarith, _, _, ?_, key named (by simpa using add_le_add l k), θ, m, fun p z => ?_⟩
  · rw [show Rules.comass (f + g) = Rules.comass f + Rules.comass g by simpa [Triple.deg₂] using (hasDegrees_of_mem x.1.1).deg₂_add (hasDegrees_of_mem y.1.1)]; linarith [le_of_abs_le near, le_of_abs_le near']
  obtain ⟨s, e⟩ := h.spreads p z
  have := s.le (neg_mem (mem_weightDominated a)) y.1 k
  simp only [← e _ named, ← e _ x.1, LinearMap.comp_apply, eq, map_add, map_neg] at this ⊢
  exact ⟨trivial, s.le (mem_weightDominated a) x.1 l, by linarith⟩

end FormsAsCovers.Summit.Cover

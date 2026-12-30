import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.HasPresentations
import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.DimensionContinuity
import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.RelationContinuityPrice

noncomputable section
namespace RankTwoForms.Heights.Complete
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Component Points Filter Topology MeasureTheory Set

section
variable {φ : Lattices.Lat → ℝ} {ψ : Level} {x : ℝ}

theorem integral_sub_sq_le (t : Descent.IsType φ) (h : ∀ z, |ψ z - φ z| ≤ x) (χ : Level) : ∫ z, (χ z - ψ z) ^ 2 ≤ 2 * (∫ z, (χ z - φ z) ^ 2) + 2 * x ^ 2 := by
  obtain ⟨C, b⟩ := ((χ.bdd id).sub t.bdd).pow 2
  have i : Integrable fun z => 2 * (χ z - φ z) ^ 2 := .const_mul (.of_bound ((χ.measurable.sub t.measurable).pow_const 2).aestronglyMeasurable C (.of_forall b)) 2
  refine (integral_mono (χ.integrable_comp₂ ψ fun a b => (a - b) ^ 2) (i.add (integrable_const (2 * x ^ 2))) fun z => ?_).trans_eq
    (by simp [integral_add i (integrable_const _), integral_const_mul])
  have := sq_le_sq' (abs_le.1 (h z)).1 (abs_le.1 (h z)).2
  simp only [Pi.add_apply]; linarith [sq_nonneg (χ z + ψ z - 2 * φ z)]

theorem integral_sq_le (t : Descent.IsType φ) (b : ∀ z, |φ z| ≤ 1 / 2) (h : ∀ z, |ψ z - φ z| ≤ x) (o : x ≤ 1) :
    ∫ z, ψ z ^ 2 ≤ (∫ z, φ z ^ 2) + 2 * x ∧ ∫ z, φ z ^ 2 ≤ 1 / 4 := by
  have sq (z) : φ z ^ 2 ≤ 1 / 4 := by linarith [sq_le_sq' (abs_le.1 (b z)).1 (abs_le.1 (b z)).2]
  have i : Integrable fun z => φ z ^ 2 := .of_bound (t.measurable.pow_const 2).aestronglyMeasurable (1 / 4) (.of_forall fun z => by simpa using sq z)
  refine ⟨(integral_mono (ψ.integrable_comp (· ^ 2)) (i.add (integrable_const (2 * x))) fun z => ?_).trans_eq 
    (by simp [integral_add i (integrable_const _)]),
    (integral_mono i (integrable_const _) sq).trans_eq (by simp)⟩
  have := abs_le.1 (h z); have := abs_le.1 (b z)
  simp only [Pi.add_apply]; nlinarith

end

variable {Ω E K : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] [Tensor K] [ValuedField K] {S : GenericSurface Ω}
  {j : SitedFieldEmbedding S.const.lin E} (𝒮 : Sizes S j) (emb : Posn → SitedFieldEmbedding E K) {f : SitedFieldEmbedding S.const.lin K} {Q : Sample S f} {𝓢 : Surface K Q.P} (𝓕 : Frames 𝓢) (𝔭 : Complete.Pads S)

def IsPresentedWithBoundedSize (m : ℕ) (δ ε H : ℝ) (Ψ : ℕ → K.Sub (Unit ⊕ Unit)) : Prop := ∃ (Φ : Fin m → E.Sub (Unit ⊕ Unit)) (ξ : Posn) (ℓ v θ : ℝ) (O : Set Posn),
  (∀ n, 𝒮.BothSizesLeCost (H * ℓ) (Φ n)) ∧ 1 ≤ H * ℓ ∧ |ξ.1| ≤ 1 ∧ ℓ ∈ Ioc 0 (volOf 2⁻¹) ∧ 0 < v ∧ δ ≤ θ ∧ MeasurableSet O ∧ (1 - ε) * ℓ < volume.real (O ∩ boxAt ξ ℓ) ∧ ∀ u ∈ O,
    FinModule.Alike 𝔭.sites (ε * δ * v) (.presented θ v fun n : Option (Fin m) => n.elim ⊥ (emb u <| Φ ·)) (.presented θ v fun n : Option (Fin m) => n.elim ⊥ (Ψ ·))

structure Stage (η v ε θ r : ℝ) (m : ℕ) (V : ℕ → Space K Q.P) (τ : Kind) (μ : ℝ) (Λ : ℕ → ℝ) (Ψ : ℕ → K.Sub (Unit ⊕ Unit)) : Prop where
  vol : τ.Valid ∧ 𝓕.vol τ = μ * r ^ 2 ∧ μ ∈ Icc v 2
  raise : 𝓕.vol (τ.raise θ) ≤ (μ + ε) * r ^ 2
  add {ζ} : ζ ∈ Icc 0 (η / 4) → 𝓕.vol ((τ + ⟨ζ * r ^ 2, ζ, 0, ζ⟩).raise θ) ≤ (μ + (8 * ζ / η + ε)) * r ^ 2
  alike {k e} : k ≤ m → ε ≤ e → letI x := FinModule.presented θ (μ * r ^ 2) fun n : Option (Fin k) => n.elim ⊥ (Ψ ·)
    IsPresentedWithBoundedSize 𝒮 emb 𝔭 k θ e (r ^ (2 + ε)) Ψ ∧ ∀ᶠ y in 𝓕.complete τ, Off 𝔭.sites y →
      FinModule.Alike 𝔭.sites (e * θ * (μ * r ^ 2)) (y.1.module 𝓢 (fun n : Fin k => V n) (τ.k + θ) (·.elim (4 * r ^ 2) (Λ · * r ^ 2)) y.2) x

variable {𝒮 emb 𝓕 𝔭} [Counted 𝓢]

theorem Frames.Steady.near {r η B h C C' n μ θ δ : ℝ} {ψ χ : Level} (s : 𝓕.Steady r η B h C n μ ψ) (r1 : 1 ≤ r) (p : 0 < θ) (e : h = 4 * θ) (η0 : 0 < η) (o : θ ≤ 1 / 2)
    (big : 4 ≤ C) (small : 56 * h / η ≤ δ) (c : Centred B χ) (d : ∫ x, (χ x - ψ x) ^ 2 < (h / 2) ^ 2) (m : C' ∈ Icc (C / 2) (2 * C)) :
    letI σ := Kind.far r C' n χ; letI τ := Kind.far r (8 * C) (n + h) ψ
    σ.Valid ∧ 𝓕.Below σ τ ∧ 𝓕.dim τ θ - 𝓕.dim σ θ ≤ δ * r ^ 2 ∧ 𝓕.vol (σ.raise θ) ≤ μ * r ^ 2 ∧ (μ - δ) * r ^ 2 ≤ 𝓕.vol σ ∧
      ∀ t ∈ Icc (-(2 * θ)) 0, |𝓕.dim (σ.raise t) θ - μ * r ^ 2| ≤ δ * r ^ 2 := by
  obtain ⟨_, _⟩ := m; have t := Kind.near_far r C' n χ
  have pos : 0 ≤ h / η * r ^ 2 := by rw [e]; positivity
  replace small := mul_le_mul_of_nonneg_right small (sq_nonneg r)
  obtain ⟨v, b, low⟩ := s.below c d (t.mono r1)
  obtain ⟨v', b', -⟩ := s.below c d ((t.raise r1 p.le).mono r1)
  have top := (𝓕.dim_le_vol s.valid p).trans (s.above ⟨le_rfl, by positivity⟩ (((Kind.near_far ..).raise r1 p.le).mono r1))
  simp only [mul_zero, zero_add, mul_div_assoc] at top low small
  refine ⟨v, b, by linarith [𝓕.vol_le v p], s.vol ▸ b'.vol_le v', by linarith, fun x m => ?_⟩
  obtain ⟨v, -, low⟩ := s.below c d ((t.lower r1 m).mono r1)
  obtain ⟨v', b', -⟩ := s.below c d (((t.lower r1 m).raise r1 p.le).mono r1)
  rw [mul_div_assoc] at low
  exact abs_le.2 ⟨by linarith [𝓕.vol_le v p], by linarith [𝓕.dim_le_vol v p, b'.vol_le v', s.vol]⟩

theorem exists_presentation {m : ℕ} {τ : Kind} {V : ℕ → Space K Q.P} {Λ : ℕ → ℝ} {Λ₀ θ v ε H ℓ : ℝ} {ξ : Posn} {O : Set Posn} {Φ : Fin m → E.Sub (Unit ⊕ Unit)} (valid : τ.Valid)
    (p : 0 < θ) (q : 0 < v) (small : ε ∈ Ioc 0 1) (costs : ∀ n, 𝒮.BothSizesLeCost (H * ℓ) (Φ n)) (one : 1 ≤ H * ℓ) (hξ : |ξ.1| ≤ 1) (hℓ : ℓ ∈ Ioc 0 (volOf 2⁻¹)) (meas : MeasurableSet O)
    (most : (1 - ε) * ℓ < volume.real (O ∩ boxAt ξ ℓ)) (h : ∀ u ∈ O, ∀ᶠ y in 𝓕.complete τ, Off 𝔭.sites y → FinModule.Alike 𝔭.sites (ε * θ * v)
      (y.1.module 𝓢 (fun n : Fin m => V n) (τ.k + θ) (·.elim Λ₀ (Λ ·)) y.2) (.presented θ v fun n => n.elim ⊥ (emb u <| Φ ·))) :
    ∃ Ψ, ∀ {k e}, k ≤ m → 2 * ε ≤ e → IsPresentedWithBoundedSize 𝒮 emb 𝔭 k θ e H Ψ ∧ ∀ᶠ y in 𝓕.complete τ, Off 𝔭.sites y → FinModule.Alike 𝔭.sites (e * θ * v)
      (y.1.module 𝓢 (fun n : Fin k => V n) (τ.k + θ) (·.elim Λ₀ (Λ ·)) y.2) (.presented θ v fun n : Option (Fin k) => n.elim ⊥ (Ψ ·)) := by
  obtain ⟨u, good, -⟩ := nonempty_of_measureReal_ne_zero ((mul_nonneg (sub_nonneg.2 small.2) hℓ.1.le).trans_lt most).ne'
  refine ⟨Function.extend Fin.val (emb u <| Φ ·) ⊥, fun {k e} l o => ?_⟩
  have ext (n : Fin k) : Function.extend Fin.val (emb u <| Φ ·) ⊥ n.1 = _ := Fin.val_injective.extend_apply _ _ (n.castLE l)
  have le : ε ≤ e := by linarith [small.1]
  have : (𝓕.complete τ ⊓ 𝓟 (Off 𝔭.sites)).NeBot := 𝓕.neBot_off valid 𝔭.countable
  refine ⟨⟨(Φ <| ·.castLE l), ξ, ℓ, v, θ, O, fun _ => costs _, one, hξ, hℓ, q, le_rfl, meas, most.trans_le' (by gcongr; exact hℓ.1.le), fun u' good' => ?_⟩,
    (h u good).mono fun y a off => ?_⟩
  · obtain ⟨y, a, b⟩ := ((eventually_inf_principal.2 (h u' good')).and (eventually_inf_principal.2 (h u good)) : ∀ᶠ _ in _ ⊓ 𝓟 {y | Off _ y}, _).exists
    convert ((a.symm.trans b 𝔭.countable).comp (Option.map (Fin.castLE l))).mono (by nlinarith [mul_pos p q] : _ ≤ e * θ * v) using 1 <;>
      refine congrArg (FinModule.mk _ · _) (funext ?_) <;> rintro (_ | n) <;> try rfl
    simp [ext]
  · convert ((a off).comp (Option.map (Fin.castLE l))).mono (by gcongr : _ ≤ e * θ * v) using 1 <;>
      refine congrArg (FinModule.mk _ · _) (funext ?_) <;> rintro (_ | n) <;> try rfl
    simp [ext]

end RankTwoForms.Heights.Complete

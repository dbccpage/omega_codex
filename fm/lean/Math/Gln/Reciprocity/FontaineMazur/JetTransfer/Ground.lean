import Gln.Reciprocity.FontaineMazur.JetTransfer.Main
import Gln.Reciprocity.FontaineMazur.JetTransfer.ExactContact.TypicalCurves
import Gln.Reciprocity.FontaineMazur.JetTransfer.Line.Main
import Gln.Reciprocity.FontaineMazur.CurvesAndFibres

open Filter Topology MetricLattice CompleteMetricLattice MeasureTheory Real Set NumberField IsDedekindDomain
open scoped NNReal BigOperators
noncomputable section
namespace FontaineMazurTheory.Transfer
open Cover DeRham Window

variable {F F₁ : Type} [Field F] [NumberField F] [IsGalois ℚ F] [Field F₁] [NumberField F₁] [IsGalois ℚ F₁] [Algebra F F₁]
  {Λ : DepthSpace} {P : PrimeDepths Λ} {G : Ground Λ} {V : FieldDepths P F} {V₁ : FieldDepths P F₁} {X : FiltrationCone F₁}

theorem exists_perm_right (G : Ground Λ) [p : G.Perms] (g : Discrete.LocalPerm) : ∃ T : Embedding G.toBundle G.toBundle,
    (∀ A, T.sub (G.tensor.left A) = G.tensor.left A) ∧ ∀ Y, T.sub (G.tensor.right Y) = G.tensor.right ((p.perm g).sub Y) := by
  have moves (f g A) : (G.rename f).sub ((p.perm g).sub A) = (p.perm (pushPerm f g)).sub ((G.rename f).sub A) :=
    congr(($(p.perm_trans_rename f g)).sub A)
  refine ⟨(G.rename Move.exchange).trans ((p.perm (pushPerm IndexRelabelling.even g)).trans (G.rename Move.exchange)), fun A => ?_, fun Y => ?_⟩
  · have fixed := p.perm_right g A
    rw [G.right_eq] at fixed
    simp only [Embedding.trans_sub, G.left_eq, G.rename_rename_sub, Move.even_trans_exchange, fixed, Move.odd_trans_exchange]
  · simp only [Embedding.trans_sub, G.right_eq, G.rename_rename_sub, Move.odd_trans_exchange, ← moves, Move.even_trans_exchange]

theorem IsTypical.hasCurve {Q : Form Gal(F/ℚ)} (h : ∀ d > 0, ∃ S : _ → G.Sub, IsTypical V.galois.toPlaces Q d S G.tensor) :
    G.HasCurve V.galois.toPlaces Q := (h 1 one_pos).imp fun _ h => h.1

theorem IsTypical.isLoss_of_formats [Registers G] {W : ReceivesPaths X G V₁} {Φ : Formats G V₁} {Q d} {E B : Bundle Λ} {S}
    {t : Tensor E G.toBundle B} (h : IsTypical V.galois.toPlaces Q d S t) (refines : Refines V V₁) (lines : HasLines W Φ) {ℓ : ℕ}
    (prime : ℓ.Prime) {z : 𝓞 F} (inj : Function.Injective fun γ : Gal(F/ℚ) => γ • z)
    (ord : ∀ 𝔩 ∈ primeSupport (ℓ : 𝓞 F), ∀ γ : Gal(F/ℚ), 𝔩.ord ((γ • z : 𝓞 F) : F) = 1) {𝔡 : ℝ} (nonneg : 0 ≤ 𝔡)
    {loss : HeightOneSpectrum (𝓞 F₁) → Gal(F/ℚ) → (Gal(F/ℚ) → RealFiltration G.Sub) → ℝ}
    (eq : ∀ 𝔏 ∈ primeSupport (ℓ : 𝓞 F₁), ∀ (γ₀) (y : Gal(F/ℚ) → RealFiltration G.Sub) (a δ : ℝ), 0 < a →
      (∀ γ, y γ ∈ Icc (.const (-a)) (.const 0)) → 2 * (𝔏.asIdeal.ramificationIdx ℤ * 𝔡) * a < δ → ∀ᶠ n : ℝ in atTop,
      n / Fintype.card (cluster (𝔏.under (𝓞 F)) γ₀) * con (δ • V₁ 𝔏) .univ (fun γ : cluster (𝔏.under (𝓞 F)) γ₀ =>
        Transfer.sections (Φ.lineSub n (.some (algebraMap (𝓞 F) (𝓞 F₁) (γ.1 • z)))) (y γ)) =
      size (V₁ 𝔏) * (𝔏.asIdeal.ramificationIdx ℤ * 𝔡 / 2 * 𝔼 γ : cluster (𝔏.under (𝓞 F)) γ₀, ‖y γ‖ ^ 2 - loss 𝔏 γ₀ y)) :
    IsLoss t S d (P ℓ) 𝔡 fun y => (∑ 𝔏 ∈ primeSupport (ℓ : 𝓞 F₁), size (V₁ 𝔏) * 𝔼 γ₀, loss 𝔏 γ₀ y) / log ℓ := by
  have := Fact.mk prime
  convert h.isLoss_of_line refines tendsto_exp_atTop (fun _ mem n => lines.hasFamily mem (exp_pos n)) inj ord nonneg
    (loss := fun 𝔏 γ₀ y => loss 𝔏 γ₀ y / 𝔏.asIdeal.ramificationIdx ℤ) fun 𝔏 mem γ₀ y a δ ha bounded deep => ?_ using 4 with y 𝔏
  · have := index_pos 𝔏
    rw [← Finset.expect_div, localDepth, size_smul]
    field_simp
  have e0 := index_pos 𝔏
  obtain ⟨θ, θ0, room⟩ := exists_pos_mul_lt (sub_pos.2 deep) (2 * 𝔡)
  refine tendsto_const_nhds.congr' ((tendsto_exp_atTop.eventually (eq 𝔏 mem γ₀ y (a + θ) (δ * 𝔏.asIdeal.ramificationIdx ℤ) (by positivity)
    (fun γ => ⟨le_trans (fun s => by simp only [RealFiltration.step_const]; split_ifs <;> first | linarith | simp) (bounded γ).1, (bounded γ).2⟩)
    (by nlinarith))).mono fun n eq => Eq.trans ?_ (eq.symm.trans ?_))
  · simp only [localDepth, size_smul, Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_coe,
      Finset.sum_coe_sort _ fun γ => ‖y γ‖ ^ 2]
    field_simp
  have attach (δ : Λ) (s : Finset Gal(F/ℚ)) (U : _ → G.Sub) : con δ s U = con δ .univ fun γ : s => U γ := by
    simp only [con, Finset.univ_eq_attach, ← Finset.inf_attach s]
  simp only [clusterContact, attach, localDepth, smul_smul, Fintype.card_coe, Formats.line_sub]

theorem IsTypical.apart [Registers G] {V : FontaineMazurTheory.Places Λ} {M : Models} {σ : F →+* AlgebraicClosure ℚ} {Q d} {E B : Bundle Λ} {S}
    {t : Tensor E G.toBundle B} (h : IsTypical (V.field σ).galois.toPlaces Q d S t) (lines : HasAllLines G V M) {p : ℕ}
    (prime : p.Prime) (good : p ∉ Primes.ramified F) : IsLoss t S d (V.primes p) 0 0 :=
  have := Fact.mk prime
  have ⟨_, _, lines⟩ := lines F σ
  h.isLoss_zero refines_self tendsto_exp_atTop (fun _ mem n => lines.hasFamily mem (exp_pos n)) good

theorem exists_exactGround {κ : Type} [Countable κ] (F : κ → Type) [∀ k, Field (F k)] [∀ k, NumberField (F k)] [∀ k, IsGalois ℚ (F k)]
    (σ : ∀ k, F k →+* AlgebraicClosure ℚ) : ∃ (Λ : DepthSpace) (G : Ground Λ) (V : FontaineMazurTheory.Places Λ) (_ : Registers G) (M : Models),
    HasAllLines G V M ∧ ∀ k, ∃ Q, ∀ d > 0, ∃ S : _ → G.Sub, IsTypical (V.field (σ k)).galois.toPlaces Q d S G.tensor := by
  obtain ⟨_, _, V, _, M, receives, lines⟩ := exists_hasAllLines
  obtain ⟨_, G, φ, later, -, curves⟩ := receives.exists_backports_hasCurve F σ
  obtain ⟨_, lines⟩ := lines.hasAllLines_of_iteratedLimit later
  obtain ⟨Λ, G', ψ, later, typical⟩ := exists_extension_isTypical G
  obtain ⟨registers, lines⟩ := lines.hasAllLines_of_iteratedLimit later
  refine ⟨Λ, G', _, registers, M, lines, fun k => (curves k).imp fun Q h d pos => ?_⟩
  have := typical h pos
  rwa [← PlaceDepths.toPlaces_map, ← FieldDepths.galois_map] at this

end FontaineMazurTheory.Transfer

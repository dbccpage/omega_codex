import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RefinementsAtP.LocalDataOverP
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineFrobenius.RankOneSlope
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableDeformations.PurityStatements
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.WittIdempotents
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DeRhamFamilies.HodgeTateOperations
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableLattices.TensorWithLattice
section

open scoped Matrix Classical
open PadicHodge

noncomputable section
namespace SemistableCompatibility
namespace T
variable (p : ℕ) [Fact p.Prime]
structure CrystallineCharacterLaws₂ : Prop where
  frob : ∀ (H : Subgroup (Γ p)) (ψ : Γ p → (Qp p)ˣ), Crys H (ch1 ψ) → ∃ b : Qp p, b ≠ 0 ∧
    ∀ H' ≤ H, IsOpen (H' : Set (Γ p)) → ∀ f, PeriodModule.RDx H' f → EichlerShimuraIwahori.HasFrobeniusMatrix H' (ch1 ψ) f (Matrix.scalar (Fin 1) (b ^ f))
  eps : ∀ H : Subgroup (Γ p), IsOpen (H : Set (Γ p)) → IsIntegralCrystallineCharacter H epsL (p : Qp p)⁻¹ fun _ => -1
  unr : ∀ (H : Subgroup (Γ p)) (u : Qp p), IsOpen (H : Set (Γ p)) → ‖u‖ = 1 → ∃ ψ, IsIntegralCrystallineCharacter H ψ u fun _ => 0
  wt : ∀ (H : Subgroup (Γ p)) (e : Γ p → ℤ), IsOpen (H : Set (Γ p)) → (∀ δ, ∀ s ∈ H, e (δ * s) = e δ) →
    ∃ H' ≤ H, IsOpen (H' : Set (Γ p)) ∧ ∃ ψ b, IsIntegralCrystallineCharacter H' ψ b e ∧ ∃ E : PadicCoeffField p, FiniteDimensional ℚ_[p] E ∧
      ∀ g ∈ H', ((ψ g : (Qp p)ˣ) : Qp p) ∈ OE E ∧ (((ψ g)⁻¹ : (Qp p)ˣ) : Qp p) ∈ OE E
  frb : ∀ (H : Subgroup (Γ p)) (x : Qp p), IsOpen (H : Set (Γ p)) → x ≠ 0 → ∃ H' ≤ H, IsOpen (H' : Set (Γ p)) ∧
    ∃ (ψ : Γ p → (Qp p)ˣ) (e : Γ p → ℤ), IsIntegralCrystallineCharacter H' ψ x e ∧ ∀ δ δ', Classicality.SameFixedFieldEmbedding H' δ δ' → e δ = e δ'
  nrm : ∀ (H : Subgroup (Γ p)) (k c : ℕ) (ψ : Fin k → Γ p → (Qp p)ˣ) (b : Fin k → Qp p) (e : Fin k → Γ p → ℤ),
    IsOpen (H : Set (Γ p)) → (∀ i, IsIntegralCrystallineCharacter H (ψ i) (b i) (e i)) → (∀ i δ, ∀ s ∈ H, e i (δ * s) = e i δ) →
    ∃ H' ≤ H, ∃ (f : ℕ) (T : Finset (Γ p)) (π : Γ p → Qp p), Classicality.EmbeddingRepresentatives H' f T π ∧ ∀ i,
      (∀ h ∈ H', ‖((ψ i h : (Qp p)ˣ) : Qp p) - 1‖ ≤ ‖(4 * (p : Qp p) ^ c)‖) ∧
      ‖b i ^ f / ∏ δ ∈ T, π δ ^ e i δ - 1‖ ≤ ‖(4 * (p : Qp p) ^ c)‖
end T
end SemistableCompatibility
end
end
section

open scoped TensorProduct Matrix
open PadicHodge

namespace EichlerShimuraIwahori
namespace CharacterRankOneMatrices
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem c1_val (ψ : Γ p → (Qp p)ˣ) (g : Γ p) :
    (SemistableCompatibility.ch1 ψ g).val = Matrix.diagonal fun _ => ((ψ g : (Qp p)ˣ) : Qp p) := rfl

theorem m1_ext {R : Type} [CommRing R] {M N : Matrix (Fin 1) (Fin 1) R} (h : M 0 0 = N 0 0) : M = N := by
  ext i j; fin_cases i; fin_cases j; exact h

theorem m1_mul {R : Type} [CommRing R] (M N : Matrix (Fin 1) (Fin 1) R) : (M * N) 0 0 = M 0 0 * N 0 0 := by
  simp [Matrix.mul_apply]

theorem rep_mul (H : Subgroup (Γ p)) (ψ₁ ψ₂ : Γ p → (Qp p)ˣ) (h₁ : IsRepL H (SemistableCompatibility.ch1 ψ₁))
    (h₂ : IsRepL H (SemistableCompatibility.ch1 ψ₂)) : IsRepL H (SemistableCompatibility.ch1 (ψ₁ * ψ₂)) := by
  refine ⟨h₁.1, fun a ha b hb => ?_, ?_⟩
  · have e₁ := congrArg (fun u : GL (Fin 1) (Qp p) => u.val 0 0) (h₁.2.1 a ha b hb)
    have e₂ := congrArg (fun u : GL (Fin 1) (Qp p) => u.val 0 0) (h₂.2.1 a ha b hb)
    simp only [c1_val, Units.val_mul, m1_mul, Matrix.diagonal_apply_eq] at e₁ e₂
    apply Units.ext; apply m1_ext
    simp only [c1_val, Units.val_mul, m1_mul, Matrix.diagonal_apply_eq, Pi.mul_apply, e₁, e₂]
    ring
  · have : (fun g => (SemistableCompatibility.ch1 (ψ₁ * ψ₂) g).val) = fun g => (SemistableCompatibility.ch1 ψ₁ g).val * (SemistableCompatibility.ch1 ψ₂ g).val := by
      funext g; simp [c1_val, Matrix.diagonal_mul_diagonal]
    rw [this]; exact h₁.2.2.mul h₂.2.2

theorem rep_inv (H : Subgroup (Γ p)) (ψ : Γ p → (Qp p)ˣ) (h : IsRepL H (SemistableCompatibility.ch1 ψ)) :
    IsRepL H (SemistableCompatibility.ch1 ψ⁻¹) := by
  refine ⟨h.1, fun a ha b hb => ?_, ?_⟩
  · have e := congrArg (fun u : GL (Fin 1) (Qp p) => u.val 0 0) (h.2.1 a ha b hb)
    simp only [c1_val, Units.val_mul, m1_mul, Matrix.diagonal_apply_eq] at e
    apply Units.ext; apply m1_ext
    simp only [c1_val, Units.val_mul, m1_mul, Matrix.diagonal_apply_eq, Pi.inv_apply, Units.val_inv_eq_inv_val, e,
      mul_inv]
  · have hc : ContinuousOn (fun g => (SemistableCompatibility.ch1 ψ g).val 0 0) H :=
      (continuous_id.matrix_elem 0 0).comp_continuousOn h.2.2
    have hi : ContinuousOn (fun g => ((SemistableCompatibility.ch1 ψ g).val 0 0)⁻¹) H :=
      hc.inv₀ fun g _ => by simp [c1_val]
    have : (fun g => (SemistableCompatibility.ch1 ψ⁻¹ g).val) = fun g => Matrix.diagonal fun _ : Fin 1 => ((SemistableCompatibility.ch1 ψ g).val 0 0)⁻¹ := by
      funext g; simp [c1_val]
    rw [this]
    exact ((continuous_pi fun _ => continuous_id).matrix_diagonal).comp_continuousOn hi

theorem rep_mono {H H' : Subgroup (Γ p)} {n : ℕ} {ρ : LRep p n} (h : IsRepL H ρ) (hl : H' ≤ H)
    (ho : IsOpen (H' : Set (Γ p))) : IsRepL H' ρ :=
  ⟨ho, fun a ha b hb => h.2.1 a (hl ha) b (hl hb), h.2.2.mono fun _ hx => hl hx⟩

end
end CharacterRankOneMatrices
end EichlerShimuraIwahori
end
section

open scoped TensorProduct Matrix
open PadicHodge

namespace EichlerShimuraIwahori
namespace CharacterPeriodInverse
noncomputable section
variable {p : ℕ} [Fact p.Prime]
open CharacterRankOneMatrices

theorem act_00 (ψ : Γ p → (Qp p)ˣ) (g : Γ p) (W : Matrix (Fin 1) (Fin 1) (Qp p ⊗[ℤ_[p]] Bcris p)) :
    act σB (SemistableCompatibility.ch1 ψ) g W 0 0 = algebraMap (Qp p) _ ((ψ g : (Qp p)ˣ) : Qp p) * algClosureTensorMap (σB g) (W 0 0) := by
  simp [act, c1_val]

theorem act_mul (ψ₁ ψ₂ : Γ p → (Qp p)ˣ) (g : Γ p) (W₁ W₂ : Matrix (Fin 1) (Fin 1) (Qp p ⊗[ℤ_[p]] Bcris p))
    (e₁ : act σB (SemistableCompatibility.ch1 ψ₁) g W₁ = W₁) (e₂ : act σB (SemistableCompatibility.ch1 ψ₂) g W₂ = W₂) :
    act σB (SemistableCompatibility.ch1 (ψ₁ * ψ₂)) g (W₁ * W₂) = W₁ * W₂ := by
  apply m1_ext
  have a₁ := congrFun (congrFun e₁ 0) 0
  have a₂ := congrFun (congrFun e₂ 0) 0
  rw [act_00] at a₁ a₂ ⊢
  rw [m1_mul, map_mul, Pi.mul_apply, Units.val_mul, map_mul]
  conv_rhs => rw [← a₁, ← a₂]
  ring

theorem inv_aux {R : Type} [CommRing R] {a a' w w' s s' : R} (h1 : a * s = w) (h2 : w * w' = 1)
    (h3 : a * a' = 1) (h4 : s * s' = 1) : a' * s' = w' := by
  linear_combination (-(a' * s')) * h2 - (a' * s' * w') * h1 + (w' * s * s') * h3 + w' * h4

theorem act_inv (ψ : Γ p → (Qp p)ˣ) (g : Γ p) (W : GL (Fin 1) (Qp p ⊗[ℤ_[p]] Bcris p))
    (e : act σB (SemistableCompatibility.ch1 ψ) g W.val = W.val) : act σB (SemistableCompatibility.ch1 ψ⁻¹) g W⁻¹.val = W⁻¹.val := by
  apply m1_ext
  have a := congrFun (congrFun e 0) 0
  rw [act_00] at a ⊢
  have hw : W.val 0 0 * W⁻¹.val 0 0 = 1 := by rw [← m1_mul, ← Units.val_mul, mul_inv_cancel]; rfl
  have hψ : algebraMap (Qp p) (Qp p ⊗[ℤ_[p]] Bcris p) ((ψ g : (Qp p)ˣ) : Qp p) *
      algebraMap (Qp p) _ (((ψ⁻¹ g : (Qp p)ˣ)) : Qp p) = 1 := by
    rw [← map_mul, Pi.inv_apply, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
  have ht : algClosureTensorMap (σB g) (W.val 0 0) * algClosureTensorMap (σB g) (W⁻¹.val 0 0) = 1 := by rw [← map_mul, hw, map_one]
  exact inv_aux a hw hψ ht

theorem iter_mul (f : ℕ) (x y : Qp p ⊗[ℤ_[p]] Bcris p) :
    (coeffTensorMap (Qp p) (φB (p := p)))^[f] (x * y) = (coeffTensorMap (Qp p) (φB (p := p)))^[f] x * (coeffTensorMap (Qp p) (φB (p := p)))^[f] y := by
  rw [← AlgHom.coe_pow]; exact map_mul _ _ _

theorem iter_one (f : ℕ) : (coeffTensorMap (Qp p) (φB (p := p)))^[f] (1 : Qp p ⊗[ℤ_[p]] Bcris p) = 1 := by
  rw [← AlgHom.coe_pow]; exact map_one _

theorem scalar_fin_one_apply {R : Type} [CommRing R] (c : R) : (Matrix.scalar (Fin 1) c : Matrix (Fin 1) (Fin 1) R) 0 0 = c := by
  simp [Matrix.scalar_apply]

theorem hasFrobeniusMatrix_character_mul {H : Subgroup (Γ p)} {f : ℕ} {ψ₁ ψ₂ : Γ p → (Qp p)ˣ} {c₁ c₂ : Qp p}
    (h₁ : EichlerShimuraIwahori.HasFrobeniusMatrix H (SemistableCompatibility.ch1 ψ₁) f (Matrix.scalar (Fin 1) c₁)) (h₂ : EichlerShimuraIwahori.HasFrobeniusMatrix H (SemistableCompatibility.ch1 ψ₂) f (Matrix.scalar (Fin 1) c₂)) :
    EichlerShimuraIwahori.HasFrobeniusMatrix H (SemistableCompatibility.ch1 (ψ₁ * ψ₂)) f (Matrix.scalar (Fin 1) (c₁ * c₂)) := by
  obtain ⟨W₁, e₁, f₁⟩ := h₁; obtain ⟨W₂, e₂, f₂⟩ := h₂
  refine ⟨W₁ * W₂, fun g hg => act_mul ψ₁ ψ₂ g _ _ (e₁ g hg) (e₂ g hg), m1_ext ?_⟩
  have a₁ := congrFun (congrFun f₁ 0) 0
  have a₂ := congrFun (congrFun f₂ 0) 0
  simp only [Matrix.map_apply, m1_mul, scalar_fin_one_apply] at a₁ a₂ ⊢
  rw [Units.val_mul, m1_mul, iter_mul, a₁, a₂, map_mul]; ring

theorem inv_aux2 {R : Type} [CommRing R] {w w' F F' C C' : R} (e1 : F = w * C) (e2 : F * F' = 1)
    (e3 : w * w' = 1) (e4 : C * C' = 1) : F' = w' * C' := by
  linear_combination (-(F' * w * w')) * e4 - F' * e3 + (w' * C') * e2 - (F' * w' * C') * e1

theorem hasFrobeniusMatrix_character_inv {H : Subgroup (Γ p)} {f : ℕ} {ψ : Γ p → (Qp p)ˣ} {c : Qp p} (hc : c ≠ 0)
    (h : EichlerShimuraIwahori.HasFrobeniusMatrix H (SemistableCompatibility.ch1 ψ) f (Matrix.scalar (Fin 1) c)) : EichlerShimuraIwahori.HasFrobeniusMatrix H (SemistableCompatibility.ch1 ψ⁻¹) f (Matrix.scalar (Fin 1) c⁻¹) := by
  obtain ⟨W, e, f₁⟩ := h
  refine ⟨W⁻¹, fun g hg => act_inv ψ g W (e g hg), m1_ext ?_⟩
  have a := congrFun (congrFun f₁ 0) 0
  simp only [Matrix.map_apply, m1_mul, scalar_fin_one_apply] at a ⊢
  have hw : W.val 0 0 * W⁻¹.val 0 0 = 1 := by rw [← m1_mul, ← Units.val_mul, mul_inv_cancel]; rfl
  have hF : (coeffTensorMap (Qp p) (φB (p := p)))^[f] (W.val 0 0) * (coeffTensorMap (Qp p) (φB (p := p)))^[f] (W⁻¹.val 0 0) = 1 := by
    rw [← iter_mul, hw, iter_one]
  have hC : algebraMap (Qp p) (EichlerShimuraIwahori.BQ p) c * algebraMap (Qp p) (EichlerShimuraIwahori.BQ p) c⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hc, map_one]
  exact inv_aux2 a hF hw hC

theorem rankOne_twisted_entry_zero_zero (ψ : Γ p → (Qp p)ˣ) (g δ : Γ p) (M : Matrix (Fin 1) (Fin 1) (BdRPlus p)) (w : ℤ) :
    ((SemistableCompatibility.ch1 ψ g).val.map (fun x => G.fD p (δ⁻¹ x)) * M.map (σDp g) *
      Matrix.diagonal (fun l => G.fD p ((epsL g ^ (![w] : Fin 1 → ℤ) l : (Qp p)ˣ) : Qp p))) 0 0 =
    G.fD p (δ⁻¹ ((ψ g : (Qp p)ˣ) : Qp p)) * σDp g (M 0 0) * G.fD p ((epsL g ^ w : (Qp p)ˣ) : Qp p) := by
  simp [c1_val]

theorem dbs_character_mul (ψ₁ ψ₂ : Γ p → (Qp p)ˣ) (δ : Γ p) (w₁ w₂ : ℤ) (h₁ : PhiModuleTheory.T.DBs (SemistableCompatibility.ch1 ψ₁) δ ![w₁])
    (h₂ : PhiModuleTheory.T.DBs (SemistableCompatibility.ch1 ψ₂) δ ![w₂]) : PhiModuleTheory.T.DBs (SemistableCompatibility.ch1 (ψ₁ * ψ₂)) δ ![w₁ + w₂] := by
  obtain ⟨U₁, M₁, o₁, e₁⟩ := h₁; obtain ⟨U₂, M₂, o₂, e₂⟩ := h₂
  refine ⟨U₁ ⊓ U₂, M₁ * M₂, o₁.inter o₂, fun g hg => m1_ext ?_⟩
  have a₁ := congrFun (congrFun (e₁ g hg.1) 0) 0
  have a₂ := congrFun (congrFun (e₂ g hg.2) 0) 0
  rw [rankOne_twisted_entry_zero_zero] at a₁ a₂ ⊢
  rw [Units.val_mul, m1_mul, map_mul, Pi.mul_apply, Units.val_mul, map_mul, map_mul,
    zpow_add, Units.val_mul, map_mul]
  conv_rhs => rw [← a₁, ← a₂]
  ring

theorem inv_aux4 {R : Type} [CommRing R] {a a' s s' e e' m m' : R} (h1 : a * s * e = m) (h2 : m * m' = 1)
    (h3 : a * a' = 1) (h4 : s * s' = 1) (h5 : e * e' = 1) : a' * s' * e' = m' := by
  linear_combination (-(a' * s' * e')) * h2 - (a' * s' * e' * m') * h1 + (m' * s * s' * e * e') * h3 +
    (m' * e * e') * h4 + m' * h5

theorem dbs_character_inv (ψ : Γ p → (Qp p)ˣ) (δ : Γ p) (w : ℤ) (h : PhiModuleTheory.T.DBs (SemistableCompatibility.ch1 ψ) δ ![w]) :
    PhiModuleTheory.T.DBs (SemistableCompatibility.ch1 ψ⁻¹) δ ![-w] := by
  obtain ⟨U, M, o, e⟩ := h
  refine ⟨U, M⁻¹, o, fun g hg => m1_ext ?_⟩
  have a := congrFun (congrFun (e g hg) 0) 0
  rw [rankOne_twisted_entry_zero_zero] at a ⊢
  have hm : M.val 0 0 * M⁻¹.val 0 0 = 1 := by rw [← m1_mul, ← Units.val_mul, mul_inv_cancel]; rfl
  refine inv_aux4 a hm ?_ (by rw [← map_mul, hm, map_one]) ?_
  · rw [Pi.inv_apply, ← map_mul, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one, map_one]
  · rw [← map_mul, ← Units.val_mul, zpow_neg, mul_inv_cancel, Units.val_one, map_one]

end
end CharacterPeriodInverse
end EichlerShimuraIwahori
end
section

open scoped TensorProduct Matrix
open PadicHodge

namespace EichlerShimuraIwahori
namespace CrystallineCharacterProducts
noncomputable section
variable {p : ℕ} [Fact p.Prime]
open CharacterRankOneMatrices CharacterPeriodInverse

theorem crys_mul {H : Subgroup (Γ p)} {ψ₁ ψ₂ : Γ p → (Qp p)ˣ} (h₁ : Crys H (SemistableCompatibility.ch1 ψ₁)) (h₂ : Crys H (SemistableCompatibility.ch1 ψ₂)) :
    Crys H (SemistableCompatibility.ch1 (ψ₁ * ψ₂)) := by
  obtain ⟨W₁, e₁⟩ := h₁.2; obtain ⟨W₂, e₂⟩ := h₂.2
  exact ⟨rep_mul H ψ₁ ψ₂ h₁.1 h₂.1, W₁ * W₂, fun g hg => act_mul ψ₁ ψ₂ g _ _ (e₁ g hg) (e₂ g hg)⟩

theorem crys_inv {H : Subgroup (Γ p)} {ψ : Γ p → (Qp p)ˣ} (h : Crys H (SemistableCompatibility.ch1 ψ)) : Crys H (SemistableCompatibility.ch1 ψ⁻¹) := by
  obtain ⟨W, e⟩ := h.2
  exact ⟨rep_inv H ψ h.1, W⁻¹, fun g hg => act_inv ψ g W (e g hg)⟩

theorem crystallineChar_mul {H : Subgroup (Γ p)} {ψ₁ ψ₂ : Γ p → (Qp p)ˣ} {b₁ b₂ : Qp p} {e₁ e₂ : Γ p → ℤ}
    (h₁ : SemistableCompatibility.IsIntegralCrystallineCharacter H ψ₁ b₁ e₁) (h₂ : SemistableCompatibility.IsIntegralCrystallineCharacter H ψ₂ b₂ e₂) : SemistableCompatibility.IsIntegralCrystallineCharacter H (ψ₁ * ψ₂) (b₁ * b₂) (e₁ + e₂) := by
  have hc := crys_mul h₁.1 h₂.1
  refine ⟨hc, EichlerShimuraIwahori.RankOneSlopeNorm.integralLocal_rankOne hc.1, mul_ne_zero h₁.2.2.1 h₂.2.2.1, fun δ => ?_, fun H' hH' ho f hf => ?_⟩
  · simpa using dbs_character_mul ψ₁ ψ₂ δ _ _ (h₁.2.2.2.1 δ) (h₂.2.2.2.1 δ)
  · rw [mul_pow]; exact hasFrobeniusMatrix_character_mul (h₁.2.2.2.2 H' hH' ho f hf) (h₂.2.2.2.2 H' hH' ho f hf)

theorem crystallineChar_inv {H : Subgroup (Γ p)} {ψ : Γ p → (Qp p)ˣ} {b : Qp p} {e : Γ p → ℤ} (h : SemistableCompatibility.IsIntegralCrystallineCharacter H ψ b e) :
    SemistableCompatibility.IsIntegralCrystallineCharacter H ψ⁻¹ b⁻¹ (-e) := by
  have hc := crys_inv h.1
  refine ⟨hc, EichlerShimuraIwahori.RankOneSlopeNorm.integralLocal_rankOne hc.1, inv_ne_zero h.2.2.1, fun δ => ?_, fun H' hH' ho f hf => ?_⟩
  · simpa using dbs_character_inv ψ δ _ (h.2.2.2.1 δ)
  · rw [inv_pow]; exact hasFrobeniusMatrix_character_inv (pow_ne_zero _ h.2.2.1) (h.2.2.2.2 H' hH' ho f hf)

theorem crystallineChar_restrict_openSubgroup {H H' : Subgroup (Γ p)} {ψ : Γ p → (Qp p)ˣ} {b : Qp p} {e : Γ p → ℤ} (h : SemistableCompatibility.IsIntegralCrystallineCharacter H ψ b e)
    (hl : H' ≤ H) (ho : IsOpen (H' : Set (Γ p))) : SemistableCompatibility.IsIntegralCrystallineCharacter H' ψ b e := by
  obtain ⟨W, hW⟩ := h.1.2
  exact ⟨⟨rep_mono h.1.1 hl ho, W, fun g hg => hW g (hl hg)⟩, fun g hg => h.2.1 g (hl hg), h.2.2.1, h.2.2.2.1,
    fun H'' h'' o'' f hf => h.2.2.2.2 H'' (h''.trans hl) o'' f hf⟩

theorem crystallineChar_one {H : Subgroup (Γ p)} (ho : IsOpen (H : Set (Γ p))) :
    SemistableCompatibility.IsIntegralCrystallineCharacter H (1 : Γ p → (Qp p)ˣ) 1 0 := by
  have hv : ∀ g, (SemistableCompatibility.ch1 (1 : Γ p → (Qp p)ˣ) g).val = 1 := fun g => by
    rw [c1_val]; ext i j; fin_cases i; fin_cases j; simp
  have hr : IsRepL H (SemistableCompatibility.ch1 (1 : Γ p → (Qp p)ˣ)) :=
    ⟨ho, fun a _ b _ => Units.ext (by rw [Units.val_mul, hv, hv, hv, one_mul]), by
      simp only [hv]; exact continuousOn_const⟩
  have ha : ∀ g, act σB (SemistableCompatibility.ch1 (1 : Γ p → (Qp p)ˣ)) g (1 : GL (Fin 1) (Qp p ⊗[ℤ_[p]] Bcris p)).val = 1 :=
    fun g => m1_ext (by rw [act_00]; simp; exact Algebra.TensorProduct.one_def.symm)
  refine ⟨⟨hr, 1, fun g _ => ha g⟩, EichlerShimuraIwahori.RankOneSlopeNorm.integralLocal_rankOne hr, one_ne_zero, fun δ => ?_, fun H' _ _ f _ => ?_⟩
  · refine ⟨⊤, 1, isOpen_univ, fun g _ => m1_ext ?_⟩
    rw [rankOne_twisted_entry_zero_zero]; simp
  · refine ⟨1, fun g _ => ha g, m1_ext ?_⟩
    simp; exact Algebra.TensorProduct.one_def

theorem crystallineChar_pow {H : Subgroup (Γ p)} {ψ : Γ p → (Qp p)ˣ} {b : Qp p} {e : Γ p → ℤ} (h : SemistableCompatibility.IsIntegralCrystallineCharacter H ψ b e)
    (ho : IsOpen (H : Set (Γ p))) (n : ℕ) : SemistableCompatibility.IsIntegralCrystallineCharacter H (ψ ^ n) (b ^ n) ((n : ℤ) • e) := by
  induction n with
  | zero => simpa using crystallineChar_one ho
  | succ n ih =>
    have := crystallineChar_mul ih h
    rw [pow_succ, pow_succ]; convert this using 1; ext δ; simp [add_mul]

theorem crystallineChar_prod {ι : Type} (s : Finset ι) {H : Subgroup (Γ p)} (ho : IsOpen (H : Set (Γ p)))
    {ψ : ι → Γ p → (Qp p)ˣ} {b : ι → Qp p} {e : ι → Γ p → ℤ} (h : ∀ i ∈ s, SemistableCompatibility.IsIntegralCrystallineCharacter H (ψ i) (b i) (e i)) :
    SemistableCompatibility.IsIntegralCrystallineCharacter H (∏ i ∈ s, ψ i) (∏ i ∈ s, b i) (∑ i ∈ s, e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using crystallineChar_one ho
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    exact crystallineChar_mul (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end
end CrystallineCharacterProducts
end EichlerShimuraIwahori
end
section

open scoped Matrix
open PadicHodge

namespace EichlerShimuraIwahori
namespace CharacterTupleApply
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n₀ m : ℕ}

theorem sumCharTensor_apply₂ (χ : Fin n₀ → Γ p → (Qp p)ˣ) (C : Fin n₀ → LRep p m) (g : Γ p) (x y : Fin n₀) (j j' : Fin m) :
    (SemistableCompatibility.sumCharTensor χ C g).val (finProdFinEquiv (x, j)) (finProdFinEquiv (y, j')) =
      if x = y then ((χ x g : (Qp p)ˣ) : Qp p) * (C x g).val j j' else 0 := by
  rw [show (SemistableCompatibility.sumCharTensor χ C g).val = Matrix.reindex ((Equiv.sigmaEquivProd (Fin n₀) (Fin m)).trans finProdFinEquiv)
      ((Equiv.sigmaEquivProd (Fin n₀) (Fin m)).trans finProdFinEquiv)
      (Matrix.blockDiagonal' fun a => (Matrix.scalar (Fin m) : Qp p →+* _) ((χ a g : (Qp p)ˣ) : Qp p) * (C a g).val) from rfl]
  rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  simp only [Equiv.symm_trans_apply, Equiv.symm_apply_apply, Equiv.sigmaEquivProd_symm_apply]
  rw [Matrix.blockDiagonal'_apply]
  by_cases h : x = y
  · subst h; simp [Matrix.scalar_apply]
  · simp [h]

end
end CharacterTupleApply
end EichlerShimuraIwahori
end
section

open scoped Matrix Kronecker
open PadicHodge

namespace EichlerShimuraIwahori
namespace CharacterTupleKronecker
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n₀ m : ℕ}

theorem sumCharTensor_val_eq_kronecker (χ : Fin n₀ → Γ p → (Qp p)ˣ) (C : LRep p m) (g : Γ p) :
    (SemistableCompatibility.sumCharTensor χ (fun _ => C) g).val = SemistableCompatibility.reindexedKronecker₂ (dgL χ g).val (C g).val := by
  ext s t
  obtain ⟨⟨x, j⟩, rfl⟩ := finProdFinEquiv.surjective s
  obtain ⟨⟨y, j'⟩, rfl⟩ := finProdFinEquiv.surjective t
  rw [CharacterTupleApply.sumCharTensor_apply₂]
  simp only [SemistableCompatibility.reindexedKronecker₂, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Matrix.kroneckerMap_apply, dgL, Matrix.diagonal_apply]
  by_cases h : x = y
  · subst h; simp
  · simp [h]

theorem isTen (χ : Fin n₀ → Γ p → (Qp p)ˣ) (C : LRep p m) :
    SemistableCompatibility.IsTensorOn Set.univ (dgL χ) C (SemistableCompatibility.sumCharTensor χ fun _ => C) := fun g _ => sumCharTensor_val_eq_kronecker χ C g

theorem sumCharTensor_val_eq_kr (χ : Fin n₀ → Γ p → (Qp p)ˣ) (C : LRep p m) (g : Γ p) :
    (SemistableCompatibility.sumCharTensor χ (fun _ => C) g).val = PadicHodge.W.kr (dgL χ g).val (C g).val := sumCharTensor_val_eq_kronecker χ C g

theorem isBlockSum_diagonalRep (χ : Fin n₀ → Γ p → (Qp p)ˣ) (H : Set (Γ p)) :
    SemistableCompatibility.IsBlk H (Equiv.prodUnique (Fin n₀) (Fin 1)).symm (fun x => SemistableCompatibility.ch1 (χ x)) (dgL χ) := by
  intro g _ s t
  simp only [Equiv.prodUnique_symm_apply, dgL, Matrix.diagonal_apply]
  by_cases h : s = t
  · subst h; simp
  · simp [h]

def pm (σ : Fin (n₀ * m) ≃ Fin (n₀ * m)) : GL (Fin (n₀ * m)) (Qp p) :=
  ⟨σ.toPEquiv.toMatrix, σ.symm.toPEquiv.toMatrix, by
    rw [PEquiv.toMatrix_toPEquiv_mul]; ext i j; simp [Matrix.one_apply],
    by rw [PEquiv.toMatrix_toPEquiv_mul]; ext i j; simp [Matrix.one_apply]⟩

theorem permMatrix_conj (σ : Fin (n₀ * m) ≃ Fin (n₀ * m)) (M : Matrix (Fin (n₀ * m)) (Fin (n₀ * m)) (Qp p)) :
    (pm (p := p) σ).val * M * (pm σ)⁻¹.val = M.submatrix σ σ := by
  change σ.toPEquiv.toMatrix * M * σ.symm.toPEquiv.toMatrix = _
  rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]; rfl

theorem sumCharTensorOrdered_conj (o : Fin (n₀ * m) ≃ Fin n₀ × Fin m) (χ : Fin n₀ → Γ p → (Qp p)ˣ) (C : Fin n₀ → LRep p m) (g : Γ p) :
    SemistableCompatibility.sumCharTensorOrdered o χ C g = pm (o.trans finProdFinEquiv) * SemistableCompatibility.sumCharTensor χ C g * (pm (o.trans finProdFinEquiv))⁻¹ := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, permMatrix_conj]
  rfl

end
end CharacterTupleKronecker
end EichlerShimuraIwahori
end
section

open scoped Matrix Kronecker
open PadicHodge

namespace EichlerShimuraIwahori
namespace DiagonalCrystallineSemistable
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n₀ m : ℕ}

theorem crystalline_diagonalRep₂ (hB : SemistableCompatibility.T.FiniteDirectSumLaws p) {H : Subgroup (Γ p)} (ho : IsOpen (H : Set (Γ p))) {χ : Fin n₀ → Γ p → (Qp p)ˣ}
    (hc : ∀ x, Crys H (SemistableCompatibility.ch1 (χ x))) : Crys H (dgL χ) :=
  (hB (Fin n₀) n₀ 1 H (Equiv.prodUnique (Fin n₀) (Fin 1)).symm (fun x => SemistableCompatibility.ch1 (χ x)) (dgL χ) ho
    (CharacterTupleKronecker.isBlockSum_diagonalRep χ H)).2.1 hc

theorem sSt_sumCharTensor (hN : SemistableCompatibility.T.SemistableRepLaws p) (hB : SemistableCompatibility.T.FiniteDirectSumLaws p) {H : Subgroup (Γ p)} (ho : IsOpen (H : Set (Γ p)))
    {χ : Fin n₀ → Γ p → (Qp p)ˣ} (hc : ∀ x, Crys H (SemistableCompatibility.ch1 (χ x))) {C : LRep p m} (hC : SSt H C) :
    SSt H (SemistableCompatibility.sumCharTensor χ fun _ => C) :=
  hN.tens n₀ m H (dgL χ) C _ (fun g _ => CharacterTupleKronecker.sumCharTensor_val_eq_kronecker χ C g) (hN.cris n₀ H _ (crystalline_diagonalRep₂ hB ho hc)) hC

theorem integral_sumCharTensor {H : Subgroup (Γ p)} {χ : Fin n₀ → Γ p → (Qp p)ˣ} (hχ : ∀ x, IsIntegralRepOn H (SemistableCompatibility.ch1 (χ x))) {C : LRep p m}
    (hC : IsIntegralRepOn H C) : IsIntegralRepOn H (SemistableCompatibility.sumCharTensor χ fun _ => C) := by
  intro g hg s t
  obtain ⟨⟨x, j⟩, rfl⟩ := finProdFinEquiv.surjective s
  obtain ⟨⟨y, j'⟩, rfl⟩ := finProdFinEquiv.surjective t
  rw [CharacterTupleApply.sumCharTensor_apply₂]
  split_ifs
  · rw [norm_mul]
    have h1 : ‖((χ x g : (Qp p)ˣ) : Qp p)‖ ≤ 1 := by simpa [CharacterRankOneMatrices.c1_val] using hχ x g hg 0 0
    exact mul_le_one₀ h1 (norm_nonneg _) (hC g hg j j')
  · simp

theorem eq_zero_of_isNilpotent_fin_one₂ {M : Matrix (Fin 1) (Fin 1) (Qp p)} (h : IsNilpotent M) : M = 0 := by
  obtain ⟨k, hk⟩ := h
  have key : ∀ k : ℕ, (M ^ k) 0 0 = (M 0 0) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, CharacterRankOneMatrices.m1_mul, ih, pow_succ]
  have h0 : (M 0 0) ^ k = 0 := by rw [← key, hk]; rfl
  exact CharacterRankOneMatrices.m1_ext (by simpa using (eq_zero_of_pow_eq_zero h0 : M 0 0 = 0))

theorem monodromyType_zero_of_crystalline_character (hN : SemistableCompatibility.T.SemistableRepLaws p) (hW : SemistableCompatibility.T.WeilDeligneLaws p) {H : Subgroup (Γ p)} {ψ : Γ p → (Qp p)ˣ}
    (hc : Crys H (SemistableCompatibility.ch1 ψ)) : SemistableCompatibility.TyL (0 : Matrix (Fin 1) (Fin 1) ℤ) H (SemistableCompatibility.ch1 ψ) := by
  obtain ⟨r, J0, hJ⟩ := hW.ex 1 H H _ hc.1 le_rfl (hN.cris 1 H _ hc)
  have h0 := eq_zero_of_isNilpotent_fin_one₂ (hW.str 1 H _ r _ hJ).1
  refine ⟨r, ?_⟩
  rw [h0] at hJ
  simpa using hJ

theorem rkJ_zero_fin_one (i : ℕ) : SemistableCompatibility.rkJ (0 : Matrix (Fin 1) (Fin 1) ℤ) i = if i = 0 then 1 else 0 := by
  unfold SemistableCompatibility.rkJ
  rcases i with _ | i
  · simp [Matrix.rank_one]
  · simp [zero_pow (Nat.succ_ne_zero i)]

theorem exists_isWeilDeligne_diagonalRep_monodromy_zero (hN : SemistableCompatibility.T.SemistableRepLaws p) (hW : SemistableCompatibility.T.WeilDeligneLaws p) (hB : SemistableCompatibility.T.FiniteDirectSumLaws p) {H : Subgroup (Γ p)}
    (ho : IsOpen (H : Set (Γ p))) {χ : Fin n₀ → Γ p → (Qp p)ˣ} (hc : ∀ x, Crys H (SemistableCompatibility.ch1 (χ x))) :
    ∃ r, IsWeilDeligneRepOf H (dgL χ) r 0 := by
  obtain ⟨J', ⟨r, hr⟩, hrk⟩ := (hB (Fin n₀) n₀ 1 H (Equiv.prodUnique (Fin n₀) (Fin 1)).symm (fun x => SemistableCompatibility.ch1 (χ x))
    (dgL χ) ho (CharacterTupleKronecker.isBlockSum_diagonalRep χ H)).2.2.2.2.2 (fun _ => 0) fun x => monodromyType_zero_of_crystalline_character hN hW (hc x)
  have hnil := (hW.str n₀ H _ r _ hr).1
  obtain ⟨-, hj2, hj3⟩ := hW.jordanForm (Qp p) n₀ (J'.map (Int.castRingHom _)) 0 hnil
  obtain ⟨Y, hY⟩ := hj2 fun i => by
    rw [(hj3 J').2 i, hrk i]
    simp only [rkJ_zero_fin_one, Finset.sum_ite_irrel, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one, mul_zero]
    rcases i with _ | i
    · simp [Matrix.rank_one]
    · simp [zero_pow (Nat.succ_ne_zero i)]
  have : J'.map (Int.castRingHom (Qp p)) = 0 := by
    have h1 : Y.val * J'.map (Int.castRingHom (Qp p)) = 0 := by rw [← hY, zero_mul]
    calc J'.map (Int.castRingHom (Qp p)) = Y⁻¹.val * (Y.val * J'.map (Int.castRingHom (Qp p))) := by
          rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      _ = 0 := by rw [h1, mul_zero]
  exact ⟨r, this ▸ hr⟩

theorem kronecker_one_map_intCast (J : Matrix (Fin m) (Fin m) ℤ) :
    SemistableCompatibility.reindexedKronecker₂ (0 : Matrix (Fin n₀) (Fin n₀) (Qp p)) 1 + SemistableCompatibility.reindexedKronecker₂ 1 (J.map (Int.castRingHom (Qp p))) =
      (SemistableCompatibility.reindexedKronecker₂ (1 : Matrix (Fin n₀) (Fin n₀) ℤ) J).map (Int.castRingHom (Qp p)) := by
  ext s t
  simp [SemistableCompatibility.reindexedKronecker₂, Matrix.kroneckerMap_apply, Matrix.one_apply]

theorem monodromyType_sumCharTensor (hN : SemistableCompatibility.T.SemistableRepLaws p) (hW : SemistableCompatibility.T.WeilDeligneLaws p) (hB : SemistableCompatibility.T.FiniteDirectSumLaws p) {H : Subgroup (Γ p)}
    (ho : IsOpen (H : Set (Γ p))) {χ : Fin n₀ → Γ p → (Qp p)ˣ} (hc : ∀ x, Crys H (SemistableCompatibility.ch1 (χ x))) {C : LRep p m}
    {J : Matrix (Fin m) (Fin m) ℤ} (hJ : SemistableCompatibility.TyL J H C) :
    SemistableCompatibility.TyL (SemistableCompatibility.reindexedKronecker₂ (1 : Matrix (Fin n₀) (Fin n₀) ℤ) J) H (SemistableCompatibility.sumCharTensor χ fun _ => C) := by
  obtain ⟨r, hr⟩ := exists_isWeilDeligne_diagonalRep_monodromy_zero hN hW hB ho hc
  obtain ⟨rC, hrC⟩ := hJ
  have := hW.tens n₀ m H (dgL χ) C _ r 0 rC _ (fun g _ => CharacterTupleKronecker.sumCharTensor_val_eq_kronecker χ C g) hr hrC
  exact ⟨_, kronecker_one_map_intCast (p := p) J ▸ this⟩

end
end DiagonalCrystallineSemistable
end EichlerShimuraIwahori
end
section

open scoped Matrix
open PadicHodge

namespace EichlerShimuraIwahori
namespace DiagonalHodgeTateBasis
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n₀ m : ℕ}

theorem hb_character_of_crystallineChar {H : Subgroup (Γ p)} {ψ : Γ p → (Qp p)ˣ} {b : Qp p} {e : Γ p → ℤ} (h : SemistableCompatibility.IsIntegralCrystallineCharacter H ψ b e) (δ : Γ p) :
    W.HasWeightEigenbasis₂ (SemistableCompatibility.ch1 ψ) δ fun _ => e δ := by
  have := PhiModuleTheory.T.HodgeTateReduction.hodgeTateBasis_of_deRhamBasis (h.2.2.2.1 δ)
  convert this using 1
  funext i; fin_cases i; rfl

theorem hb_diagonalRep {H : Subgroup (Γ p)} {χ : Fin n₀ → Γ p → (Qp p)ˣ} {b : Fin n₀ → Qp p} {e : Fin n₀ → Γ p → ℤ}
    (h : ∀ x, SemistableCompatibility.IsIntegralCrystallineCharacter H (χ x) (b x) (e x)) (δ : Γ p) : W.HasWeightEigenbasis₂ (dgL χ) δ fun x => e x δ :=
  W.HasWeightEigenbasis₂.diag fun x => hb_character_of_crystallineChar (h x) δ

theorem hb_sumCharTensor {H : Subgroup (Γ p)} {χ : Fin n₀ → Γ p → (Qp p)ˣ} {b : Fin n₀ → Qp p} {e : Fin n₀ → Γ p → ℤ}
    (h : ∀ x, SemistableCompatibility.IsIntegralCrystallineCharacter H (χ x) (b x) (e x)) {C : LRep p m} {δ : Γ p} {wC : Fin m → ℤ} (hC : W.HasWeightEigenbasis₂ C δ wC) :
    W.HasWeightEigenbasis₂ (SemistableCompatibility.sumCharTensor χ fun _ => C) δ fun t => e (finProdFinEquiv.symm t).1 δ + wC (finProdFinEquiv.symm t).2 :=
  W.HasWeightEigenbasis₂.tens (H := ⊤) (ρ := dgL χ) (ρ' := C) (τ := SemistableCompatibility.sumCharTensor χ fun _ => C) (δ := δ) (a := fun x => e x δ) (a' := wC)
    isOpen_univ (fun g _ => CharacterTupleKronecker.sumCharTensor_val_eq_kr χ C g) (hb_diagonalRep h δ) hC

theorem multiset_map_univ_comp_equiv {N : ℕ} {α : Type} (o : Fin N ≃ α) [Fintype α] (F : α → ℤ) :
    Finset.univ.val.map (fun l => F (o l)) = Finset.univ.val.map F := by
  rw [show (fun l => F (o l)) = F ∘ o from rfl, ← Multiset.map_map]
  congr 1
  have := Finset.map_univ_equiv o
  rw [← this]; rfl

theorem multiset_map_finProdFinEquiv (e : Fin n₀ → ℤ) (wC : Fin m → ℤ) (G : ℕ)
    (hw : Finset.univ.val.map wC = Finset.univ.val.map fun j : Fin m => ((j.val * G : ℕ) : ℤ)) :
    (Finset.univ : Finset (Fin (n₀ * m))).val.map
        (fun t => e (finProdFinEquiv.symm t).1 + wC (finProdFinEquiv.symm t).2) =
      (Finset.univ : Finset (Fin (n₀ * m))).val.map
        (fun t => e (finProdFinEquiv.symm t).1 + (((finProdFinEquiv.symm t).2.val * G : ℕ) : ℤ)) := by
  rw [W.multiset_map_finProdFinEquiv_add_eq_bind e wC, W.multiset_map_finProdFinEquiv_add_eq_bind e (fun j : Fin m => ((j.val * G : ℕ) : ℤ)), hw]

theorem hodgeTateSpace_congr₄ {n : ℕ} {H : Subgroup (Γ p)} {ρ ρ' : LRep p n} (h : ∀ g ∈ H, ρ g = ρ' g) (γ : Γ p) (i : ℤ) :
    HodgeTateSpace H ρ γ i = HodgeTateSpace H ρ' γ i := by
  ext x
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨fun g hg => by rw [← h g hg]; exact h1 g hg, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨fun g hg => by rw [h g hg]; exact h1 g hg, h2⟩

theorem hasHodgeTateWeights_congr₂ {n : ℕ} {H : Subgroup (Γ p)} {ρ ρ' : LRep p n} (h : ∀ g ∈ H, ρ g = ρ' g) {γ : Γ p}
    {M : Multiset ℤ} (hM : HasHT H ρ γ M) : HasHT H ρ' γ M := fun i => by rw [hM i, hodgeTateSpace_congr₄ h]

theorem ht_C (hRN : SemistableCompatibility.T.MonodromyDatumPoints p) {H : Subgroup (Γ p)} {C : LRep p m} {J : Matrix (Fin m) (Fin m) ℤ} {G : ℕ}
    (hG : SemistableCompatibility.IsRealisedByMonodromyDatum H C J G) (γ : Γ p) :
    HasHT H C γ (Finset.univ.val.map fun j : Fin m => ((j.val * G : ℕ) : ℤ)) := by
  obtain ⟨-, -, -, E₀, hE₀, lam, δd, N, F, _, ε, α, ν, cs, blk, lev, β, -, -, -, -, hlam, -, ⟨ρ₀, hgal, hCρ⟩, -⟩ := hG
  have h := (hRN m E₀ E₀ le_rfl lam δd N H ρ₀ hE₀ hgal).2.2.1 γ ((γ⁻¹ : Γ p).toAlgHom.comp E₀.val)
    (fun a => by simp)
  have hm : (Finset.univ.val.map fun l => (lam ((γ⁻¹ : Γ p).toAlgHom.comp E₀.val) l : ℤ)) =
      Finset.univ.val.map fun j : Fin m => ((j.val * G : ℕ) : ℤ) := by
    rw [show (fun l => (lam ((γ⁻¹ : Γ p).toAlgHom.comp E₀.val) l : ℤ)) =
      (fun z : ℕ => (z : ℤ)) ∘ lam ((γ⁻¹ : Γ p).toAlgHom.comp E₀.val) from rfl, ← Multiset.map_map,
      hlam, Multiset.map_map]
    rfl
  rw [hm] at h
  exact hasHodgeTateWeights_congr₂ (fun g hg => (hCρ g hg).symm) h

theorem exists_weights_hb_of_goodC (hRN : SemistableCompatibility.T.MonodromyDatumPoints p) {H : Subgroup (Γ p)} {C : LRep p m} {J : Matrix (Fin m) (Fin m) ℤ} {G : ℕ}
    (hG : SemistableCompatibility.IsRealisedByMonodromyDatum H C J G) (γ : Γ p) : ∃ w : Fin m → ℤ,
      Finset.univ.val.map w = Finset.univ.val.map (fun j : Fin m => ((j.val * G : ℕ) : ℤ)) ∧ W.HasWeightEigenbasis₂ C γ w := by
  have hr : IsRepL H C := hG.1.1
  exact W.exists_hodgeTateBasis_of_isHodgeTateLocal ⟨hr, fun γ' => ⟨_, by simp, ht_C hRN hG γ'⟩⟩ (ht_C hRN hG γ)

end
end DiagonalHodgeTateBasis
end EichlerShimuraIwahori
end

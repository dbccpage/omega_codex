import Gln.GaussianModel.MaassForms.Curve.Ideals
import Gln.GaussianModel.MaassForms.Curve.Places
import Gln.GaussianModel.MaassForms.Descent.Coordinates
import Gln.GaussianModel.MaassForms.Descent.SymmetryInvariance

noncomputable section
namespace Maass.Descent
open GaussianFoundations GaussianFoundations.Galois Filter Topology

structure Scene (G : HaarGroup) where
  {Ω : Lin}
  [world : World Ω]
  [rich : IsRich Ω]
  [sheaves : Sheaves Ω]
  [places : Places Ω]
  {P : Type}
  [action : MulAction G P]
  [points : Points G P]
  {C : Curve Ω G P}
  v : C.Var
  W : v.IsFunctionFieldOf
  x : P
  rational : v.Rational x

attribute [instance] Scene.world Scene.rich Scene.sheaves Scene.places Scene.action Scene.points

variable {G : HaarGroup} {k₀ R : Lin} [Tensor k₀] [Complete k₀] [Tensor R]

def Scene.ord (S : Scene G) (ψ : Profile G) : S.Ω.Place → ℝ := Places.order (S.W.div (ψ.about S.x))

variable (G k₀ R) in
structure Tame where
  const : SitedFieldEmbedding k₀ R
  frob : Frobenius R
  far : Filter G
  value {ι : Type} [Finite ι] : R.Sub ι → G → k₀.Sub ι
  tr {ι : Type} [Finite ι] : G → R.Sub ι → R.Sub ι
  frob_tr {ι : Type} [Finite ι] (n g) (A : R.Sub ι) : frob.pow n (tr g A) = tr g (frob.pow n A)

structure Tame.Realises (𝒯 : Tame G k₀ R) (S : Scene G) (e : G ≃ₜ* G) (ρ : SitedFieldEmbedding R S.Ω) : Prop where
  tame : IsTame 𝒯.const 𝒯.frob ρ
  far_eq : farAt G S.x = 𝒯.far.comap e
  reads {ι : Type} [Finite ι] (n) (A : R.Sub ι) :
    Reads S.v ((ρ.comp (𝒯.frob.pow n)).comp 𝒯.const) S.x (ρ (𝒯.frob.pow n A)) fun g => 𝒯.value A (e g)
  tr_eq {ι : Type} [Finite ι] (g) (A : R.Sub ι) : S.v.tr g (ρ A) = ρ (𝒯.tr (e g) A)
  separates : Separates S.v S.x (.range fun A => ρ A)

class TameElements : Prop where
  out {G : HaarGroup} {k₀ : Lin} [Tensor k₀] [Complete k₀] [IsRich k₀] (S S' : Scene G) {j : SitedFieldEmbedding k₀ S.Ω} {j' : SitedFieldEmbedding k₀ S'.Ω} {φ : Frobenius k₀}
    (e : G ≃ₜ* G) {I : Type} {A A'} {b : I → G → k₀.Sub Unit} (F : SubField S.Ω) : farAt G S'.x = (farAt G S.x).comap e →
    AreCoordinates S.v j φ S.x A b → AreCoordinates S'.v j' φ S'.x A' (fun i g => b i (e g)) → j.range ≤ F → (∀ i n g, F (S.v.tr g (A i n))) →
      ∃ (R : Lin) (_ : Tensor R) (𝒯 : Tame G k₀ R) (ρ : SitedFieldEmbedding R S.Ω) (ρ' : SitedFieldEmbedding R S'.Ω), 𝒯.Realises S (.refl G) ρ ∧ 𝒯.Realises S' e ρ' ∧
        (∀ i n, ∃ B, ρ B = A i n ∧ ρ' B = A' i n) ∧ ∀ (ι : Type) [Finite ι], (∀ A : R.Sub ι, F (ρ A)) ∧
          ∀ X : k₀.Sub ι, ρ (𝒯.const X) = j X ∧ ρ' (𝒯.const X) = j' X ∧ ∀ n, 𝒯.frob.pow n (𝒯.const X) = 𝒯.const (φ.pow n X)

class RationalDivisors : Prop where
  rational {G : HaarGroup} {k₀ R : Lin} [Tensor k₀] [Complete k₀] [IsRich k₀] [Tensor R] {𝒯 : Tame G k₀ R} {S : Scene G} {ρ : SitedFieldEmbedding R S.Ω} :
    𝒯.Realises S (.refl G) ρ → ∀ ψ, IsRational ρ (S.ord ψ)
  agree {G : HaarGroup} {k₀ R : Lin} [Tensor k₀] [Complete k₀] [IsRich k₀] [Tensor R] {𝒯 : Tame G k₀ R} {S S' : Scene G} {e : G ≃ₜ* G}
    {ρ : SitedFieldEmbedding R S.Ω} {ρ' : SitedFieldEmbedding R S'.Ω} {t : ℝ} (p : 0 < t) : 𝒯.Realises S (.refl G) ρ → 𝒯.Realises S' e ρ' →
    (∀ (ι : Type) [Finite ι] (A : R.Sub ι), ht (ρ' A) = (HaarGroup.Level.ofEquiv e t p).scale * ht (ρ A)) →
      ∀ ψ, Matches ρ ρ' (HaarGroup.Level.ofEquiv e t p).scale (S.ord ψ) (S'.ord ((HaarGroup.Level.ofEquiv e t p).profile ψ))

namespace Scene
variable (S : Scene G) {ψ ψ' : Profile G}

theorem isIdeal (ψ) : IsIdeal (S.ord ψ) := ⟨Places.integrable_order _, .of_forall (Places.order_nonneg _)⟩

@[simp] theorem integral_ord (ψ) : ∫ p, S.ord ψ p = ψ.mass := by
  rw [ord, Places.integral_order (S.W.div_nonneg _), S.W.divisorDegree_div (S.rational.div ψ), Divisor.mass_about]

theorem ord_add (ψ ψ') : S.ord (ψ + ψ') =ᵐ[MeasureTheory.volume] S.ord ψ + S.ord ψ' := by
  rw [ord, Divisor.about_add, map_add]; exact Places.order_add (S.W.div_nonneg _) (S.W.div_nonneg _)

theorem ord_smul {c : ℝ} (p : 0 ≤ c) (ψ) : S.ord (c • ψ) =ᵐ[MeasureTheory.volume] fun p => c * S.ord ψ p := by
  rw [ord, Divisor.about_smul, S.W.div_smul _ p]; exact Places.order_smul (S.W.div_nonneg _) p

theorem ord_disjoint (d : Disjoint (ψ.about S.x) (ψ'.about S.x)) : ∀ᵐ p, S.ord ψ p = 0 ∨ S.ord ψ' p = 0 := by
  have h := Places.order_inf (S.W.div_nonneg (ψ.about S.x)) (S.W.div_nonneg (ψ'.about S.x))
  rw [← S.W.div_inf, d.eq_bot, Divisor.bot_eq_zero, map_zero] at h
  filter_upwards [h, Places.order_add (le_refl (0 : S.Ω.Div)) le_rfl] with p a z
  rw [add_zero, left_eq_add, a] at z
  exact (min_eq_iff.1 z).imp And.left And.left

end Scene

namespace Tame.Realises
variable {𝒯 : Tame G k₀ R} {S : Scene G} {e : G ≃ₜ* G} {ρ : SitedFieldEmbedding R S.Ω} (h : 𝒯.Realises S e ρ)
include h

theorem realisation : IsRealisation 𝒯.const ρ := by
  convert h.tame.realisation 0
  exact SitedFieldEmbedding.ext fun _ _ A => by simp [𝒯.frob.pow_zero]

theorem frob (n : ℤ) : 𝒯.Realises S e (ρ.comp (𝒯.frob.pow n)) := by
  have add (m) : (ρ.comp (𝒯.frob.pow n)).comp (𝒯.frob.pow m) = ρ.comp (𝒯.frob.pow (n + m)) := SitedFieldEmbedding.ext fun _ _ A => by simp [𝒯.frob.pow_add]
  have comm {ι : Type} [Finite ι] (m) (A : R.Sub ι) : ρ.comp (𝒯.frob.pow n) (𝒯.frob.pow m A) = ρ (𝒯.frob.pow m (𝒯.frob.pow n A)) := by
    rw [SitedFieldEmbedding.comp_apply, ← 𝒯.frob.pow_add, add_comm, 𝒯.frob.pow_add]
  refine ⟨⟨fun m => add m ▸ h.tame.realisation _, fun A => ?_, fun A => ?_⟩, h.far_eq, fun m A => ?_, fun g A => ?_, fun F _ p σ x t => ?_⟩
  · simpa only [comm] using h.tame.ht_le (𝒯.frob.pow n A)
  · simpa only [comm] using h.tame.steady (𝒯.frob.pow n A)
  · rw [add, SitedFieldEmbedding.comp_apply, ← 𝒯.frob.pow_add]; exact h.reads _ A
  · simp only [SitedFieldEmbedding.comp_apply, h.tr_eq, 𝒯.frob_tr]
  · refine h.separates F p σ x fun _ ⟨A, a⟩ => t _ ⟨𝒯.frob.pow (-n) A, ?_⟩
    simpa [← 𝒯.frob.pow_add, 𝒯.frob.pow_zero] using a

theorem exists_moving : ∃ A : R.Sub Unit, ¬Neutral (ρ A) := by
  by_contra! n
  have := h.separates S.Ω ((SitedFieldEmbedding.id _).toPoint.toPPoint _) ((SitedFieldEmbedding.id _).toPartialFieldEmb _) ⟨S.v.const_le, fun _ => rfl⟩ (by
    rintro _ ⟨A, rfl⟩
    simpa [S.v.tr_apply, S.v.val_const _ (S.W.neutral_iff.1 (n A))] using tendsto_const_nhds)
  refine S.v.not_rational fun T m ψ => ?_
  have e := this _ (T.K (ψ.about S.v.pt)) (S.W.field _)
  simp only [Point.toPPoint_apply, SitedFieldEmbedding.toPoint_apply, SitedFieldEmbedding.id_apply] at e
  rw [e]; exact S.v.const_val S.rational (S.W.field _)

end Tame.Realises
end Maass.Descent

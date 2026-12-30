import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.ProperLimitExistence
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.ValuedFieldStructure
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Place

namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology ValuedField
open Maass.Adic (Scalars)
open Maass.Reduction.ValuationRanks.Valuations (Numbers ord)

namespace ValuedLimit
variable {I : Type} (𝒰 : Ultrafilter I) [Unbounded (𝒰 : Filter I)] (F : I → Lin) {θ : I → ℝ}

variable {𝒰 F} in
def HasConst [∀ i, Tensor (F i)] {t} (A : ValuedLimit 𝒰 F t) (C : ∀ i, SubField (F i)) : Prop :=
  ∀ {ι : Type} [Finite ι] (Y : A.K.Sub ι), (Data.const : SubField A.K) Y ↔ ∃ X, HasLim X ∧ (∀ i, C i (X i)) ∧ A.lim X = Y

theorem exists_of_eventually [∀ i, Tensor (F i)] [∀ i, Complete (F i)] {t : ∀ i, Tests (F i)} {C : ∀ i, SubField (F i)} {z : ∀ i, ℝ → Scalars (F i)}
    (h : ∀ᶠ i in 𝒰, Prevaluation.Given (t i) (C i) (z i)) :
    ∃ A : ValuedLimit 𝒰 F t, (∀ s, scalarGraph s = A.lim fun i => (Scalars.val (z i s)).graph) ∧ A.HasConst C := by
  obtain ⟨K, _, _, w, x, o, p, s, c, g, t⟩ := Prevaluation.exists_proper_limit h
  obtain ⟨_, c', g', t'⟩ := p.exists_valuedField s
  exact ⟨⟨K, x, @o, fun f X _ _ p => t' f _ p ▸ t f X p⟩, fun s => (g' s).trans (g s).symm, fun Y => c' ▸ c Y⟩

theorem exists_of_prevaluations [∀ i, Tensor (F i)] [∀ i, Complete (F i)] (v : ∀ i, Prevaluation (F i)) (h : ∀ᶠ i in 𝒰, 0 < θ i) :
    ∃ A : ValuedLimit 𝒰 F fun i s => (v i).test (s * θ i),
      (∀ s, scalarGraph s = A.lim fun i => (Scalars.val ((v i).power (s * θ i))).graph) ∧ A.HasConst fun i => (v i).const :=
  exists_of_eventually 𝒰 F (z := fun i s => v i (s * θ i)) (h.mono fun i p => ⟨(v i).scale p, rfl, rfl, fun _ _ _ _ => (v i).test_scale ..⟩)

theorem exists_of_places [∀ i, World (F i)] [∀ i, Sheaves (F i)] [∀ i, Places (F i)] [∀ i, HasCopies (F i)] {V : ∀ i, (F i).Div}
    (N : ∀ i, Numbers (V i)) (v : ∀ i, (F i).Place) (h : ∀ᶠ i in 𝒰, 0 < ord (V i) (v i) ∧ 0 < θ i) :
    ∃ A : ValuedLimit 𝒰 F fun i s => testAt (V i) (v i) (s * θ i),
      (∀ s, scalarGraph s = A.lim fun i => (Scalars.val ((N i).toFun (s * θ i))).graph) ∧ A.HasConst fun i => Integers.constants (F i) :=
  exists_of_eventually 𝒰 F (z := fun i s => (N i).toFun (s * θ i)) (h.mono fun i h => ⟨.scale (.ofPlace (N i) h.1) h.2, rfl, rfl,
    fun f X _ p => (Prevaluation.test_scale ..).trans (Prevaluation.ofPlace_test _ _ (mul_pos p h.2) f X)⟩)

end ValuedLimit

instance valuedLimits : ValuedLimits where
  of_places 𝒰 _ L _ _ _ _ _ N v _ h := (ValuedLimit.exists_of_places 𝒰 L N v h).imp fun _ => And.left
  of_prevaluations 𝒰 _ F _ _ v _ h := (ValuedLimit.exists_of_prevaluations 𝒰 F v h).imp fun _ => And.left

end RankTwoForms

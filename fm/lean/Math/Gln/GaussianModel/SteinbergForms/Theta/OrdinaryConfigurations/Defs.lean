import Gln.GaussianModel.SteinbergForms.Theta.SolutionCounts
import Gln.GaussianModel.SteinbergRankThree.Adic.DeepReduction

noncomputable section
namespace SteinbergForms.Theta
open Filter GaussianFoundations Maass
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {ι κ : τ → Type} {J : Type}

def Adm (a : ∀ i, Matrix (κ i) (ι i) Qbar) : Prop :=
  ∃ (F : Type) (_ : Field F) (_ : NumberField F) (j : F →+* Qbar) (b : ∀ i, Matrix (κ i) (ι i) F), Adic.Admissible b ∧ ∀ᶠ i in τ.𝒰, a i = (b i).map j

variable {L : Lin} [World L] (W : AllFields τ L) (γ : Qbar →+* Qbar) (R : Chart ι)

structure AdicEmb [SteinbergRankThree.Datum] (K : Lin) [Tensor K] [SteinbergRankThree.AdicAction τ K] extends Galois.SitedFieldEmbedding L K where
  num : Qbar →+* SteinbergRankThree.Half.Cl
  map_act {F : Type} [Field F] [NumberField F] (j : F →+* Qbar) {ι : τ → Type} (R : Chart ι) {a : ∀ i, Matrix (ι i) (ι i) F} :
    Adic.Admissible a → toSitedFieldEmbedding ((W.wide j).act (R.kernel a)).graph = (SteinbergRankThree.ordMap K R fun i => (a i).map (num.comp j)).graph

class HasAdic : Prop where
  out : ∃ (_ : SteinbergRankThree.Datum) (K : Lin) (_ : Tensor K) (_ : Complete K) (_ : IsRich K) (_ : SteinbergRankThree.AdicAction τ K), Nonempty (AdicEmb W K)
  swaps : (Neutral : Class L).HasSwaps

def IsFull [∀ i, DecidableEq (ι i)] : Prop := W.rat.act (R.kernel fun _ => 1) = 1

variable [∀ i, Fintype (ι i)]

def Low (V : ∀ i, Submodule Qbar (ι i → Qbar)) : Prop := ∃ a : ∀ i, Matrix (ι i) (ι i) Qbar, Adm a ∧ ∀ᶠ i in τ.𝒰, V i = LinearMap.ker (a i).mulVecLin

@[irreducible] def admissibleCommonKer (V : ∀ i, Submodule Qbar (ι i → Qbar)) : L.Sub Unit :=
  ⨅ (F : Type) (_ : Field F) (_ : NumberField F) (j : F →+* Qbar) (a : ∀ i, Matrix (ι i) (ι i) F)
    (_ : Adic.Admissible a ∧ ∀ᶠ i in τ.𝒰, V i ≤ LinearMap.ker ((a i).map j).mulVecLin), ((W.wide (γ.comp j)).act (R.kernel a)).ker

theorem on_admissibleCommonKer (V) : On R.sites (admissibleCommonKer W γ R V) := by
  rw [admissibleCommonKer]; iterate 5 refine on_iInf fun _ => ?_
  exact on_iInf fun h => (Matrices.on_act _ R h.1).preimage (On _).bot

@[simps] def Config.ofSubspaces (V : J → ∀ i, Submodule Qbar (ι i → Qbar)) : Config L J :=
  ⟨R.sites, R.sites.countable_toSet, fun a => admissibleCommonKer W γ R (V a), fun _ => on_admissibleCommonKer ..⟩

end SteinbergForms.Theta

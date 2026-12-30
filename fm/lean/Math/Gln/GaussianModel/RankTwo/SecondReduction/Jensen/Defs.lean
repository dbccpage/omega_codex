import Gln.GaussianModel.RankTwo.SecondReduction.Jensen.Potential
import Gln.GaussianModel.RankTwo.Congruence.Rows.Defs

noncomputable section
namespace RankTwoForms.Integers.Jensen
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Finset Filter Topology Lattices
open Congruence.Rows (Small)

variable {K : Lin} [Tensor K] [ValuedField K] (p : RayPrime) (𝒰 : Ultrafilter ℝ) (𝓕 : ℝ → (Fld → K.Sub Unit) → Prop) (T : Set Site)
  (jets : G → K.Mod Unit → K.Mod Unit → ℝ)

abbrev Affine (g : G) : Prop := coord g 1 1 ∉ p.asIdeal

scoped instance (a : FldInt) : Decidable (a ∈ p.asIdeal) := Classical.propDecidable _

def Absorbs (S : Set Site) (ε v : ℝ) (P : ℝ → K.Sub Unit) (V : Fld → K.Sub Unit) (l : ℝ) (R : Fld → K.Sub Unit) : Prop :=
  ∃ U, On Sᶜ U ∧ (∀ a, rk U ≤ 1 - rk (R a) + ε / l) ∧ ∀ w (s : Finset Fld), 0 ≤ w → w + l ≤ v → P w ≤ P (w + l) ⊓ U ⊔ s.inf fun a => V a ⊔ R a

structure Evaluation (v ε : ℝ) where
  sites : Set Site
  countable : sites.Countable
  disjoint : Disjoint T sites
  C : K.Mod Unit
  P : ℝ → K.Sub Unit
  V : Fld → K.Sub Unit
  Z : G → K.Sub Unit
  unit : ℝ
  pos : 0 < unit
  lies : Lies sites C
  lattice : C ≋ ball 0
  on_P (w) : On sites (P w)
  on_V (a) : On sites (V a)
  on_Z {g} : Affine p g → On (sites ∪ T) (Z g)
  interpolates {w} : w ≤ v → Interpolates p sites ε w C (P w) V
  absorbs {l R} (σ) : 𝓕 l R → (∀ a, On sitesᶜ (perm σ (R a))) → Absorbs sites ε v P V l fun a => perm σ (R a)
  le {g} : Affine p g → V (Congruence.Rows.slope g) ≤ Z g
  len_eq {g M M'} : Affine p g → Lies sitesᶜ M → Lies sitesᶜ M' → M ≲ M' → len (M * C) (M' * C ⊔ sub (Z g)) = ε * unit * jets g M M'

def Bezout (r D : ℝ) : Prop := ∃ᶠ v in atTop, ∀ δ > 0, ∃ᶠ ε in 𝓝[>] 0, ∃ (E : Evaluation p 𝓕 T jets v ε) (d : Lattices.Lat → ℝ) (β : G → ℝ),
  (∀ᶠ R in 𝒰, Small R D (d ·) ∧ Small R δ β) ∧ ∀ (Λ : Lattices.Lat) (A : Finset G), (∀ g ∈ A, ↑g = Λ ∧ Affine p g) → Set.InjOn Congruence.Rows.slope A →
    exc (E.P v) (A.inf E.Z) ≤ E.unit * (r * (v + d Λ) + ε * ∑ g ∈ A, β g)

end RankTwoForms.Integers.Jensen

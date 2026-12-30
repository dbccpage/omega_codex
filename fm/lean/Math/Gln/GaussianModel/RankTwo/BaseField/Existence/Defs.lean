import Gln.GaussianModel.RankTwo.BaseField.Existence.NumberFieldCodesDefs
import Gln.GaussianModel.RankTwo.BaseField.Existence.Torus
import Gln.GaussianModel.RankTwo.Lattices.NumberFieldDatum
import Gln.GaussianModel.MaassForms.HardSubspace.Separating
import Gln.GaussianModel.Foundations.Hecke.Equidistribution

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Motives Maass Filter Topology NumberField Module RayClassTheory
open GaussianFoundations.Ideles (Place pnorm primeClass Onto)
variable {L L' : Lin} [World L] [World L']

section
variable {Z : Flow} {π : Primes Z}

@[simps A toPrimeDivisors] def _root_.GaussianFoundations.Code.extend (c : Code L π) (φ : Ext L L') : Code L' π where
  toPrimeDivisors := φ.weak.primes c.toPrimeDivisors
  A z := φ (c.A z)
  bdl z := φ.bdl_iff.2 (c.bdl z)
  uniformContinuous := φ.isometry.uniformContinuous.comp c.uniformContinuous
  ht_le := c.ht_le.imp fun _ k z => (φ.ht_eq (c.bdl z)).trans_le (k z)
  congruent := by simpa only [φ.weak.primes_div, Ext.weak_div, ← map_smul, φ.distAt_eq] using c.congruent
  exists_ne := by simpa using c.exists_ne

theorem _root_.GaussianFoundations.Code.Lipschitz.extend {c : Code L π} (h : c.Lipschitz) (φ : Ext L L') : (c.extend φ).Lipschitz := by
  simpa only [Code.Lipschitz, Code.extend, φ.weak.primes_div, Ext.weak_div, ← map_smul, φ.distAt_eq] using h

end

class ClassFields : Prop where
  out (F : Type) [Field F] [NumberField F] (S : Subgroup (Ideles.Class F)) : IsOpen (S : Set (Ideles.Class F)) →
    ∃ (H : Type) (_ : Field H) (_ : NumberField H) (_ : Algebra F H), IsAbelianGalois F H ∧ finrank F H = S.index ∧
      ∀ᶠ 𝔓 : Place H in cofinite, primeClass (𝔓.under (𝓞 F)) ∈ S ↔ pnorm 𝔓 = pnorm (𝔓.under (𝓞 F))

namespace Datum
variable (D : Datum)

structure Chart {Y : Flow} (q : Onto D.F Y) where
  main : AddChar (ℝ × (Fin D.d → UnitAddCircle)) Y
  ray : AddChar (∀ i, ZMod (D.ord i)) Y
  isOpenEmbedding_main : IsOpenEmbedding main
  bijective : Function.Bijective fun c => (ray c : Y ⧸ RayClassTheory.image main)
  pos_main (t) : Y.pos (main t) = t.1
  pos_ray (c) : Y.pos (ray c) = 0
  main_real (t) : main (t, 0) = Y.real t
  frob (p : D.primes) : main (Real.log p.1.asIdeal.absNorm, fun i => D.turn p i) * ray (D.cls p ·) = q.map (primeClass p.1)

structure Base (div : Place D.F → L.Div) where
  idele : IdeleCode div 1
  Y : Flow
  q : Onto D.F Y
  lie : Y.Lie
  chart : D.Chart q
  code : Code L (GaussianFoundations.Theta.primes q (.refl _))
  div_eq (p) : code.div p = (finrank ℚ D.F : ℝ) • div p.1
  lipschitz : code.Lipschitz
  injective : Function.Injective code.A
  code_map (z) : code.A (q.map z) = idele.A z

variable {D} in
@[simps, reducible] def Base.map {div : Place D.F → L.Div} (B : D.Base div) (φ : Ext L L') : D.Base fun 𝔭 => φ.div (div 𝔭) where
  idele := B.idele.map φ
  Y := B.Y
  q := B.q
  lie := B.lie
  chart := B.chart
  code := B.code.extend φ
  div_eq p := by rw [← map_smul, ← B.div_eq]; rfl
  lipschitz := B.lipschitz.extend φ
  injective := φ.isometry.injective.comp B.injective
  code_map z := congr(φ $(B.code_map z))

def HasBase : Prop := ∃ (τ : Scale) (L : Lin) (_ : World L) (W : AllFields τ L) (_ : Ground W) (_ : D.Base (primeDiv W D.emb)),
  (Neutral : Class L).HasSwaps ∧ HasReadings L ∧ HardSubspace₂.Separating (Neutral : Class L)

end Datum
end RankTwoForms

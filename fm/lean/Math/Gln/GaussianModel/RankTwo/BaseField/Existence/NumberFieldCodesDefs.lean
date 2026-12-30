import Gln.GaussianModel.RankTwo.BaseField.RayClass.Defs
import Gln.GaussianModel.MaassForms.AdicConstants.LargeMatrices.Main
import Gln.GaussianModel.MaassForms.TwoLegs.Theta.Main

noncomputable section
namespace RayClassTheory
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Motives.Fields GaussianFoundations.Motives.Fields.NumberFieldEmbedding Maass Maass.Adic Filter NumberField Module
open GaussianFoundations.Ideles (Place pnorm)
open GaussianFoundations.Theta (IsTheta ratPrimes)
variable {τ : Scale} {L L' : Lin} [World L] [World L'] {F : Type} [Field F] [NumberField F] {N : ℕ}

theorem _root_.GaussianFoundations.Theta.IsTheta.ext {D : PrimeDivisors L (Spot F)} {A} (h : IsTheta D N A) (φ : Ext L L') : IsTheta (φ.weak.primes D) N fun z => φ (A z) where
  ne_zero := h.ne_zero
  level u m z := by rw [h.level u m]
  uniform := by simpa only [φ.isometry.dist_eq] using h.uniform
  bdl z := φ.bdl_iff.2 (h.bdl z)
  ht_le := h.ht_le.imp fun _ k z => (φ.ht_eq (h.bdl z)).trans_le (k z)
  congruent := by simpa only [φ.weak.primes_div, Ext.weak_div, ← map_smul, φ.distAt_eq] using h.congruent

@[simps] def IdeleCode.map {div : Place F → L.Div} (c : IdeleCode div N) (φ : Ext L L') : IdeleCode (fun 𝔭 => φ.div (div 𝔭)) N where
  D := φ.weak.primes c.D
  div_eq 𝔭 := by rw [← map_smul, ← c.div_eq]; rfl
  level := c.level
  A z := φ (c.A z)
  isTheta := c.isTheta.ext φ
  faithful u h := c.faithful u fun z => φ.eq_iff.1 (h z)

variable (W : AllFields τ L)

abbrev primeDiv (i : F →+* Qbar) (𝔭 : Place F) : L.Div := (W.wide i).div (some 𝔭)

structure Ground where
  Θ : Integers.Theta L
  primes_eq : Θ.primes = W.splitting.toPrimeDivisors
  fieldCode (n) : ∀ g ≠ 1, ∃ A, IsFieldCode (W.splitting.part n) A ∧ A 0 g ≠ A 0 1
  ideleCode {F : Type} [Field F] [NumberField F] (i : F →+* Qbar) {N : ℕ} : N ≠ 0 → Nonempty (IdeleCode (primeDiv W i) N)

namespace Ground
variable {W} (G : Ground W)

theorem same (p) : G.Θ.primes.div p = W.splitting.div p := by rw [G.primes_eq]

theorem factors (i : F →+* Qbar) : Legs.Factors G.Θ.primes (primeDiv W i) := Legs.factors W G.same i

theorem hasNumberFields [Sheaves L] [Places L] [HasCopies L] : HasNumberFields G.Θ := exists_cover _ W.splitting (fun p => (G.same p).symm) G.fieldCode

@[simps] def map (φ : Ext L L') : Ground (W.map φ) where
  Θ := G.Θ.map φ.weak
  primes_eq := by rw [W.splitting_map, Splitting.map_primes, ← G.primes_eq]; rfl
  fieldCode n g ne := let ⟨_, code, moves⟩ := G.fieldCode n g ne; W.splitting_map φ ▸ ⟨_, code.map φ, mt φ.eq_iff.1 moves⟩
  ideleCode i _ n := (G.ideleCode i n).map (·.map φ)

end Ground
end RayClassTheory

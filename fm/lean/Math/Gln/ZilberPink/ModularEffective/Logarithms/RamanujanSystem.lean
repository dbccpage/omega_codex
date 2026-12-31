import Mathlib
import Gln.ZilberPink.ModularEffective.Defs
import Gln.ZilberPink.ModularEffective.Logarithms.MoebiusRelations
import Gln.ZilberPink.Modular.Reduction.Ultrapower
import Gln.ZilberPink.Modular.Reduction.RamanujanEquations

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularEffective.B

open Filter Topology MvPolynomial
open ZilberPinkModular.Z (AnalyticOnUnitIntervalAlgebra OpenUnitInterval)

noncomputable section

theorem derivation_aeval_eq_sum_pderiv_subfield {k F κ : Type} [Field k] [Field F] [Algebra k ℂ] [Algebra ℂ F] [Algebra k F]
    [IsScalarTower k ℂ F] [Fintype κ] (D : Derivation ℂ F F) (y : κ → F) (G : MvPolynomial κ k) :
    D (aeval y G) = ∑ j, aeval y (pderiv j G) * D (y j) := by
  classical
  induction G using MvPolynomial.induction_on with
  | C c => simp [IsScalarTower.algebraMap_apply k ℂ F]
  | add p q hp hq => simp [add_mul, Finset.sum_add_distrib, hp, hq]
  | mul_X p i hp =>
    simp only [pderiv_mul, map_add, map_mul, aeval_X, add_mul, Finset.sum_add_distrib, D.leibniz, hp, smul_eq_mul,
      Finset.mul_sum]
    rw [add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun k _ => by ring
    · rw [Finset.sum_eq_single i (fun k _ hk => by simp [pderiv_X_of_ne hk.symm]) (by simp)]
      simp

def evC (s : OpenUnitInterval) : AnalyticOnUnitIntervalAlgebra →ₐ[ℂ] ℂ := (Pi.evalAlgHom ℂ (fun _ : OpenUnitInterval => ℂ) s).comp AnalyticOnUnitIntervalAlgebra.val

theorem evC_apply (s : OpenUnitInterval) (f : AnalyticOnUnitIntervalAlgebra) : evC s f = (f : OpenUnitInterval → ℂ) s := rfl

theorem ext_ev {f g : AnalyticOnUnitIntervalAlgebra} (h : ∀ s, evC s f = evC s g) : f = g := Subtype.ext (funext h)

theorem ne_of [IsDomain AnalyticOnUnitIntervalAlgebra] {f : AnalyticOnUnitIntervalAlgebra} (s : OpenUnitInterval) (hs : evC s f ≠ 0) : algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) f ≠ 0 :=
  fun h => hs (by rw [(map_eq_zero_iff _ (IsFractionRing.injective AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra))).1 h, map_zero])

def tAn (z : AnalyticOnUnitIntervalAlgebra) (hz : ∀ s, 0 < ((z : OpenUnitInterval → ℂ) s).im) : AnalyticOnUnitIntervalAlgebra := ⟨_, (ZilberPinkModular.Z.ramanujan_equations_along_analytic_arc _ z.2 hz).1⟩
def ramanujanPArc (z : AnalyticOnUnitIntervalAlgebra) (hz : ∀ s, 0 < ((z : OpenUnitInterval → ℂ) s).im) : AnalyticOnUnitIntervalAlgebra := ⟨_, (ZilberPinkModular.Z.ramanujan_equations_along_analytic_arc _ z.2 hz).2.1⟩
def ramanujanQArc (z : AnalyticOnUnitIntervalAlgebra) (hz : ∀ s, 0 < ((z : OpenUnitInterval → ℂ) s).im) : AnalyticOnUnitIntervalAlgebra := ⟨_, (ZilberPinkModular.Z.ramanujan_equations_along_analytic_arc _ z.2 hz).2.2.1⟩
def rAn (z : AnalyticOnUnitIntervalAlgebra) (hz : ∀ s, 0 < ((z : OpenUnitInterval → ℂ) s).im) : AnalyticOnUnitIntervalAlgebra := ⟨_, (ZilberPinkModular.Z.ramanujan_equations_along_analytic_arc _ z.2 hz).2.2.2.1⟩
def parameterArc : AnalyticOnUnitIntervalAlgebra := ⟨fun s => ((s : ℝ) : ℂ), ⟨Complex.ofRealCLM, fun t _ => Complex.ofRealCLM.analyticAt t,
  fun t => (Complex.ofRealCLM_apply _).symm⟩⟩

theorem evC_tAn (z : AnalyticOnUnitIntervalAlgebra) (hz : ∀ s, 0 < ((z : OpenUnitInterval → ℂ) s).im) (s : OpenUnitInterval) :
    evC s (tAn z hz) = tA z s := rfl

theorem ramanujan_system_fractionRing [IsDomain AnalyticOnUnitIntervalAlgebra] (D0 : Derivation ℂ (FractionRing AnalyticOnUnitIntervalAlgebra) (FractionRing AnalyticOnUnitIntervalAlgebra))
    (hD0 : ∀ f : AnalyticOnUnitIntervalAlgebra, ∃ g : AnalyticOnUnitIntervalAlgebra, (g : OpenUnitInterval → ℂ) = ZilberPinkModular.Z.dt f ∧
      D0 (algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) f) = algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) g)
    (z : AnalyticOnUnitIntervalAlgebra) (hz : ∀ s, 0 < ((z : OpenUnitInterval → ℂ) s).im) :
    D0 (algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) (ramanujanPArc z hz)) = D0 (algebraMap AnalyticOnUnitIntervalAlgebra _ (tAn z hz)) *
        (algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) (ramanujanPArc z hz) ^ 2 - algebraMap AnalyticOnUnitIntervalAlgebra _ (ramanujanQArc z hz)) ∧
      D0 (algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) (ramanujanQArc z hz)) = D0 (algebraMap AnalyticOnUnitIntervalAlgebra _ (tAn z hz)) *
        (4 * (algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) (ramanujanPArc z hz) * algebraMap AnalyticOnUnitIntervalAlgebra _ (ramanujanQArc z hz) -
          algebraMap AnalyticOnUnitIntervalAlgebra _ (rAn z hz))) ∧
      D0 (algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) (rAn z hz)) = D0 (algebraMap AnalyticOnUnitIntervalAlgebra _ (tAn z hz)) *
        (6 * (algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) (ramanujanPArc z hz) * algebraMap AnalyticOnUnitIntervalAlgebra _ (rAn z hz) -
          algebraMap AnalyticOnUnitIntervalAlgebra _ (ramanujanQArc z hz) ^ 2)) := by
  have h5 := (ZilberPinkModular.Z.ramanujan_equations_along_analytic_arc _ z.2 hz).2.2.2.2.1
  obtain ⟨gt, hgt, ht⟩ := hD0 (tAn z hz)
  obtain ⟨gp, hgp, hp⟩ := hD0 (ramanujanPArc z hz)
  obtain ⟨gq, hgq, hq⟩ := hD0 (ramanujanQArc z hz)
  obtain ⟨gr, hgr, hr⟩ := hD0 (rAn z hz)
  rw [ht, hp, hq, hr]
  refine ⟨?_, ?_, ?_⟩
  · have e : gp = gt * (ramanujanPArc z hz ^ 2 - ramanujanQArc z hz) := ext_ev fun s => by
      simp only [map_mul, map_sub, map_pow, evC_apply]
      rw [congrFun hgp s, congrFun hgt s]
      exact (h5 s).1
    rw [e]; simp only [map_mul, map_sub, map_pow]
  · have e : gq = gt * (4 * (ramanujanPArc z hz * ramanujanQArc z hz - rAn z hz)) := ext_ev fun s => by
      simp only [map_mul, map_sub, map_ofNat, evC_apply]
      rw [congrFun hgq s, congrFun hgt s]
      exact (h5 s).2.1
    rw [e]; simp only [map_mul, map_sub, map_ofNat]
  · have e : gr = gt * (6 * (ramanujanPArc z hz * rAn z hz - ramanujanQArc z hz ^ 2)) := ext_ev fun s => by
      simp only [map_mul, map_sub, map_ofNat, map_pow, evC_apply]
      rw [congrFun hgr s, congrFun hgt s]
      exact (h5 s).2.2.1
    rw [e]; simp only [map_mul, map_sub, map_ofNat, map_pow]

theorem qrF [IsDomain AnalyticOnUnitIntervalAlgebra] (z : AnalyticOnUnitIntervalAlgebra) (hz : ∀ s, 0 < ((z : OpenUnitInterval → ℂ) s).im) (s0 : OpenUnitInterval) :
    algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) (ramanujanQArc z hz) ^ 3 - algebraMap AnalyticOnUnitIntervalAlgebra _ (rAn z hz) ^ 2 ≠ 0 := by
  rw [← map_pow, ← map_pow, ← map_sub]
  refine ne_of s0 ?_
  simp only [map_sub, map_pow]
  exact sub_ne_zero.2 ((ZilberPinkModular.Z.ramanujan_equations_along_analytic_arc _ z.2 hz).2.2.2.2.1 s0).2.2.2.1

theorem xF [IsDomain AnalyticOnUnitIntervalAlgebra] (z : AnalyticOnUnitIntervalAlgebra) (hz : ∀ s, 0 < ((z : OpenUnitInterval → ℂ) s).im) (s0 : OpenUnitInterval) (jz : AnalyticOnUnitIntervalAlgebra)
    (hjz : ∀ s, (jz : OpenUnitInterval → ℂ) s = ZilberPinkModular.modularJComplex ((z : OpenUnitInterval → ℂ) s)) :
    1728 * algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) (ramanujanQArc z hz) ^ 3 /
      (algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) (ramanujanQArc z hz) ^ 3 - algebraMap AnalyticOnUnitIntervalAlgebra _ (rAn z hz) ^ 2) =
        algebraMap AnalyticOnUnitIntervalAlgebra _ jz := by
  have hxj : 1728 * ramanujanQArc z hz ^ 3 = jz * (ramanujanQArc z hz ^ 3 - rAn z hz ^ 2) := ext_ev fun s => by
    simp only [map_mul, map_sub, map_pow, map_ofNat, evC_apply, hjz]
    have h4 := ((ZilberPinkModular.Z.ramanujan_equations_along_analytic_arc _ z.2 hz).2.2.2.2.1 s).2.2.2.1
    have h5 := ((ZilberPinkModular.Z.ramanujan_equations_along_analytic_arc _ z.2 hz).2.2.2.2.1 s).2.2.2.2
    simp only [ZilberPinkModular.jInvariantOfEisenstein] at h5
    exact (div_eq_iff (sub_ne_zero.2 h4)).1 h5
  rw [div_eq_iff (qrF z hz s0)]
  have := congrArg (algebraMap AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra)) hxj
  simpa only [map_mul, map_sub, map_pow, map_ofNat] using this

end

end ModularEffective.B

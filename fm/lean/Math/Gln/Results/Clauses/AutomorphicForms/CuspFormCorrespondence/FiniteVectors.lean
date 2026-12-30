import Gln.Results.Clauses.AutomorphicForms.CuspFormCorrespondence.Steps
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.PolynomialRoots

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Topology

namespace MainClauses.ArithmeticGeometry.Dict

theorem map_eq_one {A B : Type} [CommRing A] [CommRing B] {n : ℕ} (f : A →+* B) {y : GL (Fin n) A} (h : ∀ a b, f ((y.val - 1) a b) = 0) :
    GeneralLinearGroup.map f y = 1 := by
  refine Units.ext (Matrix.ext fun a b => ?_)
  have := h a b
  rw [Matrix.sub_apply, map_sub, sub_eq_zero] at this
  refine this.trans ?_
  by_cases e : a = b <;> simp [Matrix.one_apply, e]

theorem s_vector : St_vector := fun k _ n σ e hn u he ψ m ne => by
  have hF := (RamanujanSelberg.isoB k n e he).2.1
  refine ⟨RamanujanSelberg.isoD RamanujanSelberg.isoB RamanujanSelberg.sanDom k n e ψ he (RamanujanSelberg.bdd k n σ hn u ψ m ne), ?_, ?_⟩
  · obtain ⟨D⟩ := LocalHarmonicAnalysis.NumberFieldFlath.dat σ
    obtain ⟨U, op, fix⟩ := GT.Bd.lev D LocalHarmonicAnalysis.NumberFieldFlath.tp (φ := ⟨ψ, m.1⟩) m
    have c : Continuous fun y => (e y).2 := continuous_snd.comp e.continuous_toFun
    have nb : ∀ᶠ y in 𝓝 1, (e y).2 ∈ U := (op.preimage c).mem_nhds (by
      show (e 1).2 ∈ U
      rw [map_one]
      exact U.one_mem)
    refine nb.mono fun y hy h g => ?_
    have z (w) (a b) : RamanujanSelberg.evI w ((y.val - 1) a b) = 0 := congrFun (h a b) w
    have one : e y = (1, (e y).2) := Prod.ext (Prod.ext
      (funext fun w => ((he y).1 w).trans (map_eq_one _ fun a b => by rw [RingHom.comp_apply, z, map_zero]))
      (funext fun w => ((he y).2.1 w).trans (map_eq_one _ fun a b => by rw [RingHom.comp_apply, z, map_zero]))) rfl
    show ψ (e (g * y)) = ψ (e g)
    rw [map_mul, one]
    exact fix _ hy _
  · filter_upwards [RamanujanSelberg.FiniteVectorLocalAveraging.ev_fix σ m, (LocalHarmonicAnalysis.flathAll k n σ).unr] with v fix sph
    obtain ⟨-, loc, iff, sat⟩ := RamanujanSelberg.satakeLocalComponentProperties_holds k n σ v
    obtain ⟨α, hα⟩ := iff.1 (sph _ loc)
    have eq : AutomorphicTensorProduct.sat (σ.loc v) = AutomorphicRepresentationsGL.ms α := sat α hα
    rw [eq]
    refine ⟨by simp, fun x hx g => ?_, fun ϖ hϖ i hi g => ?_⟩
    · show ψ (e (g * _)) = ψ (e g)
      rw [map_mul, hF]
      exact congrFun (fix x ((RamanujanSelberg.hkL k n v).1 ▸ hx)) (e g)
    · refine Eq.trans ?_ (RamanujanSelberg.upH RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds k n σ v α hα ψ m fix ϖ hϖ i hi (e g))
      simp only [RamanujanSelberg.hecke, map_mul, hF]

end MainClauses.ArithmeticGeometry.Dict

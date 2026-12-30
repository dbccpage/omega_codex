import Gln.Motives.AbelianVarieties.ClassicalResults.GaloisRepresentations.WeightOneSystems.GaloisStatements
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalGlobalCompatibility.GoodPlaces
import Gln.Reciprocity.AllWeights.GaloisRepresentations.IwahoriSemistable.Main

set_option autoImplicit false

noncomputable section

open NumberField IsDedekindDomain

namespace AbelianMotives.ClassicalResults₂.WeightOneSystems

open MainClauses.ArithmeticGeometry ReciprocityAllWeights.LocalGlobalCompatibility FontaineMazurTheory FontaineMazurTheory.Automorphy FontaineMazurTheory.Automorphy.CMFields FontaineMazurTheory.Local.Parameters.AtEll
open CharactersWithLocalConditions (Fld Qb)

theorem l_over : LiesOverIffEmbedding := fun k _ ℓ _ v => by
  refine ⟨fun mem => ?_, fun ⟨e, along⟩ => (along _).2 ?_⟩
  · let 𝔓 : Local.Parameters.PrimeAbove Qb ⟨ℓ, Fact.out⟩ :=
      ⟨(WeilDeligneTheory.ptV k v).P, (WeilDeligneTheory.ptV k v).max, map_natCast (algebraMap (𝓞 k) CharactersWithLocalConditions.Zb) ℓ ▸ (WeilDeligneTheory.ptV k v).ov.ge mem⟩
    obtain ⟨E⟩ := nonempty_embedding (ℓ := ℓ) (𝔓 := 𝔓) rfl
    exact ⟨E.1, fun z => (SetLike.ext_iff.1 (WeilDeligneTheory.ptV k v).ov z).symm.trans (E.3 (algebraMap (𝓞 k) CharactersWithLocalConditions.Zb z))⟩
  · obtain ⟨I, -, mem, iff⟩ := exists_ideal e
    simpa using (iff _).1 mem

theorem isDeRham_change {k : Fld} {ℓ n : ℕ} [Fact ℓ.Prime] {R : Gal(Qb/k) →* GL (Fin n) (PadicAlgCl ℓ)} {c : Qb ≃ₐ[k] AlgebraicClosure k}
    (h : IsDeRham (R.comp c.autCongr.symm.toMonoidHom)) (c' : Qb ≃ₐ[k] AlgebraicClosure k) : IsDeRham (R.comp c'.autCongr.symm.toMonoidHom) := fun e => by
  refine eq_top_mono (Submodule.span_mono fun d hd g s φ comm lift => ?_) (h (e.comp (c.symm.trans c').toRingEquiv.toRingHom))
  have := hd g (c.autCongr (c'.autCongr.symm s)) φ (fun x => by simpa using comm (c' (c.symm x))) lift
  rwa [show R.comp c.autCongr.symm.toMonoidHom (c.autCongr (c'.autCongr.symm s)) = R.comp c'.autCongr.symm.toMonoidHom s from
    congrArg R (c.autCongr.symm_apply_apply _)] at this

theorem l_galois : LGalois := fun k _ ℓ _ σ c n R v V g hV => by
  have triv : TrivialOnInertia (V.map σ.toRingHom) ↔ TrivialOnInertia V :=
    forall_congr' fun a => imp_congr_right fun _ => AutomorphicRepresentationsGL.Wf.map1 _ V a
  refine ⟨fun no 𝔓 max lies => ?_, fun e along => ?_, isDeRham_change g.3⟩
  · have hV' := (hV.resolve_right fun a => no a.1).2
    exact ⟨isUnramifiedWeilDeligne_map.trans (isUnramifiedWeilDeligne_iff no hV' max lies), triv.trans (trivial_iff_unipotent hV' max lies)⟩
  have hV' := (hV.resolve_left fun a => a.1 ((l_over k ℓ v).2 ⟨e, along⟩)).2
  have : Algebra.IsIntegral k Qb := .tower_top (R := ℚ)
  have back : (R.comp c.autCongr.symm.toMonoidHom).comp c.autCongr.toMonoidHom = R :=
    MonoidHom.ext fun a => congrArg R (c.autCongr.symm_apply_apply a)
  have cont : Continuous ((R.comp c.autCongr.symm.toMonoidHom).comp c.autCongr.toMonoidHom) := g.1.comp (Character.Euler.continuous_autCongr c)
  have dR : DeRham.Kummer.CoefficientsIn (ℓ := ℓ) ⊤ ((R.comp c.autCongr.symm.toMonoidHom).comp c.autCongr.toMonoidHom) := fun e φ v => by
    obtain ⟨f, mem, eq⟩ := g.3.coefficientsIn (e.comp c.symm.toRingEquiv.toRingHom) φ v
    exact ⟨f, mem, fun g s a => eq g _ fun x => by simpa using a (c.symm x)⟩
  rw [back] at cont dR
  refine ⟨isUnramifiedWeilDeligne_map.trans ?_, triv.trans (trivial_iff_isSemistable cont dR hV' along)⟩
  obtain ⟨e₀, H, ι, b, hU⟩ := hV'
  have same (z : 𝓞 k) : ‖e₀ (algebraMap k Qb z)‖ < 1 ↔ ‖e (algebraMap k Qb z)‖ < 1 :=
    (hU.mem_iff (algebraMap (𝓞 k) CharactersWithLocalConditions.Zb z)).symm.trans ((SetLike.ext_iff.1 (WeilDeligneTheory.ptV k v).ov z).trans (along z))
  exact ⟨fun u => (isCrystalline_of_isUnramifiedWeilDeligne cont dR hU u).move same,
    fun a => isUnramifiedWeilDeligne_of_isCrystalline cont dR hU (a.move fun z => (same z).symm)⟩

end AbelianMotives.ClassicalResults₂.WeightOneSystems

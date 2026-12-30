import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalGlobalCompatibility.Statement
import Gln.Reciprocity.AllWeights.GaloisRepresentations.AutomorphicToGalois.InfinitesimalCharacter
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalGlobalCompatibility.TateTwist
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalGlobalCompatibility.FontaineTateTwist
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalGlobalCompatibility.HodgeTateWeights
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalGlobalCompatibility.FormParameters

open Filter Matrix IsDedekindDomain
open NumberField hiding Place

namespace ReciprocityAllWeights.LocalGlobalCompatibility

open FontaineMazurTheory FontaineMazurTheory.Automorphy FontaineMazurTheory.Automorphy.CMFields FontaineMazurTheory.Automorphy.Parameters FontaineMazurTheory.Local FontaineMazurTheory.Local.Parameters.AtEll

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {ℓ r : ℕ} [Fact ℓ.Prime] {σ : PadicAlgCl ℓ ≃+* ℂ} {m : ℤ}
  {R R' : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ)} {P : AutomorphicRepresentationsGL.Cusp F (Fin r)} {v : HeightOneSpectrum (𝓞 F)}
  {V V' : WeilDeligneTheory.WeilDeligneRep₂ (WeilDeligneTheory.ptV F v).k (WeilDeligneTheory.ptV F v).P (PadicAlgCl ℓ) r} {e : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ}

theorem par_eq (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (pos : 0 < r) {w : ℕ} {π : AutomorphicRepresentationsGL.Cusp F (Fin r)} (k : IsTateTwistWeilDeligne m V V')
    (h : IsParameterOf σ.toRingHom w (AutomorphicRepresentationsGL.Cusp.par (WeilDeligneTheory.ptV F v) π) V') :
    WeilDeligneTheory.WeilDeligneRep₂.par (V.map σ.toRingHom) = AutomorphicRepresentationsGL.Cusp.par (WeilDeligneTheory.ptV F v) (π.twAbs ((m - w / 2 : ℝ) : ℂ)) := by
  rw [par_twAbs S pos, ← show _ = _ from h, k.par, shift_shift]
  refine ((shift_shift (x := WeilDeligneTheory.ptV F v) _ _ _).trans ?_).symm
  rw [show (m - w / 2 + w / 2 + -m : ℝ) = 0 by ring]
  exact shift_zero (x := WeilDeligneTheory.ptV F v) _

theorem isExact_of_isCompatible (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (i : CharactersWithLocalConditions.Qb ≃ₐ[F] AlgebraicClosure F) {ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)}
    (h : GaloisAwayFromEll.IsCompatible i σ ρ P) : ∃ w, IsExact σ (ρ.comp i.autCongr.toMonoidHom) P w := by
  obtain ⟨m, w, R', π, u, tw, eq, tempered, away, above, infinity, weights⟩ := h
  replace tw := isTwist_of i tw
  obtain rfl : P = π.twAbs ((((m : ℤ) : ℝ) - w / 2 : ℝ) : ℂ) := Subtype.ext (by rw [AutomorphicRepresentationsGL.Cusp.twAbs_val, eq]; push_cast; rfl)
  refine ⟨w - 2 * m, ⟨π, u, ?_, tempered⟩, fun v k => ⟨?_, fun V hV => ?_⟩, fun v k => ⟨?_, fun V hV => ?_⟩, fun e => ?_, fun v e c place conj => ?_⟩
  · rw [← AutomorphicRepresentationsGL.Cusp.twAbs_val, BaseChangeAndInduction.CuspFormLocalComponents₂.twAbs_add]
    exact congrArg Subtype.val ((BaseChangeAndInduction.CuspFormLocalComponents₂.twAbs_zero π).symm.trans (congrArg _ (by push_cast; ring)))
  · obtain ⟨V', hV'⟩ := (away v k).1
    exact (exists_isTateTwistWeilDeligne₂ (-m) V').imp fun _ t => tw.symm.isWeilDeligne_tateTwist t k hV'
  · obtain ⟨V', t⟩ := exists_isTateTwistWeilDeligne₂ (v := v) m V
    exact par_eq S u.1 t ((away v k).2 V' (tw.isWeilDeligne_tateTwist t k hV))
  · obtain ⟨V', hV'⟩ := (above v k).1
    exact (exists_isTateTwistWeilDeligne₂ (-m) V').imp fun _ t => tw.symm.isFontaine t hV'
  · obtain ⟨V', t⟩ := exists_isTateTwistWeilDeligne₂ (v := v) m V
    exact par_eq S u.1 t ((above v k).2 V' (tw.isFontaine t hV))
  · obtain ⟨a, ha, par⟩ := weights e
    have own := tw.symm.hasWeights (hasWeights_of_hasTateWeights ha)
    refine ⟨⟨_, own, fun b hb => hb.unique own⟩, fun b hb => ?_⟩
    rw [hb.unique own, GaloisAwayFromEll.archimedeanParameter_twist_abs, show π.parameterAtEmbedding _ = _ from par]
    simp only [Multiset.map_map, Function.comp_def]
    exact Multiset.map_congr rfl fun a _ => Prod.ext (by ring) (by push_cast; ring)
  · have sign := infinity.sign v e c place conj
    rw [traceOfJ_twAbs u.1, tw.symm.trace_conj conj, map_mul, show σ (R' c).val.trace = _ from sign, map_zpow₀, map_neg, map_one, ← mul_assoc,
      sub_eq_add_neg, zpow_add₀ Complex.I_ne_zero, zpow_natCast, ← mul_neg, _root_.zpow_mul, zpow_ofNat, Complex.I_sq, mul_comm (Complex.I ^ w)]

theorem untwisted_of (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) : Untwisted := fun h F _ i ℓ _ σ r ρ P pos g k =>
  isExact_of_isCompatible S i ((h.2 F i ℓ σ r pos).compatible ρ P g k)

end ReciprocityAllWeights.LocalGlobalCompatibility

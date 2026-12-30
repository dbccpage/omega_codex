import Gln.Functoriality.SmallRank.GaloisRepresentations.Crystallinity.WeightCombinatorics
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CongruenceRelation.WeightZeroStatement
section
open scoped NumberField Classical Topology
open NumberField IsDedekindDomain Filter
open AdelicSymplecticBasics (Pl Fv toV)
open AutomorphicRepresentationsGL (IdeleGroup₃ FiniteAdeles₄ ev principalIdele₂ localIdeleEmbedding₂ IntegralFiniteAdeleUnits Uf)
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori.UniformiserIdeleRatio
open UnitaryTraceFormula.UnramifiedReciprocity UnitaryTraceFormula.CMHeckeCharacter
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem y_nu {w : Pl E} (hw : AutomorphyLiftingStatement.conjPlace E w ≠ w) : (fI E (localIdeleEmbedding₂ w (SymplecticTransfer.unif w))).2 ∉ IntegralFiniteAdeleUnits E := fun h => by
  have := AutomorphicRepresentationsGL.mem_integralFiniteAdeleUnits_iff.1 h w
  rw [eval_divIdeleConj, eval_localIdele_self₄, eval_conj_localIdele_of_ne (Ne.symm hw), div_one, SymplecticTransfer.norm_unif] at this
  exact (SymplecticTransfer.one_lt_residueCard₇ w).ne' (inv_eq_one.1 this)

theorem uniformiser_idele_not_mem_rational_sup_units {v₀ w : Pl E} (hvw : v₀ ≠ w) (hvc : v₀ ≠ AutomorphyLiftingStatement.conjPlace E w) (hw : AutomorphyLiftingStatement.conjPlace E w ≠ w) :
    ∃ (ε : ℝ) (h0 : 0 < ε), ∀ (ε' : ℝ) (h0' : 0 < ε'), ε' ≤ ε →
      fI E (localIdeleEmbedding₂ w (SymplecticTransfer.unif w)) ∉ ((fI E).comp (principalIdele₂ E)).range ⊔ DeepLevelSubgroup v₀ h0' := by
  set y := fI E (localIdeleEmbedding₂ w (SymplecticTransfer.unif w)) with hy
  have yv : AutomorphicRepresentationsGL.ev v₀ y.2.val = 1 := by rw [hy, eval_divIdeleConj, eval_localIdele_of_ne₅ hvw, eval_conj_localIdele_of_ne hvc, div_one]
  have ea : ∀ p : Eˣ, (fI E).comp (principalIdele₂ E) p = principalIdele₂ E (p / st p) := fun p => by
    show fI E (principalIdele₂ E p) = _
    rw [divIdeleConj_apply, ideleConj_principal₂, map_div]
  by_cases hex : ∃ p₀ : Eˣ, (y * (principalIdele₂ E (p₀ / st p₀))⁻¹).2 ∈ IntegralFiniteAdeleUnits E
  · obtain ⟨p₀, hp₀⟩ := hex
    set g₀ := p₀ / st p₀ with hg₀
    have ne1 : ∀ b ∈ {a : Eˣ | principalIdele₂ E a ∈ NormOneIntegralIdeles E}, g₀ * b ≠ 1 := fun b hb e => by
      have e1 : g₀ = b⁻¹ := eq_inv_of_mul_eq_one_left e
      have u1 : (principalIdele₂ E g₀).2 ∈ IntegralFiniteAdeleUnits E := by rw [e1, map_inv]; exact inv_mem hb.2
      refine y_nu hw ?_
      have : y.2 = (y * (principalIdele₂ E g₀)⁻¹).2 * (principalIdele₂ E g₀).2 := by simp
      rw [this]
      exact mul_mem hp₀ u1
    have ev1 : ∀ b ∈ {a : Eˣ | principalIdele₂ E a ∈ NormOneIntegralIdeles E}, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < ‖toV v₀ (g₀ * b).val - 1‖ := by
      intro b hb
      have pos : 0 < ‖toV v₀ (g₀ * b).val - 1‖ := by
        refine norm_pos_iff.2 fun h => ne1 b hb (Units.ext ((toV v₀).injective ?_))
        rw [Units.val_one, map_one]
        exact sub_eq_zero.1 h
      exact (gt_mem_nhds pos).filter_mono nhdsWithin_le_nhds
    have ev2 := (eventually_all_finite CC_fin).2 ev1
    obtain ⟨ε, h1, h0⟩ := (ev2.and self_mem_nhdsWithin).exists
    refine ⟨ε, h0, fun ε' h0' hle hm => ?_⟩
    obtain ⟨a, ⟨p, rfl⟩, u, hu, e⟩ := Subgroup.mem_sup.1 hm
    rw [ea] at e
    set b := (p / p₀) / st (p / p₀) with hb
    have hbg : b = (p / st p) * g₀⁻¹ := by
      rw [hb, hg₀, show st (p / p₀) = st p / st p₀ from map_div (Units.map (AutomorphicRepresentationsGL.cc0 E).toMonoidHom) p p₀,
        div_div_div_comm, div_eq_mul_inv]
    have bS : b ∈ {a : Eˣ | principalIdele₂ E a ∈ NormOneIntegralIdeles E} := by
      refine mem_CC (p / p₀) ?_
      have : principalIdele₂ E ((p / p₀) / st (p / p₀)) = (y * (principalIdele₂ E g₀)⁻¹) * u⁻¹ := by
        rw [← hb, hbg, map_mul, map_inv, ← e, mul_right_comm _ u, mul_inv_cancel_right]
      rw [this]
      exact mul_mem hp₀ (inv_mem hu.1)
    have gb : g₀ * b = p / st p := by rw [hbg, mul_comm, mul_assoc, inv_mul_cancel, mul_one]
    have k1 := h1 b bS
    rw [gb] at k1
    have e2 : toV v₀ (p / st p : Eˣ).val * AutomorphicRepresentationsGL.ev v₀ u.2.val = 1 := by
      have := congrArg (fun z : IdeleGroup₃ E => AutomorphicRepresentationsGL.ev v₀ z.2.val) e
      simp only [Prod.snd_mul, Units.val_mul, map_mul] at this
      rw [yv] at this
      exact this
    have n1 : ‖AutomorphicRepresentationsGL.ev v₀ u.2.val‖ = 1 := AutomorphicRepresentationsGL.mem_integralFiniteAdeleUnits_iff.1 hu.1 v₀
    have : ‖toV v₀ (p / st p : Eˣ).val - 1‖ = ‖AutomorphicRepresentationsGL.ev v₀ u.2.val - 1‖ := by
      have e3 : toV v₀ (p / st p : Eˣ).val - 1 = toV v₀ (p / st p : Eˣ).val * (1 - AutomorphicRepresentationsGL.ev v₀ u.2.val) := by
        linear_combination e2
      have n2 : ‖toV v₀ (p / st p : Eˣ).val‖ = 1 := by
        have := congrArg norm e2
        rwa [norm_mul, n1, mul_one, norm_one] at this
      rw [e3, norm_mul, n2, one_mul, norm_sub_rev]
    have hu2 : ‖AutomorphicRepresentationsGL.ev v₀ u.2.val - 1‖ < ε' := hu.2
    linarith
  · refine ⟨1, one_pos, fun ε' h0' _ hm => hex ?_⟩
    obtain ⟨a, ⟨p, rfl⟩, u, hu, e⟩ := Subgroup.mem_sup.1 hm
    rw [ea] at e
    refine ⟨p, ?_⟩
    have : y * (principalIdele₂ E (p / st p))⁻¹ = u := by rw [← e, mul_comm, inv_mul_cancel_left]
    rw [this]
    exact hu.1
end EichlerShimuraIwahori.UniformiserIdeleRatio
end
end
section
open scoped NumberField Classical ComplexConjugate
open NumberField IsDedekindDomain Filter Topology WithZero Polynomial
open AdelicSymplecticBasics (Pl Fv toV)
open AutomorphicRepresentationsGL (IdeleGroup₃ FiniteAdeles₄ CP RP principalIdele₂ coE localIdeleEmbedding₂ IntegralFiniteAdeleUnits Uf uC Hecke Cusp)
open CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori.TwoCharactersOfWeightExistence
open UnramifiedReciprocity CMHeckeCharacter Crystallinity.ResiduallyMultiplicityFree

theorem existsTwoCharactersOfWeight_holds₂ : ExistsTwoCharactersOfWeight := by
  intro E _ _ hU T a w ha hwT hcw
  obtain ⟨v₀, p, hv, hT, pp, hB, pv⟩ := Crystallinity.ResiduallyMultiplicityFree.ex_place (E := E) (T ∪ T.image (AutomorphyLiftingStatement.conjPlace E)) 0
  obtain ⟨ε₀, e0, _, key₀, _⟩ := sep hv
  have vw : v₀ ≠ w := fun e => hT (by rw [e]; exact Finset.mem_union_left _ hwT)
  have vc : v₀ ≠ AutomorphyLiftingStatement.conjPlace E w := fun e =>
    hT (by rw [e]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hwT))
  obtain ⟨ε₁, e1, hy₁⟩ := UniformiserIdeleRatio.uniformiser_idele_not_mem_rational_sup_units vw vc hcw
  have h0 : 0 < min ε₀ ε₁ := lt_min e0 e1
  have key : ∀ q : Eˣ, fI E (principalIdele₂ E q) ∈ DeepLevelSubgroup v₀ h0 → st q = q := fun q hq =>
    key₀ q ⟨hq.1, lt_of_lt_of_le hq.2 (min_le_left _ _)⟩
  have hy := hy₁ _ h0 (min_le_right _ _)
  let a₀ : (E →+* ℂ) → ℤ := fun τ => a τ 0
  let b : AutomorphicRepresentationsGL.CP E → ℤ := fun i => a₀ i.1.embedding
  have ea : (fun τ (_ : Fin 1) => a₀ τ) = a := funext fun τ => funext fun i => by rw [Subsingleton.elim i 0]
  have ha₀ : ∀ τ, a₀ (AutomorphicRepresentationsGL.conjugation₂ τ) = -a₀ τ := fun τ => ha τ 0
  obtain ⟨κ, κU, κn, κr⟩ := ex_kap key (MonoidHom.comp (tH b) (MonoidHom.comp (fI E) (principalIdele₂ E)))
    (fun q => norm_tH _ _) (fun q h => by
      show tH b (fI E (principalIdele₂ E q)) = 1
      rw [show fI E (principalIdele₂ E q) = 1 by rw [divIdeleConj_apply, ideleConj_principal₂, h, div_self'], map_one])
  obtain ⟨κ', κ'H, κ'n, κ'y⟩ := ex_ne _ hy
  have κc := cont_of_open κ _ (isOpen_deepLevelSubgroup v₀ h0) κU
  have c1 : Continuous (tH b * κ) := (tH_cont b).mul κc
  have r1 : ∀ q, (tH b * κ) (fI E (principalIdele₂ E q)) = 1 := fun q => by
    show tH b _ * κ _ = 1
    rw [κr]
    exact mul_inv_cancel _
  have n1 : ∀ x, ‖(((tH b * κ) x : ℂˣ) : ℂ)‖ = 1 := fun x => by
    show ‖((tH b x * κ x : ℂˣ) : ℂ)‖ = 1
    rw [Units.val_mul, norm_mul, norm_tH, κn, one_mul]
  have i1 : ∀ (i : AutomorphicRepresentationsGL.CP E) (z : ℂˣ), (tH b * κ) (fI E ((1, Pi.mulSingle i z), 1)) = (uC z / z) ^ a₀ i.1.embedding :=
    fun i z => by
      show tH b _ * κ _ = _
      rw [κU _ (fI_mem_UU_of_snd_eq_one rfl h0), mul_one, tH_fin]
  have wT : ∀ u ∈ T, ∀ y : (Fv E u)ˣ, ‖y.val‖ = 1 → fI E (localIdeleEmbedding₂ u y) ∈ DeepLevelSubgroup v₀ h0 := fun u hu y hy' =>
    fI_jI_mem_UU_of_norm_eq_one h0 (fun e : v₀ = u => hT (by rw [e]; exact Finset.mem_union_left _ hu))
      (fun e : v₀ = AutomorphyLiftingStatement.conjPlace E u => hT (by rw [e]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu))) y hy'
  have one : ∀ (l : IdeleGroup₃ E →* ℂˣ), (∀ u ∈ DeepLevelSubgroup v₀ h0, l u = 1) → (∀ q, l (fI E (principalIdele₂ E q)) = 1) → (∀ x, ‖(l x : ℂ)‖ = 1) →
      ∃ (c : Continuous (tH b * κ * l)) (r : ∀ q, (tH b * κ * l) (fI E (principalIdele₂ E q)) = 1),
        Coh a (hk _ c r).cusp ∧ SphIn (hk _ c r).cusp ∧ ∀ u ∈ T, ((hk _ c r).cusp.loc u).Sph := fun l lU lr ln => by
    have lc := cont_of_open l _ (isOpen_deepLevelSubgroup v₀ h0) lU
    have c2 : Continuous (tH b * κ * l) := c1.mul lc
    have r2 : ∀ q, (tH b * κ * l) (fI E (principalIdele₂ E q)) = 1 := fun q => by
      show (tH b * κ) _ * l _ = 1
      rw [r1, lr, one_mul]
    have n2 : ∀ x, ‖(((tH b * κ * l) x : ℂˣ) : ℂ)‖ = 1 := fun x => by
      show ‖(((tH b * κ) x * l x : ℂˣ) : ℂ)‖ = 1
      rw [Units.val_mul, norm_mul, n1, ln, one_mul]
    have i2 : ∀ (i : AutomorphicRepresentationsGL.CP E) (z : ℂˣ), (tH b * κ * l) (fI E ((1, Pi.mulSingle i z), 1)) = (uC z / z) ^ a₀ i.1.embedding :=
      fun i z => by
        show (tH b * κ) _ * l _ = _
        rw [lU _ (fI_mem_UU_of_snd_eq_one rfl h0), mul_one, i1]
    have u2 : ∀ (u : AdelicSymplecticBasics.Pl E) (y : (Fv E u)ˣ), fI E (localIdeleEmbedding₂ u y) ∈ DeepLevelSubgroup v₀ h0 → (hk _ c2 r2).loc u y = 1 := fun u y m =>
      loc_eq_one_of_divIdeleConj_localIdele _ c2 r2 y (by
        show (tH b * κ) _ * l _ = 1
        rw [lU _ m, mul_one]
        show tH b _ * κ _ = 1
        rw [infinityTypeChar_divIdeleConj_localIdele, κU _ m, one_mul])
    have C2 := coh _ c2 r2 a₀ ha₀ n2 i2
    rw [ea] at C2
    exact ⟨c2, r2, C2, fun u h => LocalCoefficients.Lift.sph_of fun y _ => u2 u y (fI_jI_mem_UU_of_cPl_eq_self h0 hv h y),
      fun u hu => LocalCoefficients.Lift.sph_of fun y hy' => u2 u y (wT u hu y hy')⟩
  obtain ⟨c, r, C, S, Tt⟩ := one 1 (fun _ _ => rfl) (fun _ => rfl) fun _ => by simp
  obtain ⟨c', r', C', S', T'⟩ := one κ' (fun u hu => κ'H u (Subgroup.mem_sup_right hu))
    (fun q => κ'H _ (Subgroup.mem_sup_left ⟨q, rfl⟩)) κ'n
  refine ⟨hk _ c r, hk _ c' r', C, C', S, S', fun u hu => ⟨Tt u hu, T' u hu⟩, fun e => κ'y ?_⟩
  rw [Hecke.loc_apply, Hecke.loc_apply] at e
  have e' : (tH b * κ * 1) (fI E (localIdeleEmbedding₂ w (SymplecticTransfer.unif w))) = (tH b * κ * κ') (fI E (localIdeleEmbedding₂ w (SymplecticTransfer.unif w))) := e
  simp only [MonoidHom.mul_apply, MonoidHom.one_apply, mul_one] at e'
  exact (mul_eq_left.1 e'.symm)
end EichlerShimuraIwahori.TwoCharactersOfWeightExistence
end
end

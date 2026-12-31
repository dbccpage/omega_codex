import Gln.Reciprocity.RegularWeight.NumberFields.CMFields.ConjugatePlaces
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.HeckeSystem
import Gln.Functoriality.SmallRank.HeckeAlgebras.DegreeShifting.Statements
import Gln.Functoriality.SmallRank.Assembly.VanishingBelowMiddleDegree.TrivialCharacter
import Gln.Reciprocity.RegularWeight.AutomorphicForms.CharacteristicZeroLift.LatticeStatements
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa unitaryLocalComponent unitaryProductLevel₂ IsLocalUnitaryEmbedding)
open ArithmeticGroupCohomology (Level dbl)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace SplitHeckeIdealCommutation
open ComponentCommutation SplitPlaceConjugateComponent

theorem ideal_hecke {S 𝒢 : Type} [CommRing S] [Group 𝒢] (L : Level S 𝒢) {t} (h : t ∈ L.ideal) : t ∈ L.hecke :=
  fun x _ => L.ideal.mul_mem_left x h
theorem comm_congr {S 𝒢 : Type} [CommRing S] [Group 𝒢] (L : Level S 𝒢) {h h' d d' : MonoidAlgebra S 𝒢} (m : h ∈ L.hecke)
    (m' : h' ∈ L.hecke) (c : h * h' - h' * h ∈ L.ideal) (e : h - d ∈ L.ideal) (e' : h' - d' ∈ L.ideal) :
    d * d' - d' * d ∈ L.ideal := by
  have key : d * d' - d' * d = (h * h' - h' * h) - h * (h' - d') - (h - d) * h' + (h - d) * (h' - d') + h' * (h - d) +
      (h' - d') * h - (h' - d') * (h - d) := by noncomm_ring
  rw [key]
  exact sub_mem (add_mem (add_mem (add_mem (sub_mem (sub_mem c (L.ideal.mul_mem_left _ e')) (m' _ e))
    (L.ideal.mul_mem_left _ e')) (L.ideal.mul_mem_left _ e)) (m _ e')) (L.ideal.mul_mem_left _ e)
theorem level_eq {S 𝒢 : Type} [CommRing S] [Group 𝒢] (R : Level S 𝒢) (K : Subgroup 𝒢) (hK : R.K = K) (hχ : ∀ k, R.χ k = 1) :
    R = Level.triv S K := by
  obtain ⟨K', χ⟩ := R
  obtain rfl : K' = K := hK
  show _ = Level.mk _ 1
  congr 1
  exact MonoidHom.ext hχ
theorem dbl_map {S G H : Type} [CommRing S] [Group G] [Group H] (j : H →* G) (K : Subgroup H) (δ : H)
    (hf : (MulAction.orbit K (δ : H ⧸ K)).Finite) :
    dbl S j K δ = MonoidAlgebra.mapDomain j (dbl S (MonoidHom.id H) K δ) := by
  rw [dbl, dbl, finsum_mem_eq_finite_toFinset_sum _ hf, finsum_mem_eq_finite_toFinset_sum _ hf]
  have := map_sum (MonoidAlgebra.mapDomainRingHom S j) (fun h : H ⧸ K => MonoidAlgebra.single ((MonoidHom.id H) h.out) (1 : S)) hf.toFinset
  refine Eq.trans ?_ this.symm
  refine Finset.sum_congr rfl fun h _ => ?_
  show _ = MonoidAlgebra.mapDomain j _
  simp [MonoidAlgebra.mapDomain_single]
theorem mapDomain_mul_comm {S 𝒢 H H' : Type} [CommRing S] [Group 𝒢] [Group H] [Group H'] (j : H →* 𝒢) (j' : H' →* 𝒢)
    (hc : ∀ h h', Commute (j h) (j' h')) (t : MonoidAlgebra S H) (t' : MonoidAlgebra S H') :
    MonoidAlgebra.mapDomain j t * MonoidAlgebra.mapDomain j' t' = MonoidAlgebra.mapDomain j' t' * MonoidAlgebra.mapDomain j t := by
  induction t using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [MonoidAlgebra.mapDomain_add, add_mul, mul_add, ha, hb]
  | single h c =>
    induction t' using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [MonoidAlgebra.mapDomain_add, add_mul, mul_add, ha, hb]
    | single h' c' =>
      simp only [MonoidAlgebra.mapDomain_single, MonoidAlgebra.single_mul_single, (hc h h').eq, mul_comm c]

variable [Rank] {E : Type} [Field E] [NumberField E] [IsCMField E] (Λ : Type) [CommRing Λ]

theorem loc (w : Pl E) {δ δ' : GL (Fin (2 * Rank.r)) (Fv E w)} (hd : ∀ i j, i ≠ j → δ.val i j = 0)
    (hd' : ∀ i j, i ≠ j → δ'.val i j = 0) :
    dbl Λ (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) δ ∈ (Level.triv Λ (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)))).hecke ∧
    dbl Λ (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) δ * dbl Λ (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) δ' -
      dbl Λ (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) δ' * dbl Λ (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) δ
      ∈ (Level.triv Λ (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)))).ideal := by
  set Lk : Level Λ (GL (Fin (2 * Rank.r)) (Fv E w)) := Level.triv Λ (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) with hLk
  have hl : ArithmeticGroupCohomology.IsLocLev Lk (fun _ _ => 0) := Or.inl ⟨ArithmeticGroupCohomology.LevelIdealQuotient.maximalCompact_eq_integralGL₄.symm, rfl⟩
  have dm : ∀ t : GL (Fin (2 * Rank.r)) (Fv E w), (∀ i j, i ≠ j → t.val i j = 0) → ArithmeticGroupCohomology.IsDom Lk t := fun t ht =>
    ⟨ht, Or.inl ArithmeticGroupCohomology.LevelIdealQuotient.maximalCompact_eq_integralGL₄.symm⟩
  obtain ⟨-, m1, c1, -, -, k1⟩ := ArithmeticGroupCohomology.locComm E w (2 * Rank.r) Λ Lk _ hl δ δ' (dm _ hd) (dm _ hd')
  obtain ⟨-, m2, -, -, -, k2⟩ := ArithmeticGroupCohomology.locComm E w (2 * Rank.r) Λ Lk _ hl δ' δ (dm _ hd') (dm _ hd)
  have e1 := k1 ArithmeticGroupCohomology.LevelIdealQuotient.maximalCompact_eq_integralGL₄.symm rfl
  have e2 := k2 ArithmeticGroupCohomology.LevelIdealQuotient.maximalCompact_eq_integralGL₄.symm rfl
  have md : dbl Λ (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) δ ∈ Lk.hecke := by
    have := sub_mem m1 (ideal_hecke Lk e1)
    rwa [sub_sub_cancel] at this
  exact ⟨md, comm_congr Lk m1 m2 c1 e1 e2⟩

end SplitHeckeIdealCommutation
end AutomorphicCohomology
end
end
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa unitaryLocalComponent unitaryProductLevel₂ IsLocalUnitaryEmbedding)
open ArithmeticGroupCohomology (Level dbl)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace SplitHeckePlaceCommutation
open ComponentCommutation SplitPlaceConjugateComponent SplitHeckeIdealCommutation
variable [Rank] {E : Type} [Field E] [NumberField E] [IsCMField E] (Λ : Type) [CommRing Λ]

theorem mapDomain_comp_monoidHom {H H' G : Type} [Group H] [Group H'] [Group G] (f : H' →* G) (g : H →* H')
    (x : MonoidAlgebra Λ H) :
    MonoidAlgebra.mapDomain (f.comp g) x = MonoidAlgebra.mapDomain f (MonoidAlgebra.mapDomain g x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp [MonoidAlgebra.mapDomain_zero]
  | add a b ha hb => simp only [MonoidAlgebra.mapDomain_add, ha, hb]
  | single h c => simp [MonoidAlgebra.mapDomain_single]

theorem res_eq {J : ∀ w : Pl E, Subgroup (GL (Fin (2 * Rank.r)) (Fv E w))} (L : Level Λ (UUa E)) (hK : L.K = unitaryProductLevel₂ J)
    {w : Pl E} {j : GL (Fin (2 * Rank.r)) (Fv E w) →* UUa E} (hj : IsLocalUnitaryEmbedding w j)
    (h1 : J w = SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) (h2 : J (UnitaryLift.cP w) = SymplecticTransfer.IntegralGLSubgroup _ (Fin (2 * Rank.r)))
    (hχ : ∀ k : L.K, (∀ u, u ≠ w → u ≠ UnitaryLift.cP w → unitaryLocalComponent u k.1 = 1) → L.χ k = 1) :
    L.res j = Level.triv Λ (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) := by
  refine level_eq _ _ (Subgroup.ext fun h => ?_) fun k => ?_
  · show j h ∈ L.K ↔ _
    rw [hK]
    exact (prod_at J w j h1 h2 hj).1 h
  · show L.χ (j.subgroupComap L.K k) = 1
    exact hχ _ fun u e e' => hj.other k.1 u e e'

theorem glob {J : ∀ w : Pl E, Subgroup (GL (Fin (2 * Rank.r)) (Fv E w))} (L : Level Λ (UUa E)) (hK : L.K = unitaryProductLevel₂ J)
    {w : Pl E} {j : GL (Fin (2 * Rank.r)) (Fv E w) →* UUa E} (hj : IsLocalUnitaryEmbedding w j)
    (h1 : J w = SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) (h2 : J (UnitaryLift.cP w) = SymplecticTransfer.IntegralGLSubgroup _ (Fin (2 * Rank.r)))
    (hχ : ∀ k : L.K, (∀ u, u ≠ w → u ≠ UnitaryLift.cP w → unitaryLocalComponent u k.1 = 1) → L.χ k = 1) :
    (∀ t ∈ (Level.triv Λ (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)))).ideal, MonoidAlgebra.mapDomain j t ∈ L.ideal) ∧
    (∀ t ∈ (Level.triv Λ (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)))).hecke, MonoidAlgebra.mapDomain j t ∈ L.hecke) := by
  obtain ⟨g1, g2, -⟩ := ArithmeticGroupCohomology.locGlob Λ _ _ L j (fun x hx => by
    rw [hK] at hx ⊢
    exact (prod_at J w j h1 h2 hj).2 x hx)
  rw [res_eq Λ L hK hj h1 h2 hχ] at g1 g2
  exact ⟨g1, g2⟩

theorem place_mem {J : ∀ w : Pl E, Subgroup (GL (Fin (2 * Rank.r)) (Fv E w))} (L : Level Λ (UUa E)) (hK : L.K = unitaryProductLevel₂ J)
    {w : Pl E} {j : GL (Fin (2 * Rank.r)) (Fv E w) →* UUa E} (hj : IsLocalUnitaryEmbedding w j)
    (h1 : J w = SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) (h2 : J (UnitaryLift.cP w) = SymplecticTransfer.IntegralGLSubgroup _ (Fin (2 * Rank.r)))
    (hχ : ∀ k : L.K, (∀ u, u ≠ w → u ≠ UnitaryLift.cP w → unitaryLocalComponent u k.1 = 1) → L.χ k = 1)
    {δ : GL (Fin (2 * Rank.r)) (Fv E w)} (hd : ∀ i j, i ≠ j → δ.val i j = 0) :
    dbl Λ j (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) δ ∈ L.hecke := by
  rw [dbl_map _ _ _ (orb_fin w δ)]
  exact (glob Λ L hK hj h1 h2 hχ).2 _ (loc Λ w hd hd).1

theorem place_comm {J : ∀ w : Pl E, Subgroup (GL (Fin (2 * Rank.r)) (Fv E w))} (L : Level Λ (UUa E)) (hK : L.K = unitaryProductLevel₂ J)
    {w : Pl E} {j : GL (Fin (2 * Rank.r)) (Fv E w) →* UUa E} (hj : IsLocalUnitaryEmbedding w j)
    (h1 : J w = SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) (h2 : J (UnitaryLift.cP w) = SymplecticTransfer.IntegralGLSubgroup _ (Fin (2 * Rank.r)))
    (hχ : ∀ k : L.K, (∀ u, u ≠ w → u ≠ UnitaryLift.cP w → unitaryLocalComponent u k.1 = 1) → L.χ k = 1)
    {δ δ' : GL (Fin (2 * Rank.r)) (Fv E w)} (hd : ∀ i j, i ≠ j → δ.val i j = 0) (hd' : ∀ i j, i ≠ j → δ'.val i j = 0) :
    dbl Λ j (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) δ * dbl Λ j (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) δ' -
      dbl Λ j (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) δ' * dbl Λ j (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) δ ∈ L.ideal := by
  rw [dbl_map _ _ _ (orb_fin w δ), dbl_map _ _ _ (orb_fin w δ')]
  have : MonoidAlgebra.mapDomainRingHom Λ j _ ∈ L.ideal := (glob Λ L hK hj h1 h2 hχ).1 _ (loc Λ w hd hd').2
  rw [map_sub, map_mul, map_mul] at this
  exact this

theorem cross {J : ∀ w : Pl E, Subgroup (GL (Fin (2 * Rank.r)) (Fv E w))} (L : Level Λ (UUa E)) (hK : L.K = unitaryProductLevel₂ J)
    {w : Pl E} {j : GL (Fin (2 * Rank.r)) (Fv E w) →* UUa E} (hj : IsLocalUnitaryEmbedding w j)
    {j' : GL (Fin (2 * Rank.r)) (Fv E (UnitaryLift.cP w)) →* UUa E} (hj' : IsLocalUnitaryEmbedding (UnitaryLift.cP w) j')
    (h1 : J w = SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) (h2 : J (UnitaryLift.cP w) = SymplecticTransfer.IntegralGLSubgroup _ (Fin (2 * Rank.r)))
    (hχ : ∀ k : L.K, (∀ u, u ≠ w → u ≠ UnitaryLift.cP w → unitaryLocalComponent u k.1 = 1) → L.χ k = 1)
    {δ : GL (Fin (2 * Rank.r)) (Fv E w)} {δ' : GL (Fin (2 * Rank.r)) (Fv E (UnitaryLift.cP w))}
    (hd : ∀ i j, i ≠ j → δ.val i j = 0) (hd' : ∀ i j, i ≠ j → δ'.val i j = 0) :
    dbl Λ j (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) δ * dbl Λ j' (SymplecticTransfer.IntegralGLSubgroup (UnitaryLift.cP w) (Fin (2 * Rank.r))) δ' -
      dbl Λ j' (SymplecticTransfer.IntegralGLSubgroup (UnitaryLift.cP w) (Fin (2 * Rank.r))) δ' * dbl Λ j (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) δ ∈ L.ideal := by
  have ej := phi_eq w hj hj'
  have eD : dbl Λ j' (SymplecticTransfer.IntegralGLSubgroup (UnitaryLift.cP w) (Fin (2 * Rank.r))) δ' = MonoidAlgebra.mapDomain j
      (MonoidAlgebra.mapDomain (phi w j') (dbl Λ (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup (UnitaryLift.cP w) (Fin (2 * Rank.r))) δ')) := by
    rw [dbl_map _ _ _ (orb_fin _ δ')]
    conv_lhs => rw [ej]
    rw [mapDomain_comp_monoidHom]
  have iso := ArithmeticGroupCohomology.ShrunkenLevelCoefficientChange.dbl_iso (S := Λ) (phi w j') (phi_surj w hj hj') _ _ (conjPlaceTransfer_mem_integralGL_iff w hj') δ' (orb_fin _ δ')
  have hpd := phi_diag w hj' hd'
  have m := (loc Λ w hd hd).1
  have m' := (loc Λ w hpd hd).1
  have c := (loc Λ w hd hpd).2
  have c2 := comm_congr _ m m' c (by rw [sub_self]; exact zero_mem _) (by rw [← neg_sub]; exact neg_mem iso)
  have : MonoidAlgebra.mapDomainRingHom Λ j _ ∈ L.ideal := (glob Λ L hK hj h1 h2 hχ).1 _ c2
  rw [map_sub, map_mul, map_mul] at this
  rw [eD, dbl_map _ _ _ (orb_fin w δ)]
  exact this

end SplitHeckePlaceCommutation
end AutomorphicCohomology
end
end
section
open scoped NumberField
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa unitaryLocalComponent unitaryProductLevel₂)
open ArithmeticGroupCohomology (Level dbl)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
variable [Rank]
namespace HeckeDiagonalElement
open ComponentCommutation SplitPlaceConjugateComponent SplitHeckeIdealCommutation SplitHeckePlaceCommutation
theorem heckeDiagonal_offDiagonal_eq_zero {E : Type} [Field E] [NumberField E] (v : Pl E) (N k : ℕ) :
    ∀ i j, i ≠ j → (UnitaryTraceFormula.tk v N k).val i j = 0 := fun i j h => by
  show Matrix.diagonal _ i j = 0
  exact Matrix.diagonal_apply_ne _ h
end HeckeDiagonalElement
open HeckeDiagonalElement SplitPlaceConjugateComponent SplitHeckeIdealCommutation SplitHeckePlaceCommutation in
theorem heckeOperatorsCommuteModIdeal_holds : HeckeOperatorsCommuteModIdeal := by
  intro E _ _ ℓ hℓ hsp Λ _ J L hJ hK hχ
  have hc : ∀ w : Pl E, (ℓ : 𝓞 E) ∈ w.asIdeal → (ℓ : 𝓞 E) ∈ (UnitaryLift.cP w).asIdeal := fun w h => by
    show IsCMField.ringOfIntegersComplexConj E (ℓ : 𝓞 E) ∈ w.asIdeal
    rw [map_natCast]
    exact h
  have hχw : ∀ w : Pl E, (ℓ : 𝓞 E) ∈ w.asIdeal → ∀ k : L.K,
      (∀ u, u ≠ w → u ≠ UnitaryLift.cP w → unitaryLocalComponent u k.1 = 1) → L.χ k = 1 :=
    fun w hw k hk => hχ k fun u hu => hk u (fun e => hu (e ▸ hw)) (fun e => hu (e ▸ hc w hw))
  have key : ∀ p : Pl E × ℕ, ∀ h : (ℓ : 𝓞 E) ∈ p.1.asIdeal ∧ 1 ≤ p.2 ∧ p.2 ≤ 2 * Rank.r,
      UnitaryHeckeGenerators.opU Λ ℓ p = dbl Λ (IwahoriModel.VC.UnitaryInvolutionComparison.jU p.1 (hsp _ h.1)) (SymplecticTransfer.IntegralGLSubgroup p.1 (Fin (2 * Rank.r)))
        (UnitaryTraceFormula.tk p.1 (2 * Rank.r) p.2) := fun p h => by
    rw [UnitaryHeckeGenerators.opU, if_pos h, UnitaryHeckeGenerators.jw, dif_pos (hsp _ h.1)]
  have triv : ∀ p : Pl E × ℕ, ¬ ((ℓ : 𝓞 E) ∈ p.1.asIdeal ∧ 1 ≤ p.2 ∧ p.2 ≤ 2 * Rank.r) →
      UnitaryHeckeGenerators.opU Λ ℓ p = 1 := fun p h => by
    rw [UnitaryHeckeGenerators.opU, if_neg h]
  refine ⟨fun p => ?_, fun p q => ?_⟩
  · by_cases h : (ℓ : 𝓞 E) ∈ p.1.asIdeal ∧ 1 ≤ p.2 ∧ p.2 ≤ 2 * Rank.r
    · rw [key p h]
      exact place_mem Λ L hK (IwahoriModel.VC.UnitaryInvolutionComparison.isLocalUnitaryEmbedding_splitPlace _ _) (hJ _ h.1) (hJ _ (hc _ h.1)) (hχw _ h.1) (heckeDiagonal_offDiagonal_eq_zero _ _ _)
    · rw [triv p h]
      exact one_mem _
  by_cases hp : (ℓ : 𝓞 E) ∈ p.1.asIdeal ∧ 1 ≤ p.2 ∧ p.2 ≤ 2 * Rank.r
  swap
  · rw [triv p hp, mul_one, one_mul, sub_self]; exact zero_mem _
  by_cases hq : (ℓ : 𝓞 E) ∈ q.1.asIdeal ∧ 1 ≤ q.2 ∧ q.2 ≤ 2 * Rank.r
  swap
  · rw [triv q hq, mul_one, one_mul, sub_self]; exact zero_mem _
  rw [key p hp, key q hq]
  obtain ⟨w, i⟩ := p
  obtain ⟨w', i'⟩ := q
  dsimp only at hp hq ⊢
  by_cases e : w' = w
  · subst e
    exact place_comm Λ L hK (IwahoriModel.VC.UnitaryInvolutionComparison.isLocalUnitaryEmbedding_splitPlace _ _) (hJ _ hp.1) (hJ _ (hc _ hp.1)) (hχw _ hp.1) (heckeDiagonal_offDiagonal_eq_zero _ _ _)
      (heckeDiagonal_offDiagonal_eq_zero _ _ _)
  by_cases e2 : w' = UnitaryLift.cP w
  · subst e2
    exact cross Λ L hK (IwahoriModel.VC.UnitaryInvolutionComparison.isLocalUnitaryEmbedding_splitPlace _ _) (IwahoriModel.VC.UnitaryInvolutionComparison.isLocalUnitaryEmbedding_splitPlace _ _) (hJ _ hp.1) (hJ _ (hc _ hp.1)) (hχw _ hp.1)
      (heckeDiagonal_offDiagonal_eq_zero _ _ _) (heckeDiagonal_offDiagonal_eq_zero _ _ _)
  · rw [dbl_map _ _ _ (orb_fin w _), dbl_map _ _ _ (orb_fin w' _),
      mapDomain_mul_comm _ _ (comm_far w w' _ _ (IwahoriModel.VC.UnitaryInvolutionComparison.isLocalUnitaryEmbedding_splitPlace _ _) (IwahoriModel.VC.UnitaryInvolutionComparison.isLocalUnitaryEmbedding_splitPlace _ _) e e2), sub_self]
    exact zero_mem _
end AutomorphicCohomology
end
end

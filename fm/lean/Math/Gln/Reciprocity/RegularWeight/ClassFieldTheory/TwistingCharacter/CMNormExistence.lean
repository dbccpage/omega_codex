import Gln.Reciprocity.RegularWeight.ClassFieldTheory.TwistingCharacter.ConjugatePlaces
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.LocalNormTrace
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.DoubleCosetCount
import Gln.Reciprocity.RegularWeight.PadicGroups.Iwahori.UnipotentRadical
import Gln.Reciprocity.RegularWeight.ClassFieldTheory.TwistingCharacter.ProductFormula
import Gln.Reciprocity.RegularWeight.Families.RefinedPoints.FrobeniusElements
section

open NumberField

noncomputable section
namespace NearbyCycles.CMFieldNormPositivity

variable (L : CharactersWithLocalConditions.Fld) [NumberField L] [IsCMField L]

theorem star_mem (x : L) : x * star x ∈ maximalRealSubfield L := by
  rw [← IsCMField.complexConj_eq_self_iff]
  change IsCMField.complexConj L (x * IsCMField.complexConj L x) = x * IsCMField.complexConj L x
  rw [map_mul, IsCMField.complexConj_apply_apply, mul_comm]

open scoped Classical in
theorem univ_aut : (Finset.univ : Finset (L ≃ₐ[maximalRealSubfield L] L)) = {1, IsCMField.complexConj L} := by
  symm
  apply Finset.eq_univ_of_card
  rw [Finset.card_pair (IsCMField.complexConj_ne_one L).symm, ← Nat.card_eq_fintype_card,
    ← Subgroup.card_top, ← IsCMField.zpowers_complexConj_eq_top,
    Nat.card_zpowers, IsCMField.orderOf_complexConj]

theorem norm_tower (x : L) :
    Algebra.norm ℚ x = Algebra.norm ℚ (⟨x * star x, star_mem L x⟩ : maximalRealSubfield L) := by
  classical
  rw [← Algebra.norm_norm (S := maximalRealSubfield L)]
  congr 1
  apply (algebraMap (maximalRealSubfield L) L).injective
  rw [Algebra.norm_eq_prod_automorphisms, univ_aut, Finset.prod_pair (IsCMField.complexConj_ne_one L).symm]
  rfl

theorem emb_pos (x : L) (hx : x ≠ 0) (σ : maximalRealSubfield L →ₐ[ℚ] ℂ) :
    ∃ r : ℝ, 0 < r ∧ σ ⟨x * star x, star_mem L x⟩ = r := by
  let _ : Algebra (maximalRealSubfield L) ℂ := σ.toRingHom.toAlgebra
  have _ : FaithfulSMul (maximalRealSubfield L) ℂ :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (σ : maximalRealSubfield L →+* ℂ).injective
  have _ : Module.IsTorsionFree (maximalRealSubfield L) ℂ := FaithfulSMul.to_isTorsionFree _ _
  have _ : Module.IsTorsionFree (maximalRealSubfield L) L := FaithfulSMul.to_isTorsionFree _ _
  let φ : L →ₐ[maximalRealSubfield L] ℂ := IsAlgClosed.lift
  have h1 : σ ⟨x * star x, star_mem L x⟩ = φ (x * star x) :=
    (φ.commutes (⟨x * star x, star_mem L x⟩ : maximalRealSubfield L)).symm
  have h2 : φ (star x) = (starRingEnd ℂ) (φ x) :=
    IsCMField.complexEmbedding_complexConj L (φ : L →+* ℂ) x
  refine ⟨Complex.normSq (φ x), Complex.normSq_pos.2 ((map_ne_zero φ).2 hx), ?_⟩
  rw [h1, map_mul, h2, Complex.mul_conj]

end NearbyCycles.CMFieldNormPositivity

namespace NearbyCycles

open NearbyCycles.CMFieldNormPositivity in
theorem normPos_holds : NonPolarizableAndCovers.UniformiserNorm.NormPos := by
  intro L _ _ x hx
  rw [norm_tower]
  choose r hr using emb_pos L x hx
  have h := Algebra.norm_eq_prod_embeddings ℚ ℂ (⟨x * star x, star_mem L x⟩ : maximalRealSubfield L)
  simp only [fun σ => (hr σ).2] at h
  rw [← Complex.ofReal_prod, eq_ratCast, ← Complex.ofReal_ratCast, Complex.ofReal_inj] at h
  have hp : 0 < ∏ σ, r σ := Finset.prod_pos fun σ _ => (hr σ).1
  rw [← h] at hp
  exact_mod_cast hp

end NearbyCycles
end
end
section

open NumberField

set_option linter.unusedSectionVars false
noncomputable section
namespace NearbyCycles.LocalBasisMatrix

def basOf {F M : Type*} [Field F] [AddCommGroup M] [Module F M] {n : ℕ} (u : Fin n → M)
    (h : ∀ y, ∃! c : Fin n → F, y = ∑ i, c i • u i) : Module.Basis (Fin n) F M :=
  Module.Basis.mk (v := u)
    (Fintype.linearIndependent_iff.2 fun g hg i => by
      obtain ⟨c, -, hc⟩ := h 0
      exact congr_fun ((hc g hg.symm).trans (hc 0 (by simp)).symm) i)
    (fun y _ => by
      obtain ⟨c, hc, -⟩ := h y
      rw [hc]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))

theorem basOf_apply {F M : Type*} [Field F] [AddCommGroup M] [Module F M] {n : ℕ} (u : Fin n → M)
    (h : ∀ y, ∃! c : Fin n → F, y = ∑ i, c i • u i) (i : Fin n) : basOf u h i = u i :=
  Module.Basis.mk_apply _ _ _

section main
variable {l : ℕ} [Fact l.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[l] E]
  {L : CharactersWithLocalConditions.Fld} [NumberField L] [IsCMField L] {Lc : Classicality.LocalDataAtPrime l O E} {pv : Lc.V → AdelicSymplecticBasics.Pl L}
  (κ : ∀ v, Lc.K v ≃+* AdelicSymplecticBasics.Fv L (pv v))

def ee : L →+* ∀ v, Lc.K v :=
  RingHom.pi fun v => (κ v).symm.toRingHom.comp (algebraMap L (AdelicSymplecticBasics.Fv L (pv v)))

theorem localNormTuple_apply (y : L) (v : Lc.V) : ee κ y v = NonPolarizableAndCovers.UniformiserNorm.hat κ y v := rfl

theorem coe_sum_smul_maximalRealSubfield {n : ℕ} (b : Fin n → L) (hbs : ∀ i, star (b i) = b i) (d : Fin n → ℚ) :
    (((∑ i, d i • (⟨b i, (IsCMField.complexConj_eq_self_iff L _).1 (hbs i)⟩ :
        maximalRealSubfield L)) : maximalRealSubfield L) : L) = ∑ i, d i • b i := by
  rw [← (maximalRealSubfield L).subtype_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => map_rat_smul _ _ _

def bK {n : ℕ} (b : Fin n → L) (hbs : ∀ i, star (b i) = b i)
    (hbQ : ∀ x : L, star x = x → ∃! c : Fin n → ℚ, x = ∑ i, c i • b i) :
    Module.Basis (Fin n) ℚ (maximalRealSubfield L) :=
  basOf (fun i => ⟨b i, (IsCMField.complexConj_eq_self_iff L _).1 (hbs i)⟩) fun z => by
    have hz : star (z : L) = z := (IsCMField.complexConj_eq_self_iff L _).2 z.2
    obtain ⟨c, hc, hu⟩ := hbQ z hz
    have key : ∀ d : Fin n → ℚ, (((∑ i, d i • (⟨b i, (IsCMField.complexConj_eq_self_iff L _).1 (hbs i)⟩ :
        maximalRealSubfield L)) : maximalRealSubfield L) : L) = ∑ i, d i • b i := fun d =>
      coe_sum_smul_maximalRealSubfield b hbs d
    refine ⟨c, Subtype.ext ((key c).symm ▸ hc), fun d hd => hu d (show (z : L) = _ from ?_)⟩
    rw [← key d]
    exact congrArg Subtype.val hd

theorem realSubfieldBasis_apply {n : ℕ} (b : Fin n → L) (hbs : ∀ i, star (b i) = b i)
    (hbQ : ∀ x : L, star x = x → ∃! c : Fin n → ℚ, x = ∑ i, c i • b i) (i : Fin n) :
    bK b hbs hbQ i = ⟨b i, (IsCMField.complexConj_eq_self_iff L _).1 (hbs i)⟩ :=
  basOf_apply _ _ i

def bW {n : ℕ} (b : Fin n → L)
    (hbW : ∀ y : ∀ v, Lc.K v, ∃! c : Fin n → ℚ_[l], y = ∑ i, c i • fun v => (κ v).symm (algebraMap L _ (b i))) :
    Module.Basis (Fin n) ℚ_[l] (∀ v, Lc.K v) :=
  basOf (fun i => ee κ (b i)) hbW

theorem bW_eq_ee {n : ℕ} (b : Fin n → L)
    (hbW : ∀ y : ∀ v, Lc.K v, ∃! c : Fin n → ℚ_[l], y = ∑ i, c i • fun v => (κ v).symm (algebraMap L _ (b i)))
    (i : Fin n) : bW κ b hbW i = ee κ (b i) :=
  basOf_apply _ _ i

theorem mat {n : ℕ} (b : Fin n → L) (hbs : ∀ i, star (b i) = b i)
    (hbQ : ∀ x : L, star x = x → ∃! c : Fin n → ℚ, x = ∑ i, c i • b i)
    (hbW : ∀ y : ∀ v, Lc.K v, ∃! c : Fin n → ℚ_[l], y = ∑ i, c i • fun v => (κ v).symm (algebraMap L _ (b i)))
    (y : maximalRealSubfield L) :
    Algebra.leftMulMatrix (bW κ b hbW) (ee κ (y : L)) =
      (Algebra.leftMulMatrix (bK b hbs hbQ) y).map (algebraMap ℚ ℚ_[l]) := by
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul]
  have hs := (bK b hbs hbQ).sum_repr (y * bK b hbs hbQ j)
  have h2 : ee κ (y : L) * bW κ b hbW j = ∑ k, (algebraMap ℚ ℚ_[l]
      ((bK b hbs hbQ).repr (y * bK b hbs hbQ j) k)) • bW κ b hbW k := by
    have h3 : (y : L) * b j = ((y * bK b hbs hbQ j : maximalRealSubfield L) : L) := by
      rw [realSubfieldBasis_apply]; rfl
    rw [bW_eq_ee, ← map_mul, h3]
    conv_lhs => rw [← hs]
    simp only [realSubfieldBasis_apply]
    have _ : ∀ v, CharZero (Lc.K v) := fun v =>
      (RingHom.charZero_iff (algebraMap ℚ_[l] (Lc.K v)).injective).1 inferInstance
    rw [coe_sum_smul_maximalRealSubfield b hbs, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_rat_smul, algebraMap_smul ℚ_[l], bW_eq_ee]
  rw [h2, Module.Basis.repr_sum_self]

end main

end NearbyCycles.LocalBasisMatrix

namespace NearbyCycles

open NearbyCycles.LocalBasisMatrix in
theorem normHat_holds : NonPolarizableAndCovers.UniformiserNorm.NormHat := by
  intro l _ O E _ _ _ _ L _ _ Lc pv κ hL x _
  obtain ⟨b, hbs, hbQ, hbW⟩ := hL.bas
  have _ : ∀ v, Module.Finite ℚ_[l] (Lc.K v) := fun v => Module.Finite.of_basis (Lc.bs v)
  simp only [← localNormTuple_apply]
  have h1 : ee κ (x * star x) = ee κ ((⟨x * star x, NearbyCycles.CMFieldNormPositivity.star_mem L x⟩ : maximalRealSubfield L) : L) := rfl
  rw [← AutomorphicRepresentationsGL.norm_pi, h1, Algebra.norm_eq_matrix_det (bW κ b hbW), mat κ b hbs hbQ hbW,
    show ∀ M : Matrix (Fin _) (Fin _) ℚ, (M.map (algebraMap ℚ ℚ_[l])).det = algebraMap ℚ ℚ_[l] M.det from
      fun M => (RingHom.map_det _ M).symm, ← Algebra.norm_eq_matrix_det, ← NearbyCycles.CMFieldNormPositivity.norm_tower]

end NearbyCycles
end
end
section

open NumberField IsDedekindDomain
open AdelicSymplecticBasics (Pl Fv)

noncomputable section
namespace NearbyCycles.FinitePlaceProductFormula

variable {L : CharactersWithLocalConditions.Fld} [NumberField L]

theorem emb_eq (w : Pl L) (x : L) :
    FinitePlace.equivHeightOneSpectrum.symm w x = ‖algebraMap L (Fv L w) x‖ := rfl

theorem norm_eq (w : Pl L) {x : L} (hx : x ≠ 0) :
    ‖algebraMap L (Fv L w) x‖ = (SymplecticTransfer.qv w) ^ (-NonPolarizableAndCovers.UniformiserNorm.vx w x) := by
  have h0 : Valued.v (algebraMap L (Fv L w) x) ≠ 0 := by
    rw [Valuation.ne_zero_iff]; exact (map_ne_zero _).2 hx
  rw [SymplecticTransfer.norm_of_val w (WithZero.exp_log h0).symm, NonPolarizableAndCovers.UniformiserNorm.vx, neg_neg]

theorem cast_eq (w : Pl L) {x : L} (hx : x ≠ 0) :
    (((Ideal.absNorm w.asIdeal : ℚ) ^ NonPolarizableAndCovers.UniformiserNorm.vx w x : ℚ) : ℝ) = ‖algebraMap L (Fv L w) x‖⁻¹ := by
  rw [norm_eq w hx, zpow_neg, inv_inv]; push_cast; rfl

theorem prod_norm {x : L} (hx : x ≠ 0) :
    ∏ᶠ w : Pl L, ‖algebraMap L (Fv L w) x‖ = |((Algebra.norm ℚ x : ℚ) : ℝ)|⁻¹ := by
  have h := FinitePlace.prod_eq_inv_abs_norm hx
  rw [← finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm] at h
  simp only [emb_eq] at h
  rw [h]; push_cast; rfl

theorem fin_norm {x : L} (hx : x ≠ 0) :
    (fun w : Pl L => ‖algebraMap L (Fv L w) x‖).HasFiniteMulSupport := by
  have h := FinitePlace.hasFiniteMulSupport hx
  have e : (fun w : Pl L => ‖algebraMap L (Fv L w) x‖) =
      (fun w : FinitePlace L => w x) ∘ FinitePlace.equivHeightOneSpectrum.symm := by
    funext w; exact (emb_eq w x).symm
  rw [e]
  unfold Function.HasFiniteMulSupport at h ⊢
  rw [Function.mulSupport_comp_eq_preimage]
  exact h.preimage FinitePlace.equivHeightOneSpectrum.symm.injective.injOn

end NearbyCycles.FinitePlaceProductFormula

namespace NearbyCycles
open NearbyCycles.FinitePlaceProductFormula

theorem normProd_holds : NonPolarizableAndCovers.UniformiserNorm.NormProd := by
  intro L _ x hx
  have hc : ∀ w : Pl L, (((Ideal.absNorm w.asIdeal : ℚ) ^ NonPolarizableAndCovers.UniformiserNorm.vx w x : ℚ) : ℝ) =
      ‖algebraMap L (Fv L w) x‖⁻¹ := fun w => cast_eq w hx
  constructor
  · have hf := fin_norm hx
    unfold Function.HasFiniteMulSupport at hf ⊢
    refine hf.subset fun w hw => ?_
    simp only [Function.mem_mulSupport] at hw ⊢
    intro h1
    apply hw
    have := hc w
    rw [h1, inv_one] at this
    exact_mod_cast this
  · have key := (Rat.castHom ℝ).toMonoidHom.map_finprod_of_injective Rat.cast_injective
      (fun w : Pl L => (Ideal.absNorm w.asIdeal : ℚ) ^ NonPolarizableAndCovers.UniformiserNorm.vx w x)
    simp only [RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, Rat.coe_castHom] at key
    simp only [hc] at key
    rw [finprod_inv_distrib, prod_norm hx, inv_inv] at key
    exact_mod_cast key.symm

end NearbyCycles
end
end
section

open NumberField IsDedekindDomain
open AdelicSymplecticBasics (Pl Fv)

noncomputable section
namespace NearbyCycles.ConjugateValuation

variable {L : CharactersWithLocalConditions.Fld} [NumberField L]

theorem val_alg (w : Pl L) (x : L) : Valued.v (algebraMap L (Fv L w) x) = w.valuation L x :=
  HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w x

theorem valuation_eq_neg_log (w : Pl L) (x : L) : NonPolarizableAndCovers.UniformiserNorm.vx w x = -WithZero.log (w.valuation L x) := by
  rw [NonPolarizableAndCovers.UniformiserNorm.vx, val_alg]

open Classical in
theorem norm_absNorm_padic (l : ℕ) [hl : Fact l.Prime] (w : Pl L) :
    ‖((Ideal.absNorm w.asIdeal : ℕ) : ℚ_[l])‖ =
      if (l : 𝓞 L) ∈ w.asIdeal then ((Ideal.absNorm w.asIdeal : ℕ) : ℝ)⁻¹ else 1 := by
  have : NeZero w.asIdeal := ⟨w.ne_bot⟩
  have pp : (Ideal.absNorm (Ideal.under ℤ w.asIdeal)).Prime := Nat.absNorm_under_prime w.asIdeal
  have hN := Ideal.absNorm_eq_pow_inertiaDeg' w.asIdeal pp
  have hmem : ((l : 𝓞 L) ∈ w.asIdeal) ↔ Ideal.absNorm (Ideal.under ℤ w.asIdeal) ∣ l := by
    have h := Int.cast_mem_ideal_iff (I := w.asIdeal) (d := (l : ℤ))
    rw [Int.cast_natCast, Int.natCast_dvd_natCast] at h
    exact h
  generalize Ideal.absNorm (Ideal.under ℤ w.asIdeal) = p at pp hN hmem
  rw [hN]
  split_ifs with h
  · have e : p = l := (Nat.prime_dvd_prime_iff_eq pp hl.out).1 (hmem.1 h)
    subst e
    rw [Nat.cast_pow, Padic.norm_p_pow, zpow_neg, zpow_natCast, Nat.cast_pow]
  · rw [Padic.norm_natCast_eq_one_iff]
    refine Nat.Coprime.pow_right _ ((Nat.coprime_primes hl.out pp).2 fun e => h (hmem.2 (e ▸ dvd_refl _)))

theorem exists_uniformiser_unit_at_other_places (S : Finset (Pl L)) (P : Pl L) :
    ∃ a : 𝓞 L, P.intValuation a = WithZero.exp (-1) ∧ ∀ w ∈ S, w ≠ P → w.intValuation a = 1 := by
  classical
  obtain ⟨π, hπ⟩ := P.intValuation_exists_uniformizer
  obtain ⟨y, hy⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := insert P S) (fun w : Pl L => w.asIdeal)
    (fun w => if w = P then 2 else 1) (fun w _ => w.prime)
    (fun w _ w' _ h e => h (HeightOneSpectrum.ext e)) (fun w => if w.1 = P then π else 1)
  refine ⟨y, ?_, fun w hw hne => ?_⟩
  · have h1 := hy P (Finset.mem_insert_self _ _)
    simp only [if_true] at h1
    have h2 : P.intValuation (y - π) ≤ WithZero.exp (-((2 : ℕ) : ℤ)) := (P.intValuation_le_pow_iff_mem _ _).2 h1
    have h3 : P.intValuation (y - π) < P.intValuation π := by
      rw [hπ]; refine lt_of_le_of_lt h2 ?_; rw [WithZero.exp_lt_exp]; norm_num
    have := Valuation.map_add_eq_of_lt_left (v := P.intValuation) h3
    rwa [show π + (y - π) = y by ring, hπ] at this
  · have h1 := hy w (Finset.mem_insert_of_mem hw)
    simp only [hne, if_false, pow_one] at h1
    refine HeightOneSpectrum.intValuation_eq_one_iff.2 fun hyw => w.isPrime.ne_top ?_
    rw [Ideal.eq_top_iff_one]
    have := w.asIdeal.sub_mem hyw h1
    rwa [sub_sub_cancel] at this

theorem val_coe (w : Pl L) (a : 𝓞 L) : w.valuation L (a : L) = w.intValuation a :=
  HeightOneSpectrum.valuation_of_algebraMap w a

variable [IsCMField L]

theorem val_star (w : Pl L) (x : L) : w.valuation L (star x) = (UnitaryLift.cP w).valuation L x :=
  AutomorphyLiftingStatement.val_cPl w x

end NearbyCycles.ConjugateValuation
end
end
section

open NumberField IsDedekindDomain
open AdelicSymplecticBasics (Pl Fv)

noncomputable section
namespace NearbyCycles.UniformiserValuation

variable {l : ℕ} [Fact l.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[l] E]
  {L : CharactersWithLocalConditions.Fld} [NumberField L] [IsCMField L] {Lc : Classicality.LocalDataAtPrime l O E} {pv : Lc.V → Pl L}
  {κ : ∀ v, Lc.K v ≃+* Fv L (pv v)}

theorem val_hat (y : L) (v : Lc.V) : Valued.v (κ v (NonPolarizableAndCovers.UniformiserNorm.hat κ y v)) = (pv v).valuation L y := by
  rw [NonPolarizableAndCovers.UniformiserNorm.hat, RingEquiv.apply_symm_apply, NearbyCycles.ConjugateValuation.val_alg]

theorem val_unit (h : Classicality.IsLoc Lc pv κ) {v : Lc.V} (u : (Lc.K v)ˣ) (hu : (u : Lc.K v) ∈ Lc.Ov v)
    (hu' : ((u⁻¹ : (Lc.K v)ˣ) : Lc.K v) ∈ Lc.Ov v) : Valued.v (κ v u) = 1 := by
  have a := (h.int v _).1 hu
  have b := (h.int v _).1 hu'
  have e : Valued.v (κ v u) * Valued.v (κ v ((u⁻¹ : (Lc.K v)ˣ) : Lc.K v)) = 1 := by
    rw [← map_mul, ← map_mul, Units.mul_inv, map_one, map_one]
  refine le_antisymm a ?_
  calc (1 : WithZero (Multiplicative ℤ)) = _ := e.symm
    _ ≤ Valued.v (κ v u) * 1 := by gcongr
    _ = _ := mul_one _

theorem norm_one (h : Classicality.IsLoc Lc pv κ) {v : Lc.V} {z : Lc.K v} (hz : Valued.v (κ v z) = 1) :
    ‖Algebra.norm ℚ_[l] z‖ = 1 := by
  have z0 : z ≠ 0 := by
    rintro rfl; rw [map_zero, map_zero] at hz; exact zero_ne_one hz
  refine PhiModuleTheory.CellCoordinateIntegrality.norm_unit Lc (x := Units.mk0 z z0) ((h.int v _).2 hz.le) ((h.int v _).2 ?_)
  rw [Units.val_inv_eq_inv_val, Units.val_mk0, map_inv₀, map_inv₀, hz, inv_one]

theorem val_unif (h : Classicality.IsLoc Lc pv κ) (v : Lc.V) : Valued.v (κ v (Lc.ϖ v : Lc.K v)) = WithZero.exp (-1) := by
  obtain ⟨π, hπ⟩ := HeightOneSpectrum.valuedAdicCompletion_surjective L (pv v) (WithZero.exp (-1))
  have π0 : (κ v).symm π ≠ 0 := by
    intro e; rw [RingEquiv.symm_apply_eq, map_zero] at e; rw [e, map_zero] at hπ
    exact WithZero.exp_ne_zero hπ.symm
  obtain ⟨k, u, hu, hu', he⟩ := Lc.fac v (Units.mk0 _ π0)
  have e1 := congrArg (fun t : (Lc.K v)ˣ => Valued.v (κ v (t : Lc.K v))) he
  simp only [Units.val_mk0, RingEquiv.apply_symm_apply, hπ, Units.val_mul, Units.val_zpow_eq_zpow_val,
    map_mul, map_zpow₀, val_unit h u hu hu', mul_one] at e1
  have ϖ0 : Valued.v (κ v (Lc.ϖ v : Lc.K v)) ≠ 0 := by
    rw [Valuation.ne_zero_iff, map_ne_zero]; exact (Lc.ϖ v).ne_zero
  have hlt : Valued.v (κ v (Lc.ϖ v : Lc.K v)) < 1 := by
    have a := (h.int v _).1 (Lc.mem v).1
    have b : ¬ Valued.v (κ v ((Lc.ϖ v)⁻¹ : (Lc.K v)ˣ).val) ≤ 1 := fun hb => (Lc.mem v).2 ((h.int v _).2 hb)
    rw [Units.val_inv_eq_inv_val, map_inv₀, map_inv₀] at b
    refine lt_of_le_of_ne a fun e => b ?_
    rw [e, inv_one]
  rw [← WithZero.exp_log ϖ0] at e1 hlt ⊢
  rw [← WithZero.exp_zsmul, WithZero.exp_inj] at e1
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at hlt
  rw [WithZero.exp_inj]
  generalize WithZero.log (Valued.v (κ v (Lc.ϖ v : Lc.K v))) = m at e1 hlt
  have e2 : k * m = -1 := by rw [smul_eq_mul] at e1; exact e1.symm
  rcases Int.eq_one_or_neg_one_of_mul_eq_neg_one' e2 with ⟨_, hm⟩ | ⟨_, hm⟩
  · exact hm
  · omega

end NearbyCycles.UniformiserValuation
end
end
section

open NumberField IsDedekindDomain
open AdelicSymplecticBasics (Pl Fv)

noncomputable section
namespace NearbyCycles.RationalNormOverPlaces

variable {l : ℕ} [Fact l.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[l] E]
  {L : CharactersWithLocalConditions.Fld} [NumberField L] [IsCMField L] {Lc : Classicality.LocalDataAtPrime l O E} {pv : Lc.V → Pl L}
  {κ : ∀ v, Lc.K v ≃+* Fv L (pv v)}

open Classical in
def placesOverPrime₂ (pv : Lc.V → Pl L) : Finset (Pl L) :=
  Finset.univ.image pv ∪ Finset.univ.image fun v => UnitaryLift.cP (pv v)

open Classical in
theorem mem_plOver (h : Classicality.IsLoc Lc pv κ) (w : Pl L) : (l : 𝓞 L) ∈ w.asIdeal ↔ w ∈ placesOverPrime₂ pv := by
  have := h.mem w
  simp only [UnitaryTraceFormula.ovP, Set.mem_ofPred_eq] at this
  rw [this, placesOverPrime₂, Finset.mem_union, Finset.mem_image, Finset.mem_image]
  simp only [Finset.mem_univ, true_and]
  constructor
  · rintro ⟨v, rfl | rfl⟩
    exacts [Or.inl ⟨v, rfl⟩, Or.inr ⟨v, rfl⟩]
  · rintro (⟨v, rfl⟩ | ⟨v, rfl⟩)
    exacts [⟨v, Or.inl rfl⟩, ⟨v, Or.inr rfl⟩]

theorem norm_rat (hP : NonPolarizableAndCovers.UniformiserNorm.NormProd) {x : L} (hx : x ≠ 0) (P : Pl L) (hl : (l : 𝓞 L) ∈ P.asIdeal)
    (h1 : P.valuation L x = WithZero.exp (-1))
    (h0 : ∀ w : Pl L, (l : 𝓞 L) ∈ w.asIdeal → w ≠ P → w.valuation L x = 1) :
    ‖((Algebra.norm ℚ x : ℚ) : ℚ_[l])‖ = ((Ideal.absNorm P.asIdeal : ℕ) : ℝ)⁻¹ := by
  obtain ⟨hf, he⟩ := hP L x hx
  let φ : ℚ →* ℝ := (normHom : ℚ_[l] →*₀ ℝ).toMonoidHom.comp (Rat.castHom ℚ_[l]).toMonoidHom
  have hφ : ∀ q : ℚ, φ q = ‖(q : ℚ_[l])‖ := fun q => rfl
  have habs : ‖((Algebra.norm ℚ x : ℚ) : ℚ_[l])‖ = φ |Algebra.norm ℚ x| := by
    rw [hφ]
    rcases abs_choice (Algebra.norm ℚ x) with e | e <;> rw [e]
    rw [Rat.cast_neg, norm_neg]
  rw [habs, he, MonoidHom.map_finprod φ hf]
  simp only [hφ, Rat.cast_zpow, Rat.cast_natCast, norm_zpow]
  rw [finprod_eq_single _ P]
  · rw [NearbyCycles.ConjugateValuation.norm_absNorm_padic, if_pos hl, NearbyCycles.ConjugateValuation.valuation_eq_neg_log, h1, WithZero.log_exp, neg_neg, zpow_one]
  · intro w hw
    rw [NearbyCycles.ConjugateValuation.norm_absNorm_padic]
    split_ifs with hlw
    · rw [NearbyCycles.ConjugateValuation.valuation_eq_neg_log, h0 w hlw hw, WithZero.log_one, neg_zero, zpow_zero]
    · exact one_zpow _

end NearbyCycles.RationalNormOverPlaces

namespace NearbyCycles
open NearbyCycles.RationalNormOverPlaces

theorem unifNormOf_holds : NonPolarizableAndCovers.UniformiserNorm.UnifNormOf := by
  intro hN hP l _ O E _ _ _ _ L _ _ Lc pv κ h v
  classical
  obtain ⟨a, ha1, ha0⟩ := NearbyCycles.ConjugateValuation.exists_uniformiser_unit_at_other_places (placesOverPrime₂ pv) (pv v)
  have x1 : (pv v).valuation L (a : L) = WithZero.exp (-1) := by rw [NearbyCycles.ConjugateValuation.val_coe, ha1]
  have x0 : ∀ w ∈ placesOverPrime₂ pv, w ≠ pv v → w.valuation L (a : L) = 1 := fun w hw hne => by
    rw [NearbyCycles.ConjugateValuation.val_coe, ha0 w hw hne]
  have hx : (a : L) ≠ 0 := by
    intro e; rw [e, map_zero] at x1; exact WithZero.exp_ne_zero x1.symm
  have mS : ∀ v', pv v' ∈ placesOverPrime₂ pv := fun v' => by simp [placesOverPrime₂]
  have mS' : ∀ v', UnitaryLift.cP (pv v') ∈ placesOverPrime₂ pv := fun v' => by simp [placesOverPrime₂]
  have vy : ∀ v', (pv v').valuation L ((a : L) * star (a : L)) =
      if v' = v then WithZero.exp (-1) else 1 := by
    intro v'
    rw [map_mul, NearbyCycles.ConjugateValuation.val_star, x0 _ (mS' v') (h.sep v' v), mul_one]
    split_ifs with e
    · subst e; exact x1
    · exact x0 _ (mS v') fun e' => e (h.inj e')
  have hn := congrArg norm (hN l O E L Lc pv κ h (a : L) hx)
  rw [norm_prod, Finset.prod_eq_single v
    (fun v' _ hv' => UniformiserValuation.norm_one h (by rw [UniformiserValuation.val_hat, vy, if_neg hv']))
    (fun hv => absurd (Finset.mem_univ v) hv)] at hn
  have hzv : Valued.v (κ v (NonPolarizableAndCovers.UniformiserNorm.hat κ ((a : L) * star (a : L)) v)) = WithZero.exp (-1) := by
    rw [UniformiserValuation.val_hat, vy, if_pos rfl]
  generalize NonPolarizableAndCovers.UniformiserNorm.hat κ ((a : L) * star (a : L)) v = z at hn hzv
  have z0 : z ≠ 0 := by
    rintro rfl; rw [map_zero, map_zero] at hzv; exact WithZero.exp_ne_zero hzv.symm
  obtain ⟨k, u, hu, hu', he⟩ := Lc.fac v (Units.mk0 z z0)
  have e1 := congrArg (fun t : (Lc.K v)ˣ => Valued.v (κ v (t : Lc.K v))) he
  simp only [Units.val_mk0, Units.val_mul, Units.val_zpow_eq_zpow_val, map_mul, map_zpow₀,
    UniformiserValuation.val_unit h u hu hu', mul_one, UniformiserValuation.val_unif h, hzv] at e1
  rw [← WithZero.exp_zsmul, WithZero.exp_inj, smul_eq_mul] at e1
  have k1 : k = 1 := by omega
  have hz' : z = (Lc.ϖ v : Lc.K v) * u := by
    have := congrArg Units.val he
    rw [Units.val_mk0, Units.val_mul, k1, zpow_one] at this
    exact this
  rw [hz', map_mul, norm_mul, UniformiserValuation.norm_one h (UniformiserValuation.val_unit h u hu hu'), mul_one,
    eq_ratCast (algebraMap ℚ ℚ_[l])] at hn
  rw [hn]
  exact norm_rat hP hx (pv v) ((mem_plOver h _).2 (mS v)) x1
    fun w hlw hne => x0 w ((mem_plOver h w).1 hlw) hne

end NearbyCycles
end
end
section

open NumberField IsDedekindDomain Matrix
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (GLa localComponentGL)

noncomputable section
namespace NearbyCycles.BlockDeterminantFormula
open IwahoriModel (Rank)

theorem blockIndex_inl₂ [Rank] (i : Fin Rank.r) : IwahoriModel.VH.ix4 (.inl i) = Classicality.posB Rank.r false i := by
  ext; simp [IwahoriModel.VH.ix4, Classicality.posB]

theorem blockIndex_inr₂ [Rank] (i : Fin Rank.r) : IwahoriModel.VH.ix4 (.inr i.rev) = Classicality.posB Rank.r true i := by
  ext; simp [IwahoriModel.VH.ix4, Classicality.posB]; omega


theorem symm_false [Rank] (i : Fin Rank.r) : IwahoriModel.VH.ix4.symm (Classicality.posB Rank.r false i) = .inl i := by
  rw [Equiv.symm_apply_eq, blockIndex_inl₂]

theorem symm_true [Rank] (i : Fin Rank.r) : IwahoriModel.VH.ix4.symm (Classicality.posB Rank.r true i) = .inr i.rev := by
  rw [Equiv.symm_apply_eq, blockIndex_inr₂]

theorem blk_AD [Rank] {A : Type} [CommRing A] [StarRing A] (x : UnitaryLift.EvenUnitaryGroup Rank.r A)
    (h0 : (UnitaryLift.mat x).toBlocks₁₂ = 0) : (UnitaryLift.mat x).toBlocks₁₁ * ((UnitaryLift.mat x).toBlocks₂₂)ᴴ = 1 := by
  have h : UnitaryLift.mat x * UnitaryLift.EvenFormMatrix Rank.r A * (UnitaryLift.mat x)ᴴ = UnitaryLift.EvenFormMatrix Rank.r A := x.2
  rw [← fromBlocks_toBlocks (UnitaryLift.mat x), h0] at h
  have h2 := congrArg Matrix.toBlocks₁₂ h
  simpa [UnitaryLift.EvenFormMatrix, fromBlocks_conjTranspose, fromBlocks_multiply] using h2

theorem blk_det [Rank] {A : Type} [CommRing A] [StarRing A] (x : UnitaryLift.EvenUnitaryGroup Rank.r A)
    (h0 : (UnitaryLift.mat x).toBlocks₁₂ = 0) : ((UnitaryLift.mat x).toBlocks₂₂).det * star ((UnitaryLift.mat x).toBlocks₁₁).det = 1 := by
  have h := congrArg Matrix.det (blk_AD x h0)
  rw [det_mul, det_conjTranspose, det_one] at h
  have h' := congrArg star h
  rw [star_mul, star_star, star_one] at h'
  exact h'

theorem det_true {l : ℕ} [Fact l.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[l] E]
    {L : CharactersWithLocalConditions.Fld} [NumberField L] [IsCMField L] {Lc : Classicality.LocalDataAtPrime l O E} {pv : Lc.V → Pl L}
    {κ : ∀ v, Lc.K v ≃+* Fv L (pv v)} {v : Lc.V} [Rank] {x : UnitaryLift.EvenUnitaryGroup Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ L)}
    (h0 : (UnitaryLift.mat x).toBlocks₁₂ = 0) :
    (((UnitaryLift.mat x).toBlocks₂₂).map (((κ v).symm : Fv L (pv v) →+* Lc.K v).comp (AutomorphicRepresentationsGL.ev (pv v)))).det *
      (κ v).symm (AutomorphicRepresentationsGL.ev (pv v) (star (UnitaryLift.mat x).toBlocks₁₁.det)) = 1 := by
  have h1 := RingHom.map_det (((κ v).symm : Fv L (pv v) →+* Lc.K v).comp (AutomorphicRepresentationsGL.ev (pv v))) (UnitaryLift.mat x).toBlocks₂₂
  have h2 := congrArg (((κ v).symm : Fv L (pv v) →+* Lc.K v).comp (AutomorphicRepresentationsGL.ev (pv v))) (blk_det x h0)
  rw [map_mul, map_one, h1] at h2
  exact h2


section main
variable [Rank] {l : ℕ} [Fact l.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[l] E]
  {L : CharactersWithLocalConditions.Fld} [NumberField L] [IsCMField L] {Lc : Classicality.LocalDataAtPrime l O E} {pv : Lc.V → Pl L} {κ : ∀ v, Lc.K v ≃+* Fv L (pv v)}

theorem entry (Gl : Classicality.Glob Lc pv κ) (g : GLa L Rank.r) (v : Lc.V) (b : Bool) (i j : Fin Rank.r) :
    (Gl.jG g (v, b)).val i j = (κ v).symm (AutomorphicRepresentationsGL.ev (pv v) (UnitaryLift.mat (Gl.sA g).1
      (IwahoriModel.VH.ix4.symm (Classicality.posB Rank.r b i)) (IwahoriModel.VH.ix4.symm (Classicality.posB Rank.r b j)))) := by
  rw [Gl.hjG, Gl.hjU]
  rfl


theorem blk_A (Gl : Classicality.Glob Lc pv κ) (g : GLa L Rank.r) : (UnitaryLift.mat (Gl.sA g).1).toBlocks₁₁ = g.val := by
  ext i j
  rw [Matrix.toBlocks₁₁, Matrix.of_apply, ← Gl.isSiegelProjectionA (Gl.sA g) i j, (Gl.hsA g).1]

theorem globalToLocal_false (Gl : Classicality.Glob Lc pv κ) (g : GLa L Rank.r) (v : Lc.V) :
    (Gl.jG g (v, false)).val = g.val.map (((κ v).symm : Fv L (pv v) →+* Lc.K v).comp (AutomorphicRepresentationsGL.ev (pv v))) := by
  ext i j
  rw [entry, symm_false, symm_false, Matrix.map_apply, ← blk_A Gl g]
  rfl

theorem globalToLocal_true (Gl : Classicality.Glob Lc pv κ) (g : GLa L Rank.r) (v : Lc.V) :
    (Gl.jG g (v, true)).val = (((UnitaryLift.mat (Gl.sA g).1).toBlocks₂₂).map
      (((κ v).symm : Fv L (pv v) →+* Lc.K v).comp (AutomorphicRepresentationsGL.ev (pv v)))).submatrix Fin.revPerm Fin.revPerm := by
  ext i j
  rw [entry, symm_true, symm_true]
  rfl

end main

end NearbyCycles.BlockDeterminantFormula

open NearbyCycles.BlockDeterminantFormula in
theorem NearbyCycles.blockDeterminants_holds : NonPolarizableAndCovers.UniformiserNorm.BlockDeterminants := by
  intro _ l _ O E _ _ _ _ L _ _ Lc pv κ Gl g v
  constructor
  · rw [globalToLocal_false]
    exact (RingHom.map_det (((κ v).symm : Fv L (pv v) →+* Lc.K v).comp (AutomorphicRepresentationsGL.ev (pv v))) g.val).symm
  · rw [globalToLocal_true, det_submatrix_equiv_self, ← blk_A Gl g]
    exact det_true (Gl.hsA g).2

end
end
section

open NumberField IsDedekindDomain
open AdelicSymplecticBasics (Pl Fv)

set_option linter.unusedSectionVars false
noncomputable section
namespace NearbyCycles.AbsNormProductFormula
open NonPolarizableAndCovers.LocalComponentValuation NonPolarizableAndCovers.UnitPartCharacter NonPolarizableAndCovers.UniformiserNorm

section norms
variable {L : CharactersWithLocalConditions.Fld} [NumberField L] [IsCMField L] {m : ℕ}

theorem absNorm_eq_prime_pow_of_mem {l : ℕ} [Fact l.Prime] {w : Pl L} (hw : (l : 𝓞 L) ∈ w.asIdeal) :
    ∃ k : ℕ, Ideal.absNorm w.asIdeal = l ^ k := by
  have h1 : Ideal.absNorm w.asIdeal ∣ Ideal.absNorm (Ideal.span {(l : 𝓞 L)}) :=
    Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).2 hw)
  rw [Ideal.absNorm_span_singleton, show (l : 𝓞 L) = algebraMap ℤ (𝓞 L) (l : ℤ) by simp, Algebra.norm_algebraMap,
    Int.natAbs_pow, Int.natAbs_natCast] at h1
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Fact.out).1 h1
  exact ⟨k, hk⟩

variable (l : ℕ) [Fact l.Prime]

theorem absNorm_ne (w : Pl L) : (Ideal.absNorm w.asIdeal : ℚ_[l]) ≠ 0 := by
  have : Ideal.absNorm w.asIdeal ≠ 0 := fun e => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 e)
  exact_mod_cast this

def nq (w : Pl L) : ℚ_[l]ˣ := Units.mk0 _ (absNorm_ne l w)

theorem coe_nq_eq_absNorm (w : Pl L) : ((nq l w : ℚ_[l]ˣ) : ℚ_[l]) = (Ideal.absNorm w.asIdeal : ℚ_[l]) := rfl

def lq : ℚ_[l]ˣ := Units.mk0 (l : ℚ_[l]) (by exact_mod_cast (Fact.out : l.Prime).ne_zero)

theorem uPart_lq : uPart (lq l) = 1 := by
  apply Units.ext; apply Subtype.ext
  rw [uPart_val]
  show (l : ℚ_[l]) * (l : ℚ_[l]) ^ (-(l : ℚ_[l]).valuation) = 1
  rw [Padic.valuation_p, zpow_neg_one]
  exact mul_inv_cancel₀ (by exact_mod_cast (Fact.out : l.Prime).ne_zero)

theorem unitPart_absNorm (w : Pl L) : uPart (nq l w) = nuU l w := by
  by_cases hw : (l : 𝓞 L) ∈ w.asIdeal
  · rw [absNormUnit_eq_one_of_mem hw]
    obtain ⟨k, hk⟩ := absNorm_eq_prime_pow_of_mem hw
    have : nq l w = lq l ^ k := by
      apply Units.ext; rw [coe_nq_eq_absNorm, hk, Units.val_pow_eq_pow_val]; push_cast; rfl
    rw [this, map_pow, uPart_lq, one_pow]
  · apply Units.ext; apply Subtype.ext
    rw [uPart_one (by rw [coe_nq_eq_absNorm]; exact norm_absNorm hw), coe_nq_eq_absNorm]
    exact (coe_absNormUnit hw).symm


theorem det_rat (γ : GL (Fin m) L) : (ArithmeticGroupCohomology.rationalToAdelicGL₅ L m γ).val.det = algebraMap L (AutomorphicRepresentationsGL.FiniteAdeles₄ L) γ.val.det := by
  show ((algebraMap L (AutomorphicRepresentationsGL.FiniteAdeles₄ L)).mapMatrix γ.val).det = _
  exact (RingHom.map_det _ _).symm

theorem normCharacter_rational (γ : GL (Fin m) L) : nuH l (ArithmeticGroupCohomology.rationalToAdelicGL₅ L m γ) = ∏ᶠ w : Pl L, nuU l w ^ vx w γ.val.det := by
  rw [normCharacter_apply]
  refine finprod_congr fun w => ?_
  congr 1
  simp only [vw, vx, coe_localDet, det_rat]
  rfl

theorem uPart_norm (hP : NormPos) (hQ : NormProd) {x : L} (hx : x ≠ 0) (NX : ℚ_[l]ˣ)
    (hN : (NX : ℚ_[l]) = algebraMap ℚ ℚ_[l] (Algebra.norm ℚ x)) : uPart NX = ∏ᶠ w : Pl L, nuU l w ^ vx w x := by
  obtain ⟨hfin, hprod⟩ := hQ L x hx
  rw [abs_of_pos (hP L x hx)] at hprod
  have ha : Function.HasFiniteMulSupport fun w : Pl L => nq l w ^ vx w x := by
    refine Set.Finite.subset hfin fun w hw => ?_
    simp only [Function.mem_mulSupport] at hw ⊢
    intro e; apply hw; apply Units.ext
    rw [Units.val_zpow_eq_zpow_val, coe_nq_eq_absNorm, Units.val_one]
    have := congrArg (fun q : ℚ => (q : ℚ_[l])) e
    push_cast at this; exact this
  have hNX : NX = ∏ᶠ w, nq l w ^ vx w x := by
    apply Units.ext
    rw [hN, hprod, ← Units.coeHom_apply, MonoidHom.map_finprod _ ha,
      show algebraMap ℚ ℚ_[l] (∏ᶠ w : Pl L, (Ideal.absNorm w.asIdeal : ℚ) ^ vx w x) =
        (algebraMap ℚ ℚ_[l]).toMonoidHom (∏ᶠ w : Pl L, (Ideal.absNorm w.asIdeal : ℚ) ^ vx w x) from rfl,
      MonoidHom.map_finprod _ hfin]
    refine finprod_congr fun w => ?_
    simp [coe_nq_eq_absNorm]
  rw [hNX, MonoidHom.map_finprod _ ha]
  exact finprod_congr fun w => by rw [map_zpow, unitPart_absNorm]

end norms

section chi
variable [IwahoriModel.Rank] {l : ℕ} [Fact l.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[l] E]
  {L : CharactersWithLocalConditions.Fld} [NumberField L] [IsCMField L] {Lc : Classicality.LocalDataAtPrime l O E} {pv : Lc.V → Pl L} {κ : ∀ v, Lc.K v ≃+* Fv L (pv v)}

def hq (h : Lc.dbl.G IwahoriModel.Rank.r) (v : Lc.V) : ℚ_[l]ˣ := nmV Lc.dbl IwahoriModel.Rank.r (v, false) h * (nmV Lc.dbl IwahoriModel.Rank.r (v, true) h)⁻¹

theorem unitNormDetCharacter_eq_prod_zpow_neg (j : ℤ) (h : Lc.dbl.G IwahoriModel.Rank.r) :
    unitNormDetCharacter Lc.dbl IwahoriModel.Rank.r (Classicality.shJ j) h = (∏ v, uPart (hq h v)) ^ (-j) := by
  rw [unitNormDetCharacter_apply]
  simp only [Fintype.prod_prod_type, Fintype.prod_bool, Classicality.shJ]
  rw [← Finset.prod_zpow]
  refine Finset.prod_congr rfl fun v _ => ?_
  simp only [hq, map_mul, map_inv, mul_zpow, inv_zpow', neg_neg, if_true, Bool.false_eq_true, if_false]
  exact mul_comm _ _

theorem prod_hq_eq_norm_det (hH : NormHat) (hJ : BlockDeterminants) (Gl : Classicality.Glob Lc pv κ) (hloc : Classicality.IsLoc Lc pv κ) (γ : GL (Fin IwahoriModel.Rank.r) L)
    (hx : γ.val.det ≠ 0) :
    ((∏ v, hq (Gl.jG (ArithmeticGroupCohomology.rationalToAdelicGL₅ L IwahoriModel.Rank.r γ)) v : ℚ_[l]ˣ) : ℚ_[l]) = algebraMap ℚ ℚ_[l] (Algebra.norm ℚ γ.val.det) := by
  rw [Units.coe_prod, ← hH l O E L Lc pv κ hloc _ hx]
  refine Finset.prod_congr rfl fun v _ => ?_
  obtain ⟨hf, ht⟩ := hJ l O E L Lc pv κ Gl (ArithmeticGroupCohomology.rationalToAdelicGL₅ L IwahoriModel.Rank.r γ) v
  have hi : (((nmV Lc.dbl IwahoriModel.Rank.r (v, true) (Gl.jG (ArithmeticGroupCohomology.rationalToAdelicGL₅ L IwahoriModel.Rank.r γ)))⁻¹ : ℚ_[l]ˣ) : ℚ_[l]) =
      Algebra.norm ℚ_[l] ((κ v).symm (AutomorphicRepresentationsGL.ev (pv v) (star (ArithmeticGroupCohomology.rationalToAdelicGL₅ L IwahoriModel.Rank.r γ).val.det))) := by
    refine Units.inv_eq_of_mul_eq_one_right ?_
    rw [coe_normDet]
    exact (map_mul (Algebra.norm ℚ_[l]) _ _).symm.trans (by rw [ht, map_one])
  rw [hq, Units.val_mul, hi, coe_normDet]
  show Algebra.norm ℚ_[l] (Gl.jG (ArithmeticGroupCohomology.rationalToAdelicGL₅ L IwahoriModel.Rank.r γ) (v, false)).val.det * _ = _
  rw [hf, ← map_mul (Algebra.norm ℚ_[l]), ← map_mul (κ v).symm, ← map_mul (AutomorphicRepresentationsGL.ev (pv v)), det_rat, ← ArithmeticGroupCohomology.alg_star,
    ← map_mul]
  rfl

theorem main (hH : NormHat) (hP : NormPos) (hQ : NormProd) (hJ : BlockDeterminants) (Gl : Classicality.Glob Lc pv κ) (j : ℤ)
    (hloc : Classicality.IsLoc Lc pv κ) (γ : GL (Fin IwahoriModel.Rank.r) L) :
    nuH l (ArithmeticGroupCohomology.rationalToAdelicGL₅ L IwahoriModel.Rank.r γ) ^ j * unitNormDetCharacter Lc.dbl IwahoriModel.Rank.r (Classicality.shJ j) (Gl.jG (ArithmeticGroupCohomology.rationalToAdelicGL₅ L IwahoriModel.Rank.r γ)) = 1 := by
  have hx : γ.val.det ≠ 0 := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply]; exact Units.ne_zero _
  rw [unitNormDetCharacter_eq_prod_zpow_neg, normCharacter_rational, ← uPart_norm l hP hQ hx _ (prod_hq_eq_norm_det hH hJ Gl hloc γ hx), zpow_neg]
  rw [map_prod]
  exact mul_inv_cancel (G := ℤ_[l]ˣ) _

end chi
end NearbyCycles.AbsNormProductFormula

namespace NearbyCycles

theorem chiRatOf_holds : NonPolarizableAndCovers.TwistCharacterProductFormula.ChiRatOf :=
  fun hH hP hQ hJ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gl j hloc γ => NearbyCycles.AbsNormProductFormula.main hH hP hQ hJ Gl j hloc γ

end NearbyCycles
end
end
section

open NumberField IsDedekindDomain
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (GLa localToAdelicGL localComponentGL rationalToAdelicGL₅ prodGL)
open AutomorphyLiftingStatement (Ql Ol)
open CharactersWithLocalConditions (G Gal Fld)
open scoped Classical

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace NonPolarizableAndCovers.ThetaCharacterValues
variable {l : ℕ} [Fact l.Prime] {L : Fld} [NumberField L] [IsCMField L] {m : ℕ} {Θ : Classicality.ThD l L m}
  {S : Finset (Pl L)} {N₀ : ℕ} {M E₀ : Fld} {cx : G}

theorem hom_one {θ : G → (Ol l)ˣ} (hθ : AutomorphyLiftingStatement.IsHom (Gal L) θ) : θ 1 = 1 := by
  have := hθ 1 (one_mem _) 1 (one_mem _)
  rw [one_mul] at this
  exact (left_eq_mul.1 this)

theorem hom_inv {θ : G → (Ol l)ˣ} (hθ : AutomorphyLiftingStatement.IsHom (Gal L) θ) {g : G} (hg : g ∈ Gal L) : θ g⁻¹ = (θ g)⁻¹ := by
  have := hθ g hg g⁻¹ (inv_mem hg)
  rw [mul_inv_cancel, hom_one hθ] at this
  exact (eq_inv_of_mul_eq_one_right this.symm)

theorem frob_gal {w : Pl L} {φ : G} (h : Classicality.FrAt w φ) : φ ∈ Gal L := by
  obtain ⟨P, -, hf⟩ := h; exact hf.1

theorem theta_pow (hΘ : Θ.Ok S N₀ M E₀ cx) {g : G} (hg : g ∈ Gal L) : Θ.θ g ^ Θ.l₂ = 1 := hΘ.hom.2.2 g hg

theorem exists_k {w : Pl L} (h : GL (Fin m) (Fv L w)) : ∃ k : ℤ, ‖h.val.det‖ = ‖(SymplecticTransfer.unif w : Fv L w)‖ ^ k := by
  have h0 : h.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 h.isUnit).ne_zero
  obtain ⟨k, hk⟩ := SymplecticTransfer.exists_norm_zpow h0
  refine ⟨-k, ?_⟩
  rw [hk, SymplecticTransfer.norm_unif, inv_zpow', neg_neg]

theorem thetaA_local_pow_eq_one (hΘ : Θ.Ok S N₀ M E₀ cx) {w : Pl L} (hw : w ≠ Θ.q₂) (h : GL (Fin m) (Fv L w)) :
    Θ.θA (localToAdelicGL w h) ^ Θ.l₂ = 1 := by
  obtain ⟨φ, hφ⟩ := NonPolarizableAndCovers.ConjugateFrobeniusElements.frAt_ex w
  obtain ⟨k, hk⟩ := exists_k h
  rw [hΘ.frobeniusValue w φ h k hw hφ hk, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
    theta_pow hΘ (inv_mem (frob_gal hφ)), one_zpow]

theorem thetaA_pow_eq_one (hΘ : Θ.Ok S N₀ M E₀ cx) (g : GLa L m) : Θ.θA g ^ Θ.l₂ = 1 :=
  NonPolarizableAndCovers.RationalPointApproximation.pow_all Θ.θA l Θ.q₂ Θ.l₂ hΘ.rat (fun g hg => hΘ.lev g hg) (fun w hw h => thetaA_local_pow_eq_one hΘ hw h) g

theorem mem_of_pow {E : LocalLiftingRing.Cf l} {e : ℕ} (hE : ∀ z : Ol l, z ^ e = 1 → (z : Ql l) ∈ E) {z : (Ol l)ˣ} (h : z ^ e = 1) :
    ((z : Ol l) : Ql l) ∈ E :=
  hE _ (by rw [← Units.val_pow_eq_pow_val, h, Units.val_one])

theorem thetaA_mem {E : LocalLiftingRing.Cf l} (hΘ : Θ.Ok S N₀ M E₀ cx) (hE : ∀ z : Ol l, z ^ Θ.l₂ = 1 → (z : Ql l) ∈ E) (g : GLa L m) :
    ((Θ.θA g : Ol l) : Ql l) ∈ E :=
  mem_of_pow hE (thetaA_pow_eq_one hΘ g)

end NonPolarizableAndCovers.ThetaCharacterValues

end
end
section

open NumberField IsDedekindDomain
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (GLa localToAdelicGL localComponentGL rationalToAdelicGL₅ prodGL)
open AutomorphyLiftingStatement (Ql Ol)
open CharactersWithLocalConditions (G Gal Fld)
open scoped Classical

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace NonPolarizableAndCovers.TwistingCharacterValues
open NonPolarizableAndCovers.LocalComponentValuation NonPolarizableAndCovers.TwistCongruence NonPolarizableAndCovers.ThetaCharacterValues
variable {l : ℕ} [Fact l.Prime] {E : LocalLiftingRing.Cf l} {L : Fld} [NumberField L] [IsCMField L] {m : ℕ} {Θ : Classicality.ThD l L m}
  {S : Finset (Pl L)} {N₀ : ℕ} {M E₀ : Fld} {cx : G}

def chi (hΘ : Θ.Ok S N₀ M E₀ cx) (hE : ∀ z : Ol l, z ^ Θ.l₂ = 1 → (z : Ql l) ∈ E) (j : ℤ) : GLa L m →* (LocalLiftingRing.OE E)ˣ :=
  adelicTwistCharacter Θ.θA (thetaA_mem hΘ hE) l j

theorem chi_val (hΘ : Θ.Ok S N₀ M E₀ cx) (hE : ∀ z : Ol l, z ^ Θ.l₂ = 1 → (z : Ql l) ∈ E) (j : ℤ) (g : GLa L m) :
    (((chi hΘ hE j g : (LocalLiftingRing.OE E)ˣ) : LocalLiftingRing.OE E) : Ql l) =
      ((Θ.θA g : Ol l) : Ql l) * algebraMap ℚ_[l] (Ql l) ((nuH l g : ℤ_[l]) : ℚ_[l]) ^ j :=
  coe_adelicTwistCharacter _ _ j g

theorem unit_eq {u : (LocalLiftingRing.OE E)ˣ} (h : ((u : LocalLiftingRing.OE E) : Ql l) = 1) : u = 1 := by
  apply Units.ext; apply Subtype.ext; exact h

theorem chi_lev (hΘ : Θ.Ok S N₀ M E₀ cx) (hE : ∀ z : Ol l, z ^ Θ.l₂ = 1 → (z : Ql l) ∈ E) (j : ℤ) {J' : NormFunctor.LvJ L m} (h1 : J' Θ.q₂ ≤ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ Θ.q₂ m 1)
    (h2 : ∀ w, J' w ≤ SymplecticTransfer.IntegralGLSubgroup w (Fin m)) : ∀ g ∈ NormFunctor.levelAwayFromPrime l J', chi hΘ hE j g = 1 := by
  intro g hg
  have hc : ∀ w, localComponentGL w g ∈ (if w ∈ UnitaryTraceFormula.ovP L l then ⊤ else J' w) := fun w =>
    Subgroup.mem_comap.1 (Subgroup.mem_iInf.1 hg w)
  have ht : Θ.θA g = 1 := hΘ.lev g (Subgroup.mem_iInf.2 fun w => Subgroup.mem_comap.2 (by
    have := hc w
    show localComponentGL w g ∈ (if w ∈ UnitaryTraceFormula.ovP L l then ⊤ else if w = Θ.q₂ then UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w m 1 else SymplecticTransfer.IntegralGLSubgroup w (Fin m))
    by_cases ha : w ∈ UnitaryTraceFormula.ovP L l
    · rw [if_pos ha]; exact Subgroup.mem_top _
    · rw [if_neg ha] at this ⊢
      by_cases hb : w = Θ.q₂
      · subst hb; rw [if_pos rfl]; exact h1 this
      · rw [if_neg hb]; exact h2 w this))
  have hn : nuH l g = 1 := normCharacter_eq_one_of_integral l fun w hw => by
    have := hc w
    rw [if_neg (show w ∉ UnitaryTraceFormula.ovP L l from hw)] at this
    exact h2 w this
  apply unit_eq
  rw [chi_val, ht, hn]; simp

theorem chi_rat [IwahoriModel.Rank] (hR : NonPolarizableAndCovers.TwistCharacterProductFormula.ChiRat) {Θ : Classicality.ThD l L IwahoriModel.Rank.r} (hΘ : Θ.Ok S N₀ M E₀ cx) (hE : ∀ z : Ol l, z ^ Θ.l₂ = 1 → (z : Ql l) ∈ E) (j : ℤ)
    (Lc : Classicality.LocalDataAtPrime l (LocalLiftingRing.OE E) E) (pv : Lc.V → Pl L) (κ : ∀ v, Lc.K v ≃+* Fv L (pv v)) (Gl : Classicality.Glob Lc pv κ)
    (hL : Classicality.IsLoc Lc pv κ) (γ : GL (Fin IwahoriModel.Rank.r) L) :
    chi hΘ hE j (rationalToAdelicGL₅ L _ γ) * NonPolarizableAndCovers.TwistCharacterOnTorus.localTwistCharacter Lc IwahoriModel.Rank.r j (Gl.jG (rationalToAdelicGL₅ L _ γ)) = 1 := by
  have h := hR l (LocalLiftingRing.OE E) E L Lc pv κ Gl j hL γ
  have e : chi hΘ hE j (rationalToAdelicGL₅ L _ γ) * NonPolarizableAndCovers.TwistCharacterOnTorus.localTwistCharacter Lc IwahoriModel.Rank.r j (Gl.jG (rationalToAdelicGL₅ L _ γ)) =
      zO (nuH l (rationalToAdelicGL₅ L IwahoriModel.Rank.r γ) ^ j * NonPolarizableAndCovers.UnitPartCharacter.unitNormDetCharacter Lc.dbl IwahoriModel.Rank.r (Classicality.shJ j) (Gl.jG (rationalToAdelicGL₅ L IwahoriModel.Rank.r γ))) := by
    apply Units.ext; apply Subtype.ext
    rw [Units.val_mul, Subring.coe_mul, chi_val, hΘ.rat, map_mul, map_zpow, Units.val_mul, Subring.coe_mul, coe_zpow,
      coe_zO, NonPolarizableAndCovers.TwistCharacterOnTorus.coe_localTwistCharacter, coe_zO]
    simp
  rw [e, h, map_one]

theorem coe_integerRing_unit_zpow (u : (Ol l)ˣ) (n : ℤ) : (((u ^ n : (Ol l)ˣ) : Ol l) : Ql l) = ((u : Ol l) : Ql l) ^ n := by
  have : ∀ v : (Ol l)ˣ, (((v : Ol l) : Ql l)) = ((Units.map (Ol l).subtype.toMonoidHom v : (Ql l)ˣ) : Ql l) :=
    fun _ => rfl
  rw [this, this, map_zpow, Units.val_zpow_eq_zpow_val]

theorem adelicTwistCharacter_heckeOperator (hΘ : Θ.Ok S N₀ M E₀ cx) (hE : ∀ z : Ol l, z ^ Θ.l₂ = 1 → (z : Ql l) ∈ E) (j : ℤ) {w : Pl L}
    (hw : w ≠ Θ.q₂) (hwl : (l : 𝓞 L) ∉ w.asIdeal) {φ : G} (hφ : Classicality.FrAt w φ) {k : ℕ} (hk : k ≤ m) (b : Bool)
    (h : GL (Fin m) (Fv L w)) (hh : h = if b then UnitaryTraceFormula.tk w m k else (UnitaryTraceFormula.tk w m k)⁻¹) :
    (((chi hΘ hE j (localToAdelicGL w h) : (LocalLiftingRing.OE E)ˣ) : LocalLiftingRing.OE E) : Ql l) =
      (((Θ.θ φ⁻¹ : Ol l) : Ql l) * (Ideal.absNorm w.asIdeal : Ql l) ^ j) ^ (if b then (k : ℤ) else -k) := by
  set e : ℤ := if b then (k : ℤ) else -k
  have hd : Matrix.GeneralLinearGroup.det h = SymplecticTransfer.unif w ^ e := by
    rw [hh]; cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, map_inv, NonPolarizableAndCovers.TwistCongruence.det_heckeTorusElement w hk, e, zpow_neg]
    · simp only [↓reduceIte, NonPolarizableAndCovers.TwistCongruence.det_heckeTorusElement w hk, e]
  have hn : ‖h.val.det‖ = ‖(SymplecticTransfer.unif w : Fv L w)‖ ^ e := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply, hd, NonPolarizableAndCovers.TwistCongruence.norm_unif_pow]
  unfold chi
  rw [NonPolarizableAndCovers.TwistCongruence.adelicTwistCharacter_local _ _ j hwl, hd, NonPolarizableAndCovers.TwistCongruence.vw_uniformizer_zpow, hΘ.frobeniusValue w φ h e hw hφ hn, coe_integerRing_unit_zpow, mul_zpow,
    ← zpow_mul]

theorem chi_tw (hΘ : Θ.Ok S N₀ M E₀ cx) (hE : ∀ z : Ol l, z ^ Θ.l₂ = 1 → (z : Ql l) ∈ E) (j : ℤ) {w : Pl L}
    (hw : w ≠ Θ.q₂) (hwl : (l : 𝓞 L) ∉ w.asIdeal) (h : GL (Fin m) (Fv L w))
    (hu : ‖((Matrix.GeneralLinearGroup.det h : (Fv L w)ˣ) : Fv L w)‖ = ‖(SymplecticTransfer.unif w : Fv L w)‖) {φ : G}
    (hφ : Classicality.FrAt w φ) (ϖ : LocalLiftingRing.OE E) (hϖ : ϖ ∣ ((l : ℕ) : LocalLiftingRing.OE E)) {κ n : ℕ} (hκ : κ ≤ n)
    (hN : l ^ n ∣ Ideal.absNorm w.asIdeal - 1) (θ₀ : (LocalLiftingRing.OE E)ˣ)
    (hθ₀ : ((θ₀ : LocalLiftingRing.OE E) : Ql l) = ((Θ.θ φ⁻¹ : Ol l) : Ql l)) :
    ϖ ^ κ ∣ (chi hΘ hE j (localToAdelicGL w h) : LocalLiftingRing.OE E) - θ₀ := by
  have hn1 : ‖h.val.det‖ = ‖(SymplecticTransfer.unif w : Fv L w)‖ ^ (1 : ℤ) := by
    rw [zpow_one, ← Matrix.GeneralLinearGroup.val_det_apply]; exact hu
  have hv : vw w (Matrix.GeneralLinearGroup.det h) = 1 :=
    NonPolarizableAndCovers.TwistCongruence.vw_eq_of_norm_eq _ (by rw [hu, SymplecticTransfer.norm_unif, zpow_neg_one])
  have e1 : chi hΘ hE j (localToAdelicGL w h) = θ₀ * zO (nuU l w) ^ j := by
    apply Units.ext; apply Subtype.ext
    rw [Units.val_mul, Subring.coe_mul, coe_zpow, coe_zO, hθ₀]
    unfold chi
    rw [NonPolarizableAndCovers.TwistCongruence.adelicTwistCharacter_local _ _ j hwl, hv, hΘ.frobeniusValue w φ h 1 hw hφ hn1, zpow_one, coe_absNormUnit hwl, map_natCast, mul_one]
  rw [e1, Units.val_mul]
  have hN1 : 1 ≤ Ideal.absNorm w.asIdeal := Nat.one_le_iff_ne_zero.2 fun h0 =>
    w.ne_bot (Ideal.absNorm_eq_zero_iff.1 h0)
  exact tw_cong ϖ hϖ hκ (nuU l w) (coe_absNormUnit hwl) hN hN1 j _

end NonPolarizableAndCovers.TwistingCharacterValues

end
end
section

open NumberField IsDedekindDomain
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open scoped Classical

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace NonPolarizableAndCovers.UniformiserNormDivisibility
variable {L : CharactersWithLocalConditions.Fld} [NumberField L] [IsCMField L]

theorem det_diagonalPowerOnSet_singleton {w : Pl L} {m : ℕ} (π : (Fv L w)ˣ) (a : Fin m) :
    Matrix.GeneralLinearGroup.det (TameTaylorWilesSystems.diagonalPowerOnSet π {a}) = π := by
  apply Units.ext
  rw [Matrix.GeneralLinearGroup.val_det_apply]
  show (Matrix.diagonal fun i => ((π ^ (if i ∈ ({a} : Finset (Fin m)) then (1 : ℤ) else 0) : (Fv L w)ˣ) : Fv L w)).det = π
  rw [Matrix.det_diagonal, ← Units.coe_prod, NonPolarizableAndCovers.TwistCharacterOnTorus.prod_zpow', Finset.sum_boole]
  simp [Finset.filter_eq']

theorem norm_unif_of {w : Pl L} {π : (Fv L w)ˣ} (h : TameTaylorWilesSystems.Unif π) : ‖(π : Fv L w)‖ = ‖(SymplecticTransfer.unif w : Fv L w)‖ := by
  rw [SymplecticTransfer.norm_of_val w h, SymplecticTransfer.norm_unif, zpow_neg_one]

theorem absNorm_conjPlace (w : Pl L) : Ideal.absNorm (cP w).asIdeal = Ideal.absNorm w.asIdeal := by
  have h := UnitaryLift.residueCard_conjPlace₅ w
  simp only [SymplecticTransfer.qv, Nat.cast_inj] at h
  exact h

theorem norm_uniformiser_conjPlace (w : Pl L) : ‖(SymplecticTransfer.unif (cP w) : Fv L (cP w))‖ = ‖(SymplecticTransfer.unif w : Fv L w)‖ := by
  rw [SymplecticTransfer.norm_unif, SymplecticTransfer.norm_unif, UnitaryLift.residueCard_conjPlace₅]

theorem varpi_dvd {l : ℕ} [Fact l.Prime] {E : LocalLiftingRing.Cf l} [IsDiscreteValuationRing (LocalLiftingRing.OE E)] {ϖ : LocalLiftingRing.OE E}
    (h : Classicality.CoefficientRingConditions l (LocalLiftingRing.OE E) E ϖ) : ϖ ∣ ((l : ℕ) : LocalLiftingRing.OE E) := by
  have e := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 h.irr
  have := h.pm
  rw [e] at this
  exact Ideal.mem_span_singleton.1 this

end NonPolarizableAndCovers.UniformiserNormDivisibility

end
end
section

open NumberField IsDedekindDomain
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open ArithmeticGroupCohomology (GLa localToAdelicGL localComponentGL rationalToAdelicGL₅ prodGL)
open AutomorphyLiftingStatement (Ql Ol)
open CharactersWithLocalConditions (G Gal Fld)
open scoped Classical

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace NonPolarizableAndCovers.TwistExistence
open NonPolarizableAndCovers.ThirdPlaceOverSplitPrime NonPolarizableAndCovers.ConjugateFrobeniusElements NonPolarizableAndCovers.DeepCongruenceLevel NonPolarizableAndCovers.LocalComponentValuation NonPolarizableAndCovers.TwistCongruence NonPolarizableAndCovers.ThetaCharacterValues NonPolarizableAndCovers.TwistingCharacterValues NonPolarizableAndCovers.UniformiserNormDivisibility

theorem twEx_of (hH : NonPolarizableAndCovers.UniformiserNorm.NormHat) (hP : NonPolarizableAndCovers.UniformiserNorm.NormPos) (hD : NonPolarizableAndCovers.UniformiserNorm.NormProd) (hJg : NonPolarizableAndCovers.UniformiserNorm.BlockDeterminants)
    (hU : NonPolarizableAndCovers.UniformiserNorm.UnifNormOf) (hR : NonPolarizableAndCovers.TwistCharacterProductFormula.ChiRatOf) : Classicality.T.TwEx := by
  intro l q _
  refine ⟨id, ?_⟩
  intro _ E L _ _ U _ Λ 𝒬 X J S ix hslow hr0 hX hGL hJ hS hΛ hix 𝒢 Θ N₀ M ix₀ j hV hE hq2 hΘ h𝒢
  have hUn := hU hH hD
  have hRat : NonPolarizableAndCovers.TwistCharacterProductFormula.ChiRat := hR hH hP hD hJg
  obtain ⟨r₂, hr₂, hr₂q⟩ := exists_prime Θ.q₂
  obtain ⟨hcq, -, hsq, hrest⟩ := hΘ.pl
  obtain ⟨hrl, hspl, hrS, -⟩ := hrest r₂ hr₂ hr₂q
  obtain ⟨hbase, hbs, -, hcx⟩ := h𝒢.base
  obtain ⟨w₀, hw₀r, hw₀q, hw₀c⟩ := exists_third hr₂ hspl (three_le hbs.2.2) Θ.q₂ (cP Θ.q₂)
  have hsp : ∀ w : Pl L, (r₂ : 𝓞 L) ∈ w.asIdeal → UnitarySimilitudeShimura.SplitE 𝒢.E₀ w := fun w hw =>
    splitE_of hbase.iq hbase.le hr₂ hr₂q hw hsq
  set T : Finset (Pl L) := {Θ.q₂, cP Θ.q₂, w₀, cP w₀} with hTdef
  have hT : ∀ w ∈ T, (r₂ : 𝓞 L) ∈ w.asIdeal := by
    intro w hw
    simp only [hTdef, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact hr₂q
    · exact natCast_mem_conjPlace_iff₂.2 hr₂q
    · exact hw₀r
    · exact natCast_mem_conjPlace_iff₂.2 hw₀r
  have hTc : ∀ w ∈ T, cP w ∈ T := by
    intro w hw
    simp only [hTdef, Finset.mem_insert, Finset.mem_singleton] at hw ⊢
    rcases hw with rfl | rfl | rfl | rfl <;> simp [UnitaryLift.conjPlace_conjPlace₆]
  have hTS : ∀ w ∈ T, w ∉ S := fun w hw h => hrS w h (hT w hw)
  have hTl : ∀ w ∈ T, w ∉ UnitaryTraceFormula.ovP L l := fun w hw h => hrl (prime_uniq hr₂ (Fact.out) (hT w hw) h)
  have hTΛ : ∀ n i, Λ.w n i ∉ T := fun n i h => hq2 n i r₂ hr₂ hr₂q (hT _ h)
  have hqT : Θ.q₂ ∈ T := by simp [hTdef]
  have hcqT : cP Θ.q₂ ∈ T := by simp [hTdef]
  have hwT : w₀ ∈ T := by simp [hTdef]
  have hcwT : cP w₀ ∈ T := by simp [hTdef]
  have hcwq : cP w₀ ≠ Θ.q₂ := fun e => hw₀c (by rw [← e, UnitaryLift.conjPlace_conjPlace₆])
  have hcwc : cP w₀ ≠ cP Θ.q₂ := fun e => hw₀q (by rw [← UnitaryLift.conjPlace_conjPlace₆ w₀, e, UnitaryLift.conjPlace_conjPlace₆])
  set S' : Finset (Pl L) := S ∪ T with hS'
  have hJ'le : ∀ w, jp J Θ.q₂ w₀ w ≤ J w := jp_le_of_goodJ hJ (hTS _ hqT) (hTS _ hwT) (hTS _ hcwT)
  choose z₁ z₂ hz12 hz using h𝒢.thetaFrobeniusValues
  have hgal : ∀ {w : Pl L} {φ : G}, Classicality.FrAt w φ → φ ∈ Gal L := fun h => frob_gal h
  have hth := hΘ.hom.1
  have hzp : ∀ i, z₁ i ^ Θ.l₂ = 1 ∧ z₂ i ^ Θ.l₂ = 1 := by
    intro i
    obtain ⟨φ, hφ⟩ := frAt_ex (Λ.w 0 i)
    obtain ⟨e1, e2⟩ := hz i 0 φ hφ
    refine ⟨by rw [← e1]; exact theta_pow hΘ (hgal hφ), by rw [← e2]; exact theta_pow hΘ (complexConj_conj_mem_gal₄ hcx (hgal hφ))⟩
  have hinvp : ∀ z : (Ol l)ˣ, z ^ Θ.l₂ = 1 → z⁻¹ ^ Θ.l₂ = 1 := fun z h => by rw [inv_pow, h, inv_one]
  let θ₀ : Fin q → (LocalLiftingRing.OE E)ˣ := fun i => unitOfMemIntegerRing (z₁ i)⁻¹ (mem_of_pow hE (hinvp _ (hzp i).1))
    (by rw [inv_inv]; exact mem_of_pow hE (hzp i).1)
  let θ₁ : Fin q → (LocalLiftingRing.OE E)ˣ := fun i => unitOfMemIntegerRing (z₂ i)⁻¹ (mem_of_pow hE (hinvp _ (hzp i).2))
    (by rw [inv_inv]; exact mem_of_pow hE (hzp i).2)
  have hθ₀ : ∀ n i φ, Classicality.FrAt (Λ.w n i) φ → (((θ₀ i : LocalLiftingRing.OE E)) : Ql l) = ((Θ.θ φ⁻¹ : Ol l) : Ql l) := by
    intro n i φ hφ
    show (((z₁ i)⁻¹ : (Ol l)ˣ) : Ol l) = ((Θ.θ φ⁻¹ : Ol l) : Ql l)
    rw [hom_inv hth (hgal hφ), (hz i n φ hφ).1]
  have hθ₁ : ∀ n i φ, Classicality.FrAt (Λ.w n i) φ →
      (((θ₁ i : LocalLiftingRing.OE E)) : Ql l) = ((Θ.θ (𝒢.cx * φ⁻¹ * 𝒢.cx⁻¹) : Ol l) : Ql l) := by
    intro n i φ hφ
    show (((z₂ i)⁻¹ : (Ol l)ˣ) : Ol l) = ((Θ.θ (𝒢.cx * φ⁻¹ * 𝒢.cx⁻¹) : Ol l) : Ql l)
    rw [show 𝒢.cx * φ⁻¹ * 𝒢.cx⁻¹ = (𝒢.cx * φ * 𝒢.cx⁻¹)⁻¹ by group, hom_inv hth (complexConj_conj_mem_gal₄ hcx (hgal hφ)),
      (hz i n φ hφ).2]
  refine ⟨S', jp J Θ.q₂ w₀, chi hΘ hE j, NonPolarizableAndCovers.TwistCharacterOnTorus.localTwistCharacter X.Lc IwahoriModel.Rank.r j, θ₀, θ₁, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    refine ⟨Finset.subset_union_left, fun w hw => ?_, fun n i h => ?_, Finset.mem_union_right _ hqT⟩
    · rcases Finset.mem_union.1 hw with h | h
      · exact ⟨(hS w h).1, Finset.mem_union_left _ (hS w h).2, h𝒢.spl.1 w h⟩
      · have h1 := hsp w (hT w h)
        refine ⟨fun e => ?_, Finset.mem_union_right _ (hTc w h), h1⟩
        obtain ⟨x, hx, -, hxc⟩ := h1
        exact hxc (show x ∈ (cP w).asIdeal by rw [e]; exact hx)
    · rcases Finset.mem_union.1 h with h | h
      · exact (hΛ n i).1 h
      · exact hTΛ n i h
  ·
    refine ⟨goodJ_jp hJ Finset.subset_union_left (Finset.mem_union_right _ hqT) (Finset.mem_union_right _ hwT)
      (Finset.mem_union_right _ hcwT) hJ'le, hJ'le, fun w hw => ?_, ?_⟩
    · exact jp_eq_of_ne (fun e => hTl _ hqT (e ▸ hw)) (fun e => hTl _ hwT (e ▸ hw)) (fun e => hTl _ hcwT (e ▸ hw))
    · rw [jp_eq_of_ne hcq (fun e => hw₀c e.symm) (fun e => hcwc e.symm)]
      exact hJ.off _ (hTS _ hcqT)
  ·
    refine ⟨w₀, Finset.mem_union_right _ hwT, hTl _ hwT, r₂, hr₂, hw₀r, ?_⟩
    exact valuation_sub_one_le_of_mem_jp hw₀q hcwq fun w hw => (hspl w (by
      rcases hw with rfl | rfl
      · exact hw₀r
      · exact natCast_mem_conjPlace_iff₂.2 hw₀r)).2
  ·
    have hϖ := varpi_dvd hX.coefficientConditions
    have hκ : ∀ n, Λ.κ n ≤ n := fun n => by rcases hslow n with h | h <;> simp_all
    refine ⟨chi_lev hΘ hE j (by rw [jp_self_eq_Km]) (jp_le_integralGL (fun w => (hJ.lev.1 w).2) _ _), fun γ => ?_,
      fun k hk => NonPolarizableAndCovers.TwistCharacterOnTorus.localTwistCharacter_of_mem_iwahori X.Lc IwahoriModel.Rank.r j hk, fun n i a => ?_, fun n i a x hx => ?_⟩
    · rw [hX.generalLinearAtP₂.iot]
      exact chi_rat hRat hΘ hE j X.Lc X.pv X.κ X.Gl hX.loc γ
    · obtain ⟨φ, hφ⟩ := frAt_ex (Λ.w n i)
      have hw : Λ.w n i ≠ Θ.q₂ := fun e => hTΛ n i (e ▸ hqT)
      exact chi_tw hΘ hE j hw (hGL.off n i).1 _ (by rw [det_diagonalPowerOnSet_singleton]; exact norm_unif_of (Λ.tw n i).unif) hφ X.ϖ hϖ
        (hκ n) (Λ.tw n i).dvd (θ₀ i) (hθ₀ n i φ hφ)
    · obtain ⟨φ, hφ⟩ := frAt_ex (Λ.w n i)
      have hψ := frAt_conj hcx hφ
      have hw : cP (Λ.w n i) ≠ Θ.q₂ := fun e => hTΛ n i (by rw [← UnitaryLift.conjPlace_conjPlace₆ (Λ.w n i), e]; exact hcqT)
      have hwl : (l : 𝓞 L) ∉ (cP (Λ.w n i)).asIdeal := fun h => (hGL.off n i).1 (natCast_mem_conjPlace_iff₂.1 h)
      refine chi_tw hΘ hE j hw hwl _ ?_ hψ X.ϖ hϖ (hκ n) (by rw [absNorm_conjPlace]; exact (Λ.tw n i).dvd) (θ₁ i) ?_
      · rw [det_diagonalPowerOnSet_singleton, hx, UnitaryLift.norm_cL, norm_unif_of (Λ.tw n i).unif, norm_uniformiser_conjPlace]
      · rw [hθ₁ n i φ hφ, show (𝒢.cx * φ * 𝒢.cx⁻¹)⁻¹ = 𝒢.cx * φ⁻¹ * 𝒢.cx⁻¹ by group]
  ·
    intro w φ k b hw hφ hk
    have hwS : w ∉ S := fun h => hw (Finset.mem_union_left _ h)
    have hwq : w ≠ Θ.q₂ := fun e => hw (Finset.mem_union_right _ (e ▸ hqT))
    have hwl : (l : 𝓞 L) ∉ w.asIdeal := fun h => hwS (hJ.ell w h)
    exact adelicTwistCharacter_heckeOperator hΘ hE j hwq hwl hφ hk b _ rfl
  ·
    intro v k
    rw [hX.tg]
    exact NonPolarizableAndCovers.TwistCharacterOnTorus.localTwistCharacter_torus X.Lc j v k (hUn l _ E L X.Lc X.pv X.κ hX.loc v)
  ·
    exact fun n i φ hφ => ⟨hθ₀ n i φ hφ, hθ₁ n i φ hφ⟩

end NonPolarizableAndCovers.TwistExistence

theorem Classicality.twEx_holds : Classicality.T.TwEx :=
  NonPolarizableAndCovers.TwistExistence.twEx_of NearbyCycles.normHat_holds NearbyCycles.normPos_holds NearbyCycles.normProd_holds NearbyCycles.blockDeterminants_holds NearbyCycles.unifNormOf_holds
    NearbyCycles.chiRatOf_holds

end
end

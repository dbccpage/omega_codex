import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.Defs
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.IwahoriMatrices
import Gln.Reciprocity.RegularWeight.Adeles.UnitaryGroup.Rank
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.ShimuraDatum
import Gln.Functoriality.SmallRank.ModuliSpaces.IntegralModels.HodgeBundleAmple
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Defs
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical Pointwise
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂
open UnitarySimilitudeShimura
namespace DecompositionGroupAction

variable (P : Ideal Zb) [P.IsPrime]
theorem smul_mem_iff {g : G} (hg : g ∈ Dec P) (x : Zb) : g • x ∈ P ↔ x ∈ P := by
  have h : g • P = P := hg
  constructor
  · intro hx
    have : g • x ∈ g • P := by rw [h]; exact hx
    exact (Ideal.smul_mem_pointwise_smul_iff).1 this
  · intro hx
    rw [← h]; exact Ideal.smul_mem_pointwise_smul_iff.2 hx
abbrev galoisRingHomIntegers (g : G) : Zb →+* Zb := MulSemiringAction.toRingHom G Zb g
def galoisLocalRingHom {g : G} (hg : g ∈ Dec P) : ClosureValuationRing P →+* ClosureValuationRing P :=
  Localization.localRingHom P P (galoisRingHomIntegers g) (by
    ext x; simp only [Ideal.mem_comap]; exact (smul_mem_iff P hg x).symm)
theorem galoisLocalRingHom_algebraMap {g : G} (hg : g ∈ Dec P) (x : Zb) :
    galoisLocalRingHom P hg (algebraMap Zb (ClosureValuationRing P) x) = algebraMap Zb (ClosureValuationRing P) (g • x) := by
  simp [galoisLocalRingHom, Localization.localRingHom_to_map]
theorem toQ_galoisLocalRingHom {g : G} (hg : g ∈ Dec P) (a : ClosureValuationRing P) : ClosureValuationRing.toQ P (galoisLocalRingHom P hg a) = g (ClosureValuationRing.toQ P a) := by
  have : (ClosureValuationRing.toQ P).comp (galoisLocalRingHom P hg) = (g : Qb →+* Qb).comp (ClosureValuationRing.toQ P) := by
    apply IsLocalization.ringHom_ext P.primeCompl
    ext x
    simp [galoisLocalRingHom, ClosureValuationRing.toQ, Localization.localRingHom_to_map, IsLocalization.lift_eq]
    rfl
  exact congrArg (fun f : ClosureValuationRing P →+* Qb => f a) this
theorem galoisLocalRingHom_inv_apply {g : G} (hg : g ∈ Dec P) (a : ClosureValuationRing P) : galoisLocalRingHom P (inv_mem hg) (galoisLocalRingHom P hg a) = a := by
  have : (galoisLocalRingHom P (inv_mem hg)).comp (galoisLocalRingHom P hg) = RingHom.id _ := by
    apply IsLocalization.ringHom_ext P.primeCompl
    ext x
    simp only [RingHom.comp_apply, galoisLocalRingHom_algebraMap, RingHom.id_apply, inv_smul_smul]
  exact congrArg (fun f : ClosureValuationRing P →+* ClosureValuationRing P => f a) this
def galoisLocalRingEquiv {g : G} (hg : g ∈ Dec P) : ClosureValuationRing P ≃+* ClosureValuationRing P :=
  { galoisLocalRingHom P hg with
    invFun := galoisLocalRingHom P (inv_mem hg)
    left_inv := galoisLocalRingHom_inv_apply P hg
    right_inv := fun a => by simpa using galoisLocalRingHom_inv_apply P (inv_mem hg) a }
theorem galoisLocalRingEquiv_apply {g : G} (hg : g ∈ Dec P) (a : ClosureValuationRing P) : galoisLocalRingEquiv P hg a = galoisLocalRingHom P hg a := rfl
theorem residue_galoisLocalRingEquiv {g : G} (hg : g ∈ Dec P) (hi : g ∈ Ine P) (a : ClosureValuationRing P) :
    IsLocalRing.residue (ClosureValuationRing P) (galoisLocalRingEquiv P hg a) = IsLocalRing.residue (ClosureValuationRing P) a := by
  have : (IsLocalRing.residue (ClosureValuationRing P)).comp (galoisLocalRingHom P hg) = IsLocalRing.residue (ClosureValuationRing P) := by
    apply IsLocalization.ringHom_ext P.primeCompl
    ext x
    simp only [RingHom.comp_apply, galoisLocalRingHom_algebraMap]
    rw [← sub_eq_zero, ← map_sub, ← map_sub, IsLocalRing.residue_eq_zero_iff]
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff (ClosureValuationRing P) P _).2 (hi x)
  exact congrArg (fun f : ClosureValuationRing P →+* _ => f a) this
theorem smul_fix {k : Fld} {g : G} (hk : g ∈ Gal k) (x : 𝓞 k) :
    g • (algebraMap (𝓞 k) Zb x) = algebraMap (𝓞 k) Zb x := by
  apply Subtype.ext
  show g ((algebraMap (𝓞 k) Zb x : Zb) : Qb) = _
  have h : ((algebraMap (𝓞 k) Zb x : Zb) : Qb) = ((x : k) : Qb) := rfl
  rw [h]
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hk _ (x : k).2
theorem galoisLocalRingEquiv_comp_toO {k : Fld} [NumberField k] {w : Pl k} (v : Over k w) {g : G} (hg : g ∈ Dec v.P) (hk : g ∈ Gal k) :
    (galoisLocalRingEquiv v.P hg).toRingHom.comp v.toO = v.toO := by
  apply IsLocalization.ringHom_ext w.asIdeal.primeCompl
  ext x
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, galoisLocalRingEquiv_apply, Over.toO,
    Localization.localRingHom_to_map, galoisLocalRingHom_algebraMap, smul_fix hk]
theorem char_prime {k : Fld} [NumberField k] {w : Pl k} (v : Over k w) :
    (ringChar (primeResidueField v.P)).Prime ∧ ((ringChar (primeResidueField v.P) : ℕ) : ClosureValuationRing v.P) ∈ IsLocalRing.maximalIdeal (ClosureValuationRing v.P) := by
  have hn : ((Ideal.absNorm w.asIdeal : ℕ) : primeResidueField v.P) = 0 := by
    have h1 : ((Ideal.absNorm w.asIdeal : ℕ) : 𝓞 k) ∈ w.asIdeal := Ideal.absNorm_mem _
    generalize Ideal.absNorm w.asIdeal = n at h1 ⊢
    rw [v.ov, Ideal.mem_comap, map_natCast] at h1
    have h2 := (IsLocalization.AtPrime.to_map_mem_maximal_iff (ClosureValuationRing v.P) v.P _).2 h1
    rw [map_natCast] at h2
    rw [← map_natCast (IsLocalRing.residue (ClosureValuationRing v.P)), IsLocalRing.residue_eq_zero_iff]
    exact h2
  have hne : ringChar (primeResidueField v.P) ≠ 0 := by
    intro h0
    have := ringChar.dvd hn
    rw [h0, zero_dvd_iff, Ideal.absNorm_eq_zero_iff] at this
    exact w.ne_bot this
  refine ⟨(CharP.char_is_prime_or_zero (primeResidueField v.P) _).resolve_right hne, ?_⟩
  rw [← IsLocalRing.residue_eq_zero_iff, map_natCast]
  exact ringChar.Nat.cast_ringChar
end DecompositionGroupAction
end IwahoriModel.IwahoriLevelModel₂
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical Pointwise
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂
open UnitarySimilitudeShimura
attribute [local instance] EtaleCohomologyTheory.algebra_localization_algClosure
namespace DecompositionGroupAction
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I} {K : Subgroup (UnitarySimilitudeGroupType B C)}
  {w : Pl k} {ψ : Spl B N w} {M : Model T E₀ K ψ} [∀ v : Over k w, EtaleCohomologyTheory.Trait (ClosureValuationRing v.P) Qb]
  {Z : ITower M} {KI : Subgroup (UnitarySimilitudeGroupType B C)} {v : Over k w}
theorem specMap_id₂ (R : Type) [CommRing R] : spectrumMap₂ (RingHom.id R) = 𝟙 _ := by
  show Spec.map (CommRingCat.ofHom (RingHom.id R)) = _
  rw [CommRingCat.ofHom_id]; exact Spec.map_id _
theorem specMap_comp₄ {R S U : Type} [CommRing R] [CommRing S] [CommRing U] (a : S →+* U) (c : R →+* S) :
    spectrumMap₂ a ≫ spectrumMap₂ c = spectrumMap₂ (a.comp c) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
def baseTwistEndomorphism (b : IwahoriBase Z KI v) (e : ClosureValuationRing v.P ≃+* ClosureValuationRing v.P) (he : e.toRingHom.comp v.toO = v.toO) : b.X.M ⟶ b.X.M :=
  b.e_isPullback.lift b.e (b.X.f ≫ spectrumMap₂ e.toRingHom) (by rw [b.e_isPullback.w, Category.assoc, specMap_comp₄, he])
theorem tau_e (b : IwahoriBase Z KI v) (e : ClosureValuationRing v.P ≃+* ClosureValuationRing v.P) he : baseTwistEndomorphism b e he ≫ b.e = b.e := b.e_isPullback.lift_fst _ _ _
theorem tau_f (b : IwahoriBase Z KI v) (e : ClosureValuationRing v.P ≃+* ClosureValuationRing v.P) he : baseTwistEndomorphism b e he ≫ b.X.f = b.X.f ≫ spectrumMap₂ e.toRingHom :=
  b.e_isPullback.lift_snd _ _ _
theorem symm_comp_toO (e : ClosureValuationRing v.P ≃+* ClosureValuationRing v.P) (he : e.toRingHom.comp v.toO = v.toO) :
    e.symm.toRingHom.comp v.toO = v.toO := by
  conv_lhs => rw [← he]
  ext x; simp
theorem tau_tau (b : IwahoriBase Z KI v) (e : ClosureValuationRing v.P ≃+* ClosureValuationRing v.P) he :
    baseTwistEndomorphism b e he ≫ baseTwistEndomorphism b e.symm (symm_comp_toO e he) = 𝟙 _ := by
  apply b.e_isPullback.hom_ext
  · rw [Category.assoc, tau_e, tau_e, Category.id_comp]
  · rw [Category.assoc, tau_f, ← Category.assoc, tau_f, Category.assoc, specMap_comp₄, Category.id_comp]
    have : e.toRingHom.comp e.symm.toRingHom = RingHom.id _ := by ext x; simp
    rw [this, specMap_id₂, Category.comp_id]
instance tau_iso (b : IwahoriBase Z KI v) (e : ClosureValuationRing v.P ≃+* ClosureValuationRing v.P) he : IsIso (baseTwistEndomorphism b e he) := by
  refine ⟨baseTwistEndomorphism b e.symm (symm_comp_toO e he), tau_tau b e he, ?_⟩
  have h := tau_tau b e.symm (symm_comp_toO e he)
  have : e.symm.symm = e := rfl
  simpa using h
def twBase (b : IwahoriBase Z KI v) (g : G) (hg : g ∈ loc k v.P) : EichlerShimuraIwahori.V.SemilinearAutomorphism b.X where
  σ := galoisLocalRingEquiv v.P (Subgroup.mem_inf.1 hg).1
  τ := baseTwistEndomorphism b _ (galoisLocalRingEquiv_comp_toO v _ (Subgroup.mem_inf.1 hg).2)
  ov := tau_f b _ _
  τG := b.X.sq.lift (b.X.g ≫ baseTwistEndomorphism b _ (galoisLocalRingEquiv_comp_toO v _ (Subgroup.mem_inf.1 hg).2)) (b.X.fG ≫ spectrumMap₂ (g : Qb →+* Qb)) (by
    rw [Category.assoc, tau_f, ← Category.assoc, b.X.sq.w, Category.assoc, Category.assoc, specMap_comp₄, specMap_comp₄]
    congr 2
    ext a
    exact toQ_galoisLocalRingHom v.P (Subgroup.mem_inf.1 hg).1 a)
  w := b.X.sq.lift_fst _ _ _
theorem twBase_comp_proj (b : IwahoriBase Z KI v) (g : G) (hg : g ∈ loc k v.P) : (twBase b g hg).τ ≫ b.e = b.e :=
  tau_e b _ (galoisLocalRingEquiv_comp_toO v _ (Subgroup.mem_inf.1 hg).2)
theorem twBase_comp_structureMap (b : IwahoriBase Z KI v) (g : G) (hg : g ∈ loc k v.P) :
    (twBase b g hg).τ ≫ b.X.f = b.X.f ≫ spectrumMap₂ (twBase b g hg).σ.toRingHom :=
  tau_f b _ (galoisLocalRingEquiv_comp_toO v _ (Subgroup.mem_inf.1 hg).2)
theorem toQ_twBase_apply (b : IwahoriBase Z KI v) (g : G) (hg : g ∈ loc k v.P) (a : ClosureValuationRing v.P) :
    ClosureValuationRing.toQ v.P ((twBase b g hg).σ a) = (g : Qb →+* Qb) (ClosureValuationRing.toQ v.P a) :=
  toQ_galoisLocalRingHom v.P (Subgroup.mem_inf.1 hg).1 a
theorem twBase_fr_zero_of_inertia (b : IwahoriBase Z KI v) (g : G) (hg : g ∈ loc k v.P) (hi : g ∈ Ine v.P) :
    (twBase b g hg).Fr (ringChar (IsLocalRing.ResidueField (ClosureValuationRing v.P))) 0 ∧ ∀ x, (twBase b g hg).IsImagePoint x x := by
  have hd := (Subgroup.mem_inf.1 hg).1
  have hr : ∀ a, IsLocalRing.residue (ClosureValuationRing v.P) ((twBase b g hg).σ a) = IsLocalRing.residue (ClosureValuationRing v.P) a :=
    residue_galoisLocalRingEquiv v.P hd hi
  refine ⟨⟨(char_prime v).1, (char_prime v).2, fun a => ?_⟩, fun x => ?_⟩
  · rw [pow_zero, pow_one, ← IsLocalRing.residue_eq_zero_iff, map_sub, hr, sub_self]
  · have hm : (IsLocalRing.ResidueField.mapEquiv (twBase b g hg).σ.symm).toRingHom = RingHom.id _ := by
      refine RingHom.ext fun y => ?_
      obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective y
      show IsLocalRing.ResidueField.map _ (IsLocalRing.residue _ a) = _
      rw [IsLocalRing.ResidueField.map_residue, RingHom.id_apply]
      have := hr ((twBase b g hg).σ.symm a)
      rw [RingEquiv.apply_symm_apply] at this
      exact this.symm
    show x.1 = spectrumMap₂ _ ≫ x.1 ≫ (twBase b g hg).τ
    rw [hm, specMap_id₂, Category.id_comp]
    have hc : (IsLocalRing.residue (ClosureValuationRing v.P)).comp (twBase b g hg).σ.toRingHom = IsLocalRing.residue (ClosureValuationRing v.P) :=
      RingHom.ext hr
    apply b.e_isPullback.hom_ext
    · rw [Category.assoc, twBase_comp_proj]
    · rw [Category.assoc, twBase_comp_structureMap, ← Category.assoc, x.2, specMap_comp₄, hc]
end DecompositionGroupAction
end IwahoriModel.IwahoriLevelModel₂
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂
open UnitarySimilitudeShimura
namespace TorsionFlagValuationIntegrality
variable {k : Fld} [NumberField k] {w : Pl k} {N : ℕ}

def LpV (n : ℕ) (y : Fin N → Ew k w) : Prop :=
  (∀ m, Valued.v (y m) ≤ WithZero.exp (1 : ℤ)) ∧ ∀ m : Fin N, n ≤ m.val → Valued.v (y m) ≤ 1

def imS (P : Matrix (Fin N) (Fin N) (Ew k w)) : Set (TorsionPointQuotient k w N) :=
  {x | ∃ y, IsIntegralVector₆ y ∧ x = ((P *ᵥ y : Fin N → Ew k w) : TorsionPointQuotient k w N)}

theorem le_exp_neg {x : WithZero (Multiplicative ℤ)} (h : x < 1) : x ≤ WithZero.exp (-1 : ℤ) := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact zero_le
  · rw [← WithZero.exp_log hx] at h ⊢
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at h
    exact WithZero.exp_le_exp.2 (by omega)

theorem mul_le_one_of {x y : WithZero (Multiplicative ℤ)} (hx : x ≤ WithZero.exp (-1 : ℤ))
    (hy : y ≤ WithZero.exp (1 : ℤ)) : x * y ≤ 1 := by
  calc x * y ≤ WithZero.exp (-1 : ℤ) * WithZero.exp (1 : ℤ) := mul_le_mul' hx hy
    _ = 1 := by rw [← WithZero.exp_add]; simp

theorem isIntegralVector_mulVec {A : Matrix (Fin N) (Fin N) (Ew k w)} (hA : IsIntegralLocalMatrix₂ A) {y : Fin N → Ew k w} (hy : IsIntegralVector₆ y) :
    IsIntegralVector₆ (A *ᵥ y) := by
  intro i
  simp only [Matrix.mulVec, dotProduct]
  exact Valuation.map_sum_le _ fun l _ => by rw [map_mul]; exact mul_le_one' (hA i l) (hy l)

theorem lp_mulVec {A : Matrix (Fin N) (Fin N) (Ew k w)} (hA : IsIntegralLocalMatrix₂ A)
    (hl : ∀ i j : Fin N, j < i → Valued.v (A i j) < 1) {n : ℕ} {y : Fin N → Ew k w} (hy : LpV n y) :
    LpV n (A *ᵥ y) := by
  refine ⟨fun i => ?_, fun i hi => ?_⟩
  · simp only [Matrix.mulVec, dotProduct]
    exact Valuation.map_sum_le _ fun l _ => by
      rw [map_mul]; exact (mul_le_mul' (hA i l) (hy.1 l)).trans (le_of_eq (one_mul _))
  · simp only [Matrix.mulVec, dotProduct]
    refine Valuation.map_sum_le _ fun l _ => ?_
    rw [map_mul]
    by_cases hm : n ≤ l.val
    · exact mul_le_one' (hA i l) (hy.2 l hm)
    · exact mul_le_one_of (le_exp_neg (hl i l (by rw [Fin.lt_def]; omega))) (hy.1 l)

theorem iwahori_inv_lower_lt_one {A : GL (Fin N) (Ew k w)} (hA : A ∈ EichlerShimuraIwahori.V.IwahoriSet w N) :
    ∀ i j : Fin N, j < i → Valued.v ((A⁻¹ : GL (Fin N) (Ew k w)).val i j) < 1 :=
  IwahoriModel.IwahoriModelAssembly.low_inv Valued.v A.val (A⁻¹ : GL (Fin N) (Ew k w)).val hA.1.1 hA.1.2 (by rw [Units.inv_mul]) hA.2

theorem torsionImage_sub_mem {P : Matrix (Fin N) (Fin N) (Ew k w)} {x x' : TorsionPointQuotient k w N} (hx : x ∈ imS P) (hx' : x' ∈ imS P) :
    x - x' ∈ imS P := by
  obtain ⟨y, hy, rfl⟩ := hx
  obtain ⟨y', hy', rfl⟩ := hx'
  refine ⟨y - y', fun i => ?_, by rw [Matrix.mulVec_sub]; rfl⟩
  simpa [sub_eq_add_neg] using (Valued.v.map_add (y i) (-y' i)).trans (max_le (hy i) (by simpa using hy' i))

theorem torsionImage_add_mem {P : Matrix (Fin N) (Fin N) (Ew k w)} {x x' : TorsionPointQuotient k w N} (hx : x ∈ imS P) (hx' : x' ∈ imS P) :
    x + x' ∈ imS P := by
  obtain ⟨y, hy, rfl⟩ := hx
  obtain ⟨y', hy', rfl⟩ := hx'
  exact ⟨y + y', fun i => (Valued.v.map_add (y i) (y' i)).trans (max_le (hy i) (hy' i)),
    by rw [Matrix.mulVec_add]; rfl⟩

theorem hf_sub_mem {n : ℕ} {x x' : TorsionPointQuotient k w N} (hx : x ∈ TorsionFlagSubgroup k w N n) (hx' : x' ∈ TorsionFlagSubgroup k w N n) :
    x - x' ∈ TorsionFlagSubgroup k w N n := by
  obtain ⟨y, hy, rfl⟩ := hx
  obtain ⟨y', hy', rfl⟩ := hx'
  refine ⟨y - y', fun l => ⟨fun h => by simp [(hy l).1 h, (hy' l).1 h], ?_⟩, rfl⟩
  simpa [sub_eq_add_neg] using (Valued.v.map_add (y l) (-y' l)).trans (max_le (hy l).2 (by simpa using (hy' l).2))

theorem integralMatrix_diagonal₃ {f : Fin N → Ew k w} (hf : ∀ i, Valued.v (f i) ≤ 1) : IsIntegralLocalMatrix₂ (Matrix.diagonal f) := by
  intro i j
  rw [Matrix.diagonal_apply]
  split_ifs with h
  · exact hf i
  · simp

end TorsionFlagValuationIntegrality
end IwahoriModel.IwahoriLevelModel₂
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂
open UnitarySimilitudeShimura
namespace TorsionFlagValuationIntegrality
variable {k : Fld} [NumberField k] {w : Pl k} {N : ℕ}

def dgM (n : ℕ) (c : Ew k w) : Matrix (Fin N) (Fin N) (Ew k w) :=
  Matrix.diagonal fun i : Fin N => if i.val < n then 1 else c

theorem uniformiserDiagonal_mul {n : ℕ} {ϖ : Ew k w} (h : ϖ ≠ 0) : dgM (N := N) n ϖ * dgM n ϖ⁻¹ = 1 := by
  rw [dgM, dgM, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; ext i; split_ifs <;> simp [h]

theorem integralMatrix_mul_completion {A B : Matrix (Fin N) (Fin N) (Ew k w)} (hA : IsIntegralLocalMatrix₂ A) (hB : IsIntegralLocalMatrix₂ B) : IsIntegralLocalMatrix₂ (A * B) := by
  intro i j
  rw [Matrix.mul_apply]
  exact Valuation.map_sum_le _ fun l _ => by rw [map_mul]; exact mul_le_one' (hA i l) (hB l j)

theorem v_inv {c : Ew k w} (h : Valued.v c = WithZero.exp (-1 : ℤ)) : Valued.v c⁻¹ = WithZero.exp (1 : ℤ) := by
  rw [map_inv₀, h, ← WithZero.exp_neg, neg_neg]

theorem ne_zero_of_v {c : Ew k w} (h : Valued.v c = WithZero.exp (-1 : ℤ)) : c ≠ 0 :=
  (Valued.v.ne_zero_iff).1 (by rw [h]; exact WithZero.exp_ne_zero)

theorem exp_cancel (a : WithZero (Multiplicative ℤ)) :
    WithZero.exp (-1 : ℤ) * (WithZero.exp (1 : ℤ) * a) = a := by
  rw [← mul_assoc, ← WithZero.exp_add]; simp

theorem exp_cancel' (a : WithZero (Multiplicative ℤ)) :
    WithZero.exp (1 : ℤ) * (WithZero.exp (-1 : ℤ) * a) = a := by
  rw [← mul_assoc, ← WithZero.exp_add]; simp

theorem one_le_exp1 : (1 : WithZero (Multiplicative ℤ)) ≤ WithZero.exp (1 : ℤ) := by
  rw [← WithZero.exp_zero]; exact WithZero.exp_le_exp.2 (by norm_num)

theorem torsionImage_eq_torsionFlagSubgroup {A Bm : GL (Fin N) (Ew k w)} (hA : A ∈ EichlerShimuraIwahori.V.IwahoriSet w N) (hB : Bm ∈ EichlerShimuraIwahori.V.IwahoriSet w N) {n : ℕ}
    {ϖ u : Ew k w} (hϖ : Valued.v ϖ = WithZero.exp (-1 : ℤ)) (hu : Valued.v u = WithZero.exp (-1 : ℤ)) :
    imS (u⁻¹ • ((Bm⁻¹ : GL (Fin N) (Ew k w)).val * dgM n ϖ * (A⁻¹ : GL (Fin N) (Ew k w)).val)) = TorsionFlagSubgroup k w N n := by
  have hϖ0 := ne_zero_of_v hϖ
  have hu0 := ne_zero_of_v hu
  have vi := v_inv hu
  have vϖi := v_inv hϖ
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    have e : (u⁻¹ • ((Bm⁻¹ : GL (Fin N) (Ew k w)).val * dgM n ϖ * (A⁻¹ : GL (Fin N) (Ew k w)).val)) *ᵥ y =
        (Bm⁻¹ : GL (Fin N) (Ew k w)).val *ᵥ (dgM n ϖ *ᵥ (u⁻¹ • ((A⁻¹ : GL (Fin N) (Ew k w)).val *ᵥ y))) := by
      simp only [Matrix.mulVec_smul, Matrix.smul_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have h1 := isIntegralVector_mulVec hA.1.2 hy
    have hw : LpV n (dgM n ϖ *ᵥ (u⁻¹ • ((A⁻¹ : GL (Fin N) (Ew k w)).val *ᵥ y))) := by
      refine ⟨fun m => ?_, fun m hm => ?_⟩ <;>
        rw [dgM, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, map_mul, map_mul, vi]
      · split_ifs
        · rw [map_one, one_mul]
          exact (mul_le_mul' le_rfl (h1 m)).trans (le_of_eq (mul_one _))
        · rw [hϖ, exp_cancel]; exact (h1 m).trans one_le_exp1
      · rw [if_neg (by omega), hϖ, exp_cancel]; exact h1 m
    have hz := lp_mulVec hB.1.2 (iwahori_inv_lower_lt_one hB) hw
    refine ⟨fun l => if l.val < n then ((Bm⁻¹ : GL (Fin N) (Ew k w)).val *ᵥ
      (dgM n ϖ *ᵥ (u⁻¹ • ((A⁻¹ : GL (Fin N) (Ew k w)).val *ᵥ y)))) l else 0,
      fun l => ⟨fun h => by simp only [if_neg (show ¬ l.val < n by omega)], ?_⟩, ?_⟩
    · dsimp only
      split_ifs
      · exact hz.1 l
      · simp
    · rw [e]
      refine QuotientAddGroup.eq_iff_sub_mem.2 ?_
      show IsIntegralVector₆ _
      intro l
      simp only [Pi.sub_apply]
      split_ifs with h
      · simp
      · simpa using hz.2 l (by omega)
  · rintro ⟨h, hh, rfl⟩
    have hl : LpV n h := ⟨fun m => (hh m).2, fun m hm => by rw [(hh m).1 hm]; simp⟩
    have h2 := lp_mulVec hB.1.1 hB.2 hl
    refine ⟨(u • (A.val * dgM n ϖ⁻¹ * Bm.val)) *ᵥ h, ?_, ?_⟩
    · have e : (u • (A.val * dgM n ϖ⁻¹ * Bm.val)) *ᵥ h = A.val *ᵥ (dgM n ϖ⁻¹ *ᵥ (u • (Bm.val *ᵥ h))) := by
        simp only [Matrix.mulVec_smul, Matrix.smul_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [e]
      refine isIntegralVector_mulVec hA.1.1 fun m => ?_
      rw [dgM, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, map_mul, map_mul, hu]
      split_ifs with hm
      · rw [map_one, one_mul]; exact mul_le_one_of le_rfl (h2.1 m)
      · rw [vϖi, exp_cancel']; exact h2.2 m (by omega)
    · have PQ : (u⁻¹ • ((Bm⁻¹ : GL (Fin N) (Ew k w)).val * dgM n ϖ * (A⁻¹ : GL (Fin N) (Ew k w)).val)) *
          (u • (A.val * dgM n ϖ⁻¹ * Bm.val)) = 1 := by
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hu0, one_smul]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (A⁻¹ : GL (Fin N) (Ew k w)).val A.val, Units.inv_mul, Matrix.one_mul,
          ← Matrix.mul_assoc (dgM n ϖ), uniformiserDiagonal_mul hϖ0, Matrix.one_mul, Units.inv_mul]
      rw [Matrix.mulVec_mulVec, PQ, Matrix.one_mulVec]

theorem eq_zero_of_mem_torsionImage_flag {A Bm : GL (Fin N) (Ew k w)} (hA : A ∈ EichlerShimuraIwahori.V.IwahoriSet w N) (hB : Bm ∈ EichlerShimuraIwahori.V.IwahoriSet w N) {n : ℕ}
    {ϖ : Ew k w} {x : TorsionPointQuotient k w N} (hx : x ∈ imS (A.val * dgM n ϖ⁻¹ * Bm.val)) (hh : x ∈ TorsionFlagSubgroup k w N n) : x = 0 := by
  obtain ⟨y, hy, rfl⟩ := hx
  obtain ⟨h, hhp, eh⟩ := hh
  have hl : LpV n h := ⟨fun m => (hhp m).2, fun m hm => by rw [(hhp m).1 hm]; simp⟩
  have hq := isIntegralVector_mulVec hB.1.1 hy
  have hr : IsIntegralVector₆ ((A⁻¹ : GL (Fin N) (Ew k w)).val *ᵥ ((A.val * dgM n ϖ⁻¹ * Bm.val) *ᵥ y - h)) :=
    isIntegralVector_mulVec hA.1.2 (QuotientAddGroup.eq_iff_sub_mem.1 eh)
  have e : (A⁻¹ : GL (Fin N) (Ew k w)).val *ᵥ ((A.val * dgM n ϖ⁻¹ * Bm.val) *ᵥ y - h) =
      dgM n ϖ⁻¹ *ᵥ (Bm.val *ᵥ y) - (A⁻¹ : GL (Fin N) (Ew k w)).val *ᵥ h := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.inv_mul,
      Matrix.one_mul, Matrix.mulVec_mulVec]
  have ha := lp_mulVec hA.1.2 (iwahori_inv_lower_lt_one hA) hl
  have hd : IsIntegralVector₆ (dgM n ϖ⁻¹ *ᵥ (Bm.val *ᵥ y)) := by
    intro m
    by_cases hm : m.val < n
    · rw [dgM, Matrix.mulVec_diagonal, if_pos hm, one_mul]; exact hq m
    · have h3 := hr m
      rw [e] at h3
      have e2 : (dgM n ϖ⁻¹ *ᵥ (Bm.val *ᵥ y)) m = (dgM n ϖ⁻¹ *ᵥ (Bm.val *ᵥ y) -
          (A⁻¹ : GL (Fin N) (Ew k w)).val *ᵥ h) m + ((A⁻¹ : GL (Fin N) (Ew k w)).val *ᵥ h) m := by simp
      rw [e2]
      exact (Valued.v.map_add _ _).trans (max_le h3 (ha.2 m (by omega)))
  have e3 : (A.val * dgM n ϖ⁻¹ * Bm.val) *ᵥ y = A.val *ᵥ (dgM n ϖ⁻¹ *ᵥ (Bm.val *ᵥ y)) := by
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [e3]
  exact (QuotientAddGroup.eq_zero_iff _).2 (isIntegralVector_mulVec hA.1.1 hd)

end TorsionFlagValuationIntegrality
end IwahoriModel.IwahoriLevelModel₂
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain IsLocalRing
open IwahoriModel (Rank)
noncomputable section
namespace IwahoriModel.PointLiftGluing
open UnitarySimilitudeShimura
variable [Rank]

theorem exists_over {k : Fld} [NumberField k] (w : Pl k) : Nonempty (Over k w) := by
  haveI : w.asIdeal.IsMaximal := w.isMaximal
  haveI : Algebra.IsIntegral (𝓞 k) Zb := ⟨fun x => (Algebra.IsIntegral.isIntegral (R := ℤ) x).tower_top⟩
  obtain ⟨Q, hQ, hc⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := Zb) w.asIdeal (by
    intro x hx
    have h0 : algebraMap (𝓞 k) Zb x = 0 := hx
    have : x = 0 := FaithfulSMul.algebraMap_injective (𝓞 k) Zb (h0.trans (map_zero _).symm)
    rw [this]; exact w.asIdeal.zero_mem)
  exact ⟨⟨Q, hQ, hc.symm⟩⟩

theorem lift_pt (hsl : UnitaryShimuraModels.SpecialPointIsReduction) {k : Fld} [NumberField k] (w : Pl k) (A' : Type) [CommRing A'] [Algebra (LocalizedIntegers w) A']
    [Algebra.FiniteType (LocalizedIntegers w) A'] (htf : ∀ a : LocalizedIntegers w, a ≠ 0 → algebraMap (LocalizedIntegers w) A' a ∈ nonZeroDivisors A')
    (𝔪 : Ideal A') [𝔪.IsMaximal] (a₀ : LocalizedIntegers w) (ha₀ : a₀ ≠ 0)
    (ha₂ : algebraMap (LocalizedIntegers w) A' a₀ ∈ 𝔪) :
    ∃ (v : Over k w) (φ : A' →+* ClosureValuationRing v.P), φ.comp (algebraMap (LocalizedIntegers w) A') = v.toO ∧
      ∀ x ∈ 𝔪, φ x ∈ maximalIdeal (ClosureValuationRing v.P) := by
  obtain ⟨v⟩ := exists_over w
  haveI := v.max
  haveI := UnitaryShimuraModels.GenericFibreUniqueness.localRing_dvr w
  let 𝒪 := UnitaryShimuraModels.GenericFibreUniqueness.opV v.P
  let e := UnitaryShimuraModels.GenericFibreUniqueness.opE v.P
  let ι : LocalizedIntegers w →+* 𝒪 := e.toRingHom.comp v.toO
  haveI : IsLocalHom v.toO := by unfold Over.toO; infer_instance
  haveI : IsLocalHom ι := by
    refine ⟨fun a ha => ?_⟩
    have : IsUnit (v.toO a) := by simpa [ι] using ha.map e.symm.toRingHom
    exact IsLocalHom.map_nonunit _ this
  letI : Algebra (LocalizedIntegers w) Qb := (LocalizedIntegers.toQ w).toAlgebra
  have hι : 𝒪.subtype.comp ι = algebraMap (LocalizedIntegers w) Qb := by
    ext x; exact RingHom.congr_fun (UnitaryShimuraModels.GenericFibreUniqueness.toQ_comp_toO₂ v) x
  letI := UnitaryShimuraModels.GenericFibreUniqueness.localRingAlgebra w
  haveI := UnitaryShimuraModels.GenericFibreUniqueness.localRing_frac w
  haveI : IsScalarTower (LocalizedIntegers w) k Qb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : FaithfulSMul (LocalizedIntegers w) Qb := (faithfulSMul_iff_algebraMap_injective _ _).2
    ((algebraMap k Qb).injective.comp (UnitaryShimuraModels.GenericFibreUniqueness.toK_injective₃ w))
  haveI : Algebra.IsAlgebraic k Qb := Algebra.IsAlgebraic.tower_top (K := ℚ) k
  haveI : Algebra.IsAlgebraic (LocalizedIntegers w) Qb :=
    ⟨fun x => (IsFractionRing.isAlgebraic_iff (LocalizedIntegers w) k Qb).2 (Algebra.IsAlgebraic.isAlgebraic x)⟩
  haveI : IsAlgClosed (ResidueField 𝒪) := IsAlgClosed.of_ringEquiv _ _ (ResidueField.mapEquiv e)
  have hc : maximalIdeal (LocalizedIntegers w) ≤ 𝔪.comap (algebraMap (LocalizedIntegers w) A') := by
    have hp : (𝔪.comap (algebraMap (LocalizedIntegers w) A')).IsPrime := Ideal.comap_isPrime _ _
    have hne : 𝔪.comap (algebraMap (LocalizedIntegers w) A') ≠ ⊥ := fun h => ha₀ (by
      have : a₀ ∈ 𝔪.comap (algebraMap (LocalizedIntegers w) A') := ha₂
      rw [h] at this; exact this)
    exact (IsLocalRing.eq_maximalIdeal (hp.isMaximal hne)).ge
  let K0 := ResidueField (LocalizedIntegers w)
  let κ := A' ⧸ 𝔪
  letI : Field κ := Ideal.Quotient.field 𝔪
  let i0 : K0 →+* κ := Ideal.Quotient.lift _ ((Ideal.Quotient.mk 𝔪).comp (algebraMap (LocalizedIntegers w) A')) (fun a ha =>
    Ideal.Quotient.eq_zero_iff_mem.2 (hc ha))
  letI : Algebra K0 κ := i0.toAlgebra
  haveI : IsScalarTower (LocalizedIntegers w) K0 κ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.FiniteType (LocalizedIntegers w) κ := 
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ (LocalizedIntegers w) 𝔪) Ideal.Quotient.mk_surjective
  haveI : Algebra.FiniteType K0 κ := Algebra.FiniteType.of_restrictScalars_finiteType (LocalizedIntegers w) K0 κ
  haveI : Module.Finite K0 κ := finite_of_finite_type_of_isJacobsonRing K0 κ
  letI : Algebra K0 (ResidueField 𝒪) := (ResidueField.map ι).toAlgebra
  let σ : κ →ₐ[K0] ResidueField 𝒪 := IsAlgClosed.lift
  let χ : A' →+* ResidueField 𝒪 := σ.toRingHom.comp (Ideal.Quotient.mk 𝔪)
  have hχ : χ.comp (algebraMap (LocalizedIntegers w) A') = (residue 𝒪).comp ι := by
    ext a
    show σ (algebraMap K0 κ (residue (LocalizedIntegers w) a)) = _
    rw [σ.commutes]; exact ResidueField.map_residue ι a
  have hχm : ∀ x ∈ 𝔪, χ x = 0 := fun x hx => by
    show σ (Ideal.Quotient.mk 𝔪 x) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.2 hx, map_zero]
  haveI : LocallyOfFiniteType (spectrumMap₂ (algebraMap (LocalizedIntegers w) A')) :=
    HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType).mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  obtain ⟨𝔮, h𝔮, h𝔮m⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal A')) (J := 𝔪) bot_le
  have hq : 𝔮.IsPrime := h𝔮.1.1
  have hz : spectrumMap₂ χ ≫ spectrumMap₂ (algebraMap (LocalizedIntegers w) A') = spectrumMap₂ ((residue 𝒪).comp ι) := by
    rw [← hχ, spectrumMap₂, spectrumMap₂, spectrumMap₂, ← Spec.map_comp]; rfl
  have hs1 : (⟨𝔮, hq⟩ : PrimeSpectrum A') ⤳ (spectrumMap₂ χ).base (closedPoint (ResidueField 𝒪)) := by
    change (⟨𝔮, hq⟩ : PrimeSpectrum A') ⤳ PrimeSpectrum.comap χ (closedPoint (ResidueField 𝒪))
    rw [← PrimeSpectrum.le_iff_specializes]
    intro x hx
    show χ x ∈ maximalIdeal (ResidueField 𝒪)
    rw [hχm x (h𝔮m hx)]; exact zero_mem _
  have hs2 : ((spectrumMap₂ (algebraMap (LocalizedIntegers w) A')).base (⟨𝔮, hq⟩ : PrimeSpectrum A')).asIdeal = ⊥ := by
    change Ideal.comap (algebraMap (LocalizedIntegers w) A') 𝔮 = ⊥
    refine (Submodule.eq_bot_iff _).2 fun a ha => by_contra fun hne =>
      Set.disjoint_left.1 (Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes h𝔮) ha (htf a hne)
  obtain ⟨y, hy1, hy2⟩ := hsl (LocalizedIntegers w) Qb 𝒪 ι hι (Sp A') (spectrumMap₂ (algebraMap (LocalizedIntegers w) A')) (spectrumMap₂ χ) hz
    ⟨(⟨𝔮, hq⟩ : PrimeSpectrum A'), hs1, hs2⟩
  · let ψ := Spec.preimage y
    have hyψ : Spec.map ψ = y := Spec.map_preimage y
    refine ⟨v, e.symm.toRingHom.comp ψ.hom, ?_, ?_⟩
    · have h1 : CommRingCat.ofHom (algebraMap (LocalizedIntegers w) A') ≫ ψ = CommRingCat.ofHom ι := by
        apply Spec.map_injective; rw [Spec.map_comp, hyψ]; exact hy1
      ext a
      have := congrArg (fun g => g.hom a) h1
      simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply] at this
      simp [this, ι]
    · intro x hx
      have h2 : ψ ≫ CommRingCat.ofHom (residue 𝒪) = CommRingCat.ofHom χ := by
        apply Spec.map_injective; rw [Spec.map_comp, hyψ]; exact hy2
      have h3 : residue 𝒪 (ψ.hom x) = 0 := by
        have := congrArg (fun g => g.hom x) h2
        simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply] at this
        rw [this]; exact hχm x hx
      rw [residue_eq_zero_iff] at h3
      exact (mem_maximalIdeal _).2 fun hu => (mem_maximalIdeal _).1 h3 (by simpa using hu.map e.toRingHom)

end IwahoriModel.PointLiftGluing
end
end

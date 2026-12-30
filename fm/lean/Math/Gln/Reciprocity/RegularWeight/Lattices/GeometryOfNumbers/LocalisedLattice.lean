import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryCusps.UniformisedVarieties
import Gln.Reciprocity.RegularWeight.Analysis.HermitianMatrices.MatrixInequalities
import Gln.Functoriality.SmallRank.ModuliSpaces.BailyBorel.UniformisedVarieties
section
set_option linter.unusedSectionVars false
open NumberField Matrix nonZeroDivisors
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
namespace LocalisedAdaptedBasis
variable (F : Type) [Field F] [NumberField F]
def intPrimeIdeal (t : ℕ) : Ideal ℤ := Ideal.span {(t : ℤ)}
instance intPrimeIdeal_prime (t : ℕ) [ht : Fact t.Prime] : (intPrimeIdeal t).IsPrime :=
  (Ideal.span_singleton_prime (by exact_mod_cast ht.out.ne_zero)).2 (Nat.prime_iff_prime_int.1 ht.out)
def coprimeSubmonoid (t : ℕ) [Fact t.Prime] : Submonoid (𝓞 F) := Algebra.algebraMapSubmonoid (𝓞 F) (intPrimeIdeal t).primeCompl
theorem coprimeSubmonoid_le_nonZeroDivisors (t : ℕ) [Fact t.Prime] : coprimeSubmonoid F t ≤ (𝓞 F)⁰ := by
  rintro x ⟨z, hz, rfl⟩
  refine mem_nonZeroDivisors_of_ne_zero ?_
  have hz0 : z ≠ 0 := fun h => hz (h ▸ (intPrimeIdeal t).zero_mem)
  simpa using hz0
def coprimeDenominatorRing (t : ℕ) [Fact t.Prime] : Subalgebra (𝓞 F) F := Localization.subalgebra.ofField F (coprimeSubmonoid F t) (coprimeSubmonoid_le_nonZeroDivisors F t)
instance ringT_pid (t : ℕ) [ht : Fact t.Prime] : IsPrincipalIdealRing (coprimeDenominatorRing F t) := by
  have h0 : intPrimeIdeal t ≠ ⊥ := by
    simp [intPrimeIdeal, ht.out.ne_zero]
  have : IsLocalization (Algebra.algebraMapSubmonoid (𝓞 F) (intPrimeIdeal t).primeCompl) (coprimeDenominatorRing F t) :=
    Localization.subalgebra.isLocalization_ofField F (coprimeSubmonoid F t) (coprimeSubmonoid_le_nonZeroDivisors F t)
  have : IsLocalization (coprimeSubmonoid F t) (coprimeDenominatorRing F t) := Localization.subalgebra.isLocalization_ofField F (coprimeSubmonoid F t) (coprimeSubmonoid_le_nonZeroDivisors F t)
  have : IsDedekindDomain (coprimeDenominatorRing F t) := IsLocalization.isDedekindDomain (𝓞 F) (coprimeSubmonoid_le_nonZeroDivisors F t) (coprimeDenominatorRing F t)
  exact IsDedekindDomain.isPrincipalIdealRing_localization_over_prime (R := ℤ) (S := 𝓞 F) (Sₚ := coprimeDenominatorRing F t) (intPrimeIdeal t) h0
theorem mem_coprimeDenominatorRing {t : ℕ} [ht : Fact t.Prime] {x : F} :
    x ∈ coprimeDenominatorRing F t ↔ ∃ (s : ℕ) (a : 𝓞 F), s.Coprime t ∧ (s : F) * x = algebraMap (𝓞 F) F a := by
  constructor
  · rintro ⟨a, s, ⟨z, hz, rfl⟩, rfl⟩
    have hz0 : z ≠ 0 := fun h => hz (h ▸ (intPrimeIdeal t).zero_mem)
    have hc : z.natAbs.Coprime t := by
      have : ¬ (t : ℤ) ∣ z := fun h => hz (Ideal.mem_span_singleton.2 h)
      have h2 : ¬ t ∣ z.natAbs := fun h => this (Int.natCast_dvd.2 h)
      exact ((Nat.Prime.coprime_iff_not_dvd ht.out).2 h2).symm
    have hzF : (z : F) ≠ 0 := by exact_mod_cast hz0
    have hz2 : algebraMap (𝓞 F) F (algebraMap ℤ (𝓞 F) z) = (z : F) := by simp
    rcases Int.natAbs_eq z with h | h
    · refine ⟨z.natAbs, a, hc, ?_⟩
      have : ((z.natAbs : ℕ) : F) = (z : F) := by
        conv_rhs => rw [h]
        simp
      rw [this, hz2]
      field_simp
    · refine ⟨z.natAbs, -a, hc, ?_⟩
      have : ((z.natAbs : ℕ) : F) = -(z : F) := by
        conv_rhs => rw [h]
        simp
      rw [this, hz2, map_neg]
      field_simp
  · rintro ⟨s, a, hc, h⟩
    have hs0 : s ≠ 0 := by
      rintro rfl
      exact ht.out.one_lt.ne' (by simpa using hc)
    have hsF : (s : F) ≠ 0 := by exact_mod_cast hs0
    refine ⟨a, algebraMap ℤ (𝓞 F) s, ⟨s, ?_, rfl⟩, ?_⟩
    · intro hm
      have h2 : (t : ℤ) ∣ s := Ideal.mem_span_singleton.1 hm
      have h3 : t ∣ s := by exact_mod_cast h2
      exact (Nat.Prime.coprime_iff_not_dvd ht.out).1 hc.symm h3
    · have hz2 : algebraMap (𝓞 F) F (algebraMap ℤ (𝓞 F) s) = (s : F) := by simp
      rw [hz2, ← h]
      field_simp
variable {F}
theorem algebraMap_mem_coprimeDenominatorRing {t : ℕ} [Fact t.Prime] (a : 𝓞 F) : algebraMap (𝓞 F) F a ∈ coprimeDenominatorRing F t :=
  (mem_coprimeDenominatorRing F).2 ⟨1, a, Nat.coprime_one_left t, by simp⟩
theorem inv_mem_coprimeDenominatorRing {t : ℕ} [Fact t.Prime] {s : ℕ} (h : s.Coprime t) : ((s : F))⁻¹ ∈ coprimeDenominatorRing F t := by
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact (Fact.out : t.Prime).one_lt.ne' (by simpa using h)
  have hsF : (s : F) ≠ 0 := by exact_mod_cast hs0
  exact (mem_coprimeDenominatorRing F).2 ⟨s, 1, h, by simp [hsF]⟩
def localisedLattice (t : ℕ) [Fact t.Prime] (Λ : Submodule (𝓞 F) (BlockIndex₅ → F)) : Submodule (coprimeDenominatorRing F t) (BlockIndex₅ → F) where
  carrier := {v | ∃ s : ℕ, s.Coprime t ∧ s • v ∈ Λ}
  zero_mem' := ⟨1, Nat.coprime_one_left t, by simp⟩
  add_mem' := by
    rintro v v' ⟨s, hs, h⟩ ⟨s', hs', h'⟩
    refine ⟨s * s', Nat.Coprime.mul_left hs hs', ?_⟩
    have : (s * s') • (v + v') = s' • s • v + s • s' • v' := by
      rw [smul_add, mul_smul, mul_comm s s', mul_smul, smul_comm s' s v']
      simp only [smul_smul, mul_comm]
    rw [this]
    exact Λ.add_mem (Submodule.smul_of_tower_mem Λ s' h) (Submodule.smul_of_tower_mem Λ s h')
  smul_mem' := by
    rintro ⟨r, hr⟩ v ⟨s, hs, h⟩
    obtain ⟨s', a, hs', ha⟩ := (mem_coprimeDenominatorRing F).1 hr
    refine ⟨s' * s, Nat.Coprime.mul_left hs' hs, ?_⟩
    have : (s' * s) • ((⟨r, hr⟩ : coprimeDenominatorRing F t) • v) = a • (s • v) := by
      ext i
      have h1 : (a • (s • v)) i = algebraMap (𝓞 F) F a * ((s : F) * v i) := by
        simp [Algebra.smul_def]
      have h2 : ((s' * s) • ((⟨r, hr⟩ : coprimeDenominatorRing F t) • v)) i = ((s' : F) * r) * ((s : F) * v i) := by
        simp [Subalgebra.smul_def, nsmul_eq_mul]
        ring
      rw [h1, h2, ha]
    rw [this]
    exact Λ.smul_mem a h
theorem mem_localisedLattice {t : ℕ} [Fact t.Prime] {Λ : Submodule (𝓞 F) (BlockIndex₅ → F)} {v : BlockIndex₅ → F} :
    v ∈ localisedLattice t Λ ↔ ∃ s : ℕ, s.Coprime t ∧ s • v ∈ Λ := Iff.rfl
theorem mem_localisedLattice_of_mem {t : ℕ} [Fact t.Prime] {Λ : Submodule (𝓞 F) (BlockIndex₅ → F)} {v : BlockIndex₅ → F} (h : v ∈ Λ) :
    v ∈ localisedLattice t Λ := ⟨1, Nat.coprime_one_left t, by simpa using h⟩
theorem localisedLattice_finite {t : ℕ} [Fact t.Prime] {Λ : Submodule (𝓞 F) (BlockIndex₅ → F)} (hfg : Λ.FG) :
    Module.Finite (coprimeDenominatorRing F t) (localisedLattice t Λ) := by
  obtain ⟨G, hG⟩ := hfg
  rw [Module.Finite.iff_fg]
  refine ⟨G, le_antisymm ?_ ?_⟩
  · refine Submodule.span_le.2 fun x hx => mem_localisedLattice_of_mem ?_
    rw [← hG]
    exact Submodule.subset_span hx
  · rintro v ⟨s, hs, h⟩
    rw [← hG] at h
    have h1 := Submodule.span_le_restrictScalars (𝓞 F) (coprimeDenominatorRing F t) (G : Set (BlockIndex₅ → F)) h
    have hs0 : (s : F) ≠ 0 := by
      have : s ≠ 0 := by
        rintro rfl
        exact (Fact.out : t.Prime).one_lt.ne' (by simpa using hs)
      exact_mod_cast this
    have h2 : v = (⟨(s : F)⁻¹, inv_mem_coprimeDenominatorRing hs⟩ : coprimeDenominatorRing F t) • (s • v) := by
      ext i
      simp [Subalgebra.smul_def, nsmul_eq_mul, hs0]
    rw [h2]
    exact Submodule.smul_mem _ _ h1
section conj
variable [IsCMField F]
theorem conjF_involutive (x : F) : cmConjugation F (cmConjugation F x) = x := IsCMField.complexConj_apply_apply F x
theorem conj_int_mem {t : ℕ} [Fact t.Prime] (a : 𝓞 F) : cmConjugation F (algebraMap (𝓞 F) F a) ∈ coprimeDenominatorRing F t := by
  have h : IsIntegral ℤ (cmConjugation F (algebraMap (𝓞 F) F a)) :=
    (RingOfIntegers.isIntegral_coe a).map (cmConjugation F).toIntAlgHom
  obtain ⟨b, hb⟩ := (IsIntegralClosure.isIntegral_iff (A := 𝓞 F)).1 h
  rw [← hb]
  exact algebraMap_mem_coprimeDenominatorRing b
theorem conj_mem_coprimeDenominatorRing {t : ℕ} [Fact t.Prime] {x : F} (hx : x ∈ coprimeDenominatorRing F t) : cmConjugation F x ∈ coprimeDenominatorRing F t := by
  obtain ⟨s, a, hs, ha⟩ := (mem_coprimeDenominatorRing F).1 hx
  have hs0 : (s : F) ≠ 0 := by
    have : s ≠ 0 := by
      rintro rfl
      exact (Fact.out : t.Prime).one_lt.ne' (by simpa using hs)
    exact_mod_cast this
  have h1 : cmConjugation F x = ((s : F))⁻¹ * cmConjugation F (algebraMap (𝓞 F) F a) := by
    rw [← ha, map_mul, map_natCast]
    field_simp
  rw [h1]
  exact mul_mem (inv_mem_coprimeDenominatorRing hs) (conj_int_mem a)
end conj
end LocalisedAdaptedBasis
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix nonZeroDivisors
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
namespace LocalisedAdaptedBasis
variable {F : Type} [Field F] [NumberField F]
theorem exists_basis {t ρ : ℕ} [Fact t.Prime] (P : Submodule (coprimeDenominatorRing F t) (Fin ρ → F))
    [Module.Finite (coprimeDenominatorRing F t) P] (hsp : Submodule.span F (P : Set (Fin ρ → F)) = ⊤) :
    ∃ β : Module.Basis (Fin ρ) F (Fin ρ → F), (∀ j, β j ∈ P) ∧ ∀ p ∈ P, ∀ j, β.repr p j ∈ coprimeDenominatorRing F t := by
  have : Module.Free (coprimeDenominatorRing F t) P := Module.free_of_finite_type_torsion_free'
  let β := Module.Free.chooseBasis (coprimeDenominatorRing F t) P
  let b' : Module.Free.ChooseBasisIndex (coprimeDenominatorRing F t) P → (Fin ρ → F) := fun i => (β i : Fin ρ → F)
  have li : LinearIndependent (coprimeDenominatorRing F t) b' := β.linearIndependent.map' P.subtype (Submodule.ker_subtype P)
  have liF : LinearIndependent F b' := (LinearIndependent.iff_fractionRing (coprimeDenominatorRing F t) F).1 li
  have hrep : ∀ p : P, (p : Fin ρ → F) = ∑ i, ((β.repr p i : coprimeDenominatorRing F t) : F) • b' i := by
    intro p
    have h := congrArg (fun q : P => (q : Fin ρ → F)) (β.sum_repr p)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h
    exact h.symm
  have top : ⊤ ≤ Submodule.span F (Set.range b') := by
    rw [← hsp]
    refine Submodule.span_le.2 fun p hp => ?_
    rw [show p = ((⟨p, hp⟩ : P) : Fin ρ → F) from rfl, hrep ⟨p, hp⟩]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let βF := Module.Basis.mk liF top
  have hc : Fintype.card (Module.Free.ChooseBasisIndex (coprimeDenominatorRing F t) P) = ρ := by
    have := Module.finrank_eq_card_basis βF
    simpa using this.symm
  let e := Fintype.equivFinOfCardEq hc
  refine ⟨βF.reindex e, fun j => ?_, fun p hp j => ?_⟩
  · simp only [Module.Basis.reindex_apply, βF, Module.Basis.mk_apply]
    exact (β _).2
  · have key : ∀ (q : Fin ρ → F) (r : _ → F), q = ∑ i, r i • βF i → ⇑(βF.repr q) = r := by
      rintro q r rfl
      exact βF.repr_sum_self r
    have h2 := hrep ⟨p, hp⟩
    have h3 : ∀ i, b' i = βF i := fun i => by simp [βF, Module.Basis.mk_apply]
    simp only [h3] at h2
    rw [Module.Basis.repr_reindex_apply, key p _ h2]
    exact (β.repr ⟨p, hp⟩ _).2
section herm
variable [IsCMField F]
theorem hermitianForm_eq_sum (a b : BlockIndex₅ → F) : hermitianProduct a b = ∑ i, (cmConjugation F (a (Sum.inl i)) * b (Sum.inr i) +
    cmConjugation F (a (Sum.inr i)) * b (Sum.inl i)) := by
  simp [hermitianProduct, Sfm, dotProduct, mulVec, Fintype.sum_sum_type, Matrix.one_apply, Finset.sum_add_distrib]
theorem hermitianForm_add_right (a b d : BlockIndex₅ → F) : hermitianProduct a (b + d) = hermitianProduct a b + hermitianProduct a d := by
  simp only [hermitianForm_eq_sum, ← Finset.sum_add_distrib, Pi.add_apply]
  exact Finset.sum_congr rfl fun i _ => by ring
theorem hermitianForm_smul_right (x : F) (a b : BlockIndex₅ → F) : hermitianProduct a (x • b) = x * hermitianProduct a b := by
  simp only [hermitianForm_eq_sum, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => by ring
theorem hermitianForm_add_left₄ (a b d : BlockIndex₅ → F) : hermitianProduct (a + b) d = hermitianProduct a d + hermitianProduct b d := by
  simp only [hermitianForm_eq_sum, ← Finset.sum_add_distrib, Pi.add_apply, map_add]
  exact Finset.sum_congr rfl fun i _ => by ring
theorem hermitianProduct_smul_left (x : F) (a b : BlockIndex₅ → F) : hermitianProduct (x • a) b = cmConjugation F x * hermitianProduct a b := by
  simp only [hermitianForm_eq_sum, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, map_mul]
  exact Finset.sum_congr rfl fun i _ => by ring
theorem conj_hermitianProduct (a b : BlockIndex₅ → F) : cmConjugation F (hermitianProduct a b) = hermitianProduct b a := by
  simp only [hermitianForm_eq_sum, map_sum, map_add, map_mul, conjF_involutive]
  exact Finset.sum_congr rfl fun i _ => by ring
def hermitianProductLinear (a : BlockIndex₅ → F) : (BlockIndex₅ → F) →ₗ[F] F where
  toFun := hermitianProduct a
  map_add' := hermitianForm_add_right a
  map_smul' := fun x b => by simp [hermitianForm_smul_right]
theorem hermitianProduct_sum_right {ι : Type} (S : Finset ι) (a : BlockIndex₅ → F) (f : ι → BlockIndex₅ → F) :
    hermitianProduct a (∑ i ∈ S, f i) = ∑ i ∈ S, hermitianProduct a (f i) := map_sum (hermitianProductLinear a) f S
theorem hermitianProduct_sum_left {ι : Type} (S : Finset ι) (a : BlockIndex₅ → F) (f : ι → BlockIndex₅ → F) :
    hermitianProduct (∑ i ∈ S, f i) a = ∑ i ∈ S, hermitianProduct (f i) a := by
  rw [← conj_hermitianProduct, hermitianProduct_sum_right, map_sum]
  exact Finset.sum_congr rfl fun i _ => conj_hermitianProduct _ _
theorem hermitianProduct_neg_right (a b : BlockIndex₅ → F) : hermitianProduct a (-b) = -hermitianProduct a b := map_neg (hermitianProductLinear a) b
theorem hermitianProduct_sub_right (a b d : BlockIndex₅ → F) : hermitianProduct a (b - d) = hermitianProduct a b - hermitianProduct a d := map_sub (hermitianProductLinear a) b d
theorem hermitianProduct_sub_left (a b d : BlockIndex₅ → F) : hermitianProduct (a - b) d = hermitianProduct a d - hermitianProduct b d := by
  rw [← conj_hermitianProduct, hermitianProduct_sub_right, map_sub, conj_hermitianProduct, conj_hermitianProduct]
end herm
end LocalisedAdaptedBasis
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
namespace LocalisedAdaptedBasis
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
theorem Sfm_mulVec (x : BlockIndex₅ → F) (k : BlockIndex₅) : (Sfm F *ᵥ x) k = x k.swap := by
  rcases k with i | i <;> simp [Sfm, mulVec, dotProduct, Fintype.sum_sum_type, Pi.single_apply, Matrix.one_apply]
theorem Sfm_sq : Sfm F * Sfm F = 1 := by
  simp [Sfm, fromBlocks_multiply]
theorem hermitianProduct_mulVec (M : Matrix BlockIndex₅ BlockIndex₅ F) (a b : BlockIndex₅ → F) :
    hermitianProduct (M *ᵥ a) (M *ᵥ b) = (fun i => cmConjugation F (a i)) ⬝ᵥ (((M.map (cmConjugation F))ᵀ * Sfm F * M) *ᵥ b) := by
  have h1 : (fun i => cmConjugation F ((M *ᵥ a) i)) = M.map (cmConjugation F) *ᵥ (fun i => cmConjugation F (a i)) := by
    ext i
    simp [mulVec, dotProduct, map_sum]
  rw [hermitianProduct, h1, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_mulVec b (Sfm F), ← mulVec_mulVec, dotProduct_comm,
    dotProduct_mulVec, dotProduct_comm, mulVec_transpose]
theorem hermitianProduct_unitary_mulVec {g : GL BlockIndex₅ F} (hg : IsUni g) (a b : BlockIndex₅ → F) :
    hermitianProduct (g.val *ᵥ a) (g.val *ᵥ b) = hermitianProduct a b := by
  rw [hermitianProduct_mulVec, show (g.val.map (cmConjugation F))ᵀ * Sfm F * g.val = Sfm F from hg, hermitianProduct]
def glColumn (g : GL BlockIndex₅ F) (k : BlockIndex₅) : BlockIndex₅ → F := g.val *ᵥ Pi.single k 1
theorem glColumn_apply (g : GL BlockIndex₅ F) (k i : BlockIndex₅) : glColumn g k i = g.val i k := by
  simp [glColumn]
theorem hermitianProduct_single (k l : BlockIndex₅) : hermitianProduct (Pi.single k (1 : F)) (Pi.single l 1) = Sfm F k l := by
  rw [hermitianProduct, show (fun i => cmConjugation F ((Pi.single k (1 : F) : BlockIndex₅ → F) i)) = Pi.single k 1 from ?_]
  · rw [single_one_dotProduct, Sfm_mulVec]
    rcases k with i | i <;> rcases l with j | j <;> simp [Sfm, Pi.single_apply, Matrix.one_apply, eq_comm]
  · ext i
    by_cases h : i = k
    · subst h; simp
    · simp [h]
theorem gram {g : GL BlockIndex₅ F} (hg : IsUni g) (k l : BlockIndex₅) : hermitianProduct (glColumn g k) (glColumn g l) = Sfm F k l := by
  rw [glColumn, glColumn, hermitianProduct_unitary_mulVec hg, hermitianProduct_single]
theorem of_gram (b : BlockIndex₅ → BlockIndex₅ → F) (hb : ∀ k l, hermitianProduct (b k) (b l) = Sfm F k l) :
    ∃ g : GL BlockIndex₅ F, IsUni g ∧ ∀ k, glColumn g k = b k := by
  let M : Matrix BlockIndex₅ BlockIndex₅ F := Matrix.of fun i k => b k i
  have hM : (M.map (cmConjugation F))ᵀ * Sfm F * M = Sfm F := by
    ext k l
    rw [← hb k l, Matrix.mul_assoc, Matrix.mul_apply, hermitianProduct]
    simp only [dotProduct, Matrix.transpose_apply, Matrix.map_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [M, Matrix.mul_apply, mulVec, dotProduct]
  have h1 : (Sfm F * (M.map (cmConjugation F))ᵀ * Sfm F) * M = 1 := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc _ (Sfm F) M, hM, Sfm_sq]
  refine ⟨⟨M, Sfm F * (M.map (cmConjugation F))ᵀ * Sfm F, mul_eq_one_comm.1 h1, h1⟩, hM, fun k => ?_⟩
  ext i
  rw [glColumn_apply]
  rfl
theorem inv_val {g : GL BlockIndex₅ F} (hg : IsUni g) : g⁻¹.val = Sfm F * (g.val.map (cmConjugation F))ᵀ * Sfm F := by
  have h1 : (Sfm F * (g.val.map (cmConjugation F))ᵀ * Sfm F) * g.val = 1 := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc _ (Sfm F) g.val,
      show (g.val.map (cmConjugation F))ᵀ * Sfm F * g.val = Sfm F from hg, Sfm_sq]
  exact Units.inv_eq_of_mul_eq_one_left h1
theorem inv_mulVec {g : GL BlockIndex₅ F} (hg : IsUni g) (v : BlockIndex₅ → F) (k : BlockIndex₅) :
    (g⁻¹.val *ᵥ v) k = hermitianProduct (glColumn g k.swap) v := by
  rw [inv_val hg, Matrix.mul_assoc, ← mulVec_mulVec, Sfm_mulVec, hermitianProduct, ← mulVec_mulVec]
  simp [mulVec, dotProduct, glColumn_apply]
end LocalisedAdaptedBasis
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
namespace UnitaryDualFamily
open LocalisedAdaptedBasis
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
theorem exists_dual {m : ℕ} (w : Fin m → BlockIndex₅ → F) (hw : LinearIndependent F w) (y : Fin m → F) :
    ∃ x, ∀ i, hermitianProduct (w i) x = y i := by
  let A : Matrix (Fin m) BlockIndex₅ F := Matrix.of fun i k => cmConjugation F (w i k.swap)
  have hA : ∀ x i, (A *ᵥ x) i = hermitianProduct (w i) x := by
    intro x i
    simp [A, hermitianForm_eq_sum, mulVec, dotProduct, Fintype.sum_sum_type, Finset.sum_add_distrib]
    exact add_comm _ _
  have hrow : LinearIndependent F A.row := by
    refine Fintype.linearIndependent_iff.2 fun g hg i => ?_
    have h0 : ∑ i, cmConjugation F (g i) • w i = 0 := by
      ext k
      have h1 := congrFun hg k.swap
      have h2 := congrArg (cmConjugation F) h1
      simpa [A, Matrix.row, Finset.sum_apply, map_sum, conjF_involutive] using h2
    have h3 := Fintype.linearIndependent_iff.1 hw _ h0 i
    simpa using h3
  have hr : A.rank = m := by simpa using hrow.rank_matrix
  have htop : LinearMap.range A.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [show Module.finrank F (LinearMap.range A.mulVecLin) = A.rank from rfl, hr]
    simp
  obtain ⟨x, hx⟩ : y ∈ LinearMap.range A.mulVecLin := htop ▸ Submodule.mem_top
  exact ⟨x, fun i => by rw [← hA, ← Matrix.mulVecLin_apply, hx]⟩
def hermitianOrthogonal (U : Submodule F (BlockIndex₅ → F)) : Submodule F (BlockIndex₅ → F) where
  carrier := {x | ∀ u ∈ U, hermitianProduct u x = 0}
  zero_mem' := fun u _ => by simpa using hermitianForm_smul_right (0 : F) u 0
  add_mem' := fun {a b} ha hb u hu => by rw [hermitianForm_add_right, ha u hu, hb u hu, add_zero]
  smul_mem' := fun c a ha u hu => by rw [hermitianForm_smul_right, ha u hu, mul_zero]
theorem mem_hermitianOrthogonal {U : Submodule F (BlockIndex₅ → F)} {x : BlockIndex₅ → F} : x ∈ hermitianOrthogonal U ↔ ∀ u ∈ U, hermitianProduct u x = 0 := Iff.rfl
theorem span_basis {ι : Type} (W : Submodule F (BlockIndex₅ → F)) (b : Module.Basis ι F W) :
    Submodule.span F (Set.range fun i => (b i : BlockIndex₅ → F)) = W := by
  have h := congrArg (Submodule.map W.subtype) b.span_eq
  rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp] at h
  exact h
theorem linearIndependent_coe_basis₂ {ι : Type} (W : Submodule F (BlockIndex₅ → F)) (b : Module.Basis ι F W) :
    LinearIndependent F fun i => (b i : BlockIndex₅ → F) :=
  b.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
theorem finrank_orth (U : Submodule F (BlockIndex₅ → F)) :
    Module.finrank F U + Module.finrank F (hermitianOrthogonal U) = 2 * IwahoriModel.Rank.r := by
  let b := Module.finBasis F U
  let φ : (BlockIndex₅ → F) →ₗ[F] (Fin (Module.finrank F U) → F) := LinearMap.pi fun i => hermitianProductLinear (b i : BlockIndex₅ → F)
  have hs : Function.Surjective φ := fun y => by
    obtain ⟨x, hx⟩ := exists_dual _ (linearIndependent_coe_basis₂ U b) y
    exact ⟨x, funext hx⟩
  have hk : LinearMap.ker φ = hermitianOrthogonal U := by
    ext x
    rw [LinearMap.mem_ker, mem_hermitianOrthogonal]
    constructor
    · intro h u hu
      have h1 := congrArg Subtype.val (b.sum_repr ⟨u, hu⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul] at h1
      rw [← h1, hermitianProduct_sum_left]
      refine Finset.sum_eq_zero fun i _ => ?_
      have h2 : hermitianProduct (b i : BlockIndex₅ → F) x = 0 := congrFun h i
      rw [hermitianProduct_smul_left, h2, mul_zero]
    · intro h
      exact funext fun i => h _ (b i).2
  have h := φ.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 hs, finrank_top, hk] at h
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Fintype.card_sum] at h
  omega
def firstBlockSubmodule₂ : Submodule F (BlockIndex₅ → F) :=
  LinearMap.ker (LinearMap.funLeft F F (Sum.inr : Fin IwahoriModel.Rank.r → BlockIndex₅))
theorem mem_lagS_iff_inr_eq_zero {x : BlockIndex₅ → F} : x ∈ (firstBlockSubmodule₂ : Submodule F (BlockIndex₅ → F)) ↔ ∀ i, x (Sum.inr i) = 0 := by
  rw [firstBlockSubmodule₂, LinearMap.mem_ker]
  exact funext_iff
theorem finrank_lagS_eq_rank : Module.finrank F (firstBlockSubmodule₂ : Submodule F (BlockIndex₅ → F)) = IwahoriModel.Rank.r := by
  have h := (LinearMap.funLeft F F (Sum.inr : Fin IwahoriModel.Rank.r → BlockIndex₅)).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 (LinearMap.funLeft_surjective_of_injective F F _ Sum.inr_injective), finrank_top] at h
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Fintype.card_sum] at h
  have h2 : Module.finrank F (firstBlockSubmodule₂ : Submodule F (BlockIndex₅ → F)) =
    Module.finrank F (LinearMap.ker (LinearMap.funLeft F F (Sum.inr : Fin IwahoriModel.Rank.r → BlockIndex₅))) := rfl
  omega
theorem herm_single_left (i : Fin IwahoriModel.Rank.r) (x : BlockIndex₅ → F) :
    hermitianProduct (Pi.single (Sum.inl i) (1 : F)) x = x (Sum.inr i) := by
  simp [hermitianForm_eq_sum, Pi.single_apply, apply_ite (cmConjugation F)]
theorem exists_lagrangian_ge (W : Submodule F (BlockIndex₅ → F)) (hW : ∀ v ∈ W, ∀ v' ∈ W, hermitianProduct v v' = 0) :
    ∃ M : Submodule F (BlockIndex₅ → F), W ≤ M ∧ (∀ v ∈ M, ∀ v' ∈ M, hermitianProduct v v' = 0) ∧
      Module.finrank F M = IwahoriModel.Rank.r := by
  obtain ⟨N, hN⟩ : ∃ N, N = hermitianOrthogonal (W ⊔ firstBlockSubmodule₂) := ⟨_, rfl⟩
  have hNL : N ≤ firstBlockSubmodule₂ := fun x hx => mem_lagS_iff_inr_eq_zero.2 fun i => by
    rw [← herm_single_left i x]
    rw [hN] at hx
    refine hx _ (Submodule.mem_sup_right (mem_lagS_iff_inr_eq_zero.2 fun j => ?_))
    simp
  have hNN : ∀ x ∈ N, ∀ y ∈ N, hermitianProduct x y = 0 := fun x hx y hy => by
    rw [hermitianForm_eq_sum]
    exact Finset.sum_eq_zero fun i _ => by simp [mem_lagS_iff_inr_eq_zero.1 (hNL hx) i, mem_lagS_iff_inr_eq_zero.1 (hNL hy) i]
  have hWN : ∀ v ∈ W, ∀ x ∈ N, hermitianProduct v x = 0 := fun v hv x hx => by
    rw [hN] at hx
    exact hx v (Submodule.mem_sup_left hv)
  have hNW : ∀ x ∈ N, ∀ v ∈ W, hermitianProduct x v = 0 := fun x hx v hv => by
    rw [← conj_hermitianProduct, hWN v hv x hx, map_zero]
  have hM : ∀ v ∈ W ⊔ N, ∀ v' ∈ W ⊔ N, hermitianProduct v v' = 0 := by
    intro v hv v' hv'
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
    obtain ⟨a', ha', b', hb', rfl⟩ := Submodule.mem_sup.1 hv'
    simp only [hermitianForm_add_left₄, hermitianForm_add_right, hW a ha a' ha', hWN a ha b' hb', hNW b hb a' ha',
      hNN b hb b' hb', add_zero]
  refine ⟨W ⊔ N, le_sup_left, hM, ?_⟩
  have e0 := finrank_lagS_eq_rank (F := F)
  have e1 := Submodule.finrank_sup_add_finrank_inf_eq W (firstBlockSubmodule₂ : Submodule F (BlockIndex₅ → F))
  have e2 := finrank_orth (W ⊔ (firstBlockSubmodule₂ : Submodule F (BlockIndex₅ → F)))
  rw [← hN] at e2
  have e3 := Submodule.finrank_sup_add_finrank_inf_eq W N
  have e4 : Module.finrank F (W ⊓ N : Submodule F (BlockIndex₅ → F)) ≤
      Module.finrank F (W ⊓ firstBlockSubmodule₂ : Submodule F (BlockIndex₅ → F)) :=
    Submodule.finrank_mono (inf_le_inf_left W hNL)
  have e5 := finrank_orth (W ⊔ N)
  have e6 : Module.finrank F (W ⊔ N : Submodule F (BlockIndex₅ → F)) ≤ Module.finrank F (hermitianOrthogonal (W ⊔ N)) :=
    Submodule.finrank_mono fun x hx u hu => hM u hu x hx
  omega
theorem exists_uni (w : Fin IwahoriModel.Rank.r → BlockIndex₅ → F) (hi : LinearIndependent F w)
    (hw : ∀ i j, hermitianProduct (w i) (w j) = 0) :
    ∃ g : GL BlockIndex₅ F, IsUni g ∧ ∀ i, glColumn g (Sum.inl i) = w i := by
  choose x hx using fun j => exists_dual w hi (Pi.single j 1)
  have hxw : ∀ j k, hermitianProduct (x j) (w k) = if j = k then 1 else 0 := fun j k => by
    rw [← conj_hermitianProduct, hx j k, Pi.single_apply]
    by_cases h : j = k
    · simp [h]
    · simp [h, Ne.symm h]
  let m : Fin IwahoriModel.Rank.r → Fin IwahoriModel.Rank.r → F := fun k j => -(2⁻¹ * hermitianProduct (x k) (x j))
  have hm : ∀ k j, cmConjugation F (m k j) = -(2⁻¹ * hermitianProduct (x j) (x k)) := fun k j => by
    simp only [m, map_neg, map_mul, conj_hermitianProduct, map_inv₀, map_ofNat]
  let u : Fin IwahoriModel.Rank.r → BlockIndex₅ → F := fun j => x j + ∑ k, m k j • w k
  have r1 : ∀ i j, hermitianProduct (w i) (u j) = if j = i then 1 else 0 := fun i j => by
    simp only [u, hermitianForm_add_right, hermitianProduct_sum_right, hermitianForm_smul_right, hw, mul_zero, Finset.sum_const_zero,
      add_zero, hx, Pi.single_apply, eq_comm]
  have r2 : ∀ i j, hermitianProduct (x i) (u j) = hermitianProduct (x i) (x j) + m i j := fun i j => by
    simp only [u, hermitianForm_add_right, hermitianProduct_sum_right, hermitianForm_smul_right, hxw, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have s1 : ∀ i j, hermitianProduct (u i) (u j) = 0 := fun i j => by
    have h : hermitianProduct (u i) (u j) = hermitianProduct (x i) (u j) + ∑ k, cmConjugation F (m k i) * hermitianProduct (w k) (u j) := by
      simp only [u, hermitianForm_add_left₄, hermitianProduct_sum_left, hermitianProduct_smul_left]
    rw [h, r2]
    simp only [r1, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, hm, m]
    ring
  obtain ⟨g, hg, hc⟩ := of_gram (Sum.elim w u) (by
    rintro (k | k) (l | l)
    · simp [Sfm, hw]
    · simp [Sfm, r1, Matrix.one_apply, eq_comm]
    · have h := r1 l k
      simp only [Sum.elim_inr, Sum.elim_inl]
      rw [← conj_hermitianProduct, h]
      simp [Sfm, Matrix.one_apply, apply_ite (cmConjugation F)]
    · simp [Sfm, s1])
  exact ⟨g, hg, fun i => by simpa using hc (Sum.inl i)⟩
theorem exists_family (c : Fin IwahoriModel.Rank.r) (W : Submodule F (BlockIndex₅ → F)) (hW : Module.finrank F W = c.val + 1)
    (hiso : ∀ v ∈ W, ∀ v' ∈ W, hermitianProduct v v' = 0) :
    ∃ w : Fin IwahoriModel.Rank.r → BlockIndex₅ → F, LinearIndependent F w ∧ (∀ i j, hermitianProduct (w i) (w j) = 0) ∧
      Submodule.span F {v | ∃ i, i ≤ c ∧ v = w i} = W := by
  obtain ⟨M, hWM, hM, hr⟩ := exists_lagrangian_ge W hiso
  obtain ⟨C', hC'⟩ := Submodule.exists_isCompl W
  obtain ⟨C, hC⟩ : ∃ C, C = C' ⊓ M := ⟨_, rfl⟩
  have hCM : C ≤ M := hC ▸ inf_le_right
  have hdis : Disjoint W C := hC ▸ hC'.disjoint.mono_right inf_le_left
  have hsup : W ⊔ C = M := by
    rw [hC, ← sup_inf_assoc_of_le _ hWM, hC'.sup_eq_top, top_inf_eq]
  have hd := Submodule.finrank_sup_add_finrank_inf_eq W C
  rw [hsup, hdis.eq_bot, finrank_bot, hr, hW, add_zero] at hd
  let bW := Module.finBasisOfFinrankEq F W hW
  let bC := Module.finBasis F C
  let v : Fin (c.val + 1) ⊕ Fin (Module.finrank F C) → BlockIndex₅ → F :=
    Sum.elim (fun i => (bW i : BlockIndex₅ → F)) fun i => (bC i : BlockIndex₅ → F)
  have hv : LinearIndependent F v := LinearIndependent.sum_type (linearIndependent_coe_basis₂ W bW) (linearIndependent_coe_basis₂ C bC) (by
    rw [span_basis W bW, span_basis C bC]
    exact hdis)
  let e : Fin IwahoriModel.Rank.r ≃ Fin (c.val + 1) ⊕ Fin (Module.finrank F C) := (finCongr hd).trans finSumFinEquiv.symm
  have e1 : ∀ k, (e.symm (Sum.inl k)).val = k.val := fun k => by simp [e]
  have e2 : ∀ k, (e.symm (Sum.inr k)).val = c.val + 1 + k.val := fun k => by simp [e]
  have hvM : ∀ k, v k ∈ M := by
    rintro (k | k)
    · exact hWM (bW k).2
    · exact hCM (bC k).2
  refine ⟨v ∘ e, hv.comp _ e.injective, fun i j => hM _ (hvM _) _ (hvM _), ?_⟩
  have hset : {x | ∃ i, i ≤ c ∧ x = (v ∘ e) i} = Set.range fun i => (bW i : BlockIndex₅ → F) := by
    ext x
    constructor
    · rintro ⟨i, hic, rfl⟩
      rcases hk : e i with k | k
      · exact ⟨k, by simp [hk, v]⟩
      · exfalso
        have h1 : i = e.symm (Sum.inr k) := by rw [← hk, Equiv.symm_apply_apply]
        have h2 : i.val ≤ c.val := hic
        rw [h1, e2] at h2
        omega
    · rintro ⟨k, rfl⟩
      refine ⟨e.symm (Sum.inl k), ?_, by simp [v]⟩
      have h1 := e1 k
      have h2 := k.2
      exact Fin.le_def.2 (by omega)
  rw [hset, span_basis W bW]
end UnitaryDualFamily
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
open UnitaryDualFamily LocalisedAdaptedBasis in
theorem wittIsotropicSubspaceIsCusp_holds : WittIsotropicSubspaceIsCusp F := by
  intro c W hW hiso
  obtain ⟨w, hi, hw, hs⟩ := exists_family c W hW hiso
  obtain ⟨g, hg, hc⟩ := exists_uni w hi hw
  refine ⟨g, hg, ?_⟩
  rw [← hs, cuspSubspace, standardIsotropicSubspace, Submodule.map_span]
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨i, hic, rfl⟩, rfl⟩
    exact ⟨i, hic, hc i⟩
  · rintro ⟨i, hic, rfl⟩
    exact ⟨_, ⟨i, hic, rfl⟩, hc i⟩
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory Limits AlgebraicGeometry NumberField Matrix Filter Topology
open UnitaryShimuraModels (Coc evalAt Chart)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
open UniformisedCompactification (AllF Cor CorrespondenceBaseChange₃ Good IsRat BlowupChartEtaleData LocalSectionFamily₂ restrictSection₂ sectionsStructureHom appLE_structureMap_apply)
def BoundaryCharactersAreLimits : Prop := ForallUniformisations fun F _ _ _ _ Y f ω a u => ∀ k M s φ, u.Fam k M s φ → ∀ (G₀ : u.J → Finset (GL BlockIndex₅ F)) (𝔖 : u.J → Set (PlacewiseMatrix F)),
  (∀ j, IsSieg (u.Γ j) (G₀ j) (𝔖 j)) → ∀ (i : Fin M) (r : Fin M → Γ(Y, ω.nz a (s i))) (G : Finset Γ(Y, ω.nz a (s i))),
  (∀ j, IsRat ω a (s i) (s j) 1 (r j)) → (∀ g ∈ G, IsAffineOpen (Y.basicOpen g)) →
  ⨆ g ∈ G, Y.basicOpen g = ω.nz a (s i) →
  letI := (sectionsStructureHom f (ω.nz a (s i))).toAlgebra
  ∀ S : Subalgebra ℂ Γ(Y, ω.nz a (s i)), Algebra.FiniteType ℂ S → (∀ j, r j ∈ S) → (∀ g ∈ G, g ∈ S) →
  (∀ g ∈ G, ∀ y, ∃ N : ℕ, g ^ N * y ∈ S) → ∀ χ : S →ₐ[ℂ] ℂ, (∀ x : S, x.1 ∈ G → χ x = 0) →
  ∃ j, ∃ g ∈ G₀ j, ∃ (ζ : ℕ → PlacewiseMatrix F) (δ : CuspBoundaryDatum F) (h : ∀ m, ⊤ ≤ u.π j (actF g.val (standardFrame (ζ m))) ⁻¹ᵁ ω.nz a (s i)),
    IsStandardBoundarySequence ζ δ ∧ ∀ x : S, Tendsto (fun m => evalAt _ _ (h m) x.1) atTop (𝓝 (χ x))
def GoodChartsExist : Prop := ForallUniformisations fun F _ _ _ _ _ f ω a u => Codim F → SiegAll F → ∀ k M s φ, u.Fam k M s φ →
  ∃ r G, Good ω a f k M s r G
variable (F : Type) [Field F] [NumberField F] [IsCMField F]
structure BaseVarietyData : Type 1 where
  R : Type
  [rng : CommRing R]
  [alg : Algebra R ℂ]
  X : SmallScheme₂
  XC : SmallScheme₂
  [qs : IsQuasiCompactSeparated X]
  f : X ⟶ Sp R
  [sm : SmoothOfRelativeDimension (unitaryDomainDim F) f]
  ω : Coc X
  fC : XC ⟶ Sp ℂ
  b : XC ⟶ X
  u : Unif F fC ω b
  sq : IsPullback b fC f (specMapOfRingHom₂ (algebraMap R ℂ))
  sieg : SiegAll F
  cod : Codim F
  k : ℕ
  M : ℕ
  s : Fin M → LocalSectionFamily₂ ω b
  φ : Fin M → u.J → InfiniteFrame F → ℂ
  fam : u.Fam k M s φ
  r : ∀ i, Fin M → Γ(XC, ω.nz b (s i))
  G : ∀ i, Finset Γ(XC, ω.nz b (s i))
  good : Good ω b fC k M s r G
  i : Fin M
attribute [instance] BaseVarietyData.rng BaseVarietyData.alg BaseVarietyData.qs BaseVarietyData.sm
variable {F}
abbrev BaseVarietyData.U (x : BaseVarietyData F) : x.XC.Opens := x.ω.nz x.b (x.s x.i)
def BaseVarietyData.B (x : BaseVarietyData F) : Type := Γ(x.XC, x.U)
instance (x : BaseVarietyData F) : CommRing x.B := inferInstanceAs (CommRing Γ(x.XC, x.U))
instance (x : BaseVarietyData F) : Algebra ℂ x.B := (show ℂ →+* x.B from sectionsStructureHom x.fC x.U).toAlgebra
structure AdaptedSituation (x : BaseVarietyData F) {l : ℕ} (c : Cor l x.f x.ω) : Type 1 where
  y : CorrespondenceBaseChange₃ c (algebraMap x.R ℂ) x.fC x.b
  u' : Unif F y.g x.ω (y.b ≫ c.p₁)
  ι : u'.J → x.u.J
  j' : u'.J
  κ : ℂ
  g : GL BlockIndex₅ F
  one : Fin IwahoriModel.Rank.r
  T : ℕ
  uni : IsUni g
  ParameterPos : 0 < T
  κne : κ ≠ 0
  sub : ∀ m, u'.Γ m ≤ x.u.Γ (ι m)
  π₁ : ∀ m Z, IsNeg Z → u'.π m Z ≫ y.q₁ = x.u.π (ι m) Z
  φeq : ∀ m Z, IsNeg Z → ∀ i, u'.φ i m Z = x.u.φ i (ι m) Z
  π₂ : ∀ Z, IsNeg Z → u'.π j' Z ≫ y.q₂ = x.u.π (ι j') (actF (cuspLeviElement g one T) Z)
  θeq : ∀ i i' Z (h : ⊤ ≤ (u'.π j' Z ≫ y.b) ⁻¹ᵁ (c.p₁ ⁻¹ᵁ x.ω.U i ⊓ c.p₂ ⁻¹ᵁ x.ω.U i')), IsNeg Z →
    x.u.φ i (ι j') Z = κ * evalAt _ _ h (c.θ i i' : Γ(c.Y, _)) * x.u.φ i' (ι j') (actF (cuspLeviElement g one T) Z)
  gal : ∀ δ : c.Δ, (∃ m, m ≠ j' ∧ ∃ γ : GL BlockIndex₅ F, IsUni γ ∧
      ∀ Z, IsNeg Z → u'.π j' Z ≫ y.σ δ = u'.π m (actF γ.val Z)) ∨
    ∃ γ ∈ x.u.Γ (ι j'), (∀ Z, IsNeg Z → u'.π j' Z ≫ y.σ δ = u'.π j' (actF γ.val Z)) ∧
      ((∃ γ' ∈ u'.Γ j', ∀ v, (γ' * γ).val *ᵥ v ∈ cuspSubspace g one ↔ v ∈ cuspSubspace g one) → δ ∈ c.Δ')
namespace AdaptedSituation
variable {x : BaseVarietyData F} {l : ℕ} {c : Cor l x.f x.ω} (y : AdaptedSituation x c)
abbrev U₁ : y.y.Y.Opens := y.y.q₁ ⁻¹ᵁ x.U
abbrev U₂ : y.y.Y.Opens := y.y.q₂ ⁻¹ᵁ x.U
abbrev lev : Matrix BlockIndex₅ BlockIndex₅ F := cuspLeviElement y.g y.one y.T
def B : Type := Γ(y.y.Y, y.U₁)
instance : CommRing y.B := inferInstanceAs (CommRing Γ(y.y.Y, y.U₁))
instance : Algebra ℂ y.B := (show ℂ →+* y.B from sectionsStructureHom y.y.g y.U₁).toAlgebra
def pull : x.B →ₐ[ℂ] y.B where
  toRingHom := (y.y.q₁.appLE x.U y.U₁ le_rfl).hom
  commutes' c := appLE_structureMap_apply y.y.q₁ x.fC y.y.g y.y.q₁h x.U y.U₁ le_rfl c
def sig (δ : c.Δ) : Γ(y.y.Y, y.U₁) → Γ(y.y.Y, y.U₁) :=
  (y.y.σ δ).appLE y.U₁ y.U₁ (by rw [← Scheme.Hom.comp_preimage, y.y.σq])
def IsVal (e : ℕ) (τ : InfiniteFrame F → ℂ) (z : Γ(y.y.Y, y.U₁)) : Prop := ∀ Z (h : ⊤ ≤ y.u'.π y.j' Z ⁻¹ᵁ y.U₁), IsNeg Z →
  y.κ ^ (x.k * e) * evalAt _ _ h z * x.φ x.i (y.ι y.j') Z ^ e = τ (actF y.lev Z)
def IsSectionRatio₃ (w : Γ(y.y.Y, y.U₁)) : Prop := y.y.Y.basicOpen w = y.U₁ ⊓ y.U₂ ∧ y.IsVal 1 (x.φ x.i (y.ι y.j')) w ∧
  ∃ w₂ : Γ(y.y.Y, y.U₂), y.y.Y.basicOpen w₂ = y.U₁ ⊓ y.U₂
def IsTwistedPullback (w : Γ(y.y.Y, y.U₁)) (e : ℕ) (g : Γ(x.XC, x.U)) (z : Γ(y.y.Y, y.U₁)) : Prop :=
  restrictSection₂ (inf_le_left : y.U₁ ⊓ y.U₂ ≤ _) z = restrictSection₂ inf_le_left w ^ e * y.y.q₂.appLE x.U _ inf_le_right g
open Classical in
def IsNormalisedSeriesSection (L : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F) (m : ℕ) (β : Γ(y.y.Y, y.U₁)) : Prop := IsSemi L ∧ planeRadical L = cuspSubspace y.g y.one ∧
  IsWt (2 * x.k * m) ∧ ∀ j Z (h : ⊤ ≤ y.u'.π j Z ⁻¹ᵁ y.U₁), IsNeg Z →
    evalAt _ _ h β * x.φ x.i (y.ι j) Z ^ m = if j = y.j' then poincareEisensteinSeries (y.u'.Γ y.j') L (2 * x.k * m) Z else 0
end AdaptedSituation
def AdaptedCorrespondenceSituation : Prop := AllF fun F _ _ _ => ∀ (x : BaseVarietyData F) (l : ℕ) (c : Cor l x.f x.ω) j g one T, IsUni g → 0 < T →
  c.AdaptedR x.u j g one T → ∃ y : AdaptedSituation x c, y.ι y.j' = j ∧ y.g = g ∧ y.one = one ∧ y.T = T
def BaseVarietyProperties : Prop := AllF fun F _ _ _ => ∀ x : BaseVarietyData F, (IsQuasiCompactSeparated x.XC ∧ SmoothOfRelativeDimension (unitaryDomainDim F) x.fC ∧
    IsAffineHom x.b ∧ IsLocallyNoetherian x.XC ∧ IsReduced x.XC ∧ Algebra.FiniteType ℂ x.B ∧
    ∀ p ∈ minimalPrimes x.B, ∃ g ∈ x.G x.i, (show x.B from g) ∉ p) ∧
  ∀ (l : ℕ) (c : Cor l x.f x.ω) (y : AdaptedSituation x c), IsQuasiCompactSeparated y.y.Y ∧ SmoothOfRelativeDimension (unitaryDomainDim F) y.y.g ∧ IsAffineHom (y.y.b ≫ c.p₁) ∧
    IsLocallyNoetherian y.y.Y ∧ IsReduced y.y.Y ∧ IsFinite y.y.q₁ ∧ Etale y.y.q₁ ∧
    (∀ q ∈ minimalPrimes y.B, q.comap y.pull ∈ minimalPrimes x.B) ∧ ∀ Z, IsNeg Z → IsNeg (actF y.lev Z)
def AdaptedPullbackFinite : Prop := AllF fun F _ _ _ => ∀ (x : BaseVarietyData F) (l : ℕ) (c : Cor l x.f x.ω) (y : AdaptedSituation x c), y.pull.toRingHom.Finite
def AdaptedFunctionsExist : Prop := AllF fun F _ _ _ => ∀ (x : BaseVarietyData F) (l : ℕ) (c : Cor l x.f x.ω) (y : AdaptedSituation x c), ∃ w, y.IsSectionRatio₃ w ∧
  (∀ e t g (τ : x.u.J → InfiniteFrame F → ℂ), x.ω.Sec x.b (x.k * e) t → IsRat x.ω x.b (x.s x.i) t e g →
    x.u.Rep (x.k * e) t τ → ∃ z, y.IsTwistedPullback w e g z ∧ y.IsVal e (τ (y.ι y.j')) z ∧
      ∀ γ ∈ y.u'.Γ y.j', ∀ Z, IsNeg Z → τ (y.ι y.j') (actF y.lev (actF γ.val Z)) = τ (y.ι y.j') (actF y.lev Z)) ∧
  ∀ L m, IsSemi L → planeRadical L = cuspSubspace y.g y.one → IsWt (2 * x.k * m) → ∃ β, y.IsNormalisedSeriesSection L m β
def BoundaryPointEstimates : Prop := AllF fun F _ _ _ => ∀ (x : BaseVarietyData F) (l : ℕ) (c : Cor l x.f x.ω) (y : AdaptedSituation x c) (ζ : ℕ → PlacewiseMatrix F) (δ : CuspBoundaryDatum F) (χ : x.B →ₐ[ℂ] ℂ)
  (h : ∀ m, ⊤ ≤ x.u.π (y.ι y.j') (actF y.g.val (standardFrame (ζ m))) ⁻¹ᵁ x.U) (w : Γ(y.y.Y, y.U₁)), IsStandardBoundarySequence ζ δ →
  δ.1 = y.one → (∀ t : Γ(x.XC, x.U), Tendsto (fun m => evalAt _ _ (h m) t) atTop (𝓝 (χ t))) → y.IsSectionRatio₃ w →
  ∃ (d : y.B →ₐ[ℂ] ℂ) (L : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F) (m : ℕ) (β : Γ(y.y.Y, y.U₁)), d.comp y.pull = χ ∧ d w ≠ 0 ∧
    y.IsNormalisedSeriesSection L m β ∧ d β ≠ 0 ∧ (∀ σ, σ ∉ c.Δ' → ∃ t, d (show Γ(y.y.Y, y.U₁) from y.sig σ t - t) ≠ 0) ∧
    ∀ d' : Γ(y.y.Y, y.U₁ ⊓ y.U₂) →+* ℂ, (∀ t : Γ(y.y.Y, y.U₁), d' (restrictSection₂ inf_le_left t) = d t) →
      ∀ t : Γ(x.XC, x.U), d' (y.y.q₂.appLE x.U _ inf_le_right t) = χ t
def BoundaryEquationsFromCuspForms : Prop := AllF fun F _ _ _ => ∀ (x : BaseVarietyData F), ∀ g ∈ x.G x.i, ∃ (e : ℕ) (t : LocalSectionFamily₂ x.ω x.b)
  (τ : x.u.J → InfiniteFrame F → ℂ), x.ω.Sec x.b (x.k * e) t ∧ IsRat x.ω x.b (x.s x.i) t e g ∧ x.u.Rep (x.k * e) t τ ∧
  ∀ j, IsUnitaryModularForm (x.u.Γ j) (2 * x.k * e) (τ j) ∧ IsCusp (τ j) ∧
    ∃ C : ℝ, ∀ Z, IsNeg Z → ‖τ j Z‖ ≤ C * familySupNorm (fun i => x.φ i j) Z ^ e
def AnalyticBoundaryDecay : Prop := AllF fun F _ _ _ => ∀ (x : BaseVarietyData F) (ν : BlowupChartEtaleData x.B (x.G x.i)), ∃ T₀ : ℕ, ∀ (l : ℕ) (c : Cor l x.f x.ω) (y : AdaptedSituation x c), T₀ ≤ y.T →
  ∀ L m β e τ z, y.IsNormalisedSeriesSection L m β → IsUnitaryModularForm (x.u.Γ (y.ι y.j')) (2 * x.k * e) τ → IsCusp τ →
  (∃ C : ℝ, ∀ Z, IsNeg Z → ‖τ Z‖ ≤ C * familySupNorm (fun i => x.φ i (y.ι y.j')) Z ^ e) →
  (∀ γ ∈ y.u'.Γ y.j', ∀ Z, IsNeg Z → τ (actF y.lev (actF γ.val Z)) = τ (actF y.lev Z)) →
  y.IsVal e τ z → ν.Dec y.pull β z
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix nonZeroDivisors
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
namespace LocalisedAdaptedBasis
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
def SelfDual (t : ℕ) (Λ : Submodule (𝓞 F) (BlockIndex₅ → F)) (c : F) : Prop := ∀ v : BlockIndex₅ → F,
  (∃ s : ℕ, s.Coprime t ∧ s • v ∈ Λ) ↔
    ∀ v' ∈ Λ, ∃ (s : ℕ) (x : 𝓞 F), s.Coprime t ∧ (s : F) * (c * hermitianProduct v v') = algebraMap (𝓞 F) F x
variable {t : ℕ} [Fact t.Prime] {Λ : Submodule (𝓞 F) (BlockIndex₅ → F)} {c : F}
theorem pair_mem (h : SelfDual t Λ c) {v v' : BlockIndex₅ → F} (hv : v ∈ localisedLattice t Λ) (hv' : v' ∈ localisedLattice t Λ) :
    c * hermitianProduct v v' ∈ coprimeDenominatorRing F t := by
  obtain ⟨s', hs', h'⟩ := hv'
  obtain ⟨s, x, hs, hx⟩ := (h v).1 hv _ h'
  refine (mem_coprimeDenominatorRing F).2 ⟨s * s', x, Nat.Coprime.mul_left hs hs', ?_⟩
  rw [← hx, ← Nat.cast_smul_eq_nsmul F, hermitianForm_smul_right]
  push_cast
  ring
theorem pair_conj_mem (h : SelfDual t Λ c) {v v' : BlockIndex₅ → F} (hv : v ∈ localisedLattice t Λ) (hv' : v' ∈ localisedLattice t Λ) :
    cmConjugation F c * hermitianProduct v v' ∈ coprimeDenominatorRing F t := by
  have := conj_mem_coprimeDenominatorRing (pair_mem h hv' hv)
  rwa [map_mul, conj_hermitianProduct] at this
theorem mem_of_pair (h : SelfDual t Λ c) {v : BlockIndex₅ → F} (hv : ∀ v' ∈ Λ, c * hermitianProduct v v' ∈ coprimeDenominatorRing F t) :
    v ∈ localisedLattice t Λ := by
  refine (h v).2 fun v' hv' => ?_
  obtain ⟨s, a, hs, ha⟩ := (mem_coprimeDenominatorRing F).1 (hv v' hv')
  exact ⟨s, a, hs, ha⟩
theorem pairing (h : SelfDual t Λ c) (hc : c ≠ 0) (hfg : Λ.FG)
    (hspan : Submodule.span F (Λ : Set (BlockIndex₅ → F)) = ⊤) {ρ : ℕ} (w z : Fin ρ → BlockIndex₅ → F)
    (hwz : ∀ i j, hermitianProduct (w i) (z j) = if i = j then 1 else 0) :
    ∃ (u y : Fin ρ → BlockIndex₅ → F) (B C : Matrix (Fin ρ) (Fin ρ) F), (∀ i, u i ∈ localisedLattice t Λ) ∧ (∀ i, y i ∈ localisedLattice t Λ) ∧
      (∀ i j, c * hermitianProduct (u i) (y j) = if i = j then 1 else 0) ∧ (∀ i, u i = ∑ j, B i j • w j) ∧
      ∀ i, w i = ∑ j, C i j • u j := by
  let πF : (BlockIndex₅ → F) →ₗ[F] (Fin ρ → F) := LinearMap.pi fun i => hermitianProductLinear (w i)
  have hπ : ∀ v i, πF v i = hermitianProduct (w i) v := fun _ _ => rfl
  let P : Submodule (coprimeDenominatorRing F t) (Fin ρ → F) := (localisedLattice t Λ).map (πF.restrictScalars (coprimeDenominatorRing F t))
  have : Module.Finite (coprimeDenominatorRing F t) (localisedLattice t Λ) := localisedLattice_finite hfg
  have : Module.Finite (coprimeDenominatorRing F t) P := Module.Finite.map _ _
  have hsp : Submodule.span F (P : Set (Fin ρ → F)) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x = πF (∑ j, x j • z j) := by
      ext i
      simp [hπ, hermitianProduct_sum_right, hermitianForm_smul_right, hwz]
    rw [hx]
    have h1 : (∑ j, x j • z j) ∈ Submodule.span F (Λ : Set (BlockIndex₅ → F)) := hspan ▸ Submodule.mem_top
    have h2 : (Submodule.span F (Λ : Set (BlockIndex₅ → F))).map πF ≤ Submodule.span F (P : Set (Fin ρ → F)) :=
      (Submodule.map_span_le _ _ _).2 fun m hm => Submodule.subset_span ⟨m, mem_localisedLattice_of_mem hm, rfl⟩
    exact h2 (Submodule.mem_map_of_mem h1)
  obtain ⟨β, hβ, hR⟩ := exists_basis P hsp
  choose y hy hyπ using fun j => Submodule.mem_map.1 (hβ j)
  have hyπ' : ∀ j, πF (y j) = β j := hyπ
  let A : Matrix (Fin ρ) (Fin ρ) F := fun j i => β.repr (Pi.single i 1) j
  have hA : ∀ x j, β.repr x j = ∑ i, A j i * x i := by
    intro x j
    have hx : x = ∑ i, x i • (Pi.single i 1 : Fin ρ → F) := by
      ext k
      simp [Pi.single_apply]
    conv_lhs => rw [hx]
    simp [map_sum, Finsupp.finsetSum_apply, A, mul_comm]
  let u : Fin ρ → BlockIndex₅ → F := fun j => ∑ i, cmConjugation F (A j i / c) • w i
  have hK : ∀ v j, c * hermitianProduct (u j) v = β.repr (πF v) j := by
    intro v j
    simp only [u, hermitianProduct_sum_left, hermitianProduct_smul_left, conjF_involutive, hA, hπ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
  let Y : Matrix (Fin ρ) (Fin ρ) F := fun i j => β j i
  have hAY : A * Y = 1 := by
    ext j k
    have := hA (β k) j
    rw [Module.Basis.repr_self_apply] at this
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Y]
    rw [← this]
    simp [eq_comm]
  have hYA : Y * A = 1 := mul_eq_one_comm.1 hAY
  refine ⟨u, y, fun j i => cmConjugation F (A j i / c), fun i j => cmConjugation F (c * Y i j), fun j => ?_, hy, fun i j => ?_,
    fun _ => rfl, fun i => ?_⟩
  · refine mem_of_pair h fun v' hv' => ?_
    rw [hK]
    exact hR _ ⟨v', mem_localisedLattice_of_mem hv', rfl⟩ j
  · rw [hK, hyπ', Module.Basis.repr_self_apply]
    simp [eq_comm]
  · simp only [u, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    have : ∀ k, ∑ j, (cmConjugation F (c * Y i j) * cmConjugation F (A j k / c)) • w k = (if i = k then (1 : F) else 0) • w k := by
      intro k
      rw [← Finset.sum_smul]
      congr 1
      have h1 := congrFun (congrFun hYA i) k
      rw [Matrix.mul_apply, Matrix.one_apply] at h1
      rw [← map_one (cmConjugation F), ← map_zero (cmConjugation F), ← apply_ite, ← h1, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← map_mul]
      congr 1
      field_simp
    simp only [this, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
theorem isotropic (h : SelfDual t Λ c) (hc : c ≠ 0) (ht : t ≠ 2) {ρ : ℕ} (u y : Fin ρ → BlockIndex₅ → F)
    (hu : ∀ i, u i ∈ localisedLattice t Λ) (hy : ∀ i, y i ∈ localisedLattice t Λ)
    (huy : ∀ i j, c * hermitianProduct (u i) (y j) = if i = j then 1 else 0) (huu : ∀ i j, hermitianProduct (u i) (u j) = 0) :
    ∃ y' : Fin ρ → BlockIndex₅ → F, (∀ i, y' i ∈ localisedLattice t Λ) ∧
      (∀ i j, c * hermitianProduct (u i) (y' j) = if i = j then 1 else 0) ∧ ∀ i j, hermitianProduct (y' i) (y' j) = 0 := by
  have h2c : Nat.Coprime 2 t := (Nat.coprime_primes Nat.prime_two Fact.out).2 (Ne.symm ht)
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have hcc : cmConjugation F c ≠ 0 := by simpa using hc
  have hc2 : cmConjugation F (2 : F) = 2 := map_ofNat _ 2
  let m : Fin ρ → Fin ρ → F := fun k i => cmConjugation F c / 2 * hermitianProduct (y k) (y i)
  have hm : ∀ k i, m k i ∈ coprimeDenominatorRing F t := by
    intro k i
    have h1 : ((2 : ℕ) : F)⁻¹ ∈ coprimeDenominatorRing F t := inv_mem_coprimeDenominatorRing h2c
    have h3 := mul_mem h1 (pair_conj_mem h (hy k) (hy i))
    have : m k i = ((2 : ℕ) : F)⁻¹ * (cmConjugation F c * hermitianProduct (y k) (y i)) := by
      simp only [m]
      push_cast
      field_simp
    rwa [this]
  have hyu : ∀ i j, hermitianProduct (y i) (u j) = (if i = j then 1 else 0) / cmConjugation F c := by
    intro i j
    have h1 := congrArg (cmConjugation F) (huy j i)
    rw [map_mul, conj_hermitianProduct, apply_ite (cmConjugation F), map_one, map_zero] at h1
    rw [eq_div_iff hcc, mul_comm, h1]
    simp [eq_comm]
  have hyy : ∀ i j, hermitianProduct (u i) (y j) = (if i = j then 1 else 0) / c := by
    intro i j
    rw [eq_div_iff hc, mul_comm, huy]
  refine ⟨fun i => y i - ∑ k, m k i • u k, fun i => ?_, fun i j => ?_, fun i j => ?_⟩
  · refine Submodule.sub_mem _ (hy i) (Submodule.sum_mem _ fun k _ => ?_)
    exact Submodule.smul_mem (localisedLattice t Λ) (⟨m k i, hm k i⟩ : coprimeDenominatorRing F t) (hu k)
  · simp only [hermitianProduct_sub_right, hermitianProduct_sum_right, hermitianForm_smul_right, huu, mul_zero, Finset.sum_const_zero,
      sub_zero, huy]
  · simp only [hermitianProduct_sub_right, hermitianProduct_sub_left, hermitianProduct_sum_right, hermitianProduct_sum_left, hermitianForm_smul_right,
      hermitianProduct_smul_left, huu, hyu, hyy, mul_zero, Finset.sum_const_zero, sub_zero]
    simp only [ite_div, zero_div, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ,
      if_true]
    simp only [m, map_mul, map_div₀, conjF_involutive, conj_hermitianProduct, hc2]
    field_simp
    ring
end LocalisedAdaptedBasis
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
namespace LocalisedAdaptedBasis
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
theorem wt_cases (one : Fin IwahoriModel.Rank.r) (i : BlockIndex₅) : wtW one i = 1 ∨ wtW one i = 0 ∨ wtW one i = -1 := by
  rcases i with i | i <;> simp only [wtW] <;> split_ifs <;> simp
theorem wt_swap (one : Fin IwahoriModel.Rank.r) (i : BlockIndex₅) : wtW one i.swap = -wtW one i := by
  rcases i with i | i <;> simp only [wtW, Sum.swap_inl, Sum.swap_inr] <;> split_ifs <;> simp
def weightIndicator (F : Type) [Field F] (one : Fin IwahoriModel.Rank.r) (w : ℤ) : BlockIndex₅ → F := fun i => if wtW one i = w then 1 else 0
def weightProjector (g : GL BlockIndex₅ F) (one : Fin IwahoriModel.Rank.r) (w : ℤ) : Matrix BlockIndex₅ BlockIndex₅ F := g.val * diagonal (weightIndicator F one w) * g⁻¹.val
theorem val_mul_inv_val (g : GL BlockIndex₅ F) : g.val * g⁻¹.val = 1 := by simp [← Units.val_mul]
theorem inv_val_mul_val (g : GL BlockIndex₅ F) : g⁻¹.val * g.val = 1 := by simp [← Units.val_mul]
theorem weightProjector_sum (g : GL BlockIndex₅ F) (one : Fin IwahoriModel.Rank.r) : weightProjector g one 1 + weightProjector g one 0 + weightProjector g one (-1) = 1 := by
  have h : diagonal (weightIndicator F one 1) + diagonal (weightIndicator F one 0) + diagonal (weightIndicator F one (-1)) = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      rcases wt_cases one i with h | h | h <;> simp [weightIndicator, h]
    · simp [hij]
  simp only [weightProjector, ← add_mul, ← mul_add, h, mul_one, val_mul_inv_val]
theorem cuspLeviElement_eq (g : GL BlockIndex₅ F) (one : Fin IwahoriModel.Rank.r) (T : ℕ) :
    cuspLeviElement g one T = (T : F) • weightProjector g one 1 + weightProjector g one 0 + (T : F)⁻¹ • weightProjector g one (-1) := by
  have h : diagonal (fun i => (T : F) ^ wtW one i) = (T : F) • diagonal (weightIndicator F one 1) + diagonal (weightIndicator F one 0) +
      (T : F)⁻¹ • diagonal (weightIndicator F one (-1)) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      rcases wt_cases one i with h | h | h <;> simp [weightIndicator, h]
    · simp [hij]
  simp only [cuspLeviElement, weightProjector, h, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul]
theorem weightProjector_mulVec {g : GL BlockIndex₅ F} (hg : IsUni g) (one : Fin IwahoriModel.Rank.r) (w : ℤ) (v : BlockIndex₅ → F) :
    weightProjector g one w *ᵥ v = ∑ k, (weightIndicator F one w k * hermitianProduct (glColumn g k.swap) v) • glColumn g k := by
  rw [weightProjector, ← mulVec_mulVec, ← mulVec_mulVec]
  ext i
  simp only [mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, glColumn_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  have := inv_mulVec hg v k
  simp only [mulVec, dotProduct] at this
  rw [← this]
  simp [diagonal_apply, weightIndicator]
  ring_nf
theorem weightProjector_mulVec_mem {t : ℕ} [Fact t.Prime] {g : GL BlockIndex₅ F} (hg : IsUni g) (one : Fin IwahoriModel.Rank.r)
    (L : Submodule (coprimeDenominatorRing F t) (BlockIndex₅ → F))
    (hk : ∀ k, wtW one k ≠ 0 → ∀ v ∈ L, hermitianProduct (glColumn g k.swap) v • glColumn g k ∈ L)
    {w : ℤ} (hw : w = 1 ∨ w = 0 ∨ w = -1) {v : BlockIndex₅ → F} (hv : v ∈ L) : weightProjector g one w *ᵥ v ∈ L := by
  have h1 : ∀ w : ℤ, w ≠ 0 → weightProjector g one w *ᵥ v ∈ L := by
    intro w hw
    rw [weightProjector_mulVec hg]
    refine Submodule.sum_mem _ fun k _ => ?_
    by_cases h : wtW one k = w
    · simpa [weightIndicator, h] using hk k (h ▸ hw) v hv
    · simp [weightIndicator, h]
  rcases hw with rfl | rfl | rfl
  · exact h1 1 one_ne_zero
  · have h2 : weightProjector g one 0 *ᵥ v = v - weightProjector g one 1 *ᵥ v - weightProjector g one (-1) *ᵥ v := by
      have h3 := congrArg (· *ᵥ v) (weightProjector_sum g one)
      simp only [add_mulVec, one_mulVec] at h3
      have key : ∀ a b d x : BlockIndex₅ → F, a + b + d = x → b = x - a - d := by
        rintro a b d x rfl
        abel
      exact key _ _ _ _ h3
    rw [h2]
    exact L.sub_mem (L.sub_mem hv (h1 1 one_ne_zero)) (h1 (-1) (by norm_num))
  · exact h1 (-1) (by norm_num)
theorem std_zero {one : Fin IwahoriModel.Rank.r} {e : BlockIndex₅ → F} (he : e ∈ standardIsotropicSubspace F one) {k : BlockIndex₅} (hk : wtW one k ≠ 1) : e k = 0 := by
  let Z : Submodule F (BlockIndex₅ → F) :=
    { carrier := {e | ∀ k, wtW one k ≠ 1 → e k = 0}
      add_mem' := fun {a b} ha hb k hk => by simp [ha k hk, hb k hk]
      zero_mem' := fun _ _ => rfl
      smul_mem' := fun c a ha k hk => by simp [ha k hk] }
  have hZ : standardIsotropicSubspace F one ≤ Z := by
    refine Submodule.span_le.2 ?_
    rintro x ⟨i, hi, rfl⟩ k hk
    have hne : k ≠ Sum.inl i := by
      rintro rfl
      simp [wtW, hi] at hk
    exact Pi.single_eq_of_ne hne _
  exact hZ he k hk
theorem single_mem_std {one : Fin IwahoriModel.Rank.r} {l : BlockIndex₅} (hl : wtW one l = 1) : Pi.single l (1 : F) ∈ standardIsotropicSubspace F one := by
  refine Submodule.subset_span ?_
  rcases l with i | i
  · refine ⟨i, ?_, rfl⟩
    by_contra hi
    simp [wtW, hi] at hl
  · exfalso
    simp only [wtW] at hl
    split_ifs at hl <;> norm_num at hl
theorem col_mem (g : GL BlockIndex₅ F) {one : Fin IwahoriModel.Rank.r} {l : BlockIndex₅} (hl : wtW one l = 1) : glColumn g l ∈ cuspSubspace g one :=
  Submodule.mem_map_of_mem (f := g.val.mulVecLin) (single_mem_std hl)
theorem cusp_coord {g : GL BlockIndex₅ F} (hg : IsUni g) {one : Fin IwahoriModel.Rank.r} {y : BlockIndex₅ → F} (hy : y ∈ cuspSubspace g one) {k : BlockIndex₅}
    (hk : wtW one k ≠ 1) : hermitianProduct (glColumn g k.swap) y = 0 := by
  obtain ⟨e, he, rfl⟩ := hy
  rw [← inv_mulVec hg, Matrix.mulVecLin_apply, mulVec_mulVec, inv_val_mul_val, one_mulVec]
  exact std_zero he hk
def conjSubOne (g γ : GL BlockIndex₅ F) : Matrix BlockIndex₅ BlockIndex₅ F := g⁻¹.val * (γ.val - 1) * g.val
theorem conjSubOne_eq_zero_of_weight_lt {g γ : GL BlockIndex₅ F} (hg : IsUni g) (hγ : IsUni γ) {one : Fin IwahoriModel.Rank.r}
    (hst : ∀ v, γ.val *ᵥ v ∈ cuspSubspace g one ↔ v ∈ cuspSubspace g one) {k l : BlockIndex₅} (hkl : wtW one k < wtW one l) :
    conjSubOne g γ k l = 0 := by
  have hne : k ≠ l := fun h => by simp [h] at hkl
  have h0 : conjSubOne g γ k l = hermitianProduct (glColumn g k.swap) (γ.val *ᵥ glColumn g l) - hermitianProduct (glColumn g k.swap) (glColumn g l) := by
    rw [← hermitianProduct_sub_right, ← inv_mulVec hg]
    have h5 : conjSubOne g γ k l = (conjSubOne g γ *ᵥ Pi.single l 1) k := by simp
    rw [h5, conjSubOne, ← mulVec_mulVec, ← mulVec_mulVec, sub_mulVec, one_mulVec]
    rfl
  have h1 : hermitianProduct (glColumn g k.swap) (glColumn g l) = 0 := by
    rw [← inv_mulVec hg, glColumn, mulVec_mulVec, inv_val_mul_val, one_mulVec]
    simp [hne]
  have h2 : hermitianProduct (glColumn g k.swap) (γ.val *ᵥ glColumn g l) = 0 := by
    rcases wt_cases one l with hl | hl | hl
    · exact cusp_coord hg ((hst _).2 (col_mem g hl)) (by omega)
    · have hk : wtW one k = -1 := by
        rcases wt_cases one k with h | h | h <;> omega
      have hc : glColumn g k.swap ∈ cuspSubspace g one := col_mem g (by rw [wt_swap, hk]; norm_num)
      have hy : (γ⁻¹.val *ᵥ glColumn g k.swap) ∈ cuspSubspace g one := by
        rw [← hst, mulVec_mulVec, val_mul_inv_val, one_mulVec]
        exact hc
      have h3 : glColumn g k.swap = γ.val *ᵥ (γ⁻¹.val *ᵥ glColumn g k.swap) := by
        rw [mulVec_mulVec, val_mul_inv_val, one_mulVec]
      rw [h3, hermitianProduct_unitary_mulVec hγ, ← conj_hermitianProduct]
      have h4 := cusp_coord hg hy (k := l.swap) (by rw [wt_swap, hl]; norm_num)
      rw [Sum.swap_swap] at h4
      rw [h4, map_zero]
    · rcases wt_cases one k with h | h | h <;> omega
  rw [h0, h1, h2, sub_zero]
end LocalisedAdaptedBasis
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
namespace LocalisedAdaptedBasis
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
theorem den_one {t : ℕ} [Fact t.Prime] {Λ : Submodule (𝓞 F) (BlockIndex₅ → F)} (hfg : Λ.FG) (M : Matrix BlockIndex₅ BlockIndex₅ F)
    (hM : ∀ v ∈ Λ, M *ᵥ v ∈ localisedLattice t Λ) : ∃ s : ℕ, s.Coprime t ∧ ∀ v ∈ Λ, s • (M *ᵥ v) ∈ Λ := by
  obtain ⟨G, hG⟩ := hfg
  have h1 : ∀ x ∈ G, ∃ s : ℕ, s.Coprime t ∧ s • (M *ᵥ x) ∈ Λ := fun x hx =>
    hM x (hG ▸ Submodule.subset_span hx)
  choose! f hf1 hf2 using h1
  refine ⟨∏ x ∈ G, f x, Nat.Coprime.prod_left hf1, fun v hv => ?_⟩
  rw [← hG] at hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem f hx
    rw [hq, mul_comm, mul_smul]
    have := hf2 x hx
    exact Submodule.smul_of_tower_mem Λ q (hG ▸ this)
  | zero => simp
  | add x y _ _ hx hy =>
    rw [mulVec_add, smul_add]
    exact Λ.add_mem hx hy
  | smul a x _ hx =>
    have h2 : M *ᵥ (a • x) = a • (M *ᵥ x) := by
      ext i
      simp only [mulVec, dotProduct, Pi.smul_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [Algebra.smul_def]
      ring
    rw [h2, smul_comm]
    exact Λ.smul_mem a hx
theorem choose_r {s t : ℕ} (hs : s.Coprime t) (ht : t.Prime) (T₀ : ℕ) :
    ∃ r m : ℕ, T₀ ≤ t ^ r ∧ t ^ r = 1 + s ^ 2 * m := by
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact ht.one_lt.ne' (by simpa using hs)
  have hs2 : 0 < s ^ 2 := by positivity
  have hcop : Nat.Coprime t (s ^ 2) := (Nat.Coprime.pow_left 2 hs).symm
  have h1 := Nat.ModEq.pow_totient hcop
  have hφ : 0 < Nat.totient (s ^ 2) := Nat.totient_pos.2 hs2
  refine ?_
  have h2 : t ^ (Nat.totient (s ^ 2) * (T₀ + 1)) ≡ 1 [MOD s ^ 2] := by
    rw [pow_mul]
    simpa using h1.pow (T₀ + 1)
  have h3 : 1 ≤ t ^ (Nat.totient (s ^ 2) * (T₀ + 1)) := Nat.one_le_pow _ _ ht.pos
  obtain ⟨m, hm⟩ := (Nat.modEq_iff_dvd' h3).1 h2.symm
  refine ⟨Nat.totient (s ^ 2) * (T₀ + 1), m, ?_, by omega⟩
  have h4 : Nat.totient (s ^ 2) * (T₀ + 1) < t ^ (Nat.totient (s ^ 2) * (T₀ + 1)) := Nat.lt_pow_self ht.one_lt
  have h5 : T₀ + 1 ≤ Nat.totient (s ^ 2) * (T₀ + 1) := Nat.le_mul_of_pos_left _ hφ
  omega
theorem Sfm_apply (k l : BlockIndex₅) : Sfm F k l = if k.swap = l then 1 else 0 := by
  have h : Sfm F k l = (Sfm F *ᵥ Pi.single l 1) k := by simp
  rw [h, Sfm_mulVec, Pi.single_apply]
theorem uni_mul {a b : GL BlockIndex₅ F} (ha : IsUni a) (hb : IsUni b) : IsUni (a * b) := by
  have ha' : (a.val.map (cmConjugation F))ᵀ * Sfm F * a.val = Sfm F := ha
  have hb' : (b.val.map (cmConjugation F))ᵀ * Sfm F * b.val = Sfm F := hb
  change ((a * b).val.map (cmConjugation F))ᵀ * Sfm F * (a * b).val = Sfm F
  rw [Units.val_mul, Matrix.map_mul, Matrix.transpose_mul]
  calc _ = (b.val.map (cmConjugation F))ᵀ * ((a.val.map (cmConjugation F))ᵀ * Sfm F * a.val) * b.val := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [ha', hb']
theorem uni_inv {a : GL BlockIndex₅ F} (ha : IsUni a) : IsUni a⁻¹ := by
  have ha' : (a.val.map (cmConjugation F))ᵀ * Sfm F * a.val = Sfm F := ha
  change ((a⁻¹).val.map (cmConjugation F))ᵀ * Sfm F * (a⁻¹).val = Sfm F
  have h1 : (a⁻¹.val.map (cmConjugation F))ᵀ * (a.val.map (cmConjugation F))ᵀ = 1 := by
    rw [← Matrix.transpose_mul, ← Matrix.map_mul, val_mul_inv_val]
    simp
  conv_lhs => rw [← ha']
  calc _ = ((a⁻¹.val.map (cmConjugation F))ᵀ * (a.val.map (cmConjugation F))ᵀ) * Sfm F * (a.val * a⁻¹.val) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [h1, val_mul_inv_val]; simp
def dgG (one : Fin IwahoriModel.Rank.r) (T : ℕ) (hT : T ≠ 0) : GL BlockIndex₅ F :=
  ⟨diagonal fun i => (T : F) ^ wtW one i, diagonal fun i => (T : F) ^ (-wtW one i),
    by
      have : (T : F) ≠ 0 := by exact_mod_cast hT
      have hz : ∀ i, (T : F) ^ wtW one i ≠ 0 := fun i => zpow_ne_zero _ this
      simp [diagonal_mul_diagonal, _root_.zpow_neg, this, hz],
    by
      have : (T : F) ≠ 0 := by exact_mod_cast hT
      have hz : ∀ i, (T : F) ^ wtW one i ≠ 0 := fun i => zpow_ne_zero _ this
      simp [diagonal_mul_diagonal, _root_.zpow_neg, this, hz]⟩
theorem diagonal_weight_element_unitary (one : Fin IwahoriModel.Rank.r) (T : ℕ) (hT : T ≠ 0) : IsUni (dgG (F := F) one T hT) := by
  have hTF : (T : F) ≠ 0 := by exact_mod_cast hT
  change (((dgG (F := F) one T hT).val).map (cmConjugation F))ᵀ * Sfm F * (dgG (F := F) one T hT).val = Sfm F
  have h1 : ((dgG (F := F) one T hT).val).map (cmConjugation F) = (dgG (F := F) one T hT).val := by
    ext i j
    by_cases h : i = j
    · subst h
      simp [dgG, map_zpow₀]
    · simp [dgG, h]
  rw [h1]
  ext k l
  simp only [dgG, diagonal_transpose, diagonal_mul, mul_diagonal, Sfm_apply]
  by_cases h : k.swap = l
  · subst h
    have hz : (T : F) ^ wtW one k ≠ 0 := zpow_ne_zero _ hTF
    simp [wt_swap, _root_.zpow_neg, hTF, hz]
  · simp [h]
end LocalisedAdaptedBasis
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
namespace LocalisedAdaptedBasis
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
theorem diagonal_weight_expand (one : Fin IwahoriModel.Rank.r) {T : F} (hT : T ≠ 0) (N : Matrix BlockIndex₅ BlockIndex₅ F)
    (hN : ∀ k l, wtW one k < wtW one l → N k l = 0) :
    diagonal (fun i => T ^ wtW one i) * N * diagonal (fun i => T ^ (-wtW one i)) =
      N + (T - 1) • (diagonal (weightIndicator F one 1) * N * diagonal (weightIndicator F one 0)) +
        (T - 1) • (diagonal (weightIndicator F one 0) * N * diagonal (weightIndicator F one (-1))) +
        (T ^ 2 - 1) • (diagonal (weightIndicator F one 1) * N * diagonal (weightIndicator F one (-1))) := by
  ext k l
  simp only [diagonal_mul, mul_diagonal, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, weightIndicator]
  by_cases hlt : wtW one k < wtW one l
  · simp [hN k l hlt]
  · rcases wt_cases one k with a | a | a <;> rcases wt_cases one l with b | b | b <;>
      first
      | (exfalso; omega)
      | (simp [a, b]; try field_simp; try ring)
def levUnit (g : GL BlockIndex₅ F) (one : Fin IwahoriModel.Rank.r) (T : ℕ) (hT : T ≠ 0) : GL BlockIndex₅ F := g * dgG one T hT * g⁻¹
theorem levUnit_val (g : GL BlockIndex₅ F) (one : Fin IwahoriModel.Rank.r) (T : ℕ) (hT : T ≠ 0) : (levUnit g one T hT).val = cuspLeviElement g one T := rfl
theorem levUnit_inv_val (g : GL BlockIndex₅ F) (one : Fin IwahoriModel.Rank.r) (T : ℕ) (hT : T ≠ 0) :
    (levUnit g one T hT)⁻¹.val = g.val * diagonal (fun i => (T : F) ^ (-wtW one i)) * g⁻¹.val := by
  simp only [levUnit, _root_.mul_inv_rev, inv_inv, ← mul_assoc]
  rfl
theorem levUnit_inv_eq (g : GL BlockIndex₅ F) (one : Fin IwahoriModel.Rank.r) (T : ℕ) (hT : T ≠ 0) :
    (levUnit g one T hT)⁻¹.val = (T : F)⁻¹ • weightProjector g one 1 + weightProjector g one 0 + (T : F) • weightProjector g one (-1) := by
  have h : diagonal (fun i => (T : F) ^ (-wtW one i)) = (T : F)⁻¹ • diagonal (weightIndicator F one 1) +
      diagonal (weightIndicator F one 0) + (T : F) • diagonal (weightIndicator F one (-1)) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      rcases wt_cases one i with h | h | h <;> simp [weightIndicator, h]
    · simp [hij]
  rw [levUnit_inv_val]
  simp only [weightProjector, h, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul]
theorem conj_val {g γ : GL BlockIndex₅ F} (hg : IsUni g) (hγ : IsUni γ) {one : Fin IwahoriModel.Rank.r}
    (hst : ∀ v, γ.val *ᵥ v ∈ cuspSubspace g one ↔ v ∈ cuspSubspace g one) (T : ℕ) (hT : T ≠ 0) :
    (levUnit g one T hT * γ * (levUnit g one T hT)⁻¹).val = 1 + (γ.val - 1) +
      ((T : F) - 1) • (weightProjector g one 1 * (γ.val - 1) * weightProjector g one 0) +
      ((T : F) - 1) • (weightProjector g one 0 * (γ.val - 1) * weightProjector g one (-1)) +
      ((T : F) ^ 2 - 1) • (weightProjector g one 1 * (γ.val - 1) * weightProjector g one (-1)) := by
  have hTF : (T : F) ≠ 0 := by exact_mod_cast hT
  have h1 := diagonal_weight_expand one hTF (conjSubOne g γ) fun k l h => conjSubOne_eq_zero_of_weight_lt hg hγ hst h
  have h2 : γ.val = g.val * (conjSubOne g γ + 1) * g⁻¹.val := by
    have : g.val * conjSubOne g γ * g⁻¹.val = γ.val - 1 := by
      simp only [conjSubOne, Matrix.mul_assoc, val_mul_inv_val, Matrix.mul_one]
      simp only [← Matrix.mul_assoc, val_mul_inv_val, Matrix.one_mul]
    rw [mul_add, add_mul, this]
    simp [val_mul_inv_val]
  have h3 : diagonal (fun i => (T : F) ^ wtW one i) * diagonal (fun i => (T : F) ^ (-wtW one i)) = 1 := by
    have hz : ∀ i, (T : F) ^ wtW one i ≠ 0 := fun i => zpow_ne_zero _ hTF
    simp [diagonal_mul_diagonal, _root_.zpow_neg, hz]
  have h4 : (levUnit g one T hT * γ * (levUnit g one T hT)⁻¹).val = 1 +
      g.val * (diagonal (fun i => (T : F) ^ wtW one i) * conjSubOne g γ * diagonal (fun i => (T : F) ^ (-wtW one i))) *
        g⁻¹.val := by
    rw [Units.val_mul, Units.val_mul, levUnit_inv_val, levUnit_val, cuspLeviElement]
    conv_lhs => rw [h2]
    have e : ∀ D D' N : Matrix BlockIndex₅ BlockIndex₅ F, D * D' = 1 →
        g.val * D * g⁻¹.val * (g.val * (N + 1) * g⁻¹.val) * (g.val * D' * g⁻¹.val) =
          1 + g.val * (D * N * D') * g⁻¹.val := by
      intro D D' N hD
      have e1 : g.val * D * g⁻¹.val * (g.val * (N + 1) * g⁻¹.val) * (g.val * D' * g⁻¹.val) =
          g.val * (D * (N + 1) * D') * g⁻¹.val := by
        calc _ = g.val * D * (g⁻¹.val * g.val) * (N + 1) * (g⁻¹.val * g.val) * D' * g⁻¹.val := by
              simp only [Matrix.mul_assoc]
          _ = _ := by simp only [inv_val_mul_val, Matrix.mul_one, Matrix.mul_assoc]
      rw [e1, mul_add, add_mul, mul_one, hD, mul_add, add_mul, mul_one, val_mul_inv_val, add_comm]
    exact e _ _ _ h3
  rw [h4, h1]
  have h5 : g.val * conjSubOne g γ * g⁻¹.val = γ.val - 1 := by
    simp only [conjSubOne, Matrix.mul_assoc, val_mul_inv_val, Matrix.mul_one]
    simp only [← Matrix.mul_assoc, val_mul_inv_val, Matrix.one_mul]
  have h6 : ∀ w w' : ℤ, g.val * (diagonal (weightIndicator F one w) * conjSubOne g γ * diagonal (weightIndicator F one w')) * g⁻¹.val =
      weightProjector g one w * (γ.val - 1) * weightProjector g one w' := by
    intro w w'
    simp only [weightProjector, conjSubOne, Matrix.mul_assoc]
  simp only [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, h5, h6]
  abel
end LocalisedAdaptedBasis
end UnitaryCusps
end
end

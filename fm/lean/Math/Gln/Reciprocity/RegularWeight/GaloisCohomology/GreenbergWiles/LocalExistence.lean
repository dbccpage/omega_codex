import Gln.Reciprocity.RegularWeight.GaloisCohomology.GreenbergWiles.KummerAtFrobenius
import Gln.Reciprocity.RegularWeight.GaloisCohomology.GreenbergWiles.KummerValueEquations
import Gln.Reciprocity.RegularWeight.GaloisCohomology.GreenbergWiles.Approximation
import Gln.Reciprocity.RegularWeight.GaloisCohomology.GreenbergWiles.KummerData
import Gln.Reciprocity.RegularWeight.GaloisCohomology.PoitouTate.CohomologyModPrimePower
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UniversalProperty
import Gln.Reciprocity.RegularWeight.Algebra.LiftingAlgebra.Representability
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedLifting.GaloisLayerDefs
section

open scoped NumberField Pointwise Classical Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A NumberField PolarisedDeformation.GreenbergWilesCohomology PolarisedDeformation.GreenbergWilesCohomology.SplittingFieldTranslation

noncomputable section
namespace FramedDeformation.GreenbergWiles₄

theorem datEx_holds : DatEx := KummerDataExistence.datEx

theorem kumEx_holds : ExistsKummerData := KummerDataExistence.kumEx

theorem chiVal_holds : ChiVal := by
  intro l N E O P hP φ τ χJ χ u M _ Φ m c' hF hOut hloc hfr h hm hχ hK
  have := hP
  have hl := E.prime
  have : NeZero (l ^ (N + 2)) := ⟨pow_ne_zero _ hl.ne_zero⟩
  obtain ⟨α, a, b, y, h1, h2, h3, h4⟩ := hK
  obtain ⟨z, f, hf, ha, hb⟩ := KummerValueEquations.core hF (U.off hP hOut) h c' hχ a b y h3 h4
  have hst : E.p φ • IsPerfectModEll.ptK E P hP = IsPerfectModEll.ptK E P hP := by
    have : E.p φ ∈ MulAction.stabilizer E.Γ (IsPerfectModEll.ptK E P hP) := by
      rw [h.stab]; exact Subgroup.mem_zpowers _
    exact this
  have hov : PlaceLiesOverAlong₂ (E.p φ).1.toRingHom (IsPerfectModEll.ptK E P hP) (IsPerfectModEll.ptK E P hP) := by
    have := IsPerfectModEll.ovS E (E.p φ) (IsPerfectModEll.ptK E P hP)
    rwa [hst] at this
  obtain ⟨x, hx⟩ := PlaceApproxCongruences.approx (IsPerfectModEll.ptK E P hP) z
  obtain ⟨hA, hB⟩ := PlaceApproxCongruences.valuation_congruences_of_approximation (IsPerfectModEll.ptK E P hP) hf hov (l ^ N) a.val b.val x z ha hb hx
  have hwp : placeUnderMaximalIdeal₃ E.K P = IsPerfectModEll.ptK E P hP := IsDedekindDomain.HeightOneSpectrum.ext rfl
  rw [← hwp] at hA hB
  have hr : ((l ^ N : ℕ) : Zb) ∉ P := fun hm => by
    rw [Nat.cast_pow] at hm
    exact E.ell P hP hOut (Ideal.IsPrime.mem_of_pow_mem inferInstance _ hm)
  have hD : (φ : G) ∈ Dec P := (WeilDeligneTheory.frob_loc hfr).1
  have hμ : ∀ z : Qb, z ^ (l ^ N) = 1 → (φ : G) z = z := fun z hz =>
    mem_Gal_cyc.1 (hloc ⟨hD, φ.2⟩) z (by rw [pow_add, pow_mul, hz, one_pow])
  set α' : Qb := ((Additive.toMul α : Qbˣ) : Qb) with hα'
  have α0 : α' ≠ 0 := Units.ne_zero _
  have x0 : (((x : E.K)) : Qb) ≠ 0 := by
    intro e
    exact x.ne_zero (Subtype.ext e)
  have hαa : α' ^ (l ^ N) = (((a.val : E.K)) : Qb) := by
    have := congrArg (fun ω : Additive Qbˣ => ((Additive.toMul ω : Qbˣ) : Qb)) h1
    simp only [toMul_nsmul, Units.val_pow_eq_pow_val] at this
    exact this
  have hψ : ((Additive.toMul (Φ φ m) : Qbˣ) : Qb) = (φ : G) α' / α' * (((b.val : E.K)) : Qb) := by
    rw [h2, sub_eq_add_neg]
    change ((Additive.toMul (φ • α) * (Additive.toMul α)⁻¹ * Additive.toMul (kap E b) : Qbˣ) : Qb) = _
    rw [Units.val_mul, Units.val_mul, Units.val_inv_eq_inv_val, smul_val, kap_val, div_eq_mul_inv]
  have hpow : ((Additive.toMul (Φ φ m) : Qbˣ) : Qb) ^ (l ^ N) = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← toMul_nsmul, ← map_nsmul, hm, map_zero]; rfl
  have hAc : (((((a.val : E.K) / (x : E.K) ^ (l ^ N)) : E.K)) : Qb) = (α' / ((x : E.K) : Qb)) ^ (l ^ N) := by
    have e : (((((a.val : E.K) / (x : E.K) ^ (l ^ N)) : E.K)) : Qb) =
        E.K.val ((a.val : E.K) / (x : E.K) ^ (l ^ N)) := rfl
    rw [e, map_div₀, map_pow, div_pow, hαa]; rfl
  have hBc : ((((b.val : E.K) * (E.p φ).1.toRingHom (x : E.K) / (x : E.K) : E.K)) : Qb) =
      (((b.val : E.K)) : Qb) * (φ : G) ((x : E.K) : Qb) / ((x : E.K) : Qb) := by
    have e : ((((b.val : E.K) * (E.p φ).1.toRingHom (x : E.K) / (x : E.K) : E.K)) : Qb) =
        E.K.val ((b.val : E.K) * (E.p φ).1.toRingHom (x : E.K) / (x : E.K)) := rfl
    rw [e, map_div₀, map_mul]; rfl
  have hfin : (φ : G) ((α' / ((x : E.K) : Qb))) / (α' / ((x : E.K) : Qb)) *
      (((b.val : E.K) * (E.p φ).1.toRingHom (x : E.K) / (x : E.K) : E.K) : Qb) =
      ((Additive.toMul (Φ φ m) : Qbˣ) : Qb) := by
    have g0 : (φ : G) ((x : E.K) : Qb) ≠ 0 := by simp [x0]
    rw [hBc, hψ, map_div₀]
    field_simp
  have key := OneUnitsKummerFrobenius.key (k := E.K) (P := P) hr hA hB (α := α' / ((x : E.K) : Qb)) hAc.symm
    (div_ne_zero α0 x0) hD hμ (by rw [hfin]; exact hpow)
  rw [hfin] at key
  exact Additive.toMul.injective (Units.ext key)

end FramedDeformation.GreenbergWiles₄

end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing MvPolynomial

noncomputable section
namespace FramedDeformation.LoEq
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ} {ι : Type}

abbrev CoordinateIndex₃ (ι : Type) (m : ℕ) : Type := ι × G × (Fin m ⊕ Fin m) × (Fin m ⊕ Fin m)
def xm (E : Cf l) (v : ι) (g : G) : BlockMatrix₃ m (MvPolynomial (CoordinateIndex₃ ι m) (OE E)) := Matrix.of fun i j => X (v, g, i, j)
def pm {A : Type} (y : CoordinateIndex₃ ι m → A) (v : ι) (g : G) : BlockMatrix₃ m A := Matrix.of fun i j => y (v, g, i, j)

def eqs (pol : Prop) (L : Fld) (a : G → OE E) (D : ι → Subgroup G) : Set (MvPolynomial (CoordinateIndex₃ ι m) (OE E)) :=
  {p | ∃ v, (∃ g ∈ D v, ∃ h ∈ D v, ∃ i j, p = (xm E v (g * h) - xm E v g * xm E v h : BlockMatrix₃ m (MvPolynomial (CoordinateIndex₃ ι m) (OE E))) i j) ∨
    (∃ i j, p = (xm E v 1 - 1) i j) ∨
    (∃ g ∈ D v, g ∈ Gal L ∧ ∃ i j, p = xm E v g (Sum.inl i) (Sum.inr j) ∨ p = xm E v g (Sum.inr i) (Sum.inl j)) ∨
    (∃ g ∈ D v, g ∉ Gal L ∧ ∃ i j, p = xm E v g (Sum.inl i) (Sum.inl j) ∨ p = xm E v g (Sum.inr i) (Sum.inr j)) ∨
    (pol ∧ ∃ g ∈ D v, ∃ i j, p = (xm E v g * SplitSymmetricForm m _ * (xm E v g)ᵀ - a g • SplitSymmetricForm m _ : BlockMatrix₃ m (MvPolynomial (CoordinateIndex₃ ι m) (OE E))) i j) ∨
    (∃ g ∉ D v, ∃ i j, p = (xm E v g - 1) i j)}

abbrev FiniteRatExtension : Type := {N : Fld // FiniteDimensional ℚ N}
def ceq (E : Cf l) (D : ι → Subgroup G) (N : FiniteRatExtension) : Set (MvPolynomial (CoordinateIndex₃ ι m) (OE E)) :=
  {p | ∃ v, ∃ g ∈ D v, g ∈ Gal N.1 ∧ ∃ i j, p = (xm E v g - 1) i j}
def base (r₀ : G → BlockMatrix₃ m (OE E)) (D : ι → Subgroup G) (c : CoordinateIndex₃ ι m) : OE E :=
  if c.2.1 ∈ D c.1 then r₀ c.2.1 c.2.2.1 c.2.2.2 else (1 : BlockMatrix₃ m (OE E)) c.2.2.1 c.2.2.2

section
variable {A : Type} [CommRing A] [Algebra (OE E) A] (y : CoordinateIndex₃ ι m → A)

theorem genericMatrix_map_aeval (v : ι) (g : G) : (xm E v g).map (aeval y) = pm y v g := by
  ext i j; simp [xm, pm]

theorem ent (Q : BlockMatrix₃ m (MvPolynomial (CoordinateIndex₃ ι m) (OE E))) (i j) :
    aeval y (Q i j) = (aeval y).mapMatrix Q i j := rfl

theorem map_J : (aeval y).mapMatrix (SplitSymmetricForm m (MvPolynomial (CoordinateIndex₃ ι m) (OE E))) = SplitSymmetricForm m A := by
  ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [SplitSymmetricForm, Matrix.one_apply]

theorem map_one' (i j : Fin m ⊕ Fin m) :
    algebraMap (OE E) A ((1 : BlockMatrix₃ m (OE E)) i j) = (1 : BlockMatrix₃ m A) i j := by
  simp only [Matrix.one_apply]; split_ifs <;> simp

end
end FramedDeformation.LoEq
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing MvPolynomial FramedDeformation.LoEq

noncomputable section
namespace FramedDeformation.LoGh
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ} {ι : Type}
variable {A : Type} [CommRing A] [Algebra (OE E) A] (y : CoordinateIndex₃ ι m → A)

theorem mapMatrix_aeval_genericMatrix (v : ι) (g : G) : (aeval y).mapMatrix (xm E v g) = pm y v g := genericMatrix_map_aeval y v g

theorem mapMatrix_aeval_genericMatrix_mul_sub (v : ι) (g h : G) : (aeval y).mapMatrix (xm E v (g * h) - xm E v g * xm E v h) =
    pm y v (g * h) - pm y v g * pm y v h := by
  rw [map_sub, map_mul, mapMatrix_aeval_genericMatrix, mapMatrix_aeval_genericMatrix, mapMatrix_aeval_genericMatrix]

theorem mapMatrix_aeval_genericMatrix_one_sub_one (v : ι) : (aeval y).mapMatrix (xm E v 1 - 1) = pm y v 1 - 1 := by
  rw [map_sub, map_one, mapMatrix_aeval_genericMatrix]

theorem mapMatrix_aeval_genericMatrix_sub_one (v : ι) (g : G) : (aeval y).mapMatrix (xm E v g - 1) = pm y v g - 1 := by
  rw [map_sub, map_one, mapMatrix_aeval_genericMatrix]

theorem mapMatrix_aeval_similitude_relation (v : ι) (g : G) (c : OE E) : (aeval y).mapMatrix
    (xm E v g * SplitSymmetricForm m _ * (xm E v g)ᵀ - c • SplitSymmetricForm m _ : BlockMatrix₃ m (MvPolynomial (CoordinateIndex₃ ι m) (OE E))) =
    pm y v g * SplitSymmetricForm m A * (pm y v g)ᵀ - algebraMap _ A c • SplitSymmetricForm m A := by
  rw [map_sub, map_mul, map_mul, map_smul, map_J, mapMatrix_aeval_genericMatrix, AlgHom.mapMatrix_apply, Matrix.transpose_map,
    ← AlgHom.mapMatrix_apply, mapMatrix_aeval_genericMatrix, algebraMap_smul]

theorem zero_of {Q : BlockMatrix₃ m (MvPolynomial (CoordinateIndex₃ ι m) (OE E))} (h : ∀ i j, aeval y (Q i j) = 0) :
    (aeval y).mapMatrix Q = 0 := by
  ext i j; exact h i j

theorem toBlocks_inl_inr_eq_zero_iff {M : BlockMatrix₃ m A} : M.toBlocks₁₂ = 0 ↔ ∀ i j, M (Sum.inl i) (Sum.inr j) = 0 := by
  constructor
  · intro h i j; have := congrFun (congrFun h i) j; simpa [Matrix.toBlocks₁₂] using this
  · intro h; ext i j; simp [Matrix.toBlocks₁₂, h]
theorem toBlocks_inr_inl_eq_zero_iff {M : BlockMatrix₃ m A} : M.toBlocks₂₁ = 0 ↔ ∀ i j, M (Sum.inr i) (Sum.inl j) = 0 := by
  constructor
  · intro h i j; have := congrFun (congrFun h i) j; simpa [Matrix.toBlocks₂₁] using this
  · intro h; ext i j; simp [Matrix.toBlocks₂₁, h]
theorem toBlocks_inl_inl_eq_zero_iff {M : BlockMatrix₃ m A} : M.toBlocks₁₁ = 0 ↔ ∀ i j, M (Sum.inl i) (Sum.inl j) = 0 := by
  constructor
  · intro h i j; have := congrFun (congrFun h i) j; simpa [Matrix.toBlocks₁₁] using this
  · intro h; ext i j; simp [Matrix.toBlocks₁₁, h]
theorem toBlocks_inr_inr_eq_zero_iff {M : BlockMatrix₃ m A} : M.toBlocks₂₂ = 0 ↔ ∀ i j, M (Sum.inr i) (Sum.inr j) = 0 := by
  constructor
  · intro h i j; have := congrFun (congrFun h i) j; simpa [Matrix.toBlocks₂₂] using this
  · intro h; ext i j; simp [Matrix.toBlocks₂₂, h]

theorem aeval_xm_eq_pm (v : ι) (g : G) (i j) : aeval y (xm E v g i j) = pm y v g i j := by
  simp [xm, pm]

end FramedDeformation.LoGh
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing MvPolynomial FramedDeformation.LoEq FramedDeformation.LoGh

noncomputable section
namespace FramedDeformation.LoIff
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ} {ι : Type}
variable {A : Type} [CommRing A] [Algebra (OE E) A]

theorem equations_iff₂ (pol : Prop) (L : Fld) (a : G → OE E) (D : ι → Subgroup G) (y : CoordinateIndex₃ ι m → A) :
    (∀ p ∈ eqs (m := m) pol L a D, aeval y p = 0) ↔ ∀ v, IsBlockInducedHom pol L (D v)
      (fun g => algebraMap (OE E) A (a g)) (pm y v) ∧ ∀ g ∉ D v, pm y v g = 1 := by
  constructor
  · intro h v
    have z : ∀ Q : BlockMatrix₃ m (MvPolynomial (CoordinateIndex₃ ι m) (OE E)), (∀ i j, Q i j ∈ eqs pol L a D) →
        (aeval y).mapMatrix Q = 0 := fun Q hQ => zero_of y fun i j => h _ (hQ i j)
    refine ⟨⟨fun g hg k hk => ?_, ?_, fun g hg hL => ?_, fun g hg hL => ?_, fun hp g hg => ?_⟩, fun g hg => ?_⟩
    · have := z _ fun i j => ⟨v, Or.inl ⟨g, hg, k, hk, i, j, rfl⟩⟩
      rw [mapMatrix_aeval_genericMatrix_mul_sub] at this; exact sub_eq_zero.1 this
    · have := z _ fun i j => ⟨v, Or.inr (Or.inl ⟨i, j, rfl⟩)⟩
      rw [mapMatrix_aeval_genericMatrix_one_sub_one] at this; exact sub_eq_zero.1 this
    · refine ⟨toBlocks_inl_inr_eq_zero_iff.2 fun i j => ?_, toBlocks_inr_inl_eq_zero_iff.2 fun i j => ?_⟩
      · rw [← aeval_xm_eq_pm (E := E)]; exact h _ ⟨v, Or.inr (Or.inr (Or.inl ⟨g, hg, hL, i, j, Or.inl rfl⟩))⟩
      · rw [← aeval_xm_eq_pm (E := E)]; exact h _ ⟨v, Or.inr (Or.inr (Or.inl ⟨g, hg, hL, i, j, Or.inr rfl⟩))⟩
    · refine ⟨toBlocks_inl_inl_eq_zero_iff.2 fun i j => ?_, toBlocks_inr_inr_eq_zero_iff.2 fun i j => ?_⟩
      · rw [← aeval_xm_eq_pm (E := E)]; exact h _ ⟨v, Or.inr (Or.inr (Or.inr (Or.inl ⟨g, hg, hL, i, j, Or.inl rfl⟩)))⟩
      · rw [← aeval_xm_eq_pm (E := E)]; exact h _ ⟨v, Or.inr (Or.inr (Or.inr (Or.inl ⟨g, hg, hL, i, j, Or.inr rfl⟩)))⟩
    · have := z _ fun i j => ⟨v, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hp, g, hg, i, j, rfl⟩))))⟩
      rw [mapMatrix_aeval_similitude_relation] at this; exact sub_eq_zero.1 this
    · have := z _ fun i j => ⟨v, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨g, hg, i, j, rfl⟩))))⟩
      rw [mapMatrix_aeval_genericMatrix_sub_one] at this; exact sub_eq_zero.1 this
  · rintro h p ⟨v, ⟨g, hg, k, hk, i, j, rfl⟩ | ⟨i, j, rfl⟩ | ⟨g, hg, hL, i, j, rfl | rfl⟩ |
      ⟨g, hg, hL, i, j, rfl | rfl⟩ | ⟨hp, g, hg, i, j, rfl⟩ | ⟨g, hg, i, j, rfl⟩⟩
    · rw [ent, mapMatrix_aeval_genericMatrix_mul_sub, (h v).1.hom g hg k hk, sub_self]; rfl
    · rw [ent, mapMatrix_aeval_genericMatrix_one_sub_one, (h v).1.one, sub_self]; rfl
    · rw [aeval_xm_eq_pm]; exact toBlocks_inl_inr_eq_zero_iff.1 ((h v).1.ev g hg hL).1 i j
    · rw [aeval_xm_eq_pm]; exact toBlocks_inr_inl_eq_zero_iff.1 ((h v).1.ev g hg hL).2 i j
    · rw [aeval_xm_eq_pm]; exact toBlocks_inl_inl_eq_zero_iff.1 ((h v).1.od g hg hL).1 i j
    · rw [aeval_xm_eq_pm]; exact toBlocks_inr_inr_eq_zero_iff.1 ((h v).1.od g hg hL).2 i j
    · rw [ent, mapMatrix_aeval_similitude_relation, (h v).1.orth hp g hg, sub_self]; rfl
    · rw [ent, mapMatrix_aeval_genericMatrix_sub_one, (h v).2 g hg, sub_self]; rfl

end FramedDeformation.LoIff
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing MvPolynomial FramedDeformation.LoEq FramedDeformation.LoGh FramedDeformation.LoIff

noncomputable section
namespace FramedDeformation.LoSol
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ} {ι : Type}

theorem fin_sup [Fintype ι] (f : ι → Fld) (hf : ∀ v, FiniteDimensional ℚ (f v)) :
    ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ v, Gal N ≤ Gal (f v) := by
  have : ∀ s : Finset ι, ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ v ∈ s, Gal N ≤ Gal (f v) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨⊥, inferInstance, by simp⟩
    | insert a s _ ih =>
      obtain ⟨N, hN, h⟩ := ih
      refine ⟨N ⊔ f a, fd_sup hN (hf a), fun v hv => ?_⟩
      rcases Finset.mem_insert.1 hv with rfl | hv
      · exact Gal_sup_le_right
      · exact Gal_sup_le_left.trans (h v hv)
  obtain ⟨N, hN, h⟩ := this Finset.univ
  exact ⟨N, hN, fun v => h v (Finset.mem_univ v)⟩

abbrev LiftSolutionSet (pol : Prop) (L : Fld) (a : G → OE E) (r₀ : G → BlockMatrix₃ m (OE E)) (D : ι → Subgroup G) (A : CompleteNoetherianLocalAlgebra E) :
    Set (CoordinateIndex₃ ι m → A.R) := Sol (base r₀ D) (eqs pol L a D) (ceq E D) A

theorem sol_iff [Fintype ι] (pol : Prop) (L : Fld) (a : G → OE E) (r₀ : G → BlockMatrix₃ m (OE E))
    (D : ι → Subgroup G) (A : CompleteNoetherianLocalAlgebra E) (y : CoordinateIndex₃ ι m → A.R) : y ∈ LiftSolutionSet pol L a r₀ D A ↔
      ∀ v, IsContinuousLift pol L a r₀ (D v) A (pm y v) ∧ ∀ g ∉ D v, pm y v g = 1 := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    have e := (equations_iff₂ pol L a D y).1 h2
    intro v
    refine ⟨⟨(e v).1, fun K => ?_, fun g hg i j => ?_⟩, (e v).2⟩
    · obtain ⟨N, hN⟩ := h3 K
      refine ⟨N.1, N.2, fun g hg hgN i j => ?_⟩
      have := hN _ ⟨v, g, hg, hgN, i, j, rfl⟩
      rwa [ent, mapMatrix_aeval_genericMatrix_sub_one] at this
    · simpa [base, hg, pm] using h1 (v, g, i, j)
  · intro h
    refine ⟨fun c => ?_, (equations_iff₂ pol L a D y).2 fun v => ⟨(h v).1.gh, (h v).2⟩, fun K => ?_⟩
    · obtain ⟨v, g, i, j⟩ := c
      by_cases hg : g ∈ D v
      · simpa [base, hg, pm] using (h v).1.red g hg i j
      · have e : y (v, g, i, j) = (1 : BlockMatrix₃ m A.R) i j := by
          have := congrFun (congrFun ((h v).2 g hg) i) j
          simpa [pm] using this
        simp only [base, hg, if_false, e, map_one', sub_self]
        exact zero_mem _
    · choose N hN hc using fun v => (h v).1.cont K
      obtain ⟨N0, f0, hle⟩ := fin_sup N hN
      refine ⟨⟨N0, f0⟩, ?_⟩
      rintro p ⟨v, g, hg, hgN, i, j, rfl⟩
      rw [ent, mapMatrix_aeval_genericMatrix_sub_one]
      exact hc v g hg (hle v hgN) i j

end FramedDeformation.LoSol
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation.NearIdentityMatrixPowers
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ}

def un {M : Type} [Monoid M] (H : Subgroup G) (r : G → M) (hr : IsHom H r) (h1 : r 1 = 1) (g : G) : Mˣ :=
  if hg : g ∈ H then
    ⟨r g, r g⁻¹, by rw [← hr g hg _ (inv_mem hg), mul_inv_cancel, h1],
      by rw [← hr _ (inv_mem hg) g hg, inv_mul_cancel, h1]⟩
  else 1

theorem coe_unitHom_apply_of_mem {M : Type} [Monoid M] {H : Subgroup G} {r : G → M} (hr : IsHom H r) (h1 : r 1 = 1)
    {g : G} (hg : g ∈ H) : (un H r hr h1 g : M) = r g := by
  simp [un, hg]

theorem hom_property {M : Type} [Monoid M] {H : Subgroup G} {r : G → M} (hr : IsHom H r) (h1 : r 1 = 1) :
    IsHom H (un H r hr h1) := by
  intro g hg k hk
  ext
  rw [Units.val_mul, coe_unitHom_apply_of_mem hr h1 hg, coe_unitHom_apply_of_mem hr h1 hk, coe_unitHom_apply_of_mem hr h1 (mul_mem hg hk), hr g hg k hk]

theorem l_zero (A : CompleteNoetherianLocalAlgebra E) (hl : lam A = ⊥) : (l : A.R) = 0 := by
  have := PolarisedDeformation.ca1.l_lam (A := A)
  rwa [hl, Ideal.mem_bot] at this

theorem sq_zero (A : CompleteNoetherianLocalAlgebra E) (h2 : maximalIdeal A.R ^ 2 = ⊥) (X : BlockMatrix₃ m A.R)
    (hX : ∀ i j, X i j ∈ maximalIdeal A.R) : X * X = 0 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  have : X i k * X k j ∈ maximalIdeal A.R ^ 2 := by
    rw [pow_two]; exact Ideal.mul_mem_mul (hX i k) (hX k j)
  rwa [h2, Ideal.mem_bot] at this

theorem pow_eq {A : Type} [CommRing A] (X : BlockMatrix₃ m A) (hXX : X * X = 0) (n : ℕ) :
    (1 + X) ^ n = 1 + n • X := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, add_mul, one_mul, mul_add, mul_one, smul_mul_assoc, hXX, smul_zero, add_zero,
      succ_nsmul]
    abel

theorem pow_l (A : CompleteNoetherianLocalAlgebra E) (h2 : maximalIdeal A.R ^ 2 = ⊥) (hl : lam A = ⊥) (M : BlockMatrix₃ m A.R)
    (hM : ∀ i j, (M - 1) i j ∈ maximalIdeal A.R) : M ^ l = 1 := by
  have e : M = 1 + (M - 1) := by abel
  rw [e, pow_eq _ (sq_zero A h2 _ hM)]
  have : l • (M - 1) = 0 := by
    ext i j
    rw [Matrix.smul_apply, nsmul_eq_mul, l_zero A hl, zero_mul, Matrix.zero_apply]
  rw [this, add_zero]

end FramedDeformation.NearIdentityMatrixPowers
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing FramedDeformation.LoEq FramedDeformation.LoSol FramedDeformation.NearIdentityMatrixPowers

noncomputable section
namespace FramedDeformation.LocalReductionAgreement
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ} {ι : Type} [Fintype ι]
variable {pol : Prop} {L : Fld} {a : G → OE E} {r₀ : G → BlockMatrix₃ m (OE E)} {D : ι → Subgroup G}

theorem red_one (A : CompleteNoetherianLocalAlgebra E) {N₀ : Fld}
    (hN₀ : ∀ v, ∀ g ∈ D v, g ∈ Gal N₀ → ∀ i j, ‖(((r₀ g - 1) i j : OE E) : Ql l)‖ < 1)
    {y : CoordinateIndex₃ ι m → A.R} (hy : y ∈ LiftSolutionSet pol L a r₀ D A) {v : ι} {g : G} (hg : g ∈ D v) (hgN : g ∈ Gal N₀)
    (i j) : (pm y v g - 1) i j ∈ maximalIdeal A.R := by
  have h1 := (((sol_iff pol L a r₀ D A y).1 hy) v).1.red g hg i j
  have h2 := A.lam _ (hN₀ v g hg hgN i j)
  have : (pm y v g - 1) i j = (pm y v g i j - algebraMap _ A.R (r₀ g i j)) +
      algebraMap _ A.R ((r₀ g - 1) i j) := by
    rw [Matrix.sub_apply, Matrix.sub_apply, map_sub, map_one']; ring
  rw [this]; exact add_mem h1 h2

theorem agree (A : CompleteNoetherianLocalAlgebra E) (h2 : maximalIdeal A.R ^ 2 = ⊥) (hl : lam A = ⊥) {N₀ : Fld}
    (hN₀ : ∀ v, ∀ g ∈ D v, g ∈ Gal N₀ → ∀ i j, ‖(((r₀ g - 1) i j : OE E) : Ql l)‖ < 1)
    (Γ : ι → Finset G) (hΓ : ∀ v, (∀ γ ∈ Γ v, γ ∈ D v) ∧ ∀ (Q : Type) [Group Q] (f : G → Q),
      IsHom (D v) f → Sm (D v) f → (∀ g ∈ D v, g ∈ Gal N₀ → ∃ a : ℕ, f g ^ l ^ a = 1) →
      ∀ g ∈ D v, f g ∈ Subgroup.closure (f '' Γ v))
    {x x' : CoordinateIndex₃ ι m → A.R} (hx : x ∈ LiftSolutionSet pol L a r₀ D A) (hx' : x' ∈ LiftSolutionSet pol L a r₀ D A)
    (e : ∀ v, ∀ γ ∈ Γ v, pm x v γ = pm x' v γ) : x = x' := by
  have sx := (sol_iff pol L a r₀ D A x).1 hx
  have sx' := (sol_iff pol L a r₀ D A x').1 hx'
  have key : ∀ v, ∀ g ∈ D v, pm x v g = pm x' v g := by
    intro v
    let r : G → BlockMatrix₃ m A.R × BlockMatrix₃ m A.R := fun g => (pm x v g, pm x' v g)
    have hr : IsHom (D v) r := fun g hg k hk =>
      Prod.ext ((sx v).1.gh.hom g hg k hk) ((sx' v).1.gh.hom g hg k hk)
    have h1 : r 1 = 1 := Prod.ext (sx v).1.gh.one (sx' v).1.gh.one
    let S : Subgroup (BlockMatrix₃ m A.R × BlockMatrix₃ m A.R)ˣ :=
      MonoidHom.eqLocus (Units.map (MonoidHom.fst _ _)) (Units.map (MonoidHom.snd _ _))
    have memS : ∀ u : (BlockMatrix₃ m A.R × BlockMatrix₃ m A.R)ˣ, u ∈ S ↔ u.val.1 = u.val.2 :=
      fun u => by show Units.map _ u = Units.map _ u ↔ _; rw [Units.ext_iff]; rfl
    have sm : Sm (D v) (un (D v) r hr h1) := by
      obtain ⟨N1, f1, c1⟩ := (sx v).1.cont 2
      obtain ⟨N2, f2, c2⟩ := (sx' v).1.cont 2
      refine ⟨N1 ⊔ N2, fd_sup f1 f2, fun g hg hgN => ?_⟩
      have one : ∀ {M : BlockMatrix₃ m A.R}, (∀ i j, (M - 1) i j ∈ maximalIdeal A.R ^ 2) → M = 1 := fun hM => by
        rw [← sub_eq_zero]; ext i j; have := hM i j; rwa [h2, Ideal.mem_bot] at this
      apply Units.ext
      rw [coe_unitHom_apply_of_mem hr h1 hg, Units.val_one]
      exact Prod.ext (one (c1 g hg (Gal_sup_le_left hgN))) (one (c2 g hg (Gal_sup_le_right hgN)))
    have tor : ∀ g ∈ D v, g ∈ Gal N₀ → ∃ a : ℕ, un (D v) r hr h1 g ^ l ^ a = 1 := by
      intro g hg hgN
      refine ⟨1, ?_⟩
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, coe_unitHom_apply_of_mem hr h1 hg, pow_one, Units.val_one]
      exact Prod.ext (by rw [Prod.pow_fst]; exact pow_l A h2 hl _ (red_one A hN₀ hx hg hgN))
        (by rw [Prod.pow_snd]; exact pow_l A h2 hl _ (red_one A hN₀ hx' hg hgN))
    intro g hg
    have hc := (hΓ v).2 _ (un (D v) r hr h1) (hom_property hr h1) sm tor g hg
    have hle : Subgroup.closure (un (D v) r hr h1 '' Γ v) ≤ S := by
      rw [Subgroup.closure_le]
      rintro _ ⟨γ, hγ, rfl⟩
      rw [SetLike.mem_coe, memS, coe_unitHom_apply_of_mem hr h1 ((hΓ v).1 γ hγ)]
      exact e v γ hγ
    have := (memS _).1 (hle hc)
    rwa [coe_unitHom_apply_of_mem hr h1 hg] at this
  funext c
  obtain ⟨v, g, i, j⟩ := c
  by_cases hg : g ∈ D v
  · have := congrFun (congrFun (key v g hg) i) j
    simpa [pm] using this
  · have a1 := congrFun (congrFun ((sx v).2 g hg) i) j
    have a2 := congrFun (congrFun ((sx' v).2 g hg) i) j
    simp only [pm, Matrix.of_apply] at a1 a2
    rw [a1, a2]

end FramedDeformation.LocalReductionAgreement
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing FramedDeformation.LoEq FramedDeformation.LoSol FramedDeformation.LocalReductionAgreement

noncomputable section
namespace FramedDeformation.LoFin
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ} {ι : Type} [Fintype ι]

theorem fin_sol (fd : FiniteDimensional ℚ_[l] E) (pol : Prop) (L : Fld) (a : G → OE E)
    (r₀ : G → BlockMatrix₃ m (OE E)) (D : ι → Subgroup G) (h : ∀ v, Good l (D v) ∧ IsIntegralLift pol L a r₀ (D v) r₀) :
    ∃ hh : ℕ, ∀ A : CompleteNoetherianLocalAlgebra E, maximalIdeal A.R ^ 2 = ⊥ → lam A = ⊥ →
      Nat.card A.R = Nat.card (rs E).range ^ 2 →
      (LiftSolutionSet pol L a r₀ D A).Finite ∧ (LiftSolutionSet pol L a r₀ D A).ncard ≤ Nat.card (rs E).range ^ hh := by
  choose N hN hc using fun v => (h v).2.cont (1 / 2) (by norm_num)
  obtain ⟨N0, f0, hle⟩ := fin_sup N hN
  have hN₀ : ∀ v, ∀ g ∈ D v, g ∈ Gal N0 → ∀ i j, ‖(((r₀ g - 1) i j : OE E) : Ql l)‖ < 1 :=
    fun v g hg hgN i j => (hc v g hg (hle v hgN) i j).trans_lt (by norm_num)
  choose Γ hΓ using fun v => (h v).1.2 N0 f0
  let W := Σ v, (Γ v) × (Fin m ⊕ Fin m) × (Fin m ⊕ Fin m)
  refine ⟨2 * Nat.card W, fun A h2 hl hc2 => ?_⟩
  let ρ : (CoordinateIndex₃ ι m → A.R) → (W → A.R) := fun y w => y (w.1, w.2.1.1, w.2.2.1, w.2.2.2)
  have inj : Set.InjOn ρ (LiftSolutionSet pol L a r₀ D A) := fun x hx x' hx' he =>
    agree A h2 hl hN₀ Γ hΓ hx hx' fun v γ hγ => by ext i j; exact congrFun he ⟨v, ⟨γ, hγ⟩, i, j⟩
  haveI : Finite (rs E).range := (oEx l E fd).1
  haveI : Finite A.R := Nat.finite_of_card_ne_zero (by rw [hc2]; exact pow_ne_zero _ Nat.card_pos.ne')
  refine ⟨Set.Finite.of_finite_image (Set.toFinite _) inj, ?_⟩
  rw [← Set.ncard_image_of_injOn inj]
  calc _ ≤ (Set.univ : Set (W → A.R)).ncard := Set.ncard_le_ncard (Set.subset_univ _)
    _ = _ := by rw [Set.ncard_univ, Nat.card_fun, hc2, ← pow_mul]

end FramedDeformation.LoFin
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A PolarisedDeformation IsLocalRing MvPolynomial FramedDeformation.LoEq FramedDeformation.LoGh FramedDeformation.LoIff FramedDeformation.LoSol

noncomputable section
namespace FramedDeformation.LoNe
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ} {ι : Type}

theorem gHom_congr_of_eqOn {A : Type} [CommRing A] {pol : Prop} {L : Fld} {H : Subgroup G} {a : G → A}
    {r r' : G → BlockMatrix₃ m A} (h : IsBlockInducedHom pol L H a r) (e : ∀ g ∈ H, r' g = r g) : IsBlockInducedHom pol L H a r' where
  hom g hg k hk := by rw [e _ (mul_mem hg hk), e g hg, e k hk]; exact h.hom g hg k hk
  one := by rw [e 1 (one_mem _)]; exact h.one
  ev g hg hL := by rw [e g hg]; exact h.ev g hg hL
  od g hg hL := by rw [e g hg]; exact h.od g hg hL
  orth hp g hg := by rw [e g hg]; exact h.orth hp g hg

theorem pm_base_eq (r₀ : G → BlockMatrix₃ m (OE E)) (D : ι → Subgroup G) (v : ι) :
    (∀ g ∈ D v, pm (base r₀ D) v g = r₀ g) ∧ ∀ g ∉ D v, pm (base r₀ D) v g = 1 := by
  refine ⟨fun g hg => ?_, fun g hg => ?_⟩ <;> ext i j <;> simp [pm, base, hg]

theorem base_satisfies_eqs (pol : Prop) (L : Fld) (a : G → OE E) (r₀ : G → BlockMatrix₃ m (OE E)) (D : ι → Subgroup G)
    (h : ∀ v, IsBlockInducedHom pol L (D v) a r₀) : ∀ p ∈ eqs (m := m) pol L a D, aeval (base r₀ D) p = 0 := by
  refine (equations_iff₂ pol L a D (base r₀ D)).2 fun v => ⟨gHom_congr_of_eqOn ?_ (pm_base_eq r₀ D v).1, (pm_base_eq r₀ D v).2⟩
  simpa using h v

theorem exists_pt [Fintype ι] (fd : FiniteDimensional ℚ_[l] E) (pol : Prop) (L : Fld) (a : G → OE E)
    (r₀ : G → BlockMatrix₃ m (OE E)) (D : ι → Subgroup G) (h : ∀ v, IsIntegralLift pol L a r₀ (D v) r₀) :
    ∃ A : CompleteNoetherianLocalAlgebra E, (LiftSolutionSet pol L a r₀ D A).Nonempty := by
  let S := integersCompleteLocal E fd
  let A := quotientCompleteLocal S (maximalIdeal S.R) le_rfl
  have hA : maximalIdeal A.R = ⊥ := by rw [quot_max]; exact Ideal.map_quotient_self _
  let φ := Algebra.ofId (OE E) A.R
  refine ⟨A, fun c => φ (base r₀ D c), fun c => by simp [φ], fun p hp => ?_, fun K => ?_⟩
  · rw [← comp_aeval_apply, base_satisfies_eqs pol L a r₀ D (fun v => (h v).gh) p hp, map_zero]
  · choose N hN hc using fun v => (h v).cont (1 / 2) (by norm_num)
    obtain ⟨N0, f0, hle⟩ := fin_sup N hN
    refine ⟨⟨N0, f0⟩, ?_⟩
    rintro p ⟨v, g, hg, hgN, i, j, rfl⟩
    rw [← comp_aeval_apply, ent, mapMatrix_aeval_genericMatrix_sub_one, (pm_base_eq r₀ D v).1 g hg]
    have h1 : ‖(((r₀ g - 1) i j : OE E) : Ql l)‖ < 1 := (hc v g hg (hle v hgN) i j).trans_lt (by norm_num)
    have h2 : φ ((r₀ g - 1) i j) = 0 := by
      have := A.lam _ h1
      rw [hA, Ideal.mem_bot] at this
      simpa [φ] using this
    rw [h2]; exact zero_mem _

end FramedDeformation.LoNe
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField

noncomputable section
namespace FramedDeformation.GoodCyclicDecompGroup

theorem sq_one {F : Fld} {v : InfinitePlace F} {c : G} (h : WeilDeligneTheory.IsConjAt F v c) : c * c = 1 := by
  obtain ⟨φ, -, hφ⟩ := h
  ext z
  apply φ.injective
  change φ (c (c z)) = φ z
  rw [hφ, hφ]; simp

theorem zpow_cases {c g : G} (hc : c * c = 1) (hg : g ∈ Subgroup.zpowers c) : g = 1 ∨ g = c := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hg
  have h2 : c ^ (2 : ℤ) = 1 := by rw [zpow_two]; exact hc
  rw [← Int.emod_add_mul_ediv k 2, zpow_add, zpow_mul, h2, one_zpow, mul_one]
  rcases Int.emod_two_eq_zero_or_one k with h | h <;> rw [h] <;> simp

theorem good_zpowers (l : ℕ) {c : G} (hc : c * c = 1) : Good l (Subgroup.zpowers c) := by
  refine ⟨?_, fun N _ => ⟨{1, c}, ?_, ?_⟩⟩
  · refine Set.Finite.isClosed (Set.Finite.subset (Set.toFinite ({1, c} : Set G)) ?_)
    intro g hg
    rcases zpow_cases hc hg with h | h <;> simp [h]
  · intro γ hγ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hγ
    rcases hγ with h | h <;> subst h
    · exact one_mem _
    · exact Subgroup.mem_zpowers _
  · intro Q _ f _ _ _ g hg
    apply Subgroup.subset_closure
    rcases zpow_cases hc hg with h | h <;> subst h <;> exact Set.mem_image_of_mem f (by simp)

end FramedDeformation.GoodCyclicDecompGroup

end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField FramedDeformation.LoEq FramedDeformation.LoSol FramedDeformation.LoNe FramedDeformation.LoFin

noncomputable section
namespace FramedDeformation.LoMain
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ}

theorem isContinuousLift_congr₂ {pol : Prop} {L : Fld} {a : G → OE E} {r₀ : G → BlockMatrix₃ m (OE E)} {H : Subgroup G}
    {A : CompleteNoetherianLocalAlgebra E} {r r' : G → BlockMatrix₃ m A.R} (h : IsContinuousLift pol L a r₀ H A r) (e : ∀ g ∈ H, r' g = r g) :
    IsContinuousLift pol L a r₀ H A r' where
  gh := gHom_congr_of_eqOn h.gh e
  cont K := by
    obtain ⟨N, hN, c⟩ := h.cont K
    exact ⟨N, hN, fun g hg hgN i j => by rw [e g hg]; exact c g hg hgN i j⟩
  red g hg i j := by rw [e g hg]; exact h.red g hg i j

end FramedDeformation.LoMain

namespace FramedDeformation
open FramedDeformation.LoMain

theorem locEx_holds : FramedDeformation.T.LocEx := by
  intro l _ E m pol L a r₀ ι _ D fd h
  have : Nonempty FiniteRatExtension := ⟨⟨⊥, inferInstance⟩⟩
  obtain ⟨hh, hfin⟩ := fin_sol fd pol L a r₀ D h
  have dir : ∀ n n' : FiniteRatExtension, ∃ n'' : FiniteRatExtension, ceq E D n'' ⊆ ceq (m := m) E D n ∩ ceq E D n' := fun n n' =>
    ⟨⟨n.1 ⊔ n'.1, fd_sup n.2 n'.2⟩, fun p ⟨v, g, hg, hgN, i, j, e⟩ =>
      ⟨⟨v, g, hg, Gal_sup_le_left hgN, i, j, e⟩, ⟨v, g, hg, Gal_sup_le_right hgN, i, j, e⟩⟩⟩
  obtain ⟨R, x, t, hx, -, hu⟩ := repr_holds l E (CoordinateIndex₃ ι m) FiniteRatExtension (base r₀ D) (eqs pol L a D) (ceq E D) hh fd dir
    (exists_pt fd pol L a r₀ D fun v => (h v).2) hfin
  have sx := (sol_iff pol L a r₀ D R x).1 hx
  refine ⟨R, pm x, fun v => (sx v).1, fun A σ hσ => ?_⟩
  let y : CoordinateIndex₃ ι m → A.R := fun c =>
    if c.2.1 ∈ D c.1 then σ c.1 c.2.1 c.2.2.1 c.2.2.2 else (1 : BlockMatrix₃ m A.R) c.2.2.1 c.2.2.2
  have py : ∀ v, ∀ g ∈ D v, pm y v g = σ v g := by intro v g hg; ext i j; simp [pm, y, hg]
  have py' : ∀ v, ∀ g ∉ D v, pm y v g = 1 := by intro v g hg; ext i j; simp [pm, y, hg]
  have hy : y ∈ LiftSolutionSet pol L a r₀ D A :=
    (sol_iff pol L a r₀ D A y).2 fun v => ⟨isContinuousLift_congr₂ (hσ v) (py v), py' v⟩
  obtain ⟨f, hf, huniq⟩ := hu A y hy
  refine ⟨f, fun v g hg => ?_, fun f' hf' => huniq f' ?_⟩
  · rw [← py v g hg]; ext i j
    simpa [pm] using hf (v, g, i, j)
  · intro c
    obtain ⟨v, g, i, j⟩ := c
    by_cases hg : g ∈ D v
    · have := congrFun (congrFun (hf' v g hg) i) j
      simp only [pm, Matrix.map_apply, Matrix.of_apply] at this
      simp [y, hg, this]
    · have := congrFun (congrFun ((sx v).2 g hg) i) j
      simp only [pm, Matrix.of_apply] at this
      simp only [y, hg, if_false, this, Matrix.one_apply]
      split_ifs <;> simp

end FramedDeformation

namespace FramedDeformation
theorem good_decompositionGroup (l : ℕ) [Fact l.Prime] (F : Fld) (T : Finset (Ideal Zb)) (c : InfinitePlace F → Gal F)
    (hF : FiniteDimensional ℚ F) (hT : ∀ P ∈ T, P.IsMaximal) (hc : ∀ v, WeilDeligneTheory.IsConjAt F v (c v))
    (v : FramedPlace F T) : Good l (dgp F T c v) := by
  rcases v with P | v
  · exact LocalLiftingRing.goodLoc l F P.1 (Fact.out) hF (hT P.1 P.2)
  · exact GoodCyclicDecompGroup.good_zpowers l (GoodCyclicDecompGroup.sq_one (hc v))
end FramedDeformation

end
end

import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DiagonalPoints.DeepSubgroups
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.BlockDiagonalBasis
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.BlockCompoundMatrix
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodModules.KernelsAndMinors
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.LiftingRingStatements
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.MaxToDeRham
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffaille.Transport
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodModules.FirstBlockPeriods
section

open PadicHodge

namespace PeriodModule
namespace HodgeTateSpaceEmbedding
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem hodgeTateSpace_eq_of_sameEmbedding {H : Subgroup (Γ p)} (ρ : LRep p n) {γ γ' : Γ p} (hs : Classicality.SameFixedFieldEmbedding H γ γ') (i : ℤ) :
    HodgeTateSpace H ρ γ i = HodgeTateSpace H ρ γ' i := by
  ext x
  exact and_congr_right' (forall₂_congr fun a ha => by rw [hs a ha])

theorem singleEq {H : Subgroup (Γ p)} (ρ : LRep p n) {γ γ' : Γ p} (hs : Classicality.SameFixedFieldEmbedding H γ γ') {u v : ℤ}
    (hu : HasHT H ρ γ {u}) (hv : HasHT H ρ γ' {v}) : u = v := by
  have h1 := hu u
  have h2 := hv u
  rw [hodgeTateSpace_eq_of_sameEmbedding ρ hs u, ← h2, Multiset.count_singleton_self] at h1
  by_contra hne
  rw [Multiset.count_singleton, if_neg hne] at h1
  exact one_ne_zero h1

end HodgeTateSpaceEmbedding

theorem hodgeTateWeightsEmbeddingInvariant_holds (p : ℕ) [Fact p.Prime] : HodgeTateWeightsEmbeddingInvariant p := by
  intro n H χ a _ hc γ γ' hs
  funext l
  exact HodgeTateSpaceEmbedding.singleEq _ hs ((hc l).2 γ) ((hc l).2 γ')

end PeriodModule
end
section

open scoped Matrix Classical
open PadicHodge

namespace PeriodModule
namespace CrystallineCharacterProduct
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem crystallineCharacter_prod (hL : CharacterProductRestriction p) {H : Subgroup (Γ p)} {f : ℕ} (hH : IsOpen (H : Set (Γ p))) (hf : RDx H f)
    {ι : Type} (ψ : ι → Γ p → (Qp p)ˣ) (b : ι → Qp p) (w : ι → Γ p → ℤ) (h : ∀ l, SemistableCompatibility.IsIntegralCrystallineCharacter H (ψ l) (b l) (w l))
    (s : Finset ι) : SemistableCompatibility.IsIntegralCrystallineCharacter H (∏ l ∈ s, ψ l) (∏ l ∈ s, b l) (∑ l ∈ s, w l) := by
  induction s using Finset.induction_on with
  | empty => simpa using hL.2.1 H f hH hf
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    exact hL.1 H _ _ _ _ _ _ (h a) ih

theorem crystallineCharacter_pow (hL : CharacterProductRestriction p) {H : Subgroup (Γ p)} {f : ℕ} (hH : IsOpen (H : Set (Γ p))) (hf : RDx H f)
    {θ : Γ p → (Qp p)ˣ} {b : Qp p} {d : Γ p → ℤ} (h : SemistableCompatibility.IsIntegralCrystallineCharacter H θ b d) (k : ℕ) :
    SemistableCompatibility.IsIntegralCrystallineCharacter H (fun g => θ g ^ k) (b ^ k) (fun δ => (k : ℤ) * d δ) := by
  induction k with
  | zero =>
    have e1 : (fun g => θ g ^ 0) = (1 : Γ p → (Qp p)ˣ) := by funext g; simp
    have e2 : (fun δ => ((0 : ℕ) : ℤ) * d δ) = (0 : Γ p → ℤ) := by funext δ; simp
    rw [e1, e2, pow_zero]; exact hL.2.1 H f hH hf
  | succ k ih =>
    have := hL.1 H _ _ _ _ _ _ ih h
    have e1 : (fun g => θ g ^ (k + 1)) = (fun g => θ g ^ k) * θ := by funext g; simp [pow_succ]
    have e2 : (fun δ => ((k + 1 : ℕ) : ℤ) * d δ) = (fun δ => (k : ℤ) * d δ) + d := by
      funext δ; simp only [Pi.add_apply]; push_cast; ring
    rw [e1, e2, pow_succ]; exact this

variable {n : ℕ} (S : SemistableCompatibility.WeightChangeStepData p n 1)

theorem crystallineCharacter_chi (hL : CharacterProductRestriction p) {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) (hf : RDx H S.f)
    {b : Fin n → Qp p} {wa : Fin n → Γ p → ℤ} (hχ : ∀ a, SemistableCompatibility.IsIntegralCrystallineCharacter H (S.χ a) (b a) (wa a))
    (hθ : ∀ a, SemistableCompatibility.IsIntegralCrystallineCharacter H (S.θ a) (S.bθ a) (S.dθ a)) (k : ℕ) (a : Fin n) :
    SemistableCompatibility.IsIntegralCrystallineCharacter H (S.chi k a) (b a * S.bθ a ^ k) (fun δ => wa a δ + k * S.dθ a δ) := by
  have := hL.1 H _ _ _ _ _ _ (hχ a) (crystallineCharacter_pow hL hH hf (hθ a) k)
  have e1 : S.chi k a = S.χ a * fun g => S.θ a g ^ k := by funext g; rfl
  have e2 : (fun δ => wa a δ + (k : ℤ) * S.dθ a δ) = wa a + fun δ => (k : ℤ) * S.dθ a δ := by funext δ; rfl
  rw [e1, e2]; exact this

def initialPositions (i : ℕ) : Finset (Fin (n * 1)) := Finset.univ.filter fun l => l.val < i

theorem prod_ite_lt_eq_prod_initialSegment {M : Type} [CommMonoid M] (i : ℕ) (v : Fin (n * 1) → M) :
    (∏ l : Fin (n * 1), if l.val < i then v l else 1) = ∏ l ∈ initialPositions i, v l := by
  rw [initialPositions, Finset.prod_filter]

theorem sum_ite_lt_eq_sum_initialSegment {M : Type} [AddCommMonoid M] (i : ℕ) (v : Fin (n * 1) → M) :
    (∑ l : Fin (n * 1), if l.val < i then v l else 0) = ∑ l ∈ initialPositions i, v l := by
  rw [initialPositions, Finset.sum_filter]

theorem crystallineCharacter_eta (hL : CharacterProductRestriction p) {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) (hf : RDx H S.f)
    {b : Fin n → Qp p} {wa : Fin n → Γ p → ℤ} (hχ : ∀ a, SemistableCompatibility.IsIntegralCrystallineCharacter H (S.χ a) (b a) (wa a))
    (hβ : ∀ l, S.β l = b (S.blk l)) (hw : ∀ δ l, S.w δ l = wa (S.blk l) δ)
    (hη : ∀ i h, S.η i h = ∏ l : Fin (n * 1), if l.val < i then S.χ (S.blk l) h else 1)
    (hew : ∀ i δ, S.ew i δ = partialWeightSum (S.w δ) i) (i : ℕ) :
    SemistableCompatibility.IsIntegralCrystallineCharacter H (S.η i) (∏ l : Fin (n * 1), if l.val < i then S.β l else 1) (S.ew i) := by
  have := crystallineCharacter_prod hL hH hf (fun l => S.χ (S.blk l)) (fun l => b (S.blk l)) (fun l => wa (S.blk l))
    (fun l => hχ _) (initialPositions i)
  have e1 : S.η i = ∏ l ∈ initialPositions i, S.χ (S.blk l) := by
    funext h; rw [hη, prod_ite_lt_eq_prod_initialSegment, Finset.prod_apply]
  have e2 : (∏ l : Fin (n * 1), if l.val < i then S.β l else 1) = ∏ l ∈ initialPositions i, b (S.blk l) := by
    rw [prod_ite_lt_eq_prod_initialSegment]; exact Finset.prod_congr rfl fun l _ => hβ l
  have e3 : S.ew i = ∑ l ∈ initialPositions i, wa (S.blk l) := by
    funext δ; rw [hew, partialWeightSum, sum_ite_lt_eq_sum_initialSegment, Finset.sum_apply]; exact Finset.sum_congr rfl fun l _ => hw δ l
  rw [e1, e2, e3]; exact this

end
end CrystallineCharacterProduct
end PeriodModule
end
section

open scoped Matrix Classical TensorProduct
open PadicHodge

namespace PeriodModule
namespace PermutationMatrixConjugation
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem monodromy_baseChange_one_eq_zero : BstMonodromy.baseChange (Qp p) (1 : Qp p ⊗[ℤ_[p]] Bst p) = 0 := by
  rw [Algebra.TensorProduct.one_def]
  simp [BstMonodromy]

theorem one_map_tmap_frobenius_iterate (k : ℕ) :
    (1 : Matrix (Fin 1) (Fin 1) (Qp p ⊗[ℤ_[p]] Bst p)).map (algClosureTensorMap (φS (p := p)))^[k] = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ', ← Matrix.map_map, ih]
    exact Matrix.map_one _ (map_zero _) (map_one _)

theorem wd_one (H : Subgroup (Γ p)) (hH : IsOpen (H : Set (Γ p))) :
    IsWeilDeligneRepOf H (fun _ => (1 : GL (Fin 1) (Qp p))) (fun _ => 1) 0 := by
  refine ⟨⟨hH, fun _ _ _ _ => (mul_one 1).symm, continuousOn_const⟩, H, 1, hH, le_rfl, fun g _ => ?_, ?_,
    fun g _ a b _ => ?_⟩
  · simp [act, Matrix.map_one, map_zero, map_one]
  · rw [Matrix.map_zero _ (map_zero _), Matrix.mul_zero]
    ext i j
    simp only [Units.val_one, Matrix.map_apply, Matrix.one_apply, Matrix.zero_apply]
    split_ifs
    · exact monodromy_baseChange_one_eq_zero (p := p)
    · exact map_zero _
  · have e : act σS (fun _ => (1 : GL (Fin 1) (Qp p))) g (1 : GL (Fin 1) (Qp p ⊗[ℤ_[p]] Bst p)).val = 1 := by
      simp [act, Matrix.map_one, map_zero, map_one]
    rw [e, Units.val_one, one_map_tmap_frobenius_iterate, one_map_tmap_frobenius_iterate, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]

theorem sumCharTensorOrdered_std {n₀ m : ℕ} (χ : Fin n₀ → Γ p → (Qp p)ˣ) (C : Fin n₀ → LRep p m) :
    SemistableCompatibility.sumCharTensorOrdered finProdFinEquiv.symm χ C = SemistableCompatibility.sumCharTensor χ C := by
  funext g
  ext i j
  simp [SemistableCompatibility.sumCharTensorOrdered]

def pmU {N : ℕ} (π : Equiv.Perm (Fin N)) : GL (Fin N) (Qp p) :=
  ⟨π.symm.toPEquiv.toMatrix, π.toPEquiv.toMatrix, by
    rw [← PEquiv.toMatrix_trans, ← Equiv.toPEquiv_trans, Equiv.symm_trans_self, Equiv.toPEquiv_refl,
      PEquiv.toMatrix_refl], by
    rw [← PEquiv.toMatrix_trans, ← Equiv.toPEquiv_trans, Equiv.self_trans_symm, Equiv.toPEquiv_refl,
      PEquiv.toMatrix_refl]⟩

theorem permMatrix_inv_mul_diagonal_mul {N : ℕ} (π : Equiv.Perm (Fin N)) (d : Fin N → Qp p) :
    (pmU π)⁻¹.val * Matrix.diagonal d * (pmU π).val = Matrix.diagonal (d ∘ π) := by
  change π.toPEquiv.toMatrix * Matrix.diagonal d * π.symm.toPEquiv.toMatrix = _
  rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv, Equiv.symm_symm]
  rw [Matrix.submatrix_submatrix]
  exact Matrix.submatrix_diagonal_equiv d π

theorem conj_mul {N : ℕ} (Z P : GL (Fin N) (Qp p)) (M : Matrix (Fin N) (Fin N) (Qp p)) :
    (Z * P)⁻¹.val * M * (Z * P).val = P⁻¹.val * (Z⁻¹.val * M * Z.val) * P.val := by
  rw [mul_inv_rev, Units.val_mul, Units.val_mul]
  simp only [Matrix.mul_assoc]

end
end PermutationMatrixConjugation
end PeriodModule
end
section

open scoped Matrix Classical
open PadicHodge

namespace PeriodModule
namespace DiagonalAdmissibility
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem adm (S : SemistableCompatibility.WeightChangeStepData p n 1) (hL : CharacterProductRestriction p) {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p)))
    (hf0 : RDx H S.f) {b : Fin n → Qp p} {wa : Fin n → Γ p → ℤ} (hχ : ∀ a, SemistableCompatibility.IsIntegralCrystallineCharacter H (S.χ a) (b a) (wa a))
    (hθ : ∀ a, SemistableCompatibility.IsIntegralCrystallineCharacter H (S.θ a) (S.bθ a) (S.dθ a)) (hβ : ∀ l, S.β l = b (S.blk l)) (k : ℕ)
    {H' : Subgroup (Γ p)} (hle : H' ≤ H) (ho : IsOpen (H' : Set (Γ p))) {f : ℕ} (hf : RDx H' f) :
    SemistableCompatibility.IsStableFlagFrobeniusEigenvalues H' f (S.pt (fun _ => 1) k) fun l => S.twistedFrobeniusEigenvalue k l ^ f := by
  have hχk := CrystallineCharacterProduct.crystallineCharacter_chi S hL hH hf0 hχ hθ k
  obtain ⟨r₀, N₀, Z, hwd, hZ, hZN⟩ := SemistableCompatibility.TupleWeilDeligne.sumCharTensorOrdered_wd (C := fun _ => (1 : LRep p 1)) (γ := fun _ _ => 1)
    (r := fun _ _ => 1) (N := fun _ => 0) (Y := fun _ => 1) finProdFinEquiv.symm hle ho hf hχk
    (fun _ => PermutationMatrixConjugation.wd_one H' ho) (fun _ g _ _ => by simp)
  rw [PermutationMatrixConjugation.sumCharTensorOrdered_std] at hwd
  have hW := SemistableCompatibility.A.weilDeligneLaws_holds p
  have h0 := SemistableCompatibility.InertialStrictTriangular.inert_of hW hwd ho hf Z _ hZ
  set π : Equiv.Perm (Fin (n * 1)) := S.ord.trans finProdFinEquiv
  have hN : Z⁻¹.val * N₀ * Z.val = 0 := by
    ext l' l; rw [hZN]; split_ifs <;> simp
  have hN' : (Z * PermutationMatrixConjugation.pmU π)⁻¹.val * N₀ * (Z * PermutationMatrixConjugation.pmU π).val = 0 := by
    rw [PermutationMatrixConjugation.conj_mul, hN]; simp
  refine SemistableCompatibility.InertialStrictTriangular.flag_of_model hW hwd h0 (Z * PermutationMatrixConjugation.pmU π) (fun l => S.twistedFrobeniusEigenvalue k l ^ f) (fun g hg hd => ?_)
    (by rw [hN']; exact Matrix.blockTriangular_zero) (fun j => by rw [hN']; rfl)
  rw [PermutationMatrixConjugation.conj_mul, hZ g hg hd, PermutationMatrixConjugation.permMatrix_inv_mul_diagonal_mul]
  congr 1
  funext l
  simp only [Function.comp, π, Equiv.trans_apply, Equiv.symm_apply_apply, mul_one, SemistableCompatibility.WeightChangeStepData.twistedFrobeniusEigenvalue, hβ, SemistableCompatibility.WeightChangeStepData.blk]

end
end DiagonalAdmissibility
end PeriodModule
end
section

open scoped Matrix Classical
open PadicHodge

namespace PeriodModule
namespace DiagonalRepresentationEntries
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem toL_val_apply₃ {E : PadicCoeffField p} {N : ℕ} (ρ : Γ p → GL (Fin N) (OE E)) (g : Γ p) (x y : Fin N) :
    (toL ρ g).val x y = (((ρ g).val x y : OE E) : Qp p) := rfl

theorem sumCharTensor_val {n : ℕ} (χ : Fin n → Γ p → (Qp p)ˣ) (g : Γ p) :
    (SemistableCompatibility.sumCharTensor χ (fun _ => (1 : LRep p 1)) g).val =
      Matrix.diagonal fun x => ((χ (finProdFinEquiv.symm x).1 g : (Qp p)ˣ) : Qp p) := by
  ext i j
  simp [SemistableCompatibility.sumCharTensor, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.blockDiagonal'_apply, Matrix.diagonal_apply]
  by_cases h : i = j
  · subst h; simp
  · rw [if_neg h]
    have hm : i.modNat = j.modNat := Subsingleton.elim _ _
    rw [if_pos hm]
    split_ifs with hd
    · exact absurd (finProdFinEquiv.symm.injective (by simp [finProdFinEquiv_symm_apply, hd, hm])) h
    · rfl

def dE {E : PadicCoeffField p} {N : ℕ} (ρ : Γ p → GL (Fin N) (OE E)) (x : Fin N) (h : Γ p) : (OE E)ˣ :=
  if hu : IsUnit ((ρ h).val x x) then hu.unit else 1

section
variable {E : PadicCoeffField p} {N : ℕ} {ρ : Γ p → GL (Fin N) (OE E)} {H' : Subgroup (Γ p)} {d : Fin N → Γ p → (Qp p)ˣ}

theorem off (hρ : ∀ h ∈ H', (toL ρ h).val = Matrix.diagonal fun x => ((d x h : (Qp p)ˣ) : Qp p))
    {h : Γ p} (hh : h ∈ H') {x y : Fin N} (hxy : x ≠ y) : (ρ h).val x y = 0 := by
  apply Subtype.ext
  have := congrFun (congrFun (hρ h hh) x) y
  rw [toL_val_apply₃, Matrix.diagonal_apply_ne _ hxy] at this
  simpa using this

theorem on (hρ : ∀ h ∈ H', (toL ρ h).val = Matrix.diagonal fun x => ((d x h : (Qp p)ˣ) : Qp p))
    {h : Γ p} (hh : h ∈ H') (x : Fin N) : (((ρ h).val x x : OE E) : Qp p) = d x h := by
  have := congrFun (congrFun (hρ h hh) x) x
  rwa [toL_val_apply₃, Matrix.diagonal_apply_eq] at this

theorem inv_on (hρ : ∀ h ∈ H', (toL ρ h).val = Matrix.diagonal fun x => ((d x h : (Qp p)ˣ) : Qp p))
    {h : Γ p} (hh : h ∈ H') (x : Fin N) : (((ρ h)⁻¹.val x x : OE E) : Qp p) = ((d x h)⁻¹ : (Qp p)ˣ) := by
  have e1 : (toL ρ h)⁻¹.val = Matrix.diagonal fun x => (((d x h)⁻¹ : (Qp p)ˣ) : Qp p) := by
    apply Units.inv_eq_of_mul_eq_one_right
    rw [hρ h hh, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext y; simp
  have e2 : (toL ρ h)⁻¹ = toL (fun g => (ρ g)⁻¹) h := (map_inv _ _).symm
  have := congrFun (congrFun e1 x) x
  rw [e2, toL_val_apply₃, Matrix.diagonal_apply_eq] at this
  exact this

theorem isU (hρ : ∀ h ∈ H', (toL ρ h).val = Matrix.diagonal fun x => ((d x h : (Qp p)ˣ) : Qp p))
    {h : Γ p} (hh : h ∈ H') (x : Fin N) : IsUnit ((ρ h).val x x) := by
  refine isUnit_iff_exists_inv.2 ⟨(ρ h)⁻¹.val x x, Subtype.ext ?_⟩
  have e := on hρ hh x
  have e' := inv_on hρ hh x
  rw [MulMemClass.coe_mul, OneMemClass.coe_one, e, e']; simp

theorem diagonalEntry_val (hρ : ∀ h ∈ H', (toL ρ h).val = Matrix.diagonal fun x => ((d x h : (Qp p)ˣ) : Qp p))
    {h : Γ p} (hh : h ∈ H') (x : Fin N) : ((dE ρ x h : (OE E)ˣ) : OE E) = (ρ h).val x x := by
  rw [dE, dif_pos (isU hρ hh x)]; rfl

theorem coe_dE_eq_of_diagonal (hρ : ∀ h ∈ H', (toL ρ h).val = Matrix.diagonal fun x => ((d x h : (Qp p)ˣ) : Qp p))
    {h : Γ p} (hh : h ∈ H') (x : Fin N) : (((dE ρ x h : (OE E)ˣ) : OE E) : Qp p) = d x h := by
  rw [diagonalEntry_val hρ hh, on hρ hh]

theorem eq_diagonal_of_toL_diagonal (hρ : ∀ h ∈ H', (toL ρ h).val = Matrix.diagonal fun x => ((d x h : (Qp p)ˣ) : Qp p))
    {h : Γ p} (hh : h ∈ H') : ρ h = dgG (dE ρ) h := by
  apply Units.ext
  refine Matrix.ext fun x y => ?_
  show (ρ h).val x y = (dgG (dE ρ) h).val x y
  rw [show (dgG (dE ρ) h).val = Matrix.diagonal fun l => ((dE ρ l h : (OE E)ˣ) : OE E) from rfl]
  by_cases hxy : x = y
  · subst hxy; rw [Matrix.diagonal_apply_eq, diagonalEntry_val hρ hh]
  · rw [Matrix.diagonal_apply_ne _ hxy, off hρ hh hxy]
end

end
end DiagonalRepresentationEntries
end PeriodModule
end
section

open scoped Matrix Classical
open PadicHodge

namespace PeriodModule
namespace DiagonalPeriodMatrix
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E]

theorem fB_tB_pow (g : ℕ) : BreuilKisin.fB (OE E) (tB p (OE E) ^ g) = (p : BmaxPlusWithCoefficients p (OE E)) ^ g * tB p (OE E) ^ g := by
  have e := RankOnePeriodData.fB_iterate_tB (E := E) 1
  simp only [Function.iterate_one, pow_one] at e
  rw [map_pow, e, mul_pow]

theorem period_t_pow_ne_zero (g : ℕ) : tB p (OE E) ^ g ≠ 0 := by
  intro h
  haveI := TameTaylorWilesSystems.FB.periodRing_nontrivial₃ (PadicHodge.integers_isCoefficientRing E)
  have hz := pow_mem (PadicHodge.max (OE E) (PadicHodge.integers_isCoefficientRing E)).t_nzd g
  rw [h] at hz
  exact zero_notMem_nonZeroDivisors hz

theorem xi_dvd (g : ℕ) : xiD p (OE E) ^ g ∣ iota p (OE E) (tB p (OE E) ^ g) := by
  have hA := PadicHodge.integers_isCoefficientRing E
  rw [← PadicHodge.coe_bmaxToDeRham_eq_iota hA, map_pow]
  exact pow_dvd_pow_of_dvd (PadicHodge.associated_io_tB_xiD hA).symm.dvd g

theorem per_diag {H : Subgroup (Γ p)} {m i : ℕ} (χ : Fin m → Γ p → (OE E)ˣ) (η : Γ p → (OE E)ˣ)
    (ρ : Γ p → GL (Fin m) (OE E)) (hρ : ∀ h ∈ H, ρ h = dgG χ h) (s : Sub m i)
    (hs : ∀ h ∈ H, ∏ a ∈ s.1, χ a h = η h) (g : ℕ) (k : Sg E → ℕ) (hk : ∀ σ, k σ ≤ g) :
    HasPer H (twistedExteriorPower₂ i (fun h => (ρ h).val) η) (AlgHom.id ℤ_[p] (OE E)) g k := by
  refine ⟨fun u => if u = s then tB p (OE E) ^ g else 0, ⟨fun u => ?_, ?_, fun σ u => ?_⟩, fun h0 => ?_⟩
  · beta_reduce
    split_ifs
    · exact fB_tB_pow g
    · rw [map_zero, mul_zero]
  · have hV : ∀ h ∈ H, twistedExteriorPower₂ i (fun h => (ρ h).val) η h =
        Matrix.diagonal fun u : Sub m i => ((DiagonalSubsetCharacters.subsetProductCharacter χ η u.1 h : (OE E)ˣ) : OE E) := fun h hh => by
      rw [← DiagonalSubsetCharacters.wdg_dgG_eq_diagonal χ η i h]
      simp only [twistedExteriorPower₂, hρ h hh]
    refine (DiagonalSubsetCharacters.inv_diag H _ _ hV g _).2 fun u h hh => ?_
    split_ifs with hu
    · subst hu
      have e : DiagonalSubsetCharacters.subsetProductCharacter χ η u.1 h = 1 := by
        simp only [DiagonalSubsetCharacters.subsetProductCharacter, Pi.mul_apply, Pi.inv_apply, Finset.prod_apply, hs h hh, mul_inv_cancel]
      rw [e, Units.val_one, map_one, one_mul, BreuilKisin.GaloisInvariantsOfPeriods.galois_t_pow]
    · rw [map_zero, mul_zero, mul_zero]
  · beta_reduce
    split_ifs
    · exact Dvd.dvd.mul_left ((pow_dvd_pow _ (hk σ)).trans (xi_dvd g)) _
    · rw [DiagonalExactPeriod.iota_zero, mul_zero]; exact dvd_zero _
  · have := congrFun h0 s
    simp only [Pi.zero_apply] at this
    exact period_t_pow_ne_zero g this

end
end DiagonalPeriodMatrix
end PeriodModule
end
section

open scoped Matrix Classical
open PadicHodge

namespace PeriodModule
namespace DiagonalDeRhamBasis
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem character_map_mul_of_isRep₂ {H : Subgroup (Γ p)} {χ : Γ p → (Qp p)ˣ} (hi : IsRepL H (SemistableCompatibility.ch1 χ)) :
    ∀ a ∈ H, ∀ b ∈ H, (χ (a * b) : Qp p) = χ a * χ b := fun a ha b hb => by
  have := congrArg (fun M : GL (Fin 1) (Qp p) => M.val 0 0) (hi.2.1 a ha b hb)
  simpa [dgL, Matrix.mul_apply] using this

theorem character_continuousOn_of_isRep {H : Subgroup (Γ p)} {χ : Γ p → (Qp p)ˣ} (hi : IsRepL H (SemistableCompatibility.ch1 χ)) :
    ContinuousOn (fun g => (χ g : Qp p)) H := by
  have := (continuous_id.matrix_elem 0 0).comp_continuousOn hi.2.2
  refine this.congr fun g _ => ?_
  simp [dgL]

section
variable {N : ℕ} {H : Subgroup (Γ p)} {ρ : LRep p N} {d : Fin N → Γ p → (Qp p)ˣ}

theorem isRepL_diag (ho : IsOpen (H : Set (Γ p)))
    (hρ : ∀ h ∈ H, (ρ h).val = Matrix.diagonal fun x => ((d x h : (Qp p)ˣ) : Qp p))
    (hd : ∀ x, IsRepL H (SemistableCompatibility.ch1 (d x))) : IsRepL H ρ := by
  refine ⟨ho, fun a ha b hb => Units.ext ?_, ?_⟩
  · rw [Units.val_mul, hρ _ (H.mul_mem ha hb), hρ a ha, hρ b hb, Matrix.diagonal_mul_diagonal]
    congr 1; funext x; exact character_map_mul_of_isRep₂ (hd x) a ha b hb
  · refine ContinuousOn.congr (f := fun g => Matrix.diagonal fun x => ((d x g : (Qp p)ˣ) : Qp p)) ?_
      fun g hg => hρ g hg
    refine continuousOn_pi.2 fun x => continuousOn_pi.2 fun y => ?_
    by_cases hxy : x = y
    · subst hxy; simpa [Matrix.diagonal_apply_eq] using character_continuousOn_of_isRep (hd x)
    · simpa [Matrix.diagonal_apply_ne _ hxy] using continuousOn_const

theorem deRhamBasis_of_diagonal (hD : PhiModuleTheory.T.DeRhamBasisLaws p) (ho : IsOpen (H : Set (Γ p)))
    (hρ : ∀ h ∈ H, (ρ h).val = Matrix.diagonal fun x => ((d x h : (Qp p)ˣ) : Qp p)) (δ : Γ p) (w : Fin N → ℤ)
    (hw : ∀ x, PhiModuleTheory.T.DBs (SemistableCompatibility.ch1 (d x)) δ ![w x]) : PhiModuleTheory.T.DBs ρ δ w :=
  WedgeCloseness.deRhamBasis_congr_of_eqOn ho (fun h hh => Units.ext (hρ h hh).symm) (DiagonalDeRhamWeights.dbs_diagonal_characters hD δ N d w hw)

theorem isTauDeRham_diag (hD : PhiModuleTheory.T.DeRhamBasisLaws p) (ho : IsOpen (H : Set (Γ p)))
    (hρ : ∀ h ∈ H, (ρ h).val = Matrix.diagonal fun x => ((d x h : (Qp p)ˣ) : Qp p))
    (hd : ∀ x, IsRepL H (SemistableCompatibility.ch1 (d x))) (δ : Γ p) (w : Fin N → ℤ)
    (hw : ∀ x, PhiModuleTheory.T.DBs (SemistableCompatibility.ch1 (d x)) δ ![w x]) (lo hi : ℤ) (hb : ∀ x, lo ≤ w x ∧ w x ≤ hi) :
    PhiModuleTheory.T.IsTauDeRham H ρ δ lo hi :=
  ⟨isRepL_diag ho hρ hd, w, hb, deRhamBasis_of_diagonal hD ho hρ δ w hw⟩
end

end
end DiagonalDeRhamBasis
end PeriodModule
end
section

open scoped Matrix Classical
open PadicHodge

namespace PeriodModule
namespace BlockPositionProduct
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ} (S : SemistableCompatibility.WeightChangeStepData p n 1)

def pos : Fin (n * 1) ≃ Fin (n * 1) := S.ord.trans finProdFinEquiv

theorem blk_pos (l : Fin (n * 1)) : (finProdFinEquiv.symm (pos S l)).1 = S.blk l := by
  simp [pos, SemistableCompatibility.WeightChangeStepData.blk]

theorem theta_cnt (θ : Fin n → Γ p → (Qp p)ˣ) (k i : ℕ) (h : Γ p) :
    ∏ a, θ a h ^ (k * S.cnt i a) = ∏ l ∈ CrystallineCharacterProduct.initialPositions i, θ (S.blk l) h ^ k := by
  rw [← Finset.prod_fiberwise (CrystallineCharacterProduct.initialPositions i) S.blk fun l => θ (S.blk l) h ^ k]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [Finset.prod_congr rfl fun l hl => by rw [(Finset.mem_filter.1 hl).2], Finset.prod_const, ← pow_mul]
  congr 2
  simp only [SemistableCompatibility.WeightChangeStepData.cnt, CrystallineCharacterProduct.initialPositions, Finset.filter_filter]

theorem eta_prod (hη : ∀ i h, S.η i h = ∏ l : Fin (n * 1), if l.val < i then S.χ (S.blk l) h else 1)
    (k i : ℕ) (h : Γ p) : S.eta k i h = ∏ l ∈ CrystallineCharacterProduct.initialPositions i, S.chi k (S.blk l) h := by
  rw [SemistableCompatibility.WeightChangeStepData.eta, hη, CrystallineCharacterProduct.prod_ite_lt_eq_prod_initialSegment, theta_cnt, ← Finset.prod_mul_distrib]
  rfl

def sI (i : ℕ) (hi : i ≤ n * 1) : Sub (n * 1) i :=
  ⟨(CrystallineCharacterProduct.initialPositions i).map (pos S).toEmbedding, by rw [Finset.card_map]; exact (DiagonalWedgePeriods.sFirst (n * 1) i hi).2⟩

theorem prod_eq_prod_initialSegment_pos {M : Type} [CommMonoid M] (i : ℕ) (hi : i ≤ n * 1) (v : Fin (n * 1) → M) :
    ∏ x ∈ (sI S i hi).1, v x = ∏ l ∈ CrystallineCharacterProduct.initialPositions i, v (pos S l) := by
  rw [sI, Finset.prod_map]; rfl

end
end BlockPositionProduct
end PeriodModule
end

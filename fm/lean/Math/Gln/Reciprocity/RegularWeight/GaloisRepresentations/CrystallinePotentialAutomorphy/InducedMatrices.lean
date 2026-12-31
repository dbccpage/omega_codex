import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CrystallinePotentialAutomorphy.SeparationClauses
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.CrystallineTensorProducts
import Gln.Reciprocity.RegularWeight.FieldTheory.AuxiliaryFields.PadicComplexIsomorphism
import Gln.Reciprocity.RegularWeight.NumberFields.CMFields.BiquadraticExtension
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.N.InducedMatrixMul
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F
variable {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] {N d : ℕ}

def mt (M : Fld) (σ : I → G) (e : Fin N ≃ I × Fin d) (Z : Rep d (Ol p)) (g : G) : Matrix (Fin N) (Fin N) (Ol p) :=
  fun s t => if (σ (e s).1)⁻¹ * g * σ (e t).1 ∈ Gal M then (Z ((σ (e s).1)⁻¹ * g * σ (e t).1)).val (e s).2 (e t).2 else 0

theorem uniq {L M : Fld} {σ : I → G} (hR : IsCosetRepresentativeSystem L M σ) {a : G} (ha : a ∈ Gal L) (i : I) :
    ∃ k, (σ i)⁻¹ * a * σ k ∈ Gal M ∧ ∀ k', (σ i)⁻¹ * a * σ k' ∈ Gal M → k' = k := by
  obtain ⟨k, hk, hu⟩ := hR.2 (a⁻¹ * σ i) (mul_mem (inv_mem ha) (hR.1 i))
  have c : ∀ k', (σ i)⁻¹ * a * σ k' ∈ Gal M ↔ (σ k')⁻¹ * (a⁻¹ * σ i) ∈ Gal M := fun k' => by
    rw [← inv_mem_iff (x := (σ i)⁻¹ * a * σ k')]
    simp [mul_assoc]
  exact ⟨k, (c k).2 hk, fun k' h => hu k' ((c k').1 h)⟩

theorem inducedMatrix_mul₂ {L M : Fld} {σ : I → G} (e : Fin N ≃ I × Fin d) {Z : Rep d (Ol p)} (hR : IsCosetRepresentativeSystem L M σ)
    (hZ : IsHom (Gal M) Z) {a b : G} (ha : a ∈ Gal L) (hb : b ∈ Gal L) :
    mt M σ e Z (a * b) = mt M σ e Z a * mt M σ e Z b := by
  refine Matrix.ext fun s t => ?_
  rw [Matrix.mul_apply, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  obtain ⟨k, hk, hu⟩ := uniq hR ha (e s).1
  rw [Finset.sum_eq_single k]
  · have hxy : (σ (e s).1)⁻¹ * (a * b) * σ (e t).1 = ((σ (e s).1)⁻¹ * a * σ k) * ((σ k)⁻¹ * b * σ (e t).1) := by
      group
    have hy : (σ k)⁻¹ * b * σ (e t).1 ∈ Gal M ↔ ((σ (e s).1)⁻¹ * a * σ k) * ((σ k)⁻¹ * b * σ (e t).1) ∈ Gal M := by
      constructor
      · exact fun h => mul_mem hk h
      · intro h
        have h' := mul_mem (inv_mem hk) h
        rwa [inv_mul_cancel_left] at h'
    simp only [mt, Equiv.apply_symm_apply, hxy]
    by_cases h : ((σ (e s).1)⁻¹ * a * σ k) * ((σ k)⁻¹ * b * σ (e t).1) ∈ Gal M
    · rw [if_pos h, hZ _ hk _ (hy.2 h), Units.val_mul, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [if_pos hk, if_pos (hy.2 h)]
    · rw [if_neg h]
      refine (Finset.sum_eq_zero fun c _ => ?_).symm
      rw [if_neg (fun h' => h (hy.1 h')), mul_zero]
  · intro k' _ hk'
    refine Finset.sum_eq_zero fun c _ => ?_
    simp only [mt, Equiv.apply_symm_apply]
    rw [if_neg (fun h => hk' (hu k' h)), zero_mul]
  · simp

theorem inducedMatrix_one₂ {L M : Fld} {σ : I → G} (e : Fin N ≃ I × Fin d) {Z : Rep d (Ol p)} (hR : IsCosetRepresentativeSystem L M σ)
    (hZ : IsHom (Gal M) Z) : mt M σ e Z 1 = 1 := by
  have h1 : Z 1 = 1 := by
    have := hZ 1 (one_mem _) 1 (one_mem _)
    simpa using this
  refine Matrix.ext fun s t => ?_
  obtain ⟨k, -, hu⟩ := uniq hR (one_mem (Gal L)) (e s).1
  simp only [mt, mul_one]
  by_cases h : (e s).1 = (e t).1
  · rw [h, inv_mul_cancel, if_pos (one_mem _), h1, Units.val_one, Matrix.one_apply, Matrix.one_apply]
    exact if_congr ⟨fun h2 => e.injective (Prod.ext h h2), fun h2 => by rw [h2]⟩ rfl rfl
  · have hst : s ≠ t := fun h' => h (by rw [h'])
    rw [Matrix.one_apply_ne hst, if_neg]
    intro h'
    have a1 := hu (e s).1 (by simp)
    have a2 := hu (e t).1 (by simpa using h')
    exact h (a1.trans a2.symm)

end DeRhamReciprocity.N.InducedMatrixMul
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.N.InducedRepExistence
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.N.InducedMatrixMul
variable {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] {N d : ℕ}

def bU (L M : Fld) (σ : I → G) (e : Fin N ≃ I × Fin d) (Z : Rep d (Ol p)) (hR : IsCosetRepresentativeSystem L M σ)
    (hZ : IsHom (Gal M) Z) : Rep N (Ol p) := fun g =>
  if h : g ∈ Gal L then ⟨mt M σ e Z g, mt M σ e Z g⁻¹,
    by rw [← inducedMatrix_mul₂ e hR hZ h (inv_mem h), mul_inv_cancel, inducedMatrix_one₂ e hR hZ],
    by rw [← inducedMatrix_mul₂ e hR hZ (inv_mem h) h, inv_mul_cancel, inducedMatrix_one₂ e hR hZ]⟩ else 1

theorem bU_val_eq_mt {L M : Fld} {σ : I → G} (e : Fin N ≃ I × Fin d) {Z : Rep d (Ol p)} (hR : IsCosetRepresentativeSystem L M σ)
    (hZ : IsHom (Gal M) Z) {g : G} (hg : g ∈ Gal L) : (bU L M σ e Z hR hZ g).val = mt M σ e Z g := by
  simp only [bU, dif_pos hg]

theorem cont_entry {M : Fld} [FiniteDimensional ℚ M] {Z : Rep d (Ol p)} (hZ : IsRep (Gal M) Z) (x y : G)
    (a b : Fin d) : Continuous fun g : G => algebraMap (Ol p) (Ql p)
      (if x * g * y ∈ Gal M then (Z (x * g * y)).val a b else 0) := by
  have hf : Continuous fun g : G => x * g * y := (continuous_const.mul continuous_id).mul continuous_const
  rw [continuous_iff_continuousAt]
  intro g
  by_cases hg : x * g * y ∈ Gal M
  · have hU : (fun g : G => x * g * y) ⁻¹' (Gal M : Set G) ∈ nhds g :=
      (hf.isOpen_preimage _ (isOpen_Gal M)).mem_nhds hg
    have h0 : Continuous fun m : Matrix (Fin d) (Fin d) (Ql p) => m a b :=
      (continuous_apply b).comp (continuous_apply a)
    have hc : ContinuousAt (fun h : G => (gen Z h).val a b) (x * g * y) :=
      ContinuousAt.comp (g := fun m : Matrix (Fin d) (Fin d) (Ql p) => m a b) (f := fun h : G => (gen Z h).val)
        h0.continuousAt (hZ.2.continuousAt ((isOpen_Gal M).mem_nhds hg))
    refine ((ContinuousAt.comp (f := fun g : G => x * g * y) hc hf.continuousAt).congr ?_)
    filter_upwards [hU] with h hh
    simp only [Function.comp_apply, Set.mem_preimage] at hh ⊢
    rw [if_pos (show x * h * y ∈ Gal M from hh)]
    rfl
  · have hU : (fun g : G => x * g * y) ⁻¹' (Gal M : Set G)ᶜ ∈ nhds g :=
      (hf.isOpen_preimage _ (isClosed_Gal M).isOpen_compl).mem_nhds hg
    refine (continuousAt_const (y := (0 : Ql p))).congr ?_
    filter_upwards [hU] with h hh
    simp only [Set.mem_preimage, Set.mem_compl_iff] at hh
    rw [if_neg (show ¬ (x * h * y ∈ Gal M) from hh), map_zero]

theorem exists_ind {L M : Fld} [FiniteDimensional ℚ M] {σ : I → G} (e : Fin N ≃ I × Fin d) {Z : Rep d (Ol p)}
    (hR : IsCosetRepresentativeSystem L M σ) (hZ : IsRep (Gal M) Z) : ∃ B : Rep N (Ol p), IsInducedInBasis L M σ e Z B ∧ IsRep (Gal L) B := by
  refine ⟨bU L M σ e Z hR hZ.1, fun g hg s t => by rw [bU_val_eq_mt e hR hZ.1 hg]; rfl, fun a ha b hb => ?_, ?_⟩
  · apply Units.ext
    rw [Units.val_mul, bU_val_eq_mt e hR hZ.1 ha, bU_val_eq_mt e hR hZ.1 hb, bU_val_eq_mt e hR hZ.1 (mul_mem ha hb),
      inducedMatrix_mul₂ e hR hZ.1 ha hb]
  · have hc : Continuous fun g : G => (mt M σ e Z g).map (algebraMap (Ol p) (Ql p)) :=
      continuous_pi fun s => continuous_pi fun t => cont_entry hZ _ _ _ _
    refine hc.continuousOn.congr fun g hg => ?_
    show (bU L M σ e Z hR hZ.1 g).val.map _ = _
    rw [bU_val_eq_mt e hR hZ.1 hg]

end DeRhamReciprocity.N.InducedRepExistence

namespace DeRhamReciprocity.N.InducedRepProperties
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F

theorem inducedRepExists_holds : InducedRepExists := fun _ _ _ _ _ _ _ _ L M _ _ σ _ e Z hF hZ =>
  haveI := hF.fdM.1.fd
  InducedRepExistence.exists_ind e hF.cosetRepresentatives hZ

end DeRhamReciprocity.N.InducedRepProperties
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.N.BlockDiagonalMatrix
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F
variable {I : Type} [Fintype I] {N d : ℕ} {A : Type} [CommRing A]

def bd (e : Fin N ≃ I × Fin d) (R : I → Matrix (Fin d) (Fin d) A) : Matrix (Fin N) (Fin N) A :=
  fun s t => if (e s).1 = (e t).1 then R (e s).1 (e s).2 (e t).2 else 0

theorem bd_mul_apply (e : Fin N ≃ I × Fin d) (R : I → Matrix (Fin d) (Fin d) A) (W : Matrix (Fin N) (Fin N) A)
    (s t : Fin N) : (bd e R * W) s t = ∑ c, R (e s).1 (e s).2 c * W (e.symm ((e s).1, c)) t := by
  rw [Matrix.mul_apply, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Finset.sum_eq_single (e s).1]
  · simp [bd]
  · intro k _ hk
    refine Finset.sum_eq_zero fun c _ => ?_
    simp only [bd, Equiv.apply_symm_apply]
    rw [if_neg (Ne.symm hk), zero_mul]
  · simp

theorem mul_bd_apply (e : Fin N ≃ I × Fin d) (R : I → Matrix (Fin d) (Fin d) A) (W : Matrix (Fin N) (Fin N) A)
    (s t : Fin N) : (W * bd e R) s t = ∑ c, W s (e.symm ((e t).1, c)) * R (e t).1 c (e t).2 := by
  rw [Matrix.mul_apply, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Finset.sum_eq_single (e t).1]
  · simp [bd]
  · intro k _ hk
    refine Finset.sum_eq_zero fun c _ => ?_
    simp only [bd, Equiv.apply_symm_apply]
    rw [if_neg hk, mul_zero]
  · simp

theorem bd_mul (e : Fin N ≃ I × Fin d) (R R' : I → Matrix (Fin d) (Fin d) A) :
    bd e R * bd e R' = bd e (fun i => R i * R' i) := by
  refine Matrix.ext fun s t => ?_
  rw [bd_mul_apply]
  simp only [bd, Equiv.apply_symm_apply]
  by_cases h : (e s).1 = (e t).1
  · rw [if_pos h, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [if_pos h, h]
  · rw [if_neg h]
    exact Finset.sum_eq_zero fun c _ => by rw [if_neg h, mul_zero]

theorem bd_one (e : Fin N ≃ I × Fin d) : bd e (fun _ => (1 : Matrix (Fin d) (Fin d) A)) = 1 := by
  refine Matrix.ext fun s t => ?_
  simp only [bd]
  by_cases h : (e s).1 = (e t).1
  · rw [if_pos h, Matrix.one_apply, Matrix.one_apply]
    exact if_congr ⟨fun h2 => e.injective (Prod.ext h h2), fun h2 => by rw [h2]⟩ rfl rfl
  · rw [if_neg h, Matrix.one_apply_ne (fun h' => h (by rw [h']))]

end DeRhamReciprocity.N.BlockDiagonalMatrix
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.N.InducedRepCongruence
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.N.BlockDiagonalMatrix
variable {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] {N d : ℕ}

theorem red_mul {H : Subgroup G} {Z : Rep d (Ol p)} (hZ : IsHom H Z) {a b : G} (ha : a ∈ H) (hb : b ∈ H) :
    (red Z (a * b)).val = (red Z a).val * (red Z b).val := by
  simp only [red, hZ a ha b hb, map_mul, Units.val_mul]

theorem red_one {H : Subgroup G} {Z : Rep d (Ol p)} (hZ : IsHom H Z) : (red Z 1).val = 1 := by
  have h1 : Z 1 = 1 := by
    have := hZ 1 (one_mem _) 1 (one_mem _)
    simpa using this
  simp [red, h1]

theorem red_apply (Z : Rep d (Ol p)) (g : G) (a b : Fin d) :
    (red Z g).val a b = IsLocalRing.residue (Ol p) ((Z g).val a b) := rfl

theorem cong {L M L' : Fld} {σ σ' : I → G} {e : Fin N ≃ I × Fin d} {Z Z' : Rep d (Ol p)} {B B' : Rep N (Ol p)}
    (hZ : IsHom (Gal M) Z) (hB : IsInducedInBasis L M σ e Z B) (hLL : L ≤ L') (hR' : IsCosetRepresentativeSystem L' (M ⊔ L') σ')
    (hτ : ∀ i, (σ i)⁻¹ * σ' i ∈ Gal M) (hZZ : ∀ g ∈ Gal (M ⊔ L'), red Z' g = red Z g)
    (hB' : IsInducedInBasis L' (M ⊔ L') σ' e Z' B') : Cong L' B' B := by
  intro g hg
  have hgL : g ∈ Gal L := IntermediateField.fixingSubgroup_le hLL hg
  let R : I → Matrix (Fin d) (Fin d) (kl p) := fun i => (red Z ((σ i)⁻¹ * σ' i)).val
  let R' : I → Matrix (Fin d) (Fin d) (kl p) := fun i => (red Z ((σ i)⁻¹ * σ' i)⁻¹).val
  have h1 : bd e R' * bd e R = 1 := by
    rw [bd_mul, ← bd_one e]
    congr 1
    funext i
    rw [← red_mul hZ (inv_mem (hτ i)) (hτ i), inv_mul_cancel, red_one hZ]
  have h2 : bd e R * bd e R' = 1 := by
    rw [bd_mul, ← bd_one e]
    congr 1
    funext i
    rw [← red_mul hZ (hτ i) (inv_mem (hτ i)), mul_inv_cancel, red_one hZ]
  let U : (Matrix (Fin N) (Fin N) (kl p))ˣ := ⟨bd e R', bd e R, h1, h2⟩
  suffices key : (red B' g).val = U.val * (red B g).val * U⁻¹.val by
    rw [key, Matrix.charpoly_mul_comm, ← mul_assoc, Units.inv_mul, one_mul]
  refine Matrix.ext fun s t => ?_
  show _ = (bd e R' * (red B g).val * bd e R) s t
  simp only [mul_bd_apply, bd_mul_apply, red_apply]
  rw [hB' g hg]
  simp only [hB g hgL, Equiv.apply_symm_apply]
  by_cases hh : (σ (e s).1)⁻¹ * g * σ (e t).1 ∈ Gal M
  · have hh' : (σ' (e s).1)⁻¹ * g * σ' (e t).1 = ((σ (e s).1)⁻¹ * σ' (e s).1)⁻¹ *
        ((σ (e s).1)⁻¹ * g * σ (e t).1) * ((σ (e t).1)⁻¹ * σ' (e t).1) := by group
    have m1 : (σ' (e s).1)⁻¹ * g * σ' (e t).1 ∈ Gal M := by
      rw [hh']; exact mul_mem (mul_mem (inv_mem (hτ _)) hh) (hτ _)
    have m2 : (σ' (e s).1)⁻¹ * g * σ' (e t).1 ∈ Gal L' := mul_mem (mul_mem (inv_mem (hR'.1 _)) hg) (hR'.1 _)
    have m : (σ' (e s).1)⁻¹ * g * σ' (e t).1 ∈ Gal (M ⊔ L') := AutomorphyLiftingStatement.mem_Gal_sup.2 ⟨m1, m2⟩
    rw [if_pos m]
    simp only [if_pos hh]
    rw [← red_apply, hZZ _ m, hh', red_mul hZ (mul_mem (inv_mem (hτ _)) hh) (hτ _),
      red_mul hZ (inv_mem (hτ _)) hh]
    simp only [Matrix.mul_apply]
    rfl
  · have hn : (σ' (e s).1)⁻¹ * g * σ' (e t).1 ∉ Gal (M ⊔ L') := by
      intro m
      apply hh
      have m1 := (AutomorphyLiftingStatement.mem_Gal_sup.1 m).1
      have hq : (σ (e s).1)⁻¹ * g * σ (e t).1 = ((σ (e s).1)⁻¹ * σ' (e s).1) *
          ((σ' (e s).1)⁻¹ * g * σ' (e t).1) * ((σ (e t).1)⁻¹ * σ' (e t).1)⁻¹ := by group
      rw [hq]
      exact mul_mem (mul_mem (hτ _) m1) (inv_mem (hτ _))
    rw [if_neg hn, map_zero]
    simp only [if_neg hh, map_zero, mul_zero, zero_mul, Finset.sum_const_zero]

end DeRhamReciprocity.N.InducedRepCongruence

namespace DeRhamReciprocity.N.InducedRepProperties
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F

theorem inducedCongruence_holds : InducedCongruence := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hZ hB _ _ _ _ _ hLL hR' hτ hZZ hB' =>
  InducedRepCongruence.cong hZ.1 hB hLL hR' hτ hZZ hB'

end DeRhamReciprocity.N.InducedRepProperties
end
end
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.N.InducedKroneckerBlock
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F
variable {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] {N d m : ℕ}

def kr {R : Type} [CommRing R] {a b : ℕ} (X : Matrix (Fin a) (Fin a) R) (Y : Matrix (Fin b) (Fin b) R) :
    Matrix (Fin (a * b)) (Fin (a * b)) R :=
  Matrix.reindexAlgEquiv R R finProdFinEquiv (X ⊗ₖ Y)

theorem finKronecker_mul {R : Type} [CommRing R] {a b : ℕ} (X X' : Matrix (Fin a) (Fin a) R) (Y Y' : Matrix (Fin b) (Fin b) R) :
    kr (X * X') (Y * Y') = kr X Y * kr X' Y' := by
  rw [kr, kr, kr, ← map_mul, Matrix.mul_kronecker_mul]

theorem finKronecker_apply {R : Type} [CommRing R] {a b : ℕ} (X : Matrix (Fin a) (Fin a) R) (Y : Matrix (Fin b) (Fin b) R)
    (u v : Fin a) (u' v' : Fin b) :
    kr X Y (finProdFinEquiv (u, u')) (finProdFinEquiv (v, v')) = X u v * Y u' v' := by
  simp [kr, Matrix.reindexAlgEquiv_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]

theorem tensorRep_val_eq_kronecker {R : Type} [CommRing R] {a b : ℕ} (r : Rep a R) (w : Rep b R) (g : G) :
    (tn r w g).val = kr (r g).val (w g).val := rfl

def ix (e : Fin N ≃ I × Fin d) (m : ℕ) : Fin (N * m) ≃ I × Fin (d * m) :=
  finProdFinEquiv.symm.trans ((Equiv.prodCongr e (Equiv.refl _)).trans
    ((Equiv.prodAssoc I (Fin d) (Fin m)).trans (Equiv.prodCongr (Equiv.refl I) finProdFinEquiv)))

theorem ix_symm_finProdFinEquiv (e : Fin N ≃ I × Fin d) (i : I) (u : Fin d) (c : Fin m) :
    (ix e m).symm (i, finProdFinEquiv (u, c)) = finProdFinEquiv (e.symm (i, u), c) := by
  simp [ix]

theorem blk {R : Type} [CommRing R] (e : Fin N ≃ I × Fin d) (Wb : Matrix (Fin N) (Fin N) R)
    (Zh : Matrix (Fin d) (Fin d) R) (Ag : Matrix (Fin m) (Fin m) R) (i i' : I)
    (hW : ∀ i'' u u', Wb (e.symm (i, u)) (e.symm (i'', u')) = if i'' = i' then Zh u u' else 0)
    (v : Fin (N * m) → R) (y : Fin (d * m)) :
    (kr Wb Ag *ᵥ v) ((ix e m).symm (i, y)) = (kr Zh Ag *ᵥ fun y' => v ((ix e m).symm (i', y'))) y := by
  obtain ⟨⟨u, c⟩, rfl⟩ := finProdFinEquiv.surjective y
  simp only [Matrix.mulVec, dotProduct]
  rw [← Equiv.sum_comp (ix e m).symm, Fintype.sum_prod_type, Finset.sum_eq_single i']
  · refine Finset.sum_congr rfl fun y' _ => ?_
    obtain ⟨⟨u', c'⟩, rfl⟩ := finProdFinEquiv.surjective y'
    rw [ix_symm_finProdFinEquiv, ix_symm_finProdFinEquiv, finKronecker_apply, finKronecker_apply, hW, if_pos rfl]
  · intro i'' _ hi
    refine Finset.sum_eq_zero fun y' _ => ?_
    obtain ⟨⟨u', c'⟩, rfl⟩ := finProdFinEquiv.surjective y'
    rw [ix_symm_finProdFinEquiv, ix_symm_finProdFinEquiv, finKronecker_apply, hW, if_neg hi, zero_mul, zero_mul]
  · simp

end DeRhamReciprocity.N.InducedKroneckerBlock
end
end
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.N.InducedTensorProjection
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.N.InducedKroneckerBlock
variable {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] {N d m : ℕ}

theorem gen_hom {H : Subgroup G} {A : Rep m (Ol p)} (hA : IsHom H A) : IsHom H (gen A) := fun a ha b hb => by
  simp only [gen, hA a ha b hb, map_mul]

theorem finKronecker_one {R : Type} [CommRing R] {a b : ℕ} : kr (1 : Matrix (Fin a) (Fin a) R) (1 : Matrix (Fin b) (Fin b) R) = 1 := by
  rw [kr, Matrix.one_kronecker_one, map_one]

def te {a b : ℕ} (X : GL (Fin b) (Ql p)) : (Fin (a * b) → Ql p) ≃ₗ[Ql p] (Fin (a * b) → Ql p) :=
  LinearEquiv.ofLinear (Matrix.mulVecLin (kr 1 X.val)) (Matrix.mulVecLin (kr 1 (X⁻¹).val))
    (by rw [← Matrix.mulVecLin_mul, ← finKronecker_mul, one_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, finKronecker_one,
      Matrix.mulVecLin_one])
    (by rw [← Matrix.mulVecLin_mul, ← finKronecker_mul, one_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, finKronecker_one,
      Matrix.mulVecLin_one])

theorem te_apply_eq {a b : ℕ} (X : GL (Fin b) (Ql p)) (v : Fin (a * b) → Ql p) :
    te (a := a) X v = kr 1 X.val *ᵥ v := rfl

def eqv (e : Fin N ≃ I × Fin d) (m : ℕ) (A : Rep m (Ol p)) (σ : I → G) :
    (Fin (N * m) → Ql p) ≃ₗ[Ql p] I → Fin (d * m) → Ql p :=
  (LinearEquiv.funCongrLeft (Ql p) (Ql p) (ix e m).symm).trans
    ((LinearEquiv.curry (Ql p) (Ql p) I (Fin (d * m))).trans
      (LinearEquiv.piCongrRight fun i => te (a := d) (gen A (σ i))⁻¹))

theorem eqv_apply (e : Fin N ≃ I × Fin d) (A : Rep m (Ol p)) (σ : I → G) (w : Fin (N * m) → Ql p) (i : I) :
    eqv e m A σ w i = kr 1 ((gen A (σ i))⁻¹).val *ᵥ fun y => w ((ix e m).symm (i, y)) := rfl

theorem isInduced_tensor {L M : Fld} {σ : I → G} {e : Fin N ≃ I × Fin d} {Z : Rep d (Ol p)} {B : Rep N (Ol p)}
    {A : Rep m (Ol p)} (hR : IsCosetRepresentativeSystem L M σ) (hB : IsInducedInBasis L M σ e Z B) (hA : IsHom (Gal L) A) :
    RegularReciprocity.IsInd L M σ (gen (tn Z A)) (gen (tn B A)) := by
  refine ⟨hR, eqv e m A σ, fun g hg v i i' hi => ?_⟩
  have hAq := gen_hom hA
  have hs : ∀ j, σ j ∈ Gal L := hR.1
  have hW : ∀ i'' u u', (gen B g).val (e.symm (i, u)) (e.symm (i'', u')) =
      if i'' = i' then (gen Z ((σ i)⁻¹ * g * σ i')).val u u' else 0 := by
    intro i'' u u'
    show algebraMap (Ol p) (Ql p) ((B g).val _ _) = _
    rw [hB g hg]
    simp only [Equiv.apply_symm_apply]
    obtain ⟨k, -, hu⟩ := InducedMatrixMul.uniq hR hg i
    by_cases h : i'' = i'
    · subst h
      rw [if_pos (show (σ i)⁻¹ * g * σ i'' ∈ CharactersWithLocalConditions.Gal M from hi), if_pos rfl]
      rfl
    · rw [if_neg h, if_neg (show ¬ ((σ i)⁻¹ * g * σ i'' ∈ CharactersWithLocalConditions.Gal M) from
        fun h' => h ((hu _ h').trans (hu _ hi).symm)), map_zero]
  have x1 : gen A g = gen A (σ i) * gen A ((σ i)⁻¹ * g) := by
    rw [← hAq _ (hs i) _ (mul_mem (inv_mem (hs i)) hg), mul_inv_cancel_left]
  have x2 : gen A ((σ i)⁻¹ * g * σ i') = gen A ((σ i)⁻¹ * g) * gen A (σ i') :=
    hAq _ (mul_mem (inv_mem (hs i)) hg) _ (hs i')
  have x3 : (gen A (σ i))⁻¹ * gen A g = gen A ((σ i)⁻¹ * g * σ i') * (gen A (σ i'))⁻¹ := by
    rw [x2, x1, inv_mul_cancel_left, mul_inv_cancel_right]
  have key : ((gen A (σ i))⁻¹).val * (gen A g).val = (gen A ((σ i)⁻¹ * g * σ i')).val * ((gen A (σ i'))⁻¹).val := by
    rw [← Units.val_mul, ← Units.val_mul, x3]
  rw [eqv_apply, eqv_apply, PolarisedDeformation.kf.generic_tensorRep, PolarisedDeformation.kf.generic_tensorRep, tensorRep_val_eq_kronecker, tensorRep_val_eq_kronecker]
  have hb : (fun y => (kr (gen B g).val (gen A g).val *ᵥ v) ((ix e m).symm (i, y))) =
      kr (gen Z ((σ i)⁻¹ * g * σ i')).val (gen A g).val *ᵥ fun y' => v ((ix e m).symm (i', y')) :=
    funext (blk e _ _ _ i i' hW v)
  rw [hb, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← finKronecker_mul, ← finKronecker_mul, one_mul, mul_one, key]

end DeRhamReciprocity.N.InducedTensorProjection

namespace DeRhamReciprocity.N.InducedRepProperties
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F

theorem inducedTensorProjection_holds : InducedTensorProjection₂ := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hF _ hB _ _ _ hA =>
  InducedTensorProjection.isInduced_tensor hF.cosetRepresentatives hB hA.1

end DeRhamReciprocity.N.InducedRepProperties
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.N.InducedRepProperties
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F

namespace InducedIrreducible

theorem emb (p : ℕ) [Fact p.Prime] : Nonempty (Qb →+* Ql p) :=
  ⟨(IsAlgClosed.lift : Qb →ₐ[ℚ] Ql p).toRingHom⟩

theorem reps {p : ℕ} [Fact p.Prime] {I : Type} (L M : Fld) (σ : I → G) (hR : IsCosetRepresentativeSystem L M σ)
    (hc : ∀ g ∈ Gal L, ∃ h ∈ CyclotomicTowerGalois p L, h⁻¹ * g ∈ Gal M) :
    ∃ x : I → G, (∀ i, x i ∈ CyclotomicTowerGalois p L) ∧ (∀ i, (x i)⁻¹ * σ i ∈ Gal M) := by
  choose x hx using fun i => hc (σ i) (hR.1 i)
  exact ⟨x, fun i => (hx i).1, fun i => (hx i).2⟩

theorem comp_eq {p : ℕ} [Fact p.Prime] (M : Fld) (s t : G) (h : s⁻¹ * t ∈ Gal M) (j : Qb →+* Ql p) :
    ∀ y ∈ M, (j.comp (s : Qb →+* Qb)) y = (j.comp (t : Qb →+* Qb)) y := by
  intro y hy
  have h1 := (IntermediateField.mem_fixingSubgroup_iff M (s⁻¹ * t)).1 h y hy
  have h2 : t y = s ((s⁻¹ * t) y) := by
    rw [AlgEquiv.mul_apply]; exact (AlgEquiv.apply_symm_apply s (t y)).symm
  simp only [RingHom.coe_comp, Function.comp_apply]
  change j (s y) = j (t y)
  rw [h2, h1]

theorem inducedIrreducibleOnCyclotomic_aux : InducedIrreducibleOnCyclotomic := by
  intro h1 h2 h3 h4 p N d _ L M I _ σ B₀ e Z B hF hZ hB hB' ν hd hU hP hR hN hI
  have fL : FiniteDimensional ℚ L := hF.fdL.1.fd
  have fM : FiniteDimensional ℚ M := hF.fdM.1.fd
  have bM := h3 p d M fM
  have bL := h3 p N L fL
  have hLM : L ≤ M ∧ RegularReciprocity.Stable (Gal L) M := ((bL.2.2.2.1 M).1).1 hF.gal
  have hZr : DworkFamily.St.IsRep M (gen Z) := ((bM.1 Z).1).1 hZ
  have hBr : DworkFamily.St.IsRep L (gen B) := ((bL.1 B).1).1 hB'
  have hiZ : RegularReciprocity.St.IrrInf M (gen Z) := ((bM.1 Z).2.2.2.2.1 hd hZ).1 hI
  have hgZ' : RegularReciprocity.Geo .pcr M ν (gen Z) := ((bM.1 Z).2.2.2.2.2.2.2.2.1 ν).1 ⟨hZ, hU, hP, fun j => (hR j).2⟩
  have hgZ : RegularReciprocity.Geo .dR M ν (gen Z) := (h2.kind p d .dR M ν (gen Z) fM).1 hgZ'
  have hind0 : RegularReciprocity.IsInd L M σ (gen Z) (gen B) := bL.2.2.2.2 M I d σ e Z B hLM.1 hF.cosetRepresentatives hB hZ.1
  obtain ⟨x, hxH, hxM⟩ := InducedIrreducible.reps L M σ hF.cosetRepresentatives hF.cyc
  have hI0 := (h1.ind p d L M I σ (gen Z) fM hLM.1 hZr).2 N (gen B) hBr hind0
  have hind1 := hI0.2.2.2.2.2.2 L x le_rfl (fun i => ⟨(hxH i).1, by
    have := inv_mem (hxM i); rwa [mul_inv_rev, inv_inv] at this⟩)
  rw [sup_eq_right.2 hLM.1] at hind1
  obtain ⟨j⟩ := InducedIrreducible.emb p
  have hreg : ∃ j : Qb →+* Ql p, (∑ i, ν (j.comp (x i : Qb →+* Qb))).Nodup := by
    refine ⟨j, ?_⟩
    have he : ∀ i, ν (j.comp (x i : Qb →+* Qb)) = ν (j.comp (σ i : Qb →+* Qb)) := fun i =>
      (h2.uniq p d .pcr .pcr M ν ν (gen Z) fM hgZ' hgZ').2 _ _ (InducedIrreducible.comp_eq M (x i) (σ i) (hxM i) j)
    simp only [he]
    exact hN j
  have hi0 : Nonempty I := by
    obtain ⟨i, -⟩ := (hF.cosetRepresentatives.2 1 (one_mem _)).exists
    exact ⟨i⟩
  have hN0 : 0 < N := by
    have := Fintype.card_congr e
    rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_fin] at this
    rw [this]; exact Nat.mul_pos Fintype.card_pos hd
  have hfin := InducedIrreducibleInfinite.irrInf h1 h2 L M x (gen Z) (gen B) ν fM hLM.1 hLM.2 (fun i => (hxH i).2) hd hiZ hgZ hBr
    hind1 hreg hN0
  exact ((bL.1 B).2.2.2.2.1 hN0 hB').2 hfin

end InducedIrreducible

end DeRhamReciprocity.N.InducedRepProperties
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.N.InducedRepProperties
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F

namespace InducedUnramified

theorem inducedUnramifiedAe_aux : InducedUnramifiedAe := by
  intro h1 h2 h3 h4 p N d _ L M I _ σ B₀ e Z B hF hZ hB hB' hU
  exact DeRhamReciprocity.F.InducedUnramified₂.inducedUnramifiedAlmostEverywhere_holds p N d L M I σ e Z B hF.fdL hF.fdM hF.gal hF.cosetRepresentatives hB hZ hU

end InducedUnramified

end DeRhamReciprocity.N.InducedRepProperties
end
end

import Gln.Reciprocity.RegularWeight.AutomorphicForms.Transfer.GenericityStatements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableDeformations.PurityStatements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamCase.InductionLemmas
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.GenericityAwayFromP
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
def LiftGenericPure : Prop := ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K : Fld) [NumberField K] (μ μ' : HodgeTateWeightFamily p)
  (R R' : Rep n (Ol p)) (π' : Cusp K (Fin n)) (P₀ : Ideal Zb), 1 < n → Fd K → ContainsTwoPRootsOfUnity p K → IsRep (Gal K) R → AutomorphyLifting.UnrAe K R →
  IsAttachedToUnitaryCuspForm False K ι (AutomorphyLifting.E.hf n) μ' R' π' → IsSphericalOverP p π' → (∀ g ∈ Gal K, red R g = red R' g) → RegularElementsSpan₂ K R R' →
  (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → MonEq K P R R' ∧ IsPotentiallyGenericAt K P R') →
  IsPotCrystallineWithWeights K μ R → DworkFamily.IsRegularHodgeTate n μ → IsPotCrystallineWithWeights K μ' R' → IsBreakFreeDiagonalisable R → IsBreakFreeDiagonalisable R' →
  (∀ (P : Ideal Zb) (j : Qb →+* Ql p), P.IsMaximal → (p : Zb) ∈ P → PadicHodge.Ind j P →
    ∃ H w, SemistableCompatibility.IsWeilDelignePure ι w H (PadicHodge.localPullbackRep j R')) →
  P₀.IsMaximal → (p : Zb) ∉ P₀ → NormFunctor.IsGenericAt K P₀ R
end DeRhamReciprocity.GenericityAwayFromP
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.GenericityAwayFromP
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.N

def GenericOfInduced : Prop := ∀ (p n d c N : ℕ) [Fact p.Prime] (L M : Fld) (σ : Fin c → G) (e : Fin N ≃ Fin c × Fin (n * d))
  (r : Rep n (Ol p)) (X : Rep d (Ol p)) (ρ : Rep N (Ol p)) (P : Ideal Zb), 0 < N → (∀ i, σ i ∈ Gal L) → IsRep (Gal L) r →
  IsInducedInBasis L M σ e (tn r X) ρ → NormFunctor.IsGenericAt L P ρ → NormFunctor.IsGenericAt L P r
def PairWithSeedGeneric : Prop := SharedTransferHypotheses → LiftGenericPure → LatticesWithEqualReductions False → TrN → NoBreakOppositeClusters → (∀ (p : ℕ) [Fact p.Prime], PadicHodge.T.LocalPotDiagonalizable p) →
  ∀ (p n m : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K : Fld) [NumberField K] (μ μ' ν : HodgeTateWeightFamily p) (e : ℤ) (ρ B : Rep n (Ol p))
  (A : Rep m (Ol p)) (π : Cusp K (Fin n)) (α : Cusp K (Fin m)) (P₀ : Ideal Zb), 1 < n → 2 * n + 1 < m → Fd K → ContainsTwoPRootsOfUnity p K →
  IsRep (Gal K) ρ → AutomorphyLifting.UnrAe K ρ → IsPotCrystallineWithWeights K μ ρ → (∀ j, (μ j).card = n) → IsAttachedToUnitaryCuspForm False K ι e μ' B π → IsSphericalOverP p π → IsPotCrystallineWithWeights K μ' B →
  IsPureOverPOpen ι e B →
  RegularElementsSpan₂ K ρ B → (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → MonEq K P ρ B ∧ IsGenericAfterTensoring ι K P B) →
  IsInitialAutomorphicRep True K ι (AutomorphyLifting.E.hf (n * m) - e) ν A α → Cong K (tn ρ A) (tn B A) →
  (∀ j, (multisetSumset (μ j) (ν j)).Nodup ∧ (multisetSumset (μ' j) (ν j)).Nodup) → IsBreakFreeDiagonalisable (tn ρ A) → IsBreakFreeDiagonalisable (tn B A) →
  P₀.IsMaximal → (p : Zb) ∉ P₀ → NormFunctor.IsGenericAt K P₀ ρ

end DeRhamReciprocity.GenericityAwayFromP
end
end
section

open scoped Matrix Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField

noncomputable section
namespace DeRhamReciprocity.GenericityAwayFromP.GenericFibreInduction
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F

variable {p n d : ℕ} [Fact p.Prime]

theorem gen_mul {H : Subgroup G} {r : Rep n (Ol p)} (hr : IsHom H r) {a b : G} (ha : a ∈ H) (hb : b ∈ H) :
    gen r (a * b) = gen r a * gen r b := by
  simp only [gen, hr a ha b hb, map_mul]

theorem gen_one {H : Subgroup G} {r : Rep n (Ol p)} (hr : IsHom H r) : gen r 1 = 1 := by
  have h := gen_mul hr H.one_mem H.one_mem
  rw [one_mul] at h
  have h2 := congrArg (fun x => (gen r 1)⁻¹ * x) h
  simp only [inv_mul_cancel, inv_mul_cancel_left] at h2
  exact h2.symm

theorem gen_inv {H : Subgroup G} {r : Rep n (Ol p)} (hr : IsHom H r) {a : G} (ha : a ∈ H) :
    gen r a⁻¹ = (gen r a)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← gen_mul hr (H.inv_mem ha) ha, inv_mul_cancel, gen_one hr]

theorem gen_conj {H : Subgroup G} {r : Rep n (Ol p)} (hr : IsHom H r) {a g b : G} (ha : a ∈ H) (hg : g ∈ H)
    (hb : b ∈ H) : (gen r (a⁻¹ * g * b)).val = (gen r a)⁻¹.val * (gen r g).val * (gen r b).val := by
  rw [gen_mul hr (H.mul_mem (H.inv_mem ha) hg) hb, gen_mul hr (H.inv_mem ha) hg, gen_inv hr ha]
  simp only [Units.val_mul]

theorem gen_ind {L M : Fld} {c N m : ℕ} {σ : Fin c → G} {e : Fin N ≃ Fin c × Fin m} {Z : Rep m (Ol p)}
    {ρ : Rep N (Ol p)} (hI : IsInducedInBasis L M σ e Z ρ) {g : G} (hg : g ∈ Gal L) (s t : Fin N) :
    (gen ρ g).val s t = if (σ (e s).1)⁻¹ * g * σ (e t).1 ∈ Gal M then
      (gen Z ((σ (e s).1)⁻¹ * g * σ (e t).1)).val (e s).2 (e t).2 else 0 := by
  have h := hI g hg s t
  show algebraMap (Ol p) (Ql p) ((ρ g).val s t) = _
  rw [h]
  split_ifs
  · rfl
  · exact map_zero _

end DeRhamReciprocity.GenericityAwayFromP.GenericFibreInduction
end
end
section

open scoped Matrix Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField

noncomputable section
namespace DeRhamReciprocity.GenericityAwayFromP.BlockConjugationCommute
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.GenericityAwayFromP.GenericFibreInduction

variable {p n d c N : ℕ} [Fact p.Prime]

def conjugatedMatrix (r : Rep n (Ol p)) (σ : Fin c → G) (T : Matrix (Fin n) (Fin n) (Ql p)) (i : Fin c) :
    Matrix (Fin n) (Fin n) (Ql p) := (gen r (σ i))⁻¹.val * T * (gen r (σ i)).val

def blk (d : ℕ) (r : Rep n (Ol p)) (σ : Fin c → G) (T : Matrix (Fin n) (Fin n) (Ql p)) (i : Fin c) :
    Matrix (Fin (n * d)) (Fin (n * d)) (Ql p) :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv (conjugatedMatrix r σ T i ⊗ₖ (1 : Matrix (Fin d) (Fin d) (Ql p)))

def bdiag {m : ℕ} (e : Fin N ≃ Fin c × Fin m) (Y : Fin c → Matrix (Fin m) (Fin m) (Ql p)) :
    Matrix (Fin N) (Fin N) (Ql p) :=
  Matrix.of fun s t => if (e s).1 = (e t).1 then Y (e s).1 (e s).2 (e t).2 else 0

theorem conjugatedMatrix_mul_eq_smul_mul {L : Fld} {r : Rep n (Ol p)} {σ : Fin c → G} {T : Matrix (Fin n) (Fin n) (Ql p)}
    (hr : IsHom (Gal L) r) (hσ : ∀ i, σ i ∈ Gal L) {g : G} (hg : g ∈ Gal L) {x : Ql p}
    (hT : T * (gen r g).val = x • ((gen r g).val * T)) (i j : Fin c) :
    conjugatedMatrix r σ T i * (gen r ((σ i)⁻¹ * g * σ j)).val = x • ((gen r ((σ i)⁻¹ * g * σ j)).val * conjugatedMatrix r σ T j) := by
  rw [gen_conj hr (hσ i) hg (hσ j)]
  simp only [conjugatedMatrix, Matrix.mul_assoc, Units.mul_inv_cancel_left]
  rw [← Matrix.mul_assoc T, hT]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]

theorem blk_comm {L : Fld} {r : Rep n (Ol p)} {X : Rep d (Ol p)} {σ : Fin c → G} {T : Matrix (Fin n) (Fin n) (Ql p)}
    (hr : IsHom (Gal L) r) (hσ : ∀ i, σ i ∈ Gal L) {g : G} (hg : g ∈ Gal L) {x : Ql p}
    (hT : T * (gen r g).val = x • ((gen r g).val * T)) (i j : Fin c) :
    blk d r σ T i * (gen (tn r X) ((σ i)⁻¹ * g * σ j)).val =
      x • ((gen (tn r X) ((σ i)⁻¹ * g * σ j)).val * blk d r σ T j) := by
  rw [GenericityDescent.generic_tensor_eq_reindex_kronecker]
  simp only [blk, Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, conjugatedMatrix_mul_eq_smul_mul hr hσ hg hT i j, one_mul, mul_one,
    Matrix.smul_kronecker]
  rfl

end DeRhamReciprocity.GenericityAwayFromP.BlockConjugationCommute
end
end
section

open scoped Matrix Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField

noncomputable section
namespace DeRhamReciprocity.GenericityAwayFromP.BlockDiagonalMultiplication
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.GenericityAwayFromP.GenericFibreInduction DeRhamReciprocity.GenericityAwayFromP.BlockConjugationCommute

variable {p m c N : ℕ} [Fact p.Prime]

theorem bdiag_mul {L M : Fld} {σ : Fin c → G} {e : Fin N ≃ Fin c × Fin m} {Z : Rep m (Ol p)} {ρ : Rep N (Ol p)}
    (hI : IsInducedInBasis L M σ e Z ρ) {g : G} (hg : g ∈ Gal L) (Y : Fin c → Matrix (Fin m) (Fin m) (Ql p)) (s t : Fin N) :
    (bdiag e Y * (gen ρ g).val) s t = if (σ (e s).1)⁻¹ * g * σ (e t).1 ∈ Gal M then
      (Y (e s).1 * (gen Z ((σ (e s).1)⁻¹ * g * σ (e t).1)).val) (e s).2 (e t).2 else 0 := by
  rw [Matrix.mul_apply, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Finset.sum_eq_single (e s).1]
  · simp only [bdiag, Matrix.of_apply, Equiv.apply_symm_apply, gen_ind hI hg, if_true]
    split_ifs with hc
    · rw [Matrix.mul_apply]
    · simp
  · intro b _ hb
    simp [bdiag, Ne.symm hb]
  · simp

theorem mul_bdiag {L M : Fld} {σ : Fin c → G} {e : Fin N ≃ Fin c × Fin m} {Z : Rep m (Ol p)} {ρ : Rep N (Ol p)}
    (hI : IsInducedInBasis L M σ e Z ρ) {g : G} (hg : g ∈ Gal L) (Y : Fin c → Matrix (Fin m) (Fin m) (Ql p)) (s t : Fin N) :
    ((gen ρ g).val * bdiag e Y) s t = if (σ (e s).1)⁻¹ * g * σ (e t).1 ∈ Gal M then
      ((gen Z ((σ (e s).1)⁻¹ * g * σ (e t).1)).val * Y (e t).1) (e s).2 (e t).2 else 0 := by
  rw [Matrix.mul_apply, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Finset.sum_eq_single (e t).1]
  · simp only [bdiag, Matrix.of_apply, Equiv.apply_symm_apply, gen_ind hI hg, if_true]
    split_ifs with hc
    · rw [Matrix.mul_apply]
    · simp
  · intro b _ hb
    simp [bdiag, hb]
  · simp

end DeRhamReciprocity.GenericityAwayFromP.BlockDiagonalMultiplication
end
end
section

open scoped Matrix Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField

noncomputable section
namespace DeRhamReciprocity.GenericityAwayFromP
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.GenericityAwayFromP.BlockConjugationCommute

theorem genericOfInduced_holds : GenericOfInduced := by
  intro p n d c N _ L M σ e r X ρ P hN hσ hr hI hg T hT
  have h0 : bdiag e (blk d r σ T) = 0 := hg _ fun g hgl => by
    ext s t
    rw [Matrix.smul_apply, BlockDiagonalMultiplication.bdiag_mul hI hgl.2, BlockDiagonalMultiplication.mul_bdiag hI hgl.2]
    split_ifs
    · rw [blk_comm hr.1 hσ hgl.2 (hT g hgl), Matrix.smul_apply]
    · simp
  obtain ⟨i, v⟩ := e ⟨0, hN⟩
  have hnd : 0 < n * d := Fin.pos v
  have hd : 0 < d := Nat.pos_of_ne_zero fun h => by simp [h] at hnd
  have hTi : conjugatedMatrix r σ T i = 0 := by
    ext a b
    obtain ⟨s, es⟩ : ∃ s, e s = (i, finProdFinEquiv (a, ⟨0, hd⟩)) := ⟨e.symm _, e.apply_symm_apply _⟩
    obtain ⟨t, et⟩ : ∃ t, e t = (i, finProdFinEquiv (b, ⟨0, hd⟩)) := ⟨e.symm _, e.apply_symm_apply _⟩
    have := congrFun (congrFun h0 s) t
    simp only [bdiag, Matrix.of_apply, es, et, if_true, blk, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_apply_apply, Matrix.kroneckerMap_apply, Matrix.zero_apply] at this
    rw [es, et, show finProdFinEquiv.symm (i, finProdFinEquiv (a, (⟨0, hd⟩ : Fin d))).2 = (a, ⟨0, hd⟩) from
      finProdFinEquiv.symm_apply_apply _, show finProdFinEquiv.symm (i, finProdFinEquiv (b, (⟨0, hd⟩ : Fin d))).2 =
      (b, ⟨0, hd⟩) from finProdFinEquiv.symm_apply_apply _] at this
    simpa using this
  have hT' : T = (gen r (σ i)).val * conjugatedMatrix r σ T i * (gen r (σ i))⁻¹.val := by
    simp only [conjugatedMatrix, Matrix.mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, Matrix.mul_one]
  rw [hT', hTi, Matrix.mul_zero, Matrix.zero_mul]

end DeRhamReciprocity.GenericityAwayFromP
end
end

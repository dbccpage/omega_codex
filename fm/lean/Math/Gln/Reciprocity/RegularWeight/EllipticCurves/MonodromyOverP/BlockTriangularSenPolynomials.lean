import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TateSen.ResiduesAndInertia
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.LefschetzShift
import Gln.Reciprocity.RegularWeight.EllipticCurves.MonodromyOverP.Statements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TateSen.SuccessiveApproximation
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CrystallinePotentialAutomorphy.StrongIrreducibilityReduction
import Gln.Reciprocity.RegularWeight.EllipticCurves.CMBase.HodgeTateWeights
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CrystallinePotentialAutomorphy.IntegralCharacterWeights
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.CrystallineLefschetz
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CrystallinePotentialAutomorphy.CharacterSubquotient
section

open scoped Matrix
open PadicHodge Matrix Polynomial

namespace SemistableCompatibility.BlockTriangularSen
noncomputable section
open Classical
variable {p : ℕ} [Fact p.Prime]

def upperLeftBlock {n₁ n₂ : ℕ} (A : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) (Qp p)) : Matrix (Fin n₁) (Fin n₁) (Qp p) :=
  A.submatrix (Fin.castAdd n₂) (Fin.castAdd n₂)

def lrBlk {n₁ n₂ : ℕ} (A : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) (Qp p)) : Matrix (Fin n₂) (Fin n₂) (Qp p) :=
  A.submatrix (Fin.natAdd n₁) (Fin.natAdd n₁)

def IsBlockUpperTriangular₃ {n₁ n₂ : ℕ} (A : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) (Qp p)) : Prop :=
  ∀ i : Fin n₂, ∀ j : Fin n₁, A (Fin.natAdd n₁ i) (Fin.castAdd n₂ j) = 0

theorem upperLeftBlock_mul₇ {n₁ n₂ : ℕ} {A B : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) (Qp p)} (hB : IsBlockUpperTriangular₃ B) :
    upperLeftBlock (A * B) = upperLeftBlock A * upperLeftBlock B := by
  unfold IsBlockUpperTriangular₃ at hB
  ext i j
  simp only [upperLeftBlock, submatrix_apply, mul_apply, Fin.sum_univ_add, hB, mul_zero, Finset.sum_const_zero, add_zero]

theorem lrBlk_mul {n₁ n₂ : ℕ} {A B : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) (Qp p)} (hA : IsBlockUpperTriangular₃ A) :
    lrBlk (A * B) = lrBlk A * lrBlk B := by
  unfold IsBlockUpperTriangular₃ at hA
  ext i j
  simp only [lrBlk, submatrix_apply, mul_apply, Fin.sum_univ_add, hA, zero_mul, Finset.sum_const_zero, zero_add]

theorem isBlockUpperTriangular_mul {n₁ n₂ : ℕ} {A B : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) (Qp p)} (hA : IsBlockUpperTriangular₃ A) (hB : IsBlockUpperTriangular₃ B) :
    IsBlockUpperTriangular₃ (A * B) := by
  unfold IsBlockUpperTriangular₃ at hA hB
  intro i j
  simp only [mul_apply, Fin.sum_univ_add, hA, hB, zero_mul, mul_zero, Finset.sum_const_zero, add_zero]

theorem upperLeftBlock_one₉ {n₁ n₂ : ℕ} : upperLeftBlock (1 : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) (Qp p)) = 1 :=
  submatrix_one _ (Fin.castAdd_injective _ _)

theorem lrBlk_one {n₁ n₂ : ℕ} : lrBlk (1 : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) (Qp p)) = 1 :=
  submatrix_one _ (Fin.natAdd_injective _ _)

theorem rep_one {n : ℕ} {H : Subgroup (Γ p)} {ρ : LRep p n} (hρ : IsRepL H ρ) : ρ 1 = 1 := by
  have h := hρ.2.1 1 H.one_mem 1 H.one_mem
  rw [one_mul] at h
  exact left_eq_mul.1 h

def BlkTri {n₁ n₂ : ℕ} (H : Subgroup (Γ p)) (ρ : LRep p (n₁ + n₂)) : Prop :=
  IsRepL H ρ ∧ ∀ g ∈ H, IsBlockUpperTriangular₃ (ρ g).val

theorem upperLeftBlock_inv {n₁ n₂ : ℕ} {H : Subgroup (Γ p)} {ρ : LRep p (n₁ + n₂)} {g : Γ p} (h : g ∈ H ∧ BlkTri H ρ) :
    upperLeftBlock (ρ g).val * upperLeftBlock (ρ g⁻¹).val = 1 := by
  rw [← upperLeftBlock_mul₇ (h.2.2 _ (H.inv_mem h.1)), ← Units.val_mul, ← h.2.1.2.1 g h.1 g⁻¹ (H.inv_mem h.1), mul_inv_cancel,
    rep_one h.2.1, Units.val_one, upperLeftBlock_one₉]

theorem upperLeftBlock_inv' {n₁ n₂ : ℕ} {H : Subgroup (Γ p)} {ρ : LRep p (n₁ + n₂)} {g : Γ p} (h : g ∈ H ∧ BlkTri H ρ) :
    upperLeftBlock (ρ g⁻¹).val * upperLeftBlock (ρ g).val = 1 := by
  rw [← upperLeftBlock_mul₇ (h.2.2 _ h.1), ← Units.val_mul, ← h.2.1.2.1 g⁻¹ (H.inv_mem h.1) g h.1, inv_mul_cancel,
    rep_one h.2.1, Units.val_one, upperLeftBlock_one₉]

theorem lrBlk_inv {n₁ n₂ : ℕ} {H : Subgroup (Γ p)} {ρ : LRep p (n₁ + n₂)} {g : Γ p} (h : g ∈ H ∧ BlkTri H ρ) :
    lrBlk (ρ g).val * lrBlk (ρ g⁻¹).val = 1 := by
  rw [← lrBlk_mul (h.2.2 _ h.1), ← Units.val_mul, ← h.2.1.2.1 g h.1 g⁻¹ (H.inv_mem h.1), mul_inv_cancel,
    rep_one h.2.1, Units.val_one, lrBlk_one]

theorem lrBlk_inv' {n₁ n₂ : ℕ} {H : Subgroup (Γ p)} {ρ : LRep p (n₁ + n₂)} {g : Γ p} (h : g ∈ H ∧ BlkTri H ρ) :
    lrBlk (ρ g⁻¹).val * lrBlk (ρ g).val = 1 := by
  rw [← lrBlk_mul (h.2.2 _ (H.inv_mem h.1)), ← Units.val_mul, ← h.2.1.2.1 g⁻¹ (H.inv_mem h.1) g h.1, inv_mul_cancel,
    rep_one h.2.1, Units.val_one, lrBlk_one]

def piece1 {n₁ n₂ : ℕ} (H : Subgroup (Γ p)) (ρ : LRep p (n₁ + n₂)) : LRep p n₁ := fun g =>
  if h : g ∈ H ∧ BlkTri H ρ then ⟨upperLeftBlock (ρ g).val, upperLeftBlock (ρ g⁻¹).val, upperLeftBlock_inv h, upperLeftBlock_inv' h⟩ else 1

def piece2 {n₁ n₂ : ℕ} (H : Subgroup (Γ p)) (ρ : LRep p (n₁ + n₂)) : LRep p n₂ := fun g =>
  if h : g ∈ H ∧ BlkTri H ρ then ⟨lrBlk (ρ g).val, lrBlk (ρ g⁻¹).val, lrBlk_inv h, lrBlk_inv' h⟩ else 1

theorem piece1_val {n₁ n₂ : ℕ} {H : Subgroup (Γ p)} {ρ : LRep p (n₁ + n₂)} (hB : BlkTri H ρ) {g : Γ p} (hg : g ∈ H) :
    (piece1 H ρ g).val = upperLeftBlock (ρ g).val := by
  simp only [piece1, dif_pos (And.intro hg hB)]

theorem piece2_val {n₁ n₂ : ℕ} {H : Subgroup (Γ p)} {ρ : LRep p (n₁ + n₂)} (hB : BlkTri H ρ) {g : Γ p} (hg : g ∈ H) :
    (piece2 H ρ g).val = lrBlk (ρ g).val := by
  simp only [piece2, dif_pos (And.intro hg hB)]

theorem piece1_rep {n₁ n₂ : ℕ} {H : Subgroup (Γ p)} {ρ : LRep p (n₁ + n₂)} (hB : BlkTri H ρ) : IsRepL H (piece1 H ρ) :=
  ⟨hB.1.1, fun a ha b hb => Units.ext (by
    rw [Units.val_mul, piece1_val hB ha, piece1_val hB hb, piece1_val hB (H.mul_mem ha hb), hB.1.2.1 a ha b hb,
      Units.val_mul, upperLeftBlock_mul₇ (hB.2 b hb)]),
    ((continuous_id.matrix_submatrix _ _).comp_continuousOn hB.1.2.2).congr fun _ hg => piece1_val hB hg⟩

theorem piece2_rep {n₁ n₂ : ℕ} {H : Subgroup (Γ p)} {ρ : LRep p (n₁ + n₂)} (hB : BlkTri H ρ) : IsRepL H (piece2 H ρ) :=
  ⟨hB.1.1, fun a ha b hb => Units.ext (by
    rw [Units.val_mul, piece2_val hB ha, piece2_val hB hb, piece2_val hB (H.mul_mem ha hb), hB.1.2.1 a ha b hb,
      Units.val_mul, lrBlk_mul (hB.2 a ha)]),
    ((continuous_id.matrix_submatrix _ _).comp_continuousOn hB.1.2.2).congr fun _ hg => piece2_val hB hg⟩

theorem piece_blk {n₁ n₂ : ℕ} {H : Subgroup (Γ p)} {ρ : LRep p (n₁ + n₂)} (hB : BlkTri H ρ) :
    PhiModuleTheory.T.Blk H ρ (piece1 H ρ) (piece2 H ρ) := by
  intro g hg
  refine ⟨(ρ g).val.submatrix (Fin.castAdd n₂) (Fin.natAdd n₁), ?_⟩
  rw [piece1_val hB hg, piece2_val hB hg]
  have hz := hB.2 g hg
  unfold IsBlockUpperTriangular₃ at hz
  ext i j
  refine Fin.addCases (fun a => ?_) (fun a => ?_) i <;> refine Fin.addCases (fun b => ?_) (fun b => ?_) j <;>
    simp [Matrix.reindex_apply, upperLeftBlock, lrBlk, hz]

theorem sen_split (hS : PhiModuleTheory.T.SenPolynomialLaws p) {n₁ n₂ : ℕ} {H : Subgroup (Γ p)} {ρ : LRep p (n₁ + n₂)} (hB : BlkTri H ρ)
    (δ : Γ p) {P : (Qp p)[X]} (hP : PhiModuleTheory.T.IsSen ρ δ P) : ∃ P₁ P₂, PhiModuleTheory.T.IsSen (piece1 H ρ) δ P₁ ∧
      PhiModuleTheory.T.IsSen (piece2 H ρ) δ P₂ ∧ P = P₁ * P₂ := by
  obtain ⟨P₁, h1⟩ := hS.ex _ H _ δ (piece1_rep hB)
  obtain ⟨P₂, h2⟩ := hS.ex _ H _ δ (piece2_rep hB)
  exact ⟨P₁, P₂, h1, h2, hS.blk _ _ H ρ _ _ δ P P₁ P₂ hB.1 (piece_blk hB) hP h1 h2⟩

theorem sen_conj (hS : PhiModuleTheory.T.SenPolynomialLaws p) {n : ℕ} {H U : Subgroup (Γ p)} {ρ ρ' : LRep p n} (X : GL (Fin n) (Qp p))
    (hU : IsOpen (U : Set (Γ p))) (hρ : IsRepL H ρ) (h : ∀ g ∈ U, ρ' g = X * ρ g * X⁻¹) {δ : Γ p}
    {P : (Qp p)[X]} (hP : PhiModuleTheory.T.IsSen ρ δ P) : PhiModuleTheory.T.IsSen ρ' δ P :=
  hS.res n U ρ ρ' X 1 δ P hU (by simpa using h) ⟨H, hρ⟩ (by simpa using hP)

theorem sen_eq (hS : PhiModuleTheory.T.SenPolynomialLaws p) {n : ℕ} {H U : Subgroup (Γ p)} {ρ ρ' : LRep p n}
    (hU : IsOpen (U : Set (Γ p))) (hρ : IsRepL H ρ) (h : ∀ g ∈ U, ρ' g = ρ g) {δ : Γ p}
    {P : (Qp p)[X]} (hP : PhiModuleTheory.T.IsSen ρ δ P) : PhiModuleTheory.T.IsSen ρ' δ P :=
  sen_conj hS 1 hU hρ (fun g hg => by simp [h g hg]) hP

theorem rep_conj {n : ℕ} {H : Subgroup (Γ p)} {ρ ρ' : LRep p n} (X : GL (Fin n) (Qp p)) (hρ : IsRepL H ρ)
    (h : ∀ g ∈ H, ρ' g = X * ρ g * X⁻¹) : IsRepL H ρ' :=
  ⟨hρ.1, fun a ha b hb => by rw [h a ha, h b hb, h _ (H.mul_mem ha hb), hρ.2.1 a ha b hb]; group,
    ((continuousOn_const (c := X.val).mul hρ.2.2).mul (continuousOn_const (c := X⁻¹.val))).congr fun g hg => by
      rw [h g hg, Units.val_mul, Units.val_mul]; rfl⟩

theorem wPol_eval {n : ℕ} (w : Fin n → ℤ) (x : Qp p) :
    (PhiModuleTheory.T.wPol (p := p) w).eval x = 0 ↔ ∃ l, x = w l := by
  simp only [PhiModuleTheory.T.wPol, eval_prod, eval_sub, eval_X, eval_C, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and,
    sub_eq_zero]

theorem sen_root (hS : PhiModuleTheory.T.SenPolynomialLaws p) {n : ℕ} {H : Subgroup (Γ p)} {ρ : LRep p n} (hT : IsHodgeTateLocal H ρ) {δ : Γ p}
    {M : Multiset ℤ} (hM : HasHT H ρ δ M) {P : (Qp p)[X]} (hP : PhiModuleTheory.T.IsSen ρ δ P) (x : Qp p) :
    P.eval x = 0 ↔ ∃ c ∈ M, x = c := by
  obtain ⟨a, ha, hb⟩ := PadicHodge.W.exists_hodgeTateBasis_of_isHodgeTateLocal hT hM
  rw [hS.uq n ρ δ P _ hP (hS.isSen_of_hodgeBasis n ρ δ a hb), wPol_eval, ← ha]
  simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨l, rfl⟩; exact ⟨a l, ⟨l, rfl⟩, rfl⟩
  · rintro ⟨c, ⟨l, rfl⟩, rfl⟩; exact ⟨l, rfl⟩

theorem sen_triv (hLL : PadicHodge.T.HodgeTateDeRhamProperties p) (hS : PhiModuleTheory.T.SenPolynomialLaws p) {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p)))
    {ρ : LRep p 1} (hρ : IsRepL H ρ) (h1 : ∀ g ∈ H, ρ g = 1) (δ : Γ p) {P : (Qp p)[X]} (hP : PhiModuleTheory.T.IsSen ρ δ P)
    (x : Qp p) : P.eval x = 0 ↔ x = 0 := by
  obtain ⟨hc, hw⟩ := hLL.triv 1 H hH
  have hT : IsHodgeTateLocal H (1 : LRep p 1) := hLL.hodgeTateOfDeRham _ _ _ (hLL.cris_dR _ _ _ hc)
  have hP' : PhiModuleTheory.T.IsSen (1 : LRep p 1) δ P := sen_eq hS hH hρ (fun g hg => (h1 g hg).symm) hP
  rw [sen_root hS hT (hw δ) hP' x]
  simp

end
end SemistableCompatibility.BlockTriangularSen
end
section

open scoped Matrix
open PadicHodge Matrix Polynomial SemistableCompatibility.BlockTriangularSen

namespace SemistableCompatibility.SubquotientBasisChange
noncomputable section
open Classical
variable {p : ℕ} [Fact p.Prime]

def changeOfBasisGL {N : ℕ} (e : Module.Basis (Fin N) (Qp p) (Fin N → Qp p)) : GL (Fin N) (Qp p) :=
  ⟨e.toMatrix (Pi.basisFun (Qp p) (Fin N)), (Pi.basisFun (Qp p) (Fin N)).toMatrix e,
    e.toMatrix_mul_toMatrix_flip _, (Pi.basisFun (Qp p) (Fin N)).toMatrix_mul_toMatrix_flip e⟩

theorem changeOfBasisGL_conj_apply {N : ℕ} (e : Module.Basis (Fin N) (Qp p) (Fin N → Qp p)) (A : Matrix (Fin N) (Fin N) (Qp p))
    (i j : Fin N) : ((changeOfBasisGL e).val * A * (changeOfBasisGL e)⁻¹.val) i j = e.repr (A *ᵥ e j) i := by
  have h := basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix (b := e)
    (b' := Pi.basisFun (Qp p) (Fin N)) (c := e) (c' := Pi.basisFun (Qp p) (Fin N)) (Matrix.toLin' A)
  rw [LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin'] at h
  have e1 : (changeOfBasisGL e).val * A * (changeOfBasisGL e)⁻¹.val =
      e.toMatrix (Pi.basisFun (Qp p) (Fin N)) * A * (Pi.basisFun (Qp p) (Fin N)).toMatrix e := rfl
  rw [e1, h, LinearMap.toMatrix_apply, Matrix.toLin'_apply]

def repInBasis {N : ℕ} (e : Module.Basis (Fin N) (Qp p) (Fin N → Qp p)) (ρ : LRep p N) : LRep p N := fun g =>
  changeOfBasisGL e * ρ g * (changeOfBasisGL e)⁻¹

theorem repInBasis_apply {N : ℕ} (e : Module.Basis (Fin N) (Qp p) (Fin N → Qp p)) (ρ : LRep p N) (g : Γ p)
    (i j : Fin N) : (repInBasis e ρ g).val i j = e.repr ((ρ g).val *ᵥ e j) i := by
  rw [← changeOfBasisGL_conj_apply]; rfl

theorem sq_sen (hS : PhiModuleTheory.T.SenPolynomialLaws p) {N k q r : ℕ} {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p)))
    {ρ : LRep p N} (hρ : IsRepL H ρ) (e : Module.Basis (Fin (k + q + r)) (Qp p) (Fin N → Qp p)) (R : LRep p q)
    (hW : ∀ g ∈ H, ∀ (i : Fin r) (j : Fin (k + q)),
      e.repr ((ρ g).val *ᵥ e (Fin.castAdd r j)) (Fin.natAdd (k + q) i) = 0)
    (hK : ∀ g ∈ H, ∀ (i : Fin q) (j : Fin k),
      e.repr ((ρ g).val *ᵥ e (Fin.castAdd r (Fin.castAdd q j))) (Fin.castAdd r (Fin.natAdd k i)) = 0)
    (hQ : ∀ g ∈ H, ∀ i j : Fin q,
      e.repr ((ρ g).val *ᵥ e (Fin.castAdd r (Fin.natAdd k j))) (Fin.castAdd r (Fin.natAdd k i)) = (R g).val i j)
    (δ : Γ p) {P : (Qp p)[X]} (hP : PhiModuleTheory.T.IsSen ρ δ P) : ∃ P₁, PhiModuleTheory.T.IsSen R δ P₁ ∧ P₁ ∣ P := by
  obtain rfl : N = k + q + r := by simpa using Module.finrank_eq_card_basis e
  have hρ' : IsRepL H (repInBasis e ρ) := rep_conj (changeOfBasisGL e) hρ (fun g _ => rfl)
  have hP' : PhiModuleTheory.T.IsSen (repInBasis e ρ) δ P := sen_conj hS (changeOfBasisGL e) hH hρ (fun g _ => rfl) hP
  have hB : BlkTri H (repInBasis e ρ) := ⟨hρ', fun g hg i j => by rw [repInBasis_apply]; exact hW g hg i j⟩
  obtain ⟨P₁₂, P₃, h12, -, e1⟩ := sen_split hS hB δ hP'
  have hB2 : BlkTri H (piece1 H (repInBasis e ρ)) := ⟨piece1_rep hB, fun g hg i j => by
    rw [piece1_val hB hg]; simp only [upperLeftBlock, submatrix_apply]; rw [repInBasis_apply]; exact hK g hg i j⟩
  obtain ⟨P₁, P₂, -, h2, e2⟩ := sen_split hS hB2 δ h12
  refine ⟨P₂, sen_eq hS hH (piece2_rep hB2) (fun g hg => Units.ext ?_) h2, ⟨P₁ * P₃, by rw [e1, e2]; ring⟩⟩
  symm
  ext i j
  rw [← hQ g hg i j, piece2_val hB2 hg]
  simp only [lrBlk, submatrix_apply]
  rw [piece1_val hB hg]
  simp only [upperLeftBlock, submatrix_apply]
  rw [repInBasis_apply]

theorem sq_top (hLL : PadicHodge.T.HodgeTateDeRhamProperties p) (hS : PhiModuleTheory.T.SenPolynomialLaws p) {N q : ℕ} {H : Subgroup (Γ p)}
    (hH : IsOpen (H : Set (Γ p))) {ρ : LRep p N} (hρ : IsRepL H ρ)
    (e : Module.Basis (Fin (q + 1)) (Qp p) (Fin N → Qp p)) (R : LRep p q)
    (hW : ∀ g ∈ H, ∀ j : Fin q, e.repr ((ρ g).val *ᵥ e (Fin.castAdd 1 j)) (Fin.natAdd q 0) = 0)
    (hQ : ∀ g ∈ H, ∀ i j : Fin q, e.repr ((ρ g).val *ᵥ e (Fin.castAdd 1 j)) (Fin.castAdd 1 i) = (R g).val i j)
    (hF : ∀ g ∈ H, (ρ g).val *ᵥ e (Fin.natAdd q 0) = e (Fin.natAdd q 0))
    (δ : Γ p) {P P₁ : (Qp p)[X]} (hP : PhiModuleTheory.T.IsSen ρ δ P) (hP₁ : PhiModuleTheory.T.IsSen R δ P₁) (x : Qp p) (hx : x ≠ 0)
    (h0 : P.eval x = 0) : P₁.eval x = 0 := by
  obtain rfl : N = q + 1 := by simpa using Module.finrank_eq_card_basis e
  have hρ' : IsRepL H (repInBasis e ρ) := rep_conj (changeOfBasisGL e) hρ (fun g _ => rfl)
  have hP' : PhiModuleTheory.T.IsSen (repInBasis e ρ) δ P := sen_conj hS (changeOfBasisGL e) hH hρ (fun g _ => rfl) hP
  have hB : BlkTri H (repInBasis e ρ) := ⟨hρ', fun g hg i j => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [repInBasis_apply]; exact hW g hg j⟩
  obtain ⟨Pa, Pb, ha, hb, e1⟩ := sen_split hS hB δ hP'
  have hRa : PhiModuleTheory.T.IsSen R δ Pa := sen_eq hS hH (piece1_rep hB) (fun g hg => Units.ext (by
    symm; ext i j; rw [← hQ g hg i j, piece1_val hB hg]; simp only [upperLeftBlock, submatrix_apply]; rw [repInBasis_apply])) ha
  have hu := hS.uq q R δ Pa P₁ hRa hP₁
  have h1 : ∀ g ∈ H, piece2 H (repInBasis e ρ) g = 1 := fun g hg => Units.ext (by
    ext i j
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    rw [piece2_val hB hg]; simp only [lrBlk, submatrix_apply]; rw [repInBasis_apply, hF g hg]; simp)
  have hb1 : Pb.eval x ≠ 0 := fun h => hx ((sen_triv hLL hS hH (piece2_rep hB) h1 δ hb x).1 h)
  rw [e1, eval_mul] at h0
  rw [← hu]
  exact (mul_eq_zero.1 h0).resolve_right hb1

theorem sq_top' (hLL : PadicHodge.T.HodgeTateDeRhamProperties p) (hS : PhiModuleTheory.T.SenPolynomialLaws p) {N q : ℕ} {H : Subgroup (Γ p)}
    (hH : IsOpen (H : Set (Γ p))) {ρ : LRep p N} (hρ : IsRepL H ρ)
    (e : Module.Basis (Fin (q + 1)) (Qp p) (Fin N → Qp p))
    (hW : ∀ g ∈ H, ∀ j : Fin q, e.repr ((ρ g).val *ᵥ e (Fin.castAdd 1 j)) (Fin.natAdd q 0) = 0)
    (hF : ∀ g ∈ H, (ρ g).val *ᵥ e (Fin.natAdd q 0) = e (Fin.natAdd q 0)) :
    ∃ R : LRep p q, IsRepL H R ∧
      (∀ g ∈ H, ∀ i j : Fin q, (R g).val i j = e.repr ((ρ g).val *ᵥ e (Fin.castAdd 1 j)) (Fin.castAdd 1 i)) ∧
      ∀ (δ : Γ p) (P P₁ : (Qp p)[X]), PhiModuleTheory.T.IsSen ρ δ P → PhiModuleTheory.T.IsSen R δ P₁ → ∀ x : Qp p, x ≠ 0 →
        P.eval x = 0 → P₁.eval x = 0 := by
  obtain rfl : N = q + 1 := by simpa using Module.finrank_eq_card_basis e
  have hρ' : IsRepL H (repInBasis e ρ) := rep_conj (changeOfBasisGL e) hρ (fun g _ => rfl)
  have hB : BlkTri H (repInBasis e ρ) := ⟨hρ', fun g hg i j => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [repInBasis_apply]; exact hW g hg j⟩
  have hE : ∀ g ∈ H, ∀ i j : Fin q, (piece1 H (repInBasis e ρ) g).val i j =
      e.repr ((ρ g).val *ᵥ e (Fin.castAdd 1 j)) (Fin.castAdd 1 i) := fun g hg i j => by
    rw [piece1_val hB hg]; simp only [upperLeftBlock, submatrix_apply]; rw [repInBasis_apply]
  exact ⟨_, piece1_rep hB, hE, fun δ P P₁ hP hP₁ x hx h0 =>
    sq_top hLL hS hH hρ e _ hW (fun g hg i j => (hE g hg i j).symm) hF δ hP hP₁ x hx h0⟩

end
end SemistableCompatibility.SubquotientBasisChange
end
section

open scoped Matrix Kronecker
open PadicHodge Matrix

namespace SemistableCompatibility.WeightDifferenceVector
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def matrixVectorizeEquiv (n : ℕ) : Matrix (Fin n) (Fin n) (Qp p) ≃ₗ[Qp p] (Fin (n * n) → Qp p) where
  toFun X t := X (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2
  invFun v i j := v (finProdFinEquiv (i, j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv X := by
    ext i j
    show X (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1 (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2 = X i j
    rw [Equiv.symm_apply_apply]
  right_inv v := by
    ext t
    show v (finProdFinEquiv ((finProdFinEquiv.symm t).1, (finProdFinEquiv.symm t).2)) = v t
    rw [Prod.mk.eta, Equiv.apply_symm_apply]

theorem matrixVectorizeEquiv_apply {n : ℕ} (X : Matrix (Fin n) (Fin n) (Qp p)) (i j : Fin n) :
    matrixVectorizeEquiv n X (finProdFinEquiv (i, j)) = X i j := by
  show X (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1 (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2 = X i j
  rw [Equiv.symm_apply_apply]

def contragredientLocalRep₂ {n : ℕ} (ρ : LRep p n) : LRep p n := fun g => ⟨(ρ g)⁻¹.valᵀ, (ρ g).valᵀ,
  by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one],
  by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]⟩

theorem isUnit_det_reindex_kronecker {n : ℕ} (A B : GL (Fin n) (Qp p)) :
    IsUnit (Matrix.reindex finProdFinEquiv finProdFinEquiv (A.val ⊗ₖ B.val)).det := by
  rw [Matrix.det_reindex_self, Matrix.det_kronecker]
  exact ((Matrix.isUnits_det_units A).pow _).mul ((Matrix.isUnits_det_units B).pow _)

def adjointLocalRep₂ {n : ℕ} (ρ : LRep p n) : LRep p (n * n) := fun g =>
  Matrix.nonsingInvUnit (Matrix.reindex finProdFinEquiv finProdFinEquiv ((ρ g).val ⊗ₖ (contragredientLocalRep₂ ρ g).val))
    (isUnit_det_reindex_kronecker (ρ g) (contragredientLocalRep₂ ρ g))

theorem adjointLocalRep_val₂ {n : ℕ} (ρ : LRep p n) (g : Γ p) :
    (adjointLocalRep₂ ρ g).val = Matrix.reindex finProdFinEquiv finProdFinEquiv ((ρ g).val ⊗ₖ (contragredientLocalRep₂ ρ g).val) := rfl

theorem adjointLocalRep_mulVec_vectorize {n : ℕ} (ρ : LRep p n) (g : Γ p) (X : Matrix (Fin n) (Fin n) (Qp p)) :
    (adjointLocalRep₂ ρ g).val *ᵥ matrixVectorizeEquiv n X = matrixVectorizeEquiv n ((ρ g).val * X * (ρ g)⁻¹.val) := by
  ext t
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective t
  rw [matrixVectorizeEquiv_apply, adjointLocalRep_val₂]
  simp only [mulVec, dotProduct, reindex_apply, submatrix_apply, Equiv.symm_apply_apply, contragredientLocalRep₂, Matrix.mul_apply]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [matrixVectorizeEquiv_apply, Finset.sum_mul, Equiv.symm_apply_apply, kronecker_apply, transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
  ring

theorem ht_adj (hLL : PadicHodge.T.HodgeTateDeRhamProperties p) {n : ℕ} {H : Subgroup (Γ p)} {ρ : LRep p n} (hd : DeR H ρ) {γ : Γ p}
    {M : Multiset ℤ} (hh : HasHT H ρ γ M) :
    IsHodgeTateLocal H (adjointLocalRep₂ ρ) ∧ HasHT H (adjointLocalRep₂ ρ) γ (M.bind fun x => (M.map fun y => -y).map (x + ·)) := by
  have hdu := hLL.dual n H ρ (contragredientLocalRep₂ ρ) (fun _ _ => rfl)
  have hten := hLL.tens n n H ρ (contragredientLocalRep₂ ρ) (adjointLocalRep₂ ρ) (fun _ _ => rfl)
  have htl := hLL.hodgeTateOfDeRham _ _ _ hd
  obtain ⟨htl', hmap⟩ := hdu.2.2 htl
  obtain ⟨hA, hf⟩ := hten.2.2 htl htl'
  exact ⟨hA, hf γ _ _ hh (hmap γ _ hh)⟩

theorem mem_diff {M : Multiset ℤ} {a b : ℤ} (ha : a ∈ M) (hb : b ∈ M) :
    a - b ∈ M.bind fun x => (M.map fun y => -y).map (x + ·) := by
  simp only [Multiset.mem_bind, Multiset.mem_map]
  exact ⟨a, ha, -b, ⟨b, hb, rfl⟩, by ring⟩

theorem of_mem_diff {M : Multiset ℤ} {c : ℤ} (h : c ∈ M.bind fun x => (M.map fun y => -y).map (x + ·)) :
    ∃ a ∈ M, ∃ b ∈ M, c = a - b := by
  simp only [Multiset.mem_bind, Multiset.mem_map] at h
  obtain ⟨a, ha, _, ⟨b, hb, rfl⟩, rfl⟩ := h
  exact ⟨a, ha, b, hb, by ring⟩

end
end SemistableCompatibility.WeightDifferenceVector
end
section

open scoped Matrix
open PadicHodge Matrix Polynomial SemistableCompatibility.BlockTriangularSen SemistableCompatibility.SubquotientBasisChange SemistableCompatibility.WeightDifferenceVector SemistableCompatibility.AppendedVectorIndependence

namespace SemistableCompatibility.AdjointSubquotient
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem conj_tr {m : ℕ} (A : GL (Fin m) (Qp p)) (Y : Matrix (Fin m) (Fin m) (Qp p)) :
    (A.val * Y * A⁻¹.val).trace = Y.trace := by
  rw [Matrix.trace_mul_cycle, Units.inv_mul, Matrix.one_mul]

theorem card_zero {H : Subgroup (Γ p)} {σ : LRep p 0} {γ : Γ p} {M : Multiset ℤ} (h : HasHT H σ γ M) : M = 0 := by
  refine Multiset.eq_zero_of_forall_notMem fun a ha => ?_
  have := h a
  rw [Module.finrank_zero_of_subsingleton] at this
  exact (Multiset.count_pos.2 ha).ne' this

theorem adSubQ_of (hLL : PadicHodge.T.HodgeTateDeRhamProperties p) (hS : PhiModuleTheory.T.SenPolynomialLaws p) : SemistableCompatibility.AdjointSubquotientSpread.AdSubQ p := by
  intro n m H ρ σ W f γ M M' hH hdρ hdσ hMρ hMσ hf hE a ha b hb hab
  have hm0 : m ≠ 0 := by
    rintro rfl
    rw [card_zero hMσ] at ha
    exact Multiset.notMem_zero a ha
  have hm : (m : Qp p) ≠ 0 := Nat.cast_ne_zero.2 hm0
  set bS := Module.finBasis (Qp p) (LinearMap.range f)
  choose c hc using fun j => LinearMap.mem_range.1 (bS j).2
  have hfc : (f ∘ c) = fun j => ((bS j : LinearMap.range f) : Matrix (Fin m) (Fin m) (Qp p)) := funext hc
  have hli : LinearIndependent (Qp p) (f ∘ c) := by
    rw [hfc]; exact bS.linearIndependent.map' (LinearMap.range f).subtype (LinearMap.range f).ker_subtype
  have hspan : Submodule.span (Qp p) (Set.range (f ∘ c)) = LinearMap.range f := by
    rw [hfc]
    have := Submodule.span_image (R := Qp p) (s := Set.range bS) (LinearMap.range f).subtype
    rw [bS.span_eq, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp] at this
    exact this
  have hr : ∀ w, f w ∈ Submodule.span (Qp p) (Set.range (f ∘ c)) := fun w => by
    rw [hspan]; exact LinearMap.mem_range_self f w
  have htr : ∀ X : Matrix (Fin m) (Fin m) (Qp p), X.trace = 0 ↔ X ∈ Submodule.span (Qp p) (Set.range (f ∘ c)) :=
    fun X => by rw [hspan]; exact hf X
  obtain ⟨d, hd1, hd2, hd3⟩ := sl_basis hm (f ∘ c) hli htr
  set dv := d.map (matrixVectorizeEquiv m)
  have hdv : ∀ i, dv i = matrixVectorizeEquiv m (d i) := fun i => d.map_apply _ _
  have hdr : ∀ x, dv.repr x = d.repr ((matrixVectorizeEquiv m).symm x) := fun x => rfl
  have hEc : ∀ g ∈ H, ∀ x : W, ∃ y : W, (y : Matrix (Fin n) (Fin n) (Qp p)) = (ρ g).val * x * (ρ g)⁻¹.val ∧
      f y = (σ g).val * f x * (σ g)⁻¹.val := fun g hg x => by
    obtain ⟨h, h'⟩ := hE g hg x
    exact ⟨_, rfl, h'⟩
  obtain ⟨htσ, hhσ⟩ := ht_adj hLL hdσ hMσ
  obtain ⟨R, -, hRe, hRroot⟩ := sq_top' hLL hS hH htσ.1 dv (fun g hg j => by
      rw [hdv, adjointLocalRep_mulVec_vectorize, hdr, LinearEquiv.symm_apply_apply, hd1]
      obtain ⟨y, -, hy⟩ := hEc g hg (c j)
      rw [Function.comp_apply, ← hy]
      exact hd3 _ ((hf _).2 (LinearMap.mem_range_self f y)))
    (fun g hg => by rw [hdv, adjointLocalRep_mulVec_vectorize, hd2, Matrix.mul_one, Units.mul_inv])
  obtain ⟨htρ, hhρ⟩ := ht_adj hLL hdρ hMρ
  obtain ⟨k, r, e, he1, he2, he3, he4, he5⟩ := v_basis f c hli hr
  set ev := e.map (matrixVectorizeEquiv n)
  have hev : ∀ i, ev i = matrixVectorizeEquiv n (e i) := fun i => e.map_apply _ _
  have her : ∀ x, ev.repr x = e.repr ((matrixVectorizeEquiv n).symm x) := fun x => rfl
  obtain ⟨Pρ, hPρ⟩ := hS.ex _ H _ γ htρ.1
  obtain ⟨P₁, hP₁, hdvd⟩ := sq_sen hS hH htρ.1 ev R
    (fun g hg i j => by
      rw [hev, adjointLocalRep_mulVec_vectorize, her, LinearEquiv.symm_apply_apply]
      obtain ⟨y, hy, -⟩ := hEc g hg ⟨_, he2 j⟩
      have hy' : (y : Matrix (Fin n) (Fin n) (Qp p)) = (ρ g).val * e (Fin.castAdd r j) * (ρ g)⁻¹.val := hy
      rw [← hy']
      exact he4 _ y.2 i)
    (fun g hg i j => by
      rw [hev, adjointLocalRep_mulVec_vectorize, her, LinearEquiv.symm_apply_apply]
      obtain ⟨w, hw, hw0⟩ := he3 j
      obtain ⟨y, hy, hfy⟩ := hEc g hg w
      rw [← hw, ← hy]
      exact he5 y (by rw [hfy, hw0, Matrix.mul_zero, Matrix.zero_mul]) i)
    (fun g hg i j => by
      rw [hev, adjointLocalRep_mulVec_vectorize, her, LinearEquiv.symm_apply_apply, hRe g hg i j, hdv, adjointLocalRep_mulVec_vectorize, hdr,
        LinearEquiv.symm_apply_apply, hd1, he1]
      obtain ⟨y, hy, hfy⟩ := hEc g hg (c j)
      rw [← hy, Function.comp_apply, ← hfy]
      exact mid_coord e he1 he5 y (fun i => d.repr (f y) (Fin.castAdd 1 i))
        (d_expand (f ∘ c) d hd1 hd3 _ ((hf _).2 (LinearMap.mem_range_self f y))) i)
    γ hPρ
  obtain ⟨Pσ, hPσ⟩ := hS.ex _ H _ γ htσ.1
  have hx : (((a - b : ℤ)) : Qp p) ≠ 0 := Int.cast_ne_zero.2 (sub_ne_zero.2 hab)
  have h0 := (sen_root hS htσ hhσ hPσ _).2 ⟨a - b, mem_diff ha hb, rfl⟩
  have h1 := hRroot γ Pσ P₁ hPσ hP₁ _ hx h0
  have h2 := Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hdvd h1
  obtain ⟨c', hc', hx'⟩ := (sen_root hS htρ hhρ hPρ _).1 h2
  obtain ⟨c₁, hc₁, d₁, hd₁, rfl⟩ := of_mem_diff hc'
  exact ⟨c₁, hc₁, d₁, hd₁, Int.cast_injective hx'⟩

end
end SemistableCompatibility.AdjointSubquotient

namespace SemistableCompatibility.I
variable {p : ℕ} [Fact p.Prime]

theorem adSubQ_holds (hLL : PadicHodge.T.HodgeTateDeRhamProperties p) : SemistableCompatibility.AdjointSubquotientSpread.AdSubQ p :=
  SemistableCompatibility.AdjointSubquotient.adSubQ_of hLL (PhiModuleTheory.T.lawSMain p)

end SemistableCompatibility.I
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField

noncomputable section
namespace SemistableCompatibility.I
namespace LineCharacterMultiplicative
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.N DeRhamReciprocity.F StableLineCharacter TateModuleNonzeroMonodromy EllipticBigImage InvariantLineCharacter

variable {p : ℕ} [Fact p.Prime]

theorem lineChar_eq_one_or_neg_one_on_decomposition (mZ : TotallyRealModularity.TateModuleNonIntegralJ) (eI : EzI) {M : Fld} [NumberField M] {U : Set (Ideal Zb)} {W : WeierstrassCurve Qb}
    {e : ℕ → Fin 2 → EllipticTateModule.Pt W} {ρ : Rep 2 ℤ_[p]} {v : Fin 2 → Ql p} {χ : G → (Ql p)ˣ}
    (hL : StableLineInCohomology p M U W e ρ v χ) {P : Ideal Zb} (hP : P.IsMaximal) (hp : (p : Zb) ∉ P) (hj : ¬ TotallyRealModularity.IsJIntegralAt W P) :
    ∀ h ∈ loc M P, (χ h : Ql p) = 1 ∨ (χ h : Ql p) = -1 := by
  have ovr := hL.curveCondition.ovr
  haveI := cM_ell M W ovr
  have := ovr.fd
  obtain ⟨δ, -, ⟨N₀, f₀, hδ⟩, -, -, hl⟩ := mZ M (cM M W ovr) P hP (not_jInt_of_not_jIntP ovr hP hj)
  obtain ⟨⟨X, hX⟩, hK⟩ := hl p e ρ hp hL.tate
  obtain ⟨u, hu, hne⟩ := hK (M ⊔ N₀) le_sup_left inferInstance
  have hu' := Subgroup.mem_inf.1 hu
  have uM : u ∈ Gal M := gal_anti le_sup_left hu'.2
  have ul : u ∈ loc M P := Subgroup.mem_inf.2 ⟨Ideal.inertia_le_stabilizer P hu'.1, uM⟩
  have d1 : δ u = 1 := hδ u (Subgroup.mem_inf.2 ⟨ul, gal_anti le_sup_right hu'.2⟩)
  have e1 : EllipticTateModule.ez p u = 1 := eI p P hP hp u hu'.1
  have huni : ((gen (EllipticTateModule.du ρ) u).val - 1) ^ 2 = 0 := by
    obtain ⟨h10, h00, h11⟩ := hX u ul
    rw [d1] at h00 h11
    rw [e1] at h00
    exact uni_gen (conj_sq (X := X) (tri_sq h10 (by rw [h00]; simp) (by rw [h11]; simp)))
  obtain ⟨-, Q, -, -, hQu⟩ := EigenvectorDecomposition.uniq _ (sub_ne_zero.2 (gen_ne hne)) (by rw [← sq]; exact huni)
  set w := (hQ p).mapMatrix X.valᵀ *ᵥ ![0, 1] with hw
  have hact : ∀ g ∈ loc M P, (gen (EllipticTateModule.du ρ) g).val *ᵥ w = (hQ p) ((X * ρ g * X⁻¹).val 1 1) • w := by
    intro g hg
    obtain ⟨a10, a00, a11⟩ := hX g hg
    have h00' : (X * ρ g * X⁻¹).val 0 0 ≠ 0 := by
      rw [a00]
      exact mul_ne_zero (fun h => by have := d_sq (p := p) (δ g); rw [h, zero_mul] at this; exact zero_ne_one this)
        (Units.ne_zero _)
    rw [hw, act_w ρ g X a10 h00']
    congr 2
    obtain ⟨-, b11⟩ := tri_inv _ a10 h00'
    have s := d_sq (p := p) (δ g)
    rw [← a11] at s
    calc _ = (X * ρ g * X⁻¹)⁻¹.val 1 1 * ((X * ρ g * X⁻¹).val 1 1 * (X * ρ g * X⁻¹).val 1 1) := by rw [s, mul_one]
      _ = _ := by rw [← mul_assoc, b11, one_mul]
  have hvw : v ∈ Submodule.span (Ql p) {w} := by
    have sv := hQu (Submodule.span (Ql p) {v}) (Submodule.span_singleton_eq_bot.not.2 hL.nz) (span_ne_top v)
      (span_stab _ v _ (hL.eig u uM))
    have sw := hQu (Submodule.span (Ql p) {w}) (Submodule.span_singleton_eq_bot.not.2 (w_ne X)) (span_ne_top w)
      (span_stab _ w _ (hact u ul))
    exact (sw v).2 ((sv v).1 (Submodule.mem_span_singleton_self v))
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 hvw
  intro h hh
  have c1 := hL.eig h (Subgroup.mem_inf.1 hh).2
  have c2 : (gen (EllipticTateModule.du ρ) h).val *ᵥ v = (hQ p) ((X * ρ h * X⁻¹).val 1 1) • v := by
    rw [← hs, Matrix.mulVec_smul, hact h hh, smul_comm]
  have c3 : (χ h : Ql p) = (hQ p) ((X * ρ h * X⁻¹).val 1 1) := smul_left_injective _ hL.nz (c1.symm.trans c2)
  obtain ⟨-, -, a11⟩ := hX h hh
  rw [c3, a11]
  rcases Int.units_eq_one_or (δ h) with hd | hd <;> simp [hd]


end LineCharacterMultiplicative
end SemistableCompatibility.I
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace SemistableCompatibility.I

theorem ellipticCrystallineGoodPlaces_of (hC : EllipticTateModule.T.GoodReductionCrystalline) (hD : EllipticTateModule.T.TateDeterminantCyclotomic) (hX : EllipticTateModule.T.TateModuleExistence) (hB : T.CurveBigImage) (h0 : DeRhamReciprocity.JointDensityDichotomy) (h1 : DeRhamReciprocity.JointDensityByDimension) :
    T.EllipticCrystallineGoodPlaces := by
  intro p _ M _ U W e ρ hM hU hne hW hρ P hP hpP hPU j hj
  have hrep : IsRep (Gal M) (EllipticTateModule.du ρ) := (((hX M W hW.ovr).2.2.2.2 p).2 e ρ hρ).2.1
  have hirr : Irr (Gal M) (gen (EllipticTateModule.du ρ)) :=
    (h1 h0 p 2 2 M (EllipticTateModule.du ρ) (EllipticTateModule.du ρ) hW.ovr.fd hrep hrep (hB p M U W e ρ hM hU hne hW hρ)).2.1 M le_rfl
      hW.ovr.fd
  obtain ⟨a, hga, -⟩ := hW.ord P hP hpP hPU
  obtain ⟨hcr, Mh, hdR, hwt⟩ := (hC p M W e ρ P a hW.ovr hρ hirr hP hga hpP).2
  have hall : ∀ j' : Qb →+* Ql p, PadicHodge.Ind j' P → Mh j' = {0, 1} := fun j' hj' => by
    have hdet : ∀ g ∈ PadicHodge.localGaloisComap j' M P,
        (PadicHodge.localPullbackRep j' (EllipticTateModule.du ρ) g).val.det * ((PadicHodge.epsL g : (PadicHodge.Qp p)ˣ) : PadicHodge.Qp p) = 1 := fun g hg => by
      rw [← (PadicHodge.trans p).eps j' g]
      exact DeRhamReciprocity.N.CurveWithPrescribedPoles.DeterminantOfDualTateModule.det_dual_mul_cyclotomic_eq_one ρ (PadicHodge.res j' g) (hD p M W e ρ hW.ovr hρ _ hg.2)
    exact DeRhamReciprocity.N.CurveWithPrescribedPoles.HodgeTateWeightUniqueness₂.key (PadicHodge.local_admissibility_laws p) (hdR.2 j' hj').1 (hdR.2 j' hj').2 (hwt j' hj') hdet
  refine ⟨PadicHodge.localGaloisComap j M P, le_rfl, ((PadicHodge.trans p).op P j M hj hW.ovr.fd).1, hcr.2 j hj, (hdR.2 j hj).1,
    fun γ => ?_⟩
  have h := PadicHodge.deRhamWithHodgeTateWeights.ht hdR hj γ
  rwa [hall _ (LarsenPink.Ind.gal hj γ)] at h

end SemistableCompatibility.I
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField

noncomputable section
namespace SemistableCompatibility
namespace LineCharacterIntegralDeRham
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.N SemistableCompatibility.I LineCharacterProperties LineCharacterProperties.EigenvalueNormBound LineCharacterProperties.EigenvalueUnit LineCharacterProperties.LineCharacterGeometric LocalConditionCongr

variable {p : ℕ} [Fact p.Prime] {M : Fld} [NumberField M] {U : Set (Ideal Zb)} {W : WeierstrassCurve Qb}
  {e : ℕ → Fin 2 → EllipticTateModule.Pt W} {ρ : Rep 2 ℤ_[p]} {v : Fin 2 → Ql p} {χ : G → (Ql p)ˣ}

theorem exists_integral_model_lineChar (hX : EllipticTateModule.T.TateModuleExistence) (hl : StableLineCharacter.StableLineInCohomology p M U W e ρ v χ) :
    ∃ r : Rep 1 (Ol p), IsRep (Gal M) r ∧ ∀ g ∈ Gal M, gen r g = RegularReciprocity.chRep χ g := by
  have hR : IsRep (Gal M) (EllipticTateModule.du ρ) := (((hX M W hl.curveCondition.ovr).2.2.2.2 p).2 e ρ hl.tate).2.1
  have hI : ∀ g ∈ Gal M, ‖(χ g : Ql p)‖ ≤ 1 ∧ ‖(((χ g)⁻¹ : (Ql p)ˣ) : Ql p)‖ ≤ 1 := fun g hg =>
    ⟨norm_eig (fun i j => by rw [gen_ent]; exact norm_coe_integer_le_one₅ _) hl.nz (hl.eig g hg),
     norm_eig (B := ((gen (EllipticTateModule.du ρ) g)⁻¹).val) (fun i j => by rw [gen_inv_ent]; exact norm_coe_integer_le_one₅ _) hl.nz
      (eig_inv (hl.eig g hg))⟩
  have hM : ∀ a ∈ Gal M, ∀ b ∈ Gal M, χ (a * b) = χ a * χ b := by
    intro a ha b hb
    apply Units.ext
    refine eig_eq hl.nz (hl.eig _ (mul_mem ha hb)) ?_
    have : gen (EllipticTateModule.du ρ) (a * b) = gen (EllipticTateModule.du ρ) a * gen (EllipticTateModule.du ρ) b := by
      simp only [gen, hR.1 a ha b hb, map_mul]
    rw [this, Units.val_mul, ← Matrix.mulVec_mulVec, hl.eig b hb, Matrix.mulVec_smul, hl.eig a ha, smul_smul,
      Units.val_mul, mul_comm]
  have hc : ContinuousOn (fun g => (χ g : Ql p)) (Gal M) := by
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra h
      push Not at h
      exact hl.nz (funext h)
    have h1 : ContinuousOn (fun g => ((gen (EllipticTateModule.du ρ) g).val *ᵥ v) i / v i) (Gal M) :=
      (((continuous_apply i).comp (continuous_id.matrix_mulVec continuous_const)).comp_continuousOn hR.2).div_const _
    refine h1.congr fun g hg => ?_
    simp only [hl.eig g hg, Pi.smul_apply, smul_eq_mul]
    field_simp
  have h2 : ContinuousOn (fun g => (RegularReciprocity.chRep χ g).val) (Gal M) := by
    refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
    simpa [RegularReciprocity.chRep, Subsingleton.elim i j] using hc
  refine ⟨intModel χ, ⟨fun a ha b hb => ?_, h2.congr fun g hg => by rw [generic_intModel_eq (hI g hg)]⟩, fun g hg => generic_intModel_eq (hI g hg)⟩
  simp only [intModel, ← map_mul]
  congr 1
  apply Units.ext
  apply Subtype.ext
  show ((unitOf χ (a * b) : Ol p) : Ql p) = ((unitOf χ a : Ol p) : Ql p) * ((unitOf χ b : Ol p) : Ql p)
  rw [coe_unitOf₂ (hI _ (mul_mem ha hb)), coe_unitOf₂ (hI a ha), coe_unitOf₂ (hI b hb), hM a ha b hb, Units.val_mul]

theorem deRham_of_trivial_or_det (H : RegularReciprocity.Hodge) (hX : EllipticTateModule.T.TateModuleExistence) (hT : EllipticTateModule.T.TateDeterminantCyclotomic) (hl : StableLineCharacter.StableLineInCohomology p M U W e ρ v χ)
    (hc : (∀ g ∈ Gal M, (χ g : Ql p) = 1) ∨ ∀ g ∈ Gal M, (χ g : Ql p) = (gen (EllipticTateModule.du ρ) g).val.det) :
    ∃ μ : RegularReciprocity.HTw p, RegularReciprocity.Geo .dR M μ (RegularReciprocity.chRep χ) := by
  have hR : IsRep (Gal M) (EllipticTateModule.du ρ) := (((hX M W hl.curveCondition.ovr).2.2.2.2 p).2 e ρ hl.tate).2.1
  have fd : FiniteDimensional ℚ M := hl.curveCondition.ovr.fd
  obtain ⟨a, hm, ha⟩ : ∃ a : ℤ, (∀ g ∈ Gal M, ∀ h ∈ Gal M, χ (g * h) = χ g * χ h) ∧
      ∀ g ∈ Gal M, (χ g : Ql p) = DworkFamily.St.eps p g ^ a := by
    rcases hc with h1 | h2
    · refine ⟨0, fun g hg h hh => Units.ext ?_, fun g hg => by rw [h1 g hg, zpow_zero]⟩
      rw [Units.val_mul, h1 _ (mul_mem hg hh), h1 g hg, h1 h hh, one_mul]
    · refine ⟨-1, fun g hg h hh => Units.ext ?_, fun g hg => by rw [h2 g hg, LineCharacterCyclotomicDet.det_dual_tateModule_eq_inv_cyclotomic hT hl.curveCondition.ovr hl.tate hg]⟩
      rw [Units.val_mul, h2 _ (mul_mem hg hh), h2 g hg, h2 h hh, LineCharacterCyclotomicDet.gen_mul hR hg hh, Units.val_mul, Matrix.det_mul]
  have hp : RegularReciprocity.Geo .pcr M (fun _ => {-a}) (RegularReciprocity.chRep χ) := (H.twist p).2 M M a χ fd le_rfl hm ha
  exact ⟨_, (H.kind p 1 .dR M _ _ fd).1 hp⟩

theorem deRham_char_of_local (hX : EllipticTateModule.T.TateModuleExistence) (hT : EllipticTateModule.T.TateModuleGoodReduction) (hG : EllipticTateModule.T.GoodReductionBasics) (hl : StableLineCharacter.StableLineInCohomology p M U W e ρ v χ)
    (r : Rep 1 (Ol p)) (hr : IsRep (Gal M) r) (hre : ∀ g ∈ Gal M, gen r g = RegularReciprocity.chRep χ g)
    (hloc : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → ∀ j, PadicHodge.Ind j P →
      PadicHodge.DeR (PadicHodge.localGaloisComap j M P) (PadicHodge.localPullbackRep j r) ∧ ∃ m, WtAt M r j m) :
    ∃ μ : RegularReciprocity.HTw p, RegularReciprocity.Geo .dR M μ (RegularReciprocity.chRep χ) := by
  obtain ⟨B, hB⟩ := (DualTateModuleGoodPlaces.isRep_and_unramified_ae_dual_tateModule hX hT hG hl.curveCondition.ovr hl.tate).2
  have heq : ∀ (P : Ideal Zb) (j : Qb →+* Ql p), ∀ γ ∈ PadicHodge.localGaloisComap j M P,
      PadicHodge.localPullbackRep j r γ = DworkFamily.St.pullbackToLocalGalois j (RegularReciprocity.chRep χ) γ := fun P j γ hγ => hre _ hγ.2
  refine ⟨muOf M r, ⟨fun a ha b hb => ?_, ?_⟩, ⟨B, fun P hP hoff g hg => ?_⟩,
    fun P hP hp => ⟨trivial, fun j hj => ?_⟩, fun j => muOf_card M r j⟩
  · rw [← hre _ (mul_mem ha hb), ← hre a ha, ← hre b hb]
    simp only [gen, hr.1 a ha b hb, map_mul]
  · exact hr.2.congr fun g hg => by simp only [hre g hg]
  · have h1 := hB P hP hoff g hg
    have h3 := hl.eig g hg.2
    have h4 : (gen (EllipticTateModule.du ρ) g).val = 1 := by simp [gen, h1]
    rw [h4, Matrix.one_mulVec] at h3
    have h5 : (χ g : Ql p) = 1 := (smul_left_injective (Ql p) hl.nz (h3.symm.trans (one_smul _ v).symm))
    ext i j
    simp [RegularReciprocity.chRep, h5]
  · obtain ⟨hd, hq⟩ := hloc P hP hp j hj
    obtain ⟨P', -, -, hj', hht, -⟩ := muOf_spec hq
    have : P' = P := Ideal.ext fun x => (hj' x).trans (hj x).symm
    subst this
    exact ⟨deRham_congr₂ (heq _ _) hd, hasHodgeTateWeights_congr (heq _ _) hht⟩

end LineCharacterIntegralDeRham
end SemistableCompatibility
end
end
section

open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain CategoryTheory Limits AlgebraicGeometry UnitarySimilitudeShimura IsLocalRing
open EtaleCohomologyTheory.Van LinearMap
open scoped Classical Matrix TensorProduct

noncomputable section
namespace SemistableCompatibility
namespace LineCharacterCrystalline
open EllipticTateModule EllipticTateModule.Cr DeRhamReciprocity DeRhamReciprocity.N SemistableCompatibility.I

theorem crisBox_line_of_not_mem (hH0 : LineCharacterProperties.CrystallineCaseHypotheses) (l : ℕ) [Fact l.Prime] (k : Fld) [NumberField k] (U0 : Set (Ideal Zb))
    (W : WeierstrassCurve Qb) (e : ℕ → Fin 2 → EllipticTateModule.Pt W) (ρ : Rep 2 ℤ_[l]) (v0 : Fin 2 → Ql l) (χ : G → (Ql l)ˣ)
    (hL : StableLineCharacter.StableLineInCohomology l k U0 W e ρ v0 χ) (hn1 : ∃ g ∈ Gal k, (χ g : Ql l) ≠ 1)
    (hnd : ∃ g ∈ Gal k, (χ g : Ql l) ≠ (gen (EllipticTateModule.du ρ) g).val.det)
    (r : Rep 1 (Ol l)) (hr : IsRep (Gal k) r) (er : ∀ g ∈ Gal k, gen r g = RegularReciprocity.chRep χ g)
    (P : Ideal Zb) (hm : P.IsMaximal) (hl : (l : Zb) ∈ P) (hU : P ∉ U0) : UnitarySimilitudeShimura.CrisBox 1 k P r := by
  obtain ⟨hc, hCh, hS, hP, hX, _hB, hT, _hD, h2⟩ := hH0
  have hW := hL.curveCondition.ovr
  have hρ := hL.tate
  obtain ⟨a, ⟨O, C, W', hO, hC, hG, _⟩, _⟩ := hL.curveCondition.ord P hm hl hU
  have fd := hW.fd
  have := nf k
  obtain ⟨H, hH, hCr⟩ := hc l
  obtain ⟨hom, rep, -⟩ := ((hX k W hW).2.2.2.2 l).2 e ρ hρ
  obtain ⟨W₁, e₁⟩ : ∃ W₁ : WeierstrassCurve k, C • W = W₁.map (algebraMap k Qb) :=
    ⟨(⟨Units.mk0 ⟨_, hC.1⟩ fun h => C.u.ne_zero (congrArg Subtype.val h), ⟨_, hC.2.1⟩, ⟨_, hC.2.2.1⟩, ⟨_, hC.2.2.2⟩⟩ :
      VariableChange k) • ⟨⟨_, hW.a₁⟩, ⟨_, hW.a₂⟩, ⟨_, hW.a₃⟩, ⟨_, hW.a₄⟩, ⟨_, hW.a₆⟩⟩, by
      rw [← map_variableChange]; congr 1; ext <;> rfl⟩
  obtain ⟨i1, i2, i3, i4, i6, iΔ⟩ := e₁ ▸ hG.int
  rw [map_Δ] at iΔ
  have Δ0 : W₁.Δ ≠ 0 := fun h => by simp [h] at iΔ
  let R := Subring.closure {W₁.a₁, W₁.a₂, W₁.a₃, W₁.a₄, W₁.a₆, W₁.Δ⁻¹}
  have m := @Subring.subset_closure _ _ {W₁.a₁, W₁.a₂, W₁.a₃, W₁.a₄, W₁.a₆, W₁.Δ⁻¹}
  let V : WeierstrassCurve R := ⟨⟨W₁.a₁, m (by simp)⟩, ⟨W₁.a₂, m (by simp)⟩, ⟨W₁.a₃, m (by simp)⟩,
    ⟨W₁.a₄, m (by simp)⟩, ⟨W₁.a₆, m (by simp)⟩⟩
  have hV : IsUnit V.Δ := .of_mul_eq_one ⟨W₁.Δ⁻¹, m (by simp)⟩
    (Subtype.ext (((V.map_Δ R.subtype).symm ▸ mul_inv_cancel₀ Δ0 : R.subtype V.Δ * _ = 1)))
  obtain ⟨X, f, hf, b, hb, lift⟩ := hS R V hV
  have hg : IsHom (Gal k) (gen (du ρ)) := UnitarySimilitudeShimura.Cr.genHom rep.1
  let μ : Gal k →* Module.End (Ql l) (Fin 2 → Ql l) := Matrix.toLinAlgEquiv'.toMonoidHom.comp (AutomorphicRepresentationsGL.GaloisRepresentationBasics.toH hg)
  have tμ : ∀ g : Gal k, trace _ _ (μ g) = (gen (du ρ) g).val.trace := fun g => Matrix.trace_toLin'_eq _
  let t := tt H (pullback.snd f (spectrumMap₂ R.subtype))
  have fin := fun {w : HeightOneSpectrum (𝓞 k)} (ψ : R →+* LocalizedIntegers w) =>
    (hH.fin _ 1 (ShimuraTowerCohomology.smoothProjective_baseChange (LocalizedIntegers.toQ w) (ShimuraTowerCohomology.smoothProjective_baseChange ψ hf))).1
  have tr : ∀ {w : HeightOneSpectrum (𝓞 k)} {ψ : R →+* LocalizedIntegers w}, (LocalizedIntegers.toK w).comp ψ = R.subtype → ∀ i (g : Gal k),
      trace _ _ (rp hH (pullback.snd f (spectrumMap₂ ψ)) ShimuraTowerCohomology.gal_comp_localizedIntegers_toQ i g) = t i g := fun {_ ψ} e i g => by
    have := fin ψ i
    exact (trace_baseChange _ _).trans (congrArg _ (tr_eq hH e i g.2))
  have key : ∀ g ∈ Gal k, t 0 g + t 2 g + (gen (du ρ) g).val.trace = t 1 g + 1 + (gen (du ρ) g).val.det := fun g hg' => by
    have c := fun i => cont hH (ShimuraTowerCohomology.smoothProjective_baseChange R.subtype hf) i
    refine AutomorphicRepresentationsGL.GaloisRepresentationBasics.dense_frob hCh fd (((c 0).add (c 2)).add (continuous_id.matrix_trace.comp_continuousOn rep.2))
      (((c 1).add continuousOn_const).add (continuous_id.matrix_det.comp_continuousOn rep.2))
      (AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_mono (AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_and (AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_l (l := l)) (AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_and (rng_ae W₁.a₁) (AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_and (rng_ae W₁.a₂)
        (AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_and (rng_ae W₁.a₃) (AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_and (rng_ae W₁.a₄) (AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_and (rng_ae W₁.a₆) (rng_ae W₁.Δ⁻¹)))))))
        fun P _ ⟨hl, j1, j2, j3, j4, j6, jΔ⟩ φ hφ => ?_) hg'
    exact frob_id hH hP h2 hT hW hρ hom rep V hV hf b hb lift hC (e₁.trans (by rw [← map_map]; rfl)) hl
      (Subring.closure_le.2 (by simp only [Set.insert_subset_iff, Set.singleton_subset_iff]; exact ⟨j1 _ (ov k P) rfl,
        j2 _ (ov k P) rfl, j3 _ (ov k P) rfl, j4 _ (ov k P) rfl, j6 _ (ov k P) rfl, jΔ _ (ov k P) rfl⟩)) hφ
  let v := ov k P
  have le := O.valuation_le_one_iff
  obtain ⟨ψ, eψ⟩ := ex_psi R (Subring.closure_le.2 (by
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨rng_O v hO ((le _).1 i1), rng_O v hO ((le _).1 i2), rng_O v hO ((le _).1 i3), rng_O v hO ((le _).1 i4),
      rng_O v hO ((le _).1 i6), rng_O v hO ((le _).1 (by rw [IntermediateField.coe_inv, map_inv₀]; exact (inv_eq_one.2 iΔ).le))⟩))
  have := fin ψ
  let L := fun {B : Type} [Ring B] [Algebra (Ql l) B] (x : Gal k →* B) => MonoidAlgebra.lift (Ql l) B (Gal k) x
  have hg1 : IsHom (Gal k) (gen r) := UnitarySimilitudeShimura.Cr.genHom hr.1
  let μ1 : Gal k →* Module.End (Ql l) (Fin 1 → Ql l) := Matrix.toLinAlgEquiv'.toMonoidHom.comp (AutomorphicRepresentationsGL.GaloisRepresentationBasics.toH hg1)
  let χa := L (Matrix.detMonoidHom.comp (AutomorphicRepresentationsGL.GaloisRepresentationBasics.toH hg1))
  have h00 : ∀ g : Gal k, (gen r g).val 0 0 = χ g := fun g => by rw [er g g.2]; simp [RegularReciprocity.chRep]
  have h0d : ∀ g : Gal k, (gen r g).val default default = χ g := fun g => h00 g
  have hdet : ∀ g : Gal k, (gen r g).val.det = χ g := fun g => by rw [Matrix.det_fin_one, h00]
  have hmv : ∀ g : Gal k, ∀ y, (gen r g).val *ᵥ y = (χ g : Ql l) • y := fun g y => by
    ext i; fin_cases i; simp [Matrix.mulVec, dotProduct, h00]
  have hμ1 : ∀ x y, L μ1 x y = χa x • y := fun x y => by
    induction x using MonoidAlgebra.induction_on with
    | of g => simp [L, μ1, χa, AutomorphicRepresentationsGL.GaloisRepresentationBasics.toH, hdet, hmv, h0d]; exact congrArg (· • _) (h00 g).symm
    | add x z a b => simp only [map_add, LinearMap.add_apply, add_smul, a, b]
    | smul c x a => simp only [map_smul, LinearMap.smul_apply, a, smul_smul, smul_eq_mul]
  have hmu : ∀ x, L μ x v0 = χa x • v0 := fun x => by
    induction x using MonoidAlgebra.induction_on with
    | of g => simp [L, μ, χa, AutomorphicRepresentationsGL.GaloisRepresentationBasics.toH, hdet, hL.eig g g.2, h0d]; exact congrArg (· • _) (h00 g).symm
    | add x z a b => simp only [map_add, LinearMap.add_apply, add_smul, a, b]
    | smul c x a => simp only [map_smul, LinearMap.smul_apply, a, smul_smul, smul_eq_mul]
  have hc1 : χa ≠ L 1 := fun eq => by
    obtain ⟨g, hg', hne⟩ := hn1
    have := congrArg (fun f => f (MonoidAlgebra.of (Ql l) (Gal k) ⟨g, hg'⟩)) eq
    simp [L, χa, AutomorphicRepresentationsGL.GaloisRepresentationBasics.toH, hdet, h00, h0d] at this
    exact hne ((h00 ⟨g, hg'⟩).symm.trans this)
  have hc2 : χa ≠ L (Matrix.detMonoidHom.comp (AutomorphicRepresentationsGL.GaloisRepresentationBasics.toH hg)) := fun eq => by
    obtain ⟨g, hg', hne⟩ := hnd
    have := congrArg (fun f => f (MonoidAlgebra.of (Ql l) (Gal k) ⟨g, hg'⟩)) eq
    simp [L, χa, AutomorphicRepresentationsGL.GaloisRepresentationBasics.toH, hdet, h00, h0d] at this
    exact hne ((h00 ⟨g, hg'⟩).symm.trans this)
  obtain ⟨S, π, hπ, h⟩ := DeRhamReciprocity.N.LineCharacterSeparation.core_char (L (rp hH (pullback.snd f (spectrumMap₂ ψ)) ShimuraTowerCohomology.gal_comp_localizedIntegers_toQ 1))
    (L (rp hH (pullback.snd f (spectrumMap₂ ψ)) ShimuraTowerCohomology.gal_comp_localizedIntegers_toQ 0)) (L (rp hH (pullback.snd f (spectrumMap₂ ψ)) ShimuraTowerCohomology.gal_comp_localizedIntegers_toQ 2)) (L μ) (L μ1)
    χa (L 1) (L (Matrix.detMonoidHom.comp (AutomorphicRepresentationsGL.GaloisRepresentationBasics.toH hg))) (by simp) hμ1 hL.nz hmu hc1 hc2 fun x => by
      induction x using MonoidAlgebra.induction_on with
      | of g => simp only [L, MonoidAlgebra.lift_of, tr eψ, tμ, MonoidHom.one_apply, MonoidHom.comp_apply,
        Matrix.coe_detMonoidHom]; exact key _ g.2
      | add x y a b => simp only [map_add]; linear_combination a + b
      | smul c x a => simp only [map_smul, smul_eq_mul]; linear_combination c * a
  exact hCr k _ v _ 1 1 1 r (ShimuraTowerCohomology.smoothProjective_baseChange ψ hf) hl ⟨fun a ha b hb => hr.1 a ha.2 b hb.2, hr.2.mono fun _ h => h.2⟩
    ⟨S, π, hπ, fun g hg x => by simpa [L, μ1, AutomorphicRepresentationsGL.GaloisRepresentationBasics.toH, rp] using h (.of _ _ ⟨g, hg.2⟩) x⟩

end LineCharacterCrystalline
end SemistableCompatibility
end
end

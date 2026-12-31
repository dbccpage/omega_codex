import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableLattices.ChangeOfWeightLifting
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalData.EmbeddingClasses
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.LefschetzShift
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.ConjugateEmbeddings
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalData.Transport
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalData.CrystallineCharacters
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.BlockDiagonalBasis
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalData.DecompositionGroupTwist
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.CrystallineCase
section

open PadicHodge Polynomial

noncomputable section
namespace SemistableCompatibility.GenericTupleFamily
variable {p : ℕ} [Fact p.Prime]

def mIdx (n₀ : ℕ) {S : Type} : Option S → Type
  | none => Fin 2
  | some _ => Fin n₀

def optionIndexFintype (n₀ : ℕ) {S : Type} : ∀ o : Option S, Fintype (mIdx n₀ o)
  | none => inferInstanceAs (Fintype (Fin 2))
  | some _ => inferInstanceAs (Fintype (Fin n₀))

def mRank (m : ℕ) {S : Type} : Option S → ℕ
  | none => 1
  | some _ => m

def mRep {m : ℕ} {S : Type} (C : S → LRep p m) : ∀ o : Option S, LRep p (mRank m o)
  | none => 1
  | some s => C s

def mChr {n₀ : ℕ} {S : Type} (χ : S → Fin n₀ → Γ p → (Qp p)ˣ) (κ : Γ p → (Qp p)ˣ) :
    ∀ o : Option S, mIdx n₀ o → Γ p → (Qp p)ˣ
  | none => (![fun _ => 1, κ] : Fin 2 → Γ p → (Qp p)ˣ)
  | some s => χ s

def familyRepWeights {m : ℕ} {S : Type} (w : S → Fin m → ℤ) : ∀ o : Option S, Fin (mRank m o) → ℤ
  | none => fun _ => 0
  | some s => w s

def familyCharWeights {n₀ : ℕ} {S : Type} (a : S → Fin n₀ → ℤ) : ∀ o : Option S, mIdx n₀ o → ℤ
  | none => fun _ => 0
  | some s => a s

theorem dgL_one : (dgL fun _ : Fin 1 => fun _ : Γ p => (1 : (Qp p)ˣ)) = 1 := by
  funext g; exact Units.ext (by simp [dgL])

theorem pick (hGE : SemistableCompatibility.T.GenericEigenvalueElement p) {n₀ m : ℕ} {S : Type} [Fintype S] (V : Subgroup (Γ p)) (o : IsOpen (V : Set (Γ p)))
    (C : S → LRep p m) (χ : S → Fin n₀ → Γ p → (Qp p)ˣ) (w : S → Fin m → ℤ) (a : S → Fin n₀ → ℤ)
    (κ : Γ p → (Qp p)ˣ) (E₀ : ℕ) (hE : 1 ≤ E₀)
    (hC : ∀ s, IsRepL V (C s) ∧ W.HasWeightEigenbasis₂ (C s) 1 (w s) ∧ ∀ i, IsRepL V (dgL fun _ : Fin 1 => χ s i) ∧
      W.HasWeightEigenbasis₂ (dgL fun _ : Fin 1 => χ s i) 1 fun _ => a s i)
    (hg : ∀ s i j (e : ℤ), |e| ≤ E₀ → (i ≠ j ∨ e ≠ 0) → ∀ U' : Subgroup (Γ p), IsOpen (U' : Set (Γ p)) →
      ∃ g ∈ U', g ∈ V ∧ χ s i g ≠ epsL g ^ e * χ s j g)
    (hw : ∀ s i j (e : ℤ) l l', |e| ≤ E₀ → l ≠ l' → a s i + w s l ≠ a s j + w s l' - e)
    (hκ : IsRepL V (dgL fun _ : Fin 1 => κ) ∧ W.HasWeightEigenbasis₂ (dgL fun _ : Fin 1 => κ) 1 fun _ => 0)
    (hκg : ∀ (e : ℤ) (U' : Subgroup (Γ p)), IsOpen (U' : Set (Γ p)) → ∃ g ∈ U', g ∈ V ∧ κ g ≠ epsL g ^ e)
    (he : ∀ (e : ℤ), e ≠ 0 → |e| ≤ E₀ → ∀ U' : Subgroup (Γ p), IsOpen (U' : Set (Γ p)) →
      ∃ g ∈ U', g ∈ V ∧ epsL g ^ e ≠ 1) :
    ∃ g ∈ V, κ g ≠ 1 ∧ epsL g ≠ 1 ∧ ∀ s, ∃ γ : Fin m → Qp p, (C s g).val.charpoly = ∏ l, (X - Polynomial.C (γ l)) ∧
      ∀ i j l l' (e : ℤ), |e| ≤ E₀ → (i ≠ j ∨ l ≠ l' ∨ e ≠ 0) →
        (χ s i g : Qp p) * γ l ≠ ((epsL g ^ e * χ s j g : (Qp p)ˣ) : Qp p) * γ l' := by
  let _ := optionIndexFintype (S := S) n₀
  have h1 : ∀ s : Option S, IsRepL V (mRep C s) ∧ W.HasWeightEigenbasis₂ (mRep C s) 1 (familyRepWeights w s) ∧ ∀ i, IsRepL V (dgL fun _ : Fin 1 => mChr χ κ s i) ∧
      W.HasWeightEigenbasis₂ (dgL fun _ : Fin 1 => mChr χ κ s i) 1 fun _ => familyCharWeights a s i := by
    rintro (_ | s)
    · refine ⟨⟨o, fun _ _ _ _ => (mul_one 1).symm, continuousOn_const⟩, W.HasWeightEigenbasis₂.one 1, fun i => ?_⟩
      change Fin 2 at i
      fin_cases i
      · have E : (dgL fun _ : Fin 1 => mChr χ κ none ⟨0, by decide⟩) = 1 := dgL_one
        rw [E]
        exact ⟨⟨o, fun _ _ _ _ => (mul_one 1).symm, continuousOn_const⟩, W.HasWeightEigenbasis₂.one 1⟩
      · exact hκ
    · exact hC s
  have h2 : ∀ (s : Option S) i j (e : ℤ), |e| ≤ E₀ → (i ≠ j ∨ e ≠ 0) → ∀ U' : Subgroup (Γ p), IsOpen (U' : Set (Γ p)) →
      ∃ g ∈ U', g ∈ V ∧ mChr χ κ s i g ≠ epsL g ^ e * mChr χ κ s j g := by
    rintro (_ | s)
    · intro i j e he' hne U' hU'
      change Fin 2 at i j
      fin_cases i <;> fin_cases j
      · obtain ⟨g, h1, h2, h3⟩ := he e (hne.resolve_left fun h => h rfl) he' U' hU'
        exact ⟨g, h1, h2, by simpa [mChr, eq_comm] using h3⟩
      · obtain ⟨g, h1, h2, h3⟩ := hκg (-e) U' hU'
        refine ⟨g, h1, h2, fun h => h3 ?_⟩
        simp [mChr] at h
        rw [zpow_neg, eq_inv_iff_mul_eq_one, mul_comm, ← h]
      · obtain ⟨g, h1, h2, h3⟩ := hκg e U' hU'
        exact ⟨g, h1, h2, by simpa [mChr] using h3⟩
      · obtain ⟨g, h1, h2, h3⟩ := he e (hne.resolve_left fun h => h rfl) he' U' hU'
        refine ⟨g, h1, h2, fun h => h3 ?_⟩
        simp [mChr] at h
        exact h
    · exact hg s
  have h3 : ∀ (s : Option S) i j (e : ℤ) l l', |e| ≤ E₀ → l ≠ l' → familyCharWeights a s i + familyRepWeights w s l ≠ familyCharWeights a s j + familyRepWeights w s l' - e := by
    rintro (_ | s)
    · intro i j e l l' _ hl
      exact absurd (Subsingleton.elim (α := Fin 1) l l') hl
    · exact hw s
  obtain ⟨g, hgV, hall⟩ := hGE (Option S) (mIdx n₀) (mRank m) V V (mChr χ κ) (mRep C) (fun _ => 1) (familyCharWeights a) (familyRepWeights w) E₀
    le_rfl o h1 h2 h3
  refine ⟨g, hgV, ?_, ?_, fun s => hall (some s)⟩
  · obtain ⟨γ, -, hγ⟩ := hall none
    intro h1
    refine hγ (1 : Fin 2) (0 : Fin 2) (0 : Fin 1) (0 : Fin 1) 0 (by simp) (Or.inl (show (1 : Fin 2) ≠ 0 by decide)) ?_
    simp [mChr, h1]
  · obtain ⟨γ, -, hγ⟩ := hall none
    intro h1
    refine hγ (0 : Fin 2) (0 : Fin 2) (0 : Fin 1) (0 : Fin 1) 1 (by simpa using hE) (Or.inr (Or.inr one_ne_zero)) ?_
    simp [mChr, h1]

end SemistableCompatibility.GenericTupleFamily

end
end
section

open Polynomial Matrix PadicHodge

noncomputable section
namespace SemistableCompatibility.BlockDiagonalCharpoly

theorem det_blockDiag {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι] {κ : ι → Type} [∀ i, Fintype (κ i)]
    [∀ i, DecidableEq (κ i)] (M : ∀ i, Matrix (κ i) (κ i) R) : (blockDiagonal' M).det = ∏ i, (M i).det := by
  let _ : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  have hB : (blockDiagonal' M).BlockTriangular Sigma.fst := by
    rintro ⟨k, i⟩ ⟨k', j⟩ h
    exact blockDiagonal'_apply_ne M i j (ne_of_gt h)
  rw [hB.det]
  have hsq : ∀ a, (toSquareBlock (blockDiagonal' M) Sigma.fst a).det = (M a).det := by
    intro a
    have hbij : Function.Bijective (fun i : κ a => (⟨⟨a, i⟩, rfl⟩ : {x : Σ i, κ i // x.1 = a})) := by
      refine ⟨fun i j h => ?_, ?_⟩
      · have := congrArg (fun x : {x : Σ i, κ i // x.1 = a} => x.1) h
        exact sigma_mk_injective this
      · rintro ⟨⟨a', i⟩, h⟩
        obtain rfl : a' = a := h
        exact ⟨i, rfl⟩
    rw [← det_submatrix_equiv_self (Equiv.ofBijective _ hbij)]
    congr 1
    ext i j
    change blockDiagonal' M ⟨a, i⟩ ⟨a, j⟩ = M a i j
    exact blockDiagonal'_apply_eq M a i j
  simp only [hsq]
  refine Finset.prod_subset (Finset.subset_univ _) fun v _ hv => ?_
  have : IsEmpty (κ v) := ⟨fun i => hv (Finset.mem_image.mpr ⟨⟨v, i⟩, Finset.mem_univ _, rfl⟩)⟩
  exact det_isEmpty

theorem charmatrix_block {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι] {κ : ι → Type} [∀ i, Fintype (κ i)]
    [∀ i, DecidableEq (κ i)] (M : ∀ i, Matrix (κ i) (κ i) R) :
    charmatrix (blockDiagonal' M) = blockDiagonal' fun i => charmatrix (M i) := by
  ext ⟨a, i⟩ ⟨b, j⟩
  by_cases hab : a = b
  · subst hab
    by_cases hij : i = j
    · subst hij; simp [charmatrix_apply_eq, blockDiagonal'_apply_eq]
    · have : (⟨a, i⟩ : Σ i, κ i) ≠ ⟨a, j⟩ := fun h => hij (sigma_mk_injective h)
      simp [charmatrix_apply_ne _ _ _ this, charmatrix_apply_ne _ _ _ hij, blockDiagonal'_apply_eq]
  · have : (⟨a, i⟩ : Σ i, κ i) ≠ ⟨b, j⟩ := fun h => hab (congrArg Sigma.fst h)
    simp [charmatrix_apply_ne _ _ _ this, blockDiagonal'_apply_ne _ _ _ hab]

theorem charpoly_blockDiagonal_eq_prod₂ {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι] {κ : ι → Type} [∀ i, Fintype (κ i)]
    [∀ i, DecidableEq (κ i)] (M : ∀ i, Matrix (κ i) (κ i) R) :
    (blockDiagonal' M).charpoly = ∏ i, (M i).charpoly := by
  rw [Matrix.charpoly, charmatrix_block, det_blockDiag]; rfl

theorem charpoly_scale {B : Type} [CommRing B] [IsDomain B] [Infinite B] {m : ℕ} (U : Bˣ)
    (M : Matrix (Fin m) (Fin m) B) (l : Fin m → B) (h : M.charpoly = ∏ i, (X - C (l i))) :
    ((U : B) • M).charpoly = ∏ i, (X - C (U * l i)) := by
  refine Polynomial.funext fun t => ?_
  have h1 := congrArg (eval ((U⁻¹ : Bˣ) * t)) h
  rw [Matrix.eval_charpoly] at h1 ⊢
  have : Matrix.scalar (Fin m) t - (U : B) • M =
      (U : B) • (Matrix.scalar (Fin m) ((U⁻¹ : Bˣ) * t) - M) := by
    ext i j; by_cases hij : i = j <;> simp [hij, mul_sub]
  rw [this, Matrix.det_smul, h1]
  simp only [eval_prod, eval_sub, eval_X, eval_C]
  rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by simp [mul_sub]

theorem root_prod {K ι : Type} [Field K] [Fintype ι] (f : ι → K) {x : K} (h : (∏ i, (X - C (f i))).IsRoot x) :
    ∃ i, x = f i := by
  rw [IsRoot, eval_prod, Finset.prod_eq_zero_iff] at h
  obtain ⟨i, -, hi⟩ := h
  exact ⟨i, by simpa [sub_eq_zero] using hi⟩

theorem tuple_val_eq_reindex_blockDiagonal {p n₀ m : ℕ} [Fact p.Prime] (c : (Qp p)ˣ) (χ : Fin n₀ → Γ p → (Qp p)ˣ) (C : LRep p m) (g : Γ p) :
    (EichlerShimuraIwahori.GenericClauseScalars.scU c * SemistableCompatibility.sumCharTensor χ (fun _ => C) g).val =
      reindex ((Equiv.sigmaEquivProd (Fin n₀) (Fin m)).trans finProdFinEquiv)
        ((Equiv.sigmaEquivProd (Fin n₀) (Fin m)).trans finProdFinEquiv)
        (blockDiagonal' fun a : Fin n₀ => (((c * χ a g : (Qp p)ˣ) : Qp p)) • (C g).val) := by
  ext i j
  obtain ⟨⟨a, x⟩, rfl⟩ := ((Equiv.sigmaEquivProd (Fin n₀) (Fin m)).trans finProdFinEquiv).surjective i
  obtain ⟨⟨b, y⟩, rfl⟩ := ((Equiv.sigmaEquivProd (Fin n₀) (Fin m)).trans finProdFinEquiv).surjective j
  simp [EichlerShimuraIwahori.GenericClauseScalars.scU, SemistableCompatibility.sumCharTensor, Matrix.reindex_apply, Matrix.blockDiagonal'_apply, Matrix.scalar_apply, mul_assoc]

theorem charpoly_tuple_eq_prod_X_sub_C {p n₀ m : ℕ} [Fact p.Prime] (c : (Qp p)ˣ) (χ : Fin n₀ → Γ p → (Qp p)ˣ) (C : LRep p m) (g : Γ p)
    (γ : Fin m → Qp p) (h : (C g).val.charpoly = ∏ l, (X - Polynomial.C (γ l))) :
    (EichlerShimuraIwahori.GenericClauseScalars.scU c * SemistableCompatibility.sumCharTensor χ (fun _ => C) g).val.charpoly = ∏ i : Fin (n₀ * m),
      (X - Polynomial.C ((c : Qp p) * χ (finProdFinEquiv.symm i).1 g * γ (finProdFinEquiv.symm i).2)) := by
  rw [tuple_val_eq_reindex_blockDiagonal, charpoly_reindex, charpoly_blockDiagonal_eq_prod₂]
  simp only [fun a => charpoly_scale (c * χ a g) (C g).val γ h]
  rw [← Equiv.prod_comp finProdFinEquiv.symm.symm, Fintype.prod_prod_type]
  simp [mul_assoc]

theorem root_ne_zero {K : Type} [Field K] {m : ℕ} (M : GL (Fin m) K) (γ : Fin m → K)
    (h : M.val.charpoly = ∏ l, (X - Polynomial.C (γ l))) (l : Fin m) : γ l ≠ 0 := by
  intro h0
  have e := congrArg (eval 0) h
  rw [Matrix.eval_charpoly, eval_prod, Finset.prod_eq_zero (Finset.mem_univ l) (by simp [h0])] at e
  have hd : M.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 M.isUnit).ne_zero
  apply hd
  have : Matrix.scalar (Fin m) (0 : K) - M.val = -M.val := by simp
  rw [this, Matrix.det_neg] at e
  exact (mul_eq_zero.1 e).resolve_left (pow_ne_zero _ (by norm_num))

theorem local_character_product_and_ne_zero {p n₀ m : ℕ} [Fact p.Prime] (c : (Qp p)ˣ) (χ : Fin n₀ → Γ p → (Qp p)ˣ) (C : LRep p m) (g : Γ p)
    (γ : Fin m → Qp p) (h : (C g).val.charpoly = ∏ l, (X - Polynomial.C (γ l))) :
    (EichlerShimuraIwahori.GenericClauseScalars.scU c * SemistableCompatibility.sumCharTensor χ (fun _ => C) g).val.charpoly = ∏ i : Fin (n₀ * m),
      (X - Polynomial.C ((c : Qp p) * ((χ (finProdFinEquiv.symm i).1 g : Qp p) * γ (finProdFinEquiv.symm i).2))) ∧
    ∀ i : Fin (n₀ * m), (SemistableCompatibility.sumCharTensor χ (fun _ => C) g).val.charpoly.IsRoot
      ((χ (finProdFinEquiv.symm i).1 g : Qp p) * γ (finProdFinEquiv.symm i).2) ∧
      (χ (finProdFinEquiv.symm i).1 g : Qp p) * γ (finProdFinEquiv.symm i).2 ≠ 0 := by
  refine ⟨by rw [charpoly_tuple_eq_prod_X_sub_C c χ C g γ h]; simp only [mul_assoc], fun i => ⟨?_, mul_ne_zero (Units.ne_zero _)
    (root_ne_zero _ γ h _)⟩⟩
  have e1 : EichlerShimuraIwahori.GenericClauseScalars.scU (1 : (Qp p)ˣ) * SemistableCompatibility.sumCharTensor χ (fun _ => C) g = SemistableCompatibility.sumCharTensor χ (fun _ => C) g := by
    rw [show EichlerShimuraIwahori.GenericClauseScalars.scU (m := n₀ * m) (1 : (Qp p)ˣ) = 1 from map_one _, one_mul]
  rw [← e1, charpoly_tuple_eq_prod_X_sub_C 1 χ C g γ h, IsRoot, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

end SemistableCompatibility.BlockDiagonalCharpoly

end
end
section

open scoped Pointwise
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial

noncomputable section
namespace SemistableCompatibility

theorem genClOf : EichlerShimuraIwahori.GenericClauseScalars.GenClOf := by
  intro l n₀ m _ Wt _ _ P j Ks X H C χ κ u E₁ hn0 hGE hW hGD hX fdE hE hκ hκe hκ2 T _ v γ P₀ N fdN hP₀ hl hP
  have _ := fdN
  obtain ⟨w0⟩ := (inferInstance : Nonempty Wt)
  obtain ⟨j₀, hj₀⟩ := LarsenPink.exists_ind hP₀ hl
  have hδ : ∀ t, ∃ δ : Γ l, ∀ g, res (j (v t)) (δ * g * δ⁻¹) = γ t * res j₀ g * (γ t)⁻¹ := fun t =>
    CyclotomicModPSquared.trans_emb hP₀ hj₀ (by rw [← hP t]; exact (hW (v t)).1)
  choose δ hδ using hδ
  choose wC a hGD' using hGD
  let V : Subgroup (Γ l) := (⨅ t, EichlerShimuraIwahori.LocalPropertyConjugation.cj (δ t) (H (v t))) ⊓ localGaloisComap j₀ N P₀ ⊓ CyclotomicModPSquared.vEps l
  have oV : IsOpen (V : Set (Γ l)) :=
    ((CyclotomicModPSquared.open_iInf _ fun t => EichlerShimuraIwahori.LocalPropertyConjugation.isOpen_conjSubgroup_galois (hW (v t)).2.2).inter (LarsenPink.isOpen_localGaloisSubgroup hj₀ N)).inter
      CyclotomicModPSquared.vEps_open
  have mV : ∀ g ∈ V, ∀ t, δ t * g * (δ t)⁻¹ ∈ H (v t) := fun g hg t =>
    EichlerShimuraIwahori.LocalPropertyConjugation.mem_conjSubgroup_galois_iff.1 (Subgroup.mem_iInf.1 hg.1.1 t)
  have k1 : ∀ ts : T × Fin (Ks + 1), IsRepL V (fun h => C (v ts.1) (δ ts.1 * h * (δ ts.1)⁻¹)) ∧
      W.HasWeightEigenbasis₂ (fun h => C (v ts.1) (δ ts.1 * h * (δ ts.1)⁻¹)) 1 (wC (v ts.1) ts.2 (δ ts.1)⁻¹) ∧
      ∀ i, IsRepL V (dgL fun _ : Fin 1 => fun h => χ (v ts.1) ts.2 i (δ ts.1 * h * (δ ts.1)⁻¹)) ∧
        W.HasWeightEigenbasis₂ (dgL fun _ : Fin 1 => fun h => χ (v ts.1) ts.2 i (δ ts.1 * h * (δ ts.1)⁻¹)) 1
          fun _ => a (v ts.1) ts.2 i (δ ts.1)⁻¹ := by
    rintro ⟨t, s⟩
    obtain ⟨hR, hB, -, -⟩ := hGD' (v t) s
    refine ⟨CyclotomicModPSquared.isRepL_conj (δ t) hR oV fun g hg => mV g hg t,
      CyclotomicModPSquared.hodgeTate_conj (δ t) 1 (by rw [one_mul]; exact (hB _).1), fun i => ⟨?_, ?_⟩⟩
    · rw [CyclotomicModPSquared.dgL_rankOne_conj]
      exact CyclotomicModPSquared.isRepL_conj (δ t) ((hB 1).2 i).1 oV fun g hg => mV g hg t
    · rw [CyclotomicModPSquared.dgL_rankOne_conj]
      exact CyclotomicModPSquared.hodgeTate_conj (δ t) 1 (by rw [one_mul]; exact ((hB _).2 i).2)
  have k2 : ∀ (ts : T × Fin (Ks + 1)) i i' (e : ℤ), |e| ≤ ((2 * (n₀ * m) + 2 : ℕ) : ℤ) → (i ≠ i' ∨ e ≠ 0) →
      ∀ U' : Subgroup (Γ l), IsOpen (U' : Set (Γ l)) → ∃ g ∈ U', g ∈ V ∧
        χ (v ts.1) ts.2 i (δ ts.1 * g * (δ ts.1)⁻¹) ≠ epsL g ^ e * χ (v ts.1) ts.2 i' (δ ts.1 * g * (δ ts.1)⁻¹) := by
    rintro ⟨t, s⟩ i i' e he hne U' hU'
    obtain ⟨x, hx1, -, hx3⟩ := (hGD' (v t) s).2.2.1 i i' e (by exact_mod_cast he) hne
      (EichlerShimuraIwahori.LocalPropertyConjugation.cj (δ t)⁻¹ (U' ⊓ V)) (EichlerShimuraIwahori.LocalPropertyConjugation.isOpen_conjSubgroup_galois (hU'.inter oV))
    have hx := EichlerShimuraIwahori.LocalPropertyConjugation.mem_conjSubgroup_galois_iff.1 hx1
    rw [inv_inv] at hx
    refine ⟨(δ t)⁻¹ * x * δ t, hx.1, hx.2, ?_⟩
    have e1 : δ t * ((δ t)⁻¹ * x * δ t) * (δ t)⁻¹ = x := by group
    have e2 : epsL ((δ t)⁻¹ * x * δ t) = epsL x := by
      simpa using CyclotomicModPSquared.epsL_conj (δ t)⁻¹ x
    simp only [e1, e2]
    exact hx3
  have k3 : ∀ (ts : T × Fin (Ks + 1)) i i' (e : ℤ) l' l'', |e| ≤ ((2 * (n₀ * m) + 2 : ℕ) : ℤ) → l' ≠ l'' →
      a (v ts.1) ts.2 i (δ ts.1)⁻¹ + wC (v ts.1) ts.2 (δ ts.1)⁻¹ l' ≠
        a (v ts.1) ts.2 i' (δ ts.1)⁻¹ + wC (v ts.1) ts.2 (δ ts.1)⁻¹ l'' - e := fun ts i i' e l' l'' he hll =>
    (hGD' (v ts.1) ts.2).2.2.2 _ i i' e l' l'' (by exact_mod_cast he) hll
  have k4 : IsRepL V (dgL fun _ : Fin 1 => κ) ∧ W.HasWeightEigenbasis₂ (dgL fun _ : Fin 1 => κ) 1 fun _ => 0 :=
    ⟨EichlerShimuraIwahori.LocalPropertyRestriction.isRepL_tr hκ.1.1 le_top oV fun _ _ => rfl, EichlerShimuraIwahori.DiagonalHodgeTateBasis.hb_character_of_crystallineChar hκ 1⟩
  have k5 : ∀ (e : ℤ) (U' : Subgroup (Γ l)), IsOpen (U' : Set (Γ l)) → ∃ g ∈ U', g ∈ V ∧ κ g ≠ epsL g ^ e := by
    intro e U' hU'
    obtain ⟨g, hg, h⟩ := hκe e (U' ⊓ V) (hU'.inter oV)
    exact ⟨g, hg.1, hg.2, h⟩
  have k6 : ∀ (e : ℤ), e ≠ 0 → |e| ≤ ((2 * (n₀ * m) + 2 : ℕ) : ℤ) → ∀ U' : Subgroup (Γ l), IsOpen (U' : Set (Γ l)) →
      ∃ g ∈ U', g ∈ V ∧ epsL g ^ e ≠ 1 := by
    intro e hne he U' hU'
    obtain ⟨g, hg, -, h⟩ := (hGD' w0 0).2.2.1 ⟨0, hn0⟩ ⟨0, hn0⟩ e (by exact_mod_cast he) (Or.inr hne) (U' ⊓ V)
      (hU'.inter oV)
    refine ⟨g, hg.1, hg.2, fun h1 => h ?_⟩
    rw [h1, one_mul]
  obtain ⟨h₀, hV, hκ1, hε1, hall⟩ := GenericTupleFamily.pick hGE (S := T × Fin (Ks + 1)) V oV
    (fun ts h => C (v ts.1) (δ ts.1 * h * (δ ts.1)⁻¹)) (fun ts i h => χ (v ts.1) ts.2 i (δ ts.1 * h * (δ ts.1)⁻¹))
    (fun ts => wC (v ts.1) ts.2 (δ ts.1)⁻¹) (fun ts i => a (v ts.1) ts.2 i (δ ts.1)⁻¹) κ (2 * (n₀ * m) + 2) (by omega)
    k1 k2 k3 k4 k5 k6
  have key : ∀ t s, ∃ μ : Fin (n₀ * m) → Qp l,
      (gen (X (v t) s) (γ t * res j₀ h₀ * (γ t)⁻¹)).val.charpoly =
        ∏ i, (Polynomial.X - Polynomial.C ((κ h₀ : Qp l) * μ i)) ∧
      (∀ i, (SemistableCompatibility.sumCharTensor (χ (v t) s) (fun _ => C (v t)) (δ t * h₀ * (δ t)⁻¹)).val.charpoly.IsRoot (μ i) ∧ μ i ≠ 0) ∧
      ∀ i i' (e : ℤ), |e| ≤ 2 * (n₀ * m) + 2 → (i ≠ i' ∨ e ≠ 0) → μ i ≠ (epsL h₀ : Qp l) ^ e * μ i' := by
    intro t s
    obtain ⟨γs, hcp, hgen⟩ := hall (t, s)
    have hmem : δ t * h₀ * (δ t)⁻¹ ∈ H (v t) := mV h₀ hV t
    have eg : gen (X (v t) s) (γ t * res j₀ h₀ * (γ t)⁻¹) =
        EichlerShimuraIwahori.GenericClauseScalars.scU (κ h₀) * SemistableCompatibility.sumCharTensor (χ (v t) s) (fun _ => C (v t)) (δ t * h₀ * (δ t)⁻¹) := by
      rw [← hδ t h₀, ← CyclotomicModPSquared.kap_conj hκ (δ t) h₀]
      exact hX (v t) s _ hmem
    obtain ⟨c1, c2⟩ := BlockDiagonalCharpoly.local_character_product_and_ne_zero (κ h₀) (χ (v t) s) (C (v t)) _ γs hcp
    refine ⟨_, by rw [eg]; exact c1, c2, fun i i' e he hne h => ?_⟩
    have hne' : (finProdFinEquiv.symm i).1 ≠ (finProdFinEquiv.symm i').1 ∨
        (finProdFinEquiv.symm i).2 ≠ (finProdFinEquiv.symm i').2 ∨ e ≠ 0 := by
      rcases hne with hne | hne
      · by_cases h1 : (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm i').1
        · refine Or.inr (Or.inl fun h2 => hne ?_)
          exact finProdFinEquiv.symm.injective (Prod.ext h1 h2)
        · exact Or.inl h1
      · exact Or.inr (Or.inr hne)
    refine hgen _ _ _ _ e (by exact_mod_cast he) hne' ?_
    rw [Units.val_mul, Units.val_zpow_eq_zpow_val]
    simp only at h
    rw [h]; ring
  choose μ hμ using key
  refine ⟨res j₀ h₀, ⟨LarsenPink.res_dec hj₀ h₀, (LarsenPink.mem_localGaloisSubgroup_iff hj₀).1 hV.1.2⟩, ?_, fun t s => ?_⟩
  · intro i hi h
    rw [PadicHodge.eps_res] at h
    exact hε1 (Units.ext (by simpa using (SemistableCompatibility.powSt l _ i hi hV.2).1 h))
  · obtain ⟨c1, c2, c3⟩ := hμ t s
    refine ⟨fun i => (κ h₀ : Qp l) * μ t s i, c1, fun i i' e he hne h => ?_, fun i t' x hx => ?_⟩
    · rw [PadicHodge.eps_res] at h
      apply c3 i i' e (by exact_mod_cast he) hne
      apply mul_left_cancel₀ (Units.ne_zero (κ h₀))
      linear_combination h
    · rw [(hμ t' s).1] at hx
      obtain ⟨i', rfl⟩ := BlockDiagonalCharpoly.root_prod _ hx
      have := hκ2 h₀ hκ1 (μ t s i * μ t' s i') (mul_ne_zero (c2 i).2 ((hμ t' s).2.1 i').2)
        (EigenvalueProductDegreeBound.deg_mul E₁ _ _ (hE (v t) s _ (mV h₀ hV t)) (hE (v t') s _ (mV h₀ hV t')) (c2 i).1
          ((hμ t' s).2.1 i').1)
      convert this using 2
      ring

end SemistableCompatibility

end
end
section

open scoped Matrix Classical
open PadicHodge PadicHodge.Z

noncomputable section
namespace SemistableCompatibility
namespace CompoundMatrixValues
open TuplePeriodBlocks
variable {p : ℕ} [Fact p.Prime] {n₀ m : ℕ}

theorem val_inv {E : PadicCoeffField p} (u : (OE E)ˣ) : (((u⁻¹ : (OE E)ˣ) : OE E) : Qp p) = (((u : OE E) : Qp p))⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← Subalgebra.coe_mul, Units.inv_mul]
  rfl

theorem cmp_val {E : PadicCoeffField p} {N : ℕ} (i : ℕ) (M : Matrix (Fin N) (Fin N) (OE E)) (s u : PeriodModule.Sub N i) :
    ((PeriodModule.cmp i M s u : OE E) : Qp p) = PeriodModule.cmp i (M.map fun z => (z : Qp p)) s u := by
  unfold PeriodModule.cmp
  have := RingHom.map_det ((OE E).val.toRingHom) (M.submatrix (fun a => s.1.orderEmbOfFin s.2 a)
    (fun a => u.1.orderEmbOfFin u.2 a))
  rw [RingHom.mapMatrix_apply, ← Matrix.submatrix_map] at this
  exact this

theorem coe_wedge_apply {E : PadicCoeffField p} {N : ℕ} (i : ℕ) (ρ : Γ p → GL (Fin N) (OE E)) (η : Γ p → (OE E)ˣ) (h : Γ p)
    (s u : PeriodModule.Sub N i) : ((PeriodModule.twistedExteriorPower₂ i (fun h => (ρ h).val) η h s u : OE E) : Qp p) =
      (((η h : OE E) : Qp p))⁻¹ * PeriodModule.cmp i (toL ρ h).val s u := by
  simp only [PeriodModule.twistedExteriorPower₂, Matrix.smul_apply, smul_eq_mul]
  rw [Subalgebra.coe_mul, val_inv, cmp_val]
  rfl

end CompoundMatrixValues
end SemistableCompatibility
end
end
section

open scoped Matrix Classical
open PadicHodge PadicHodge.Z

noncomputable section
namespace SemistableCompatibility
namespace PeriodEigenvalues
open TuplePeriodBlocks GenericMultidegree CompoundMatrixValues
variable (p : ℕ) [Fact p.Prime] {n₀ m : ℕ}

def PerEig : Prop := ∀ (H : Subgroup (Γ p)) (C : Fin n₀ → LRep p m) (χ : Fin n₀ → Γ p → (Qp p)ˣ) (b : Fin n₀ → Qp p)
  (a : Fin n₀ → Γ p → ℤ) (o : Fin (n₀ * m) ≃ Fin n₀ × Fin m) (γ : Fin n₀ → Fin m → Qp p) (blk lev : Fin n₀ → Fin m → ℕ)
  (ψ : Γ p → (Qp p)ˣ) (B : Qp p) (w : Γ p → ℤ) (g : ℕ),
  (∀ a', IsIntegralCrystallineCharacter H (χ a') (b a') (a a')) → (∀ a', IsRepL H (C a')) →
  (∀ a', ∀ H'' ≤ H, IsOpen (H'' : Set (Γ p)) → ∀ f, PeriodModule.RDx H'' f → ChainC H'' f (C a') (γ a') (blk a') (lev a')) →
  IsIntegralCrystallineCharacter H ψ B w →
  ∀ H' ≤ H, IsOpen (H' : Set (Γ p)) → ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (ρ : Γ p → GL (Fin (n₀ * m)) (OE E))
    (η₀ : Γ p → (OE E)ˣ) (i : ℕ) (c : Fin n₀ → ℕ) (kσ : Sg E → ℕ) (x : PeriodModule.Sub (n₀ * m) i → BmaxPlusWithCoefficients p (OE E)),
    PeriodModule.Big H' E → (∀ h ∈ H', toL ρ h = sumCharTensorOrdered o χ C h) → (∀ h ∈ H', (((η₀ h : (OE E)ˣ) : OE E) : Qp p) = ψ h) →
    PeriodModule.Per H' (PeriodModule.twistedExteriorPower₂ i (fun h => (ρ h).val) η₀) (AlgHom.id ℤ_[p] (OE E)) g kσ x → x ≠ 0 →
    (∀ s, x s ≠ 0 → blockMultidegree (fun l => (o l).1) s.1 = c) →
    ∃ s : PeriodModule.Sub (n₀ * m) i, blockMultidegree (fun l => (o l).1) s.1 = c ∧ ∃ f, 0 < f ∧
      (∏ l ∈ s.1, b (o l).1 * γ (o l).1 (o l).2) ^ f = B ^ f

end PeriodEigenvalues

theorem tupCrv_of (p : ℕ) [Fact p.Prime] {n₀ m : ℕ} (hP : PeriodEigenvalues.PerEig p (n₀ := n₀) (m := m)) :
    T.TuplePeriodsTwistInvariant p (n₀ := n₀) (m := m) := by
  intro H C χ θ b bθ a dθ o η β γ blk lev g kB k ew hχθ hG hγ hrep hch hη H' hH' hop E _ ρ ρ' η₀ η' norms_le_uniformBound hρ hρ'
    hη₀ hη' i hi1 hin hper
  obtain ⟨x, hx, hx0⟩ := hper
  set bl : Fin (n₀ * m) → Fin n₀ := fun l => (o l).1 with hbl
  set S₀ : Finset (Fin (n₀ * m)) := Finset.univ.filter fun l => l.val < i with hS₀
  set c₀ := TuplePeriodBlocks.blockMultidegree bl S₀ with hc₀
  have hblk : ∀ (ψ : Fin n₀ → Γ p → (Qp p)ˣ) (r : Γ p → GL (Fin (n₀ * m)) (OE E)),
      (∀ h ∈ H', toL r h = sumCharTensorOrdered o ψ C h) → ∀ h ∈ H', ∀ l l', bl l ≠ bl l' → (r h).val l l' = 0 := by
    intro ψ r hr h hh l l' hne
    apply Subtype.ext
    have := congrArg (fun M : GL (Fin (n₀ * m)) (Qp p) => M.val l l') (hr h hh)
    simp only [TuplePeriodBlocks.sumCharTensorOrdered_apply] at this
    rw [if_neg hne] at this
    exact this
  have hwz : ∀ (ψ : Fin n₀ → Γ p → (Qp p)ˣ) (r : Γ p → GL (Fin (n₀ * m)) (OE E)) (ηu : Γ p → (OE E)ˣ),
      (∀ h ∈ H', toL r h = sumCharTensorOrdered o ψ C h) → ∀ h ∈ H', ∀ s u : PeriodModule.Sub (n₀ * m) i,
        TuplePeriodBlocks.blockMultidegree bl s.1 ≠ TuplePeriodBlocks.blockMultidegree bl u.1 → PeriodModule.twistedExteriorPower₂ i (fun h => (r h).val) ηu h s u = 0 := by
    intro ψ r ηu hr h hh s u hne
    simp only [PeriodModule.twistedExteriorPower₂, Matrix.smul_apply, TuplePeriodBlocks.cmp_blk bl _ (hblk ψ r hr h hh) s u hne, smul_zero]
  have hb : ∀ a', b a' ≠ 0 := fun a' => (hχθ a').1.2.2.1
  have hn : ∀ l, γ (bl l) (o l).2 ≠ 0 := by
    intro l
    have h0 := Finset.prod_ne_zero_iff.1 (hη (n₀ * m) le_rfl).2.2.1 l (Finset.mem_univ l)
    rw [if_pos l.isLt] at h0
    exact right_ne_zero_of_mul h0
  have hsupp : ∀ u : PeriodModule.Sub (n₀ * m) i, TuplePeriodBlocks.blockMultidegree bl u.1 ≠ c₀ → x u = 0 := by
    intro u hu
    by_contra hxu
    have hx' := TuplePeriodBlocks.per_restr H' _ _ g _ (fun v : PeriodModule.Sub (n₀ * m) i => TuplePeriodBlocks.blockMultidegree bl v.1) (TuplePeriodBlocks.blockMultidegree bl u.1)
      (hwz χ ρ (η₀ i) hρ) x hx
    obtain ⟨s, hs, f, hf, hsf⟩ := hP H C χ b a o γ blk lev (η i) _ (ew i) g (fun a' => (hχθ a').1) hrep hch
      (hη i hin) H' hH' hop E ρ (η₀ i) i (TuplePeriodBlocks.blockMultidegree bl u.1) _ _ norms_le_uniformBound hρ (hη₀ i) hx'
      (fun hz => hxu (by have := congrFun hz u; simpa using this))
      (fun v hv => by by_contra hne; exact hv (if_neg hne))
    rw [← Finset.prod_filter] at hsf
    have := GenericMultidegree.mdeg_eq_of_prod_pow_eq bl (fun l => (o l).2) b β γ blk lev hG hγ hb hn s.1 S₀ f hf hsf
    exact hu (hs.symm.trans this)
  have hB : ∀ h ∈ H', ∀ s u : PeriodModule.Sub (n₀ * m) i, TuplePeriodBlocks.blockMultidegree bl s.1 = c₀ →
      PeriodModule.twistedExteriorPower₂ i (fun h => (ρ' h).val) (η' i) h s u = PeriodModule.twistedExteriorPower₂ i (fun h => (ρ h).val) (η₀ i) h s u := by
    intro h hh s u hs
    apply Subtype.ext
    rw [CompoundMatrixValues.coe_wedge_apply, CompoundMatrixValues.coe_wedge_apply, hρ' h hh, hρ h hh, hη' i h hh, hη₀ i h hh,
      TuplePeriodBlocks.cmp_row (fun l => ((θ (bl l) h : (Qp p)ˣ) : Qp p) ^ k) (sumCharTensorOrdered o χ C h).val
        (sumCharTensorOrdered o (fun a' h => χ a' h * θ a' h ^ k) C h).val (fun l l' => by
          rw [TuplePeriodBlocks.sumCharTensorOrdered_apply, TuplePeriodBlocks.sumCharTensorOrdered_apply]
          split_ifs
          · push_cast
            ring
          · rw [mul_zero]) s u]
    have hΘ : ∏ l ∈ s.1, ((θ (bl l) h : (Qp p)ˣ) : Qp p) ^ k = ((∏ a', θ a' h ^ (k * (Finset.univ.filter
        fun l : Fin (n₀ * m) => l.val < i ∧ (o l).1 = a').card) : (Qp p)ˣ) : Qp p) := by
      rw [Units.coe_prod, ← Finset.prod_fiberwise' s.1 bl (fun a' => ((θ a' h : (Qp p)ˣ) : Qp p) ^ k)]
      refine Finset.prod_congr rfl fun a' _ => ?_
      rw [Finset.prod_const, ← pow_mul, Units.val_pow_eq_pow_val]
      congr 2
      have e1 := congrFun hs a'
      simp only [TuplePeriodBlocks.blockMultidegree, hc₀, hS₀, Finset.filter_filter] at e1
      convert e1 using 2 <;> ext <;> simp [bl]
    rw [hΘ, mul_inv, mul_assoc, inv_mul_cancel_left₀ (Units.ne_zero _)]
  have hC : ∀ h ∈ H', ∀ s u : PeriodModule.Sub (n₀ * m) i, ¬ TuplePeriodBlocks.blockMultidegree bl s.1 = c₀ → TuplePeriodBlocks.blockMultidegree bl u.1 = c₀ →
      PeriodModule.twistedExteriorPower₂ i (fun h => (ρ' h).val) (η' i) h s u = 0 := fun h hh s u hs hu =>
    hwz _ ρ' (η' i) hρ' h hh s u (fun e => hs (e.trans hu))
  exact ⟨x, TuplePeriodBlocks.per_trans H' _ _ _ g _ (fun s : PeriodModule.Sub (n₀ * m) i => TuplePeriodBlocks.blockMultidegree bl s.1 = c₀) hB hC x hsupp hx, hx0⟩

end SemistableCompatibility
end
end
section

open scoped Classical
open PadicHodge

namespace SemistableCompatibility
namespace OrderedSwapChains
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem step_lt {n₀ m : ℕ} (o o' : Fin (n₀ * m) ≃ Fin n₀ × Fin m) (ho' : OrdMono o') {x y : Fin (n₀ * m)}
    (h : (o x).1 = (o y).1 ∧ (o x).2 < (o y).2) : o'.symm (o x) < o'.symm (o y) := by
  have := ho' (o'.symm (o x)) (o'.symm (o y))
  simp only [Equiv.apply_symm_apply] at this
  exact (this h.1).2 h.2

theorem chain_lt {n₀ m : ℕ} (o o' : Fin (n₀ * m) ≃ Fin n₀ × Fin m) (ho' : OrdMono o') {x y : Fin (n₀ * m)}
    (h : Relation.TransGen (fun x y => (o x).1 = (o y).1 ∧ (o x).2 < (o y).2) x y) :
    o'.symm (o x) < o'.symm (o y) := by
  induction h with
  | single h => exact step_lt o o' ho' h
  | tail _ h ih => exact lt_trans ih (step_lt o o' ho' h)

theorem swpOrd_main : SemistableCompatibility.T.AdjacentSwapOrders p := by
  intro n₀ m γ β blk lev b o o' f hf hγ hlev hb hβ hG ho ho'
  set lam : Fin (n₀ * m) → Qp p := fun l => (b (o l).1 * γ (o l).2) ^ f with hlam
  have hlamf : ∀ x, lam x = (b (o x).1 * (β (blk (o x).2) * (p : Qp p) ^ lev (o x).2)) ^ f :=
    fun x => by simp only [hlam, hγ]
  have hrat : ∀ x y (k0 : ℤ), lam x = (p : Qp p) ^ ((f : ℤ) * k0) * lam y → (o x).1 = (o y).1 ∧
      blk (o x).2 = blk (o y).2 ∧ (lev (o x).2 : ℤ) = k0 + lev (o y).2 := fun x y k0 h => by
    rw [hlamf, hlamf] at h
    exact EigenvalueProductRelation.lam_rel hG hb hf (hβ _) (hβ _) h
  have hinjl : Function.Injective lam := fun x y h => by
    obtain ⟨h1, h2, h3⟩ := hrat x y 0 (by rw [mul_zero, zpow_zero, one_mul]; exact h)
    have h4 : (o x).2 = (o y).2 := by
      rcases lt_trichotomy (o x).2 (o y).2 with h5 | h5 | h5
      · have := hlev _ _ h2 h5; omega
      · exact h5
      · have := hlev _ _ h2.symm h5; omega
    exact o.injective (Prod.ext h1 h4)
  let R : Fin (n₀ * m) → Fin (n₀ * m) → Prop := fun x y => (o x).1 = (o y).1 ∧ (o x).2 < (o y).2
  have hq : ∀ x y, lam x = (p : Qp p) ^ f * lam y → R y x := fun x y h => by
    obtain ⟨h1, h2, h3⟩ := hrat x y 1 (by rw [mul_one, zpow_natCast]; exact h)
    refine ⟨h1.symm, ?_⟩
    rcases lt_trichotomy (o y).2 (o x).2 with h5 | h5 | h5
    · exact h5
    · rw [h5] at h3; omega
    · have := hlev _ _ h2 h5; omega
  have key := linExt (n₀ * m) R ((p : Qp p) ^ f) lam 1 (o'.trans o.symm)
    (fun x y hxy h => by
      have := hinjl h
      subst this
      exact lt_irrefl _ hxy.2)
    (fun x y hne hxy hyx => ⟨fun h => hne (hinjl h), fun h => hyx (.single (hq x y h)),
      fun h => hxy (.single (hq y x h))⟩)
    (fun i j h => by simpa using chain_lt o o ho h)
    (fun i j h => by simpa using chain_lt o o' ho' h)
    hinjl
  have e1 : lam ∘ ⇑(1 : Equiv.Perm (Fin (n₀ * m))) = fun l => (b (o l).1 * γ (o l).2) ^ f := by
    funext l; simp [hlam]
  have e2 : lam ∘ ⇑(o'.trans o.symm) = fun l => (b (o' l).1 * γ (o' l).2) ^ f := by
    funext l; simp [hlam]
  rw [e1, e2] at key
  exact key

end
end OrderedSwapChains

theorem swpOrd {p : ℕ} [Fact p.Prime] : SemistableCompatibility.T.AdjacentSwapOrders p := OrderedSwapChains.swpOrd_main

end SemistableCompatibility
end
section

open scoped TensorProduct Matrix
open PadicHodge

noncomputable section
namespace SemistableCompatibility
namespace WeilDeligneConjugationInvariance
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

section
variable {T : Type} [CommRing T] [Algebra (Qp p) T]

theorem mapAlg_mul (f : T →ₐ[Qp p] T) (X : Matrix (Fin n) (Fin n) (Qp p)) (W : Matrix (Fin n) (Fin n) T) :
    (X.map (algebraMap (Qp p) T) * W).map f = X.map (algebraMap (Qp p) T) * W.map f := by
  ext i j
  simp [Matrix.mul_apply, map_sum, map_mul]

theorem mapLin_mul (f : T →ₗ[Qp p] T) (X : Matrix (Fin n) (Fin n) (Qp p)) (W : Matrix (Fin n) (Fin n) T) :
    (X.map (algebraMap (Qp p) T) * W).map f = X.map (algebraMap (Qp p) T) * W.map f := by
  ext i j
  simp [Matrix.mul_apply, map_sum, ← Algebra.smul_def]

theorem map_iterate_algebraMap_mul (f : T →ₐ[Qp p] T) (a : ℕ) (X : Matrix (Fin n) (Fin n) (Qp p))
    (W : Matrix (Fin n) (Fin n) T) :
    (X.map (algebraMap (Qp p) T) * W).map (⇑f)^[a] = X.map (algebraMap (Qp p) T) * W.map (⇑f)^[a] := by
  induction a with
  | zero => simp
  | succ a ih => rw [Function.iterate_succ', ← Matrix.map_map, ih, mapAlg_mul, Matrix.map_map]
end

section
variable {R B : Type} [CommRing R] [CommRing B] [Algebra R (Qp p)] [Algebra R B]

theorem act_conj (σ : Γ p → B →ₐ[R] B) {ρ ρ' : LRep p n} (X : GL (Fin n) (Qp p)) (g : Γ p)
    (h : ρ' g = X * ρ g * X⁻¹) (W : Matrix (Fin n) (Fin n) (Qp p ⊗[R] B)) :
    act σ ρ' g (X.val.map (algebraMap (Qp p) (Qp p ⊗[R] B)) * W) =
      X.val.map (algebraMap (Qp p) (Qp p ⊗[R] B)) * act σ ρ g W := by
  have e : (X⁻¹).val * X.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  unfold act
  rw [mapAlg_mul, h]
  simp only [Units.val_mul, Matrix.map_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc ((X⁻¹).val.map _), ← Matrix.map_mul, e]
  rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]

theorem adm_conj (σ : Γ p → B →ₐ[R] B) {H : Subgroup (Γ p)} {ρ ρ' : LRep p n} (X : GL (Fin n) (Qp p))
    (h : ∀ g ∈ H, ρ' g = X * ρ g * X⁻¹) (ha : Adm σ H ρ) : Adm σ H ρ' := by
  obtain ⟨W, hW⟩ := ha
  refine ⟨Matrix.GeneralLinearGroup.map (algebraMap (Qp p) (Qp p ⊗[R] B)) X * W, fun g hg => ?_⟩
  change act σ ρ' g (X.val.map (algebraMap (Qp p) (Qp p ⊗[R] B)) * W.val) =
    X.val.map (algebraMap (Qp p) (Qp p ⊗[R] B)) * W.val
  rw [act_conj σ X g (h g hg), hW g hg]
end

theorem isRepL_conj {H : Subgroup (Γ p)} {ρ ρ' : LRep p n} (X : GL (Fin n) (Qp p))
    (h : ∀ g ∈ H, ρ' g = X * ρ g * X⁻¹) (ha : IsRepL H ρ) : IsRepL H ρ' := by
  obtain ⟨h0, h1, h2⟩ := ha
  refine ⟨h0, fun a ha b hb => ?_, ?_⟩
  · rw [h _ (H.mul_mem ha hb), h a ha, h b hb, h1 a ha b hb]; group
  · have : ContinuousOn (fun g => X.val * (ρ g).val * (X⁻¹).val) (H : Set (Γ p)) :=
      ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).comp_continuousOn h2
    refine this.congr fun g hg => ?_
    rw [h g hg]; rfl

theorem isWeilDeligne_conj₂ {H : Subgroup (Γ p)} {ρ ρ' : LRep p n} (X : GL (Fin n) (Qp p))
    (h : ∀ g ∈ H, ρ' g = X * ρ g * X⁻¹) {r N} (hw : IsWeilDeligneRepOf H ρ r N) : IsWeilDeligneRepOf H ρ' r N := by
  obtain ⟨h0, H', W, hO, hle, hinv, hN, hF⟩ := hw
  refine ⟨isRepL_conj X h h0, H',
    Matrix.GeneralLinearGroup.map (algebraMap (Qp p) (Qp p ⊗[ℤ_[p]] Bst p)) X * W, hO, hle,
    fun g hg => ?_, ?_, fun g hg a b hd => ?_⟩
  · change act σS ρ' g (X.val.map (algebraMap (Qp p) _) * W.val) = X.val.map (algebraMap (Qp p) _) * W.val
    rw [act_conj σS X g (h g (hle hg)), hinv g hg]
  · change (X.val.map (algebraMap (Qp p) _) * W.val).map (BstMonodromy.baseChange (Qp p)) =
      (X.val.map (algebraMap (Qp p) _) * W.val) * _
    rw [mapLin_mul, hN, Matrix.mul_assoc]
  · change (act σS ρ' g (X.val.map (algebraMap (Qp p) _) * W.val)).map _ =
      (X.val.map (algebraMap (Qp p) _) * W.val).map _ * _
    rw [act_conj σS X g (h g hg), map_iterate_algebraMap_mul, map_iterate_algebraMap_mul, hF g hg a b hd, Matrix.mul_assoc]

theorem isSemistableWithWeilDeligneFlag_conj {H : Subgroup (Γ p)} {f : ℕ} {ρ ρ' : LRep p n} (X : GL (Fin n) (Qp p))
    (h : ∀ g ∈ H, ρ' g = X * ρ g * X⁻¹) {a : Fin (n + 1) → Qp p} (hf : IsSemistableWithWeilDeligneFlag H f ρ a) :
    IsSemistableWithWeilDeligneFlag H f ρ' a := by
  refine ⟨⟨isRepL_conj X h hf.1.1, adm_conj σS X h hf.1.2⟩, fun r N hw => hf.2 r N (isWeilDeligne_conj₂ X⁻¹ (fun g hg => ?_) hw)⟩
  rw [h g hg]; group

end WeilDeligneConjugationInvariance

theorem admConj (p : ℕ) [Fact p.Prime] : T.AdmConj p :=
  fun _ _ _ _ _ Y _ h hA => WeilDeligneConjugationInvariance.isSemistableWithWeilDeligneFlag_conj Y h hA

end SemistableCompatibility
end
end
section

open scoped Matrix Classical
open PadicHodge

noncomputable section
namespace SemistableCompatibility
namespace PermutationMatrixBase
variable {p : ℕ} [Fact p.Prime] {n₀ m : ℕ}

def permMatrixIntegralGL (E : PadicCoeffField p) {N : ℕ} (σ : Fin N ≃ Fin N) : GL (Fin N) (OE E) :=
  ⟨σ.toPEquiv.toMatrix, σ.symm.toPEquiv.toMatrix, by
    rw [PEquiv.toMatrix_toPEquiv_mul]; ext i j; simp [Matrix.one_apply],
    by rw [PEquiv.toMatrix_toPEquiv_mul]; ext i j; simp [Matrix.one_apply]⟩

theorem permMatrixIntegralGL_conj (E : PadicCoeffField p) {N : ℕ} (σ : Fin N ≃ Fin N) (M : Matrix (Fin N) (Fin N) (OE E)) :
    (permMatrixIntegralGL E σ).val * M * (permMatrixIntegralGL E σ)⁻¹.val = M.submatrix σ σ := by
  change σ.toPEquiv.toMatrix * M * σ.symm.toPEquiv.toMatrix = _
  rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]; rfl

theorem conj_val (E : PadicCoeffField p) {N : ℕ} (σ : Fin N ≃ Fin N) (ρ : Γ p → GL (Fin N) (OE E)) (h : Γ p) :
    (permMatrixIntegralGL E σ * ρ h * (permMatrixIntegralGL E σ)⁻¹).val = (ρ h).val.submatrix σ σ := by
  rw [Units.val_mul, Units.val_mul, permMatrixIntegralGL_conj]

theorem toL_permMatrix_conj (E : PadicCoeffField p) {N : ℕ} (σ : Fin N ≃ Fin N) (ρ : Γ p → GL (Fin N) (OE E)) (h : Γ p) :
    (toL (fun g => permMatrixIntegralGL E σ * ρ g * (permMatrixIntegralGL E σ)⁻¹) h).val = (toL ρ h).val.submatrix σ σ := by
  ext i j
  simp only [toL, Matrix.GeneralLinearGroup.map, Matrix.submatrix_apply]
  change ((permMatrixIntegralGL E σ * ρ h * (permMatrixIntegralGL E σ)⁻¹).val i j : Qp p) = ((ρ h).val (σ i) (σ j) : Qp p)
  rw [conj_val]; rfl

theorem dvd_conj (E : PadicCoeffField p) {N : ℕ} (σ : Fin N ≃ Fin N) (ρ : Γ p → GL (Fin N) (OE E)) (h : Γ p)
    (hd : ∀ x y, (p : OE E) ∣ ((ρ h).val - 1) x y) (x y : Fin N) :
    (p : OE E) ∣ ((permMatrixIntegralGL E σ * ρ h * (permMatrixIntegralGL E σ)⁻¹).val - 1) x y := by
  rw [conj_val]
  have := hd (σ x) (σ y)
  simpa [Matrix.sub_apply, Matrix.one_apply, σ.injective.eq_iff] using this

end PermutationMatrixBase
end SemistableCompatibility
end
end
section

open scoped Matrix Classical
open PadicHodge

noncomputable section
namespace SemistableCompatibility
namespace PermutationMatrixBase
variable {p : ℕ} [Fact p.Prime] {n₀ m : ℕ}

theorem chrB_chi (S : WeightChangeStepData p n₀ m) {H : Subgroup (Γ p)} (hop : IsOpen (H : Set (Γ p))) {b : Fin n₀ → Qp p}
    {a : Fin n₀ → Γ p → ℤ} (hχ : ∀ x, IsIntegralCrystallineCharacter H (S.χ x) (b x) (a x)) (hθ : ∀ x, IsIntegralCrystallineCharacter H (S.θ x) (S.bθ x) (S.dθ x))
    (k : ℕ) (x : Fin n₀) : IsIntegralCrystallineCharacter H (S.chi k x) (b x * S.bθ x ^ k) (fun δ => a x δ + k * S.dθ x δ) := by
  have h := EichlerShimuraIwahori.CrystallineCharacterProducts.crystallineChar_mul (hχ x) (EichlerShimuraIwahori.CrystallineCharacterProducts.crystallineChar_pow (hθ x) hop k)
  convert h using 1
  · funext g; simp [WeightChangeStepData.chi, Pi.pow_apply]

theorem prod_cnt (S : WeightChangeStepData p n₀ m) (F : Fin n₀ → Qp p) (i : ℕ) :
    (∏ l : Fin (n₀ * m), if l.val < i then F (S.blk l) else 1) = ∏ x, F x ^ S.cnt i x := by
  rw [← Finset.prod_filter]
  rw [← Finset.prod_fiberwise_of_maps_to (g := S.blk) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  refine Finset.prod_congr rfl fun x _ => ?_
  rw [Finset.filter_filter]
  rw [Finset.prod_congr rfl fun l hl => by rw [(Finset.mem_filter.1 hl).2.2], Finset.prod_const]
  rfl

theorem frob_eta (S : WeightChangeStepData p n₀ m) {b : Fin n₀ → Qp p} {γ : Fin m → Qp p}
    (hβ : ∀ l, S.β l = b (S.ord l).1 * γ (S.ord l).2) (k i : ℕ) :
    (∏ l : Fin (n₀ * m), if l.val < i then b (S.ord l).1 * S.bθ (S.ord l).1 ^ k * γ (S.ord l).2 else 1) =
      (∏ l : Fin (n₀ * m), if l.val < i then S.β l else 1) * ∏ x, S.bθ x ^ (k * S.cnt i x) := by
  have e : ∀ x, S.bθ x ^ (k * S.cnt i x) = (S.bθ x ^ k) ^ S.cnt i x := fun x => pow_mul _ _ _
  simp only [e]
  rw [← prod_cnt S (fun x => S.bθ x ^ k) i, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ => ?_
  split_ifs
  · rw [hβ]; simp only [WeightChangeStepData.blk]; ring
  · simp

theorem chrB_eta (S : WeightChangeStepData p n₀ m) {H : Subgroup (Γ p)} (hop : IsOpen (H : Set (Γ p))) {b : Fin n₀ → Qp p}
    {γ : Fin m → Qp p} (hθ : ∀ x, IsIntegralCrystallineCharacter H (S.θ x) (S.bθ x) (S.dθ x))
    (hβ : ∀ l, S.β l = b (S.ord l).1 * γ (S.ord l).2)
    (hη : ∀ i ≤ n₀ * m, IsIntegralCrystallineCharacter H (S.η i) (∏ l : Fin (n₀ * m), if l.val < i then S.β l else 1) (S.ew i))
    (k i : ℕ) (hi : i ≤ n₀ * m) :
    IsIntegralCrystallineCharacter H (S.eta k i) (∏ l : Fin (n₀ * m), if l.val < i then b (S.ord l).1 * S.bθ (S.ord l).1 ^ k * γ (S.ord l).2 else 1)
      (S.shiftedStepWeight k i) := by
  have hP := EichlerShimuraIwahori.CrystallineCharacterProducts.crystallineChar_prod Finset.univ hop fun x _ => EichlerShimuraIwahori.CrystallineCharacterProducts.crystallineChar_pow (hθ x) hop (k * S.cnt i x)
  have h := EichlerShimuraIwahori.CrystallineCharacterProducts.crystallineChar_mul (hη i hi) hP
  rw [frob_eta S hβ k i]
  convert h using 1
  · funext g; simp [WeightChangeStepData.eta, Finset.prod_apply, Pi.pow_apply]
  · funext δ
    simp only [WeightChangeStepData.shiftedStepWeight, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    push_cast; ring

end PermutationMatrixBase
end SemistableCompatibility
end
end

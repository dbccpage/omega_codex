import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableDeformations.PurityStatements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeilDeligne.SymmetricPowerMatrix
section

open scoped Matrix

namespace PhiModuleTheory.G.BlockSumMatrixProperties
open SemistableCompatibility

section alg
variable {R : Type} [CommRing R] {n n' : ℕ}

theorem blockSum_mul₃ (A C : Matrix (Fin n) (Fin n) R) (B D : Matrix (Fin n') (Fin n') R) :
    reindexedBlockSum A B * reindexedBlockSum C D = reindexedBlockSum (A * C) (B * D) := by
  simp only [reindexedBlockSum, Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
  simp

theorem blockSum_one₃ : reindexedBlockSum (1 : Matrix (Fin n) (Fin n) R) (1 : Matrix (Fin n') (Fin n') R) = 1 := by
  simp only [reindexedBlockSum, Matrix.reindex_apply, Matrix.fromBlocks_one, Matrix.submatrix_one_equiv]

theorem blockSum_pow₂ (A : Matrix (Fin n) (Fin n) R) (B : Matrix (Fin n') (Fin n') R) (k : ℕ) :
    reindexedBlockSum A B ^ k = reindexedBlockSum (A ^ k) (B ^ k) := by
  induction k with
  | zero => simp [blockSum_one₃]
  | succ k ih => rw [pow_succ, ih, blockSum_mul₃, ← pow_succ, ← pow_succ]

theorem blockSum_sub (A C : Matrix (Fin n) (Fin n) R) (B D : Matrix (Fin n') (Fin n') R) :
    reindexedBlockSum (A - C) (B - D) = reindexedBlockSum A B - reindexedBlockSum C D := by
  ext s t
  simp only [reindexedBlockSum, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.sub_apply]
  rcases (finSumFinEquiv.symm s) with i | i <;> rcases (finSumFinEquiv.symm t) with j | j <;> simp

theorem blockSum_smul (c : R) (A : Matrix (Fin n) (Fin n) R) (B : Matrix (Fin n') (Fin n') R) :
    reindexedBlockSum (c • A) (c • B) = c • reindexedBlockSum A B := by
  ext s t
  simp only [reindexedBlockSum, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.smul_apply]
  rcases (finSumFinEquiv.symm s) with i | i <;> rcases (finSumFinEquiv.symm t) with j | j <;> simp

theorem blockSum_zero : reindexedBlockSum (0 : Matrix (Fin n) (Fin n) R) (0 : Matrix (Fin n') (Fin n') R) = 0 := by
  ext s t
  simp only [reindexedBlockSum, Matrix.reindex_apply, Matrix.submatrix_apply]
  rcases (finSumFinEquiv.symm s) with i | i <;> rcases (finSumFinEquiv.symm t) with j | j <;> simp

theorem blockSum_map₄ {S : Type} [CommRing S] (f : R →+* S) (A : Matrix (Fin n) (Fin n) R)
    (B : Matrix (Fin n') (Fin n') R) : (reindexedBlockSum A B).map f = reindexedBlockSum (A.map f) (B.map f) := by
  ext s t
  simp only [reindexedBlockSum, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.map_apply]
  rcases (finSumFinEquiv.symm s) with i | i <;> rcases (finSumFinEquiv.symm t) with j | j <;> simp

theorem blockSum_mulVec_castAdd (A : Matrix (Fin n) (Fin n) R) (B : Matrix (Fin n') (Fin n') R)
    (x : Fin (n + n') → R) (i : Fin n) :
    (reindexedBlockSum A B *ᵥ x) (Fin.castAdd n' i) = (A *ᵥ fun j => x (Fin.castAdd n' j)) i := by
  simp [reindexedBlockSum, Matrix.mulVec, dotProduct, Fin.sum_univ_add]

theorem blockSum_mulVec_natAdd (A : Matrix (Fin n) (Fin n) R) (B : Matrix (Fin n') (Fin n') R)
    (x : Fin (n + n') → R) (i : Fin n') :
    (reindexedBlockSum A B *ᵥ x) (Fin.natAdd n i) = (B *ᵥ fun j => x (Fin.natAdd n j)) i := by
  simp [reindexedBlockSum, Matrix.mulVec, dotProduct, Fin.sum_univ_add]

theorem charpoly_blockSum (A : Matrix (Fin n) (Fin n) R) (B : Matrix (Fin n') (Fin n') R) :
    (reindexedBlockSum A B).charpoly = A.charpoly * B.charpoly := by
  rw [reindexedBlockSum, Matrix.charpoly_reindex, Matrix.charpoly_fromBlocks_zero₁₂]

end alg
end PhiModuleTheory.G.BlockSumMatrixProperties

namespace PhiModuleTheory.G.BlockSumMatrixProperties
open SemistableCompatibility

section rk
variable {K : Type} [Field K] {n n' : ℕ}

def prodEqv {V W : Type} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (P : Submodule K V) (Q : Submodule K W) : P.prod Q ≃ₗ[K] P × Q where
  toFun x := (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
  invFun y := ⟨(y.1.1, y.2.1), ⟨y.1.2, y.2.2⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

theorem rank_blockSum (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n') (Fin n') K) :
    (reindexedBlockSum A B).rank = A.rank + B.rank := by
  rw [reindexedBlockSum, Matrix.rank_reindex]
  set b₁ := Pi.basisFun K (Fin n)
  set b₂ := Pi.basisFun K (Fin n')
  have h : Matrix.fromBlocks A 0 0 B = LinearMap.toMatrix (b₁.prod b₂) (b₁.prod b₂)
      ((Matrix.toLin b₁ b₁ A).prodMap (Matrix.toLin b₂ b₂ B)) := by
    rw [LinearMap.toMatrix_prodMap, LinearMap.toMatrix_toLin, LinearMap.toMatrix_toLin]
  rw [h, Matrix.rank_eq_finrank_range_toLin _ (b₁.prod b₂) (b₁.prod b₂), Matrix.toLin_toMatrix,
    LinearMap.range_prodMap, (prodEqv _ _).finrank_eq, Module.finrank_prod,
    Matrix.rank_eq_finrank_range_toLin A b₁ b₁, Matrix.rank_eq_finrank_range_toLin B b₂ b₂]

end rk
end PhiModuleTheory.G.BlockSumMatrixProperties

namespace PhiModuleTheory.G.BlockSumMatrixProperties
open SemistableCompatibility

section ws
variable {F : Type} [Field F] {n n' : ℕ}

theorem toLin_pow (M : Matrix (Fin n) (Fin n) F) (k : ℕ) : Matrix.toLin' M ^ k = Matrix.toLin' (M ^ k) := by
  induction k with
  | zero => simp [Module.End.one_eq_id]
  | succ k ih => rw [pow_succ, ih, pow_succ, Matrix.toLin'_mul, Module.End.mul_eq_comp]

theorem mem_gen (Φ : Matrix (Fin n) (Fin n) F) (α : F) (x : Fin n → F) :
    x ∈ Module.End.maxGenEigenspace (Matrix.toLin' Φ) α ↔ ∃ k : ℕ, ((Φ - α • 1) ^ k) *ᵥ x = 0 := by
  rw [Module.End.mem_maxGenEigenspace]
  have h : Matrix.toLin' Φ - α • (1 : Module.End F (Fin n → F)) = Matrix.toLin' (Φ - α • 1) := by
    rw [map_sub, map_smul, Matrix.toLin'_one, Module.End.one_eq_id]
  simp only [h, toLin_pow, Matrix.toLin'_apply]

theorem mulVec_pow_add {M : Matrix (Fin n) (Fin n) F} {x : Fin n → F} {k : ℕ} (h : (M ^ k) *ᵥ x = 0) (m : ℕ) :
    (M ^ (m + k)) *ᵥ x = 0 := by
  rw [pow_add, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]

def projFirstBlock : (Fin (n + n') → F) →ₗ[F] (Fin n → F) := LinearMap.funLeft F F (Fin.castAdd n')
def projSecondBlock : (Fin (n + n') → F) →ₗ[F] (Fin n' → F) := LinearMap.funLeft F F (Fin.natAdd n)

theorem blockSum_mulVec_eq_zero_iff (A : Matrix (Fin n) (Fin n) F) (B : Matrix (Fin n') (Fin n') F)
    (x : Fin (n + n') → F) : reindexedBlockSum A B *ᵥ x = 0 ↔ A *ᵥ projFirstBlock x = 0 ∧ B *ᵥ projSecondBlock x = 0 := by
  constructor
  · intro h
    refine ⟨funext fun i => ?_, funext fun i => ?_⟩
    · have := congrFun h (Fin.castAdd n' i)
      rw [blockSum_mulVec_castAdd] at this
      exact this
    · have := congrFun h (Fin.natAdd n i)
      rw [blockSum_mulVec_natAdd] at this
      exact this
  · rintro ⟨h1, h2⟩
    funext s
    refine Fin.addCases (fun i => ?_) (fun i => ?_) s
    · rw [blockSum_mulVec_castAdd]; exact congrFun h1 i
    · rw [blockSum_mulVec_natAdd]; exact congrFun h2 i

theorem mem_maxGenEigenspace_blockSum (A : Matrix (Fin n) (Fin n) F) (B : Matrix (Fin n') (Fin n') F) (α : F)
    (x : Fin (n + n') → F) : x ∈ Module.End.maxGenEigenspace (Matrix.toLin' (reindexedBlockSum A B)) α ↔
      projFirstBlock x ∈ Module.End.maxGenEigenspace (Matrix.toLin' A) α ∧
      projSecondBlock x ∈ Module.End.maxGenEigenspace (Matrix.toLin' B) α := by
  have e : ∀ k : ℕ, (reindexedBlockSum A B - α • 1) ^ k = reindexedBlockSum ((A - α • 1) ^ k) ((B - α • 1) ^ k) := fun k => by
    rw [← blockSum_pow₂, blockSum_sub, blockSum_smul, blockSum_one₃]
  simp only [mem_gen, e, blockSum_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨k, h1, h2⟩; exact ⟨⟨k, h1⟩, ⟨k, h2⟩⟩
  · rintro ⟨⟨k, h1⟩, ⟨m, h2⟩⟩
    refine ⟨m + k, mulVec_pow_add h1 m, ?_⟩
    rw [add_comm]; exact mulVec_pow_add h2 k

end ws
end PhiModuleTheory.G.BlockSumMatrixProperties

namespace PhiModuleTheory.G.BlockSumMatrixProperties
open SemistableCompatibility

section emb
variable {F : Type} [Field F] {n n' : ℕ}

def embL : (Fin n → F) →ₗ[F] (Fin (n + n') → F) where
  toFun v := Fin.append v 0
  map_add' u v := by
    funext s; refine Fin.addCases (fun i => ?_) (fun i => ?_) s <;> simp
  map_smul' c v := by
    funext s; refine Fin.addCases (fun i => ?_) (fun i => ?_) s <;> simp

def embedSecondBlock : (Fin n' → F) →ₗ[F] (Fin (n + n') → F) where
  toFun v := Fin.append 0 v
  map_add' u v := by
    funext s; refine Fin.addCases (fun i => ?_) (fun i => ?_) s <;> simp
  map_smul' c v := by
    funext s; refine Fin.addCases (fun i => ?_) (fun i => ?_) s <;> simp

theorem projFirstBlock_embedFirstBlock (v : Fin n → F) : projFirstBlock (n' := n') (embL v) = v := by
  funext i; simp [projFirstBlock, embL]

theorem projSecondBlock_embedFirstBlock (v : Fin n → F) : projSecondBlock (embL (n' := n') v) = 0 := by
  funext i; simp [projSecondBlock, embL]

theorem projFirstBlock_embedSecondBlock (v : Fin n' → F) : projFirstBlock (embedSecondBlock (n := n) v) = 0 := by
  funext i; simp [projFirstBlock, embedSecondBlock]

theorem projSecondBlock_embedSecondBlock (v : Fin n' → F) : projSecondBlock (n := n) (embedSecondBlock v) = v := by
  funext i; simp [projSecondBlock, embedSecondBlock]

theorem ext_proj {x y : Fin (n + n') → F} (h1 : projFirstBlock x = projFirstBlock y) (h2 : projSecondBlock x = projSecondBlock y) : x = y := by
  funext s
  refine Fin.addCases (fun i => ?_) (fun i => ?_) s
  · exact congrFun h1 i
  · exact congrFun h2 i

theorem emb_proj (x : Fin (n + n') → F) : embL (projFirstBlock x) + embedSecondBlock (projSecondBlock x) = x := by
  apply ext_proj <;> simp [projFirstBlock_embedFirstBlock, projSecondBlock_embedFirstBlock, projFirstBlock_embedSecondBlock, projSecondBlock_embedSecondBlock]

theorem projFirstBlock_blockSum_mulVec (A : Matrix (Fin n) (Fin n) F) (B : Matrix (Fin n') (Fin n') F) (x : Fin (n + n') → F) :
    projFirstBlock (reindexedBlockSum A B *ᵥ x) = A *ᵥ projFirstBlock x := by
  funext i; exact blockSum_mulVec_castAdd A B x i

theorem projSecondBlock_blockSum_mulVec (A : Matrix (Fin n) (Fin n) F) (B : Matrix (Fin n') (Fin n') F) (x : Fin (n + n') → F) :
    projSecondBlock (reindexedBlockSum A B *ᵥ x) = B *ᵥ projSecondBlock x := by
  funext i; exact blockSum_mulVec_natAdd A B x i

end emb
end PhiModuleTheory.G.BlockSumMatrixProperties

namespace PhiModuleTheory.G.BlockSumMatrixProperties
open SemistableCompatibility
section ent
variable {R : Type} [CommRing R] {n n' : ℕ} (A : Matrix (Fin n) (Fin n) R) (B : Matrix (Fin n') (Fin n') R)
theorem blockSum_castAdd_castAdd (i j : Fin n) : reindexedBlockSum A B (Fin.castAdd n' i) (Fin.castAdd n' j) = A i j := by simp [reindexedBlockSum]
theorem blockSum_castAdd_natAdd (i : Fin n) (j : Fin n') : reindexedBlockSum A B (Fin.castAdd n' i) (Fin.natAdd n j) = 0 := by simp [reindexedBlockSum]
theorem blockSum_natAdd_castAdd (i : Fin n') (j : Fin n) : reindexedBlockSum A B (Fin.natAdd n i) (Fin.castAdd n' j) = 0 := by simp [reindexedBlockSum]
theorem blockSum_natAdd_natAdd (i j : Fin n') : reindexedBlockSum A B (Fin.natAdd n i) (Fin.natAdd n j) = B i j := by simp [reindexedBlockSum]
end ent
end PhiModuleTheory.G.BlockSumMatrixProperties
end
section

open scoped Matrix

namespace PhiModuleTheory.G.BlockSumWeightSpaces
open SemistableCompatibility PhiModuleTheory.G.BlockSumMatrixProperties

variable {p : ℕ} [Fact p.Prime] {n n' : ℕ} (ι : PadicHodge.Qp p ≃+* ℂ)

theorem wtSp_le_comap_embL_blockSum (A : Matrix (Fin n) (Fin n) (PadicHodge.Qp p)) (B : Matrix (Fin n') (Fin n') (PadicHodge.Qp p)) (c : ℝ) :
    weightSpace₃ ι A c ≤ (weightSpace₃ ι (reindexedBlockSum A B) c).comap embL := by
  refine iSup₂_le fun α hα y hy => ?_
  have : embL y ∈ Module.End.maxGenEigenspace (Matrix.toLin' (reindexedBlockSum A B)) α :=
    (mem_maxGenEigenspace_blockSum A B α _).2 ⟨by rwa [projFirstBlock_embedFirstBlock], by rw [projSecondBlock_embedFirstBlock]; exact zero_mem _⟩
  exact (le_iSup₂ (f := fun α (_ : α ∈ {α : PadicHodge.Qp p | ‖ι α‖ ^ 2 = c}) =>
    Module.End.maxGenEigenspace (Matrix.toLin' (reindexedBlockSum A B)) α) α hα) this

theorem wtSp_le_comap_embR_blockSum (A : Matrix (Fin n) (Fin n) (PadicHodge.Qp p)) (B : Matrix (Fin n') (Fin n') (PadicHodge.Qp p)) (c : ℝ) :
    weightSpace₃ ι B c ≤ (weightSpace₃ ι (reindexedBlockSum A B) c).comap embedSecondBlock := by
  refine iSup₂_le fun α hα y hy => ?_
  have : embedSecondBlock y ∈ Module.End.maxGenEigenspace (Matrix.toLin' (reindexedBlockSum A B)) α :=
    (mem_maxGenEigenspace_blockSum A B α _).2 ⟨by rw [projFirstBlock_embedSecondBlock]; exact zero_mem _, by rwa [projSecondBlock_embedSecondBlock]⟩
  exact (le_iSup₂ (f := fun α (_ : α ∈ {α : PadicHodge.Qp p | ‖ι α‖ ^ 2 = c}) =>
    Module.End.maxGenEigenspace (Matrix.toLin' (reindexedBlockSum A B)) α) α hα) this

theorem mem_wtSp_blockSum_iff (A : Matrix (Fin n) (Fin n) (PadicHodge.Qp p)) (B : Matrix (Fin n') (Fin n') (PadicHodge.Qp p)) (c : ℝ)
    (x : Fin (n + n') → PadicHodge.Qp p) :
    x ∈ weightSpace₃ ι (reindexedBlockSum A B) c ↔ projFirstBlock x ∈ weightSpace₃ ι A c ∧ projSecondBlock x ∈ weightSpace₃ ι B c := by
  constructor
  · intro hx
    have h : weightSpace₃ ι (reindexedBlockSum A B) c ≤ (weightSpace₃ ι A c).comap projFirstBlock ⊓ (weightSpace₃ ι B c).comap projSecondBlock := by
      refine iSup₂_le fun α hα y hy => ?_
      rw [mem_maxGenEigenspace_blockSum] at hy
      refine Submodule.mem_inf.2 ⟨?_, ?_⟩
      · exact (le_iSup₂ (f := fun α (_ : α ∈ {α : PadicHodge.Qp p | ‖ι α‖ ^ 2 = c}) =>
          Module.End.maxGenEigenspace (Matrix.toLin' A) α) α hα) hy.1
      · exact (le_iSup₂ (f := fun α (_ : α ∈ {α : PadicHodge.Qp p | ‖ι α‖ ^ 2 = c}) =>
          Module.End.maxGenEigenspace (Matrix.toLin' B) α) α hα) hy.2
    exact Submodule.mem_inf.1 (h hx)
  · rintro ⟨h1, h2⟩
    rw [← emb_proj x]
    exact add_mem (wtSp_le_comap_embL_blockSum ι A B c h1) (wtSp_le_comap_embR_blockSum ι A B c h2)

theorem purePair_blockSum (q : ℝ) (w : ℤ) (A N : Matrix (Fin n) (Fin n) (PadicHodge.Qp p))
    (B N' : Matrix (Fin n') (Fin n') (PadicHodge.Qp p)) (h : PurePair ι q w A N) (h' : PurePair ι q w B N') :
    PurePair ι q w (reindexedBlockSum A B) (reindexedBlockSum N N') := by
  refine ⟨?_, fun i => ?_⟩
  · rw [eq_top_iff]
    intro x _
    rw [← emb_proj x]
    refine add_mem ?_ ?_
    · have hl : (⨆ i : ℤ, weightSpace₃ ι A (q ^ (w + i))) ≤
          (⨆ i : ℤ, weightSpace₃ ι (reindexedBlockSum A B) (q ^ (w + i))).comap embL :=
        iSup_le fun i => (wtSp_le_comap_embL_blockSum ι A B _).trans (Submodule.comap_mono (le_iSup
          (fun i : ℤ => weightSpace₃ ι (reindexedBlockSum A B) (q ^ (w + i))) i))
      exact hl (h.1 ▸ Submodule.mem_top)
    · have hr : (⨆ i : ℤ, weightSpace₃ ι B (q ^ (w + i))) ≤
          (⨆ i : ℤ, weightSpace₃ ι (reindexedBlockSum A B) (q ^ (w + i))).comap embedSecondBlock :=
        iSup_le fun i => (wtSp_le_comap_embR_blockSum ι A B _).trans (Submodule.comap_mono (le_iSup
          (fun i : ℤ => weightSpace₃ ι (reindexedBlockSum A B) (q ^ (w + i))) i))
      exact hr (h'.1 ▸ Submodule.mem_top)
  · have b1 := h.2 i
    have b2 := h'.2 i
    rw [blockSum_pow₂]
    refine ⟨fun x hx => ?_, fun x hx y hy hxy => ?_, fun y hy => ?_⟩
    · rw [SetLike.mem_coe, mem_wtSp_blockSum_iff] at hx ⊢
      rw [projFirstBlock_blockSum_mulVec, projSecondBlock_blockSum_mulVec]
      exact ⟨b1.mapsTo hx.1, b2.mapsTo hx.2⟩
    · rw [SetLike.mem_coe, mem_wtSp_blockSum_iff] at hx hy
      have e1 := congrArg projFirstBlock hxy
      have e2 := congrArg projSecondBlock hxy
      simp only [projFirstBlock_blockSum_mulVec, projSecondBlock_blockSum_mulVec] at e1 e2
      exact ext_proj (b1.injOn hx.1 hy.1 e1) (b2.injOn hx.2 hy.2 e2)
    · rw [SetLike.mem_coe, mem_wtSp_blockSum_iff] at hy
      obtain ⟨a, ha, ea⟩ := b1.surjOn hy.1
      obtain ⟨b, hb, eb⟩ := b2.surjOn hy.2
      refine ⟨embL a + embedSecondBlock b, ?_, ?_⟩
      · rw [SetLike.mem_coe, mem_wtSp_blockSum_iff]
        simp only [map_add, projFirstBlock_embedFirstBlock, projFirstBlock_embedSecondBlock, projSecondBlock_embedFirstBlock, projSecondBlock_embedSecondBlock, add_zero, zero_add]
        exact ⟨ha, hb⟩
      · apply ext_proj
        · simp only [projFirstBlock_blockSum_mulVec, map_add, projFirstBlock_embedFirstBlock, projFirstBlock_embedSecondBlock, add_zero]; exact ea
        · simp only [projSecondBlock_blockSum_mulVec, map_add, projSecondBlock_embedFirstBlock, projSecondBlock_embedSecondBlock, zero_add]; exact eb

end PhiModuleTheory.G.BlockSumWeightSpaces
end
section

open scoped Matrix
open PadicHodge

namespace PhiModuleTheory.G.BlockSumRepresentation₂
open SemistableCompatibility PhiModuleTheory.G.BlockSumMatrixProperties PhiModuleTheory.G.BlockSumWeightSpaces

section gl
variable {R : Type} [CommRing R] {n n' : ℕ}
def gsum (a : GL (Fin n) R) (b : GL (Fin n') R) : GL (Fin (n + n')) R :=
  ⟨reindexedBlockSum a.val b.val, reindexedBlockSum a⁻¹.val b⁻¹.val, by rw [blockSum_mul₃]; simp [blockSum_one₃],
    by rw [blockSum_mul₃]; simp [blockSum_one₃]⟩
end gl

variable {p : ℕ} [Fact p.Prime] {n n' : ℕ}

noncomputable def sumRep (ρ : LRep p n) (ρ' : LRep p n') : LRep p (n + n') := fun g => gsum (ρ g) (ρ' g)

theorem sumRep_val (ρ : LRep p n) (ρ' : LRep p n') (g : Γ p) :
    (sumRep ρ ρ' g).val = reindexedBlockSum (ρ g).val (ρ' g).val := rfl

theorem isSum_sumRep (H : Subgroup (Γ p)) (ρ : LRep p n) (ρ' : LRep p n') : IsSum H ρ ρ' (sumRep ρ ρ') :=
  fun _ _ => rfl

variable {H : Subgroup (Γ p)} {ρ : LRep p n} {ρ' : LRep p n'}

theorem pure_sumRep (hW : T.WeilDeligneLaws p) {ι : Qp p ≃+* ℂ} {w : ℤ} (h : IsWeilDelignePure ι w H ρ) (h' : IsWeilDelignePure ι w H ρ') :
    IsWeilDelignePure ι w H (sumRep ρ ρ') := by
  obtain ⟨r, N, hr, hp⟩ := h
  obtain ⟨r', N', hr', hp'⟩ := h'
  exact ⟨_, _, hW.sum _ _ H ρ ρ' _ r N r' N' (isSum_sumRep H ρ ρ') hr hr',
    fun g hg f hf hd => purePair_blockSum ι _ w _ _ _ _ (hp g hg f hf hd) (hp' g hg f hf hd)⟩

theorem pureZeroMonodromy_sumRep (hW : T.WeilDeligneLaws p) {ι : Qp p ≃+* ℂ} {w : ℤ} (h : IsWeilDelignePureZeroMonodromy ι w H ρ) (h' : IsWeilDelignePureZeroMonodromy ι w H ρ') :
    IsWeilDelignePureZeroMonodromy ι w H (sumRep ρ ρ') := by
  obtain ⟨r, hr, hp⟩ := h
  obtain ⟨r', hr', hp'⟩ := h'
  have hs := hW.sum _ _ H ρ ρ' _ r 0 r' 0 (isSum_sumRep H ρ ρ') hr hr'
  rw [blockSum_zero] at hs
  refine ⟨_, hs, fun g hg f hf hd α hα => ?_⟩
  rw [charpoly_blockSum, Polynomial.IsRoot, Polynomial.eval_mul, mul_eq_zero] at hα
  rcases hα with hα | hα
  · exact hp g hg f hf hd α hα
  · exact hp' g hg f hf hd α hα

theorem rkJ_blockSum_eq_add (J : Matrix (Fin n) (Fin n) ℤ) (J' : Matrix (Fin n') (Fin n') ℤ) (k : ℕ) :
    rkJ (reindexedBlockSum J J') k = rkJ J k + rkJ J' k := by
  simp only [rkJ]
  rw [blockSum_map₄, blockSum_pow₂, rank_blockSum]

theorem monodromyType_sumRep (hW : T.WeilDeligneLaws p) {J : Matrix (Fin n) (Fin n) ℤ} {J' : Matrix (Fin n') (Fin n') ℤ}
    (h : TyL J H ρ) (h' : TyL J' H ρ') : TyL (reindexedBlockSum J J') H (sumRep ρ ρ') := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨r', hr'⟩ := h'
  have hs := hW.sum _ _ H ρ ρ' _ r _ r' _ (isSum_sumRep H ρ ρ') hr hr'
  rw [← blockSum_map₄] at hs
  exact ⟨_, hs⟩

theorem ht_sum (hN : T.SemistableRepLaws p) (h : DeR H ρ) (h' : DeR H ρ') {γ : Γ p} {M M' : Multiset ℤ}
    (hm : HasHT H ρ γ M) (hm' : HasHT H ρ' γ M') : HasHT H (sumRep ρ ρ') γ (M + M') :=
  (hN.sum _ _ H ρ ρ' _ (isSum_sumRep H ρ ρ')).2.2.2 ((local_admissibility_laws p).hodgeTateOfDeRham _ H ρ h) ((local_admissibility_laws p).hodgeTateOfDeRham _ H ρ' h')
    γ M M' hm hm'

end PhiModuleTheory.G.BlockSumRepresentation₂
end
section

open scoped Matrix
open PadicHodge

namespace PhiModuleTheory.G.PermutationConjugation
open SemistableCompatibility

variable {p : ℕ} [Fact p.Prime]

def BlockSumConclusion (H : Subgroup (Γ p)) {I : Type} [Fintype I] {N d : ℕ} (ρ : I → LRep p d) (τ : LRep p N) : Prop :=
  ((∀ i, SSt H (ρ i)) → SSt H τ) ∧ ((∀ i, Crys H (ρ i)) → Crys H τ) ∧ ((∀ i, DeR H (ρ i)) → DeR H τ ∧
    ∀ γ (M : I → Multiset ℤ), (∀ i, HasHT H (ρ i) γ (M i)) → HasHT H τ γ (∑ i, M i)) ∧
  (∀ ι w, (∀ i, IsWeilDelignePure ι w H (ρ i)) → IsWeilDelignePure ι w H τ) ∧ (∀ ι w, (∀ i, IsWeilDelignePureZeroMonodromy ι w H (ρ i)) → IsWeilDelignePureZeroMonodromy ι w H τ) ∧
  ∀ J : I → Matrix (Fin d) (Fin d) ℤ, (∀ i, TyL (J i) H (ρ i)) →
    ∃ J', TyL J' H τ ∧ ∀ k, rkJ J' k = ∑ i, rkJ (J i) k

noncomputable def permGL {N : ℕ} (σ : Fin N ≃ Fin N) : GL (Fin N) (Qp p) :=
  ⟨(1 : Matrix (Fin N) (Fin N) (Qp p)).submatrix σ (Equiv.refl _),
    (1 : Matrix (Fin N) (Fin N) (Qp p)).submatrix (Equiv.refl _) σ,
    by rw [Matrix.mul_submatrix_one]; simp, by rw [Matrix.mul_submatrix_one]; simp⟩

theorem permGL_conj {N : ℕ} (σ : Fin N ≃ Fin N) (M : Matrix (Fin N) (Fin N) (Qp p)) :
    (permGL (p := p) σ).val * M * (permGL σ)⁻¹.val = M.submatrix σ σ := by
  simp only [permGL, Units.inv_mk]
  rw [Matrix.one_submatrix_mul, Matrix.mul_submatrix_one]
  simp

theorem cc_conj {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) {I : Type} [Fintype I] {N d : ℕ}
    {ρ : I → LRep p d} {τ τ' : LRep p N} (σ : Fin N ≃ Fin N)
    (hσ : ∀ g ∈ H, (τ g).val = (τ' g).val.submatrix σ σ) (hc : BlockSumConclusion H ρ τ') : BlockSumConclusion H ρ τ := by
  have hX : ∀ g ∈ H, τ g = permGL σ * τ' (1⁻¹ * g * 1) * (permGL σ)⁻¹ := fun g hg => by
    apply Units.ext
    simp only [inv_one, one_mul, mul_one, Units.val_mul]
    rw [permGL_conj, hσ g hg]
  have R := (local_admissibility_laws p).res N H H τ' τ (permGL σ) 1 hH (fun g hg => by simpa using hg) hX
  have hwd : ∀ r Nm, IsWeilDeligneRepOf H τ' r Nm → IsWeilDeligneRepOf H τ r Nm := fun r Nm h => by
    simpa using R.2.2.2.2 r Nm h
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hc
  refine ⟨fun h => R.2.1 (c1 h), fun h => R.1 (c2 h), fun h => ⟨R.2.2.1 (c3 h).1, fun γ M hM => ?_⟩,
    fun ι w h => ?_, fun ι w h => ?_, fun J h => ?_⟩
  · have := ((R.2.2.2.1 ((local_admissibility_laws p).hodgeTateOfDeRham _ H τ' (c3 h).1)).2 γ (∑ i, M i)).1
    rw [mul_one] at this
    exact this ((c3 h).2 γ M hM)
  · obtain ⟨r, Nm, h1, h2⟩ := c4 ι w h
    exact ⟨r, Nm, hwd _ _ h1, h2⟩
  · obtain ⟨r, h1, h2⟩ := c5 ι w h
    exact ⟨r, hwd _ _ h1, h2⟩
  · obtain ⟨J', ⟨r, hr⟩, hk⟩ := c6 J h
    exact ⟨J', ⟨r, hwd _ _ hr⟩, hk⟩

end PhiModuleTheory.G.PermutationConjugation
end
section

open scoped Matrix
open PadicHodge

namespace PhiModuleTheory.G.EmptyRepresentation
open SemistableCompatibility PhiModuleTheory.G.PermutationConjugation

variable {p : ℕ} [Fact p.Prime]

section nil
variable {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) (τ : LRep p 0)
include hH

theorem isRepL_nil : IsRepL H τ := by
  refine ⟨hH, fun a _ b _ => Units.ext (Subsingleton.elim _ _), ?_⟩
  have : (fun g => (τ g).val) = fun _ => (1 : Matrix (Fin 0) (Fin 0) (Qp p)) :=
    funext fun _ => Subsingleton.elim _ _
  rw [this]; exact continuousOn_const

theorem isWD_fin_zero (r : Γ p → Matrix (Fin 0) (Fin 0) (Qp p)) (Nm : Matrix (Fin 0) (Fin 0) (Qp p)) :
    IsWeilDeligneRepOf H τ r Nm :=
  ⟨isRepL_nil hH τ, H, 1, hH, le_rfl, fun _ _ => Subsingleton.elim _ _, Subsingleton.elim _ _,
    fun _ _ _ _ _ => Subsingleton.elim _ _⟩

omit hH in
theorem purePair_nil (ι : Qp p ≃+* ℂ) (q : ℝ) (w : ℤ) (A Nm : Matrix (Fin 0) (Fin 0) (Qp p)) :
    PurePair ι q w A Nm := by
  have z : ∀ x : Fin 0 → Qp p, x = 0 := fun x => Subsingleton.elim x 0
  refine ⟨eq_top_iff.2 fun x _ => (z x) ▸ zero_mem _, fun i => ⟨fun x _ => ?_, fun x _ y _ _ => ?_, fun y _ => ?_⟩⟩
  · show (Nm ^ i) *ᵥ x ∈ _
    rw [z ((Nm ^ i) *ᵥ x)]; exact zero_mem _
  · exact Subsingleton.elim x y
  · exact ⟨0, zero_mem _, Subsingleton.elim _ _⟩

theorem cc_nil {d : ℕ} (ρ : Fin 0 → LRep p d) : BlockSumConclusion H ρ τ := by
  have hA : ∀ (R : Type) [CommRing R] [Algebra ℤ_[p] R] (σ : Γ p → R →ₐ[ℤ_[p]] R), Adm σ H τ :=
    fun _ _ _ _ => ⟨1, fun _ _ => Subsingleton.elim _ _⟩
  refine ⟨fun _ => ⟨isRepL_nil hH τ, hA _ _⟩, fun _ => ⟨isRepL_nil hH τ, hA _ _⟩,
    fun _ => ⟨⟨isRepL_nil hH τ, hA _ _⟩, fun γ M _ i => ?_⟩, fun ι w _ => ?_, fun ι w _ => ?_,
    fun J _ => ⟨0, ⟨fun _ => 0, isWD_fin_zero hH τ _ _⟩, fun k => ?_⟩⟩
  · rw [Finset.univ_eq_empty, Finset.sum_empty, Multiset.count_zero, Module.finrank_zero_of_subsingleton]
  · exact ⟨fun _ => 0, 0, isWD_fin_zero hH τ _ _, fun g _ f _ _ => purePair_nil ι _ w _ _⟩
  · refine ⟨fun _ => 0, isWD_fin_zero hH τ _ _, fun g _ f _ _ α hα => ?_⟩
    simp [Matrix.charpoly, Matrix.det_isEmpty] at hα
  · have h0 : ∀ M : Matrix (Fin 0) (Fin 0) ℚ, M.rank = 0 := fun M =>
      Nat.le_zero.1 ((Matrix.rank_le_card_width M).trans (by simp))
    rw [rkJ, h0]; simp

end nil
end PhiModuleTheory.G.EmptyRepresentation
end
section

open scoped Matrix Classical
open PadicHodge

namespace PhiModuleTheory.G.BlockMatrixSucc
open SemistableCompatibility PhiModuleTheory.G.BlockSumMatrixProperties PhiModuleTheory.G.BlockSumRepresentation₂

variable {p : ℕ} [Fact p.Prime]

section blk
variable {I : Type} [Fintype I] {N d : ℕ} (e : Fin N ≃ I × Fin d)

noncomputable def reindexedBlockDiagonal {R : Type} [CommRing R] (A : I → Matrix (Fin d) (Fin d) R) : Matrix (Fin N) (Fin N) R :=
  (Matrix.blockDiagonal A).submatrix (e.trans (Equiv.prodComm _ _)) (e.trans (Equiv.prodComm _ _))

theorem reindexedBlockDiagonal_mul₂ {R : Type} [CommRing R] (A B : I → Matrix (Fin d) (Fin d) R) :
    reindexedBlockDiagonal e A * reindexedBlockDiagonal e B = reindexedBlockDiagonal e (A * B) := by
  rw [reindexedBlockDiagonal, reindexedBlockDiagonal, Matrix.submatrix_mul_equiv, ← Matrix.blockDiagonal_mul, reindexedBlockDiagonal]; rfl

omit [Fintype I] in
theorem reindexedBlockDiagonal_one₂ {R : Type} [CommRing R] : reindexedBlockDiagonal e (1 : I → Matrix (Fin d) (Fin d) R) = 1 := by
  rw [reindexedBlockDiagonal, Matrix.blockDiagonal_one, Matrix.submatrix_one_equiv]

noncomputable def blkRep (ρ : I → LRep p d) : LRep p N := fun g =>
  ⟨reindexedBlockDiagonal e fun i => (ρ i g).val, reindexedBlockDiagonal e fun i => (ρ i g)⁻¹.val,
    by rw [reindexedBlockDiagonal_mul₂, ← reindexedBlockDiagonal_one₂ e]; congr 1; funext i; simp,
    by rw [reindexedBlockDiagonal_mul₂, ← reindexedBlockDiagonal_one₂ e]; congr 1; funext i; simp⟩

theorem isBlk_blkRep (H : Set (Γ p)) (ρ : I → LRep p d) : IsBlk H e ρ (blkRep e ρ) := by
  intro g _ s t
  simp only [blkRep, reindexedBlockDiagonal, Matrix.submatrix_apply, Matrix.blockDiagonal_apply, Equiv.trans_apply,
    Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]

end blk

section succ
variable {k n₁ d : ℕ}

def eSucc (e₁ : Fin n₁ ≃ Fin k × Fin d) : Fin (n₁ + d) ≃ Fin (k + 1) × Fin d :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr e₁ (Equiv.punitProd.{0} (Fin d)).symm).trans
    ((Equiv.sumProdDistrib (Fin k) PUnit.{1} (Fin d)).symm.trans
      (Equiv.prodCongr ((Equiv.optionEquivSumPUnit.{0} (Fin k)).symm.trans finSuccEquivLast.symm)
        (Equiv.refl _))))

theorem eSucc_castAdd (e₁ : Fin n₁ ≃ Fin k × Fin d) (i : Fin n₁) :
    eSucc e₁ (Fin.castAdd d i) = ((e₁ i).1.castSucc, (e₁ i).2) := by
  simp [eSucc]

theorem eSucc_natAdd (e₁ : Fin n₁ ≃ Fin k × Fin d) (j : Fin d) :
    eSucc e₁ (Fin.natAdd n₁ j) = (Fin.last k, j) := by
  simp [eSucc]

end succ
end PhiModuleTheory.G.BlockMatrixSucc
end
section

open scoped Matrix
open PadicHodge

namespace PhiModuleTheory.G.BlockSumInduction
open SemistableCompatibility PhiModuleTheory.G.BlockSumMatrixProperties PhiModuleTheory.G.BlockSumRepresentation₂ PhiModuleTheory.G.PermutationConjugation PhiModuleTheory.G.EmptyRepresentation PhiModuleTheory.G.BlockMatrixSucc

variable {p : ℕ} [Fact p.Prime]

theorem isBlk_sumRep {H : Set (Γ p)} {k n₁ d : ℕ} (e₁ : Fin n₁ ≃ Fin k × Fin d) (ρ : Fin (k + 1) → LRep p d)
    (τ₁ : LRep p n₁) (hb : IsBlk H e₁ (fun i => ρ i.castSucc) τ₁) :
    IsBlk H (eSucc e₁) ρ (sumRep τ₁ (ρ (Fin.last k))) := by
  intro g hg s t
  refine Fin.addCases (fun i => ?_) (fun i => ?_) s <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) t <;>
    simp only [sumRep_val, eSucc_castAdd, eSucc_natAdd, blockSum_castAdd_castAdd, blockSum_castAdd_natAdd, blockSum_natAdd_castAdd, blockSum_natAdd_natAdd, hb g hg,
      Fin.castSucc_inj, (Fin.castSucc_lt_last _).ne, (Fin.castSucc_lt_last _).ne', if_true, if_false]

theorem cc_succ (hN : T.SemistableRepLaws p) (hW : T.WeilDeligneLaws p) {H : Subgroup (Γ p)} {k n₁ d : ℕ}
    {ρ : Fin (k + 1) → LRep p d} {τ₁ : LRep p n₁} (hc : BlockSumConclusion H (fun i : Fin k => ρ i.castSucc) τ₁) :
    BlockSumConclusion H ρ (sumRep τ₁ (ρ (Fin.last k))) := by
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hc
  have S := hN.sum _ _ H _ _ _ (isSum_sumRep H τ₁ (ρ (Fin.last k)))
  refine ⟨fun h => S.1.2 ⟨c1 fun i => h _, h _⟩, fun h => S.2.1.2 ⟨c2 fun i => h _, h _⟩,
    fun h => ⟨S.2.2.1.2 ⟨(c3 fun i => h _).1, h _⟩, fun γ M hM => ?_⟩,
    fun ι w h => pure_sumRep hW (c4 ι w fun i => h _) (h _),
    fun ι w h => pureZeroMonodromy_sumRep hW (c5 ι w fun i => h _) (h _), fun J h => ?_⟩
  · rw [Fin.sum_univ_castSucc]
    exact ht_sum hN (c3 fun i => h _).1 (h _) ((c3 fun i => h _).2 γ (fun i => M i.castSucc) fun i => hM _) (hM _)
  · obtain ⟨J', hJ, hk⟩ := c6 (fun i => J i.castSucc) fun i => h _
    exact ⟨reindexedBlockSum J' (J (Fin.last k)), monodromyType_sumRep hW hJ (h _), fun m => by rw [rkJ_blockSum_eq_add, hk, Fin.sum_univ_castSucc]⟩

theorem cc_fin (hN : T.SemistableRepLaws p) (hW : T.WeilDeligneLaws p) {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) (k : ℕ) :
    ∀ (N d : ℕ) (e : Fin N ≃ Fin k × Fin d) (ρ : Fin k → LRep p d) (τ : LRep p N), IsBlk H e ρ τ → BlockSumConclusion H ρ τ := by
  induction k with
  | zero =>
    intro N d e ρ τ _
    have h := Fintype.card_congr e
    simp only [Fintype.card_fin, Fintype.card_prod, zero_mul] at h
    subst h
    exact cc_nil hH τ ρ
  | succ k ih =>
    intro N d e ρ τ hb
    let e₁ : Fin (k * d) ≃ Fin k × Fin d := finProdFinEquiv.symm
    have h2 := cc_succ hN hW (ih (k * d) d e₁ (fun i => ρ i.castSucc) (blkRep e₁ _) (isBlk_blkRep e₁ _ _))
    have hb' := isBlk_sumRep e₁ ρ _ (isBlk_blkRep e₁ (H : Set (Γ p)) (fun i : Fin k => ρ i.castSucc))
    have h := Fintype.card_congr e
    simp only [Fintype.card_fin, Fintype.card_prod] at h
    rw [add_mul, one_mul] at h
    subst h
    refine cc_conj hH (e.trans (eSucc e₁).symm) (fun g hg => ?_) h2
    ext s t
    rw [Matrix.submatrix_apply, hb g hg s t, hb' g hg]
    simp

theorem cc_equiv {H : Subgroup (Γ p)} {I I' : Type} [Fintype I] [Fintype I'] {N d : ℕ} (σ : I ≃ I')
    {ρ : I → LRep p d} {τ : LRep p N} (hc : BlockSumConclusion H (fun j => ρ (σ.symm j)) τ) : BlockSumConclusion H ρ τ := by
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hc
  refine ⟨fun h => c1 fun j => h _, fun h => c2 fun j => h _,
    fun h => ⟨(c3 fun j => h _).1, fun γ M hM => ?_⟩, fun ι w h => c4 ι w fun j => h _,
    fun ι w h => c5 ι w fun j => h _, fun J h => ?_⟩
  · have := (c3 fun j => h _).2 γ (fun j => M (σ.symm j)) fun j => hM _
    rwa [Equiv.sum_comp σ.symm M] at this
  · obtain ⟨J', hJ, hk⟩ := c6 (fun j => J (σ.symm j)) fun j => h _
    exact ⟨J', hJ, fun m => by rw [hk, Equiv.sum_comp σ.symm (fun i => rkJ (J i) m)]⟩

end PhiModuleTheory.G.BlockSumInduction
end
section

open scoped Matrix
open Polynomial TrivSqZeroExt PhiModuleTheory.G.SymmetricPowerMatrixProperties

namespace PhiModuleTheory.G.SymmetricPowerDerivative
noncomputable section
variable {A : Type} [CommRing A]

abbrev DualNumbersOver (A : Type) [CommRing A] : Type := TrivSqZeroExt A A

def dSym (k : ℕ) (N : Matrix (Fin 2) (Fin 2) A) : Matrix (Fin (k + 1)) (Fin (k + 1)) A :=
  (DeRhamReciprocity.F.symMat k (1 + N.map (inr : A → DualNumbersOver A))).map snd

def dmap {B : Type} [CommRing B] (φ : A →+* B) : DualNumbersOver A →+* DualNumbersOver B where
  toFun x := inl (φ x.fst) + inr (φ x.snd)
  map_one' := by ext <;> simp
  map_mul' x y := by ext <;> simp [fst_mul, snd_mul, op_smul_eq_mul]
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp

def derivationToDualNumberHom {B : Type} [CommRing B] (D : B →+ B) (hD : ∀ x y, D (x * y) = x * D y + y * D x) :
    B →+* DualNumbersOver B where
  toFun x := inl x + inr (D x)
  map_one' := by
    have h := hD 1 1
    simp only [mul_one, one_mul] at h
    ext <;> simp; linear_combination -h
  map_mul' x y := by ext <;> simp [fst_mul, snd_mul, op_smul_eq_mul, hD] <;> ring
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp

theorem inlH (a : A) : inlHom A A a = inl a := rfl

theorem snd_inl_mul {m n l : Type} [Fintype n] (M : Matrix m n A) (E : Matrix n l (DualNumbersOver A)) :
    (M.map (inlHom A A) * E).map snd = M * E.map snd := by
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.map_apply, Matrix.mul_apply, snd_sum]
  simp [snd_mul, op_smul_eq_mul, inlH]

theorem snd_mul_inl {m n l : Type} [Fintype n] (E : Matrix m n (DualNumbersOver A)) (M : Matrix n l A) :
    (E * M.map (inlHom A A)).map snd = E.map snd * M := by
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.map_apply, Matrix.mul_apply, snd_sum]
  simp [snd_mul, op_smul_eq_mul, mul_comm, inlH]

theorem sym_der {B : Type} [CommRing B] (φ : A →+* B) (D : B →+ B)
    (hD : ∀ x y, D (x * y) = x * D y + y * D x) (k : ℕ) (W : Matrix (Fin 2) (Fin 2) B)
    (N : Matrix (Fin 2) (Fin 2) A) (hW : W.map D = W * N.map φ) :
    (DeRhamReciprocity.F.symMat k W).map D = DeRhamReciprocity.F.symMat k W * (dSym k N).map φ := by
  have e1 : W.map (derivationToDualNumberHom D hD) = W.map (inlHom B B) * (1 + N.map (inr : A → DualNumbersOver A)).map (dmap φ) := by
    refine Matrix.ext fun i j => ?_
    have h := congrFun (congrFun hW i) j
    simp only [Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_two] at h
    refine TrivSqZeroExt.ext ?_ ?_
    · fin_cases i <;> fin_cases j <;> simp [derivationToDualNumberHom, dmap, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
    · fin_cases i <;> fin_cases j <;>
        simp [derivationToDualNumberHom, dmap, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, snd_mul,
          op_smul_eq_mul] at h ⊢ <;> rw [h] <;> ring
  have e2 : (DeRhamReciprocity.F.symMat k W).map (derivationToDualNumberHom D hD) =
      (DeRhamReciprocity.F.symMat k W).map (inlHom B B) * (DeRhamReciprocity.F.symMat k (1 + N.map (inr : A → DualNumbersOver A))).map (dmap φ) := by
    rw [← symMat_map, e1, symMat_mul, symMat_map, symMat_map]
  refine Matrix.ext fun i j => ?_
  have e4 := congrArg snd (congrFun (congrFun e2 i) j)
  simp only [Matrix.map_apply, Matrix.mul_apply, snd_sum] at e4 ⊢
  simpa [derivationToDualNumberHom, dmap, dSym, snd_mul, op_smul_eq_mul] using e4

theorem dSym_zero (k : ℕ) : dSym k (0 : Matrix (Fin 2) (Fin 2) A) = 0 := by
  refine Matrix.ext fun i j => ?_
  simp only [dSym, Matrix.map_zero _ (inr_zero (R := A) (M := A)), add_zero, symMat_one]
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

theorem eps_pow (j : ℕ) : (C (inr (1 : A) : DualNumbersOver A) + X) ^ (j + 1) =
    X ^ (j + 1) + C (((j : DualNumbersOver A) + 1) * inr (1 : A)) * X ^ j := by
  have e : C (inr (1 : A) : DualNumbersOver A) * C (inr (1 : A)) = 0 := by rw [← C_mul, inr_mul_inr, C_0]
  induction j with
  | zero => simp; ring
  | succ j ih =>
    rw [pow_succ, ih]
    simp only [map_mul, map_add, map_natCast, map_one, Nat.cast_add, Nat.cast_one]
    refine Eq.trans (b := X ^ (j + 1 + 1) + ((j : (DualNumbersOver A)[X]) + 1 + 1) * C (inr (1 : A)) * X ^ (j + 1) +
      ((j : (DualNumbersOver A)[X]) + 1) * X ^ j * (C (inr (1 : A)) * C (inr (1 : A)))) (by ring) ?_
    rw [e, mul_zero, add_zero]

theorem derivSymPower_nilpotentJordanTwo (k : ℕ) : dSym k (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) A) =
    Matrix.of fun i j : Fin (k + 1) => if i.val + 1 = j.val then (j.val : A) else 0 := by
  refine Matrix.ext fun i j => ?_
  have ha : firstColumnLinearForm (1 + (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) A).map (inr : A → DualNumbersOver A)) = 1 := by
    simp [firstColumnLinearForm]
  have hb : secondColumnLinearForm (1 + (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) A).map (inr : A → DualNumbersOver A)) =
      C (inr (1 : A)) + X := by simp [secondColumnLinearForm]
  rw [dSym, Matrix.map_apply, symMat_apply, ha, hb, one_pow, one_mul, Matrix.of_apply]
  obtain ⟨j, hj⟩ := j
  cases j with
  | zero => simp only [pow_zero, coeff_one, Matrix.of_apply]; split_ifs <;> simp
  | succ j =>
    rw [eps_pow, coeff_add, coeff_X_pow, coeff_C_mul_X_pow]
    by_cases h : i.val = j
    · simp [h, snd_mul, op_smul_eq_mul]
    · have h' : ¬ i.val = j + 1 → ¬ i.val + 1 = j + 1 := fun _ => by omega
      by_cases h2 : i.val = j + 1 <;> simp [h, h2, h']

theorem inr_conj (Y Y' N : Matrix (Fin 2) (Fin 2) A) :
    (Y' * N * Y).map (inr : A → DualNumbersOver A) = Y'.map (inlHom A A) * N.map (inr : A → DualNumbersOver A) * Y.map (inlHom A A) := by
  refine Matrix.ext fun i j => TrivSqZeroExt.ext ?_ ?_
  · simp only [Matrix.map_apply, Matrix.mul_apply, TrivSqZeroExt.fst_sum]
    simp [inlH]
  · simp only [Matrix.map_apply, Matrix.mul_apply, TrivSqZeroExt.snd_sum, TrivSqZeroExt.fst_sum]
    simp [snd_mul, op_smul_eq_mul, inlH]
    ring

theorem dSym_conj (k : ℕ) (Y Y' N : Matrix (Fin 2) (Fin 2) A) (h : Y' * Y = 1) :
    dSym k (Y' * N * Y) = DeRhamReciprocity.F.symMat k Y' * dSym k N * DeRhamReciprocity.F.symMat k Y := by
  have e : 1 + (Y' * N * Y).map (inr : A → DualNumbersOver A) =
      Y'.map (inlHom A A) * (1 + N.map (inr : A → DualNumbersOver A)) * Y.map (inlHom A A) := by
    rw [inr_conj, mul_add, add_mul, mul_one, ← Matrix.map_mul, h, Matrix.map_one _ (map_zero _) (map_one _)]
  rw [dSym, e, symMat_mul, symMat_mul, symMat_map, symMat_map, snd_mul_inl, snd_inl_mul, dSym]

end
end PhiModuleTheory.G.SymmetricPowerDerivative
end
section

open scoped Matrix TensorProduct
open PadicHodge Polynomial PhiModuleTheory.G.SymmetricPowerMatrixProperties PhiModuleTheory.G.SymmetricPowerDerivative

namespace PhiModuleTheory.G.SymmetricPowerHodgeTate
noncomputable section
variable {p : ℕ} [Fact p.Prime] {k : ℕ} {H : Subgroup (Γ p)} {ρ : LRep p 2} {S : LRep p (k + 1)}

theorem symMat_mapA {R A B : Type} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (f : A →ₐ[R] B) (k : ℕ) (x : Matrix (Fin 2) (Fin 2) A) :
    DeRhamReciprocity.F.symMat k (x.map f) = (DeRhamReciprocity.F.symMat k x).map f := symMat_map f.toRingHom k x

theorem rep_sym (hS : ∀ g ∈ H, (S g).val = DeRhamReciprocity.F.symMat k (ρ g).val) (hρ : IsRepL H ρ) : IsRepL H S :=
  ⟨hρ.1, fun a ha b hb => Units.ext (by
    rw [Units.val_mul, hS _ (H.mul_mem ha hb), hρ.2.1 a ha b hb, Units.val_mul, symMat_mul, hS a ha, hS b hb]),
    ((symMat_cont k).comp_continuousOn hρ.2.2).congr fun g hg => hS g hg⟩

theorem act_sym {R B : Type} [CommRing R] [CommRing B] [Algebra R (Qp p)] [Algebra R B]
    (σ : Γ p → B →ₐ[R] B) (g : Γ p) (hg : (S g).val = DeRhamReciprocity.F.symMat k (ρ g).val)
    (W : Matrix (Fin 2) (Fin 2) (Qp p ⊗[R] B)) : act σ S g (DeRhamReciprocity.F.symMat k W) = DeRhamReciprocity.F.symMat k (act σ ρ g W) := by
  rw [act, act, hg, ← symMat_map, ← symMat_mapA, ← symMat_mul]

theorem adm_sym {R B : Type} [CommRing R] [CommRing B] [Algebra R (Qp p)] [Algebra R B]
    (σ : Γ p → B →ₐ[R] B) (hS : ∀ g ∈ H, (S g).val = DeRhamReciprocity.F.symMat k (ρ g).val) : Adm σ H ρ → Adm σ H S :=
  fun ⟨W, hW⟩ => ⟨symPowerGL k W, fun g hg => by rw [symPowerGL_val, act_sym σ g (hS g hg), hW g hg]⟩

theorem admissible_symPower {R B : Type} {i1 : CommRing R} {i2 : CommRing B} {i3 : Algebra R (Qp p)} {i4 : Algebra R B}
    {σ : Γ p → B →ₐ[R] B} (hS : ∀ g ∈ H, (S g).val = DeRhamReciprocity.F.symMat k (ρ g).val) (h : Adm σ H ρ) : Adm σ H S :=
  adm_sym σ hS h

theorem monodromy_baseChange_leibniz (x y : Qp p ⊗[ℤ_[p]] Bst p) : BstMonodromy.baseChange (Qp p) (x * y) =
    x * BstMonodromy.baseChange (Qp p) y + y * BstMonodromy.baseChange (Qp p) x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x x' hx hx' => rw [add_mul, map_add, hx, hx', map_add]; ring
  | tmul a b =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y y' hy hy' => rw [mul_add, map_add, hy, hy', map_add]; ring
    | tmul c d =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
        LinearMap.baseChange_tmul, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        mul_comm c a, ← TensorProduct.tmul_add]
      congr 1
      simp only [BstMonodromy, LinearMap.neg_apply, LinearMap.restrictScalars_apply, derivative_mul]; ring

theorem wd_sym (hS : ∀ g ∈ H, (S g).val = DeRhamReciprocity.F.symMat k (ρ g).val) {r N} (h : IsWeilDeligneRepOf H ρ r N) :
    IsWeilDeligneRepOf H S (fun g => DeRhamReciprocity.F.symMat k (r g)) (dSym k N) := by
  obtain ⟨hρ, H', W, ho, hle, hinv, hN, hfr⟩ := h
  refine ⟨rep_sym hS hρ, H', symPowerGL k W, ho, hle, fun g hg => ?_, ?_, fun g hg a b hd => ?_⟩
  · rw [symPowerGL_val, act_sym σS g (hS g (hle hg)), hinv g hg]
  · exact sym_der (algebraMap (Qp p) _) (BstMonodromy.baseChange (Qp p)).toAddMonoidHom monodromy_baseChange_leibniz k W.val N hN
  · have e := congrArg (DeRhamReciprocity.F.symMat k) (hfr g hg a b hd)
    rw [← AlgHom.coe_pow, ← AlgHom.coe_pow] at e ⊢
    rw [symPowerGL_val, act_sym σS g (hS g hg), ← symMat_mapA, e, symMat_mul, symMat_mapA, symMat_map]

theorem jblk_two_map_eq : (SemistableCompatibility.jordanBlock₂ 2).map (Int.castRingHom (Qp p)) = !![0, 1; 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [SemistableCompatibility.jordanBlock₂]

def invFactorialDiagonalGL (k : ℕ) : GL (Fin (k + 1)) (Qp p) :=
  ⟨Matrix.diagonal fun i => ((i.val.factorial : ℕ) : Qp p)⁻¹, Matrix.diagonal fun i => ((i.val.factorial : ℕ) : Qp p),
    by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; funext i
       exact inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)),
    by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; funext i
       exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))⟩

theorem fac_conj (k : ℕ) : (invFactorialDiagonalGL (p := p) k)⁻¹.val *
    (Matrix.of fun i j : Fin (k + 1) => if i.val + 1 = j.val then (j.val : Qp p) else 0) * (invFactorialDiagonalGL k).val =
    (SemistableCompatibility.jordanBlock₂ (k + 1)).map (Int.castRingHom (Qp p)) := by
  ext i j
  change ((Matrix.diagonal _ * _ * Matrix.diagonal _ : Matrix (Fin (k + 1)) (Fin (k + 1)) (Qp p)) i j) = _
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [Matrix.of_apply, Matrix.map_apply, SemistableCompatibility.jordanBlock₂]
  by_cases h : i.val + 1 = j.val
  · rw [if_pos h, if_pos h.symm, ← h, Nat.factorial_succ]
    push_cast
    field_simp
    simp [div_self (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero i.val) : ((i.val.factorial : ℕ) : Qp p) ≠ 0)]
  · rw [if_neg h, if_neg (Ne.symm h)]; simp

theorem monodromyType_symPower_jordanBlock (hW : SemistableCompatibility.T.WeilDeligneLaws p) (hS : ∀ g ∈ H, (S g).val = DeRhamReciprocity.F.symMat k (ρ g).val) :
    SemistableCompatibility.TyL (SemistableCompatibility.jordanBlock₂ 2) H ρ → SemistableCompatibility.TyL (SemistableCompatibility.jordanBlock₂ (k + 1)) H S := by
  rintro ⟨r, hr⟩
  have h1 := wd_sym hS hr
  rw [jblk_two_map_eq, derivSymPower_nilpotentJordanTwo] at h1
  have h2 := hW.conj _ H S _ _ (invFactorialDiagonalGL k) h1
  rw [fac_conj] at h2
  exact ⟨_, h2⟩

theorem univ_range (f : ℕ → ℤ) (n : ℕ) :
    (Finset.univ : Finset (Fin n)).val.map (fun j => f j.val) = (Multiset.range n).map f := by
  rw [Fin.univ_val_map, List.ofFn_eq_map, ← Multiset.coe_range, Multiset.map_coe,
    ← List.map_coe_finRange_eq_range, List.map_map]; rfl

theorem symPowerWeights_comm (k : ℕ) (a b : ℤ) : DeRhamReciprocity.F.symPowerWeights k a b = DeRhamReciprocity.F.symPowerWeights k b a := by
  rw [DeRhamReciprocity.F.symPowerWeights, DeRhamReciprocity.F.symPowerWeights, ← univ_range, ← univ_range]
  conv_rhs => rw [← Multiset.map_univ_val_equiv Fin.revPerm, Multiset.map_map]
  congr 1; funext j
  have hj := j.2
  simp only [Function.comp, Fin.revPerm_apply, Fin.val_rev]
  rw [show k + 1 - (j.val + 1) = k - j.val by omega, Nat.cast_sub (by omega)]; ring

theorem pair_eq {x y a b : ℤ} (h : ({x, y} : Multiset ℤ) = {a, b}) : (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  rw [Multiset.insert_eq_cons, Multiset.insert_eq_cons, Multiset.cons_eq_cons] at h
  rcases h with ⟨h1, h2⟩ | ⟨-, cs, h2, h3⟩
  · exact Or.inl ⟨h1, Multiset.singleton_inj.1 h2⟩
  · rw [Multiset.singleton_eq_cons_iff] at h2 h3; exact Or.inr ⟨h3.1.symm, h2.1⟩

theorem hodgeTateBasis_symPower₂ (hS : ∀ g ∈ H, (S g).val = DeRhamReciprocity.F.symMat k (ρ g).val) (hρ : IsRepL H ρ) {δ : Γ p}
    {a : Fin 2 → ℤ} (h : PadicHodge.W.HasWeightEigenbasis₂ ρ δ a) :
    PadicHodge.W.HasWeightEigenbasis₂ S δ fun j : Fin (k + 1) => ((k - j.val : ℕ) : ℤ) * a 0 + (j.val : ℤ) * a 1 := by
  obtain ⟨U, A, hU, h⟩ := h
  refine ⟨U ⊓ H, symPowerGL k A, hU.inter hρ.1, fun g hg => ?_⟩
  have e : Matrix.diagonal (fun j : Fin (k + 1) => PadicHodge.G.eC g ^ (((k - j.val : ℕ) : ℤ) * a 0 + (j.val : ℤ) * a 1)) =
      DeRhamReciprocity.F.symMat k (Matrix.diagonal fun l => PadicHodge.G.eC g ^ a l) := by
    rw [show (fun l : Fin 2 => PadicHodge.G.eC g ^ a l) = ![PadicHodge.G.eC g ^ a 0, PadicHodge.G.eC g ^ a 1] by
      funext l; fin_cases l <;> rfl, symMat_diag]
    congr 1; funext j
    rw [zpow_add₀ (PadicHodge.G.cyclotomicCharacter_padicComplex_ne_zero g), mul_comm ((k - j.val : ℕ) : ℤ), mul_comm (j.val : ℤ), zpow_mul, zpow_mul,
      zpow_natCast, zpow_natCast]
  rw [e, hS g hg.2, symPowerGL_val, ← symMat_map, ← symMat_map, ← symMat_mul, ← symMat_mul, h g hg.1]

theorem ht_sym (hS : ∀ g ∈ H, (S g).val = DeRhamReciprocity.F.symMat k (ρ g).val) (hρ : IsRepL H ρ) (γ : Γ p) (a b : ℤ)
    (h : HasHT H ρ γ {a, b}) : HasHT H S γ (DeRhamReciprocity.F.symPowerWeights k a b) := by
  obtain ⟨c, hc, hb⟩ := PadicHodge.W.exists_hodgeTateBasis_of_card_eq hρ.1 h (by simp)
  have h2 := (hodgeTateBasis_symPower₂ hS hρ hb).has (rep_sym hS hρ)
  have e : Finset.univ.val.map (fun j : Fin (k + 1) => ((k - j.val : ℕ) : ℤ) * c 0 + (j.val : ℤ) * c 1) =
      DeRhamReciprocity.F.symPowerWeights k (c 0) (c 1) := by
    rw [DeRhamReciprocity.F.symPowerWeights, ← univ_range]; congr 1; funext j; have := j.2; rw [Nat.cast_sub (by omega)]
  rw [e] at h2
  have hc' : ({c 0, c 1} : Multiset ℤ) = {a, b} := by rw [← hc]; simp [Fin.univ_val_map]; rfl
  rcases pair_eq hc' with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · rwa [h0, h1] at h2
  · rwa [h0, h1, symPowerWeights_comm] at h2

end
end PhiModuleTheory.G.SymmetricPowerHodgeTate
end
section

open scoped Matrix
open PadicHodge Polynomial PhiModuleTheory.G.SymmetricPowerMatrixProperties PhiModuleTheory.G.SymmetricPowerDerivative

namespace PhiModuleTheory.G.GenEigenspaceRoots
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem eig_of {n : ℕ} {Φ : Matrix (Fin n) (Fin n) (Qp p)} {α : Qp p} (h : Φ.charpoly.IsRoot α) :
    ∃ v : Fin n → Qp p, v ≠ 0 ∧ Φ *ᵥ v = α • v := by
  rw [← Matrix.charpoly_toLin', ← Module.End.hasEigenvalue_iff_isRoot_charpoly] at h
  obtain ⟨v, hv⟩ := h.exists_hasEigenvector
  exact ⟨v, hv.2, by simpa [Matrix.toLin'_apply] using Module.End.mem_eigenspace_iff.1 hv.1⟩

theorem mem_maxGenEigenspace_of_mulVec_eq_smul {n : ℕ} {Φ : Matrix (Fin n) (Fin n) (Qp p)} {α : Qp p} {v : Fin n → Qp p}
    (h : Φ *ᵥ v = α • v) : v ∈ Module.End.maxGenEigenspace (Matrix.toLin' Φ) α :=
  Module.End.eigenspace_le_maxGenEigenspace (Module.End.mem_eigenspace_iff.2 (by simpa [Matrix.toLin'_apply]))

theorem tri_two (Φ : Matrix (Fin 2) (Fin 2) (Qp p)) :
    ∃ Y : GL (Fin 2) (Qp p), (Y⁻¹.val * Φ * Y.val) 1 0 = 0 := by
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root Φ.charpoly (by
    rw [Polynomial.degree_eq_natDegree (Matrix.charpoly_monic Φ).ne_zero, Matrix.charpoly_natDegree_eq_dim]; simp)
  obtain ⟨v, hv0, hv⟩ := eig_of hα
  have key : ∀ Y : GL (Fin 2) (Qp p), Y.val 0 0 = v 0 → Y.val 1 0 = v 1 →
      ∀ T, Y.val * T = Φ * Y.val → v 0 * T 0 0 + Y.val 0 1 * T 1 0 = α * v 0 ∧
        v 1 * T 0 0 + Y.val 1 1 * T 1 0 = α * v 1 := fun Y h0 h1 T e => by
    have e0 := congrFun (congrFun e 0) 0
    have e1 := congrFun (congrFun e 1) 0
    have w0 := congrFun hv 0
    have w1 := congrFun hv 1
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
      h0, h1] at e0 e1 w0 w1
    exact ⟨e0.trans w0, e1.trans w1⟩
  have conj : ∀ Y : GL (Fin 2) (Qp p), Y.val * (Y⁻¹.val * Φ * Y.val) = Φ * Y.val := fun Y => by
    rw [← mul_assoc, ← mul_assoc, Y.mul_inv, one_mul]
  by_cases h0 : v 0 = 0
  · have h1 : v 1 ≠ 0 := fun h1 => hv0 (by ext i; fin_cases i <;> simp [h0, h1])
    let Y := Matrix.GeneralLinearGroup.mkOfDetNeZero !![v 0, 1; v 1, 0] (by simp [Matrix.det_fin_two, h1])
    refine ⟨Y, ?_⟩
    obtain ⟨k0, -⟩ := key Y rfl rfl _ (conj Y)
    simpa [Y, h0] using k0
  · let Y := Matrix.GeneralLinearGroup.mkOfDetNeZero !![v 0, 0; v 1, 1] (by simp [Matrix.det_fin_two, h0])
    refine ⟨Y, ?_⟩
    obtain ⟨k0, k1⟩ := key Y rfl rfl _ (conj Y)
    simp [Y] at k0 k1 ⊢
    have t0 := mul_left_cancel₀ h0 (k0.trans (mul_comm _ _))
    rw [t0] at k1
    linear_combination k1

theorem root_tri {n : ℕ} {M : Matrix (Fin n) (Fin n) (Qp p)} (h : M.BlockTriangular id) {μ : Qp p}
    (hμ : M.charpoly.IsRoot μ) : ∃ i, μ = M i i := by
  rw [Matrix.charpoly_of_isUpperTriangular M h, IsRoot, eval_prod, Finset.prod_eq_zero_iff] at hμ
  obtain ⟨i, -, hi⟩ := hμ
  exact ⟨i, sub_eq_zero.1 (by simpa using hi)⟩

theorem tri_root {n : ℕ} {M : Matrix (Fin n) (Fin n) (Qp p)} (h : M.BlockTriangular id) (i : Fin n) :
    M.charpoly.IsRoot (M i i) := by
  rw [Matrix.charpoly_of_isUpperTriangular M h, IsRoot, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

theorem roots_sym (k : ℕ) (Φ : Matrix (Fin 2) (Fin 2) (Qp p)) {μ : Qp p}
    (h : (DeRhamReciprocity.F.symMat k Φ).charpoly.IsRoot μ) : ∃ α β : Qp p, ∃ j ≤ k, Φ.charpoly.IsRoot α ∧
      Φ.charpoly.IsRoot β ∧ μ = α ^ (k - j) * β ^ j := by
  obtain ⟨Y, hY⟩ := tri_two Φ
  set T := Y⁻¹.val * Φ * Y.val with hT
  have c1 : T.charpoly = Φ.charpoly := by
    rw [hT, Matrix.coe_units_inv]; exact Matrix.charpoly_units_conj' Y Φ
  have c2 : (DeRhamReciprocity.F.symMat k T).charpoly = (DeRhamReciprocity.F.symMat k Φ).charpoly := by
    rw [hT, symMat_mul, symMat_mul]
    have := Matrix.charpoly_units_conj' (symPowerGL k Y) (DeRhamReciprocity.F.symMat k Φ)
    rwa [← Matrix.coe_units_inv] at this
  have hTt : T.BlockTriangular id := fun i j hij => by
    fin_cases i <;> fin_cases j <;> simp_all [Fin.lt_def]
  obtain ⟨htri, hdiag⟩ := symMat_tri k T hY
  rw [← c2] at h
  obtain ⟨j, hj⟩ := root_tri htri h
  refine ⟨T 0 0, T 1 1, j.val, Nat.lt_succ_iff.1 j.2, c1 ▸ tri_root hTt 0, c1 ▸ tri_root hTt 1, ?_⟩
  rw [hj, hdiag]

theorem norm_sym (ι : Qp p ≃+* ℂ) (k : ℕ) {Φ : Matrix (Fin 2) (Fin 2) (Qp p)} {c : ℝ}
    (h : ∀ α, Φ.charpoly.IsRoot α → ‖ι α‖ ^ 2 = c) (μ : Qp p)
    (hμ : (DeRhamReciprocity.F.symMat k Φ).charpoly.IsRoot μ) : ‖ι μ‖ ^ 2 = c ^ k := by
  obtain ⟨α, β, j, hj, ha, hb, rfl⟩ := roots_sym k Φ hμ
  calc ‖ι (α ^ (k - j) * β ^ j)‖ ^ 2 = (‖ι α‖ ^ 2) ^ (k - j) * (‖ι β‖ ^ 2) ^ j := by
        simp only [map_mul, map_pow, norm_mul, norm_pow]; ring
    _ = c ^ k := by rw [h α ha, h β hb, ← pow_add, Nat.sub_add_cancel hj]

theorem pureZeroMonodromy_symPower {k : ℕ} {H : Subgroup (Γ p)} {ρ : LRep p 2} {S : LRep p (k + 1)}
    (hS : ∀ g ∈ H, (S g).val = DeRhamReciprocity.F.symMat k (ρ g).val) (ι : Qp p ≃+* ℂ) (w : ℤ) :
    SemistableCompatibility.IsWeilDelignePureZeroMonodromy ι w H ρ → SemistableCompatibility.IsWeilDelignePureZeroMonodromy ι (k * w) H S := by
  rintro ⟨r, hr, hroots⟩
  refine ⟨fun g => DeRhamReciprocity.F.symMat k (r g), ?_, fun g hg f hf hd μ hμ => ?_⟩
  · have := PhiModuleTheory.G.SymmetricPowerHodgeTate.wd_sym hS hr; rwa [dSym_zero] at this
  · rw [norm_sym ι k (hroots g hg f hf hd) μ hμ, ← zpow_natCast, ← zpow_mul, mul_comm]

theorem mem_wt {n : ℕ} (ι : Qp p ≃+* ℂ) {Φ : Matrix (Fin n) (Fin n) (Qp p)} {α : Qp p} {c : ℝ}
    {v : Fin n → Qp p} (hv : v ∈ Module.End.maxGenEigenspace (Matrix.toLin' Φ) α) (hc : v ∈ SemistableCompatibility.weightSpace₃ ι Φ c)
    (h0 : v ≠ 0) : ‖ι α‖ ^ 2 = c := by
  by_contra hne
  have hle : SemistableCompatibility.weightSpace₃ ι Φ c ≤ ⨆ β ∈ {β | β ≠ α}, Module.End.maxGenEigenspace (Matrix.toLin' Φ) β :=
    iSup₂_le fun β hβ => le_iSup₂_of_le (f := fun β (_ : β ∈ {β | β ≠ α}) =>
      Module.End.maxGenEigenspace (Matrix.toLin' Φ) β) β (fun e => hne (by rw [← e]; exact hβ)) le_rfl
  exact h0 (Submodule.disjoint_def.1 ((Module.End.independent_maxGenEigenspace _).disjoint_biSup
    (y := {β | β ≠ α}) (by simp)) v hv (hle hc))

theorem maxGenEigenspace_bot {n : ℕ} {Φ : Matrix (Fin n) (Fin n) (Qp p)} {α : Qp p} (h : ¬ Φ.charpoly.IsRoot α) :
    Module.End.maxGenEigenspace (Matrix.toLin' Φ) α = ⊥ := by
  by_contra hne
  apply h
  rw [← Matrix.charpoly_toLin', ← Module.End.hasEigenvalue_iff_isRoot_charpoly]
  have hu : Module.End.HasUnifEigenvalue (Matrix.toLin' Φ) α ⊤ := hne
  exact hu.lt (by norm_num)

theorem wt_top (ι : Qp p ≃+* ℂ) {n : ℕ} {Φ : Matrix (Fin n) (Fin n) (Qp p)} {c : ℝ}
    (h : ∀ α, Φ.charpoly.IsRoot α → ‖ι α‖ ^ 2 = c) : SemistableCompatibility.weightSpace₃ ι Φ c = ⊤ := by
  refine eq_top_iff.2 ?_
  rw [← Module.End.iSup_maxGenEigenspace_eq_top (Matrix.toLin' Φ)]
  refine iSup_le fun α => ?_
  by_cases hr : Φ.charpoly.IsRoot α
  · exact le_iSup₂_of_le (f := fun α (_ : α ∈ {α : Qp p | ‖ι α‖ ^ 2 = c}) =>
      Module.End.maxGenEigenspace (Matrix.toLin' Φ) α) α (h α hr) le_rfl
  · rw [maxGenEigenspace_bot hr]; exact bot_le

theorem wt_bot (ι : Qp p ≃+* ℂ) {n : ℕ} {Φ : Matrix (Fin n) (Fin n) (Qp p)} {c : ℝ}
    (h : ∀ α, Φ.charpoly.IsRoot α → ‖ι α‖ ^ 2 ≠ c) : SemistableCompatibility.weightSpace₃ ι Φ c = ⊥ :=
  iSup₂_eq_bot.2 fun α hα => maxGenEigenspace_bot fun hr => h α hr hα

theorem purePair_zero_of_norm_charpoly_roots (ι : Qp p ≃+* ℂ) {q : ℝ} (hq : 1 < q) (w : ℤ) {n : ℕ} {Φ : Matrix (Fin n) (Fin n) (Qp p)}
    (h : ∀ α, Φ.charpoly.IsRoot α → ‖ι α‖ ^ 2 = q ^ w) : SemistableCompatibility.PurePair ι q w Φ 0 := by
  have inj := zpow_right_injective₀ (zero_lt_one.trans hq) hq.ne'
  refine ⟨eq_top_iff.2 (le_iSup_of_le 0 (by rw [add_zero, wt_top ι h])), fun i => ?_⟩
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp only [pow_zero, Matrix.one_mulVec, Nat.cast_zero, add_zero, sub_zero]
    exact Set.bijOn_id _
  · have hne : ∀ j : ℤ, j ≠ 0 → SemistableCompatibility.weightSpace₃ ι Φ (q ^ (w + j)) = ⊥ := fun j hj =>
      wt_bot ι fun α hr e => hj (by have := inj ((h α hr).symm.trans e); simp at this; omega)
    rw [hne _ (by exact_mod_cast hi.ne'), show w - (i : ℤ) = w + (-(i : ℤ)) by ring,
      hne _ (by simp; omega), Submodule.bot_coe, Set.bijOn_singleton, zero_pow hi.ne', Matrix.zero_mulVec]

theorem zero_roots (ι : Qp p ≃+* ℂ) {q : ℝ} (w : ℤ) {n : ℕ} {Φ : Matrix (Fin n) (Fin n) (Qp p)}
    (h : SemistableCompatibility.PurePair ι q w Φ 0) (α : Qp p) (hα : Φ.charpoly.IsRoot α) : ‖ι α‖ ^ 2 = q ^ w := by
  obtain ⟨v, hv0, hv⟩ := eig_of hα
  have hbot : ∀ i : ℤ, i ≠ 0 → SemistableCompatibility.weightSpace₃ ι Φ (q ^ (w + i)) = ⊥ := fun i hi => by
    refine eq_bot_iff.2 fun x hx => ?_
    rcases Int.eq_nat_or_neg i with ⟨m, rfl | rfl⟩
    · have hm : m ≠ 0 := by exact_mod_cast hi
      have := (h.2 m).injOn hx (Submodule.zero_mem _) (by simp [zero_pow hm])
      exact (Submodule.mem_bot _).2 this
    · have hm : m ≠ 0 := by simpa using hi
      obtain ⟨y, -, hy⟩ := (h.2 m).surjOn (show x ∈ (SemistableCompatibility.weightSpace₃ ι Φ (q ^ (w - m)) : Set _) by
        rw [sub_eq_add_neg]; exact hx)
      simp only [zero_pow hm, Matrix.zero_mulVec] at hy
      exact (Submodule.mem_bot _).2 hy.symm
  have hle : (⨆ i : ℤ, SemistableCompatibility.weightSpace₃ ι Φ (q ^ (w + i))) ≤ SemistableCompatibility.weightSpace₃ ι Φ (q ^ (w + 0)) := iSup_le fun i => by
    by_cases hi : i = 0
    · rw [hi]
    · rw [hbot i hi]; exact bot_le
  have hv' : v ∈ SemistableCompatibility.weightSpace₃ ι Φ (q ^ (w + 0)) := hle (h.1 ▸ Submodule.mem_top)
  rw [add_zero] at hv'
  exact mem_wt ι (mem_maxGenEigenspace_of_mulVec_eq_smul hv) hv' hv0

end
end PhiModuleTheory.G.GenEigenspaceRoots
end
section

open scoped Matrix
open PadicHodge

namespace PhiModuleTheory.G.PurePairConjugation
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem lin_pow (M : Matrix (Fin n) (Fin n) (Qp p)) (m : ℕ) (x : Fin n → Qp p) :
    ((Matrix.toLin' M) ^ m) x = (M ^ m) *ᵥ x := by
  induction m generalizing x with
  | zero => simp
  | succ m ih => rw [pow_succ, Module.End.mul_apply, ih, pow_succ, ← Matrix.mulVec_mulVec, Matrix.toLin'_apply]

theorem inv_conj_pow_matrix (V : GL (Fin n) (Qp p)) (A : Matrix (Fin n) (Fin n) (Qp p)) (m : ℕ) :
    (V⁻¹.val * A * V.val) ^ m = V⁻¹.val * A ^ m * V.val := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih, pow_succ]; simp only [mul_assoc]
    rw [← mul_assoc V.val V⁻¹.val (A * V.val), Units.mul_inv, one_mul]

theorem mulInvVec (V : GL (Fin n) (Qp p)) (x : Fin n → Qp p) : V.val *ᵥ (V⁻¹.val *ᵥ x) = x := by
  rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]

theorem invMulVec (V : GL (Fin n) (Qp p)) (x : Fin n → Qp p) : V⁻¹.val *ᵥ (V.val *ᵥ x) = x := by
  rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]

theorem conj_mv (V : GL (Fin n) (Qp p)) (A : Matrix (Fin n) (Fin n) (Qp p)) (m : ℕ) (x : Fin n → Qp p) :
    (V⁻¹.val * A * V.val) ^ m *ᵥ x = V⁻¹.val *ᵥ (A ^ m *ᵥ (V.val *ᵥ x)) := by
  rw [inv_conj_pow_matrix, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

theorem mem_maxGenEigenspace_conj_iff (V : GL (Fin n) (Qp p)) (Φ : Matrix (Fin n) (Fin n) (Qp p)) (μ : Qp p) (x : Fin n → Qp p) :
    x ∈ Module.End.maxGenEigenspace (Matrix.toLin' (V⁻¹.val * Φ * V.val)) μ ↔
      V.val *ᵥ x ∈ Module.End.maxGenEigenspace (Matrix.toLin' Φ) μ := by
  have e : ∀ M : Matrix (Fin n) (Fin n) (Qp p), Matrix.toLin' M - μ • 1 = Matrix.toLin' (M - μ • 1) := fun M => by
    rw [map_sub, map_smul, Matrix.toLin'_one]; rfl
  have c : V⁻¹.val * Φ * V.val - μ • 1 = V⁻¹.val * (Φ - μ • 1) * V.val := by
    rw [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, Units.inv_mul]
  simp only [Module.End.mem_maxGenEigenspace, e, lin_pow, c, conj_mv]
  refine exists_congr fun m => ⟨fun h => ?_, fun h => by rw [h, Matrix.mulVec_zero]⟩
  rw [← mulInvVec V ((Φ - μ • 1) ^ m *ᵥ (V.val *ᵥ x)), h, Matrix.mulVec_zero]

def basisEqv (V : GL (Fin n) (Qp p)) : (Fin n → Qp p) ≃ₗ[Qp p] (Fin n → Qp p) :=
  LinearEquiv.ofLinearMap (Matrix.toLin' V.val) (Matrix.toLin' V⁻¹.val)
    (by rw [← Matrix.toLin'_mul, Units.mul_inv, Matrix.toLin'_one])
    (by rw [← Matrix.toLin'_mul, Units.inv_mul, Matrix.toLin'_one])

theorem basisEqv_apply (V : GL (Fin n) (Qp p)) (x : Fin n → Qp p) : basisEqv V x = V.val *ᵥ x := by
  simp [basisEqv, Matrix.toLin'_apply]

theorem wt_conj (ι : Qp p ≃+* ℂ) (V : GL (Fin n) (Qp p)) (Φ : Matrix (Fin n) (Fin n) (Qp p)) (c : ℝ) :
    SemistableCompatibility.weightSpace₃ ι (V⁻¹.val * Φ * V.val) c = (SemistableCompatibility.weightSpace₃ ι Φ c).map ((basisEqv V).symm : (Fin n → Qp p) →ₗ[Qp p] (Fin n → Qp p)) := by
  have h : ∀ μ, Module.End.maxGenEigenspace (Matrix.toLin' (V⁻¹.val * Φ * V.val)) μ =
      (Module.End.maxGenEigenspace (Matrix.toLin' Φ) μ).map ((basisEqv V).symm : (Fin n → Qp p) →ₗ[Qp p] (Fin n → Qp p)) := fun μ => by
    rw [← Submodule.comap_equiv_eq_map_symm]
    ext x
    rw [Submodule.mem_comap, mem_maxGenEigenspace_conj_iff]
    simp [basisEqv_apply]
  simp only [SemistableCompatibility.weightSpace₃, h, Submodule.map_iSup]

theorem mem_wt_conj (ι : Qp p ≃+* ℂ) (V : GL (Fin n) (Qp p)) (Φ : Matrix (Fin n) (Fin n) (Qp p)) (c : ℝ)
    (x : Fin n → Qp p) : x ∈ SemistableCompatibility.weightSpace₃ ι (V⁻¹.val * Φ * V.val) c ↔ V.val *ᵥ x ∈ SemistableCompatibility.weightSpace₃ ι Φ c := by
  rw [wt_conj, Submodule.mem_map_equiv, LinearEquiv.symm_symm, basisEqv_apply]

theorem purePair_conj (ι : Qp p ≃+* ℂ) {q : ℝ} {w : ℤ} (V : GL (Fin n) (Qp p)) {Φ N : Matrix (Fin n) (Fin n) (Qp p)}
    (h : SemistableCompatibility.PurePair ι q w Φ N) : SemistableCompatibility.PurePair ι q w (V⁻¹.val * Φ * V.val) (V⁻¹.val * N * V.val) := by
  refine ⟨?_, fun i => ⟨fun x hx => ?_, fun x hx y hy e => ?_, fun y hy => ?_⟩⟩
  · simp only [wt_conj, ← Submodule.map_iSup, h.1, Submodule.map_top, LinearEquiv.range]
  · rw [SetLike.mem_coe, mem_wt_conj] at hx ⊢
    simp only [conj_mv, mulInvVec]
    exact (h.2 i).mapsTo hx
  · rw [SetLike.mem_coe, mem_wt_conj] at hx hy
    simp only [conj_mv] at e
    have e' := congrArg (V.val *ᵥ ·) e
    simp only [mulInvVec] at e'
    have := (h.2 i).injOn hx hy e'
    rw [← invMulVec V x, this, invMulVec]
  · rw [SetLike.mem_coe, mem_wt_conj] at hy
    obtain ⟨z, hz, hz'⟩ := (h.2 i).surjOn hy
    refine ⟨V⁻¹.val *ᵥ z, ?_, ?_⟩
    · rw [SetLike.mem_coe, mem_wt_conj, mulInvVec]; exact hz
    · simp only [conj_mv, mulInvVec]
      simp only at hz'
      rw [hz', invMulVec]

end
end PhiModuleTheory.G.PurePairConjugation
end
section

open scoped Matrix
open PadicHodge

namespace PhiModuleTheory.G.PurePairDiagonal
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem apply_eq_zero_of_mem_maxGenEigenspace_diagonal (d : Fin n → Qp p) (μ : Qp p) (x : Fin n → Qp p)
    (h : x ∈ Module.End.maxGenEigenspace (Matrix.toLin' (Matrix.diagonal d)) μ) (j : Fin n) (hj : d j ≠ μ) :
    x j = 0 := by
  rw [Module.End.mem_maxGenEigenspace] at h
  obtain ⟨m, hm⟩ := h
  have e : Matrix.toLin' (Matrix.diagonal d) - μ • 1 = Matrix.toLin' (Matrix.diagonal fun j => d j - μ) := by
    rw [← Matrix.diagonal_sub, ← Matrix.smul_one_eq_diagonal, map_sub, map_smul, Matrix.toLin'_one]; rfl
  rw [e, PhiModuleTheory.G.PurePairConjugation.lin_pow, Matrix.diagonal_pow] at hm
  have := congrFun hm j
  rw [Matrix.mulVec_diagonal, Pi.zero_apply] at this
  exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (sub_ne_zero.2 hj))

theorem single_mem_maxGenEigenspace_diagonal (d : Fin n → Qp p) (j : Fin n) (a : Qp p) :
    Pi.single j a ∈ Module.End.maxGenEigenspace (Matrix.toLin' (Matrix.diagonal d)) (d j) := by
  refine PhiModuleTheory.G.GenEigenspaceRoots.mem_maxGenEigenspace_of_mulVec_eq_smul ?_
  ext i
  rw [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

theorem mem_wt_diag (ι : Qp p ≃+* ℂ) (d : Fin n → Qp p) (c : ℝ) (x : Fin n → Qp p) :
    x ∈ SemistableCompatibility.weightSpace₃ ι (Matrix.diagonal d) c ↔ ∀ j, ‖ι (d j)‖ ^ 2 ≠ c → x j = 0 := by
  constructor
  · intro hx
    let P : Submodule (Qp p) (Fin n → Qp p) :=
      ⨅ j ∈ {j | ‖ι (d j)‖ ^ 2 ≠ c}, LinearMap.ker (LinearMap.proj j : (Fin n → Qp p) →ₗ[Qp p] Qp p)
    have hle : SemistableCompatibility.weightSpace₃ ι (Matrix.diagonal d) c ≤ P := iSup₂_le fun μ hμ y hy => by
      simp only [P, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.coe_proj, Function.eval]
      intro j hj
      exact apply_eq_zero_of_mem_maxGenEigenspace_diagonal d μ y hy j fun e => hj (by rw [e]; exact hμ)
    have := hle hx
    simp only [P, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.coe_proj, Function.eval] at this
    exact this
  · intro h
    rw [← Finset.univ_sum_single x]
    refine Submodule.sum_mem _ fun j _ => ?_
    by_cases hj : ‖ι (d j)‖ ^ 2 = c
    · exact le_iSup₂_of_le (f := fun α (_ : α ∈ {α : Qp p | ‖ι α‖ ^ 2 = c}) =>
        Module.End.maxGenEigenspace (Matrix.toLin' (Matrix.diagonal d)) α) (d j) hj le_rfl (single_mem_maxGenEigenspace_diagonal d j _)
    · rw [h j hj, Pi.single_zero]; exact Submodule.zero_mem _

def dMat (p k : ℕ) [Fact p.Prime] : Matrix (Fin (k + 1)) (Fin (k + 1)) (Qp p) :=
  Matrix.of fun a b : Fin (k + 1) => if a.val + 1 = b.val then (b.val : Qp p) else 0

def extendByZeroNat {k : ℕ} (x : Fin (k + 1) → Qp p) (m : ℕ) : Qp p := if h : m < k + 1 then x ⟨m, h⟩ else 0

theorem extendByZeroNat_val {k : ℕ} (x : Fin (k + 1) → Qp p) (j : Fin (k + 1)) : extendByZeroNat x j.val = x j := by
  simp [extendByZeroNat, j.2]

theorem dMat_mv (k : ℕ) (x : Fin (k + 1) → Qp p) (a : Fin (k + 1)) :
    (dMat p k *ᵥ x) a = ((a.val + 1 : ℕ) : Qp p) * extendByZeroNat x (a.val + 1) := by
  have e : ∀ b : Fin (k + 1), dMat p k a b * x b =
      (fun m : ℕ => if a.val + 1 = m then (m : Qp p) * extendByZeroNat x m else 0) b.val := fun b => by
    simp only [dMat, Matrix.of_apply, extendByZeroNat_val]; split_ifs <;> simp
  rw [Matrix.mulVec, dotProduct, Finset.sum_congr rfl fun b _ => e b,
    Fin.sum_univ_eq_sum_range (fun m : ℕ => if a.val + 1 = m then (m : Qp p) * extendByZeroNat x m else 0) (k + 1),
    Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [Finset.mem_range] at h; simp [extendByZeroNat, h]

theorem extendByZeroNat_derivMatrix_mulVec (k : ℕ) (x : Fin (k + 1) → Qp p) (m : ℕ) :
    extendByZeroNat (dMat p k *ᵥ x) m = ((m + 1 : ℕ) : Qp p) * extendByZeroNat x (m + 1) := by
  by_cases h : m < k + 1
  · rw [show extendByZeroNat (dMat p k *ᵥ x) m = (dMat p k *ᵥ x) ⟨m, h⟩ by simp [extendByZeroNat, h], dMat_mv]
  · have h' : ¬ m + 1 < k + 1 := by omega
    simp [extendByZeroNat, h, h']

theorem dMat_pow_mv (k m : ℕ) (x : Fin (k + 1) → Qp p) (a : Fin (k + 1)) :
    (dMat p k ^ m *ᵥ x) a = ((a.val + m).descFactorial m : Qp p) * extendByZeroNat x (a.val + m) := by
  induction m generalizing x with
  | zero => simp [extendByZeroNat_val]
  | succ m ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, ih, extendByZeroNat_derivMatrix_mulVec, ← mul_assoc, ← Nat.cast_mul, ← add_assoc,
      Nat.succ_descFactorial_succ, mul_comm (a.val + m + 1)]

theorem desc_ne {j i : ℕ} (h : i ≤ j) : (j.descFactorial i : Qp p) ≠ 0 :=
  Nat.cast_ne_zero.2 fun e => by rw [Nat.descFactorial_eq_zero_iff_lt] at e; omega

theorem memW (ι : Qp p ≃+* ℂ) {q : ℝ} (hq : 1 < q) (w : ℤ) (k : ℕ) (d : Fin (k + 1) → Qp p)
    (hd : ∀ j : Fin (k + 1), ‖ι (d j)‖ ^ 2 = q ^ ((k : ℤ) * w + (2 * (j.val : ℤ) - k))) (i : ℤ)
    (x : Fin (k + 1) → Qp p) : x ∈ SemistableCompatibility.weightSpace₃ ι (Matrix.diagonal d) (q ^ ((k : ℤ) * w + i)) ↔
      ∀ j : Fin (k + 1), 2 * (j.val : ℤ) - k ≠ i → x j = 0 := by
  have inj := zpow_right_injective₀ (zero_lt_one.trans hq) hq.ne'
  rw [mem_wt_diag]
  refine forall_congr' fun j => ?_
  rw [hd j]
  exact imp_congr_left ⟨fun h e => h (by rw [e]), fun h e => h (by have := inj e; omega)⟩

theorem purePair_diagonal_derivMatrix (ι : Qp p ≃+* ℂ) {q : ℝ} (hq : 1 < q) (w : ℤ) (k : ℕ) (d : Fin (k + 1) → Qp p)
    (hd : ∀ j : Fin (k + 1), ‖ι (d j)‖ ^ 2 = q ^ ((k : ℤ) * w + (2 * (j.val : ℤ) - k))) :
    SemistableCompatibility.PurePair ι q ((k : ℤ) * w) (Matrix.diagonal d) (dMat p k) := by
  have M := memW ι hq w k d hd
  refine ⟨eq_top_iff.2 fun x _ => ?_, fun i => ⟨fun x hx => ?_, fun x hx y hy e => ?_, fun y hy => ?_⟩⟩
  · rw [← Finset.univ_sum_single x]
    refine Submodule.sum_mem _ fun j _ => ?_
    refine (le_iSup (fun i : ℤ => SemistableCompatibility.weightSpace₃ ι (Matrix.diagonal d) (q ^ ((k : ℤ) * w + i)))
      (2 * (j.val : ℤ) - k)) ((M _ _).2 fun j' hj' => ?_)
    have : j' ≠ j := fun e => hj' (by rw [e])
    simp [this]
  · rw [SetLike.mem_coe, M] at hx
    show dMat p k ^ i *ᵥ x ∈ SemistableCompatibility.weightSpace₃ ι (Matrix.diagonal d) (q ^ ((k : ℤ) * w - i))
    rw [sub_eq_add_neg, M]
    intro a ha
    rw [dMat_pow_mv, extendByZeroNat]
    split_ifs with h
    · rw [hx ⟨a.val + i, h⟩ (by simp only []; push_cast; omega), mul_zero]
    · rw [mul_zero]
  · rw [SetLike.mem_coe, M] at hx hy
    funext j
    by_cases hj : 2 * (j.val : ℤ) - k = i
    · have hij : i ≤ j.val := by have := j.2; omega
      have := congrFun e ⟨j.val - i, by have := j.2; omega⟩
      simp only [dMat_pow_mv, Nat.sub_add_cancel hij] at this
      rw [← extendByZeroNat_val x, ← extendByZeroNat_val y]
      exact mul_left_cancel₀ (desc_ne hij) this
    · rw [hx j hj, hy j hj]
  · have hy' := (M (-(i : ℤ)) y).1 (by rw [← sub_eq_add_neg]; exact hy)
    refine ⟨fun j => if 2 * (j.val : ℤ) - k = i then extendByZeroNat y (j.val - i) / (j.val.descFactorial i : Qp p) else 0,
      (M _ _).2 fun j hj => by simp only [if_neg hj], ?_⟩
    funext a
    simp only [dMat_pow_mv]
    by_cases h : 2 * (a.val : ℤ) - k = -i
    · have hak : a.val + i < k + 1 := by have := a.2; omega
      rw [extendByZeroNat, dif_pos hak]
      simp only []
      rw [if_pos (by push_cast; omega), Nat.add_sub_cancel, extendByZeroNat_val]
      field_simp [desc_ne (p := p) (Nat.le_add_left i a.val)]
    · rw [hy' a h, extendByZeroNat]
      split_ifs with h2 h3 <;>
        first | rw [mul_zero] | (exfalso; simp only [Fin.val_mk] at h3; push_cast at h3; omega)

end
end PhiModuleTheory.G.PurePairDiagonal
end
section

open scoped Matrix
open PadicHodge

namespace PhiModuleTheory.G.NilpotentJordanWeights
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def nilpotentJordanTwo (p : ℕ) [Fact p.Prime] : Matrix (Fin 2) (Fin 2) (Qp p) := !![0, 1; 0, 0]

theorem sq_zero {N : Matrix (Fin 2) (Fin 2) (Qp p)} (h : IsNilpotent N) : N * N = 0 := by
  obtain ⟨m, hm⟩ := h
  have hdet : N.det = 0 := by
    have := congrArg Matrix.det hm
    rw [Matrix.det_pow, Matrix.det_zero] at this
    exact pow_eq_zero_iff'.1 this |>.1
  have ch : N * N = N.trace • N := by
    rw [Matrix.det_fin_two] at hdet
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.trace, Fin.sum_univ_two] <;> first | ring1 | linear_combination -hdet
  have pw : ∀ n : ℕ, N ^ (n + 1) = N.trace ^ n • N := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ih, Matrix.smul_mul, ch, smul_smul, pow_succ]
  by_cases hN : N = 0
  · rw [hN, mul_zero]
  rcases m with _ | m
  · exact absurd (hm.symm.trans (pow_zero N)) (by simp)
  rw [pw, smul_eq_zero] at hm
  rcases hm with ht | ht
  · rcases m with _ | m
    · simp at ht
    · rw [ch, pow_eq_zero_iff (Nat.succ_ne_zero _) |>.1 ht, zero_smul]
  · exact absurd ht hN

theorem conj_of {V : GL (Fin 2) (Qp p)} {X D : Matrix (Fin 2) (Fin 2) (Qp p)} (h : X * V.val = V.val * D) :
    V⁻¹.val * X * V.val = D := by
  rw [mul_assoc, h, ← mul_assoc, Units.inv_mul, one_mul]

theorem exists_jordanBasis_of_sq_eq_zero {N : Matrix (Fin 2) (Fin 2) (Qp p)} (h0 : N ≠ 0) (hsq : N * N = 0) :
    ∃ Y : GL (Fin 2) (Qp p), N * Y.val = Y.val * nilpotentJordanTwo p := by
  have e00 := congrFun (congrFun hsq 0) 0
  have e10 := congrFun (congrFun hsq 1) 0
  have e11 := congrFun (congrFun hsq 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply] at e00 e10 e11
  by_cases h10 : N 1 0 = 0
  · have n00 : N 0 0 = 0 := by rw [h10] at e00; simpa using e00
    have n11 : N 1 1 = 0 := by rw [h10] at e11; simpa using e11
    have n01 : N 0 1 ≠ 0 := fun h => h0 (by ext i j; fin_cases i <;> fin_cases j <;> simp [*])
    refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![N 0 1, 0; 0, 1] (by simp [n01]), ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, nilpotentJordanTwo, *]
  · refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![N 0 0, 1; N 1 0, 0] (by simp [Matrix.det_fin_two, h10]), ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, nilpotentJordanTwo] <;>
      first | linear_combination e00 | linear_combination e10

theorem conj_mul (Y : GL (Fin 2) (Qp p)) (A B : Matrix (Fin 2) (Fin 2) (Qp p)) :
    (Y⁻¹.val * A * Y.val) * (Y⁻¹.val * B * Y.val) = Y⁻¹.val * (A * B) * Y.val := by
  simp only [mul_assoc]; rw [← mul_assoc Y.val Y⁻¹.val, Units.mul_inv, one_mul]

theorem struct2 {N Φ : Matrix (Fin 2) (Fin 2) (Qp p)} {Q : Qp p} (h0 : N ≠ 0) (hnil : IsNilpotent N)
    (hΦ : IsUnit Φ) (hrel : N * Φ = Q • (Φ * N)) (hQ : Q ≠ 1) :
    ∃ (V : GL (Fin 2) (Qp p)) (α : Qp p), α ≠ 0 ∧ N * V.val = V.val * nilpotentJordanTwo p ∧
      Φ * V.val = V.val * Matrix.diagonal ![α, Q * α] := by
  obtain ⟨Y, hY⟩ := exists_jordanBasis_of_sq_eq_zero h0 (sq_zero hnil)
  set T := Y⁻¹.val * Φ * Y.val with hTdef
  have hT : Φ * Y.val = Y.val * T := by
    rw [hTdef, ← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul]
  have hE : nilpotentJordanTwo p * T = Q • (T * nilpotentJordanTwo p) := by
    rw [← conj_of hY, hTdef, conj_mul, conj_mul, hrel, Matrix.mul_smul, Matrix.smul_mul]
  have t10 : T 1 0 = 0 := by
    have := congrFun (congrFun hE 0) 0
    simpa [nilpotentJordanTwo, Matrix.mul_apply, Fin.sum_univ_two] using this
  have t11 : T 1 1 = Q * T 0 0 := by
    have := congrFun (congrFun hE 0) 1
    simpa [nilpotentJordanTwo, Matrix.mul_apply, Fin.sum_univ_two] using this
  have hdet : T.det ≠ 0 := by
    rw [hTdef, Matrix.coe_units_inv, Matrix.det_conj' Y.isUnit]
    exact ((Matrix.isUnit_iff_isUnit_det Φ).1 hΦ).ne_zero
  have hα : T 0 0 ≠ 0 := fun h => hdet (by rw [Matrix.det_fin_two, t10, h]; ring)
  have hQ1 : Q - 1 ≠ 0 := sub_ne_zero.2 hQ
  set tt := T 0 1 / (T 0 0 * (Q - 1)) with htt
  let Z := Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, tt; 0, 1] (by simp)
  have hZ1 : T * Z.val = Z.val * Matrix.diagonal ![T 0 0, Q * T 0 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Z, Matrix.mul_apply, Fin.sum_univ_two, t10, t11]
    rw [htt]; field_simp; ring
  have hZ2 : nilpotentJordanTwo p * Z.val = Z.val * nilpotentJordanTwo p := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Z, nilpotentJordanTwo, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨Y * Z, T 0 0, hα, ?_, ?_⟩
  · rw [Units.val_mul, ← mul_assoc, hY, mul_assoc, hZ2, ← mul_assoc]
  · rw [Units.val_mul, ← mul_assoc, hT, mul_assoc, hZ1, ← mul_assoc]

theorem mem_wt_iSup {n : ℕ} (ι : Qp p ≃+* ℂ) {Φ : Matrix (Fin n) (Fin n) (Qp p)} {α : Qp p} {f : ℤ → ℝ}
    {v : Fin n → Qp p} (hv : v ∈ Module.End.maxGenEigenspace (Matrix.toLin' Φ) α)
    (hc : v ∈ ⨆ i, SemistableCompatibility.weightSpace₃ ι Φ (f i)) (h0 : v ≠ 0) : ∃ i, ‖ι α‖ ^ 2 = f i := by
  by_contra hne
  simp only [not_exists] at hne
  have hle : (⨆ i, SemistableCompatibility.weightSpace₃ ι Φ (f i)) ≤ ⨆ β ∈ {β | β ≠ α}, Module.End.maxGenEigenspace (Matrix.toLin' Φ) β :=
    iSup_le fun i => iSup₂_le fun β hβ => le_iSup₂_of_le (f := fun β (_ : β ∈ {β | β ≠ α}) =>
      Module.End.maxGenEigenspace (Matrix.toLin' Φ) β) β (fun e => hne i (by rw [← e]; exact hβ)) le_rfl
  exact h0 (Submodule.disjoint_def.1 ((Module.End.independent_maxGenEigenspace _).disjoint_biSup
    (y := {β | β ≠ α}) (by simp)) v hv (hle hc))

theorem wt_alpha (ι : Qp p ≃+* ℂ) {q : ℝ} (hq : 1 < q) {w : ℤ} {α Q : Qp p} (hQ : ‖ι Q‖ = q)
    (h : SemistableCompatibility.PurePair ι q w (Matrix.diagonal ![α, Q * α]) (nilpotentJordanTwo p)) : ‖ι α‖ ^ 2 = q ^ (w - 1) := by
  have e0 : (Pi.single 0 1 : Fin 2 → Qp p) ≠ 0 := fun h => by have := congrFun h 0; simp at this
  have e1 : (Pi.single 1 1 : Fin 2 → Qp p) ≠ 0 := fun h => by have := congrFun h 1; simp at this
  have m0 : ∀ c, (Pi.single 0 1 : Fin 2 → Qp p) ∈ SemistableCompatibility.weightSpace₃ ι (Matrix.diagonal ![α, Q * α]) c ↔
      ‖ι α‖ ^ 2 = c := fun c => by
    rw [PhiModuleTheory.G.PurePairDiagonal.mem_wt_diag]
    refine ⟨fun h => by_contra fun hc => by simpa using h 0 hc, fun hc j hj => ?_⟩
    fin_cases j
    · exact absurd hc hj
    · simp
  have m1 : ∀ c, (Pi.single 1 1 : Fin 2 → Qp p) ∈ SemistableCompatibility.weightSpace₃ ι (Matrix.diagonal ![α, Q * α]) c ↔
      ‖ι (Q * α)‖ ^ 2 = c := fun c => by
    rw [PhiModuleTheory.G.PurePairDiagonal.mem_wt_diag]
    refine ⟨fun h => by_contra fun hc => by simpa using h 1 hc, fun hc j hj => ?_⟩
    fin_cases j
    · simp
    · exact absurd hc hj
  have hq0 : q ≠ 0 := by linarith
  have E2 : nilpotentJordanTwo p ^ 2 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [nilpotentJordanTwo, sq, Matrix.mul_apply, Fin.sum_univ_two]
  have En : ∀ n ≥ 2, nilpotentJordanTwo p ^ n = 0 := fun n hn => by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn; rw [pow_add, E2, zero_mul]
  have Ee : ∀ n ≥ 1, nilpotentJordanTwo p ^ n *ᵥ (Pi.single 0 1 : Fin 2 → Qp p) = 0 := fun n hn => by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [add_comm, pow_succ, ← Matrix.mulVec_mulVec,
      show nilpotentJordanTwo p *ᵥ (Pi.single 0 1 : Fin 2 → Qp p) = 0 by
        ext i; fin_cases i <;> simp [nilpotentJordanTwo, Matrix.mulVec, dotProduct, Fin.sum_univ_two], Matrix.mulVec_zero]
  obtain ⟨i0, hi0⟩ := mem_wt_iSup ι (PhiModuleTheory.G.PurePairDiagonal.single_mem_maxGenEigenspace_diagonal ![α, Q * α] 0 1) (h.1 ▸ Submodule.mem_top) e0
  simp only [Matrix.cons_val_zero] at hi0
  have key : i0 = -1 := by
    by_contra hne
    rcases (show 1 ≤ i0 ∨ i0 = 0 ∨ i0 ≤ -2 by omega) with h1 | h1 | h1
    · lift i0 to ℕ using (by omega)
      exact e0 ((h.2 i0).injOn ((m0 _).2 hi0) (Submodule.zero_mem _) (by simp [Ee i0 (by omega)]))
    · subst h1
      have hm : (Pi.single 1 1 : Fin 2 → Qp p) ∈ SemistableCompatibility.weightSpace₃ ι (Matrix.diagonal ![α, Q * α]) (q ^ (w + (2 : ℕ))) := by
        rw [m1, map_mul, norm_mul, mul_pow, hQ, hi0, add_zero, zpow_add₀ hq0, zpow_natCast, mul_comm]
      exact e1 ((h.2 2).injOn hm (Submodule.zero_mem _) (by simp only [E2, Matrix.zero_mulVec]))
    · obtain ⟨n, hn⟩ : ∃ n : ℕ, i0 = -n := ⟨(-i0).toNat, by omega⟩
      subst hn
      obtain ⟨z, -, hz⟩ := (h.2 n).surjOn ((m0 _).2 (hi0.trans (by rw [sub_eq_add_neg])))
      simp only [En n (by omega), Matrix.zero_mulVec] at hz
      exact e0 hz.symm
  rw [hi0, key, ← sub_eq_add_neg]

end
end PhiModuleTheory.G.NilpotentJordanWeights
end

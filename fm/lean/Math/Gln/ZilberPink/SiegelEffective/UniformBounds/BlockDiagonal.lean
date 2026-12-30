import Gln.ZilberPink.SiegelEffective.UniformBounds.FibrePowerStatements
import Gln.ZilberPink.Siegel.GaloisAction.ThetaSeries

set_option autoImplicit false
noncomputable section
namespace SiegelEffective.U.FibrePowerBlockStatement
open SiegelZilberPink Matrix Complex SiegelZilberPink.ThetaGaloisAction
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g j : ℕ}

section
variable {n κ R : Type} [Fintype n] [DecidableEq n] [Fintype κ] [DecidableEq κ] [CommRing R] (e : n × Fin j ≃ κ)
def bd (R : Type) [CommRing R] : (Fin j → Matrix n n R) →ₐ[R] Matrix κ κ R := .ofLinearMap
  { toFun := fun A => (blockDiagonal A).submatrix e.symm e.symm
    map_add' := fun A B => by rw [blockDiagonal_add]; rfl
    map_smul' := fun c A => by rw [blockDiagonal_smul]; rfl }
  (by show (blockDiagonal 1).submatrix _ _ = 1; rw [blockDiagonal_one, submatrix_one_equiv])
  fun A B => by
    show (blockDiagonal fun k => A k * B k).submatrix _ _ = (blockDiagonal A).submatrix _ _ * (blockDiagonal B).submatrix _ _
    rw [blockDiagonal_mul, submatrix_mul_equiv]
theorem bd_apply (A : Fin j → Matrix n n R) (p q : n) (i k : Fin j) :
    bd e R A (e (p, i)) (e (q, k)) = if i = k then A i p q else 0 := by
  show blockDiagonal A (e.symm (e _)) (e.symm (e _)) = _
  rw [e.symm_apply_apply, e.symm_apply_apply, blockDiagonal_apply]
theorem bd_T (A : Fin j → Matrix n n R) : (bd e R A)ᵀ = bd e R fun i => (A i)ᵀ := by
  show ((blockDiagonal A).submatrix _ _)ᵀ = _
  rw [transpose_submatrix, blockDiagonal_transpose]; rfl
theorem bd_map {R' : Type} [CommRing R'] (f : R → R') (h : f 0 = 0) (A : Fin j → Matrix n n R) :
    (bd e R A).map f = bd e R' fun i => (A i).map f := by
  show ((blockDiagonal A).map f).submatrix e.symm e.symm = _
  rw [blockDiagonal_map _ _ h]; rfl
theorem bd_inj : Function.Injective (bd e R) := fun A B h => funext fun i => Matrix.ext fun p q => by
  simpa [bd_apply] using congrFun (congrFun h (e (p, i))) (e (q, i))
theorem bd_inv {A : Fin j → Matrix n n R} (h : ∀ i, IsUnit (A i).det) : (bd e R A)⁻¹ = bd e R fun i => (A i)⁻¹ :=
  inv_eq_right_inv (by rw [← map_mul, ← map_one (bd e R)]; exact congrArg _ (funext fun i => mul_nonsing_inv _ (h i)))
omit [DecidableEq n] [DecidableEq κ] in
theorem dot_eq (x y : κ → R) : x ⬝ᵥ y = ∑ i, (fun p => x (e (p, i))) ⬝ᵥ fun p => y (e (p, i)) := by
  rw [dotProduct, ← e.sum_comp, Fintype.sum_prod_type_right]; rfl
theorem bd_quad (A : Fin j → Matrix n n R) (x y : κ → R) :
    x ⬝ᵥ bd e R A *ᵥ y = ∑ i, (fun p => x (e (p, i))) ⬝ᵥ A i *ᵥ fun p => y (e (p, i)) := by
  rw [dot_eq e]
  refine Finset.sum_congr rfl fun i _ => congrArg _ (funext fun p => ?_)
  rw [mulVec, dot_eq e, Finset.sum_eq_single i (fun k _ h => by simp [dotProduct, bd_apply, h.symm]) (by simp)]
  simp [dotProduct, mulVec, bd_apply]
theorem bd_pos {A : Fin j → Matrix n n ℝ} (h : ∀ i, (A i).PosDef) : (bd e ℝ A).PosDef := by
  refine .of_dotProduct_mulVec_pos ((bd_T e A).trans (congrArg _ (funext fun i => (h i).1))) fun x hx => ?_
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hx
  obtain ⟨⟨p, i⟩, rfl⟩ := e.surjective a
  rw [bd_quad]
  exact Finset.sum_pos' (fun i _ => (h i).posSemidef.dotProduct_mulVec_nonneg _)
    ⟨i, Finset.mem_univ i, (h i).dotProduct_mulVec_pos (Function.ne_iff.2 ⟨p, ha⟩)⟩
end

def e1 (g j : ℕ) : Fin g × Fin j ≃ Fin (j * g) := (Equiv.prodComm _ _).trans finProdFinEquiv
def e2 (g j : ℕ) : SymplecticIndex g × Fin j ≃ SymplecticIndex (j * g) := (Equiv.sumProdDistrib _ _ _).trans ((e1 g j).sumCongr (e1 g j))
abbrev φ (R : Type) [CommRing R] : (Fin j → Mat g R) →ₐ[R] Mat (j * g) R := bd (e2 g j) R
theorem bl_eq_bd (τ : Fin j → Pt g) : bl τ = bd (e1 g j) ℂ τ := rfl
variable {R : Type} [CommRing R]
theorem φ_blocks (a b c d : Fin j → Matrix (Fin g) (Fin g) R) : φ R (fun i => fromBlocks (a i) (b i) (c i) (d i)) =
    fromBlocks (bd (e1 g j) R a) (bd (e1 g j) R b) (bd (e1 g j) R c) (bd (e1 g j) R d) := by
  ext (x | x) (y | y) <;> rfl
theorem φ_J : φ R (fun _ : Fin j => J (Fin g) R) = J (Fin (j * g)) R :=
  (φ_blocks 0 (-1) 1 0).trans (by rw [map_zero, map_neg, map_one]; rfl)
theorem isSp_blockDiagonal_iff (A : Fin j → Mat g R) : IsSymplecticLie (φ R A) ↔ ∀ i, IsSymplecticLie (A i) := by
  rw [IsSymplecticLie, bd_T, ← φ_J, ← map_mul, ← map_mul, ← map_add, map_eq_zero_iff _ (bd_inj _), funext_iff]; rfl
theorem toR_blockDiagonal (A : Fin j → Mat g ℚ) : toR (φ ℚ A) = φ ℝ fun i => toR (A i) := bd_map _ _ Rat.cast_zero A
theorem blockDiagonal_mem_siegel {τ : Fin j → Pt g} (h : ∀ i, τ i ∈ siegel g) : bl τ ∈ siegel (j * g) :=
  ⟨(bd_T (e1 g j) τ).trans (congrArg _ (funext fun i => (h i).1)), by rw [bl_eq_bd, bd_map _ _ zero_im]; exact bd_pos _ fun i => (h i).2⟩
theorem cx_blockDiagonal {τ : Fin j → Pt g} (h : ∀ i, τ i ∈ siegel g) : cx (bl τ) = φ ℝ fun i => cx (τ i) := by
  refine Eq.trans ?_ (φ_blocks _ _ _ _).symm
  rw [cx, bl_eq_bd, bd_map _ _ zero_im, bd_map _ _ zero_re, bd_inv _ fun i => (h i).2.det_pos.ne'.isUnit]
  simp only [← map_mul, ← map_add, ← map_neg]
  rfl
def φS (γ : Fin j → Sp g) : Sp (j * g) := ⟨φ ℤ fun i => (γ i).1, SymplecticGroup.mem_iff.2 (by
  rw [← φ_J, bd_T, ← map_mul, ← map_mul]; exact congrArg _ (funext fun i => SymplecticGroup.mem_iff.1 (γ i).2))⟩
theorem act_blockDiagonal₂ (l2 : L2) (γ : Fin j → Sp g) {τ : Fin j → Pt g} (h : ∀ i, τ i ∈ siegel g) :
    act (φS γ).1 (bl τ) = bl fun i => act (γ i).1 (τ i) := by
  have e : (φS γ).1.map (Int.cast : ℤ → ℂ) = _ := (bd_map _ _ Int.cast_zero _).trans
    ((congrArg _ (funext fun i => (fromBlocks_toBlocks _).symm)).trans (φ_blocks _ _ _ _))
  rw [act, den, e, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, bl_eq_bd, bl_eq_bd]
  simp only [← map_mul, ← map_add]
  rw [bd_inv, ← map_mul]
  · rfl
  · exact fun i => (((l2 g).2.1 (γ i)).2 _ (h i)).1.isUnit
theorem tsum_pi {κ : Type} (j : ℕ) (f : Fin j → κ → ℂ) (h : ∀ i, Summable fun k => ‖f i k‖) :
    (Summable fun n : Fin j → κ => ‖∏ i, f i (n i)‖) ∧ ∑' n : Fin j → κ, ∏ i, f i (n i) = ∏ i, ∑' k, f i k := by
  induction j with
  | zero => exact ⟨.of_finite, by simp⟩
  | succ j ih =>
    obtain ⟨a, b⟩ := ih (fun i => f i.succ) fun i => h _
    rw [← (Fin.consEquiv fun _ => κ).summable_iff, ← (Fin.consEquiv fun _ => κ).tsum_eq, Fin.prod_univ_succ, ← b,
      tsum_mul_tsum_of_summable_norm (h 0) a]
    have e : ∀ x : κ × (Fin j → κ), f 0 x.1 * ∏ i : Fin j, f i.succ (x.2 i) = ∏ i, f i (Fin.consEquiv (fun _ => κ) x i) :=
      fun x => by rw [Fin.prod_univ_succ]; rfl
    have s := Summable.mul_norm (f := f 0) (g := fun n : Fin j → κ => ∏ i : Fin j, f i.succ (n i)) (h 0) a
    exact ⟨s.congr fun x => congrArg norm (e x), tsum_congr fun x => (e x).symm⟩
theorem thC_blockDiagonal_eq_prod {τ : Fin j → Pt g} (h : ∀ i, τ i ∈ siegel g) (y : SymplecticIndex (j * g) → ℂ) :
    thC (bl τ) y = ∏ i, thC (τ i) (y ∘ Sum.map (sl i) (sl i)) := by
  refine Eq.trans ?_ (tsum_pi j _ fun i => term_summable (h i) _).2
  rw [← ((finProdFinEquiv.symm.arrowCongr (Equiv.refl ℤ)).trans (Equiv.curry _ _ _)).tsum_eq]
  refine tsum_congr fun n => ?_
  rw [term, bl_eq_bd, bd_quad, dot_eq (e1 g j), dot_eq (e1 g j) (y ∘ .inr), Finset.sum_div, Finset.sum_div,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ex, Finset.mul_sum, exp_sum]
  rfl

theorem blk (l2 : L2) : FibrePowerBlockStatement := fun _ _ => ⟨fun _ h => ⟨blockDiagonal_mem_siegel h, fun M c => by
    simp only [thetaNull₂, th_eq]; exact thC_blockDiagonal_eq_prod h _⟩,
  ⟨fun R _ => φ R, fun _ _ => ⟨bd_inj _, isSp_blockDiagonal_iff⟩, toR_blockDiagonal, fun _ => cx_blockDiagonal⟩, fun γ => ⟨φS γ, fun _ => act_blockDiagonal₂ l2 γ⟩⟩

theorem mem_realSpan_iff_map_mem (𝔩 : Lie g) (Y : Mat g ℝ) : Y ∈ rs 𝔩 ↔ ∀ l : ℝ →ₗ[ℚ] ℚ, Y.map l ∈ 𝔩 := by
  classical
  refine ⟨fun h => ?_, fun h => ?_⟩
  · induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      intro l
      convert 𝔩.smul_mem (l 1) hA using 1
      ext a b
      simp only [map_apply, Matrix.smul_apply, smul_eq_mul]
      rw [mul_comm, ← smul_eq_mul, ← map_smul, Rat.smul_one_eq_cast]
    | zero => intro l; rw [Matrix.map_zero _ (map_zero l)]; exact zero_mem _
    | add x y _ _ a b => intro l; rw [Matrix.map_add _ (map_add l)]; exact add_mem (a l) (b l)
    | smul c x _ a => exact fun l => a (l.comp (LinearMap.mulLeft ℚ c))
  · let b := Module.Basis.ofVectorSpace ℚ ℝ
    have e : Y = ∑ k ∈ Finset.univ.biUnion fun q : SymplecticIndex g × SymplecticIndex g => (b.repr (Y q.1 q.2)).support, b k • toR (Y.map (b.coord k)) := by
      ext p q
      conv_lhs => rw [← b.linearCombination_repr (Y p q), Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _
        (Finset.subset_biUnion_of_mem (fun q : SymplecticIndex g × SymplecticIndex g => (b.repr (Y q.1 q.2)).support) (Finset.mem_univ (p, q)))
        (fun i a => a • b i) fun _ _ => zero_smul _ _]
      simp only [Matrix.sum_apply, Matrix.smul_apply, toR, map_apply, smul_eq_mul, Rat.smul_def, mul_comm]
      rfl
    rw [e]
    exact sum_mem fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h _, rfl⟩)
theorem lie_construction_mono {𝔩 𝔪 : Lie g} (h : 𝔩 ≤ 𝔪) : rs 𝔩 ≤ rs 𝔪 := Submodule.span_mono (Set.image_mono h)
theorem toR_mem_realSpan₂ (𝔩 : Lie g) (A : Mat g ℚ) (h : A ∈ 𝔩) : toR A ∈ rs 𝔩 := Submodule.subset_span ⟨A, h, rfl⟩
theorem blockDiagonal_mem_anti_iff {τ : Fin j → Pt g} (h : ∀ i, τ i ∈ siegel g) (Y : Fin j → Mat g ℝ) :
    φ ℝ Y ∈ anti (bl τ) ↔ ∀ i, Y i ∈ anti (τ i) := by
  show cx (bl τ) * φ ℝ Y + φ ℝ Y * cx (bl τ) = 0 ↔ _
  rw [cx_blockDiagonal h, ← map_mul, ← map_mul, ← map_add, map_eq_zero_iff _ (bd_inj _), funext_iff]; rfl

end SiegelEffective.U.FibrePowerBlockStatement

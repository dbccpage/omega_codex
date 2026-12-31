import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Semisimple.BrauerNesbitt
open scoped Matrix Classical
open DworkFamily.St
noncomputable section
namespace RegularReciprocity
open St
namespace DirectSumDecomposition₂
variable {p n : ℕ} [Fact p.Prime]

lemma rep_mul' {k : Fld} {ρ : Rep p n} (h : IsRep k ρ) {a b : AbsGaloisRat} (ha : a ∈ Gal k) (hb : b ∈ Gal k) :
    ρ (a * b) = ρ a * ρ b := h.1 a ha b hb

lemma sum_dim {I : Type} [Fintype I] {d : I → ℕ} (e : (Fin n → Ql p) ≃ₗ[Ql p] ∀ i, Fin (d i) → Ql p) :
    n = ∑ i, d i := by
  have := e.finrank_eq
  simpa [Module.finrank_fin_fun, Module.finrank_pi_fintype] using this

section sum
variable {k : Fld} {ρ : Rep p n} {I : Type} [Fintype I] {d : I → ℕ} {σ : ∀ i, Rep p (d i)}
  (e : (Fin n → Ql p) ≃ₗ[Ql p] ∀ i, Fin (d i) → Ql p)
  (he : ∀ g ∈ Gal k, ∀ v i, e ((ρ g).val *ᵥ v) i = (σ i g).val *ᵥ e v i)
include he

omit [Fintype I] in
lemma sv {g : AbsGaloisRat} (hg : g ∈ Gal k) (i : I) (w : Fin (d i) → Ql p) :
    (σ i g).val *ᵥ w = e ((ρ g).val *ᵥ e.symm (Pi.single i w)) i := by
  rw [he g hg, LinearEquiv.apply_symm_apply, Pi.single_eq_same]

omit [Fintype I] in
lemma sum_rep (hρ : IsRep k ρ) (i : I) : IsRep k (σ i) := by
  refine ⟨fun a ha b hb => ?_, ?_⟩
  · ext1
    refine Matrix.toLin'.injective (LinearMap.ext fun w => ?_)
    simp only [Matrix.toLin'_apply, Units.val_mul, ← Matrix.mulVec_mulVec]
    obtain ⟨v, rfl⟩ : ∃ v, e v i = w := ⟨e.symm (Pi.single i w), by rw [LinearEquiv.apply_symm_apply, Pi.single_eq_same]⟩
    rw [← he b hb, ← he a ha, ← he _ (mul_mem ha hb), rep_mul' hρ ha hb, Units.val_mul, Matrix.mulVec_mulVec]
  · refine continuousOn_pi.2 fun x => continuousOn_pi.2 fun y => ?_
    let f : (Fin n → Ql p) →ₗ[Ql p] Ql p := (LinearMap.proj x).comp ((LinearMap.proj i).comp e.toLinearMap)
    have hf : Continuous f := LinearMap.continuous_on_pi f
    have hm : Continuous fun M : Matrix (Fin n) (Fin n) (Ql p) => M *ᵥ e.symm (Pi.single i (Pi.single y 1)) :=
      continuous_id.matrix_mulVec continuous_const
    refine ((hf.comp hm).comp_continuousOn hρ.2).congr fun g hg => ?_
    have := congrFun (sv e he hg i (Pi.single y 1)) x
    simp only [Function.comp_apply, f, LinearMap.coe_comp, LinearEquiv.coe_coe, LinearMap.coe_proj,
      Function.eval] at this ⊢
    rw [← this]
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]


lemma sum_card (hn : 0 < n) (irr : Irr k ρ) (hd : ∀ i, 0 < d i) : Fintype.card I = 1 := by
  have hne : Nonempty I := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := sum_dim e
    simp at this
    omega
  refine le_antisymm (Fintype.card_le_one_iff.2 fun i j => ?_) Fintype.card_pos
  by_contra hij
  let U : Submodule (Ql p) (Fin n → Ql p) := LinearMap.ker ((LinearMap.proj i).comp e.toLinearMap)
  have st : Stab k ρ U := fun g hg v hv => by
    simp only [U, LinearMap.mem_ker, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearMap.coe_proj, Function.eval] at hv ⊢
    rw [he g hg, hv, Matrix.mulVec_zero]
  have nz : ∀ l, ∃ w : Fin (d l) → Ql p, w ≠ 0 := fun l =>
    ⟨Pi.single ⟨0, hd l⟩ 1, fun h0 => by simpa using congrFun h0 ⟨0, hd l⟩⟩
  obtain ⟨w, hw⟩ := nz i
  obtain ⟨w', hw'⟩ := nz j
  rcases irr U st with h | h
  · have hm : e.symm (Pi.single j w') ∈ U := by
      simp only [U, LinearMap.mem_ker, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
        LinearMap.coe_proj, Function.eval, LinearEquiv.apply_symm_apply]
      exact Pi.single_eq_of_ne hij _
    rw [h, Submodule.mem_bot] at hm
    have := congrFun (congrArg e hm) j
    simp only [LinearEquiv.apply_symm_apply, Pi.single_eq_same, map_zero, Pi.zero_apply] at this
    exact hw' this
  · have hm : e.symm (Pi.single i w) ∈ U := h ▸ Submodule.mem_top
    simp only [U, LinearMap.mem_ker, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearMap.coe_proj, Function.eval, LinearEquiv.apply_symm_apply, Pi.single_eq_same] at hm
    exact hw hm

omit he in
lemma det_bd {I : Type} [Fintype I] {d : I → ℕ} {R : Type} [CommRing R]
    (M : ∀ i, Matrix (Fin (d i)) (Fin (d i)) R) : (Matrix.blockDiagonal' M).det = ∏ i, (M i).det := by
  let ef := Fintype.equivFin I
  let b : (Σ i, Fin (d i)) → Fin (Fintype.card I) := fun s => ef s.1
  have hb : (Matrix.blockDiagonal' M).BlockTriangular b := by
    rintro ⟨i, x⟩ ⟨j, y⟩ h
    exact Matrix.blockDiagonal'_apply_ne M x y fun h' => (ne_of_lt h) (by simp [b, h'])
  rw [hb.det_fintype, ← ef.prod_comp]
  refine Finset.prod_congr rfl fun i _ => ?_
  let he : {a : Σ j, Fin (d j) // b a = ef i} ≃ Fin (d i) :=
    (Equiv.subtypeEquivRight fun a => by simp [b]).trans (Equiv.sigmaSubtype i)
  rw [← Matrix.det_reindex_self he]
  congr 1
  ext x y
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.toSquareBlock_def, Matrix.of_apply]
  show Matrix.blockDiagonal' M ⟨i, x⟩ ⟨i, y⟩ = _
  exact Matrix.blockDiagonal'_apply_eq M i x y

omit he in
lemma matrix_ext_mulVec₂ {a b : ℕ} {A B : Matrix (Fin a) (Fin b) (Ql p)} (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B :=
  Matrix.toLin'.injective (LinearMap.ext h)

omit he [Fintype I] in
lemma toMatrix_proj_comp_mulVec (i : I) (v : Fin n → Ql p) :
    LinearMap.toMatrix' ((LinearMap.proj i).comp e.toLinearMap) *ᵥ v = e v i := by
  rw [LinearMap.toMatrix'_mulVec]; rfl

omit he [Fintype I] in
lemma im_mv (i : I) (w : Fin (d i) → Ql p) :
    LinearMap.toMatrix' (e.symm.toLinearMap.comp (LinearMap.single (Ql p) (fun i => Fin (d i) → Ql p) i)) *ᵥ w =
      e.symm (Pi.single i w) := by
  rw [LinearMap.toMatrix'_mulVec]; rfl

lemma trace_eq_sum_summands {g : AbsGaloisRat} (hg : g ∈ Gal k) : trc ρ g = ∑ i, trc (σ i) g := by
  set Rm := fun i => LinearMap.toMatrix' ((LinearMap.proj i).comp e.toLinearMap)
  set Im := fun i => LinearMap.toMatrix' (e.symm.toLinearMap.comp (LinearMap.single (Ql p) (fun i => Fin (d i) → Ql p) i))
  have h1 : ∑ i, Im i * Rm i = 1 := matrix_ext_mulVec₂ fun v => by
    have hs := map_sum (Matrix.mulVec.addMonoidHomLeft v) (fun x => Im x * Rm x) Finset.univ
    simp only [Matrix.mulVec.addMonoidHomLeft, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at hs
    rw [hs, Matrix.one_mulVec]
    simp only [← Matrix.mulVec_mulVec, Rm, Im, toMatrix_proj_comp_mulVec, im_mv, ← map_sum, Finset.univ_sum_single,
      LinearEquiv.symm_apply_apply]
  have h2 : ∀ i, Rm i * Im i = 1 := fun i => matrix_ext_mulVec₂ fun w => by
    simp only [← Matrix.mulVec_mulVec, Rm, Im, toMatrix_proj_comp_mulVec, im_mv, LinearEquiv.apply_symm_apply, Pi.single_eq_same,
      Matrix.one_mulVec]
  have h3 : ∀ i, Rm i * (ρ g).val * Im i = (σ i g).val := fun i => matrix_ext_mulVec₂ fun w => by
    simp only [← Matrix.mulVec_mulVec, Rm, Im, toMatrix_proj_comp_mulVec, im_mv, he g hg, LinearEquiv.apply_symm_apply,
      Pi.single_eq_same]
  simp only [trc]
  rw [← Matrix.mul_one (ρ g).val, ← h1, Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← h3, ← Matrix.mul_assoc, Matrix.trace_mul_cycle, Matrix.mul_assoc]

lemma trace_eq_sum_and_charpoly_eq_prod {g : AbsGaloisRat} (hg : g ∈ Gal k) :
    trc ρ g = ∑ i, trc (σ i) g ∧ (ρ g).val.charpoly = ∏ i, (σ i g).val.charpoly := by
  refine ⟨trace_eq_sum_summands e he hg, ?_⟩
  set Rm := fun i => LinearMap.toMatrix' ((LinearMap.proj i).comp e.toLinearMap)
  set Im := fun i => LinearMap.toMatrix' (e.symm.toLinearMap.comp (LinearMap.single (Ql p) (fun i => Fin (d i) → Ql p) i))
  have h1 : ∑ i, Im i * Rm i = 1 := matrix_ext_mulVec₂ fun v => by
    have hs := map_sum (Matrix.mulVec.addMonoidHomLeft v) (fun x => Im x * Rm x) Finset.univ
    simp only [Matrix.mulVec.addMonoidHomLeft, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at hs
    rw [hs, Matrix.one_mulVec]
    simp only [← Matrix.mulVec_mulVec, Rm, Im, toMatrix_proj_comp_mulVec, im_mv, ← map_sum, Finset.univ_sum_single,
      LinearEquiv.symm_apply_apply]
  have h2a : ∀ i, Rm i * Im i = 1 := fun i => matrix_ext_mulVec₂ fun w => by
    simp only [← Matrix.mulVec_mulVec, Rm, Im, toMatrix_proj_comp_mulVec, im_mv, LinearEquiv.apply_symm_apply, Pi.single_eq_same,
      Matrix.one_mulVec]
  have h2b : ∀ i j, i ≠ j → Rm i * Im j = 0 := fun i j h => matrix_ext_mulVec₂ fun w => by
    simp only [← Matrix.mulVec_mulVec, Rm, Im, toMatrix_proj_comp_mulVec, im_mv, LinearEquiv.apply_symm_apply,
      Pi.single_eq_of_ne h, Matrix.zero_mulVec]
  have h3 : ∀ j, (ρ g).val * Im j = Im j * (σ j g).val := fun j => matrix_ext_mulVec₂ fun w => by
    refine e.injective (funext fun i => ?_)
    simp only [← Matrix.mulVec_mulVec, Im, im_mv, he g hg, LinearEquiv.apply_symm_apply]
    by_cases h : i = j
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]
  let S := Σ i, Fin (d i)
  have cS : Fintype.card (Fin n) = Fintype.card S := by
    rw [Fintype.card_fin, Fintype.card_sigma]; simp only [Fintype.card_fin]; exact sum_dim e
  let f : Fin n ≃ S := Fintype.equivOfCardEq cS
  let Q : Matrix S (Fin n) (Ql p) := fun s a => Rm s.1 s.2 a
  let P : Matrix (Fin n) S (Ql p) := fun a s => Im s.1 a s.2
  have PQ : P * Q = 1 := by
    rw [← h1]; ext a b
    simp only [Matrix.mul_apply, Matrix.sum_apply, P, Q]
    exact Fintype.sum_sigma _
  have QPB : Q * (ρ g).val * P = Matrix.blockDiagonal' fun i => (σ i g).val := by
    ext ⟨i, x⟩ ⟨j, y⟩
    have e1 : (Q * (ρ g).val * P) ⟨i, x⟩ ⟨j, y⟩ = (Rm i * (ρ g).val * Im j) x y := rfl
    rw [e1, Matrix.mul_assoc, h3, ← Matrix.mul_assoc]
    by_cases h : i = j
    · subst h; rw [h2a, Matrix.one_mul, Matrix.blockDiagonal'_apply_eq]
    · rw [h2b _ _ h, Matrix.zero_mul, Matrix.blockDiagonal'_apply_ne _ _ _ h]; rfl
  have cB : (Matrix.blockDiagonal' fun i => (σ i g).val).charpoly = ∏ i, (σ i g).val.charpoly := by
    unfold Matrix.charpoly
    rw [← det_bd]
    congr 1
    ext ⟨i, x⟩ ⟨j, y⟩
    by_cases h : i = j
    · subst h
      simp only [Matrix.charmatrix_apply, Matrix.blockDiagonal'_apply_eq, Matrix.diagonal_apply,
        Sigma.mk.inj_iff, heq_eq_eq, true_and]
    · simp only [Matrix.charmatrix_apply, Matrix.blockDiagonal'_apply_ne _ _ _ h, Matrix.diagonal_apply,
        Sigma.mk.inj_iff, h, false_and, if_false, map_zero, sub_zero]
  rw [← cB, ← QPB, ← Matrix.charpoly_reindex f]
  have e2 : Q * (ρ g).val * P = (Q.submatrix id f.symm * Matrix.reindex f f (ρ g).val) * P.submatrix f.symm id := by
    rw [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]
  have e3 : P.submatrix f.symm id * Q.submatrix id f.symm = 1 := by
    rw [← Matrix.submatrix_mul P Q _ id _ Function.bijective_id, PQ, Matrix.submatrix_one_equiv]
  rw [e2, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, e3, Matrix.one_mul]

lemma semisimple_of_summands (hss : ∀ i, IsSemisimpleOver k (σ i)) : IsSemisimpleOver k ρ := sum_ss' e he hss

end sum

theorem bn5 (k : Fld) (ρ : Rep p n) (hρ : IsRep k ρ) (I : Type) [Fintype I] (d : I → ℕ)
    (σ : ∀ i, Rep p (d i)) (hs : IsSum (Gal k) ρ σ) :
    (∀ i, IsRep k (σ i)) ∧ n = ∑ i, d i ∧ (∀ g ∈ Gal k, trc ρ g = ∑ i, trc (σ i) g ∧
      (ρ g).val.charpoly = ∏ i, (σ i g).val.charpoly) ∧ ((∀ i, IsSemisimpleOver k (σ i)) → IsSemisimpleOver k ρ) ∧
    (0 < n → Irr k ρ → (∀ i, 0 < d i) → Fintype.card I = 1) := by
  obtain ⟨e, he⟩ := hs
  exact ⟨sum_rep e he hρ, sum_dim e, fun g hg => trace_eq_sum_and_charpoly_eq_prod e he hg, semisimple_of_summands e he, sum_card e he⟩
end DirectSumDecomposition₂
end RegularReciprocity

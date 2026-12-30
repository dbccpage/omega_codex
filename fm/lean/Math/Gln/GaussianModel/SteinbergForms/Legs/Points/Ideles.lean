import Gln.GaussianModel.SteinbergForms.Legs.Points.Defs
import Gln.GaussianModel.SteinbergForms.Legs.Points.FlowClasses
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.LocalNorms

noncomputable section
namespace SteinbergForms.CM
open NumberField GaussianFoundations Abelian Filter Topology Matrix
open GaussianFoundations.Ideles (Idele Adele inorm realIdele arch ev)
open Maass.Legs.ReciprocityClassField.ClassField (both ext_both)

variable [Datum] (x : CM.Special)

theorem val_fullIdele (u : FullAdeleRingˣ) : (Away.idele u).1 = Away.adele u.1 := by simp [Away.val_idele, FullAdeleRing.idem]

theorem det_eq {g : (Full D)ˣ} {u : Idele F} (h : reducedNorm₂ g.1 = Away.proj ∅ u.1) : CM.det g = u :=
  congrArg QuotientGroup.mk (Units.ext (by simp [val_fullIdele, h]))

@[fun_prop] theorem continuous_det : Continuous CM.det := QuotientGroup.continuous_mk.comp (Away.continuous_idele.comp continuous_unitNrd)

theorem isHomeomorph_fullIdele : IsHomeomorph (Away.idele : FullAdeleRingˣ → _) := isHomeomorph_iff_exists_inverse.2
  ⟨Away.continuous_idele, Units.map (Away.proj ∅).toMonoidHom, fun _ => Units.ext (by simp [val_fullIdele]), fun _ => Units.ext (by simp [val_fullIdele]),
    Units.continuous_map Away.continuous_proj⟩

theorem det_surjective : Function.Surjective CM.det := QuotientGroup.mk_surjective.comp (isHomeomorph_fullIdele.surjective.comp unitNrd_surjective)
theorem isOpenMap_det : IsOpenMap CM.det := QuotientGroup.isOpenMap_coe.comp (isHomeomorph_fullIdele.isOpenMap.comp isOpenMap_unitNrd)
theorem pos_det (g) : Ideles.pos (CM.det g) = -Real.log (modulus g) := Ideles.pos_mk _

theorem det_dilate (t) : CM.det (dilate t) = Ideles.real F (-t) := det_eq <| by
  have (k : ℕ) (s) : realIdele F (k * s) = realIdele F s ^ k := by induction k <;> simp [add_mul, Ideles.realIdele_add, pow_succ, *]
  rw [← mul_div_cancel₀ (-t) (Nat.cast_ne_zero.2 n_ne_zero), this]; simp [dilate]

@[simp] theorem det_unitOf (δ) : CM.det (Alg.unitOf FullAdeleRing δ) = 1 :=
  (det_eq (u := Ideles.diag (Units.map baseReducedNorm δ)) (by simp)).trans ((QuotientGroup.eq_one_iff _).2 ⟨_, rfl⟩)

@[simp] theorem algebraicMatrixRep_algebraMap (a) : algebraicMatrixRep (algebraMap F D a) = algebraMap Qbar _ (baseFieldEmbedding₂ a) := by
  ext i j; by_cases h : i = j <;> simp [algebraicMatrixRep, baseFieldEmbedding₂, algebraMap_matrix_apply, h]

section
variable {K : Type} [Field K] [NumberField K] [Algebra F K] (f : K →ₐ[F] D)

theorem exists_diagonal {e : Fin n → K →+* Qbar} (i : Function.Injective e) (h : ∀ j, (e j).comp (algebraMap F K) = baseFieldEmbedding₂) :
    ∃ B : GL (Fin n) Qbar, ∀ x, (∀ j, B.1 j ᵥ* algebraicMatrixRep (f x) = e j x • B.1 j) ∧ B.1 * algebraicMatrixRep (f x) * B⁻¹.1 = diagonal (e · x) := by
  obtain ⟨b⟩ : Nonempty (PowerBasis F K) := ⟨Field.powerBasisOfFiniteOfSeparable F K⟩
  have c := charpoly_eq_map_reducedCharpoly_base algebraicMatrixRep baseFieldEmbedding₂ algebraicMatrixRep_algebraMap (f b.gen)
  have u (p) := Polynomial.map_aeval_eq_aeval_map (φ := baseFieldEmbedding₂) (ψ := algebraicMatrixRep.comp f.toRingHom) (by ext1; simp) p b.gen
  have v (j p) := Polynomial.map_aeval_eq_aeval_map (φ := baseFieldEmbedding₂) (ψ := e j) (h j).symm p b.gen
  have z : (baseReducedCharpoly (f b.gen)).aeval b.gen = 0 := (algebraicMatrixRep.comp f.toRingHom).injective (by rw [u, ← c, map_zero]; exact aeval_self_charpoly _)
  have (j : Fin n) : ∃ r ≠ 0, r ᵥ* algebraicMatrixRep (f b.gen) = e j b.gen • r := by
    obtain ⟨r, o, q⟩ := exists_vecMul_eq_zero_iff.2 <| (eval_charpoly (algebraicMatrixRep (f b.gen)) (e j b.gen)).symm.trans <| by
      rw [c, ← Polynomial.coe_aeval_eq_eval, ← v, z, map_zero]
    rw [vecMul_sub, sub_eq_zero] at q
    exact ⟨r, o, q.symm.trans (by ext; simp [mul_comm])⟩
  choose r o q using this
  have all (j x) : r j ᵥ* algebraicMatrixRep (f x) = e j x • r j := by
    induction (b.adjoin_gen_eq_top.ge trivial : x ∈ _) using Algebra.adjoin_induction with
    | mem _ m => exact m ▸ q j
    | algebraMap a => rw [f.commutes, algebraicMatrixRep_algebraMap, ← h j, Algebra.algebraMap_eq_smul_one, vecMul_smul, vecMul_one]; rfl
    | add _ _ _ _ a b => simp [vecMul_add, add_smul, a, b]
    | mul _ _ _ _ a b => simp [← vecMul_vecMul, smul_vecMul, mul_smul, a, b]
  obtain ⟨B, rfl⟩ : ∃ B : GL (Fin n) Qbar, B.1 = r := (linearIndependent_rows_iff_isUnit (A := of r)).1 <|
    Module.End.eigenvectors_linearIndependent' (vecMulLinear (algebraicMatrixRep (f b.gen))) (e · b.gen) (fun j k s => i <| RingHom.ext fun x => by
      obtain ⟨p, rfl⟩ := b.exists_eq_aeval' x
      simp only [v, show e j b.gen = e k b.gen from s]) r fun j => ⟨Module.End.mem_eigenspace_iff.2 (q j), o j⟩
  exact ⟨B, fun x => ⟨(all · x), B.mul_inv_eq_iff_eq_mul.2 (Matrix.ext fun j k => by rw [diagonal_mul]; exact congrFun (all j x) k)⟩⟩

theorem reducedNorm_eq_norm_of_finrank_eq (h : Module.finrank F K = n) (a) : baseReducedNorm (f a) = Algebra.norm F a := by
  let := baseFieldEmbedding₂.toAlgebra
  let e := (Fintype.equivFinOfCardEq ((AlgHom.card F K Qbar).trans h)).symm
  obtain ⟨B, q⟩ := exists_diagonal f (AlgHom.coe_ringHom_injective.comp e.injective) fun j => (e j).comp_algebraMap
  apply baseFieldEmbedding₂.injective
  rw [← det_eq_map_reducedNorm algebraicMatrixRep baseFieldEmbedding₂ algebraicMatrixRep_algebraMap, ← det_units_conj B, (q a).2, det_diagonal]
  exact (e.prod_comp (· a)).trans (Algebra.norm_eq_prod_embeddings F Qbar a).symm

theorem reducedNorm_of_pair (a b) : reducedNorm₂ (ofBoth a b) = Away.proj ∅ (both F (baseReducedNorm a, baseReducedNorm b)) := Scal.ext_real (B := D) (fun w => by
  rw [← Split.det_mat, show (realSplit D ∅ w).mat (ofBoth a b) = (realSplit D ∅ w).mat (Alg.of _ a) from congrFun (realMat_ofBoth a b) w, Split.det_mat]
  simp [val_realSplit]) fun v h => by rw [← Addr.reducedNorm_finiteComponent, fin_ofBoth]; simp

theorem reducedNorm_adele_eq_adeleNorm (h : Module.finrank F K = n) : ∀ z, reducedNorm₂ (adele f.toRingHom z) = Away.proj ∅ (SteinbergRankThree.adeleNorm (algebraMap F K) z) :=
  ext_both fun a b => by simp [adele_both, reducedNorm_of_pair, SteinbergRankThree.adeleNorm_both, reducedNorm_eq_norm_of_finrank_eq f h]

end

namespace Special

theorem emb_comp : x.emb.comp (algebraMap F x.K) = baseFieldEmbedding₂ := RingHom.ext fun a =>
  smul_left_injective Qbar ((linearIndependent_rows_iff_isUnit.2 x.frame.isUnit).ne_zero 0) <| (x.eigen _).symm.trans <| by
    rw [x.incl.commutes, algebraicMatrixRep_algebraMap, Algebra.algebraMap_eq_smul_one, vecMul_smul, vecMul_one]; rfl

@[fun_prop] theorem continuous_idele : Continuous x.idele := Units.continuous_map (continuous_adele _)

theorem det_idele (u) : CM.det (x.idele u) = SteinbergRankThree.classNorm (algebraMap F x.K) u := by
  rw [SteinbergRankThree.classNorm_mk]
  exact det_eq (by rw [val_idele, reducedNorm_adele_eq_adeleNorm x.incl x.finrank_eq, SteinbergRankThree.val_ideleNorm])

@[simp] theorem modulus_idele (u) : modulus (x.idele u) = inorm u := by
  rw [Ideles.inorm_eq_exp, ← SteinbergRankThree.pos_classNorm (algebraMap F x.K), ← det_idele, pos_det, neg_neg, Real.exp_log (modulus_pos _)]

theorem idele_diag (a) : x.idele (Ideles.diag a) = Alg.unitOf FullAdeleRing (Units.map x.incl a) := Units.ext (by simp [val_idele])

theorem idele_real (t) : x.idele (realIdele x.K t) = dilate (-t) := by
  have b (K : Type) [Field K] [NumberField K] (q : ℚ) : Ideles.withArch (algebraMap ℝ _ q) 1 = both K (q, 1) := Adele.ext (by ext <;> simp) (by simp)
  have c (K : Type) [Field K] [NumberField K] (t) : (realIdele K t).1 = Ideles.withArch (algebraMap ℝ _ (Real.exp (-t / Module.finrank ℚ K))) 1 := rfl
  have (r : ℝ) : adele x.incl.toRingHom (Ideles.withArch (algebraMap ℝ _ r) 1) = algebraMap FullAdeleRing _ (Away.proj ∅ (Ideles.withArch (algebraMap ℝ _ r) 1)) :=
    Rat.denseRange_cast.induction_on r (isClosed_eq (by fun_prop) (by fun_prop)) fun q => by rw [b, b, adele_both, algebraMap_both]; simp
  refine Units.ext ?_
  rw [val_idele, c, this, ← Module.finrank_mul_finrank ℚ F x.K, x.finrank_eq, Nat.cast_mul, div_mul_eq_div_div_swap, neg_div, ← c, dilate, neg_neg]; rfl

theorem idele_mem_fits (s u) : std.idele u ∈ fits s := .inr fun w i j h =>
  ext_both (K := M) (f := fun z => realMat (adele (ofM (B := D)).toRingHom z) w i j) (g := fun _ => 0) (fun a b => by simp [adele_both, mats_ofM, h])
    (Continuous.matrix_elem (by fun_prop) i j) continuous_const u.1

theorem realMat_idele {u : Idele x.K} (h : arch u.1 = 1) : realMat (x.idele u).1 = 1 := by
  simpa [val_idele] using realMat_adele_congr x.incl (h.trans (map_one arch).symm)

theorem fin_idele {u : Idele x.K} {v} (k) (h : ∀ w, SteinbergRankThree.primeUnder (algebraMap F x.K) w = v → ev w u.1 = 1) : Addr.fin v k (x.idele u).1 = 1 := by
  simpa [val_idele] using fin_adele_congr x.incl k (z := 1) (y := u.1) (by simpa using h)

theorem eventually_integral : ∀ᶠ v : Ideles.Place F in cofinite, ∀ h z, (∀ w, SteinbergRankThree.primeUnder (algebraMap F x.K) w = v → ‖ev w z‖ ≤ 1) →
    ‖Alg.coords (Addr.fin v h (adele x.incl.toRingHom z))‖ ≤ 1 := by
  obtain ⟨N, o, b⟩ := exists_smul_adele x.incl
  filter_upwards [Ideles.eventually_norm_nat F o] with v u h z i
  let S := (SteinbergRankThree.finite_primeUnder (algebraMap F x.K) v).toFinset
  have := Addr.mem_multiples_iff_fin.1 (b ((1 - Away.idem S) * z) fun w => by
    by_cases m : w ∈ S
    · simpa [Away.ev_idem_of_mem m] using i w (by simpa [S] using m)
    · simp [Away.ev_idem m]) v h
  rwa [map_nsmul, map_nsmul, ← Nat.cast_smul_eq_nsmul (v.adicCompletion F), norm_smul, u, one_mul, Nat.cast_one, norm_one,
    fin_adele_congr x.incl h (z := z) fun w e => by simp [Away.ev_idem_of_mem (show w ∈ S by simpa [S])]] at this

theorem exists_frame {K : Type} [Field K] [NumberField K] [Algebra F K] (h : Module.finrank F K = n) (f : K →ₐ[F] D) {i : K →+* Qbar}
    (e : i.comp (algebraMap F K) = baseFieldEmbedding₂) : ∃ B : GL (Fin n) Qbar, ∀ x, Matrix.vecMul (B.1 0) (algebraicMatrixRep (f x)) = i x • B.1 0 ∧ (B.1 * algebraicMatrixRep (f x) * B⁻¹.1).IsDiag := by
  let := baseFieldEmbedding₂.toAlgebra
  let τ := (Fintype.equivFinOfCardEq ((AlgHom.card F K Qbar).trans h)).symm
  let σ := τ.setValue 0 ⟨i, DFunLike.congr_fun e⟩
  obtain ⟨B, q⟩ := exists_diagonal f (AlgHom.coe_ringHom_injective.comp σ.injective) fun j => (σ j).comp_algebraMap
  exact ⟨B, fun a => ⟨by simpa [σ] using (q a).1 0, (q a).2 ▸ isDiag_diagonal _⟩⟩

end Special

end SteinbergForms.CM

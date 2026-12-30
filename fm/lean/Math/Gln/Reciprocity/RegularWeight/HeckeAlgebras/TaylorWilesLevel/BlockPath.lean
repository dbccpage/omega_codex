import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
import Gln.Reciprocity.RegularWeight.Algebra.Patching.Ultrapatching
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.AbstractAutomorphicData
section

open scoped Matrix
open AutomorphyLiftingStatement LocalLiftingRing Polynomial

noncomputable section
namespace FramedDeformation
namespace OfDataA
variable {l : ℕ} [Fact l.Prime] {m : ℕ} {E : Cf l}

def PS (E : Cf l) : Subring (Polynomial (Ql l)) := Polynomial.liftsRing (OE E).subtype

theorem mem_integralPolynomials_iff {p : Polynomial (Ql l)} : p ∈ PS E ↔ ∀ k, p.coeff k ∈ OE E := by
  show p ∈ Polynomial.liftsRing _ ↔ _
  rw [← Polynomial.lifts_iff_liftsRing, Polynomial.lifts_iff_coeff_lifts]
  exact forall_congr' fun k => ⟨fun ⟨y, hy⟩ => hy ▸ y.2, fun h => ⟨⟨_, h⟩, rfl⟩⟩

def IsIntegralPolynomialMatrix (E : Cf l) (M : Matrix (Fin m) (Fin m) (Polynomial (Ql l))) : Prop := ∀ i j, M i j ∈ PS E

theorem IsIntegralPolynomialMatrix.mul {M N : Matrix (Fin m) (Fin m) (Polynomial (Ql l))} (h1 : IsIntegralPolynomialMatrix E M) (h2 : IsIntegralPolynomialMatrix E N) :
    IsIntegralPolynomialMatrix E (M * N) := fun i j => by
  rw [Matrix.mul_apply]; exact Subring.sum_mem _ fun k _ => Subring.mul_mem _ (h1 i k) (h2 k j)

theorem IsIntegralPolynomialMatrix.add {M N : Matrix (Fin m) (Fin m) (Polynomial (Ql l))} (h1 : IsIntegralPolynomialMatrix E M) (h2 : IsIntegralPolynomialMatrix E N) :
    IsIntegralPolynomialMatrix E (M + N) := fun i j => Subring.add_mem _ (h1 i j) (h2 i j)

theorem IsIntegralPolynomialMatrix.one : IsIntegralPolynomialMatrix E (1 : Matrix (Fin m) (Fin m) (Polynomial (Ql l))) := fun i j => by
  rw [Matrix.one_apply]; split_ifs
  · exact Subring.one_mem _
  · exact Subring.zero_mem _

theorem IsIntegralPolynomialMatrix.integral_matrix_map_C {M : Matrix (Fin m) (Fin m) (Ql l)} (h : ∀ i j, M i j ∈ OE E) : IsIntegralPolynomialMatrix E (M.map C) :=
  fun i j => mem_integralPolynomials_iff.2 fun k => by
    simp only [Matrix.map_apply, Polynomial.coeff_C]; split_ifs
    · exact h i j
    · exact Subring.zero_mem _

theorem IsIntegralPolynomialMatrix.X_smul {M : Matrix (Fin m) (Fin m) (Polynomial (Ql l))} (h : IsIntegralPolynomialMatrix E M) :
    IsIntegralPolynomialMatrix E ((X : Polynomial (Ql l)) • M) := fun i j => by
  rw [Matrix.smul_apply, smul_eq_mul]
  exact Subring.mul_mem _ (mem_integralPolynomials_iff.2 fun k => by
    rw [Polynomial.coeff_X]; split_ifs
    · exact Subring.one_mem _
    · exact Subring.zero_mem _) (h i j)

def lift (M : Matrix (Fin m) (Fin m) (Polynomial (Ql l))) (h : IsIntegralPolynomialMatrix E M) : Matrix (Fin m) (Fin m) (PS E) :=
  fun i j => ⟨M i j, h i j⟩

theorem det_mem {M : Matrix (Fin m) (Fin m) (Polynomial (Ql l))} (h : IsIntegralPolynomialMatrix E M) : M.det ∈ PS E := by
  have : M.det = (PS E).subtype (lift M h).det := by
    rw [RingHom.map_det]; rfl
  rw [this]; exact Subtype.property _

theorem IsIntegralPolynomialMatrix.adj {M : Matrix (Fin m) (Fin m) (Polynomial (Ql l))} (h : IsIntegralPolynomialMatrix E M) : IsIntegralPolynomialMatrix E M.adjugate := by
  have : M.adjugate = (PS E).subtype.mapMatrix (lift M h).adjugate := by
    rw [RingHom.map_adjugate]; rfl
  intro i j; rw [this]; exact Subtype.property _

end OfDataA
end FramedDeformation
end
end
section

open scoped Matrix
open AutomorphyLiftingStatement LocalLiftingRing Polynomial

noncomputable section
namespace FramedDeformation
namespace OfDataP
open OfDataA
variable {l : ℕ} [Fact l.Prime] {m : ℕ} {E : Cf l}

def tw (M : Matrix (Fin m) (Fin m) (Ql l)) : Matrix (Fin m) (Fin m) (Polynomial (Ql l)) :=
  1 + (X : Polynomial (Ql l)) • M.map C

theorem tw_ev (M : Matrix (Fin m) (Fin m) (Ql l)) (y : Ql l) :
    (tw M).map (eval y) = 1 + y • M := by
  ext i j; simp [tw, Matrix.one_apply]; split_ifs <;> simp <;> ring

theorem map_ev (y : Ql l) (M N : Matrix (Fin m) (Fin m) (Polynomial (Ql l))) :
    (M * N).map (eval y) = M.map (eval y) * N.map (eval y) :=
  Matrix.map_mul (f := evalRingHom y)

theorem matrix_map_C_mul (M N : Matrix (Fin m) (Fin m) (Ql l)) : (M * N).map C = M.map C * N.map C :=
  Matrix.map_mul (f := (C : Ql l →+* Polynomial (Ql l)))

theorem matrix_map_C_map_eval (M : Matrix (Fin m) (Fin m) (Ql l)) (y : Ql l) : (M.map C).map (eval y) = M := by
  ext i j; simp

theorem M_mem (x : Ql l) (hx : x ≠ 0) (hxE : x ∈ E) (hx1 : ‖x‖ ≤ 1) (A B B' : Matrix (Fin m) (Fin m) (Ql l))
    (hA : ∀ i j, A i j ∈ OE E) (hB : ∀ i j, B i j ∈ OE E) (hB' : ∀ i j, B' i j ∈ OE E)
    (hAB : ∀ i j, ‖A i j - B i j‖ ≤ ‖x‖ ^ 2) (i j : Fin m) : (x⁻¹ • ((A - B) * B')) i j ∈ OE E := by
  rw [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, mem_coefficientRing_iff]
  refine ⟨E.mul_mem (E.inv_mem hxE) (sum_mem fun k _ => E.mul_mem
    (E.sub_mem (mem_coefficientRing_iff.1 (hA i k)).1 (mem_coefficientRing_iff.1 (hB i k)).1) (mem_coefficientRing_iff.1 (hB' k j)).1), ?_⟩
  have hs : ‖∑ k, (A - B) i k * B' k j‖ ≤ ‖x‖ ^ 2 :=
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k _ => by
      rw [norm_mul, Matrix.sub_apply]
      exact (mul_le_mul (hAB i k) (mem_coefficientRing_iff.1 (hB' k j)).2 (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
  have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  rw [norm_mul, norm_inv]
  calc ‖x‖⁻¹ * ‖∑ k, (A - B) i k * B' k j‖ ≤ ‖x‖⁻¹ * ‖x‖ ^ 2 := by gcongr
    _ = ‖x‖ := by field_simp
    _ ≤ 1 := hx1

theorem map_eval_C_smul (a y : Ql l) (M : Matrix (Fin m) (Fin m) (Polynomial (Ql l))) :
    (C a • M).map (eval y) = a • M.map (eval y) := by
  ext i j; simp

theorem tw_x (x : Ql l) (hx : x ≠ 0) (A B B' : Matrix (Fin m) (Fin m) (Ql l)) (hBB : B * B' = 1) :
    1 + x • (x⁻¹ • ((A - B) * B')) = A * B' := by
  rw [smul_smul, mul_inv_cancel₀ hx, one_smul, Matrix.sub_mul, hBB]; abel

theorem path (x : Ql l) (hx : x ≠ 0) (hxE : x ∈ E) (hx1 : ‖x‖ ≤ 1) (e e₀ : ℕ) (he : e₀ ≤ e)
    (u₀ v₀ : Matrix (Fin m) (Fin m) (Polynomial (Ql l))) (huv : u₀ * v₀ = 1)
    (h0 : u₀.map (eval 0) = 1)
    (hc : ∀ i j k, (l : Ql l) ^ e₀ * (u₀ i j).coeff k ∈ OE E ∧ (l : Ql l) ^ e₀ * (v₀ i j).coeff k ∈ OE E)
    (A B B' : Matrix (Fin m) (Fin m) (Ql l)) (hA : ∀ i j, A i j ∈ OE E) (hB : ∀ i j, B i j ∈ OE E)
    (hB' : ∀ i j, B' i j ∈ OE E) (hBB : B * B' = 1) (hAB : ∀ i j, ‖A i j - B i j‖ ≤ ‖x‖ ^ 2) :
    ∃ (u w : Matrix (Fin m) (Fin m) (Polynomial (Ql l))) (d : Polynomial (Ql l)),
      ((∀ i j k, (u i j).coeff k ∈ OE E ∧ (w i j).coeff k ∈ OE E) ∧ (∀ k, d.coeff k ∈ OE E) ∧
      u * w = (C ((l : Ql l) ^ (2 * e)) * d) • (1 : Matrix (Fin m) (Fin m) (Polynomial (Ql l))) ∧
      w * u = (C ((l : Ql l) ^ (2 * e)) * d) • (1 : Matrix (Fin m) (Fin m) (Polynomial (Ql l))) ∧
      d.eval 0 = 1) ∧
      u.map (eval 0) = (l : Ql l) ^ e • (1 : Matrix (Fin m) (Fin m) (Ql l)) ∧
      u.map (eval x) = (l : Ql l) ^ e • (A * u₀.map (eval x) * B') := by
  have hB'B : B' * B = 1 := mul_eq_one_comm.1 hBB
  have hv₀ : v₀ * u₀ = 1 := mul_eq_one_comm.1 huv
  have hcc : C ((l : Ql l) ^ (2 * e)) = C ((l : Ql l) ^ e) * C ((l : Ql l) ^ e) := by
    rw [two_mul, pow_add, C_mul]
  have hBp : B'.map C * B.map C = 1 := by rw [← matrix_map_C_mul, hB'B, Matrix.map_one _ C.map_zero C.map_one]
  have hBp' : B.map C * B'.map C = 1 := by rw [← matrix_map_C_mul, hBB, Matrix.map_one _ C.map_zero C.map_one]
  have htw : IsIntegralPolynomialMatrix E (tw (x⁻¹ • ((A - B) * B'))) :=
    IsIntegralPolynomialMatrix.one.add (IsIntegralPolynomialMatrix.X_smul (IsIntegralPolynomialMatrix.integral_matrix_map_C (M_mem x hx hxE hx1 A B B' hA hB hB' hAB)))
  have hsc : ∀ N : Matrix (Fin m) (Fin m) (Polynomial (Ql l)),
      (∀ i j k, (l : Ql l) ^ e₀ * (N i j).coeff k ∈ OE E) → IsIntegralPolynomialMatrix E (C ((l : Ql l) ^ e) • N) :=
    fun N hN i j => mem_integralPolynomials_iff.2 fun k => by
      rw [Matrix.smul_apply, smul_eq_mul, coeff_C_mul, show e = (e - e₀) + e₀ by omega, pow_add, mul_assoc]
      exact Subring.mul_mem _ (Subring.pow_mem _ (natCast_mem _ l) _) (hN i j k)
  have hu : IsIntegralPolynomialMatrix E (tw (x⁻¹ • ((A - B) * B')) * B.map C * (C ((l : Ql l) ^ e) • u₀) * B'.map C) :=
    ((htw.mul (IsIntegralPolynomialMatrix.integral_matrix_map_C hB)).mul (hsc u₀ fun i j k => (hc i j k).1)).mul (IsIntegralPolynomialMatrix.integral_matrix_map_C hB')
  have hw : IsIntegralPolynomialMatrix E (B.map C * (C ((l : Ql l) ^ e) • v₀) * B'.map C * (tw (x⁻¹ • ((A - B) * B'))).adjugate) :=
    (((IsIntegralPolynomialMatrix.integral_matrix_map_C hB).mul (hsc v₀ fun i j k => (hc i j k).2)).mul (IsIntegralPolynomialMatrix.integral_matrix_map_C hB')).mul htw.adj
  refine ⟨_, _, (tw (x⁻¹ • ((A - B) * B'))).det,
    ⟨fun i j k => ⟨mem_integralPolynomials_iff.1 (hu i j) k, mem_integralPolynomials_iff.1 (hw i j) k⟩, mem_integralPolynomials_iff.1 (det_mem htw), ?_, ?_, ?_⟩, ?_, ?_⟩
  · simp only [Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [← Matrix.mul_assoc (B'.map C) (B.map C), hBp, Matrix.one_mul, ← Matrix.mul_assoc u₀ v₀, huv,
      Matrix.one_mul, ← Matrix.mul_assoc (B.map C) (B'.map C), hBp', Matrix.one_mul, Matrix.mul_adjugate, hcc,
      smul_smul]
  · simp only [Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [← Matrix.mul_assoc (tw _).adjugate, Matrix.adjugate_mul]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    rw [← Matrix.mul_assoc (B'.map C) (B.map C), hBp, Matrix.one_mul, ← Matrix.mul_assoc v₀ u₀, hv₀,
      Matrix.one_mul, hBp', hcc]
  · rw [← coe_evalRingHom, RingHom.map_det, RingHom.mapMatrix_apply, coe_evalRingHom, tw_ev, zero_smul,
      add_zero, Matrix.det_one]
  · rw [map_ev, map_ev, map_ev, tw_ev, matrix_map_C_map_eval, matrix_map_C_map_eval, map_eval_C_smul, h0, zero_smul, add_zero, Matrix.one_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hBB]
  · rw [map_ev, map_ev, map_ev, tw_ev, matrix_map_C_map_eval, matrix_map_C_map_eval, map_eval_C_smul, tw_x x hx A B B' hBB, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_assoc A B', hB'B, Matrix.mul_one]

end OfDataP
end FramedDeformation
end
end
section

open IsLocalRing

noncomputable section
namespace FramedDeformation.CochainComplexNakayama

section coord
variable {T A : Type} [CommRing T] [CommRing A] (s : A →+* T)
  {M : Type} [AddCommGroup M] [Module T M] {ι : Type} {𝔠 : Ideal A}
  (u : M ≃+ (ι →₀ A ⧸ 𝔠)) (hu : ∀ (a : A) v, u (s a • v) = a • u v)
include hu

theorem coord_mem {J : Ideal A} {v : M} (hv : v ∈ (J.map s) • (⊤ : Submodule T M)) (c : ι) :
    u v c ∈ J.map (Ideal.Quotient.mk 𝔠) := by
  have key : ∀ t ∈ J.map s, ∀ x : M, u (t • x) c ∈ J.map (Ideal.Quotient.mk 𝔠) := by
    intro t ht
    refine Submodule.span_induction (p := fun t _ => ∀ x : M, u (t • x) c ∈ J.map (Ideal.Quotient.mk 𝔠))
      ?_ ?_ ?_ ?_ ht
    · rintro _ ⟨a, ha, rfl⟩ x
      rw [hu, Finsupp.smul_apply, Algebra.smul_def, Ideal.Quotient.algebraMap_eq]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ha)
    · intro x; simp
    · intro t₁ t₂ _ _ h₁ h₂ x
      rw [add_smul, map_add, Finsupp.add_apply]
      exact Ideal.add_mem _ (h₁ x) (h₂ x)
    · intro t₁ t₂ _ h x
      rw [smul_eq_mul, mul_comm, mul_smul]
      exact h _
  refine Submodule.smul_induction_on hv (fun t ht x _ => key t ht x) (fun x y hx hy => ?_)
  rw [map_add, Finsupp.add_apply]
  exact Ideal.add_mem _ hx hy

theorem symm_smul (a : A) (g : ι →₀ A ⧸ 𝔠) : u.symm (a • g) = s a • u.symm g := by
  apply u.injective
  rw [hu, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]

theorem mem_of_coord {J : Ideal A} {v : M} (hv : ∀ c, u v c ∈ J.map (Ideal.Quotient.mk 𝔠)) :
    v ∈ (J.map s) • (⊤ : Submodule T M) := by
  have e : v = u.symm ((u v).sum fun c b => Finsupp.single c b) := by
    rw [Finsupp.sum_single, AddEquiv.symm_apply_apply]
  rw [e, map_finsuppSum]
  apply Submodule.finsuppSum_mem
  intro c _
  obtain ⟨a, ha, hb⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 (hv c)
  have h1 : Finsupp.single c (u v c) = a • Finsupp.single c (1 : A ⧸ 𝔠) := by
    rw [Finsupp.smul_single, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, mul_one, hb]
  rw [h1, symm_smul s u hu]
  exact Submodule.smul_mem_smul (Ideal.mem_map_of_mem _ ha) Submodule.mem_top

end coord

section loc
variable {T A : Type} [CommRing T] [CommRing A] [IsLocalRing A] (s : A →+* T)
  {M : Type} [AddCommGroup M] [Module T M] {ι : Type} {k : ℕ}
  (u : M ≃+ (ι →₀ A ⧸ maximalIdeal A ^ k)) (hu : ∀ (a : A) v, u (s a • v) = a • u v)
include hu

theorem div_mem {J : Ideal A} (hJ : maximalIdeal A ^ k ≤ J) {f : A} (hf : f ∉ J) {y : M}
    (hy : s f • y ∈ (J.map s) • (⊤ : Submodule T M)) :
    y ∈ ((maximalIdeal A).map s) • (⊤ : Submodule T M) := by
  refine mem_of_coord s u hu fun c => ?_
  have h1 := coord_mem s u hu hy c
  rw [hu, Finsupp.smul_apply] at h1
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (u y c)
  rw [← hb] at h1 ⊢
  rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul] at h1
  obtain ⟨x, hx, hx'⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 h1
  have h2 : f * b ∈ J := by
    have h3 := hJ (Ideal.Quotient.eq.1 hx')
    have e : f * b = x - (x - f * b) := by ring
    rw [e]
    exact J.sub_mem hx h3
  refine Ideal.mem_map_of_mem _ ?_
  by_contra hb'
  obtain ⟨w, rfl⟩ := IsLocalRing.notMem_maximalIdeal.1 hb'
  apply hf
  have e : f = f * w * ((w⁻¹ : Aˣ) : A) := by simp
  rw [e]
  exact J.mul_mem_right _ h2

end loc

section cx
variable {T : Type} [CommRing T] (C : DerivedPatching.Cx T)

theorem d_b {j : ℕ} (hj : 0 < j) {b : C.X j} (hb : b ∈ C.B j) : C.d j b = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  have hb' : b ∈ LinearMap.range (C.d j) := hb
  obtain ⟨a, rfl⟩ := LinearMap.mem_range.1 hb'
  exact C.sq j a

theorem differential_mem_ideal_smul_top (𝔟 : Ideal T) {j : ℕ} {v : C.X j} (hv : v ∈ 𝔟 • (⊤ : Submodule T (C.X j))) :
    C.d j v ∈ 𝔟 • (⊤ : Submodule T (C.X (j + 1))) := by
  refine Submodule.smul_induction_on hv (fun r hr n _ => ?_) (fun x y hx hy => ?_)
  · rw [map_smul]
    exact Submodule.smul_mem_smul hr Submodule.mem_top
  · rw [map_add]
    exact add_mem hx hy

theorem of_sub (𝔟 : Ideal T) (j : ℕ) (h : Subsingleton (C.H 𝔟 j)) (v : C.X j)
    (hv : C.d j v ∈ 𝔟 • (⊤ : Submodule T (C.X (j + 1)))) : v ∈ C.B j ⊔ 𝔟 • (⊤ : Submodule T (C.X j)) := by
  have h1 : (Submodule.Quotient.mk (⟨v, hv⟩ : C.Z 𝔟 j) : C.H 𝔟 j) = 0 := Subsingleton.elim _ _
  rw [Submodule.Quotient.mk_eq_zero] at h1
  exact h1

end cx

section nak
variable {T A : Type} [CommRing T] [CommRing A] [IsLocalRing A] (s : A →+* T) (C : DerivedPatching.Cx T) {k : ℕ}

abbrev IdealSmulTerm (J : Ideal A) (j : ℕ) : Submodule T (C.X j) := (J.map s) • ⊤

theorem idealSmulTerm_mono {J J' : Ideal A} (h : J ≤ J') (j : ℕ) : IdealSmulTerm s C J j ≤ IdealSmulTerm s C J' j :=
  Submodule.smul_mono_left (Ideal.map_mono h)

theorem fin_gen {J : Ideal A} {j : ℕ} {w : C.X j} (hw : w ∈ IdealSmulTerm s C J j) :
    ∃ S : Finset A, (↑S : Set A) ⊆ J ∧ w ∈ IdealSmulTerm s C (Ideal.span ↑S) j := by
  classical
  have key : ∀ t ∈ J.map s, ∃ S : Finset A, (↑S : Set A) ⊆ J ∧ t ∈ (Ideal.span (↑S : Set A)).map s := by
    intro t ht
    refine Submodule.span_induction
      (p := fun t _ => ∃ S : Finset A, (↑S : Set A) ⊆ J ∧ t ∈ (Ideal.span (↑S : Set A)).map s) ?_ ?_ ?_ ?_ ht
    · rintro _ ⟨a, ha, rfl⟩
      refine ⟨{a}, by simpa using ha, Ideal.mem_map_of_mem _ (Ideal.subset_span (by simp))⟩
    · exact ⟨∅, by simp, Submodule.zero_mem _⟩
    · rintro t₁ t₂ _ _ ⟨S₁, h₁, m₁⟩ ⟨S₂, h₂, m₂⟩
      refine ⟨S₁ ∪ S₂, by rw [Finset.coe_union]; exact Set.union_subset h₁ h₂, add_mem ?_ ?_⟩
      · exact Ideal.map_mono (Ideal.span_mono (by rw [Finset.coe_union]; exact Set.subset_union_left)) m₁
      · exact Ideal.map_mono (Ideal.span_mono (by rw [Finset.coe_union]; exact Set.subset_union_right)) m₂
    · rintro a t _ ⟨S, h, m⟩
      exact ⟨S, h, Ideal.mul_mem_left _ a m⟩
  refine Submodule.smul_induction_on hw (fun t ht x _ => ?_) (fun x y hx hy => ?_)
  · obtain ⟨S, h, m⟩ := key t ht
    exact ⟨S, h, Submodule.smul_mem_smul m Submodule.mem_top⟩
  · obtain ⟨S₁, h₁, m₁⟩ := hx
    obtain ⟨S₂, h₂, m₂⟩ := hy
    refine ⟨S₁ ∪ S₂, by rw [Finset.coe_union]; exact Set.union_subset h₁ h₂, add_mem ?_ ?_⟩
    · exact idealSmulTerm_mono s C (Ideal.span_mono (by rw [Finset.coe_union]; exact Set.subset_union_left)) j m₁
    · exact idealSmulTerm_mono s C (Ideal.span_mono (by rw [Finset.coe_union]; exact Set.subset_union_right)) j m₂

variable (hfree : NormFunctor.TermsFreeOverQuotient C s (maximalIdeal A ^ k))
  {j : ℕ} (hj : 0 < j) (hH : ∀ v : C.X j, C.d j v ∈ IdealSmulTerm s C (maximalIdeal A) (j + 1) →
    v ∈ C.B j ⊔ IdealSmulTerm s C (maximalIdeal A) j)
include hfree hj hH

theorem step {𝔞 J : Ideal A} (h𝔞 : maximalIdeal A ^ k ≤ 𝔞) (hJ : 𝔞 ≤ J) {f : A}
    (hf : ∀ m ∈ maximalIdeal A, m * f ∈ 𝔞)
    (hC : ∀ w ∈ IdealSmulTerm s C J j, C.d j w ∈ IdealSmulTerm s C 𝔞 (j + 1) → w ∈ C.B j ⊔ IdealSmulTerm s C 𝔞 j) :
    ∀ w ∈ IdealSmulTerm s C (J ⊔ Ideal.span {f}) j, C.d j w ∈ IdealSmulTerm s C 𝔞 (j + 1) →
      w ∈ C.B j ⊔ IdealSmulTerm s C 𝔞 j := by
  intro w hw hdw
  rw [IdealSmulTerm, Ideal.map_sup, Submodule.sup_smul, Submodule.mem_sup] at hw
  obtain ⟨w', hw', w2, hw2, rfl⟩ := hw
  rw [Ideal.map_span, Set.image_singleton, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists] at hw2
  obtain ⟨x, -, rfl⟩ := hw2
  by_cases hfJ : f ∈ J
  · exact hC _ (add_mem hw' (Submodule.smul_mem_smul (Ideal.mem_map_of_mem s hfJ) Submodule.mem_top)) hdw
  have h1 : s f • C.d j x ∈ IdealSmulTerm s C J (j + 1) := by
    have e : s f • C.d j x = C.d j (w' + s f • x) - C.d j w' := by rw [map_add, map_smul]; abel
    rw [e]
    exact sub_mem (idealSmulTerm_mono s C hJ _ hdw) (differential_mem_ideal_smul_top C _ hw')
  obtain ⟨ι', u', hu'⟩ := hfree (j + 1)
  have h2 := div_mem s u' hu' (le_trans h𝔞 hJ) hfJ h1
  obtain ⟨b, hb, m, hm, rfl⟩ := Submodule.mem_sup.1 (hH x h2)
  have hfm : s f • m ∈ IdealSmulTerm s C 𝔞 j := by
    refine Submodule.smul_induction_on hm (fun r hr n _ => ?_) (fun y z hy hz => ?_)
    · rw [← mul_smul]
      refine Submodule.smul_mem_smul ?_ Submodule.mem_top
      have hle : maximalIdeal A * Ideal.span {f} ≤ 𝔞 := by
        rw [Ideal.mul_le]
        intro a ha g hg
        obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hg
        have e : a * (c * f) = c * (a * f) := by ring
        rw [e]
        exact 𝔞.mul_mem_left c (hf a ha)
      refine Ideal.map_mono hle ?_
      rw [Ideal.map_mul, mul_comm]
      exact Ideal.mul_mem_mul (Ideal.mem_map_of_mem s (Ideal.mem_span_singleton_self f)) hr
    · rw [smul_add]
      exact add_mem hy hz
  have key := hC (w' + s f • m) (add_mem hw' (idealSmulTerm_mono s C hJ _ hfm)) (by
    have e : C.d j (w' + s f • m) = C.d j (w' + s f • (b + m)) := by
      simp only [smul_add, map_add, map_smul, d_b C hj hb, smul_zero, zero_add]
    rw [e]
    exact hdw)
  have e : w' + s f • (b + m) = s f • b + (w' + s f • m) := by rw [smul_add]; abel
  rw [e]
  exact add_mem (Submodule.mem_sup_left (Submodule.smul_mem _ _ hb)) key

end nak

section outer
variable {T A : Type} [CommRing T] [CommRing A] [IsLocalRing A] (s : A →+* T) (C : DerivedPatching.Cx T) {k : ℕ}
  (hfree : NormFunctor.TermsFreeOverQuotient C s (maximalIdeal A ^ k))
  {j : ℕ} (hj : 0 < j) (hH : ∀ v : C.X j, C.d j v ∈ IdealSmulTerm s C (maximalIdeal A) (j + 1) →
    v ∈ C.B j ⊔ IdealSmulTerm s C (maximalIdeal A) j)
include hfree hj hH

theorem fin_step {𝔞 : Ideal A} (h𝔞 : maximalIdeal A ^ k ≤ 𝔞) (S : Finset A)
    (hS : ∀ f ∈ S, ∀ m ∈ maximalIdeal A, m * f ∈ 𝔞) :
    ∀ w ∈ IdealSmulTerm s C (𝔞 ⊔ Ideal.span ↑S) j, C.d j w ∈ IdealSmulTerm s C 𝔞 (j + 1) →
      w ∈ C.B j ⊔ IdealSmulTerm s C 𝔞 j := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro w hw _
    rw [Finset.coe_empty, Ideal.span_empty, sup_bot_eq] at hw
    exact Submodule.mem_sup_right hw
  | insert a S _ ih =>
    have e : 𝔞 ⊔ Ideal.span ↑(insert a S) = (𝔞 ⊔ Ideal.span ↑S) ⊔ Ideal.span {a} := by
      rw [Finset.coe_insert, Ideal.span_insert]
      ac_rfl
    rw [e]
    exact step s C hfree hj hH h𝔞 le_sup_left (hS a (Finset.mem_insert_self a S))
      (ih fun f hf => hS f (Finset.mem_insert_of_mem hf))

theorem outer {I : Ideal A} (hI : maximalIdeal A ^ k ≤ I) (i : ℕ) :
    ∀ v : C.X j, C.d j v ∈ IdealSmulTerm s C (I ⊔ maximalIdeal A ^ i) (j + 1) →
      v ∈ C.B j ⊔ IdealSmulTerm s C (I ⊔ maximalIdeal A ^ i) j := by
  induction i with
  | zero =>
    intro v _
    rw [pow_zero, Ideal.one_eq_top, sup_top_eq, IdealSmulTerm, Ideal.map_top, Submodule.top_smul]
    exact Submodule.mem_sup_right Submodule.mem_top
  | succ i ih =>
    intro v hv
    have hle : I ⊔ maximalIdeal A ^ (i + 1) ≤ I ⊔ maximalIdeal A ^ i :=
      sup_le_sup_left (Ideal.pow_le_pow_right (Nat.le_succ i)) I
    obtain ⟨b, hb, w, hw, rfl⟩ := Submodule.mem_sup.1 (ih v (idealSmulTerm_mono s C hle _ hv))
    have hdw : C.d j w ∈ IdealSmulTerm s C (I ⊔ maximalIdeal A ^ (i + 1)) (j + 1) := by
      rw [map_add, d_b C hj hb, zero_add] at hv
      exact hv
    obtain ⟨S, hS, hwS⟩ := fin_gen s C hw
    have hS' : ∀ f ∈ S, ∀ m ∈ maximalIdeal A, m * f ∈ I ⊔ maximalIdeal A ^ (i + 1) := by
      intro f hf m hm
      have h1 : m * f ∈ maximalIdeal A * (I ⊔ maximalIdeal A ^ i) := Ideal.mul_mem_mul hm (hS hf)
      refine (?_ : maximalIdeal A * (I ⊔ maximalIdeal A ^ i) ≤ _) h1
      rw [Ideal.mul_sup, pow_succ']
      exact sup_le_sup Ideal.mul_le_right le_rfl
    have h2 := fin_step s C hfree hj hH (le_sup_of_le_left hI) S hS' w
      (idealSmulTerm_mono s C le_sup_right _ hwS) hdw
    exact add_mem (Submodule.mem_sup_left hb) h2

theorem nakayama_one_mem_of_maximalIdeal_pow_le {I : Ideal A} (hI : maximalIdeal A ^ k ≤ I) :
    (1 : T) ∈ C.QuotientCohomologyAnnihilator (I.map s) j := by
  intro v hv
  rw [one_smul]
  have h := outer s C hfree hj hH hI k v (by rw [sup_eq_left.2 hI]; exact hv)
  rw [sup_eq_left.2 hI] at h
  exact h

end outer
end FramedDeformation.CochainComplexNakayama
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial

noncomputable section
namespace FramedDeformation.NewtonRootApproximation

variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem norm_eq_of_sub {a b : Ql l} (h : ‖a - b‖ < ‖b‖) : ‖a‖ = ‖b‖ := by
  apply le_antisymm
  · have := IsUltrametricDist.norm_add_le_max (a - b) b
    rw [sub_add_cancel] at this
    exact this.trans (max_le h.le le_rfl)
  · have := IsUltrametricDist.norm_add_le_max (b - a) a
    rw [sub_add_cancel] at this
    rcases le_max_iff.1 this with h' | h'
    · rw [norm_sub_rev] at h'; exact absurd h (not_lt.2 h')
    · exact h'

theorem coe_eval (f : (OE E)[X]) (x : OE E) :
    ((f.map (OE E).subtype).eval (x : Ql l)) = ((f.eval x : OE E) : Ql l) := by
  rw [eval_map]
  exact eval₂_hom (OE E).subtype x

theorem newton_exists_root_near (fd : FiniteDimensional ℚ_[l] E) (f : (OE E)[X]) (t0 : OE E) (d : ℕ)
    (h1 : ‖(l : Ql l)‖ ^ d ≤ ‖((f.derivative.eval t0 : OE E) : Ql l)‖)
    (h2 : ‖((f.eval t0 : OE E) : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ (2 * d + 1)) :
    ∃ t : OE E, f.eval t = 0 ∧ ‖((t - t0 : OE E) : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ (d + 1) := by
  set L := ‖(l : Ql l)‖ with hL
  have L0 : 0 < L := norm_pos_iff.2 l_ne
  have L1 : L < 1 := norm_l
  have hrd : L ^ (d + 1) < L ^ d := pow_lt_pow_right_of_lt_one₀ L0 L1 (Nat.lt_succ_self d)
  set K : Set (Ql l) := (OE E : Set (Ql l)) ∩ Metric.closedBall (t0 : Ql l) (L ^ (d + 1)) with hK
  have hKc : IsCompact K := (isCompact_coefficientRing fd).inter_right Metric.isClosed_closedBall
  have ht0K : (t0 : Ql l) ∈ K := ⟨t0.2, Metric.mem_closedBall_self (by positivity)⟩
  have hcont : Continuous fun x : Ql l => ‖(f.map (OE E).subtype).eval x‖ :=
    (Polynomial.continuous _).norm
  obtain ⟨x, ⟨hxO, hxB⟩, hmin⟩ := hKc.exists_isMinOn ⟨_, ht0K⟩ hcont.continuousOn
  set xo : OE E := ⟨x, hxO⟩ with hxo
  have hxB' : ‖((xo - t0 : OE E) : Ql l)‖ ≤ L ^ (d + 1) := by
    rw [Metric.mem_closedBall, dist_eq_norm] at hxB; simpa [xo] using hxB
  refine ⟨xo, ?_, hxB'⟩
  have hder : ∀ y : OE E, ‖((y - t0 : OE E) : Ql l)‖ ≤ L ^ (d + 1) →
      ‖((f.derivative.eval y : OE E) : Ql l)‖ = ‖((f.derivative.eval t0 : OE E) : Ql l)‖ := by
    intro y hy
    apply norm_eq_of_sub
    obtain ⟨z, hz⟩ := evalSubFactor f.derivative y t0
    have e : ((f.derivative.eval y : OE E) : Ql l) - ((f.derivative.eval t0 : OE E) : Ql l) =
        ((z * (y - t0) : OE E) : Ql l) := by rw [← hz]; push_cast; ring
    rw [e]
    calc ‖((z * (y - t0) : OE E) : Ql l)‖ = ‖(z : Ql l)‖ * ‖((y - t0 : OE E) : Ql l)‖ := by
          push_cast; rw [norm_mul]
      _ ≤ 1 * L ^ (d + 1) := mul_le_mul (nle z) hy (norm_nonneg _) zero_le_one
      _ < ‖((f.derivative.eval t0 : OE E) : Ql l)‖ := by rw [one_mul]; exact hrd.trans_le h1
  have hfx : ‖((f.eval xo : OE E) : Ql l)‖ ≤ ‖((f.eval t0 : OE E) : Ql l)‖ := by
    have := hmin ht0K
    simp only [Set.mem_ofPred_eq] at this
    have ex : x = ((xo : OE E) : Ql l) := rfl
    rw [ex, coe_eval, coe_eval] at this
    exact this
  by_contra hne
  have hne' : ((f.eval xo : OE E) : Ql l) ≠ 0 := fun e => hne (Subtype.ext e)
  set u := f.derivative.eval xo with hu
  have hun : ‖(u : Ql l)‖ = ‖((f.derivative.eval t0 : OE E) : Ql l)‖ := hder xo hxB'
  have hu1 : L ^ d ≤ ‖(u : Ql l)‖ := hun ▸ h1
  have hu0 : (u : Ql l) ≠ 0 := norm_pos_iff.1 ((pow_pos L0 d).trans_le hu1)
  have hfL : ‖((f.eval xo : OE E) : Ql l)‖ ≤ L ^ (2 * d + 1) := hfx.trans h2
  obtain ⟨q, hq⟩ := dvd_of_norm hu0 (hfL.trans ((pow_le_pow_of_le_one L0.le L1.le (by omega)).trans hu1))
  have hqn : ‖((f.eval xo : OE E) : Ql l)‖ = ‖(u : Ql l)‖ * ‖(q : Ql l)‖ := by
    rw [hq]; push_cast; rw [norm_mul]
  have hq0 : 0 < ‖(q : Ql l)‖ := by
    rcases (norm_nonneg (q : Ql l)).lt_or_eq with h | h
    · exact h
    · exact absurd (norm_eq_zero.1 (by rw [hqn, ← h, mul_zero])) hne'
  have hqL : ‖(q : Ql l)‖ ≤ L ^ (d + 1) := by
    have : ‖(q : Ql l)‖ * L ^ d ≤ L ^ (d + 1) * L ^ d := by
      calc ‖(q : Ql l)‖ * L ^ d ≤ ‖(q : Ql l)‖ * ‖(u : Ql l)‖ := mul_le_mul_of_nonneg_left hu1 hq0.le
        _ = ‖((f.eval xo : OE E) : Ql l)‖ := by rw [hqn, mul_comm]
        _ ≤ L ^ (2 * d + 1) := hfL
        _ = L ^ (d + 1) * L ^ d := by rw [← pow_add]; ring_nf
    exact le_of_mul_le_mul_right this (pow_pos L0 d)
  set x' : OE E := xo + -q with hx'
  obtain ⟨k, hk⟩ := binomExpansion f xo (-q)
  have hfx' : f.eval x' = k * q ^ 2 := by rw [hx', hk, hq, ← hu]; ring
  have hx'B : ‖((x' - t0 : OE E) : Ql l)‖ ≤ L ^ (d + 1) := by
    have e : ((x' - t0 : OE E) : Ql l) = ((xo - t0 : OE E) : Ql l) + (-(q : Ql l)) := by
      rw [hx']; push_cast; ring
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hxB' (by rw [norm_neg]; exact hqL))
  have hx'K : ((x' : OE E) : Ql l) ∈ K := ⟨x'.2, by
    rw [Metric.mem_closedBall, dist_eq_norm]; simpa using hx'B⟩
  have hm := hmin hx'K
  simp only [Set.mem_ofPred_eq] at hm
  have ex : x = ((xo : OE E) : Ql l) := rfl
  rw [ex, coe_eval, coe_eval, hfx'] at hm
  have hlt : ‖((k * q ^ 2 : OE E) : Ql l)‖ < ‖((f.eval xo : OE E) : Ql l)‖ := by
    rw [hqn]
    have ek : ‖((k * q ^ 2 : OE E) : Ql l)‖ = ‖(k : Ql l)‖ * ‖(q : Ql l)‖ ^ 2 := by
      push_cast; rw [norm_mul, norm_pow]
    rw [ek]
    calc ‖(k : Ql l)‖ * ‖(q : Ql l)‖ ^ 2 ≤ 1 * ‖(q : Ql l)‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (nle k) (by positivity)
      _ = ‖(q : Ql l)‖ * ‖(q : Ql l)‖ := by ring
      _ < ‖(u : Ql l)‖ * ‖(q : Ql l)‖ :=
          mul_lt_mul_of_pos_right (hqL.trans_lt (hrd.trans_le hu1)) hq0
  exact absurd hm (not_le.2 hlt)

end FramedDeformation.NewtonRootApproximation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace FramedDeformation.HeckeOperatorComparison
variable {a : ℕ} {F L : Fld} [NumberField L] {T : Finset (Ideal Zb)} {Γ : Type} [Group Γ] {U : Subgroup Γ}
  (D : TameTaylorWilesSystems.Fac F L T a Γ U) {A ι : Type} [CommRing A] [Fintype ι] [DecidableEq ι]

theorem sh_eq_tr {τ : Γ → Matrix ι ι A} {Δ K : Subgroup Γ} {w : TameTaylorWilesSystems.Pl L} (hw : TameTaylorWilesSystems.Gd F T w)
    (hinv : ∀ g h, τ (g * D.i w h) = τ g) (hK : ∀ u ∈ K, D.i w (D.p w u) ∈ K)
    {u : Γ} (hu : u ∈ K) (h : TameTaylorWilesSystems.Gv w a) {f : Γ → ι → A} (hf : f ∈ TameTaylorWilesSystems.AlgebraicForms₃ Δ K τ) :
    TameTaylorWilesSystems.sh τ u (D.i w h) f = D.tr w A ι (D.p w u * h) f := by
  funext x
  set k := D.p w u with hk
  set u' := u * (D.i w k)⁻¹ with hu'd
  have hu' : u' ∈ K := K.mul_mem hu (K.inv_mem (hK u hu))
  have hp : D.p w u' = 1 := by simp [u', k, map_mul, map_inv, D.pi w hw]
  have hc : Commute u' (D.i w (k * h)) := D.cm w hw _ _ hp
  have e1 : x * u * D.i w h = x * D.i w (k * h) * u' := by
    rw [mul_assoc x (D.i w (k * h)), ← hc.eq, map_mul]
    simp [u', mul_assoc]
  have e2 : τ u = τ u' := by
    have := hinv u' k
    rwa [show u' * D.i w k = u by simp [u']] at this
  show τ u *ᵥ f (x * u * D.i w h) = f (x * D.i w (k * h))
  rw [e1, e2]
  exact hf.2 u' hu' _

theorem finsum_ex {α M : Type*} [AddCommMonoid M] (T : α → M) :
    ∃ s : Finset α, ∑ᶠ c, T c = ∑ c ∈ s, T c := by
  by_cases h : (Function.support T).Finite
  · exact ⟨h.toFinset, finsum_eq_sum T h⟩
  · exact ⟨∅, by simp [finsum_of_infinite_support h]⟩

theorem hecke_eq_sum_translate {τ : Γ → Matrix ι ι A} {Δ K : Subgroup Γ} {w : TameTaylorWilesSystems.Pl L} (hw : TameTaylorWilesSystems.Gd F T w)
    (hinv : ∀ g h, τ (g * D.i w h) = τ g) (hK : ∀ u ∈ K, D.i w (D.p w u) ∈ K) (h : TameTaylorWilesSystems.Gv w a) :
    ∃ s : Finset (K ⧸ TameTaylorWilesSystems.cap K K (D.i w h)), ∀ f ∈ TameTaylorWilesSystems.AlgebraicForms₃ Δ K τ,
      TameTaylorWilesSystems.hk K K τ (D.i w h) f = ∑ c ∈ s, D.tr w A ι (D.p w (c.out : K) * h) f := by
  obtain ⟨s, hs⟩ := finsum_ex fun c : K ⧸ TameTaylorWilesSystems.cap K K (D.i w h) => TameTaylorWilesSystems.sh τ (c.out : K) (D.i w h)
  refine ⟨s, fun f hf => ?_⟩
  rw [TameTaylorWilesSystems.hk, hs, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun c _ => sh_eq_tr D hw hinv hK (c.out).2 h hf

end FramedDeformation.HeckeOperatorComparison

namespace FramedDeformation.HeckeOperatorComparison
variable {a : ℕ} {F L : Fld} [NumberField L] {T : Finset (Ideal Zb)} {Γ : Type} [Group Γ] {U : Subgroup Γ}
  (D : TameTaylorWilesSystems.Fac F L T a Γ U) {A ι : Type} [CommRing A] [Fintype ι] [DecidableEq ι]
  {K : Subgroup Γ} {w : TameTaylorWilesSystems.Pl L}

def phi (hw : TameTaylorWilesSystems.Gd F T w) (hKU : K ≤ U) (u : K) : TameTaylorWilesSystems.Kx w a := ⟨D.p w u, D.pU w hw u (hKU u.2)⟩

theorem cap_to (hw : TameTaylorWilesSystems.Gd F T w) (hKU : K ≤ U) (h : TameTaylorWilesSystems.Gv w a) (t : K)
    (ht : t ∈ TameTaylorWilesSystems.cap K K (D.i w h)) : phi D hw hKU t ∈ TameTaylorWilesSystems.cap (TameTaylorWilesSystems.Kx w a) (TameTaylorWilesSystems.Kx w a) h := by
  rw [TameTaylorWilesSystems.cap, Subgroup.mem_subgroupOf, Subgroup.mem_map] at ht ⊢
  obtain ⟨y, hy, e⟩ := ht
  refine ⟨D.p w y, D.pU w hw y (hKU hy), ?_⟩
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at e ⊢
  simp [phi, ← e, map_mul, map_inv, D.pi w hw]

theorem cap_back (hw : TameTaylorWilesSystems.Gd F T w) (hKU : K ≤ U) (hS : ∀ k ∈ TameTaylorWilesSystems.Kx w a, D.i w k ∈ K) (h : TameTaylorWilesSystems.Gv w a)
    (t : K) (ht : phi D hw hKU t ∈ TameTaylorWilesSystems.cap (TameTaylorWilesSystems.Kx w a) (TameTaylorWilesSystems.Kx w a) h) : t ∈ TameTaylorWilesSystems.cap K K (D.i w h) := by
  rw [TameTaylorWilesSystems.cap, Subgroup.mem_subgroupOf, Subgroup.mem_map] at ht ⊢
  obtain ⟨k₀, hk₀, e⟩ := ht
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at e ⊢
  have e' : D.p w t = h * k₀ * h⁻¹ := by simpa [phi] using e.symm
  set v : Γ := (t : Γ) * (D.i w (D.p w t))⁻¹ with hvd
  have hv : v ∈ K := K.mul_mem t.2 (K.inv_mem (hS _ (D.pU w hw _ (hKU t.2))))
  have hp : D.p w v = 1 := by simp [v, D.pi w hw]
  have hc : D.i w h * v = v * D.i w h := (D.cm w hw _ _ hp).eq.symm
  refine ⟨v * D.i w k₀, K.mul_mem hv (hS _ hk₀), ?_⟩
  calc D.i w h * (v * D.i w k₀) * (D.i w h)⁻¹ = (D.i w h * v) * D.i w k₀ * (D.i w h)⁻¹ := by group
    _ = v * D.i w (h * k₀ * h⁻¹) := by rw [hc]; simp [map_mul, map_inv, mul_assoc]
    _ = t := by rw [← e']; simp [v]

end FramedDeformation.HeckeOperatorComparison

namespace FramedDeformation.HeckeOperatorComparison
variable {a : ℕ} {F L : Fld} [NumberField L] {T : Finset (Ideal Zb)} {Γ : Type} [Group Γ] {U : Subgroup Γ}
  (D : TameTaylorWilesSystems.Fac F L T a Γ U) {A ι : Type} [CommRing A] [Fintype ι] [DecidableEq ι]
  {K : Subgroup Γ} {w : TameTaylorWilesSystems.Pl L}

theorem iso_of (hS : ∀ k ∈ TameTaylorWilesSystems.Kx w a, D.i w k ∈ K) {τ : Γ → Matrix ι ι A} (hτ1 : ∀ k, τ (D.i w k) = 1)
    {Δ : Subgroup Γ} {f : Γ → ι → A} (hf : f ∈ TameTaylorWilesSystems.AlgebraicForms₃ Δ K τ) :
    ∀ k ∈ TameTaylorWilesSystems.Kx w a, D.tr w A ι k f = f := by
  intro k hk
  funext x
  have := hf.2 (D.i w k) (hS k hk) x
  rwa [hτ1, Matrix.one_mulVec] at this

theorem hk_local_eq_hkR (hw : TameTaylorWilesSystems.Gd F T w) (hKU : K ≤ U) (hS : ∀ k ∈ TameTaylorWilesSystems.Kx w a, D.i w k ∈ K) (h : TameTaylorWilesSystems.Gv w a)
    (hfin : Finite (TameTaylorWilesSystems.Kx w a ⧸ TameTaylorWilesSystems.cap (TameTaylorWilesSystems.Kx w a) (TameTaylorWilesSystems.Kx w a) h)) {τ : Γ → Matrix ι ι A}
    (hinv : ∀ g h, τ (g * D.i w h) = τ g) (hτ1 : ∀ k, τ (D.i w k) = 1)
    {Δ : Subgroup Γ} {f : Γ → ι → A} (hf : f ∈ TameTaylorWilesSystems.AlgebraicForms₃ Δ K τ) :
    TameTaylorWilesSystems.hk K K τ (D.i w h) f = TameTaylorWilesSystems.hkR (D.tr w A ι) (TameTaylorWilesSystems.Kx w a) (TameTaylorWilesSystems.Kx w a) 1 h f := by
  have hK : ∀ u ∈ K, D.i w (D.p w u) ∈ K := fun u hu => hS _ (D.pU w hw u (hKU hu))
  have hiso := iso_of D hS hτ1 hf
  let e : K ⧸ TameTaylorWilesSystems.cap K K (D.i w h) → TameTaylorWilesSystems.Kx w a ⧸ TameTaylorWilesSystems.cap (TameTaylorWilesSystems.Kx w a) (TameTaylorWilesSystems.Kx w a) h :=
    fun c => QuotientGroup.mk (phi D hw hKU c.out)
  have hinj : Function.Injective e := by
    intro c₁ c₂ he
    have h1 := QuotientGroup.eq.1 he
    have h2 : (phi D hw hKU c₁.out)⁻¹ * phi D hw hKU c₂.out = phi D hw hKU (c₁.out⁻¹ * c₂.out) := by
      apply Subtype.ext; simp [phi, map_mul]
    rw [h2] at h1
    rw [← QuotientGroup.out_eq' c₁, ← QuotientGroup.out_eq' c₂]
    exact QuotientGroup.eq.2 (cap_back D hw hKU hS h _ h1)
  have hsurj : Function.Surjective e := by
    intro d
    induction d using QuotientGroup.induction_on with
    | H k =>
      refine ⟨QuotientGroup.mk ⟨D.i w k, hS k k.2⟩, ?_⟩
      obtain ⟨t, ht⟩ := QuotientGroup.mk_out_eq_mul (TameTaylorWilesSystems.cap K K (D.i w h)) (⟨D.i w k, hS k k.2⟩ : K)
      show QuotientGroup.mk _ = _
      rw [ht]
      apply QuotientGroup.eq.2
      have h3 : (phi D hw hKU (⟨D.i w k, hS k k.2⟩ * (t : K)))⁻¹ * k = (phi D hw hKU t)⁻¹ := by
        apply Subtype.ext; simp [phi, map_mul, D.pi w hw]
      rw [h3]
      exact inv_mem (cap_to D hw hKU h t t.2)
  have : Finite (K ⧸ TameTaylorWilesSystems.cap K K (D.i w h)) := Finite.of_injective e hinj
  haveI := Fintype.ofFinite (K ⧸ TameTaylorWilesSystems.cap K K (D.i w h))
  haveI := Fintype.ofFinite (TameTaylorWilesSystems.Kx w a ⧸ TameTaylorWilesSystems.cap (TameTaylorWilesSystems.Kx w a) (TameTaylorWilesSystems.Kx w a) h)
  rw [TameTaylorWilesSystems.hk, TameTaylorWilesSystems.hkR, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, LinearMap.sum_apply,
    LinearMap.sum_apply]
  refine Fintype.sum_bijective e ⟨hinj, hsurj⟩ _ _ fun c => ?_
  rw [sh_eq_tr D hw hinv hK (c.out).2 h hf]
  obtain ⟨t, ht⟩ := QuotientGroup.mk_out_eq_mul (TameTaylorWilesSystems.cap (TameTaylorWilesSystems.Kx w a) (TameTaylorWilesSystems.Kx w a) h) (phi D hw hKU c.out)
  have htm : (t : TameTaylorWilesSystems.Kx w a) ∈ TameTaylorWilesSystems.cap (TameTaylorWilesSystems.Kx w a) (TameTaylorWilesSystems.Kx w a) h := t.2
  unfold TameTaylorWilesSystems.cap at htm
  rw [Subgroup.mem_subgroupOf, Subgroup.mem_map] at htm
  obtain ⟨k₀, hk₀, e0⟩ := htm
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at e0
  show _ = ((1 : TameTaylorWilesSystems.Gv w a → A) _ • D.tr w A ι ((e c).out * h)) f
  rw [Pi.one_apply, one_smul]
  show _ = D.tr w A ι ((QuotientGroup.mk (phi D hw hKU c.out) : TameTaylorWilesSystems.Kx w a ⧸ _).out * h) f
  rw [ht]
  have e1 : (((phi D hw hKU c.out * (t : TameTaylorWilesSystems.Kx w a) : TameTaylorWilesSystems.Kx w a) : TameTaylorWilesSystems.Gv w a) * h) =
      (D.p w (c.out : K) * h) * k₀ := by
    simp only [Subgroup.coe_mul, ← e0, phi]; group
  rw [e1, map_mul (D.tr w A ι) (D.p w (c.out : K) * h) k₀, Module.End.mul_apply, hiso k₀ hk₀]

end FramedDeformation.HeckeOperatorComparison
end
end
section

open scoped Matrix Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace FramedDeformation.HeckeCoefficientCommutation₂

variable {Γ : Type} [Group Γ] {ι : Type} {K : Fld} [NumberField K] {a : ℕ}

abbrev HeckeCosetSpace (w : TameTaylorWilesSystems.Pl K) (a : ℕ) (d : TameTaylorWilesSystems.Gv w a) : Type := TameTaylorWilesSystems.Kx w a ⧸ TameTaylorWilesSystems.cap (TameTaylorWilesSystems.Kx w a) (TameTaylorWilesSystems.Kx w a) d

theorem hecke_apply_eq_sum_heckeCosetSpace {B : Type} [CommRing B] {w : TameTaylorWilesSystems.Pl K} (ρ : Representation B (TameTaylorWilesSystems.Gv w a) (Γ → ι → B))
    (i : TameTaylorWilesSystems.Gv w a →* Γ) (hρ : ∀ h f x, ρ h f x = f (x * i h)) (d : TameTaylorWilesSystems.Gv w a) [Fintype (HeckeCosetSpace w a d)]
    (f : Γ → ι → B) (x : Γ) :
    TameTaylorWilesSystems.hkR ρ (TameTaylorWilesSystems.Kx w a) (TameTaylorWilesSystems.Kx w a) 1 d f x = ∑ c : HeckeCosetSpace w a d, f (x * i (((c.out : TameTaylorWilesSystems.Kx w a) : TameTaylorWilesSystems.Gv w a) * d)) := by
  simp only [TameTaylorWilesSystems.hkR, Pi.one_apply, one_smul]
  rw [finsum_eq_sum_of_fintype, LinearMap.sum_apply, Finset.sum_apply]
  exact Finset.sum_congr rfl fun c _ => hρ _ _ _

def pts {w1 w2 : TameTaylorWilesSystems.Pl K} (i1 : TameTaylorWilesSystems.Gv w1 a →* Γ) (i2 : TameTaylorWilesSystems.Gv w2 a →* Γ) (d1 : TameTaylorWilesSystems.Gv w1 a) (d2 : TameTaylorWilesSystems.Gv w2 a)
    (x : Γ) : (HeckeCosetSpace w1 a d1 × HeckeCosetSpace w2 a d2) ⊕ (HeckeCosetSpace w1 a d1 × HeckeCosetSpace w2 a d2) → Γ :=
  Sum.elim (fun p => x * i1 (((p.1.out : TameTaylorWilesSystems.Kx w1 a) : TameTaylorWilesSystems.Gv w1 a) * d1) * i2 (((p.2.out : TameTaylorWilesSystems.Kx w2 a) : TameTaylorWilesSystems.Gv w2 a) * d2))
    (fun p => x * i2 (((p.2.out : TameTaylorWilesSystems.Kx w2 a) : TameTaylorWilesSystems.Gv w2 a) * d2) * i1 (((p.1.out : TameTaylorWilesSystems.Kx w1 a) : TameTaylorWilesSystems.Gv w1 a) * d1))

def sumSignCoeff {α : Type} : α ⊕ α → ℤ := Sum.elim (fun _ => 1) (fun _ => -1)

theorem comm_sum {B : Type} [CommRing B] {w1 w2 : TameTaylorWilesSystems.Pl K} (ρ1 : Representation B (TameTaylorWilesSystems.Gv w1 a) (Γ → ι → B))
    (ρ2 : Representation B (TameTaylorWilesSystems.Gv w2 a) (Γ → ι → B)) (i1 : TameTaylorWilesSystems.Gv w1 a →* Γ) (i2 : TameTaylorWilesSystems.Gv w2 a →* Γ)
    (h1 : ∀ h f x, ρ1 h f x = f (x * i1 h)) (h2 : ∀ h f x, ρ2 h f x = f (x * i2 h))
    (d1 : TameTaylorWilesSystems.Gv w1 a) (d2 : TameTaylorWilesSystems.Gv w2 a) [Fintype (HeckeCosetSpace w1 a d1)] [Fintype (HeckeCosetSpace w2 a d2)] (f : Γ → ι → B) (x : Γ) :
    TameTaylorWilesSystems.hkR ρ1 (TameTaylorWilesSystems.Kx w1 a) (TameTaylorWilesSystems.Kx w1 a) 1 d1 (TameTaylorWilesSystems.hkR ρ2 (TameTaylorWilesSystems.Kx w2 a) (TameTaylorWilesSystems.Kx w2 a) 1 d2 f) x -
      TameTaylorWilesSystems.hkR ρ2 (TameTaylorWilesSystems.Kx w2 a) (TameTaylorWilesSystems.Kx w2 a) 1 d2 (TameTaylorWilesSystems.hkR ρ1 (TameTaylorWilesSystems.Kx w1 a) (TameTaylorWilesSystems.Kx w1 a) 1 d1 f) x =
      ∑ s, sumSignCoeff s • f (pts i1 i2 d1 d2 x s) := by
  rw [hecke_apply_eq_sum_heckeCosetSpace ρ1 i1 h1, hecke_apply_eq_sum_heckeCosetSpace ρ2 i2 h2]
  simp_rw [hecke_apply_eq_sum_heckeCosetSpace ρ1 i1 h1, hecke_apply_eq_sum_heckeCosetSpace ρ2 i2 h2]
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm (γ := HeckeCosetSpace w2 a d2)]
  simp [sumSignCoeff, pts, sub_eq_add_neg]
end FramedDeformation.HeckeCoefficientCommutation₂
end
end

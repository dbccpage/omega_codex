import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.Defs
import Gln.ForMathlib.Compatibility.MemLp
section

open scoped Classical TensorProduct

namespace SemistableCompatibility.FrobeniusFixesInvariants
open PadicHodge PadicHodge.Z PadicHodge.G PadicHodge.W
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem pow_near {a b : ℂ_[p]} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (h : ‖a - b‖ < 1) (N : ℕ) :
    ‖a ^ N - b ^ N‖ < 1 := by
  obtain ⟨c, hc⟩ := sub_dvd_pow_sub_pow (⟨a, (mem_padicComplexInt_iff_norm_le_one₃ _).2 ha⟩ : PadicComplexIntegers₃ p) ⟨b, (mem_padicComplexInt_iff_norm_le_one₃ _).2 hb⟩ N
  have e := congrArg (fun z : PadicComplexIntegers₃ p => (z : ℂ_[p])) hc
  push_cast at e
  rw [e, norm_mul]
  exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) h (nOC _)

theorem frobenius_pi0_pow_eq_self {g : Γ p} {f : ℕ} (hg : Deg g 0 f) (x : Fl p) : σF g (pi0 p x) ^ p ^ f = pi0 p x := by
  refine IsFrobeniusPeriodic.eq ?_ (pi0_spec x).2 ((tiltNorm_sub_lt_one_iff_untilt _ _).2 ?_)
  · obtain ⟨n, hn, h⟩ := IsFrobeniusPeriodic.σ (pi0_spec x).2 g
    exact ⟨n, hn, by rw [← pow_mul, mul_comm, pow_mul, h]⟩
  obtain ⟨b, hb⟩ := exists_padicAlgClosure_norm_sub_lt ((pi0 p x).untilt : ℂ_[p]) one_pos
  have h1 : ‖((pi0 p x).untilt : ℂ_[p])‖ ≤ 1 := tiltNorm_le_one₃ _
  rw [map_pow, untilt_σF]
  change ‖(σC g ((pi0 p x).untilt : ℂ_[p])) ^ p ^ f - _‖ < 1
  generalize ((pi0 p x).untilt : ℂ_[p]) = a at *
  have U := fun {a b : ℂ_[p]} (c : ‖a‖ < 1) (d : ‖b‖ < 1) =>
    (IsUltrametricDist.norm_add_le_max a b).trans_lt (max_lt c d)
  have h2 : ‖(b : ℂ_[p])‖ ≤ 1 := by
    have := (IsUltrametricDist.norm_add_le_max a (-(a - b))).trans (max_le h1 (by rw [norm_neg]; exact hb.le))
    rwa [show a + -(a - b) = b by ring] at this
  have h3 := hg b (by rwa [PadicComplex.norm_extends] at h2)
  rw [pow_zero, pow_one, ← PadicComplex.norm_extends, PadicComplex.coe_eq, map_sub, map_pow,
    ← PadicComplex.coe_eq, ← PadicComplex.coe_eq, ← σC_coe] at h3
  have h4 : ‖σC g a ^ p ^ f - σC g (b : ℂ_[p]) ^ p ^ f‖ < 1 :=
    pow_near (by rw [norm_σC]; exact h1) (by rw [norm_σC]; exact h2)
      (by rw [← map_sub, norm_σC]; exact hb) _
  have := U (U h4 h3) ((norm_neg _).trans_lt hb)
  rwa [show σC g a ^ p ^ f - σC g (b : ℂ_[p]) ^ p ^ f + (σC g (b : ℂ_[p]) ^ p ^ f - (b : ℂ_[p])) + -(a - b) =
    σC g a ^ p ^ f - a by ring] at this

theorem coeff_frobenius_iterate_Ainf (k : ℕ) (a : Ainf p) (n : ℕ) : (φA^[k] a).coeff n = a.coeff n ^ p ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    change (WittVector.map (frobenius (Fl p) p) (φA^[k] a)).coeff n = _
    rw [WittVector.map_coeff, ih, frobenius_def, ← pow_mul, ← pow_succ]

def mk (g : Γ p) (k : ℕ) : Mor p ℤ_[p] ℤ_[p] := ((mφ p ℤ_[p]).comp)^[k] (mσ ℤ_[p] g)

theorem mk_x (g : Γ p) (k : ℕ) (a : ℤ_[p]) : (mk g k).x a = a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [mk, Function.iterate_succ_apply', ← mk]
    exact ih

theorem mk_f (g : Γ p) (k : ℕ) (a : Ainf p) : (mk g k).f a = φA^[k] (σA g a) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [mk, Function.iterate_succ_apply', ← mk, Function.iterate_succ_apply', ← ih]
    rfl

theorem mk_B (g : Γ p) (k : ℕ) (y : B0 p) : (mφ p ℤ_[p]).B^[k] ((mσ ℤ_[p] g).B y) = (mk g k).B y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    exact Mor.B_comp _ _ _ (fun a => by rw [mk_x, mk_x]; rfl)
      (fun a => by rw [mk_f, mk_f, Function.iterate_succ_apply']; rfl) y

theorem frobenius_iterate_galois_piB_eq_self {g : Γ p} {f : ℕ} (hg : Deg g 0 f) (x : B0 p) :
    (mφ p ℤ_[p]).B^[f] ((mσ ℤ_[p] g).B (πB x)) = πB x := by
  rw [mk_B]
  exact Mor.B_comp _ _ _ (fun a => mk_x g f a) (fun a => WittVector.ext fun n => by
    rw [mk_f, coeff_frobenius_iterate_Ainf]
    exact frobenius_pi0_pow_eq_self hg _) x

theorem frobenius_iterate_galois_eq_of_open_fixed {U : Subgroup (Γ p)} (hU : IsOpen (U : Set (Γ p))) {y : B1 p}
    (hy : ∀ g ∈ U, σT _ g y = y) {g : Γ p} {f : ℕ} (hg : Deg g 0 f) : φT^[f] (σT _ g y) = y := by
  obtain ⟨j, w, e⟩ := inv_plus (y := y) hU fun g hg => ⟨0, by simp [hy g hg]⟩
  have h1 := π_inv hU (x := w) fun g hg => bT_injective coef_padicInt₂ (by rw [← σT_b, ← e, σT_φm, hy g hg])
  by_contra h
  have := (T_unit (U := U ⊓ U.comap (MulAut.conj g⁻¹).toMonoidHom) (hU.inter (hU.preimage
    (by change Continuous fun x => g⁻¹ * x * g⁻¹⁻¹; fun_prop))) (sub_ne_zero.2 h) fun u hu => by
      rw [map_sub, hy u hu.1, σT_φm, ← σT_mul, show u * g = g * (g⁻¹ * u * g⁻¹⁻¹) by group, σT_mul,
        hy (g⁻¹ * u * g⁻¹⁻¹) hu.2]).map (φT ^ j)
  refine this.ne_zero ?_
  rw [AlgHom.coe_pow, iterate_map_sub, ← Function.iterate_add_apply, add_comm, Function.iterate_add_apply,
    ← σT_φm, e, σT_b, φm_b, ← h1, frobenius_iterate_galois_piB_eq_self hg, sub_self]

theorem coordinate_frobenius_iterate (l) (f : ℕ) (x : TT p) : co q1 l ((algClosureTensorMap (φT (p := p)))^[f] x) = (φT (p := p))^[f] (co q1 l x) := by
  induction f with
  | zero => rfl
  | succ f ih => rw [Function.iterate_succ_apply', co_tmap_eq_map_co, ih, Function.iterate_succ_apply']

theorem frobenius_iterate_comp_fixes_invariant {U : Subgroup (Γ p)} (hU : IsOpen (U : Set (Γ p))) {x : TT p}
    (h : ∀ g ∈ U, galoisActionTensor g x = x) {g : Γ p} {f : ℕ} (hg : Deg g 0 f) : (frobeniusTensor (p := p))^[f] (galoisActionTensor g x) = x :=
  co_ext q1 fun l => by
    rw [coordinate_frobenius_iterate, co_tmap_eq_map_co]
    exact frobenius_iterate_galois_eq_of_open_fixed hU (fun g hg => by rw [← co_tmap_eq_map_co, h g hg]) hg

end
end SemistableCompatibility.FrobeniusFixesInvariants
end
section

open scoped Matrix

namespace SemistableCompatibility.MatrixTensorPowerDerivation
open Matrix
variable {F : Type} [CommRing F] {n : ℕ}

theorem tensorPower_mul₄ (i : ℕ) (A B : Matrix (Fin n) (Fin n) F) : tpw i (A * B) = tpw i A * tpw i B := by
  ext I J
  simp only [tpw, mul_apply]
  rw [Finset.prod_univ_sum]
  simp only [Fintype.piFinset_univ, Finset.prod_mul_distrib]

theorem tensorPower_one_matrix (i : ℕ) : tpw i (1 : Matrix (Fin n) (Fin n) F) = 1 := by
  ext I J
  simp only [tpw, one_apply]
  by_cases h : I = J
  · subst h; simp
  · obtain ⟨k, hk⟩ := Function.ne_iff.1 h
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ k) (if_neg hk)

theorem tensorPower_map {F' : Type} [CommRing F'] (f : F →+* F') (i : ℕ) (A : Matrix (Fin n) (Fin n) F) :
    tpw i (A.map f) = (tpw i A).map f := by
  ext I J
  simp [tpw, map_prod]

theorem det_exp {s : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix (Fin s) ι F)
    (B : Matrix ι (Fin s) F) :
    (A * B).det = ∑ J : Fin s → ι, (∏ k, A k (J k)) * (B.submatrix J id).det := by
  have e : A * B = fun k => ∑ j, A k j • B j := by
    ext k l
    simp [mul_apply, Finset.sum_apply]
  rw [det, e]
  erw [(detRowAlternating (R := F) (n := Fin s)).toMultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  erw [(detRowAlternating (R := F) (n := Fin s)).toMultilinearMap.map_smul_univ]
  rfl

theorem minorsVanish_mul_mul {a b a' b' : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b] {s : ℕ}
    {M : Matrix a b F} (h : MinZ s M) (A : Matrix a' a F) (B : Matrix b b' F) : MinZ s (A * M * B) := by
  intro r c
  rw [show (A * M * B).submatrix r c = A.submatrix r id * (M * B.submatrix id c) by
    rw [← Matrix.mul_assoc, submatrix_mul _ _ _ _ _ Function.bijective_id, submatrix_mul _ _ _ _ _ Function.bijective_id]
    rfl, det_exp]
  refine Finset.sum_eq_zero fun J _ => ?_
  rw [show (M * B.submatrix id c).submatrix J id = M.submatrix J id * B.submatrix id c by
    rw [submatrix_mul _ _ _ _ _ Function.bijective_id]; rfl, ← det_transpose, transpose_mul, det_exp]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun K _ => mul_eq_zero_of_right _ ?_)
  rw [show (M.submatrix J id)ᵀ.submatrix K id = (M.submatrix J K)ᵀ from rfl, det_transpose]
  exact h J K

theorem tensorPower_mul_wedge (i : ℕ) (G : Matrix (Fin n) (Fin n) F) (x : (Fin i → Fin n) → F) :
    tpw (i + 1) G * wedgeMatrix i x = wedgeMatrix i (tpw i G *ᵥ x) * G := by
  ext I l
  have L : ∀ k : Fin (i + 1), ∑ J : Fin (i + 1) → Fin n, (∏ m, G (I m) (J m)) *
      ((-1) ^ (k : ℕ) * if J k = l then x (J ∘ k.succAbove) else 0) =
      (-1) ^ (k : ℕ) * (G (I k) l * ∑ K : Fin i → Fin n, (∏ j, G (I (k.succAbove j)) (K j)) * x K) := by
    intro k
    rw [← (Fin.insertNthEquiv (fun _ => Fin n) k).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.insertNthEquiv_apply, Fin.insertNth_apply_same,
      Fin.prod_univ_succAbove _ k, Fin.insertNth_apply_succAbove]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine (Finset.sum_eq_single l (fun a _ h => Finset.sum_eq_zero fun K _ => by simp [h])
      (by simp)).trans ?_
    refine Finset.sum_congr rfl fun K _ => ?_
    have e : (Fin.insertNthEquiv (fun _ => Fin n) k) (l, K) ∘ k.succAbove = K := funext fun j => by simp
    simp only [ite_true, e]
    ring
  simp only [mul_apply, wedgeMatrix, tpw]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [L, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [mulVec, dotProduct, tpw, Function.comp_apply, mul_ite, ite_mul, mul_zero, zero_mul]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, if_true]
  ring

theorem alt_perm (i : ℕ) (G : Matrix (Fin n) (Fin n) F) {x : (Fin i → Fin n) → F}
    (h : ∀ I (σ : Equiv.Perm (Fin i)), x (I ∘ σ) = (Equiv.Perm.sign σ : ℤ) • x I) (I : Fin i → Fin n)
    (σ : Equiv.Perm (Fin i)) : (tpw i G *ᵥ x) (I ∘ σ) = (Equiv.Perm.sign σ : ℤ) • (tpw i G *ᵥ x) I := by
  let e : (Fin i → Fin n) ≃ (Fin i → Fin n) :=
    ⟨fun J => J ∘ σ, fun J => J ∘ σ.symm, fun J => by ext; simp, fun J => by ext; simp⟩
  simp only [mulVec, dotProduct, tpw, Function.comp_apply]
  rw [Finset.smul_sum, ← e.sum_comp]
  refine Finset.sum_congr rfl fun J _ => ?_
  change (∏ k, G (I (σ k)) (J (σ k))) * x (J ∘ σ) = _
  rw [Equiv.prod_comp σ (fun k => G (I k) (J k)), h, mul_smul_comm]

theorem alternating_tensorPower_mulVec (h2 : ∀ z : F, z + z = 0 → z = 0) {i : ℕ} (G : Matrix (Fin n) (Fin n) F)
    {x : (Fin i → Fin n) → F} (hx : IsAlternatingTensor i x) : IsAlternatingTensor i (tpw i G *ᵥ x) := by
  refine ⟨fun I k k' hk e => h2 _ ?_, alt_perm i G hx.2⟩
  have e1 : I ∘ Equiv.swap k k' = I := funext fun m => by
    rw [Function.comp_apply, Equiv.swap_apply_def]
    split_ifs with a b
    · rw [a, e]
    · rw [b, e]
    · rfl
  have := alt_perm i G hx.2 I (Equiv.swap k k')
  rw [e1, Equiv.Perm.sign_swap hk, Units.val_neg, Units.val_one, neg_one_smul] at this
  rw [← sub_eq_zero.2 this]
  ring

theorem flagRelations_tensorPower (h2 : ∀ z : F, z + z = 0 → z = 0) (G G' : Matrix (Fin n) (Fin n) F) (hG : G * G' = 1)
    {x : ∀ i : Fin (n + 1), (Fin i → Fin n) → F} (hx : WedgeFlagRelations x) : WedgeFlagRelations (fun i => tpw i G *ᵥ x i) := by
  have W : ∀ (i : ℕ) (y : (Fin i → Fin n) → F), wedgeMatrix i (tpw i G *ᵥ y) = tpw (i + 1) G * wedgeMatrix i y * G' :=
    fun i y => by rw [tensorPower_mul_wedge, Matrix.mul_assoc, hG, Matrix.mul_one]
  refine ⟨fun i => alternating_tensorPower_mulVec h2 G (hx.1 i), fun i hi => ?_, fun i => ?_⟩
  · rw [W]; exact minorsVanish_mul_mul (hx.2.1 i hi) _ _
  · have e1 := W i (x i.castSucc)
    have e2 := W (i + 1) (x i.succ)
    change MinZ _ (fromRows (wedgeMatrix i (tpw i G *ᵥ x i.castSucc)) (wedgeMatrix (i + 1) (tpw (i + 1) G *ᵥ x i.succ)))
    rw [e1, e2, show fromRows (tpw (↑i + 1) G * wedgeMatrix (↑i) (x i.castSucc) * G')
        (tpw (↑i + 1 + 1) G * wedgeMatrix (↑i + 1) (x i.succ) * G') = fromBlocks (tpw (↑i + 1) G) 0 0
        (tpw (↑i + 1 + 1) G) * fromRows (wedgeMatrix i (x i.castSucc)) (wedgeMatrix (i + 1) (x i.succ)) * G' by
      rw [fromBlocks_mul_fromRows, fromRows_mul]; simp]
    exact minorsVanish_mul_mul (hx.2.2 i) _ _

theorem prod_erase {M : Type} [CommMonoid M] {i : ℕ} (f : Fin (i + 1) → M) (k : Fin (i + 1)) :
    ∏ x ∈ Finset.univ.erase k, f x = ∏ j : Fin i, f (k.succAbove j) := by
  rw [show Finset.univ.erase k = Finset.univ.map k.succAboveEmb by
    ext y; simp [Fin.exists_succAbove_eq_iff]]
  simp

theorem tensorPower_mul_tensorDerivation_apply (i : ℕ) (V M : Matrix (Fin n) (Fin n) F) (I J : Fin i → Fin n) :
    (tpw i V * tensorDerivation i M) I J = ∑ k, (V * M) (I k) (J k) * ∏ k' ∈ Finset.univ.erase k, V (I k') (J k') := by
  cases i with
  | zero => simp [tpw, tensorDerivation, mul_apply]
  | succ i =>
  simp only [mul_apply, tpw, tensorDerivation, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← (Fin.insertNthEquiv (fun _ => Fin n) k).sum_comp, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Fin.insertNthEquiv_apply, Fin.insertNth_apply_same, Fin.prod_univ_succAbove _ k,
    Fin.insertNth_apply_succAbove, prod_erase, Finset.prod_boole]
  rw [Finset.sum_eq_single (fun j => J (k.succAbove j))]
  · rw [if_pos]
    · ring
    · intro x hx
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq (Finset.ne_of_mem_erase hx)
      simp
  · intro L _ hL
    rw [if_neg]
    · simp
    · intro h
      refine hL (funext fun j => ?_)
      have := h (k.succAbove j) (by simp [Fin.succAbove_ne])
      rwa [Fin.insertNth_apply_succAbove] at this
  · simp

theorem tensorDerivation_map {F' : Type} [CommRing F'] (f : F →+* F') (i : ℕ) (A : Matrix (Fin n) (Fin n) F) :
    tensorDerivation i (A.map f) = (tensorDerivation i A).map f := by
  ext I J
  simp [tensorDerivation, map_sum, map_prod, apply_ite]

theorem tensorPower_inv_mul (i : ℕ) (V : GL (Fin n) F) : tpw i V⁻¹.val * tpw i V.val = 1 := by
  rw [← tensorPower_mul₄, ← Units.val_mul, inv_mul_cancel, Units.val_one, tensorPower_one_matrix]

theorem inv_fix (ψ : F →+* F) (V : GL (Fin n) F) (P : Matrix (Fin n) (Fin n) F) (hP : P * V.val.map ψ = V.val)
    (i : ℕ) (Y : (Fin i → Fin n) → F) (hY : tpw i P *ᵥ (fun s => ψ (Y s)) = Y) :
    (fun s => ψ ((tpw i V⁻¹.val *ᵥ Y) s)) = tpw i V⁻¹.val *ᵥ Y := by
  have e1 : V⁻¹.val.map ψ = V⁻¹.val * P := by
    have h1 : V.val.map ψ * V⁻¹.val.map ψ = 1 := by
      rw [← Matrix.map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.map_one _ (map_zero ψ) (map_one ψ)]
    calc V⁻¹.val.map ψ = V⁻¹.val * (P * V.val.map ψ) * V⁻¹.val.map ψ := by
          rw [hP, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
      _ = V⁻¹.val * P := by rw [Matrix.mul_assoc, Matrix.mul_assoc, h1, Matrix.mul_one]
  funext s
  rw [RingHom.map_mulVec, ← tensorPower_map, e1, tensorPower_mul₄, ← mulVec_mulVec]
  exact congrFun (congrArg (tpw i V⁻¹.val *ᵥ ·) hY) s

theorem eig_of (ψ : F →+* F) (V : GL (Fin n) F) (P Q : Matrix (Fin n) (Fin n) F)
    (hPQ : P * V.val.map ψ = V.val * Q) (i : ℕ) (z : (Fin i → Fin n) → F) (hz : ∀ s, ψ (z s) = z s) (lam : F)
    (hY : tpw i P *ᵥ (fun s => ψ ((tpw i V.val *ᵥ z) s)) = lam • (tpw i V.val *ᵥ z)) :
    tpw i Q *ᵥ z = lam • z := by
  have e : (fun s => ψ ((tpw i V.val *ᵥ z) s)) = tpw i (V.val.map ψ) *ᵥ z := by
    funext s
    rw [RingHom.map_mulVec, tensorPower_map]
    exact congrArg (fun w => ((tpw i V.val).map ψ *ᵥ w) s) (funext hz)
  rw [e, mulVec_mulVec, ← tensorPower_mul₄, hPQ, tensorPower_mul₄, ← mulVec_mulVec] at hY
  have := congrArg (tpw i V⁻¹.val *ᵥ ·) hY
  simp only [mulVec_mulVec, tensorPower_inv_mul, one_mulVec, mulVec_smul] at this
  rwa [← Matrix.mul_assoc, tensorPower_inv_mul, Matrix.one_mul] at this

theorem derivative_tensorPower (V N : Matrix (Fin n) (Fin n) (Polynomial F))
    (hN : V.map (fun f => -Polynomial.derivative f) = V * N) (i : ℕ) (I J : Fin i → Fin n) :
    Polynomial.derivative (tpw i V I J) = -(tpw i V * tensorDerivation i N) I J := by
  rw [tensorPower_mul_tensorDerivation_apply, tpw, Polynomial.derivative_prod_finset, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have := congrFun (congrFun hN (I k)) (J k)
  simp only [map_apply] at this
  rw [← this]
  ring

theorem mono_of (V : GL (Fin n) (Polynomial F)) (N : Matrix (Fin n) (Fin n) (Polynomial F))
    (hN : V.val.map (fun f => -Polynomial.derivative f) = V.val * N) (i : ℕ) (z : (Fin i → Fin n) → F)
    (hz : ∀ s, Polynomial.derivative ((tpw i V.val *ᵥ (fun s => Polynomial.C (z s))) s) = 0) :
    tensorDerivation i N *ᵥ (fun s => Polynomial.C (z s)) = 0 := by
  have e : tpw i V.val *ᵥ (tensorDerivation i N *ᵥ (fun s => Polynomial.C (z s))) = 0 := by
    funext s
    have := hz s
    simp only [mulVec, dotProduct, map_sum, Polynomial.derivative_mul, Polynomial.derivative_C, mul_zero,
      add_zero, derivative_tensorPower _ _ hN] at this
    rw [mulVec_mulVec, Pi.zero_apply, ← neg_eq_zero, ← this]
    simp [mulVec, dotProduct, Finset.sum_neg_distrib]
  have := congrArg (tpw i V⁻¹.val *ᵥ ·) e
  simp only [mulVec_mulVec, mulVec_zero] at this
  rwa [← Matrix.mul_assoc, tensorPower_inv_mul, Matrix.one_mul] at this

end SemistableCompatibility.MatrixTensorPowerDerivation
end
section

open scoped TensorProduct Matrix
open Polynomial

namespace SemistableCompatibility.WeilDeligneFrobeniusDescent
open PadicHodge PadicHodge.Z PadicHodge.W Matrix SemistableCompatibility.MatrixTensorPowerDerivation
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem psiX_frobenius_iterate (k : ℕ) (x : Qp p ⊗[ℤ_[p]] Bst p) : ΨX ((algClosureTensorMap φS)^[k] x) = (⇑φX)^[k] (ΨX x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ΨX_φ, ih, Function.iterate_succ_apply']

theorem frobenius_iterate_C (k : ℕ) (a : TT p) : (⇑φX)^[k] (C a) = C ((frobeniusTensor (p := p))^[k] a) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, φX_C, Function.iterate_succ_apply']

theorem weilDeligne_exists_frobenius_basis {H : Subgroup (Γ p)} {ρ : LRep p n} {r N} (h : IsWeilDeligneRepOf H ρ r N) :
    ∃ (H' : Subgroup (Γ p)) (V : GL (Fin n) (TT p)[X]),
    IsOpen (H' : Set (Γ p)) ∧ H' ≤ H ∧ (∀ g ∈ H', acT σX ρ g V.val = V.val) ∧
    V.val.map (fun f => -derivative f) = V.val * N.map (algebraMap _ _) ∧
    ∀ g ∈ H, ∀ a b, Deg g a b → (acT σX ρ g V.val).map (⇑φX)^[b] =
      V.val.map (⇑φX)^[a] * (r g).map (algebraMap _ _) := by
  obtain ⟨-, H', W, h1, h2, h3, h4, h5⟩ := h
  refine ⟨H', GeneralLinearGroup.map ΨX.toRingHom W, h1, h2, fun g hg => ?_, ?_, fun g hg a b hd => ?_⟩
  · exact (ac_Ψ g _).trans (congrArg (·.map ΨX) (h3 g hg))
  · have := congrArg (·.map ΨX) h4
    simp only [Matrix.map_mul, Matrix.map_map, Function.comp_def, AlgHom.commutes, ΨX_N] at this
    exact this
  · have := congrArg (·.map ΨX) (h5 g hg a b hd)
    simp only [Matrix.map_mul, Matrix.map_map, Function.comp_def, AlgHom.commutes, psiX_frobenius_iterate] at this
    change (acT σX ρ g (W.val.map ΨX)).map (⇑φX)^[b] = (W.val.map ΨX).map (⇑φX)^[a] * _
    rw [ac_Ψ, Matrix.map_map, Matrix.map_map]
    exact this

theorem descend {H : Subgroup (Γ p)} {ρ : LRep p n} {r N} (hW : IsWeilDeligneRepOf H ρ r N) (f : ℕ) (a : Fin (n + 1) → Qp p)
    (y : ∀ i : Fin (n + 1), (Fin i → Fin n) → TT p)
    (hy1 : ∀ i : Fin (n + 1), ∀ g ∈ H, (tpw i (ρ g).val).map (algebraMap (Qp p) (TT p)) *ᵥ (fun s => galoisActionTensor g (y i s)) = y i)
    (hy2 : ∀ (i : Fin (n + 1)) s, (frobeniusTensor (p := p))^[f] (y i s) = algebraMap _ _ (a i) * y i s) :
    ∃ (U : Subgroup (Γ p)) (V0 : GL (Fin n) (TT p)) (c : ∀ i : Fin (n + 1), (Fin i → Fin n) → TT p),
      IsOpen (U : Set (Γ p)) ∧ (∀ (i : Fin (n + 1)) s, ∀ g ∈ U, galoisActionTensor g (c i s) = c i s) ∧ (∀ i : Fin (n + 1), y i = tpw i V0.val *ᵥ c i) ∧
      (∀ i : Fin (n + 1), (tensorDerivation i N).map (algebraMap (Qp p) (TT p)) *ᵥ c i = 0) ∧
      (∀ i : Fin (n + 1), ∀ g ∈ H, Deg g 0 0 → (tpw i (r g)).map (algebraMap (Qp p) (TT p)) *ᵥ c i = c i) ∧
      (∀ i : Fin (n + 1), ∀ g ∈ H, Deg g 0 f →
        (tpw i (r g)).map (algebraMap (Qp p) (TT p)) *ᵥ c i = algebraMap (Qp p) (TT p) (a i) • c i) := by
  obtain ⟨H', V, hH', le, h3, h4, h5⟩ := weilDeligne_exists_frobenius_basis hW
  have Cmv : ∀ {i : ℕ} (M : Matrix (Fin i → Fin n) (Fin i → Fin n) (TT p)) (v : (Fin i → Fin n) → TT p),
      (fun s => C ((M *ᵥ v) s)) = M.map C *ᵥ (fun s => C (v s)) := fun M v =>
    funext fun s => RingHom.map_mulVec _ _ _ _
  have tA : ∀ (i : ℕ) (M : Matrix (Fin n) (Fin n) (Qp p)), tpw i (M.map (algebraMap (Qp p) (TT p)[X])) =
      ((tpw i M).map (algebraMap (Qp p) (TT p))).map C := fun i M => by rw [Z.map_algebraMap_polynomial_eq_map_C, tensorPower_map, tensorPower_map]
  have Cinj : ∀ {i : ℕ} {v w : (Fin i → Fin n) → TT p}, (fun s => C (v s)) = (fun s => C (w s)) → v = w :=
    fun h => funext fun s => C_injective (congrFun h s)
  have hY : ∀ (i : Fin (n + 1)), ∀ g ∈ H, tpw i ((ρ g).val.map (algebraMap (Qp p) (TT p)[X])) *ᵥ
      (fun s => (σX g).toRingHom (C (y i s))) = fun s => C (y i s) := fun i g hg => by
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, σX_C]
    rw [tA, ← Cmv, hy1 i g hg]
  let ct : ∀ i : Fin (n + 1), (Fin i → Fin n) → (TT p)[X] := fun i => tpw i V⁻¹.val *ᵥ fun s => C (y i s)
  have inv : ∀ i s, ∀ g ∈ H', σX g (ct i s) = ct i s := fun i s g hg =>
    congrFun (inv_fix (σX g).toRingHom V _ (h3 g hg) i _ (hY i g (le hg))) s
  let c : ∀ i : Fin (n + 1), (Fin i → Fin n) → TT p := fun i s => (ct i s).coeff 0
  have hc : ∀ i, ct i = fun s => C (c i s) := fun i => funext fun s => X_inv hH' (inv i s)
  have cinv : ∀ i s, ∀ g ∈ H', galoisActionTensor g (c i s) = c i s := fun i s g hg => C_injective (by
    rw [← σX_C, ← congrFun (hc i) s]; exact inv i s g hg)
  have hYc : ∀ i, (fun s => C (y i s)) = tpw i V.val *ᵥ fun s => C (c i s) := fun i => by
    rw [← hc, mulVec_mulVec, ← tensorPower_mul₄, ← Units.val_mul, mul_inv_cancel, Units.val_one, tensorPower_one_matrix, one_mulVec]
  refine ⟨H', GeneralLinearGroup.map (evalRingHom 0) V, c, hH', cinv, fun i => ?_, fun i => ?_, ?_, ?_⟩
  · funext s
    have e := congrArg (evalRingHom 0) (congrFun (hYc i) s)
    rw [RingHom.map_mulVec, coe_evalRingHom, eval_C] at e
    rw [e]
    change _ = (tpw i (V.val.map (evalRingHom 0)) *ᵥ c i) s
    rw [tensorPower_map]
    exact congrArg (fun w => (_ *ᵥ w) s) (funext fun s => by simp)
  · have m := mono_of V (N.map (algebraMap (Qp p) (TT p)[X])) h4 i (c i)
      (fun s => by rw [← congrFun (hYc i) s, derivative_C])
    rw [Z.map_algebraMap_polynomial_eq_map_C, tensorDerivation_map, ← Cmv] at m
    rw [← tensorDerivation_map]
    exact funext fun s => C_injective (by simpa using congrFun m s)
  · intro i g hg hd
    have hPQ : (ρ g).val.map (algebraMap (Qp p) (TT p)[X]) * V.val.map (σX g).toRingHom =
        V.val * (r g).map (algebraMap (Qp p) (TT p)[X]) := by
      have := h5 g hg 0 0 hd
      simp only [Function.iterate_zero] at this
      exact this
    have E := eig_of (σX g).toRingHom V _ _ hPQ i (fun s => C (c i s))
      (fun s => by simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, σX_C, inertia_fixes_tensor_of_subgroup_fixes hH' (cinv i s) hd]) 1
      (by rw [← hYc i, one_smul]; exact hY i g hg)
    rw [one_smul, tA, ← Cmv] at E
    exact Cinj E
  · intro i g hg hd
    let Φ : (TT p)[X] →ₐ[Qp p] (TT p)[X] := φX ^ f
    have hΦ : ⇑Φ = (⇑φX)^[f] := AlgHom.coe_pow φX f
    let Ψ : TT p →ₐ[Qp p] TT p := frobeniusTensor ^ f
    have hΨ : ⇑Ψ = (⇑(frobeniusTensor (p := p)))^[f] := AlgHom.coe_pow _ f
    have hPQ : (ρ g).val.map (algebraMap (Qp p) (TT p)[X]) * V.val.map (Φ.comp (σX g)).toRingHom =
        V.val * (r g).map (algebraMap (Qp p) (TT p)[X]) := by
      have := h5 g hg 0 f hd
      rw [Function.iterate_zero, Matrix.map_id, ← hΦ] at this
      rw [← this]
      refine Matrix.ext fun j k => ?_
      simp only [acT, Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul, AlgHom.commutes,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.comp_apply]
    have hz : ∀ s, (Φ.comp (σX g)).toRingHom (C (c i s)) = C (c i s) := fun s => by
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.comp_apply, σX_C, hΦ, frobenius_iterate_C]
      rw [FrobeniusFixesInvariants.frobenius_iterate_comp_fixes_invariant hH' (cinv i s) hd]
    have k1 : ∀ s, (frobeniusTensor (p := p))^[f] (y i s) = ((tpw i (ρ g).val).map (algebraMap (Qp p) (TT p)) *ᵥ
        fun s => (frobeniusTensor (p := p))^[f] (galoisActionTensor g (y i s))) s := fun s => by
      conv_lhs => rw [← hy1 i g hg]
      rw [← hΨ]
      change (Ψ : TT p →+* TT p) _ = _
      rw [RingHom.map_mulVec]
      have e1 : ((tpw i (ρ g).val).map (algebraMap (Qp p) (TT p))).map (Ψ : TT p →+* TT p) =
          (tpw i (ρ g).val).map (algebraMap (Qp p) (TT p)) := Matrix.ext fun j k => by
        simp only [Matrix.map_apply, RingHom.coe_coe, AlgHom.commutes]
      rw [e1]
      simp only [Function.comp_def, RingHom.coe_coe, hΨ]
    have E := eig_of (Φ.comp (σX g)).toRingHom V _ _ hPQ i (fun s => C (c i s)) hz (C (algebraMap _ _ (a i)))
      (by
        rw [← hYc i]
        funext s
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.comp_apply, σX_C, hΦ, frobenius_iterate_C, Pi.smul_apply,
          smul_eq_mul]
        rw [← map_mul, ← hy2, k1, tA, ← Cmv])
    rw [tA, ← Cmv] at E
    refine Cinj (E.trans (funext fun s => ?_))
    simp

end
end SemistableCompatibility.WeilDeligneFrobeniusDescent
end
section

open scoped Matrix

namespace SemistableCompatibility.FlagRelationProjection
open Matrix
variable {K T : Type} [Field K] [CommRing T] [Algebra K T] (e : T)

def IsEigenvalueOn (x : T) (q : K) : Prop := e * x = algebraMap K T q * e

variable {e}

theorem rl_unique (he : e ≠ 0) {x : T} {q q' : K} (h : IsEigenvalueOn e x q) (h' : IsEigenvalueOn e x q') : q = q' := by
  by_contra hq
  have : algebraMap K T (q - q') * e = 0 := by rw [map_sub, sub_mul, ← h, ← h', sub_self]
  rw [← Algebra.smul_def, smul_eq_zero] at this
  exact this.elim (fun h => hq (sub_eq_zero.1 h)) he

theorem isEigenvalueOn_eq_zero (he : e ≠ 0) {x : T} {q : K} (h : IsEigenvalueOn e x q) (hx : x = 0) : q = 0 :=
  rl_unique he h (by rw [IsEigenvalueOn, hx]; simp)

theorem isEigenvalueOn_algebraMap (q : K) : IsEigenvalueOn e (algebraMap K T q) q := mul_comm _ _

theorem isEigenvalueOn_add {x x' : T} {q q' : K} (h : IsEigenvalueOn e x q) (h' : IsEigenvalueOn e x' q') : IsEigenvalueOn e (x + x') (q + q') := by
  rw [IsEigenvalueOn, mul_add, h, h', map_add, add_mul]

theorem isEigenvalueOn_mul {x x' : T} {q q' : K} (h : IsEigenvalueOn e x q) (h' : IsEigenvalueOn e x' q') : IsEigenvalueOn e (x * x') (q * q') := by
  rw [IsEigenvalueOn, ← mul_assoc, h, mul_assoc, h', map_mul]; ring

theorem isEigenvalueOn_sum {ι : Type} (s : Finset ι) {x : ι → T} {q : ι → K} (h : ∀ i, IsEigenvalueOn e (x i) (q i)) :
    IsEigenvalueOn e (∑ i ∈ s, x i) (∑ i ∈ s, q i) := by
  rw [IsEigenvalueOn, Finset.mul_sum, map_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => h i

theorem isEigenvalueOn_prod {ι : Type} (s : Finset ι) {x : ι → T} {q : ι → K} (h : ∀ i, IsEigenvalueOn e (x i) (q i)) :
    IsEigenvalueOn e (∏ i ∈ s, x i) (∏ i ∈ s, q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [IsEigenvalueOn, mul_comm]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha]; exact isEigenvalueOn_mul (h a) ih

theorem isEigenvalueOn_intCast (z : ℤ) : IsEigenvalueOn e (z : T) (z : K) := by
  rw [show (z : T) = algebraMap K T (z : K) by simp]; exact isEigenvalueOn_algebraMap _

theorem isEigenvalueOn_det {s : Type} [Fintype s] [DecidableEq s] {M : Matrix s s T} {M' : Matrix s s K}
    (h : ∀ a b, IsEigenvalueOn e (M a b) (M' a b)) : IsEigenvalueOn e M.det M'.det := by
  rw [det_apply', det_apply']
  exact isEigenvalueOn_sum _ fun σ => isEigenvalueOn_mul (isEigenvalueOn_intCast _) (isEigenvalueOn_prod _ fun i => h _ _)

theorem isEigenvalueOn_mulVec {ι : Type} [Fintype ι] (M : Matrix ι ι K) {v : ι → T} {w : ι → K} (h : ∀ j, IsEigenvalueOn e (v j) (w j))
    (s : ι) : IsEigenvalueOn e ((M.map (algebraMap K T) *ᵥ v) s) ((M *ᵥ w) s) :=
  isEigenvalueOn_sum _ fun j => isEigenvalueOn_mul (isEigenvalueOn_algebraMap _) (h j)

theorem mulVec_eq_smul_of_isEigenvalueOn (he : e ≠ 0) {ι : Type} [Fintype ι] (M : Matrix ι ι K) {v : ι → T} {w : ι → K}
    (h : ∀ j, IsEigenvalueOn e (v j) (w j)) (lam : K) (hv : M.map (algebraMap K T) *ᵥ v = algebraMap K T lam • v) :
    M *ᵥ w = lam • w := funext fun s => rl_unique he (isEigenvalueOn_mulVec M h s) (by
  rw [hv]; exact isEigenvalueOn_mul (isEigenvalueOn_algebraMap lam) (h s))

theorem isEigenvalueOn_wedge {n i : ℕ} {x : (Fin i → Fin n) → T} {x' : (Fin i → Fin n) → K} (h : ∀ I, IsEigenvalueOn e (x I) (x' I))
    (I l) : IsEigenvalueOn e (wedgeMatrix i x I l) (wedgeMatrix i x' I l) := by
  refine isEigenvalueOn_sum _ fun k => isEigenvalueOn_mul (by simpa using isEigenvalueOn_intCast (e := e) ((-1) ^ (k : ℕ))) ?_
  split_ifs
  · exact h _
  · simpa using isEigenvalueOn_intCast (e := e) 0

theorem minorsVanish_of_isEigenvalueOn (he : e ≠ 0) {a b : Type} [DecidableEq a] {s : ℕ} {M : Matrix a b T} {M' : Matrix a b K}
    (h : ∀ i j, IsEigenvalueOn e (M i j) (M' i j)) (hM : MinZ s M) : MinZ s M' := fun r c =>
  isEigenvalueOn_eq_zero he (isEigenvalueOn_det fun _ _ => h _ _) (hM r c)

theorem flagRelations_of_isEigenvalueOn (he : e ≠ 0) {n : ℕ} {x : ∀ i : Fin (n + 1), (Fin i → Fin n) → T}
    {x' : ∀ i : Fin (n + 1), (Fin i → Fin n) → K} (h : ∀ i I, IsEigenvalueOn e (x i I) (x' i I)) (hx : WedgeFlagRelations x) :
    WedgeFlagRelations x' := by
  refine ⟨fun i => ⟨fun I k k' hk e' => isEigenvalueOn_eq_zero he (h i I) ((hx.1 i).1 I k k' hk e'),
    fun I σ => rl_unique he (h i _) ?_⟩, fun i hi => minorsVanish_of_isEigenvalueOn he (isEigenvalueOn_wedge (h i)) (hx.2.1 i hi),
    fun i => minorsVanish_of_isEigenvalueOn he (fun a b => ?_) (hx.2.2 i)⟩
  · rw [(hx.1 i).2 I σ, zsmul_eq_mul, zsmul_eq_mul]; exact isEigenvalueOn_mul (isEigenvalueOn_intCast _) (h i I)
  · rcases a with a | a
    · exact isEigenvalueOn_wedge (h i.castSucc) a b
    · exact isEigenvalueOn_wedge (h i.succ) a b

end SemistableCompatibility.FlagRelationProjection
end
section

open scoped Matrix

namespace SemistableCompatibility.FrobeniusIterateProjection
open PadicHodge PadicHodge.Z PadicHodge.W Matrix SemistableCompatibility.FlagRelationProjection
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem frobeniusTensor_iterate_of_eigenvector (q : Qp p) (z : TT p) (hz : frobeniusTensor z = algebraMap _ _ q * z) (k : ℕ) :
    (frobeniusTensor (p := p))^[k] z = algebraMap _ _ (q ^ k) * z := by
  induction k with
  | zero => rw [pow_zero, map_one, one_mul]; rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, map_mul, AlgHom.commutes, hz, pow_succ, map_mul]; ring

theorem proj (hF : T.OpenSubgroupInvariantsStructure p) {U : Subgroup (Γ p)} (hU : IsOpen (U : Set (Γ p)))
    (c : ∀ i : Fin (n + 1), (Fin i → Fin n) → TT p)
    (hc : ∀ (i : Fin (n + 1)) s, ∀ g ∈ U, galoisActionTensor g (c i s) = c i s)
    (V0 : GL (Fin n) (TT p)) (y : ∀ i : Fin (n + 1), (Fin i → Fin n) → TT p)
    (hy : ∀ i : Fin (n + 1), y i = tpw i V0.val *ᵥ c i) (b : Fin (n + 1) → Qp p) (hb : ∀ i, b i ≠ 0)
    (hφ : ∀ (i : Fin (n + 1)) s, frobeniusTensor (y i s) = algebraMap _ _ (b i) * y i s) (hy0 : ∀ i, y i ≠ 0) :
    ∃ e : TT p, e ≠ 0 ∧ ∃ c' : ∀ i : Fin (n + 1), (Fin i → Fin n) → Qp p,
      (∀ (i : Fin (n + 1)) s, IsEigenvalueOn e (c i s) (c' i s)) ∧ ∀ i, c' i ≠ 0 := by
  obtain ⟨f, ε, hco, -, -, htr, hsp⟩ := hF U hU
  have key : ∀ x : TT p, (∀ g ∈ U, galoisActionTensor g x = x) → ∃ q, IsEigenvalueOn (ε 0) x q := fun x hx => by
    obtain ⟨a, rfl⟩ := hsp x hx
    refine ⟨a 0, ?_⟩
    rw [IsEigenvalueOn, Finset.mul_sum, Finset.sum_eq_single 0]
    · rw [mul_left_comm, (hco.idem 0).eq]
    · intro j _ hj
      rw [mul_left_comm, hco.ortho (Ne.symm hj), mul_zero]
    · simp
  choose c' hc' using fun (i : Fin (n + 1)) s => key (c i s) (hc i s)
  have ney : ∀ i, ∃ s, ε 0 * y i s ≠ 0 := fun i => by
    by_contra hne
    simp only [not_exists, not_not] at hne
    refine hy0 i (funext fun s => ?_)
    have h1 : ∀ j, ε j * y i s = 0 := fun j => by
      obtain ⟨k, hk⟩ := htr 0 j
      have := congrArg (⇑(frobeniusTensor (p := p) ^ k)) (hne s)
      rw [map_mul, map_zero, AlgHom.coe_pow, hk, frobeniusTensor_iterate_of_eigenvector _ _ (hφ i s), mul_left_comm, ← Algebra.smul_def,
        smul_eq_zero] at this
      exact this.resolve_left (pow_ne_zero _ (hb i))
    rw [← one_mul (y i s), ← hco.complete, Finset.sum_mul]
    exact Finset.sum_eq_zero fun j _ => h1 j
  obtain ⟨s0, hs0⟩ := ney 0
  refine ⟨ε 0, fun h => hs0 (by rw [h, zero_mul]), c', hc', fun i h0 => ?_⟩
  obtain ⟨s, hs⟩ := ney i
  apply hs
  rw [hy i]
  simp only [mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_eq_zero fun J _ => ?_
  rw [mul_left_comm, hc' i J, congrFun h0 J]
  simp

end
end SemistableCompatibility.FrobeniusIterateProjection
end
section

open scoped Matrix

namespace SemistableCompatibility.PeriodFlagArgument
open PadicHodge PadicHodge.Z PadicHodge.W Matrix SemistableCompatibility.MatrixTensorPowerDerivation SemistableCompatibility.FlagRelationProjection
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem two_TT (z : TT p) (h : z + z = 0) : z = 0 := by
  have u : IsUnit (2 : TT p) := by
    have := (IsUnit.mk0 (2 : Qp p) two_ne_zero).map (algebraMap (Qp p) (TT p))
    rwa [map_ofNat] at this
  rw [← two_mul] at h
  exact u.mul_right_eq_zero.1 h

theorem flag_arg (hFS : SemistableCompatibility.T.OpenSubgroupInvariantsStructure p) (hFA : SemistableCompatibility.T.WedgeFlagLinearAlgebra) {H : Subgroup (Γ p)} {ρ : LRep p n}
    {r : Γ p → Matrix (Fin n) (Fin n) (Qp p)} {N : Matrix (Fin n) (Fin n) (Qp p)} (hW : IsWeilDeligneRepOf H ρ r N)
    (hunit : ∀ g ∈ H, InWeilGroup g → IsUnit (r g)) (f : ℕ) (a b : Fin (n + 1) → Qp p) (hb : ∀ i, b i ≠ 0)
    (hba : ∀ i, b i ^ f = a i) (y : ∀ i : Fin (n + 1), (Fin i → Fin n) → TT p) (hy0 : ∀ i, y i ≠ 0)
    (hy1 : ∀ i : Fin (n + 1), ∀ g ∈ H,
      (tpw i (ρ g).val).map (algebraMap (Qp p) (TT p)) *ᵥ (fun s => galoisActionTensor g (y i s)) = y i)
    (hφ : ∀ (i : Fin (n + 1)) s, frobeniusTensor (y i s) = algebraMap _ _ (b i) * y i s) (hfl : WedgeFlagRelations y) :
    (∃ Y : GL (Fin n) (Qp p), ∀ g ∈ H, Deg g 0 0 →
      (Y⁻¹.val * r g * Y.val).BlockTriangular id ∧ ∀ j : Fin n, (Y⁻¹.val * r g * Y.val) j j = 1) ∧
    ∃ Y : GL (Fin n) (Qp p),
      (∀ g ∈ H, Deg g 0 f → (Y⁻¹.val * r g * Y.val).BlockTriangular id ∧
        ∀ j : Fin n, a j.castSucc * (Y⁻¹.val * r g * Y.val) j j = a j.succ) ∧
      (Y⁻¹.val * N * Y.val).BlockTriangular id ∧ ∀ j, (Y⁻¹.val * N * Y.val) j j = 0 := by
  obtain ⟨U, V0, c, hU, cinv, hyc, htdr, hine, hfro⟩ := WeilDeligneFrobeniusDescent.descend hW f a y hy1
    (fun i s => by rw [FrobeniusIterateProjection.frobeniusTensor_iterate_of_eigenvector _ _ (hφ i s), hba])
  obtain ⟨e, he, c', hrel, hc0⟩ := FrobeniusIterateProjection.proj hFS hU c cinv V0 y hyc b hb hφ hy0
  have hcy : ∀ i : Fin (n + 1), c i = tpw i V0⁻¹.val *ᵥ y i := fun i => by
    rw [hyc i, mulVec_mulVec, tensorPower_inv_mul, one_mulVec]
  have hflc : WedgeFlagRelations c := by
    have := flagRelations_tensorPower two_TT V0⁻¹.val V0.val (by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]) hfl
    simpa only [← hcy] using this
  have hfl' : WedgeFlagRelations c' := flagRelations_of_isEigenvalueOn he (fun i I => hrel i I) hflc
  have hN' : ∀ i : Fin (n + 1), tensorDerivation i N *ᵥ c' i = 0 := fun i => by
    have := mulVec_eq_smul_of_isEigenvalueOn he (tensorDerivation i N) (hrel i) 0 (by rw [htdr i, map_zero, zero_smul])
    rwa [zero_smul] at this
  have hdet : ∀ g ∈ H, InWeilGroup g → IsUnit (r g).det := fun g hg hw =>
    (Matrix.isUnit_iff_isUnit_det _).1 (hunit g hg hw)
  constructor
  · obtain ⟨Y, hY, -⟩ := hFA (Qp p) n c' {T | ∃ g ∈ H, Deg g 0 0 ∧ r g = T} (fun _ _ => 1) N hc0 hfl'
      (by rintro _ ⟨g, hg, hd, rfl⟩; exact hdet g hg ⟨0, 0, hd⟩)
      (by
        rintro _ ⟨g, hg, hd, rfl⟩ i
        rw [one_smul]
        have := mulVec_eq_smul_of_isEigenvalueOn he (tpw i (r g)) (hrel i) 1 (by rw [hine i g hg hd, map_one, one_smul])
        rwa [one_smul] at this) hN'
    refine ⟨Y, fun g hg hd => ?_⟩
    obtain ⟨h1, h2⟩ := hY (r g) ⟨g, hg, hd, rfl⟩
    exact ⟨h1, fun j => by simpa using h2 j⟩
  · obtain ⟨Y, hY, hN⟩ := hFA (Qp p) n c' {T | ∃ g ∈ H, Deg g 0 f ∧ r g = T} (fun _ => a) N hc0 hfl'
      (by rintro _ ⟨g, hg, hd, rfl⟩; exact hdet g hg ⟨0, f, hd⟩)
      (by
        rintro _ ⟨g, hg, hd, rfl⟩ i
        exact mulVec_eq_smul_of_isEigenvalueOn he (tpw i (r g)) (hrel i) (a i) (hfro i g hg hd)) hN'
    exact ⟨Y, fun g hg hd => hY (r g) ⟨g, hg, hd, rfl⟩, hN⟩

end
end SemistableCompatibility.PeriodFlagArgument
end
section

open scoped Matrix

namespace SemistableCompatibility.UnipotentInertiaTrivial
open Matrix
noncomputable section

theorem nil_upper {F : Type} [CommRing F] {n : ℕ} (N : Matrix (Fin n) (Fin n) F)
    (h : ∀ i j, j ≤ i → N i j = 0) : ∀ k (i j : Fin n), (j : ℕ) < i + k → (N ^ k) i j = 0 := by
  intro k
  induction k with
  | zero => intro i j hij; rw [pow_zero, one_apply_ne (fun e => by subst e; omega)]
  | succ k ih =>
    intro i j hij
    rw [pow_succ, mul_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hl : (l : ℕ) < i + k
    · rw [ih i l hl, zero_mul]
    · rw [h l j (by rw [Fin.le_iff_val_le_val]; omega), mul_zero]

theorem uni_one {F : Type} [Field F] [CharZero F] {n : ℕ} (M : Matrix (Fin n) (Fin n) F)
    (h1 : M.BlockTriangular id) (h2 : ∀ j, M j j = 1) (m : ℕ) (hm : 0 < m) (h3 : M ^ m = 1) : M = 1 := by
  set N := M - 1 with hNd
  have hN : ∀ i j, j ≤ i → N i j = 0 := fun i j hij => by
    rcases hij.lt_or_eq with hij | rfl
    · rw [hNd, Matrix.sub_apply, h1 hij, one_apply_ne hij.ne', sub_zero]
    · rw [hNd, Matrix.sub_apply, h2, one_apply_eq, sub_self]
  have nil : N ^ n = 0 := by
    ext i j
    rw [nil_upper N hN n i j (by omega), Matrix.zero_apply]
  have hM : M = 1 + N := by rw [hNd]; abel
  by_contra hne
  have hN0 : N ≠ 0 := fun h => hne (by rw [hM, h, add_zero])
  have ex : ∃ k, N ^ k = 0 := ⟨n, nil⟩
  classical
  set k0 := Nat.find ex with hk0
  have hk0z : N ^ k0 = 0 := Nat.find_spec ex
  have hk1 : 2 ≤ k0 := by
    by_contra hlt
    interval_cases h : k0
    · rw [pow_zero] at hk0z
      exact hN0 (by rw [← mul_one N, hk0z, mul_zero])
    · rw [pow_one] at hk0z; exact hN0 hk0z
  obtain ⟨j, hj⟩ : ∃ j, k0 = j + 2 := ⟨k0 - 2, by omega⟩
  have hj1 : N ^ (j + 1) ≠ 0 := Nat.find_min ex (by omega)
  have hj2 : N ^ (j + 2) = 0 := hj ▸ hk0z
  have key : ∀ l : ℕ, N ^ j * (1 + N) ^ l = N ^ j + (l : F) • N ^ (j + 1) := by
    intro l
    induction l with
    | zero => simp
    | succ l ih =>
      rw [pow_succ, ← mul_assoc, ih]
      simp only [add_mul, mul_add, mul_one, smul_mul_assoc, ← pow_succ, hj2, smul_zero, add_zero]
      push_cast
      rw [add_smul, one_smul]
      abel
  have := key m
  rw [← hM, h3, mul_one, left_eq_add, smul_eq_zero] at this
  exact this.elim (fun h => hm.ne' (by exact_mod_cast h)) hj1

section
open PadicHodge
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem deg_mul {g h : Γ p} (hg : Deg g 0 0) (hh : Deg h 0 0) : Deg (g * h) 0 0 := by
  intro x hx
  have h1 := hh x hx
  have h2 := hg (h x) (by rw [norm_gal]; exact hx)
  simp only [pow_zero, pow_one] at h1 h2 ⊢
  rw [AlgEquiv.mul_apply, show g (h x) - x = (g (h x) - h x) + (h x - x) by ring]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h2 h1)

theorem deg_pow {g : Γ p} (hg : Deg g 0 0) (k : ℕ) : Deg (g ^ (k + 1)) 0 0 := by
  induction k with
  | zero => rwa [zero_add, pow_one]
  | succ k ih => rw [pow_succ]; exact deg_mul ih hg

theorem fin_pow {U : Subgroup (Γ p)} (hU : IsOpen (U : Set (Γ p))) (g : Γ p) : ∃ m, 0 < m ∧ g ^ m ∈ U := by
  have := U.quotient_finite_of_isOpen hU
  have : U.FiniteIndex := U.finiteIndex_of_finite_quotient
  exact ⟨U.normalCore.index, Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero,
    U.normalCore_le (U.normalCore.pow_index_mem g)⟩

theorem inertia_trivial_of_unipotent (hW : SemistableCompatibility.T.WeilDeligneLaws p) {H : Subgroup (Γ p)} {ρ : LRep p n}
    {r : Γ p → Matrix (Fin n) (Fin n) (Qp p)} {N : Matrix (Fin n) (Fin n) (Qp p)} (hwd : IsWeilDeligneRepOf H ρ r N)
    (Y : GL (Fin n) (Qp p)) (hY : ∀ g ∈ H, Deg g 0 0 →
      (Y⁻¹.val * r g * Y.val).BlockTriangular id ∧ ∀ j : Fin n, (Y⁻¹.val * r g * Y.val) j j = 1) :
    ∀ g ∈ H, Deg g 0 0 → r g = 1 := by
  obtain ⟨-, -, hmul, -, U, hU, hU1⟩ := hW.str _ _ _ _ _ hwd
  intro g hg hd
  obtain ⟨m, hm, hgm⟩ := fin_pow hU g
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hp : ∀ l : ℕ, r (g ^ (l + 1)) = r g ^ (l + 1) := by
    intro l
    induction l with
    | zero => rw [zero_add, pow_one, pow_one]
    | succ l ih =>
      rw [pow_succ g, hmul _ (H.pow_mem hg _) _ hg ⟨0, 0, deg_pow hd l⟩ ⟨0, 0, hd⟩, ih, ← pow_succ]
  have h1 : r g ^ (k + 1) = 1 := by rw [← hp]; exact hU1 _ hgm (H.pow_mem hg _) (deg_pow hd k)
  have hconj : ∀ l : ℕ, (Y⁻¹.val * r g * Y.val) ^ l = Y⁻¹.val * r g ^ l * Y.val := by
    intro l
    induction l with
    | zero => rw [pow_zero, pow_zero, Matrix.mul_one, ← Units.val_mul, inv_mul_cancel, Units.val_one]
    | succ l ih =>
      rw [pow_succ, ih, pow_succ]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Y.val Y⁻¹.val, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul]
  have := uni_one _ (hY g hg hd).1 (hY g hg hd).2 (k + 1) k.succ_pos (by rw [hconj, h1, Matrix.mul_one,
    ← Units.val_mul, inv_mul_cancel, Units.val_one])
  calc r g = Y.val * (Y⁻¹.val * r g * Y.val) * Y⁻¹.val := by
        simp only [← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul]
        rw [Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
    _ = 1 := by rw [this, Matrix.mul_one, ← Units.val_mul, mul_inv_cancel, Units.val_one]

end
end
end SemistableCompatibility.UnipotentInertiaTrivial
end
section

open scoped Matrix

namespace SemistableCompatibility.FlagPolynomialHomogeneity
open Matrix MvPolynomial
noncomputable section
variable {n : ℕ}

abbrev TupleVariables (n : ℕ) : Type := Σ i : Fin (n + 1), (Fin i → Fin n)
abbrev TuplePolynomialRing (n : ℕ) : Type := MvPolynomial (TupleVariables n) ℤ
def genericTupleFamily₂ (n : ℕ) : ∀ i : Fin (n + 1), (Fin i → Fin n) → TuplePolynomialRing n := fun i I => X ⟨i, I⟩
def wt (n : ℕ) : TupleVariables n → (Fin (n + 1) →₀ ℕ) := fun v => Finsupp.single v.1 1

def flagPolynomials (n : ℕ) : Set (TuplePolynomialRing n) := {F |
  (∃ (i : Fin (n + 1)) (I : Fin i → Fin n) (k k' : Fin i), k ≠ k' ∧ I k = I k' ∧ F = genericTupleFamily₂ n i I) ∨
  (∃ (i : Fin (n + 1)) (I : Fin i → Fin n) (σ : Equiv.Perm (Fin i)),
     F = genericTupleFamily₂ n i (I ∘ σ) - C (Equiv.Perm.sign σ : ℤ) * genericTupleFamily₂ n i I) ∨
  (∃ (i : Fin (n + 1)) (_ : (i : ℕ) < n) (r : Fin (n - i + 1) → (Fin (i + 1) → Fin n)) (c : Fin (n - i + 1) → Fin n),
     F = ((wedgeMatrix i (genericTupleFamily₂ n i)).submatrix r c).det) ∨
  (∃ (i : Fin n) (r : Fin (n - i + 1) → ((Fin (i + 1) → Fin n) ⊕ (Fin (i + 1 + 1) → Fin n))) (c : Fin (n - i + 1) → Fin n),
     F = ((fromRows (wedgeMatrix i (genericTupleFamily₂ n i.castSucc)) (wedgeMatrix (i + 1) (genericTupleFamily₂ n i.succ))).submatrix r c).det)}

theorem map_wedge₂ {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (i : ℕ) (y : (Fin i → Fin n) → R) :
    (wedgeMatrix i y).map f = wedgeMatrix i (fun I => f (y I)) := by
  ext I l
  simp [wedgeMatrix, map_sum, apply_ite]

theorem flagRelations_iff_aeval_flagPolynomials {R : Type} [CommRing R] (x : ∀ i : Fin (n + 1), (Fin i → Fin n) → R) :
    WedgeFlagRelations x ↔ ∀ F ∈ flagPolynomials n, aeval (fun v : TupleVariables n => x v.1 v.2) F = 0 := by
  have hg : ∀ i I, aeval (fun v : TupleVariables n => x v.1 v.2) (genericTupleFamily₂ n i I) = x i I := fun i I => aeval_X _ _
  have hw : ∀ i : Fin (n + 1),
      (wedgeMatrix (i : ℕ) (genericTupleFamily₂ n i)).map ((aeval (R := ℤ) (fun v : TupleVariables n => x v.1 v.2) : TuplePolynomialRing n →ₐ[ℤ] R) : TuplePolynomialRing n →+* R) = wedgeMatrix i (x i) := by
    intro i
    rw [map_wedge₂]
    exact congrArg (wedgeMatrix _) (funext fun I => hg i I)
  constructor
  · rintro ⟨h1, h2, h3⟩ F (⟨i, I, k, k', hk, e, rfl⟩ | ⟨i, I, σ, rfl⟩ | ⟨i, hi, r, c, rfl⟩ | ⟨i, r, c, rfl⟩)
    · rw [hg]; exact (h1 i).1 I k k' hk e
    · rw [map_sub, map_mul, hg, hg, aeval_C, (h1 i).2, algebraMap_int_eq, eq_intCast, zsmul_eq_mul, sub_self]
    · have := h2 i hi r c
      rw [← AlgHom.coe_toRingHom, RingHom.map_det, RingHom.mapMatrix_apply, ← submatrix_map, hw i]
      exact this
    · have := h3 i r c
      rw [← AlgHom.coe_toRingHom, RingHom.map_det, RingHom.mapMatrix_apply, ← submatrix_map]
      convert this using 3
      ext (a | a) l
      · exact congrFun (congrFun (hw i.castSucc) a) l
      · exact congrFun (congrFun (hw i.succ) a) l
  · intro h
    refine ⟨fun i => ⟨fun I k k' hk e => ?_, fun I σ => ?_⟩, fun i hi r c => ?_, fun i r c => ?_⟩
    · rw [← hg]; exact h _ (.inl ⟨i, I, k, k', hk, e, rfl⟩)
    · have := h _ (.inr (.inl ⟨i, I, σ, rfl⟩))
      rw [map_sub, map_mul, hg, hg, aeval_C, algebraMap_int_eq, eq_intCast, sub_eq_zero] at this
      rw [this, zsmul_eq_mul]
    · have := h _ (.inr (.inr (.inl ⟨i, hi, r, c, rfl⟩)))
      rw [← AlgHom.coe_toRingHom, RingHom.map_det, RingHom.mapMatrix_apply, ← submatrix_map, hw i] at this
      exact this
    · have := h _ (.inr (.inr (.inr ⟨i, r, c, rfl⟩)))
      rw [← AlgHom.coe_toRingHom, RingHom.map_det, RingHom.mapMatrix_apply, ← submatrix_map] at this
      convert this using 3
      ext (a | a) l
      · exact (congrFun (congrFun (hw i.castSucc) a) l).symm
      · exact (congrFun (congrFun (hw i.succ) a) l).symm

theorem det_hom {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι (TuplePolynomialRing n)) (d : ι → (Fin (n + 1) →₀ ℕ))
    (h : ∀ a b, IsWeightedHomogeneous (wt n) (M a b) (d a)) : IsWeightedHomogeneous (wt n) M.det (∑ a, d a) := by
  rw [det_apply']
  refine IsWeightedHomogeneous.sum _ _ _ fun σ _ => ?_
  rw [← eq_intCast (C : ℤ →+* TuplePolynomialRing n), ← Equiv.sum_comp σ d]
  exact (IsWeightedHomogeneous.prod _ _ _ fun i _ => h _ _).C_mul _

theorem wedge_hom (i : Fin (n + 1)) (a b) :
    IsWeightedHomogeneous (wt n) (wedgeMatrix i (genericTupleFamily₂ n i) a b) (Finsupp.single i 1) := by
  simp only [wedgeMatrix]
  refine IsWeightedHomogeneous.sum _ _ _ fun k _ => ?_
  have h1 : IsWeightedHomogeneous (wt n) ((-1 : TuplePolynomialRing n) ^ (k : ℕ)) 0 := by
    simpa using ((isWeightedHomogeneous_one (R := ℤ) (wt n)).neg.pow (k : ℕ))
  split_ifs
  · have := h1.mul (isWeightedHomogeneous_X ℤ (wt n) ⟨i, a ∘ k.succAbove⟩)
    rw [zero_add] at this
    exact this
  · simpa using h1.mul (isWeightedHomogeneous_zero ℤ (wt n) (Finsupp.single i 1))

theorem flagPolynomials_isWeightedHomogeneous : ∀ F ∈ flagPolynomials n, ∃ d, IsWeightedHomogeneous (wt n) F d := by
  rintro F (⟨i, I, k, k', hk, e, rfl⟩ | ⟨i, I, σ, rfl⟩ | ⟨i, hi, r, c, rfl⟩ | ⟨i, r, c, rfl⟩)
  · exact ⟨_, isWeightedHomogeneous_X ℤ _ _⟩
  · exact ⟨Finsupp.single i 1, (isWeightedHomogeneous_X ℤ (wt n) ⟨i, I ∘ σ⟩).sub
      ((isWeightedHomogeneous_X ℤ (wt n) ⟨i, I⟩).C_mul _)⟩
  · exact ⟨_, det_hom _ (fun _ => Finsupp.single i 1) fun a b => wedge_hom i _ _⟩
  · refine ⟨_, det_hom _ (fun a => Sum.elim (fun _ => Finsupp.single i.castSucc 1)
      (fun _ => Finsupp.single i.succ 1) (r a)) fun a b => ?_⟩
    simp only [submatrix_apply]
    generalize r a = z
    rcases z with z | z
    · exact wedge_hom i.castSucc _ _
    · exact wedge_hom i.succ _ _

end
end SemistableCompatibility.FlagPolynomialHomogeneity
end
section

open Polynomial Filter Topology

namespace SemistableCompatibility.RootConvergence
noncomputable section
variable {K : Type} [NormedField K] [IsAlgClosed K]

theorem near_root (f : ℕ) (hf : 0 < f) (a w : K) : ∃ r : K, r ^ f = a ∧ ‖w - r‖ ^ f ≤ ‖w ^ f - a‖ := by
  classical
  set P : K[X] := X ^ f - C a with hPd
  have hP : P.Monic := monic_X_pow_sub_C a hf.ne'
  have hdeg : P.natDegree = f := natDegree_X_pow_sub_C
  have hcard : Multiset.card P.roots = P.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hprod := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hP hcard
  have hev : w ^ f - a = (P.roots.map fun r => w - r).prod := by
    have := congrArg (eval w) hprod
    simp only [eval_multiset_prod, Multiset.map_map, Function.comp_def, eval_sub, eval_X, eval_C] at this
    rw [this]
    simp [hPd]
  have hne : P.roots.toFinset.Nonempty := by
    rw [Multiset.toFinset_nonempty]
    intro h
    rw [h, hdeg] at hcard
    simp at hcard
    omega
  obtain ⟨r, hr, hmin⟩ := P.roots.toFinset.exists_min_image (fun r => ‖w - r‖₊) hne
  have hroot : r ^ f = a := by
    have := (mem_roots hP.ne_zero).1 (Multiset.mem_toFinset.1 hr)
    simpa [hPd, sub_eq_zero] using this
  refine ⟨r, hroot, ?_⟩
  have : ‖w - r‖₊ ^ f ≤ ‖w ^ f - a‖₊ := by
    have e : ∀ s : Multiset K, ‖s.prod‖₊ = (s.map fun x => ‖x‖₊).prod := fun s =>
      map_multiset_prod (nnnormHom : K →*₀ NNReal) s
    rw [hev, e, Multiset.map_map, ← hdeg, ← hcard]
    rw [← Multiset.card_map ((fun x : K => ‖x‖₊) ∘ fun r => w - r) P.roots]
    exact Multiset.pow_card_le_prod fun x hx => by
      obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
      exact hmin y (Multiset.mem_toFinset.2 hy)
  exact_mod_cast this

theorem root_conv (f : ℕ) (hf : 0 < f) {a b : K} (hb : b ^ f = a) (hb0 : b ≠ 0) (w : ℕ → K)
    (hw : Tendsto (fun m => w m ^ f) atTop (𝓝 a)) :
    ∃ ζ : ℕ → K, (∀ m, ζ m ^ f = 1) ∧ Tendsto (fun m => ζ m * w m) atTop (𝓝 b) := by
  choose r hr1 hr2 using fun m => near_root f hf a (w m)
  have ha : a ≠ 0 := by rw [← hb]; exact pow_ne_zero _ hb0
  have hr0 : ∀ m, r m ≠ 0 := fun m h => ha (by rw [← hr1 m, h, zero_pow hf.ne'])
  have hnr : ∀ m, ‖r m‖ = ‖b‖ := fun m =>
    (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hf.ne').1 (by rw [← norm_pow, ← norm_pow, hr1, hb])
  refine ⟨fun m => b / r m, fun m => by rw [div_pow, hr1, hb, div_self ha], ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hw (ε ^ f) (pow_pos hε f)
  refine ⟨N, fun m hm => ?_⟩
  have e : b / r m * w m - b = b / r m * (w m - r m) := by field_simp [hr0 m]
  rw [dist_eq_norm, e, norm_mul, norm_div, hnr, div_self (norm_ne_zero_iff.2 hb0), one_mul]
  have := (hr2 m).trans_lt (by rw [← dist_eq_norm]; exact hN m hm)
  exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le hf.ne').1 this

end
end SemistableCompatibility.RootConvergence
end
section

open scoped TensorProduct Matrix Topology
open Filter

namespace SemistableCompatibility.PeriodRootsData
open PadicHodge PadicHodge.Z PadicHodge.W Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem perT_fin (hP : SemistableCompatibility.T.BoundedPolePeriodLimit p) (H : Subgroup (Γ p))
    (ρI : ∀ i : Fin (n + 1), Γ p → Matrix (Fin i → Fin n) (Fin i → Fin n) (Qp p))
    (ρsI : ℕ → ∀ i : Fin (n + 1), Γ p → Matrix (Fin i → Fin n) (Fin i → Fin n) (Qp p))
    (bb : Fin (n + 1) → Qp p) (as : ℕ → Fin (n + 1) → Qp p) (b : ℕ)
    (x : ℕ → ∀ i : Fin (n + 1), (Fin i → Fin n) → TT p) (hH : IsOpen (H : Set (Γ p)))
    (h1 : ∀ i, ∀ g ∈ H, ∀ h ∈ H, ρI i (g * h) = ρI i g * ρI i h) (h2 : ∀ i, ContinuousOn (ρI i) H)
    (h3 : ∀ i, ∀ g ∈ H, ∀ s t, ‖ρI i g s t‖ ≤ 1) (h4 : ∀ i, bb i ≠ 0)
    (h5 : ∀ m i, ∀ g ∈ H, ∀ h ∈ H, ρsI m i (g * h) = ρsI m i g * ρsI m i h)
    (h6 : ∀ m i, ContinuousOn (ρsI m i) H)
    (h7 : ∀ ε > (0 : ℝ), ∀ᶠ m in atTop, ∀ i, ∀ g ∈ H, ∀ s t, ‖ρsI m i g s t - ρI i g s t‖ ≤ ε)
    (h8 : ∀ i, Tendsto (fun m => as m i) atTop (𝓝 (bb i))) (h9 : ∀ m i, x m i ≠ 0)
    (h10 : ∀ m i, ∀ g ∈ H, (ρsI m i g).map (algebraMap (Qp p) (TT p)) *ᵥ (fun s => galoisActionTensor g (x m i s)) = x m i)
    (h11 : ∀ m i s, frobeniusTensor (x m i s) = algebraMap _ _ (as m i) * x m i s)
    (h12 : ∀ m i s, (tT p).val ^ b * x m i s ∈ F0 p) (h13 : ∀ m, WedgeFlagRelations (x m)) :
    ∃ y : ∀ i : Fin (n + 1), (Fin i → Fin n) → TT p, (∀ i, y i ≠ 0) ∧
      (∀ i, ∀ g ∈ H, (ρI i g).map (algebraMap (Qp p) (TT p)) *ᵥ (fun s => galoisActionTensor g (y i s)) = y i) ∧
      (∀ i s, frobeniusTensor (y i s) = algebraMap _ _ (bb i) * y i s) ∧ WedgeFlagRelations y := by
  obtain ⟨y, hy0, hy1, hy2, -, hy4⟩ := hP H (Fin (n + 1)) (fun i => Fin i → Fin n) ρI ρsI bb as b
    (FlagPolynomialHomogeneity.flagPolynomials n) x hH h1 h2 h3 h4 h5 h6 h7 h8 FlagPolynomialHomogeneity.flagPolynomials_isWeightedHomogeneous h9 h10 h11 h12
    (fun m => (FlagPolynomialHomogeneity.flagRelations_iff_aeval_flagPolynomials (x m)).1 (h13 m))
  exact ⟨y, hy0, hy1, hy2, (FlagPolynomialHomogeneity.flagRelations_iff_aeval_flagPolynomials y).2 hy4⟩

theorem roots_data {f : ℕ} (hf : 0 < f) (a : Fin (n + 1) → Qp p) (ha0 : ∀ i, a i ≠ 0) (α : ℕ → Fin n → Qp p)
    (κ : ℕ → Fin (n + 1) → Qp p) (hκ0 : ∀ m i, κ m i ≠ 0)
    (hlim : ∀ i : Fin (n + 1), Tendsto (fun m => (∏ l ∈ Finset.univ.filter (fun l : Fin n => (l : ℕ) < i),
      α m l) / κ m i) atTop (𝓝 (a i))) :
    ∃ (bb : Fin (n + 1) → Qp p) (β : ℕ → Fin n → Qp p) (γ : ℕ → Fin (n + 1) → Qp p), (∀ i, bb i ≠ 0) ∧
      (∀ i, bb i ^ f = a i) ∧ (∀ m l, β m l ^ f = α m l) ∧ (∀ m i, γ m i ^ f = κ m i) ∧ (∀ m i, γ m i ≠ 0) ∧
      ∀ i : Fin (n + 1), Tendsto (fun m => (∏ l ∈ Finset.univ.filter (fun l : Fin n => (l : ℕ) < i), β m l) /
        γ m i) atTop (𝓝 (bb i)) := by
  choose bb hbb using fun i => IsAlgClosed.exists_pow_nat_eq (a i) hf
  have hbb0 : ∀ i, bb i ≠ 0 := fun i h => ha0 i (by rw [← hbb i, h, zero_pow hf.ne'])
  choose β hβ using fun (m : ℕ) (l : Fin n) => IsAlgClosed.exists_pow_nat_eq (α m l) hf
  choose γ0 hγ0 using fun (m : ℕ) (i : Fin (n + 1)) => IsAlgClosed.exists_pow_nat_eq (κ m i) hf
  have hw : ∀ i : Fin (n + 1), Tendsto (fun m => ((∏ l ∈ Finset.univ.filter (fun l : Fin n => (l : ℕ) < i),
      β m l) / γ0 m i) ^ f) atTop (𝓝 (a i)) := fun i => by
    refine (hlim i).congr fun m => ?_
    rw [div_pow, ← Finset.prod_pow, hγ0]
    simp only [hβ]
  choose ζ hζ1 hζ2 using fun i => RootConvergence.root_conv f hf (hbb i) (hbb0 i) _ (hw i)
  have hγ0ne : ∀ m i, γ0 m i ≠ 0 := fun m i h => hκ0 m i (by rw [← hγ0, h, zero_pow hf.ne'])
  have hζne : ∀ m i, ζ i m ≠ 0 := fun m i h => by
    have := hζ1 i m; rw [h, zero_pow hf.ne'] at this; exact zero_ne_one this
  refine ⟨bb, β, fun m i => γ0 m i / ζ i m, hbb0, hbb, hβ, fun m i => by rw [div_pow, hγ0, hζ1, div_one],
    fun m i => div_ne_zero (hγ0ne m i) (hζne m i), fun i => (hζ2 i).congr fun m => ?_⟩
  field_simp [hγ0ne m i, hζne m i]

end
end SemistableCompatibility.PeriodRootsData
end
section

open scoped Matrix

namespace SemistableCompatibility.MinorWedgeScaling
open Matrix SemistableCompatibility.MatrixTensorPowerDerivation
variable {R : Type} [CommRing R] {n : ℕ}

def mn (d : Matrix (Fin n) (Fin n) R) (i : ℕ) (hi : i ≤ n) : (Fin i → Fin n) → R :=
  fun I => (d.submatrix I (Fin.castLE hi)).det

theorem leadingMinors_mul (A B : Matrix (Fin n) (Fin n) R) (i : ℕ) (hi : i ≤ n) :
    mn (A * B) i hi = tpw i A *ᵥ mn B i hi := by
  funext I
  rw [mn, show (A * B).submatrix I (Fin.castLE hi) = A.submatrix I id * B.submatrix id (Fin.castLE hi) by
      rw [submatrix_mul _ _ _ _ _ Function.bijective_id], det_exp]
  rfl

theorem leadingMinors_map {S : Type} [CommRing S] (f : R →+* S) (d : Matrix (Fin n) (Fin n) R) (i : ℕ) (hi : i ≤ n) :
    mn (d.map f) i hi = fun I => f (mn d i hi I) := by
  funext I
  rw [mn, mn, RingHom.map_det, RingHom.mapMatrix_apply, submatrix_map]

theorem leadingMinors_mul_diagonal (d : Matrix (Fin n) (Fin n) R) (β : Fin n → R) (i : ℕ) (hi : i ≤ n) :
    mn (d * diagonal β) i hi = fun I => (∏ k : Fin i, β (Fin.castLE hi k)) * mn d i hi I := by
  funext I
  rw [mn, mn, show (d * diagonal β).submatrix I (Fin.castLE hi) =
    d.submatrix I (Fin.castLE hi) * diagonal (fun k => β (Fin.castLE hi k)) by
      ext a b; simp [mul_diagonal], det_mul, det_diagonal, mul_comm]

theorem leadingMinors_ne_zero [Nontrivial R] (d : GL (Fin n) R) (i : ℕ) (hi : i ≤ n) : mn d.val i hi ≠ 0 := by
  intro h0
  have e1 : ((d⁻¹.val * d.val).submatrix (Fin.castLE hi) (Fin.castLE hi)).det = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one, submatrix_one _ (Fin.castLE_injective hi), det_one]
  rw [show (d⁻¹.val * d.val).submatrix (Fin.castLE hi) (Fin.castLE hi) =
    d⁻¹.val.submatrix (Fin.castLE hi) id * d.val.submatrix id (Fin.castLE hi) by
      rw [submatrix_mul _ _ _ _ _ Function.bijective_id], det_exp] at e1
  refine one_ne_zero (e1.symm.trans (Finset.sum_eq_zero fun J _ => ?_))
  rw [show (d.val.submatrix id (Fin.castLE hi)).submatrix J id = d.val.submatrix J (Fin.castLE hi) from rfl]
  rw [show (d.val.submatrix J (Fin.castLE hi)).det = mn d.val i hi J from rfl, h0, Pi.zero_apply, mul_zero]

theorem alternating_leadingMinors (d : Matrix (Fin n) (Fin n) R) (i : ℕ) (hi : i ≤ n) : IsAlternatingTensor i (mn d i hi) := by
  refine ⟨fun I k k' hk e => ?_, fun I σ => ?_⟩
  · show (d.submatrix I (Fin.castLE hi)).det = 0
    exact det_zero_of_row_eq hk (funext fun b => by simp [e])
  rw [mn, show d.submatrix (I ∘ σ) (Fin.castLE hi) = (d.submatrix I (Fin.castLE hi)).submatrix σ id from rfl,
    det_permute, zsmul_eq_mul]
  rfl

theorem wedge_minors_mul_eq_zero {i : ℕ} (B : Matrix (Fin n) (Fin i) R) :
    wedgeMatrix i (fun J => (B.submatrix J id).det) * B = 0 := by
  ext I j
  let A : Matrix (Fin (i + 1)) (Fin (i + 1)) R := Matrix.of fun a b =>
    (Fin.cons (B (I a) j) (fun b' => B (I a) b') : Fin (i + 1) → R) b
  have hA : A.det = 0 := det_zero_of_column_eq (Fin.succ_ne_zero j).symm (fun a => by simp [A])
  rw [det_succ_column_zero] at hA
  rw [Matrix.zero_apply, ← hA, mul_apply]
  simp only [wedgeMatrix, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [mul_ite, ite_mul, mul_zero, zero_mul]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, if_true, A, of_apply, Fin.cons_zero]
  rw [mul_right_comm]
  congr 2

theorem wed_mn_mul_eq_zero (d : Matrix (Fin n) (Fin n) R) (i : ℕ) (hi : i ≤ n) (I : Fin (i + 1) → Fin n) (l : Fin n)
    (hl : (l : ℕ) < i) : (wedgeMatrix i (mn d i hi) * d) I l = 0 := by
  have := congrFun (congrFun (wedge_minors_mul_eq_zero (d.submatrix id (Fin.castLE hi))) I) ⟨l, hl⟩
  rw [Matrix.zero_apply] at this
  rw [← this]
  rfl

def prj (n i : ℕ) : Matrix (Fin n) (Fin n) R := diagonal fun l => if i ≤ (l : ℕ) then 1 else 0

theorem minorsVanish_projection (i : ℕ) (hi : i ≤ n) : MinZ (n - i + 1) (prj n i : Matrix (Fin n) (Fin n) R) := by
  intro r c
  by_cases h : ∃ k, (c k : ℕ) < i
  · obtain ⟨k, hk⟩ := h
    refine det_eq_zero_of_column_eq_zero k fun a => ?_
    simp only [submatrix_apply, prj, diagonal_apply]
    split_ifs with h1 h2
    · rw [h1] at h2; omega
    · rfl
    · rfl
  · simp only [not_exists, not_lt] at h
    obtain ⟨k, k', hkk, e⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun k => (⟨c k - i, by have := (c k).2; have := h k; omega⟩ : Fin (n - i))) (by simp)
    have : c k = c k' := Fin.ext (by have := congrArg Fin.val e; simp at this; have := h k; have := h k'; omega)
    exact det_zero_of_column_eq hkk fun a => by simp [this]

theorem minorsVanish_of_mul_columns_zero {a : Type} [Fintype a] [DecidableEq a] (M : Matrix a (Fin n) R) (d : GL (Fin n) R)
    (i : ℕ) (hi : i ≤ n) (h : ∀ I (l : Fin n), (l : ℕ) < i → (M * d.val) I l = 0) : MinZ (n - i + 1) M := by
  have e : M = M * d.val * (prj n i : Matrix (Fin n) (Fin n) R) * d⁻¹.val := by
    have e1 : M * d.val * (prj n i : Matrix (Fin n) (Fin n) R) = M * d.val := by
      ext I l
      simp only [prj, mul_diagonal]
      split_ifs with hl
      · rw [mul_one]
      · rw [mul_zero, h I l (by omega)]
    rw [e1, Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
  rw [e]
  exact minorsVanish_mul_mul (minorsVanish_projection i hi) _ _

def fam (d : Matrix (Fin n) (Fin n) R) : ∀ i : Fin (n + 1), (Fin i → Fin n) → R :=
  fun i => mn d i (Nat.lt_succ_iff.1 i.2)

theorem flagRelations_fam (d : GL (Fin n) R) : WedgeFlagRelations (fam d.val) := by
  refine ⟨fun i => alternating_leadingMinors _ _ _, fun i hi => minorsVanish_of_mul_columns_zero _ d i (by omega) fun I l hl => wed_mn_mul_eq_zero _ _ _ I l hl,
    fun i => minorsVanish_of_mul_columns_zero _ d i (by omega) fun I l hl => ?_⟩
  rw [fromRows_mul]
  rcases I with I | I
  · exact wed_mn_mul_eq_zero _ _ _ I l hl
  · exact wed_mn_mul_eq_zero _ _ _ I l (by omega)

theorem wedge_smul_eq_diagonal_mul {i : ℕ} (c : R) (x : (Fin i → Fin n) → R) :
    wedgeMatrix i (c • x) = diagonal (fun _ : Fin (i + 1) → Fin n => c) * wedgeMatrix i x := by
  ext I l
  simp only [wedgeMatrix, diagonal_mul, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, mul_ite, mul_zero]
  exact Finset.sum_congr rfl fun k _ => by split_ifs <;> ring

theorem flagRelations_smul {x : ∀ i : Fin (n + 1), (Fin i → Fin n) → R} (hx : WedgeFlagRelations x) (c : Fin (n + 1) → R) :
    WedgeFlagRelations (fun i => c i • x i) := by
  refine ⟨fun i => ⟨fun I k k' hk e => by simp [(hx.1 i).1 I k k' hk e], fun I σ => ?_⟩, fun i hi => ?_,
    fun i => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, (hx.1 i).2 I σ, zsmul_eq_mul]; ring
  · have := minorsVanish_mul_mul (hx.2.1 i hi) (diagonal (fun _ : Fin (i + 1) → Fin n => c i)) (1 : Matrix (Fin n) (Fin n) R)
    rwa [Matrix.mul_one, ← wedge_smul_eq_diagonal_mul] at this
  · have := minorsVanish_mul_mul (hx.2.2 i) (fromBlocks (diagonal (fun _ : Fin (i + 1) → Fin n => c i.castSucc)) 0 0
      (diagonal (fun _ : Fin (i + 1 + 1) → Fin n => c i.succ))) (1 : Matrix (Fin n) (Fin n) R)
    rw [Matrix.mul_one, fromBlocks_mul_fromRows, Matrix.zero_mul, Matrix.zero_mul, add_zero, zero_add,
      ← wedge_smul_eq_diagonal_mul, ← wedge_smul_eq_diagonal_mul] at this
    exact this

end SemistableCompatibility.MinorWedgeScaling
end
section

open scoped TensorProduct Matrix

namespace SemistableCompatibility.CharacterPeriodFrobenius
open PadicHodge PadicHodge.Z PadicHodge.W Matrix SemistableCompatibility.MatrixTensorPowerDerivation SemistableCompatibility.MinorWedgeScaling
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def per (d : GL (Fin n) (TT p)) (u : GL (Fin 1) (TT p)) (i : ℕ) (hi : i ≤ n) : (Fin i → Fin n) → TT p :=
  fun s => u⁻¹.val 0 0 * mn d.val i hi s

theorem u_inv (u : GL (Fin 1) (TT p)) : u⁻¹.val 0 0 * u.val 0 0 = 1 := by
  have := congrFun (congrFun (Units.inv_mul u) 0) 0
  rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply_eq] at this
  exact this

theorem inv_of_map (f : TT p →+* TT p) (u : GL (Fin 1) (TT p)) (c : TT p) (h : f (u.val 0 0) * c = u.val 0 0) :
    f (u⁻¹.val 0 0) = c * u⁻¹.val 0 0 := by
  have h1 : f (u⁻¹.val 0 0) * f (u.val 0 0) = 1 := by rw [← map_mul, u_inv, map_one]
  calc f (u⁻¹.val 0 0) = f (u⁻¹.val 0 0) * (u.val 0 0 * u⁻¹.val 0 0) := by rw [mul_comm (u.val 0 0), u_inv, mul_one]
    _ = f (u⁻¹.val 0 0) * (f (u.val 0 0) * c) * u⁻¹.val 0 0 := by rw [h]; ring
    _ = c * u⁻¹.val 0 0 := by rw [← mul_assoc, h1, one_mul]

theorem per_ne (d : GL (Fin n) (TT p)) (u : GL (Fin 1) (TT p)) (i : ℕ) (hi : i ≤ n) : per d u i hi ≠ 0 := by
  intro h
  refine leadingMinors_ne_zero d i hi (funext fun s => ?_)
  have := congrFun h s
  simp only [per, Pi.zero_apply] at this
  rw [Pi.zero_apply, ← one_mul (mn d.val i hi s), ← u_inv u, mul_comm (u⁻¹.val 0 0), mul_assoc, this, mul_zero]

theorem per_inv {ρ' : LRep p n} {ψ : Γ p → (Qp p)ˣ} (d : GL (Fin n) (TT p)) (u : GL (Fin 1) (TT p)) {g : Γ p}
    (hd : acT galoisActionTensor ρ' g d.val = d.val) (hu : acT galoisActionTensor (ch1 ψ) g u.val = u.val) (i : ℕ) (hi : i ≤ n) :
    ((((ψ g)⁻¹ : (Qp p)ˣ) : Qp p) • tpw i (ρ' g).val).map (algebraMap (Qp p) (TT p)) *ᵥ
      (fun s => galoisActionTensor g (per d u i hi s)) = per d u i hi := by
  have hu0 : galoisActionTensor g (u⁻¹.val 0 0) = algebraMap _ _ ((ψ g : (Qp p)ˣ) : Qp p) * u⁻¹.val 0 0 :=
    inv_of_map (galoisActionTensor g : TT p →+* TT p) u _ (by
      have := congrFun (congrFun hu 0) 0
      simp [acT, mul_apply, ch1, dgL] at this
      rw [mul_comm]; exact this)
  have hm : mn d.val i hi = (tpw i (ρ' g).val).map (algebraMap (Qp p) (TT p)) *ᵥ
      (fun s => galoisActionTensor g (mn d.val i hi s)) := by
    conv_lhs => rw [← hd]
    have e := leadingMinors_map (galoisActionTensor g : TT p →+* TT p) d.val i hi
    simp only [RingHom.coe_coe] at e
    rw [acT, leadingMinors_mul, e, tensorPower_map]
  funext s
  simp only [per, map_mul, hu0]
  conv_rhs => rw [hm]
  simp only [mulVec, dotProduct, Finset.mul_sum, map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]
  refine Finset.sum_congr rfl fun J _ => ?_
  have e : algebraMap (Qp p) (TT p) (((ψ g)⁻¹ : (Qp p)ˣ) : Qp p) * algebraMap (Qp p) (TT p) ((ψ g : (Qp p)ˣ) : Qp p) = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  linear_combination (algebraMap (Qp p) (TT p) (tpw i (ρ' g).val s J) * u⁻¹.val 0 0 * galoisActionTensor g (mn d.val i hi J)) * e

theorem per_phi (d : GL (Fin n) (TT p)) (u : GL (Fin 1) (TT p)) (β : Fin n → Qp p) (γ : Qp p) (hγ : γ ≠ 0)
    (hdφ : d.val.map frobeniusTensor = d.val * diagonal (fun l => algebraMap (Qp p) (TT p) (β l)))
    (huφ : u.val.map frobeniusTensor = u.val * diagonal (fun _ => algebraMap (Qp p) (TT p) γ)) (i : ℕ) (hi : i ≤ n)
    (s : Fin i → Fin n) : frobeniusTensor (per d u i hi s) =
      algebraMap _ _ ((∏ k : Fin i, β (Fin.castLE hi k)) / γ) * per d u i hi s := by
  have hu0 : frobeniusTensor (u⁻¹.val 0 0) = algebraMap _ _ γ⁻¹ * u⁻¹.val 0 0 :=
    inv_of_map (frobeniusTensor (p := p) : TT p →+* TT p) u (algebraMap _ _ γ⁻¹) (by
      have := congrFun (congrFun huφ 0) 0
      simp only [map_apply, mul_diagonal] at this
      show frobeniusTensor (u.val 0 0) * _ = _
      rw [this, mul_assoc, ← map_mul, mul_inv_cancel₀ hγ, map_one, mul_one])
  have hm : frobeniusTensor (mn d.val i hi s) = (∏ k : Fin i, algebraMap (Qp p) (TT p) (β (Fin.castLE hi k))) * mn d.val i hi s := by
    have e := congrFun (leadingMinors_map (frobeniusTensor (p := p) : TT p →+* TT p) d.val i hi) s
    simp only [RingHom.coe_coe] at e
    rw [← e, hdφ, leadingMinors_mul_diagonal]
  rw [per, map_mul, hu0, hm, div_eq_mul_inv, map_mul, map_prod]
  ring

theorem per_F0 (d : GL (Fin n) (TT p)) (u : GL (Fin 1) (TT p)) (i : ℕ) (hi : i ≤ n) (b : ℕ) (L K : Γ p → ℤ)
    (hL : ∀ δ (s : Fin i → Fin n), ∃ y, evT δ (mn d.val i hi s) = ((tU p ^ L δ : (BdR p)ˣ) : BdR p) * dD p y)
    (hK : ∀ δ, ∃ y, evT δ (u⁻¹.val 0 0) = ((tU p ^ (-K δ) : (BdR p)ˣ) : BdR p) * dD p y)
    (hLK : ∀ δ, K δ ≤ L δ + b) (s : Fin i → Fin n) : (tT p).val ^ b * per d u i hi s ∈ F0 p := by
  rw [mem_F0]
  intro δ
  obtain ⟨y1, e1⟩ := hL δ s
  obtain ⟨y2, e2⟩ := hK δ
  have he : ((b : ℤ) + -K δ + L δ) = ((((b : ℤ) + -K δ + L δ).toNat : ℕ) : ℤ) := by
    have := hLK δ; omega
  have key : (tU p).val ^ b * ((tU p ^ (-K δ) : (BdR p)ˣ) : BdR p) * ((tU p ^ L δ : (BdR p)ˣ) : BdR p) =
      (tU p).val ^ ((b : ℤ) + -K δ + L δ).toNat := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← Units.val_mul, ← zpow_natCast, ← _root_.zpow_add, ← _root_.zpow_add,
      ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← he]
  refine ⟨W.tD p ^ ((b : ℤ) + -K δ + L δ).toNat * (y2 * y1), ?_⟩
  rw [map_mul, map_pow, ← tUnit_bdR_val, map_mul, map_mul, map_pow, evalTensor_t_eq_tUnit, per, map_mul, e1, e2, ← key]
  ring

end
end SemistableCompatibility.CharacterPeriodFrobenius
end
section

open scoped TensorProduct Matrix Topology
open Filter

namespace SemistableCompatibility.DualCharacterFiltration
open PadicHodge PadicHodge.Z PadicHodge.W Matrix SemistableCompatibility.MatrixTensorPowerDerivation SemistableCompatibility.MinorWedgeScaling
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem character_inv_eq_transpose_inv (ψ : Γ p → (Qp p)ˣ) (g : Γ p) :
    (ch1 (fun g => (ψ g)⁻¹) g).val = ((ch1 ψ g)⁻¹).valᵀ := by
  simp [ch1, dgL, diagonal_transpose]

theorem lowSum_one (a : ℤ) : lowSum {a} 1 = a := by
  simp [lowSum]

theorem exists_eval_inv_period_eq_zpow_mul (hLL : PadicHodge.T.HodgeTateDeRhamProperties p) (hFB : SemistableCompatibility.T.InvariantMinorsFiltrationBound p) {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p)))
    {ψ : Γ p → (Qp p)ˣ} (hc : Crys H (ch1 ψ)) (k : Γ p → ℤ) (hk : ∀ γ, HasHT H (ch1 ψ) γ {k γ})
    (u : GL (Fin 1) (TT p)) (hu : ∀ g ∈ H, acT galoisActionTensor (ch1 ψ) g u.val = u.val) :
    ∀ δ, ∃ y, evT δ (u⁻¹.val 0 0) = ((tU p ^ (-k δ⁻¹) : (BdR p)ˣ) : BdR p) * dD p y := by
  have hd := hLL.dual 1 H (ch1 ψ) (ch1 fun g => (ψ g)⁻¹) (fun g _ => character_inv_eq_transpose_inv ψ g)
  have hdr := hLL.cris_dR _ _ _ hc
  have hinv : ∀ g ∈ H, acT galoisActionTensor (ch1 fun g => (ψ g)⁻¹) g u⁻¹.val = u⁻¹.val := fun g hg => by
    have hu0 : galoisActionTensor g (u⁻¹.val 0 0) = algebraMap _ _ ((ψ g : (Qp p)ˣ) : Qp p) * u⁻¹.val 0 0 :=
      CharacterPeriodFrobenius.inv_of_map (galoisActionTensor g : TT p →+* TT p) u _ (by
        have := congrFun (congrFun (hu g hg) 0) 0
        simp [acT, mul_apply, ch1, dgL] at this
        rw [mul_comm]; exact this)
    ext a b
    rw [Subsingleton.elim a 0, Subsingleton.elim b 0]
    simp only [acT, mul_apply, Fin.sum_univ_one, map_apply, ch1, dgL, diagonal_apply_eq]
    rw [show (galoisActionTensor g) (u⁻¹.val 0 0) = algebraMap _ _ ((ψ g : (Qp p)ˣ) : Qp p) * u⁻¹.val 0 0 from hu0,
      ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
  intro δ
  obtain ⟨y, hy⟩ := hFB 1 H (ch1 fun g => (ψ g)⁻¹) (fun γ => {-k γ}) u⁻¹ hH (hd.2.1 hdr)
    (fun γ => by simpa using (hd.2.2 (hLL.hodgeTateOfDeRham _ _ _ hdr)).2 γ {k γ} (hk γ)) hinv 1 id id δ
  refine ⟨y, ?_⟩
  rw [lowSum_one, det_unique] at hy
  exact hy

theorem prod_filt {M : Type} [CommMonoid M] (i : ℕ) (hi : i ≤ n) (f : Fin n → M) :
    ∏ k : Fin i, f (Fin.castLE hi k) = ∏ l ∈ Finset.univ.filter (fun l : Fin n => (l : ℕ) < i), f l := by
  rw [show (∏ k : Fin i, f (Fin.castLE hi k)) = ∏ x ∈ Finset.univ.map (Fin.castLEEmb hi), f x by
    rw [Finset.prod_map]; rfl]
  congr 1
  ext l
  simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter, Fin.castLEEmb_apply]
  constructor
  · rintro ⟨a, rfl⟩; simp
  · intro h; exact ⟨⟨l, h⟩, rfl⟩

end
end SemistableCompatibility.DualCharacterFiltration
end
section

open scoped TensorProduct Matrix Topology
open Filter

namespace SemistableCompatibility.TwistedTensorPowerConvergence
open PadicHodge Matrix SemistableCompatibility.MatrixTensorPowerDerivation
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def rI (ρ' : LRep p n) (ψ : Γ p → (Qp p)ˣ) (i : ℕ) : Γ p → Matrix (Fin i → Fin n) (Fin i → Fin n) (Qp p) :=
  fun g => (((ψ g)⁻¹ : (Qp p)ˣ) : Qp p) • tpw i (ρ' g).val

theorem ch1_val (ψ : Γ p → (Qp p)ˣ) (g : Γ p) : (ch1 ψ g).val 0 0 = ψ g := by simp [ch1, dgL]

theorem ψ_mul {H : Subgroup (Γ p)} {ψ : Γ p → (Qp p)ˣ} (hψ : IsRepL H (ch1 ψ)) {g h : Γ p} (hg : g ∈ H)
    (hh : h ∈ H) : ψ (g * h) = ψ g * ψ h := by
  have := congrArg (fun u : GL (Fin 1) (Qp p) => (u : Matrix (Fin 1) (Fin 1) (Qp p)) 0 0) (hψ.2.1 g hg h hh)
  simp only [Matrix.GeneralLinearGroup.coe_mul, mul_apply, Fin.sum_univ_one, ch1_val] at this
  exact Units.ext this

theorem rI_map_mul {H : Subgroup (Γ p)} {ρ' : LRep p n} {ψ : Γ p → (Qp p)ˣ} (hρ : IsRepL H ρ')
    (hψ : IsRepL H (ch1 ψ)) (i : ℕ) : ∀ g ∈ H, ∀ h ∈ H, rI ρ' ψ i (g * h) = rI ρ' ψ i g * rI ρ' ψ i h := by
  intro g hg h hh
  rw [rI, rI, rI, hρ.2.1 g hg h hh, Units.val_mul, tensorPower_mul₄, ψ_mul hψ hg hh, smul_mul_smul_comm, mul_inv,
    Units.val_mul]

theorem tensorPower_rep_mul {H : Subgroup (Γ p)} {ρ : LRep p n} (hρ : IsRepL H ρ) (i : ℕ) :
    ∀ g ∈ H, ∀ h ∈ H, tpw i (ρ (g * h)).val = tpw i (ρ g).val * tpw i (ρ h).val := by
  intro g hg h hh
  rw [hρ.2.1 g hg h hh, Units.val_mul, tensorPower_mul₄]

theorem ent_cont {H : Subgroup (Γ p)} {ρ : LRep p n} (hρ : IsRepL H ρ) (a b : Fin n) :
    ContinuousOn (fun g => (ρ g).val a b) H :=
  (show Continuous fun M : Matrix (Fin n) (Fin n) (Qp p) => M a b from
    (continuous_apply b).comp (continuous_apply a)).comp_continuousOn hρ.2.2

theorem tensorPower_cont {H : Subgroup (Γ p)} {ρ : LRep p n} (hρ : IsRepL H ρ) (i : ℕ) :
    ContinuousOn (fun g => tpw i (ρ g).val) H :=
  continuousOn_pi.2 fun s => continuousOn_pi.2 fun t =>
    continuousOn_finsetProd _ fun k _ => ent_cont hρ (s k) (t k)

theorem rI_continuousOn {H : Subgroup (Γ p)} {ρ' : LRep p n} {ψ : Γ p → (Qp p)ˣ} (hρ : IsRepL H ρ')
    (hψ : IsRepL H (ch1 ψ)) (i : ℕ) : ContinuousOn (rI ρ' ψ i) H := by
  have h1 : ContinuousOn (fun g => ((ψ g : (Qp p)ˣ) : Qp p)) H := by
    have := ent_cont hψ 0 0
    simpa only [ch1_val] using this
  have h2 : ContinuousOn (fun g => (((ψ g)⁻¹ : (Qp p)ˣ) : Qp p)) H := by
    simp only [Units.val_inv_eq_inv_val]
    exact h1.inv₀ fun g _ => (ψ g).ne_zero
  exact continuousOn_pi.2 fun s => continuousOn_pi.2 fun t => by
    simp only [rI, Matrix.smul_apply, smul_eq_mul]
    exact h2.mul (continuousOn_finsetProd _ fun k _ => ent_cont hρ (s k) (t k))

theorem norm_tensorPower_le_one_of_integral {H : Subgroup (Γ p)} {ρ : LRep p n} (hρ : IsIntegralRepOn H ρ) (i : ℕ) {g : Γ p} (hg : g ∈ H) (s t) :
    ‖tpw i (ρ g).val s t‖ ≤ 1 := by
  rw [tpw, norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun k _ => hρ g hg _ _

theorem prod_close {k : ℕ} (a b : Fin k → Qp p) {ε : ℝ} (hε : 0 ≤ ε) (ha : ∀ j, ‖a j‖ ≤ 1)
    (hb : ∀ j, ‖b j‖ ≤ 1) (hab : ∀ j, ‖a j - b j‖ ≤ ε) : ‖∏ j, a j - ∏ j, b j‖ ≤ ε := by
  induction k with
  | zero => simpa using hε
  | succ k ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    have hA : ‖∏ j : Fin k, a j.succ‖ ≤ 1 := by
      rw [norm_prod]; exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => ha _
    have h1 := ih (fun j => a j.succ) (fun j => b j.succ) (fun j => ha _) (fun j => hb _) (fun j => hab _)
    rw [show a 0 * ∏ j : Fin k, a j.succ - b 0 * ∏ j : Fin k, b j.succ =
      (a 0 - b 0) * ∏ j : Fin k, a j.succ + b 0 * (∏ j : Fin k, a j.succ - ∏ j : Fin k, b j.succ) by ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]; nlinarith [hab 0, norm_nonneg (a 0 - b 0), norm_nonneg (∏ j : Fin k, a j.succ)]
    · rw [norm_mul]; nlinarith [hb 0, norm_nonneg (b 0), norm_nonneg (∏ j : Fin k, a j.succ - ∏ j : Fin k, b j.succ)]

theorem norm_one_of {z : Qp p} (h : ‖z - 1‖ < 1) : ‖z‖ = 1 := by
  have h1 : ‖z‖ ≤ 1 := by
    have := IsUltrametricDist.norm_add_le_max (z - 1) 1
    rw [sub_add_cancel, norm_one] at this
    exact this.trans (max_le h.le le_rfl)
  refine le_antisymm h1 (not_lt.1 fun h2 => ?_)
  have := IsUltrametricDist.norm_add_le_max z (-(z - 1))
  rw [show z + -(z - 1) = 1 by ring, norm_one, norm_neg] at this
  exact absurd (this.trans_lt (max_lt h2 h)) (lt_irrefl _)

theorem inv_close {z : Qp p} (hz0 : z ≠ 0) (h : ‖z - 1‖ < 1) : ‖z⁻¹ - 1‖ = ‖z - 1‖ := by
  rw [show z⁻¹ - 1 = z⁻¹ * (1 - z) by field_simp, norm_mul, norm_inv, norm_one_of h, inv_one, one_mul,
    norm_sub_rev]

theorem eventually_norm_rI_sub_tpw_le {H : Subgroup (Γ p)} {ρ : LRep p n} {ρs : ℕ → LRep p n} {ψ : ℕ → Fin (n + 1) → Γ p → (Qp p)ˣ}
    (hI : IsIntegralRepOn H ρ) (hIs : ∀ m, IsIntegralRepOn H (ρs m))
    (hc : ∀ ε > (0 : ℝ), ∀ᶠ m in atTop, ∀ g ∈ H, ∀ s t, ‖(ρs m g).val s t - (ρ g).val s t‖ ≤ ε)
    (hψ : ∀ ε > (0 : ℝ), ∀ᶠ m in atTop, ∀ i, ∀ g ∈ H, ‖((ψ m i g : (Qp p)ˣ) : Qp p) - 1‖ ≤ ε) :
    ∀ ε > (0 : ℝ), ∀ᶠ m in atTop, ∀ i : Fin (n + 1), ∀ g ∈ H, ∀ s t,
      ‖rI (ρs m) (ψ m i) i g s t - tpw i (ρ g).val s t‖ ≤ ε := by
  intro ε hε
  have hε' : 0 < min ε (1 / 2) := lt_min hε (by norm_num)
  filter_upwards [hc _ hε', hψ _ hε'] with m h1 h2 i g hg s t
  have hX := prod_close (fun k => (ρs m g).val (s k) (t k)) (fun k => (ρ g).val (s k) (t k)) hε'.le
    (fun k => hIs m g hg _ _) (fun k => hI g hg _ _) (fun k => h1 g hg _ _)
  have hz := h2 i g hg
  have hlt : ‖((ψ m i g : (Qp p)ˣ) : Qp p) - 1‖ < 1 := hz.trans_lt ((min_le_right _ _).trans_lt (by norm_num))
  have hinv := inv_close (ψ m i g).ne_zero hlt
  have hXn : ‖tpw i (ρs m g).val s t‖ ≤ 1 := norm_tensorPower_le_one_of_integral (hIs m) i hg s t
  rw [rI, Matrix.smul_apply, smul_eq_mul, Units.val_inv_eq_inv_val]
  simp only [tpw] at hXn ⊢
  rw [show ((ψ m i g : (Qp p)ˣ) : Qp p)⁻¹ * ∏ k, (ρs m g).val (s k) (t k) - ∏ k, (ρ g).val (s k) (t k) =
    (((ψ m i g : (Qp p)ˣ) : Qp p)⁻¹ - 1) * ∏ k, (ρs m g).val (s k) (t k) +
      (∏ k, (ρs m g).val (s k) (t k) - ∏ k, (ρ g).val (s k) (t k)) by ring]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ (hX.trans (min_le_left _ _)))
  rw [norm_mul, hinv]
  nlinarith [min_le_left ε (1 / 2), norm_nonneg (((ψ m i g : (Qp p)ˣ) : Qp p) - 1),
    norm_nonneg (∏ k, (ρs m g).val (s k) (t k))]

end
end SemistableCompatibility.TwistedTensorPowerConvergence
end

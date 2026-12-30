import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Order.SelfDual

noncomputable section
namespace ShtukaTheory.Abelian.Order.Hull
open Matrix Filter StarField
open Polynomial (aeval)

variable {ℓ : ℕ} [Fact ℓ.Prime] {O : Type} [Ring O] [Algebra ℤ_[ℓ] O] {T : Traced ℓ O} {I : Index} {h : ℕ} {c₀ : ℝ}
  {H : Frames h c₀} {w : I → Weil h c₀} {F : I → O} {Λ : Set (I → Matrix (HomologyBasisIndex (8 * h)) (HomologyBasisIndex (8 * h)) O)} {X : Hull T I}
  {ι κ : Type} [Fintype ι] [DecidableEq ι]

theorem modM_inv {f : I → Matrix ι ι ℤ} (hf : HasModerateEntries f) : HasModerateEntries fun i => (f i)⁻¹ := by
  refine .smul' ((Index.Moderate.const 1).of_le (.of_forall fun i => ?_)) fun a b => ?_
  · by_cases u : IsUnit (f i).det
    · rcases Int.isUnit_iff.1 u.ringInverse with e | e <;> simp [e]
    · simp [Ring.inverse_non_unit _ u]
  · simp only [adjugate_apply, det_apply', Int.cast_sum, Int.cast_mul, Int.cast_prod]
    refine .sum fun σ _ => (Index.Moderate.const _).mul (.prod fun k _ => ?_)
    simp only [updateRow_apply]
    split_ifs
    exacts [.const _, hf _ _]

theorem modM_adj [Fintype κ] {ψ : I → Matrix ι ι ℤ} {ψ' : I → Matrix κ κ ℤ} {f : I → _} (a : HasModerateEntries ψ) (b : HasModerateEntries ψ') (c : HasModerateEntries f) :
    HasModerateEntries fun i => adj (ψ i) (ψ' i) (f i) := ((modM_inv a).mul' c.transpose').mul' b

theorem modM_blk {n : ℕ} {A B : I → Matrix (Fin n) (Fin n) ℤ} (hA : HasModerateEntries A) (hB : HasModerateEntries B) : HasModerateEntries fun i => blk (A i) (B i) := by
  intro a b
  rcases blk_cases a b with e | ⟨k, l, e | e⟩ <;> simp only [e]
  exacts [.const _, hA _ _, hB _ _]

theorem mat_blk {n : ℕ} (A B : I → Matrix (Fin n) (Fin n) ℤ) : (mat X.ζ fun i => blk (A i) (B i)) = blk (mat X.ζ A) (mat X.ζ B) := by
  ext a b
  rcases blk_cases a b with e | ⟨k, l, e | e⟩ <;> simp only [mat_apply, e, hom_zero]

theorem eq_of_mul {κ' κ'' : Type} [Fintype κ] [Finite κ'] [Finite κ''] {A : I → Matrix κ' ι ℤ} {B : I → Matrix ι κ'' ℤ}
    {C : I → Matrix κ' κ ℤ} {D : I → Matrix κ κ'' ℤ} (a : HasModerateEntries A) (b : HasModerateEntries B) (c : HasModerateEntries C) (d : HasModerateEntries D)
    (e : mat X.ζ A * mat X.ζ B = mat X.ζ C * mat X.ζ D) : ∀ᶠ i in I.𝒰, A i * B i = C i * D i :=
  eq_of_mat (X := X.toStarField) (a.mul' b) (c.mul' d) (by rwa [mat_mul, mat_mul])

theorem θ_quad (ψ : I → Matrix ι ι ℤ) {x : I → Matrix ι ι O} {χ : X.E → Matrix ι ι X.K} {t : X.K}
    (e : ∀ z, X.A.app (mat X.π x) z = t • χ z) : (X.θ fun i => T.form (T.dagger (ψ i) (x i)) (x i)) =
      t * t * ∑ k, ((mat X.ζ fun i => (ψ i)⁻¹) * (χ (X.A.dag (X.A.α k)))ᵀ * mat X.ζ ψ * χ (X.A.β k)).trace := by
  rw [θ_form, mat_dagger, X.A.quad]
  simp [e, Finset.mul_sum, mul_assoc t]

variable (V : Vectors T H w F Λ)
include V

theorem root (ρ : X.E →ₐ[X.K] Matrix ι ι X.K) {L L' : I → Matrix ι ι ℤ} (mL : HasModerateEntries L) (mL' : HasModerateEntries L')
    (e : mat X.ζ L = ρ (X.π F)) (e' : mat X.ζ L' = ρ (X.A.dag (X.π F))) :
    ∀ᶠ i in I.𝒰, aeval (L i) (w i).P = 0 ∧ L i * L' i = (w i).p ∧ L' i * L i = (w i).p := by
  have coeff (k) : I.Moderate fun i => (w i).P.coeff k :=
    ((V.moderate.pow (2 * h - k)).mul (.const ((2 * h).choose k))).of_le <| .of_forall fun i => by
      simpa [(w i).degree] using Polynomial.coeff_le_of_roots_le (f := algebraMap ℤ ℂ) (B := (w i).p) k (w i).ordinary.monic
        (IsAlgClosed.splits _) fun z hz => by
          have := (w i).ordinary.weil z (Polynomial.mem_aroots.1 hz).2
          have : (1 : ℝ) ≤ (w i).p := by exact_mod_cast (w i).prime.pos
          nlinarith [sq_nonneg (‖z‖ - 1)]
  have pow (k : ℕ) : (HasModerateEntries fun i => L i ^ k) ∧ (mat X.ζ fun i => L i ^ k) = ρ (X.π fun i => F i ^ k) := by
    induction k with
    | zero => simpa [mat_one, hom_one] using HasModerateEntries.const' 1
    | succ k ih => simpa [pow_succ, mat_mul, hom_mul, ih.2, e] using ih.1.mul' mL
  have mp : HasModerateEntries fun i => ((w i).p : ℤ) • (1 : Matrix ι ι ℤ) := .smul' (by simpa using V.moderate) (.const' 1)
  have ep : (mat X.ζ fun i => ((w i).p : ℤ) • (1 : Matrix ι ι ℤ)) = ρ (X.π fun i => ((w i).p : ℤ) • 1) := by
    rw [mat_ζ_smul, π_zsmul, mat_one, hom_one, map_smul, map_one]
  simp only [zsmul_one, Int.cast_natCast] at mp ep
  refine .and ?_ (.and (eq_of_mat (X := X.toStarField) (mL.mul' mL') mp ?_) (eq_of_mat (X := X.toStarField) (mL'.mul' mL) mp ?_))
  · have := congrArg (fun x => ρ (X.π x)) (funext fun i => (V.root i).root)
    simp only [Polynomial.aeval_eq_sum_range, Weil.degree] at this ⊢
    refine eq_of_mat (X := X.toStarField) ?_ (.const' 0) ?_
    · simp only [Finset.sum_range]; exact .sum' fun k => .smul' (coeff k) (pow k).1
    · simpa only [mat_sum, mat_ζ_smul, (pow _).2, mat_zero, hom_sum, π_zsmul, hom_zero, map_sum, map_smul, map_zero] using this
  · simp only [mat_mul, e, e', ep, ← map_mul ρ, ← proj_involution, ← hom_mul, (V.root _).mul]
  · simp only [mat_mul, e, e', ep, ← map_mul ρ, ← proj_involution, ← hom_mul, (V.root _).mul']

namespace Lat
variable (B : Lat F Λ X)

theorem left_int {d} (hd : d ∈ X.ord Λ) (k l) : Algebra.leftMulMatrix B.e d k l ∈ X.Zn := by
  rw [Algebra.leftMulMatrix_eq_repr_mul]; exact B.mem_iff.1 (B.mul_mem V hd (B.mem l)) k

theorem φ_int {d} (hd : d ∈ X.ord Λ) (a b) : X.A.φ B.e d a b ∈ X.Zn := by
  rcases blk_cases a b with e | ⟨k, l, e | e⟩ <;> rw [X.A.φ_apply, e]
  exacts [zero_mem _, B.left_int V (involution_mem_order V hd) _ _, B.left_int V hd _ _]

theorem positive {G : I → _} {m : I → ℤ} (mG : HasModerateEntries G) (hm : Den m) (eG : mat X.ζ G = X.ζ m • X.A.gram B.e)
    {x : Fin B.n → I → Matrix (HomologyBasisIndex (8 * h)) (HomologyBasisIndex (8 * h)) ℤ} (mx : ∀ k, HasModerateEntries (x k))
    (l : ∀ k, (mat X.ζ fun i => (H.D (w i)).F) * mat X.ζ (x k) = ∑ l, B.e.repr (B.e l * X.π F) k • mat X.ζ (x l))
    (r : ∀ k, mat X.ζ (x k) * (mat X.ζ fun i => (H.D (w i)).F) = ∑ l, B.e.repr (X.π F * B.e l) k • mat X.ζ (x l)) :
    (∀ k, ∀ᶠ i in I.𝒰, x k i = 0) ∨
      ∀ᶠ i in I.𝒰, 0 < ∑ k, ∑ l, G i k l * (adj (H.D (w i)).ψ (H.D (w i)).ψ (x k i) * x l i).trace := by
  obtain ⟨χ, hχ⟩ : ∃ χ : X.E →ₗ[X.K] Matrix (HomologyBasisIndex (8 * h)) (HomologyBasisIndex (8 * h)) X.K, ∀ z, χ z = ∑ k, X.A.tr (z * B.e k) • mat X.ζ (x k) :=
    ⟨∑ k, (X.A.tr ∘ₗ .mulRight _ (B.e k)).smulRight (mat X.ζ (x k)), by simp⟩
  have sum (z) (f : Fin B.n → X.E) :
      ∑ k, X.A.tr (z * B.e k) • ∑ l, B.e.repr (f l) k • mat X.ζ (x l) = ∑ l, X.A.tr (z * f l) • mat X.ζ (x l) := by
    simp only [Finset.smul_sum]
    refine Finset.sum_comm.trans (Finset.sum_congr rfl fun l _ => ?_)
    conv_rhs => rw [← B.e.sum_repr (f l)]
    simp only [Finset.mul_sum, map_sum, Finset.sum_smul, mul_smul_comm, map_smul, smul_smul, smul_eq_mul, mul_comm]
  obtain ⟨v, hv, m', hm', e⟩ := B.exists_vector V χ
    (fun d hd a b => by
      rw [hχ, Matrix.sum_apply]; exact sum_mem fun k _ => X.Zn.mul_mem (ord_two V hd (B.mem k)) (mat_mem_Zn (mx k) a b))
    (fun z => by simp only [hχ, Finset.mul_sum, mul_smul_comm, l, sum, mul_assoc, X.A.comm (X.π F)])
    fun z => by simp only [hχ, Finset.sum_mul, smul_mul_assoc, r, sum, mul_assoc]
  obtain ⟨-, -, mψ, -⟩ := H.moderate V.moderate
  refine (V.positive (m := m) (u := fun i => m' i * m' i * ∑ k, ∑ l, G i k l * (adj (H.D (w i)).ψ (H.D (w i)).ψ (x k i) * x l i).trace)
    hv (X.equals_iff.2 ⟨hm, ?_, ?_⟩)).imp (fun null k => eq_of_mat (X := X.toStarField) (mx k) (.const' 0) ?_)
    fun pos => pos.mono fun i p => pos_of_mul_pos_right p (mul_self_nonneg _)
  · simp only [Int.cast_mul, Int.cast_sum]
    exact (hm'.1.moderate.mul hm'.1.moderate).mul <| .sum fun k _ => .sum fun l _ =>
      (mG k l).mul ((modM_adj mψ mψ (mx k)).mul' (mx l)).trace'
  · have g (k l) : (X.ζ fun i => G i k l) = X.ζ m * ∑ j, X.A.tr (X.A.dag (X.A.α j) * B.e k) * X.A.tr (X.A.β j * B.e l) := by
      simp only [X.A.trace_involution₂_mul (X.A.α _), X.A.comm (X.A.β _), X.A.isDual _ _]
      exact congrFun₂ eG k l
    rw [θ_quad _ e]
    simp only [hom_mul, hom_sum, hom_trace, adj, mat_mul, mat_transpose, g, hχ, transpose_sum, transpose_smul]
    simp only [Finset.mul_sum, Finset.sum_mul, trace_sum, mul_smul_comm, smul_mul_assoc, trace_smul, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Eq.trans (Finset.sum_congr rfl fun l _ => ?_) Finset.sum_comm
    refine Finset.sum_comm.trans (Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring)
  · have := e (X.A.dual B.e k)
    rw [(X.mat_π_eq (y := fun _ => 0)).2 (by simpa using null), mat_zero, show X.A.app 0 _ = 0 by ext; simp [Frob.app]] at this
    simpa [hχ, X.A.tr_dual, Finsupp.single_apply, X.ζ_ne_zero hm', mat_zero] using this.symm

theorem exists_variety (pol : Polarises H w) : ∃ Φ ψ : I → Matrix (HomologyBasisIndex (4 * B.n)) (HomologyBasisIndex (4 * B.n)) ℤ, HasModerateEntries Φ ∧ HasModerateEntries ψ ∧
    (∀ᶠ i in I.𝒰, ∃ D : DeligneModule (4 * B.n) (w i).p (w i).P (w i).j, D.F = Φ i ∧ D.ψ = ψ i) ∧
    mat X.ζ Φ = X.A.φ B.e (X.π F) ∧ ∀ d, (X.A.φ B.e d)ᵀ * mat X.ζ ψ = mat X.ζ ψ * X.A.φ B.e (X.A.dag d) := by
  have left {f} (hf : f = X.π F ∨ f = X.A.dag (X.π F)) := exists_mat (A := Algebra.leftMulMatrix B.e f) fun k l => by
    rw [Algebra.leftMulMatrix_eq_repr_mul]; exact (B.stable hf k l).1
  have right {f} (hf : f = X.π F ∨ f = X.A.dag (X.π F)) := exists_mat (A := Frob.right B.e f) fun k l => by rw [Frob.right_apply]; exact (B.stable hf k l).2
  obtain ⟨L, mL, eL⟩ := left (.inl rfl)
  obtain ⟨L', mL', eL'⟩ := left (.inr rfl)
  obtain ⟨R, mR, eR⟩ := right (.inl rfl)
  obtain ⟨R', mR', eR'⟩ := right (.inr rfl)
  obtain ⟨m, hm, G, mG, eG⟩ := exists_mats (A := fun _ : Unit => X.A.gram B.e) fun _ k l => ord_two V (involution_mem_order V (B.mem k)) (B.mem l)
  obtain ⟨ψ, mψ, good⟩ := pol B.n (G ()) L L' R R' V.moderate (mG ()) mL mL' mR mR' (by
    filter_upwards [root V _ mL mL' eL eL',
      root V (Frob.rightT B.e) mR.transpose' mR'.transpose' (congrArg transpose eR) (congrArg transpose eR'),
      eq_of_mat (X := X.toStarField) (mG ()).transpose' (mG ()) (by rw [mat_transpose, eG, transpose_smul, X.A.gram_symm]),
      eq_of_mul (X := X) mL mR mR mL (by rw [eL, eR, Frob.left_right]),
      eq_of_mul (X := X) mL.transpose' (mG ()) (mG ()) mL' (by simp [mat_transpose, eL, eL', eG, X.A.gram_left]),
      eq_of_mul (X := X) mR.transpose' (mG ()) (mG ()) mR' (by simp [mat_transpose, eR, eR', eG, X.A.gram_right])]
      with i l r symm comm a b
    refine ⟨symm, comm, l.1, ?_, l.2.1, by simpa using congrArg transpose r.2.2, a, b⟩
    simpa only [Polynomial.aeval_eq_sum_range, transpose_sum, transpose_smul, transpose_pow, transpose_transpose, transpose_zero]
      using congrArg transpose r.1)
    fun x mx l r => B.positive V (mG ()) hm (eG ()) mx
      (fun k => by simpa only [mat_mul, mat_sum, mat_ζ_smul, ← mat_apply, eR, Frob.right_apply] using X.mat_congr (l k))
      fun k => by simpa only [mat_mul, mat_sum, mat_ζ_smul, ← mat_apply, eL, Algebra.leftMulMatrix_eq_repr_mul] using X.mat_congr (r k)
  refine ⟨_, ψ, modM_blk mL'.transpose' mL, mψ, good.mono fun _ => And.left, by rw [mat_blk, mat_transpose, eL, eL']; rfl, fun d => ?_⟩
  have (d) (hd : d ∈ X.ord Λ) : (X.A.φ B.e d)ᵀ * mat X.ζ ψ = mat X.ζ ψ * X.A.φ B.e (X.A.dag d) := by
    obtain ⟨m', hm', A, mA, eA⟩ := exists_mats (A := fun k => Algebra.leftMulMatrix B.e (![d, X.A.dag d] k))
      (Fin.forall_fin_two.2 ⟨B.left_int V hd, B.left_int V (involution_mem_order V hd)⟩)
    have : ∀ᶠ i in I.𝒰, (blk (A 1 i)ᵀ (A 0 i))ᵀ * ψ i = ψ i * blk (A 0 i)ᵀ (A 1 i) := by
      filter_upwards [good,
        eq_of_mul (X := X) (mA 0).transpose' (mG ()) (mG ()) (mA 1) (by simp [mat_transpose, eA, eG, X.A.gram_left, smul_comm (X.ζ m)]),
        eq_of_mul (X := X) (mA 0) mR mR (mA 0) (by simp [eA, eR, Frob.left_right]),
        eq_of_mul (X := X) (mA 1) mR mR (mA 1) (by simp [eA, eR, Frob.left_right])] with i h using h.2 _ _
    have := X.mat_congr this
    simp only [mat_mul, mat_transpose, mat_blk, eA, transpose_smul, blk_smul', smul_mul_assoc, mul_smul_comm] at this
    simpa [X.A.φ_apply, X.A.daggerDagger] using smul_right_injective _ (X.ζ_ne_zero hm') this
  rw [← B.e.sum_repr d]
  simp only [map_sum, map_smul, transpose_sum, transpose_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    this _ (B.mem _)]

end Lat
end ShtukaTheory.Abelian.Order.Hull

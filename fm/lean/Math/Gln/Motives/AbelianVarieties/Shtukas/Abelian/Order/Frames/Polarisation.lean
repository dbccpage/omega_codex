import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Order.Frames.Zarhin
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Order.Frames.Transfer

noncomputable section
namespace ShtukaTheory.Abelian.Order.WeilPolynomialFrames
open Matrix Polynomial Filter Finset
open scoped Kronecker ComplexConjugate

variable {h g : ℕ} {c₀ : ℝ} {w : Weil h c₀} {ι κ : Type} [Fintype ι] [Fintype κ]

def tensorVector₂ (s : ι → ℂ) (t : κ → ℂ) : ι × κ → ℂ := fun a => s a.1 * t a.2

omit [Fintype ι] [Fintype κ] in
theorem tensorVector_ne_zero₂ {s : ι → ℂ} {t : κ → ℂ} (a : s ≠ 0) (b : t ≠ 0) : tensorVector₂ s t ≠ 0 := by
  obtain ⟨x, a⟩ := Function.ne_iff.1 a
  obtain ⟨y, b⟩ := Function.ne_iff.1 b
  exact Function.ne_iff.2 ⟨(x, y), mul_ne_zero a b⟩

theorem act_kronecker_tensor (A : Matrix ι ι ℤ) (B : Matrix κ κ ℤ) (s t) : act (A ⊗ₖ B) (tensorVector₂ s t) = tensorVector₂ (act A s) (act B t) := by
  ext
  simp only [act_apply, tensorVector₂, Fintype.sum_prod_type, sum_mul_sum, kroneckerMap_apply, Int.cast_mul]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem form_kronecker_tensor (A : Matrix ι ι ℤ) (B : Matrix κ κ ℤ) (s t) :
    form (A ⊗ₖ B) (tensorVector₂ s t) (tensorVector₂ s t) = form A s s * form B t t := by
  simp only [form, act_kronecker_tensor, dotProduct, tensorVector₂, Fintype.sum_prod_type, sum_mul_sum, Pi.star_apply, star_mul']
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

variable [DecidableEq ι] [DecidableEq κ]

theorem act_one (t : ι → ℂ) : act (1 : Matrix ι ι ℤ) t = t := by simp [act, intMat]

def eqs (Ψ : Matrix κ κ ℤ) (L R : Matrix ι ι ℤ) : Matrix ((ι × κ × κ) ⊕ (ι × κ × κ)) (ι × κ × κ) ℤ :=
  fromRows (1 ⊗ₖ (Ψ ⊗ₖ 1) - R ⊗ₖ (1 ⊗ₖ 1)) (1 ⊗ₖ (1 ⊗ₖ Ψᵀ) - L ⊗ₖ (1 ⊗ₖ 1))

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
theorem modM_rows {I : Index} {A B : I → Matrix ι κ ℤ} (a : HasModerateEntries A) (b : HasModerateEntries B) : HasModerateEntries fun i => fromRows (A i) (B i)
  | .inl x => a x
  | .inr x => b x

theorem moderate_equations {I : Index} {Ψ : I → Matrix κ κ ℤ} {L R : I → Matrix ι ι ℤ} (mF : HasModerateEntries Ψ) (mL : HasModerateEntries L) (mR : HasModerateEntries R) :
    HasModerateEntries fun i => eqs (Ψ i) (L i) (R i) := by
  have one := modM_const (I := I) (1 : Matrix κ κ ℤ)
  have one' := modM_const (I := I) (1 : Matrix ι ι ℤ)
  have := modM_rows (modM_sub (modM_kronecker one' (modM_kronecker mF one)) (modM_kronecker mR (modM_kronecker one one)))
    (modM_sub (modM_kronecker one' (modM_kronecker one (modM_transpose mF))) (modM_kronecker mL (modM_kronecker one one)))
  exact this

theorem Rel.iff_root {S : Type} [Ring S] {F V : S} (e : F * V = w.p) (e' : V * F = w.p) (reg : IsLeftRegular (w.p : S))
    (f : ℤ →+* S) : Rel w F V ↔ w.P.eval₂ f F = 0 := by
  rw [Subsingleton.elim f (algebraMap ℤ S), ← aeval_def]
  exact ⟨Rel.root, fun r => .of_root e e' r reg⟩

theorem Rel.root' {F V : Matrix ι ι ℤ} (r : Rel w F V) : aeval F w.P = 0 := by
  rw [aeval_def]
  exact (Rel.iff_root r.mul r.mul' (regular w.prime.ne_zero) _).1 r

theorem Rel.of_matrix {F V : Matrix ι ι ℤ} (e : F * V = w.p) (root : aeval F w.P = 0) : Rel w F V := by
  rw [aeval_def] at root
  exact (Rel.iff_root e ((commute_V (A := F) w.prime.ne_zero e rfl).symm.trans e) (regular w.prime.ne_zero) _).2 root

theorem sign_of_pos (D : DeligneModule g w.p w.P w.j) (eigen : ∀ z : ℂ, aeval z w.P = 0 → ∃ t ≠ 0, act D.F t = z • t)
    {G L R : Matrix ι ι ℤ} (pos : ∀ t ≠ 0, act (eqs D.F L R) t = 0 → 0 < (form (G ⊗ₖ (D.ψ ⊗ₖ D.ψ⁻¹ᵀ)) t t).re)
    {y z : ℂ} (hy : aeval y w.P = 0) (hz : aeval z w.P = 0) {t} (ne : t ≠ 0) (l : act L t = z • t) (r : act R t = y • t) :
    0 < (aeval y w.j).im * (aeval z w.j).im * (form G t t).re := by
  obtain ⟨s, ns, es⟩ := eigen y hy
  obtain ⟨s', ns', es'⟩ := eigen _ (root_conj w hz)
  have inv : D.ψ⁻¹ * D.ψ = 1 := nonsing_inv_mul _ (by simp [D.principal])
  have e : act D.Fᵀ (act D.ψ s') = z • act D.ψ s' := smul_right_injective _ (root_ne_zero w (root_conj w hz)) <| by
    have := congrArg (act · s') D.similitude
    simp only [act_mul, es', map_smul] at this
    simp only [this, smul_smul, mul_comm _ z, mul_conj w hz]
    ext
    simp only [act_apply, Matrix.smul_apply, Pi.smul_apply]
    simp [-Fintype.sum_sum_type, Finset.mul_sum, mul_assoc]
  have k := pos (tensorVector₂ t (tensorVector₂ s (act D.ψ s'))) (tensorVector_ne_zero₂ ne (tensorVector_ne_zero₂ ns fun e => ns' (by
    rw [← act_one s', ← inv, act_mul, e, map_zero]))) <| by
      have sub (A B : Matrix (ι × HomologyBasisIndex g × HomologyBasisIndex g) (ι × HomologyBasisIndex g × HomologyBasisIndex g) ℤ) (t a) : act (A - B) t a = act A t a - act B t a := by
        simp [act_apply, sub_mul]
      ext (a | a) <;> refine (sub _ _ _ a).trans ?_ <;> simp only [act_kronecker_tensor, act_one, l, r, es, e] <;> simp [tensorVector₂] <;> ring
  rw [form_kronecker_tensor, form_kronecker_tensor, ← form_mul_right, ← form_mul_left, ← mul_assoc D.ψᵀ, ← transpose_mul, inv, transpose_one,
    one_mul] at k
  have re (s : HomologyBasisIndex g → ℂ) : (form D.ψ s s).re = 0 := by
    have := congrArg Complex.re (form_transpose D.ψ s s)
    rw [D.alternating, ← neg_one_zsmul, form_zsmul] at this
    simp at this
    linarith
  have a := pos_deligne D y hy s ns es
  have b := pos_deligne D _ (root_conj w hz) s' ns' es'
  rw [form_smul_left] at a b
  rw [aeval_conj] at b
  simp only [Complex.mul_re, Complex.mul_im, re, Complex.conj_im] at a b k
  have := mul_pos (mul_pos a b) k
  exact pos_of_mul_pos_left (b := ((form D.ψ s s).im * (form D.ψ s' s').im) ^ 2) (by linarith) (sq_nonneg _)

theorem adj_poly {G R A B : Matrix ι ι ℤ} {n : ℕ} (η : Fin n → ℤ) (a : Aᵀ * G = G * B) (b : Bᵀ * G = G * A)
    (ca : A * R = R * A) (cb : B * R = R * B) :
    Aᵀ * (G * poly η R - (G * poly η R)ᵀ) = (G * poly η R - (G * poly η R)ᵀ) * B :=
  alt_adj (by rw [← mul_assoc, a, mul_assoc, commute_poly η cb, mul_assoc])
    (by rw [← mul_assoc, b, mul_assoc, commute_poly η ca, mul_assoc])

theorem modM_poly {I : Index} {w : I → Weil h c₀} (m : I.Moderate fun i => (w i).p) {η : Weil h c₀ → Fin (2 * h) → ℤ}
    (t : ∀ k, (fun w => (η w k : ℂ)) ∈ tame h c₀) {G R : I → Matrix ι ι ℤ} (a : HasModerateEntries G) (b : HasModerateEntries R) :
    HasModerateEntries fun i => G i * poly (η (w i)) (R i) - (G i * poly (η (w i)) (R i))ᵀ :=
  have := modM_mul a (modM_sum (s := univ) fun k => modM_smul (tame_int (t k) m) (modM_pow b k))
  modM_sub this (modM_transpose this)

omit [DecidableEq ι] in
theorem adj_of_symm {G A B : Matrix ι ι ℤ} (s : Gᵀ = G) (a : Aᵀ * G = G * B) : Bᵀ * G = G * A := by
  simpa [s] using (congrArg transpose a).symm

theorem pol_of_sign {G L L' R R' : Matrix ι ι ℤ} (B : Bimodule w G L L' R R') {n : ℕ} {η : Fin n → ℤ}
    (hη : ∀ y : ℂ, aeval y w.P = 0 → 0 < ((∑ k, η k * y ^ k.val) * conj (aeval y w.j)).re)
    (sign : ∀ y z : ℂ, aeval y w.P = 0 → aeval z w.P = 0 → ∀ t ≠ 0, act L t = z • t → act R t = y • t →
      0 < (aeval y w.j).im * (aeval z w.j).im * (form G t t).re) : Pol w L L' (G * poly η R - (G * poly η R)ᵀ) := by
  have p := w.prime.ne_zero
  refine ⟨.of_matrix B.mul_L B.root_L, by rw [transpose_sub, transpose_transpose, neg_sub],
    adj_poly η B.adj_L (adj_of_symm B.symm B.adj_L) B.commute (commute_V p B.mul_L B.commute.symm).symm,
    fun z hz t ne e => ?_⟩
  have c := (commute_V (A := R) p B.mul_R rfl).symm
  have sim := sim_of_adj (adj_poly (R := R) η B.adj_R (adj_of_symm B.symm B.adj_R) rfl c) (c.trans B.mul_R)
  obtain ⟨J, hJ⟩ : ∃ J : Module.End ℂ (ι → ℂ), ∀ t, J t = aeval z w.j • t := ⟨LinearMap.lsmul ℂ _ _, fun _ => rfl⟩
  rw [← hJ]
  refine pos_of_eigen w B.root_R sim J (fun y t e => by rw [hJ, map_smul, e, smul_comm])
    (C := Module.End.eigenspace (act L) z)
    (fun t => ?_) (fun y hy t l ne r => ?_) (Module.End.mem_eigenspace_iff.2 e) ne
  · simp only [Submodule.mem_comap, Module.End.mem_eigenspace_iff]
    intro e
    rw [← act_mul, B.commute, act_mul, e, map_smul]
  have a := sign y z hy hz t ne (Module.End.mem_eigenspace_iff.1 l) r
  have b := hη y hy
  have im : (form G t t).im = 0 := Complex.conj_eq_iff_im.1 (by rw [← form_transpose, B.symm])
  rw [hJ, re_form_alt, form_mul_right, act_poly η r, form_smul_right]
  generalize ∑ k, η k * y ^ k.val = x at b
  generalize form G t t = q at a im
  generalize aeval z w.j = j at a
  have := mul_pos a b
  rcases j_eq w hy with e | e <;>
    simp only [e, Complex.mul_re, Complex.mul_im, im, Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im,
      Complex.I_re, Complex.I_im] at this ⊢ <;> linarith only [this]

omit [DecidableEq ι] in
theorem quad_eq (G : Matrix ι ι ℤ) (ψ : Matrix κ κ ℤ) (x : ι × κ × κ → ℤ) : x ⬝ᵥ (G ⊗ₖ (ψ ⊗ₖ ψ⁻¹ᵀ)) *ᵥ x =
    ∑ k, ∑ l, G k l * (adj ψ ψ (.of fun a b => x (k, a, b)) * Matrix.of fun a b => x (l, a, b)).trace := by
  simp only [adj, trace, Matrix.diag, mul_apply, dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul]
  simp only [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv ⟨fun ⟨⟨k, c, b⟩, l, d, a⟩ => (k, l, a, d, c, b), fun ⟨k, l, a, d, c, b⟩ => ((k, c, b), l, d, a),
    fun _ => rfl, fun _ => rfl⟩ _ _ fun ⟨⟨k, c, b⟩, l, d, a⟩ => ?_
  simp only [kroneckerMap_apply, transpose_apply, Equiv.coe_fn_mk, of_apply]
  ring

end WeilPolynomialFrames

open WeilPolynomialFrames Matrix Polynomial Filter Finset in
open scoped Kronecker ComplexConjugate in
theorem polarises {h : ℕ} {c₀ : ℝ} {I : Index} (H : Frames h c₀) (w : I → Weil h c₀) : Polarises H w := by
  intro n G L L' R R' mp mG mL _ mR _ bi pos
  obtain ⟨mF, -, mψ, mψ', -⟩ := H.moderate mp
  obtain ⟨η, tη, hη⟩ := exists_signs (h := h) H.pos' (fun w z => conj (aeval z w.j)) fun w z => by rw [aeval_conj]
  have mA := moderate_equations mF mL mR
  have key := transfer (modM_kronecker mG (modM_kronecker mψ (modM_transpose mψ'))) mA fun x mx e => by
    simp only [quad_eq]
    refine (pos (fun k i => .of fun a b => x i (k, a, b)) (fun k a b => mx _) (fun k => e.mono fun i e => ?_)
      fun k => e.mono fun i e => ?_).imp_left fun z => (eventually_all.2 z).mono fun i z =>
        funext fun a => congrFun₂ (z a.1) a.2.1 a.2.2
    · ext a b
      have := congrFun e (.inl (k, a, b))
      simp only [Matrix.sum_apply, Matrix.smul_apply]
      simpa [-Fintype.sum_sum_type, eqs, mulVec, dotProduct, sub_mul, sub_eq_zero, Fintype.sum_prod_type, one_apply,
        mul_apply, ite_and] using this
    · ext a b
      have := congrFun e (.inr (k, a, b))
      simp only [Matrix.sum_apply, Matrix.smul_apply]
      simpa [-Fintype.sum_sum_type, eqs, mulVec, dotProduct, sub_mul, sub_eq_zero, Fintype.sum_prod_type, one_apply,
        mul_apply, ite_and, mul_comm (x i _)] using this
  refine ⟨_, modM_zarhinMatrix (eight n) (modM_poly mp tη mG mR), ?_⟩
  filter_upwards [key, bi] with i key B
  simp only [blk_eq]
  exact ⟨(pol_of_sign B (fun y hy => hη _ y hy (by rcases j_eq _ hy with e | e <;> simp [e]))
    fun y z hy hz t => sign_of_pos _ (H.eigen _) key hy hz).deligne _,
    fun A A' a ca cb => zarhinMatrix_adj _ (adj_poly _ a (adj_of_symm B.symm a) ca cb)⟩

end ShtukaTheory.Abelian.Order

import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.GeneratedSubfields
import Gln.GaussianModel.Foundations.Laurent.Series.Substitution

noncomputable section
namespace GaussianFoundations.Laurent
open Function Polynomial
variable {F R R' : Type} [OpField F] [OpField R] [OpField R']

section
open Lin.Sub Op
variable {L : Lin} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem Op.le_rk_null [Ranked L] (A : κ → ι → Op L) : Fintype.card ι ≤ rk (null A) + Fintype.card κ := by
  classical
  let Γ := null fun k => Sum.elim (A k) fun l => if k = l then -1 else 0
  have r v w : Γ.Rel v w ↔ (fun k => ∑ i, A k i (v i)) = w := by simp [Γ, Lin.Sub.Rel, DFunLike.ite_apply, add_neg_eq_zero, funext_iff]
  have h := (rk_map_fst_add Γ).trans (rk_map_snd_add Γ).symm
  rw [show Γ.map .fst = ⊤ by ext; rw [mem_map_fst]; simp [r], show Γ.comap .inl = null A by ext v; simpa [Lin.Sub.Rel, funext_iff] using r v 0, rk_top] at h
  simp only [← Nat.card_eq_fintype_card]; linarith [rk_le_card (Γ.map .snd), rk_nonneg (Γ.comap .inr)]

theorem sum_kernels_le [Tensor L] [Complete L] [Products L] (φ : F →ₒ Op L) {q : F[X]} (h : q.coeff 0 = 1) {s : ι → Scalar (Op L)}
    (j : Injective s) (z : ∀ i, s i ≠ 0) : ∑ i, (1 - ‖φ.evalAt (s i) q‖) ≤ q.natDegree := by
  classical
  let c := algebraMap (Scalar (Op L)) (Op L)
  let A (k : Fin q.natDegree) (i : ι × Unit) := c (s i.1 ^ k.1)
  let K := Lin.Sub.pi fun i => (φ.evalAt (s i) q).ker
  suffices e : K ⊓ null A = ⊥ by
    have := rk_sup_add_inf K (null A)
    rw [e, rk_bot, show rk K = ∑ i, (1 - ‖φ.evalAt (s i) q‖) by simp only [K, rk_pi, rk_ker]] at this
    have a := le_rk_null A
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card] at a
    linarith [rk_le_card (K ⊔ null A)]
  refine bot_unique fun v ⟨k, a⟩ => funext fun ⟨i, ()⟩ => ?_
  let u (n : ℤ) := ∑ i, c (s i ^ n) (v (i, ()))
  have step n : ∑ m ∈ .range (q.natDegree + 1), φ (q.coeff m) (u (n + m)) = 0 := by
    simp only [u, map_sum]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => Eq.trans ?_ ((congrArg (c (s i ^ n)) (mem_ker.1 (Lin.Sub.mem_pi.1 k i))).trans (map_zero _))
    simp only [← Op.mul_apply, ← Op.sum_apply]; congr 1
    rw [Algebra.commutes, show φ.evalAt (s i) q = _ from eval₂_eq_sum_range .., Finset.sum_mul]
    simp only [add_comm n, zpow_add₀ (z i), zpow_natCast, map_mul, map_pow, mul_assoc]; rfl
  have zero (m : ℕ) : ∀ n : ℤ, -m ≤ n → n < q.natDegree → u n = 0 := by
    induction m with
    | zero => intro n p l; lift n to ℕ using p; simpa only [u, zpow_natCast, Fintype.sum_prod_type, Fintype.sum_unique] using! mem_null.1 a ⟨n, by omega⟩
    | succ m ih =>
      intro n p l
      obtain p | p := p.eq_or_lt; swap; · exact ih n (by omega) l
      have := step n
      rw [Finset.sum_range_succ', Finset.sum_eq_zero fun k b => by rw [ih _ (by omega) (by grind), map_zero]] at this
      simpa [h] using this
  have poly (f : (Scalar (Op L))[X]) : ∑ i, c (f.eval (s i)⁻¹ * (s i)⁻¹) (v (i, ())) = 0 := by
    induction f using Polynomial.induction_on' with
    | add f g p q => simp only [eval_add, add_mul, map_add, Op.add_apply, Finset.sum_add_distrib, p, q, add_zero]
    | monomial n b =>
      simpa only [u, zpow_neg, zpow_natCast, eval_monomial, mul_assoc, ← pow_succ, inv_pow, map_mul, Op.mul_apply, map_sum, map_zero, ← mul_inv] using
        congrArg (c b) (zero (n + 1) _ le_rfl (by omega))
  have := poly (C (s i) * Lagrange.basis .univ (fun i => (s i)⁻¹) i)
  rw [Fintype.sum_eq_single i fun k n => by simp [Lagrange.eval_basis_of_ne (v := fun i => (s i)⁻¹) n.symm]] at this
  simpa [Lagrange.eval_basis_self (v := fun i => (s i)⁻¹) (inv_injective.comp j).injOn, z] using this

end

@[simp] theorem OpHom.evalAt_zero (i : F →ₒ R) (p) : i.evalAt 0 p = i (p.coeff 0) := by simp [evalAt]

theorem exists_shift (i : F →ₒ R) (φ : R →ₒ R') (c : Scalar R) (p : F[X]) : ∃ q, ∀ s, φ.evalAt s q = (φ.comp i).evalAt (φ.scalar c + s) p := by
  induction p using Polynomial.induction_on' with
  | add _ _ p q => obtain ⟨p, h⟩ := p; obtain ⟨q, k⟩ := q; exact ⟨p + q, by simp [h, k]⟩
  | monomial n x => exact ⟨C (i x) * (C (algebraMap _ R c) + X) ^ n, by simp [← C_mul_X_pow_eq_monomial]⟩

theorem rank_evalAt_le (i : F →ₒ R) (c : Scalar R) (p : F[X]) : ‖i.evalAt c p‖ ≤ ‖Ser.C.evalAt (Ser.t F) p‖ := by
  let s (n : ℕ) := Ser.t R ^ (n + 1) - Ser.C.scalar c
  have j : Injective s := fun m n e => by
    by_contra k; simpa [sub_eq_zero, k] using congrArg (fun a => Ser.coeff (m + 1 : ℕ) (a • (1 : Ser R))) (sub_left_inj.1 e)
  have z n : s n ≠ 0 := fun e => by
    have := congrArg (fun a => Ser.coeff (n + 1 : ℕ) (a • (1 : Ser R))) (sub_eq_zero.1 e)
    simp only [Ser.coeff_pow_smul] at this; simp [Algebra.smul_def, show (n : ℤ) + 1 ≠ 0 by omega] at this
  have key (q : R[X]) (h : q.coeff 0 = 1) : 1 ≤ ‖Ser.C.evalAt (s 0) q‖ := by
    have e n : ‖Ser.C.evalAt (s n) q‖ = ‖Ser.C.evalAt (s 0) q‖ := by
      rw [eq_comm, ← (Ser.expand (n + 1)).rank_map, OpHom.map_evalAt]; simp [s]
    by_contra! l
    obtain ⟨n, l⟩ := exists_lt_nsmul (sub_pos.2 l) q.natDegree
    have k := sum_kernels_le ((toOp (Ser R)).comp Ser.C) h ((toOp _).scalar.injective.comp (j.comp (Fin.val_injective (n := n)))) (by simp [z])
    exact l.not_ge (by simpa only [comp_apply, ← OpHom.map_evalAt, OpHom.rank_map, fun i : Fin n => e i, Finset.sum_const, Finset.card_fin] using k)
  obtain ⟨q, e⟩ := exists_shift i Ser.C c p
  obtain ⟨y, r⟩ := OpField.regular (q.coeff 0)
  have l := key (q * C y + C (1 - q.coeff 0 * y)) (by simp)
  grw [map_add, norm_add_le, map_mul, rank_mul_le_left, OpHom.evalAt_C, OpHom.rank_map, rank_one_sub (by rw [← mul_assoc, r]), rank_mul_quasi r] at l
  have a : ‖q.coeff 0‖ = ‖i.evalAt c p‖ := by simpa [← OpHom.map_evalAt] using congrArg norm (e 0)
  have b : ‖Ser.C.evalAt (Ser.t F) p‖ = ‖Ser.C.evalAt (s 0) q‖ := by rw [← (Ser.map i).rank_map, OpHom.map_evalAt]; simp [e, s]
  linarith

theorem rank_evalAt_add (i : F →ₒ R) (c : Scalar R) (p : F[X]) : ‖(Ser.C.comp i).evalAt (Ser.C.scalar c + Ser.t R) p‖ = ‖Ser.C.evalAt (Ser.t F) p‖ := by
  obtain ⟨q, e⟩ := exists_shift i Ser.C c p
  refine (rank_evalAt_le ..).antisymm ?_
  rw [← (Ser.map i).rank_map, OpHom.map_evalAt]
  simpa [e] using rank_evalAt_le Ser.C (Ser.t R - Ser.C.scalar c) q

variable (F) in
structure RatFn.Model where
  E : Type
  [field : OpField E]
  C : F →ₒ E
  var : Scalar E
  generates : Generates (Sum.elim C fun _ : Unit => algebraMap _ E var)
  rank (p) : ‖C.evalAt var p‖ = ‖Ser.C.evalAt (Ser.t F) p‖

variable (F) in
def RatFn.model : Model F := Classical.choice <|
  let ⟨E, _, k, t, j, g, e, q⟩ := exists_adjoin Ser.C fun _ : Unit => Ser.t F
  ⟨E, k, t (), g, fun p => by rw [← j.rank_map, j.map_evalAt, e, q]⟩

def RatFn (F : Type) [OpField F] : Type := (RatFn.model F).E

namespace RatFn

instance : OpField (RatFn F) := (model F).field

protected def C : F →ₒ RatFn F := (model F).C

variable (F) in
def var : Scalar (RatFn F) := (model F).var

theorem generates : Generates (Sum.elim RatFn.C fun _ : Unit => algebraMap _ (RatFn F) (var F)) := (model F).generates
theorem rank_evalAt (p) : ‖RatFn.C.evalAt (var F) p‖ = ‖Ser.C.evalAt (Ser.t F) p‖ := (model F).rank p

theorem hom_ext {φ ψ : RatFn F →ₒ R} (c : ∀ x, φ (RatFn.C x) = ψ (RatFn.C x)) (v : φ.scalar (var F) = ψ.scalar (var F)) : φ = ψ :=
  Generates.ext generates (Sum.forall.2 ⟨c, fun _ => congrArg (algebraMap _ R) v⟩)

theorem exists_hom (i : F →ₒ R) (s : Scalar R) (h : ∀ p, ‖Ser.C.evalAt (Ser.t F) p‖ ≤ ‖i.evalAt s p‖) :
    ∃ φ : RatFn F →ₒ R, φ.comp RatFn.C = i ∧ φ.scalar (var F) = s :=
  Generates.substitute generates i s fun p => ((rank_evalAt_le ..).antisymm (h p)).trans (rank_evalAt p).symm

theorem exists_expansion (c : Scalar F) : ∃ φ : RatFn F →ₒ Ser F, φ.comp RatFn.C = Ser.C ∧ φ.scalar (var F) = Ser.C.scalar c + Ser.t F :=
  exists_hom _ _ fun p => (rank_evalAt_add (.id F) c p).ge

def expansion (c : Scalar F) : RatFn F →ₒ Ser F := (exists_expansion c).choose

@[simp] theorem expansion_comp_C (c : Scalar F) : (expansion c).comp RatFn.C = Ser.C := (exists_expansion c).choose_spec.1
@[simp] theorem expansion_C (c : Scalar F) (x) : expansion c (RatFn.C x) = Ser.C x := DFunLike.congr_fun (expansion_comp_C c) x
@[simp] theorem expansion_var (c : Scalar F) : (expansion c).scalar (var F) = Ser.C.scalar c + Ser.t F := (exists_expansion c).choose_spec.2
@[simp] theorem var_ne_zero : var F ≠ 0 := fun h => by simpa [h] using (expansion_var (0 : Scalar F)).symm

end RatFn
end GaussianFoundations.Laurent

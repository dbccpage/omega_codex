import Gln.GaussianModel.QuaternionForms.Length.Packing.Rank

noncomputable section
namespace QuaternionForms.Mx
open GaussianFoundations.Laurent Function MulOpposite Matrix
open scoped ENNReal Kronecker

variable {A ι κ μ ι' κ' μ' : Type} [NRing A] [Fintype κ] [Fintype κ'] {γ : Type*} [MulAction 𝔖 γ] {z : γ} {a : Matrix ι κ A}

theorem kronecker_mul {R : Type} [NRing R] (a : Matrix ι κ R) {a' : Matrix ι' κ' R} {b : Matrix κ μ R} (b' : Matrix κ' μ' R) (h : a' ⫫ b) :
    (a * b) ⊗ₖ (a' * b') = a ⊗ₖ a' * b ⊗ₖ b' := by
  ext i l
  simp only [mul_apply, kroneckerMap_apply, Fintype.sum_prod_type, Finset.sum_mul_sum]
  congr! 2; exact (entry_apart (entry_apart h).symm).comm.mul_mul_mul_comm ..

theorem diagonal_apart [DecidableEq ι] {x : A} (h : x ⫫ z) : (diagonal fun _ : ι => x) ⫫ z := h.of fun g e => by ext; simp [diagonal_apply, e]

variable [Fintype μ] [Fintype μ']

theorem img_kronecker_le {b : Matrix ι μ A} {a' : Matrix ι' κ' A} {b' : Matrix ι' μ' A} (l : Mx.img b ≤ Mx.img a) (l' : Mx.img b' ≤ Mx.img a')
    (h : a ⫫ a') (k : b ⫫ a') : Mx.img (b ⊗ₖ b') ≤ Mx.img (a ⊗ₖ a') := by
  obtain ⟨c, rfl, p⟩ := (h.prod k).exists_fresh (img_le_img.1 l) fun g f c e => by
    simp only [Prod.smul_mk, Prod.mk.injEq] at f; simpa only [copy_mul, f] using congrArg (g • ·) e
  obtain ⟨c', rfl⟩ := img_le_img.1 l'
  exact img_le_img.2 ⟨_, kronecker_mul _ _ p.symm⟩

variable [Fintype ι] [Fintype ι']

section
variable [DecidableEq ι] [DecidableEq ι'] {S : Matrix ι ι A} {S' : Matrix ι' ι' A} {x x' : A}

theorem img_kronecker {a' : Matrix ι' κ' A} (p : Mx.img a = spread S (img x)) (q : Mx.img a' = spread S' (img x')) (h : (a, S, x) ⫫ (a', S', x')) :
    Mx.img (a ⊗ₖ a') = spread (S ⊗ₖ S') (img (x * x')) := by
  obtain ⟨h₁, h₂, h₃⟩ : _ ∧ _ ∧ _ := (prod_apart.1 h).imp_right prod_apart.1
  replace h₃ := diagonal_apart (ι := ι) h₃
  have k := (h₁.prod (h₃.prod (Mx.mul_apart h₂ h₃))).symm
  obtain ⟨k₁, k₂, k₃⟩ : _ ∧ _ ∧ _ := (prod_apart.1 k).imp_right prod_apart.1
  replace k₃ := Mx.mul_apart k₂ (diagonal_apart k₃)
  rw [spread_img] at p q ⊢
  rw [← diagonal_kronecker_diagonal (fun _ => x) fun _ => x', ← kronecker_mul _ _ (by apart!)]
  exact le_antisymm (img_kronecker_le p.le q.le (by apart!) (by apart!)) (img_kronecker_le p.ge q.ge (by apart!) (by apart!))

theorem involution_kronecker (s : S * S = 1) (t : S' * S' = 1) (h : S' ⫫ S) : S ⊗ₖ S' * S ⊗ₖ S' = 1 := by simp [← kronecker_mul _ _ h, s, t]

end

variable [HasRank A] [Bezout A]

theorem exists_spread_apart [DecidableEq ι] {b : Matrix ι μ A} (h : (a, b) ⫫ z) :
    ∃ w : Matrix ι ι A × A × A, (w.1 * w.1 = 1 ∧ Mx.img a = spread w.1 (img w.2.1) ∧ Mx.img b = spread w.1 (img w.2.2)) ∧ w ⫫ z := by
  obtain ⟨S, x, y, k⟩ := exists_spread₂ (fg_img a) (fg_img b)
  refine h.exists_fresh ⟨(S, x, y), k⟩ fun g f w ⟨s, p, q⟩ => ?_
  let φ := MulSemiringAction.toRingHom 𝔖 A g
  replace p := congrArg (push φ) p; replace q := congrArg (push φ) q
  simp only [push_img, push_spread, RIdeal.push_img, Prod.smul_mk, Prod.mk.injEq] at p q f
  rw [← f.1, ← f.2]; exact ⟨involution_map s φ, p, q⟩

theorem Rk_kronecker [DecidableEq ι] [DecidableEq ι'] {b : Matrix ι μ A} {a' : Matrix ι' κ' A} {b' : Matrix ι' μ' A} (h : (a, b) ⫫ (a', b')) :
    Rk (Mx.img (a ⊗ₖ a')) (Mx.img (b ⊗ₖ (1 : Matrix ι' ι' A)) ⊔ Mx.img ((1 : Matrix ι ι A) ⊗ₖ b')) = Rk (Mx.img a) (Mx.img b) * Rk (Mx.img a') (Mx.img b') := by
  obtain ⟨⟨S, x, y⟩, ⟨s, p, q⟩, k⟩ := exists_spread_apart h
  obtain ⟨⟨S', x', y'⟩, ⟨s', p', q'⟩, k'⟩ := exists_spread_apart (h.prod k).symm
  dsimp only at *
  rw [img_kronecker p p' (by apart!), img_kronecker (S' := S') (x' := 1) q (by simp [spread_top s']) (by apart!),
    img_kronecker (S := S) (x := 1) (by simp [spread_top s]) q' (by apart!), ← spread_sup, gauge_spread (involution_kronecker s s' (by apart!)),
    p, q, p', q', gauge_spread s, gauge_spread s', mul_one, one_mul, Rk_img_mul (by apart!)]
  simpa using mul_mul_mul_comm ..

theorem rk_kronecker {b : Matrix ι' κ' A} (h : a ⫫ b) : rk (a ⊗ₖ b) = rk a * rk b := by
  classical
  simpa [← ENNReal.ofReal_mul, mul_nonneg] using Rk_kronecker (a := a) (a' := b) (b := (0 : Matrix ι κ A)) (b' := (0 : Matrix ι' κ' A))
    ((h.symm.of (by simp)).symm.of (by simp))

theorem rk_smul {e : A} (h : e ⫫ a) : rk (e • a) = rkOf e * rk a := by
  have := rk_kronecker (diagonal_apart (ι := Unit) h)
  rwa [rk_unit, ← rk_submatrix _ (Equiv.punitProd ι).symm (Equiv.punitProd κ).symm] at this

theorem rk_pack {e : A} (P : Packing e ι) (Q : Packing e κ) (h : e ⫫ a) : rkOf (pack P Q a) = rkOf e * rk a := by
  have l {ι κ μ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν] {a : Matrix ι κ A} {b : Matrix μ ν A} (x : Matrix μ ι A) (y : Matrix κ ν A) (h : b = x * a * y) :
    rk b ≤ rk a := h ▸ (rk_mul_le_left ..).trans (rk_mul_le_right ..)
  rw [← rk_smul h]
  refine (rk_unit (.of fun _ _ => pack P Q a)).symm.trans (le_antisymm (l (.of fun _ => P.inj) (.of fun j _ => Q.proj j) ?_)
    (l (.of fun i _ => P.proj i) (.of fun _ => Q.inj) ?_)) <;> ext i j
  · simpa [mul_apply, pack, ← mul_assoc, Finset.sum_mul] using Finset.sum_comm
  · have k : e * e = e := by nth_rw 1 [← P.proj_inj i]; rw [mul_assoc]; simp
    simp [mul_apply, proj_pack_inj, ← (entry_apart h.symm).comm.eq, mul_assoc (a i j), k]

end QuaternionForms.Mx

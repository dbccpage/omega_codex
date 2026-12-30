import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.FreeAction.Defs

noncomputable section
namespace FormsAsCovers.Summit.Model.Matrices
open CategoryTheory GaussianFoundations.Laurent QuaternionForms RamanujanBound Matrix Tests Tests.Filtration Finset
open Transport (mapRank)

variable {P A K α β : Type} [Ring A] [OpField K] {S : Tests.Space P} {d : ℕ} {F : Tests.Filtration S d A} {H : S.Convex} {n : S.under H → ℕ}
  {a b c : S.under H} {s : A} [Fintype α] [Fintype β] {M : GrMod (F.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} {R : Matrices F K n}

def glue {k : α → ℕ} {l : β → ℕ} (T : ∀ j i, Matrix (Fin (l j)) (Fin (k i)) K) : Matrix (Σ j, Fin (l j)) (Σ i, Fin (k i)) K := .of fun p q => T p.1 q.1 p.2 q.2

omit [Fintype β] in
theorem glue_mul [DecidableEq α] {k k' : α → ℕ} {l : β → ℕ} (T : ∀ j i, Matrix (Fin (l j)) (Fin (k i)) K) (U : ∀ i, Matrix (Fin (k i)) (Fin (k' i)) K) :
    glue (fun j i => T j i * U i) = glue T * blockDiagonal' U := by
  ext p ⟨i, x⟩
  rw [Matrix.mul_apply, Fintype.sum_sigma, Fintype.sum_eq_single i fun j e => by simp [blockDiagonal'_apply_ne _ _ _ e]]; simp [glue, Matrix.mul_apply]

omit [Fintype α] in
theorem mul_glue [DecidableEq β] {k : α → ℕ} {l l' : β → ℕ} (U : ∀ j, Matrix (Fin (l' j)) (Fin (l j)) K) (T : ∀ j i, Matrix (Fin (l j)) (Fin (k i)) K) :
    glue (fun j i => U j * T j i) = blockDiagonal' U * glue T := by
  ext ⟨i, x⟩ p
  rw [Matrix.mul_apply, Fintype.sum_sigma, Fintype.sum_eq_single i fun j e => by simp [blockDiagonal'_apply_ne _ _ _ e.symm]]; simp [glue, Matrix.mul_apply]

theorem rk_glue_le {k k' : α → ℕ} {l l' : β → ℕ} (U : ∀ j, Matrix (Fin (l' j)) (Fin (l j)) K) (T : ∀ j i, Matrix (Fin (l j)) (Fin (k i)) K)
    (V : ∀ i, Matrix (Fin (k i)) (Fin (k' i)) K) : Mx.rk (glue fun j i => U j * T j i * V i) ≤ Mx.rk (glue T) := by
  classical grw [glue_mul, mul_glue, Mx.rk_mul_le_left, Mx.rk_mul_le_right]

namespace IsMatrixModel
variable {ι : ∀ a, M.obj a →ₗ[Kᵐᵒᵖ] Fin (n a) → K} (h : R.IsMatrixModel M ι) (u v : M.obj a ⟶ M.obj b)

def mat : Matrix (Fin (n b)) (Fin (n a)) K := ((h.shows a).exists_matrix (ι b ∘ₗ u.hom)).choose

@[simp] theorem mat_one : h.mat u * R.act a a 1 = h.mat u := ((h.shows a).exists_matrix (ι b ∘ₗ u.hom)).choose_spec.1

@[simp] theorem mat_apply (x) : h.mat u *ᵥ ι a x = ι b (u x) := ((h.shows a).exists_matrix (ι b ∘ₗ u.hom)).choose_spec.2 x

theorem mat_eq {B : Matrix _ _ K} (l : B * R.act a a 1 = B) (k : ∀ x, B *ᵥ ι a x = ι b (u x)) : h.mat u = B :=
  (h.mat_one u).symm.trans (((h.shows a).ext fun x => (h.mat_apply u x).trans (k x).symm).trans l)

@[simp] theorem one_mat : R.act b b 1 * h.mat u = h.mat u := (h.mat_eq u (by simp [Matrix.mul_assoc]) (by simp [← mulVec_mulVec, (h.shows b).fix])).symm

theorem mat_add : h.mat (u + v) = h.mat u + h.mat v := h.mat_eq _ (by simp [Matrix.add_mul]) (by simp [add_mulVec])

theorem mat_comp (v : M.obj b ⟶ M.obj c) : h.mat (u ≫ v) = h.mat v * h.mat u := h.mat_eq _ (by simp [Matrix.mul_assoc]) (by simp [← mulVec_mulVec])

theorem mat_act (m : s ∈ F.sec ↑(b - a)) : h.mat (M.act a b (F.of (b - a) s)) = R.act a b s := h.mat_eq _ (R.mul_one m) (h.comm m)

theorem mat_injective (i : Function.Injective (ι b)) : Function.Injective (h.mat (a := a) (b := b)) := fun u v e =>
  ModuleCat.hom_ext (LinearMap.ext fun x => i (by rw [← h.mat_apply, e, h.mat_apply]))

theorem mapRank_eq {a : α → S.under H} {b : β → S.under H} (u : ∀ j i, M.obj (a i) ⟶ M.obj (b j)) : mapRank u = Mx.rk (glue fun j i => h.mat (u j i)) := by
  classical
  let J {α : Type} (a : α → S.under H) : (∀ i, M.obj (a i)) →ₗ[Kᵐᵒᵖ] (Σ i, Fin (n (a i))) → K := .pi fun q => .proj q.2 ∘ₗ ι _ ∘ₗ .proj q.1
  have ker {α : Type} [Fintype α] (a : α → S.under H) : Rk (J a).ker ⊥ = 0 := by
    have := Rk.pi (fun i => (ι (a i)).ker) fun _ => ⊥
    simp only [(h.shows _).ker, sum_const_zero, Submodule.pi_univ_bot] at this
    exact le_zero_iff.1 (this.le.trans' (Rk.mono_left fun v z i _ => funext fun k => congrFun z ⟨i, k⟩))
  have diag v p : ((blockDiagonal' fun i => R.act (a i) (a i) 1) *ᵥ v) p = (R.act _ (a p.1) 1 *ᵥ fun k => v ⟨p.1, k⟩) p.2 :=
    (Fintype.sum_sigma _).trans ((Fintype.sum_eq_single p.1 fun i e => by simp [blockDiagonal'_apply, e.symm]).trans (by simp [blockDiagonal'_apply]; rfl))
  have s : Shows (J a) (blockDiagonal' fun i => R.act (a i) (a i) 1) := ⟨ker a, fun v => funext fun p => (diag _ p).trans (congrFun ((h.shows _).fix (v p.1)) p.2), by
    have := Rk.pi (fun i => Mx.img (R.act (a i) (a i) 1)) fun i => (ι (a i)).range
    simp only [(h.shows _).dense, sum_const_zero] at this
    refine le_zero_iff.1 (le_trans (Rk.mono ?_ ?_) ((Rk.comap_le (LinearEquiv.piCurry Kᵐᵒᵖ fun i (_ : Fin (n (a i))) => K).toLinearMap ..).trans this.le))
    · rintro _ ⟨v, rfl⟩ i -; exact ⟨fun k => v ⟨i, k⟩, funext fun k => (diag v ⟨i, k⟩).symm⟩
    · intro v m; choose w e using fun i => m i trivial; exact ⟨w, funext fun p => congrFun (e p.1) p.2⟩⟩
  rw [mapRank, s.rank (ker b) (A := glue fun j i => h.mat (u j i)) (by simp [← glue_mul]) fun v => funext fun p => ?_, ENNReal.toReal_ofReal (Mx.rk_nonneg _)]
  refine (Fintype.sum_sigma _).trans ((sum_congr rfl fun i _ => congrFun (h.mat_apply (u p.1 i) (v i)) p.2).trans ?_)
  simp [J]

end IsMatrixModel

variable [F.IsWhole] (R)

def toHom (T : Matrix (Fin (n b)) (Fin (n a)) K) : R.module.obj a ⟶ R.module.obj b :=
  ModuleCat.ofHom ((Mx.lin (R.act b b 1 * T)).restrict fun v _ => ⟨T *ᵥ v, by simp⟩)

theorem mat_toHom (T : Matrix (Fin (n b)) (Fin (n a)) K) : R.of_module.mat (R.toHom T) = R.act b b 1 * T * R.act a a 1 :=
  R.of_module.mat_eq _ (by rw [Matrix.mul_assoc, R.mul_one (F.one_mem_sub a)]) fun x => by rw [← mulVec_mulVec, (R.of_module.shows a).fix]; rfl

theorem hom_ext {u v : R.module.obj a ⟶ R.module.obj b} (e : R.of_module.mat u = R.of_module.mat v) : u = v := R.of_module.mat_injective Subtype.val_injective e

end FormsAsCovers.Summit.Model.Matrices

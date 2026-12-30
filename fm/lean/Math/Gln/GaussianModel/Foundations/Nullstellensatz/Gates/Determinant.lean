import Gln.GaussianModel.Foundations.Nullstellensatz.Gates.Groups

noncomputable section
namespace GaussianFoundations.Nullstellensatz.Gates
open Equiv Filter Finsupp

variable {R : Type} [Field R] {f g : Module.End R (Pt →₀ R)} {I J : Finset Pt} {c d : R} {γ δ : Aut R} {π : Perm Pt}

def Changes (I : Finset Pt) (f : Module.End R (Pt →₀ R)) : Prop := ∀ x, ∀ p ∉ I, f x p = x p

def block (I : Finset Pt) (f : Module.End R (Pt →₀ R)) : Matrix I I R := .of fun p q => f (single q 1) p

def HasDet (f : Module.End R (Pt →₀ R)) (d : R) : Prop := ∀ᶠ I in atTop, Changes I f ∧ (block I f).det = d

theorem Changes.mono (h : Changes I f) (l : I ⊆ J) : Changes J f := fun x p n => h x p (mt (@l p) n)

theorem sum_single_eq {x : Pt →₀ R} (h : ∀ p ∉ I, x p = 0) : ∑ p : I, x p • single p.1 (1 : R) = x := by
  ext q; rw [Finset.sum_coe_sort I fun p => x p • single p (1 : R)]; simpa [single_apply] using fun n => (h q n).symm

@[simp] theorem block_one : block I (1 : Module.End R _) = 1 := by ext; simp [block, single_apply, Matrix.one_apply, eq_comm]

theorem Changes.block_mul (h : Changes I g) (f) : block I (f * g) = block I f * block I g := by
  ext p q
  refine (congrArg (f · p) (sum_single_eq (I := I) fun p n => (h _ p n).trans (single_eq_of_ne (by grind))).symm).trans ?_
  simp [-smul_single, block, Matrix.mul_apply, mul_comm]

theorem Changes.hasDet_conj (h : Changes I f) (γ : Aut R) : HasDet (γ.toLinearMap * f * γ.symm.toLinearMap) (block I f).det := by
  have e (x r) : (γ.toLinearMap * f * γ.symm.toLinearMap : Module.End R _) x r = x r + ∑ p : I, γ (single p 1) r * ((f - 1) * γ.symm) x p := by
    have := congrArg (γ · r) (sum_single_eq (I := I) (x := ((f - 1) * γ.symm) x) fun p n => by simp [h _ p n])
    simp only [map_sum, map_smul, finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, mul_comm _ (γ _ r)] at this
    rw [this]; simp
  filter_upwards [eventually_all.2 fun p : I => eventually_ge_atTop (γ (single p 1)).support] with J l
  replace l (p : I) (r) (n : r ∉ J) : γ (single p 1) r = 0 := notMem_support_iff.1 (mt (@l p r) n)
  refine ⟨fun x r n => by rw [e]; simp [l _ r n], ?_⟩
  convert Matrix.det_one_add_mul_comm (.of fun (r : J) (p : I) => γ (single p 1) r) (.of fun (p : I) (r : J) => ((f - 1) * γ.symm) (single r 1) p) using 2 <;> ext p q
  · rw [← block_one]; exact e ..
  have := congrArg (((f - 1) * γ.symm) · p) (sum_single_eq (l q))
  simp only [map_sum, map_smul, finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, mul_comm (γ _ _)] at this
  rw [← block_one]; refine .trans ?_ (congrArg (_ + ·) this.symm); simp [block]

theorem Changes.hasDet (h : Changes I f) : HasDet f (block I f).det := h.hasDet_conj 1

namespace HasDet

theorem unique (h : HasDet f c) (k : HasDet f d) : c = d := let ⟨_, h, k⟩ := (h.and k).exists; h.2.symm.trans k.2

theorem one : HasDet (1 : Aut R).toLinearMap 1 := .of_forall fun _ => ⟨fun _ _ _ => rfl, (congrArg _ block_one).trans Matrix.det_one⟩

theorem mul (h : HasDet f c) (k : HasDet g d) : HasDet (f * g) (c * d) :=
  (h.and k).mono fun I ⟨h, k⟩ => ⟨fun x p n => (h.1 _ p n).trans (k.1 x p n), by rw [k.1.block_mul, Matrix.det_mul, h.2, k.2]⟩

theorem conj (h : HasDet f c) (γ : Aut R) : HasDet (γ.toLinearMap * f * γ.symm.toLinearMap) c := let ⟨_, h, e⟩ := h.exists; e ▸ h.hasDet_conj γ

theorem exists_inv (h : HasDet γ.toLinearMap c) : ∃ d, HasDet γ⁻¹.toLinearMap d ∧ c * d = 1 := by
  obtain ⟨I, k, -⟩ := h.exists
  have := Changes.hasDet (I := I) (f := γ⁻¹.toLinearMap) fun x p n => by simpa using (k (γ.symm x) p n).symm
  exact ⟨_, this, (h.mul this).unique (mul_inv_cancel γ ▸ one : HasDet (γ * γ⁻¹).toLinearMap 1)⟩

theorem inv (h : HasDet γ.toLinearMap c) : HasDet γ⁻¹.toLinearMap c⁻¹ := let ⟨_, h, e⟩ := h.exists_inv; inv_eq_of_mul_eq_one_right e ▸ h

theorem sign (h : HasDet (permute π : Aut R).toLinearMap c) : ∃ s : ℤˣ, ∀ (R : Type) [Field R], HasDet (permute π : Aut R).toLinearMap (s : ℤ) := by
  obtain ⟨I, k, -⟩ := h.exists
  have fix (p) (n : p ∉ I) : π.symm p = p := by simpa [single_apply, eq_comm] using k (single p 1) p n
  let σ : Perm I := Perm.subtypePerm π.symm fun p => by have := fix p; have := fix (π.symm p); have := π.symm.injective (a₁ := p) (a₂ := π.symm p); grind
  refine ⟨σ.sign, fun R _ => ?_⟩
  convert Changes.hasDet (I := I) (f := (permute π : Aut R).toLinearMap) fun x p n => congrArg x (fix p n)
  rw [← Matrix.det_permutation]; congr 1; ext p q; simp [block, σ, single_apply, Subtype.ext_iff, eq_comm, -SetLike.coe_eq_coe]

end HasDet

def Signed (M : Aut ℝ) : Prop := ∃ (π : Perm Pt) (s : Pt → ℤˣ), ∀ x p, M x (π p) = s p • x p

variable {M N : Aut ℝ}

theorem signed_permute (π) : Signed (permute π) := ⟨π, 1, by simp⟩

theorem Signed.mul : Signed M → Signed N → Signed (M * N) := fun ⟨π, s, h⟩ ⟨σ, t, k⟩ => ⟨π * σ, fun p => s (σ p) * t p, fun x p => by simp [h, k, mul_smul]⟩

theorem Signed.inv : Signed M → Signed M⁻¹ ∧ ∀ I, block I M⁻¹.toLinearMap = (block I M.toLinearMap).transpose := fun ⟨π, s, h⟩ => by
  have e (x p) : M.symm x p = s p • x (π p) := by obtain ⟨x, rfl⟩ := M.surjective x; simp [h, smul_smul]
  refine ⟨⟨π⁻¹, s ∘ π.symm, fun x p => by simp [e]⟩, fun I => Matrix.ext fun p ⟨q, _⟩ => ?_⟩
  obtain ⟨q, rfl⟩ := π.surjective q
  by_cases c : q = p <;> simp [block, e, h, c, Ne.symm]

def half (M : Aut ℝ) : Module.End ℝ (Pt →₀ ℝ) := (2⁻¹ : ℝ) • (1 + M)

theorem half_apply (x) : half M x = (2⁻¹ : ℝ) • (x + M x) := rfl

def halfDet (M : Aut ℝ) : ℝ := Classical.epsilon (HasDet (half M))

theorem Changes.half (h : Changes I M.toLinearMap) : Changes I (half M) := fun x p n => by simp [half_apply, show M x p = _ from h x p n]; ring

theorem HasDet.halfDet_eq {c} (h : HasDet (half M) c) : halfDet M = c := unique (Classical.epsilon_spec ⟨c, h⟩) h

theorem HasDet.halfDet {c} (h : HasDet M.toLinearMap c) : HasDet (half M) (halfDet M) := let ⟨_, h, _⟩ := h.exists; Classical.epsilon_spec ⟨_, h.half.hasDet⟩

theorem block_half : block I (half M) = (2⁻¹ : ℝ) • (1 + block I M.toLinearMap) := by rw [← block_one]; rfl

@[simp] theorem halfDet_one : halfDet 1 = 1 := by simpa using (Changes.half (I := ∅) (M := 1) fun _ _ _ => rfl).hasDet.halfDet_eq

theorem halfDet_comm (M N) : halfDet (M * N) = halfDet (N * M) := by
  have e (M N : Aut ℝ) (c) (h : HasDet (half (M * N)) c) : HasDet (half (N * M)) c := by convert h.conj N; exact LinearMap.ext (by simp [half_apply])
  exact congrArg Classical.epsilon (funext fun c => propext ⟨e M N c, e N M c⟩)

theorem halfDet_mul {S c d} (h : HasDet M.toLinearMap c) (k : HasDet N.toLinearMap d) (a : Within S M) (b : Within Sᶜ N) : halfDet (M * N) = halfDet M * halfDet N := by
  refine HasDet.halfDet_eq ?_
  convert h.halfDet.mul k.halfDet
  exact LinearMap.ext fun x => by simp [half_apply, a.mul_apply b]; module

theorem Signed.twist {c} (s : Signed M) (h : HasDet M.toLinearMap c) : c * halfDet M = halfDet M := by
  obtain ⟨I, ⟨-, rfl⟩, ⟨i, -⟩, -, e⟩ := (h.and (h.inv.and h.halfDet)).exists
  rw [← e, block_half, ← Matrix.det_transpose (_ • _), ← Matrix.det_mul, Matrix.det_transpose]; congr 1
  rw [Matrix.transpose_smul, Matrix.transpose_add, ← s.inv.2, Matrix.mul_smul, mul_add, ← i.block_mul, ← LinearEquiv.coe_toLinearMap_mul, mul_inv_cancel]
  simp [← Module.End.one_eq_id, add_comm]

theorem exists_gram (I : Finset Pt) : ∃ (n : ℕ) (v : Aut ℝ → Fin n → ℝ), ∀ M N, Signed M → Changes I M⁻¹.toLinearMap → Changes I N.toLinearMap →
    halfDet (M⁻¹ * N) = ∑ i, v M i * v N i := by
  let w (M : Aut ℝ) (i : Fin I.card) : EuclideanSpace ℝ (I ⊕ I) :=
    √2⁻¹ • .toLp 2 (Sum.elim ((1 : Matrix I I ℝ) · (I.equivFin.symm i)) (block I M.toLinearMap · (I.equivFin.symm i)))
  let b := stdOrthonormalBasis ℝ (⋀[ℝ]^I.card (EuclideanSpace ℝ (I ⊕ I)))
  refine ⟨_, fun M => (b.repr (exteriorPower.ιMulti ℝ _ (w M))).ofLp, fun M N s h k => ?_⟩
  refine .trans ?_ (b.repr.inner_map_map (exteriorPower.ιMulti ℝ _ (w N)) (exteriorPower.ιMulti ℝ _ (w M))).symm
  rw [exteriorPower.inner_ιMulti_ιMulti, (Changes.half (I := I) (M := M⁻¹ * N) fun x p n => (h _ p n).trans (k x p n)).hasDet.halfDet_eq, block_half,
    LinearEquiv.coe_toLinearMap_mul, k.block_mul, s.inv.2, ← Matrix.det_submatrix_equiv_self I.equivFin.symm]
  congr 1; ext i j
  simp only [w, Matrix.of_apply, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
  simp [PiLp.inner_apply, Matrix.mul_apply, Matrix.one_apply, mul_add, eq_comm]

end GaussianFoundations.Nullstellensatz.Gates

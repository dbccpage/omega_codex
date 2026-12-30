import Gln.GaussianModel.RationalPoints.Duality.Defs

noncomputable section
namespace GaussianFoundations.Points.UnitaryFlowRepresentation
open Zeros ComplexConjugate Submodule Set
open Complex (I)
open scoped InnerProductSpace Matrix
variable {Z : Flow} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (R : UnitaryFlowRepresentation Z H) {ι κ μ : Type}

@[simp] theorem U_one (v) : R.U 1 v = v := (R.U 1).injective (by rw [← R.U_mul, one_mul])

@[simp] theorem U_inv_U (z v) : R.U z⁻¹ (R.U z v) = v := by simp [← R.U_mul]

@[simp] theorem U_U_inv (z v) : R.U z (R.U z⁻¹ v) = v := by simp [← R.U_mul]

theorem inner_U (z u v) : ⟪u, R.U z v⟫_ℂ = ⟪R.U z⁻¹ u, v⟫_ℂ := by rw [← (R.U z⁻¹).inner_map_map, U_inv_U]

def mix [Fintype κ] (M : Matrix ι κ ℂ) : (κ → H) →ₗ[ℂ] ι → H := .pi fun a => ∑ b, M a b • .proj b

theorem mix_apply [Fintype κ] (M : Matrix ι κ ℂ) (v : κ → H) (a) : mix M v a = ∑ b, M a b • v b := by simp [mix]

theorem mix_mix [Fintype κ] [Fintype μ] (M : Matrix ι κ ℂ) (N : Matrix κ μ ℂ) (v : μ → H) : mix M (mix N v) = mix (M * N) v := by
  ext a
  simp only [mix_apply, Matrix.mul_apply, Finset.smul_sum, Finset.sum_smul, smul_smul]
  exact Finset.sum_comm

@[simp] theorem mix_one [Fintype ι] [DecidableEq ι] (v : ι → H) : mix 1 v = v := by ext; simp [mix_apply, Matrix.one_apply]

section
variable (σ : URep Z) (t : ℝ)

@[simp] theorem twist_one : twist σ t 1 = 1 := by simp [twist]

theorem twist_mul (z w) : twist σ t (z * w) = twist σ t z * twist σ t w := by
  simp [twist, smul_smul, ← Complex.exp_add, Z.pos_mul]; ring_nf

theorem twist_inv (z) : twist σ t z⁻¹ = star (twist σ t z) := by simp [twist, σ.unitary, ← Complex.exp_conj]

theorem twist_bar (z a b) : twist σ.bar (-t) z a b = conj (twist σ t z a b) := by simp [twist, ← Complex.exp_conj]

theorem trace_twist (z) : (twist σ t z).trace = Complex.exp (t * Z.pos z * I) * σ.char z := by simp [twist, URep.char]

theorem trace_twist_bar (z) : (twist σ.bar (-t) z).trace = conj (twist σ t z).trace := by simp [Matrix.trace, twist_bar]

def copies : Submodule ℂ (σ.ι → H) where
  carrier := {v | ∀ z a, R.U z (v a) = mix (twist σ t z) v a}
  zero_mem' := by simp
  add_mem' := by simp +contextual
  smul_mem' := by simp +contextual

def mult : Cardinal := Module.rank ℂ (R.copies σ t)

def part : Submodule ℂ H := span ℂ (⋃ v ∈ R.copies σ t, range v)

open scoped Classical in
def weight : ℕ := if star σ.char = σ.char ∧ t = 0 then 1 else 2

structure Family [Fintype ι] (k : ℕ) (u : ι → H) : Prop where
  orthonormal : Orthonormal ℂ u
  trace (z) : ∑ j, (⟪u j, R.U z (u j)⟫_ℂ).re = k * (twist σ t z).trace.re

end

variable {R} {σ ρ : URep Z} {t s : ℝ} {k k' : ℕ}

theorem mem_part {v} (m : v ∈ R.copies σ t) (a) : v a ∈ R.part σ t := subset_span (mem_iUnion₂.2 ⟨v, m, a, rfl⟩)

theorem part_le {W : Submodule ℂ H} : R.part σ t ≤ W ↔ ∀ v ∈ R.copies σ t, ∀ a, v a ∈ W := by
  simp only [part, span_le, iUnion_subset_iff, range_subset_iff, SetLike.mem_coe]

theorem gram_comm {v w} (hv : v ∈ R.copies σ t) (hw : w ∈ R.copies ρ s) (z) :
    twist σ t z * Matrix.of (fun a b => ⟪w b, v a⟫_ℂ) = Matrix.of (fun a b => ⟪w b, v a⟫_ℂ) * twist ρ s z := by
  ext a b
  have := R.inner_U z (w b) (v a)
  rw [hv, hw] at this
  simpa [mix_apply, Matrix.mul_apply, twist_inv, inner_sum, sum_inner, inner_smul_left, inner_smul_right, mul_comm] using this

theorem inner_copies (h : σ.Irreducible) {v w} (hv : v ∈ R.copies σ t) (hw : w ∈ R.copies σ t) (a b c) :
    ⟪w b, v a⟫_ℂ = if a = b then ⟪w c, v c⟫_ℂ else 0 := by
  obtain ⟨x, e⟩ := h.2 (.of fun a b => ⟪w b, v a⟫_ℂ) fun z => by
    simpa [twist, Commute, SemiconjBy] using (gram_comm hv hw z).symm
  have this (a b) : ⟪w b, v a⟫_ℂ = if a = b then x else 0 := by simpa [Matrix.one_apply] using congr($e a b)
  simp [this]

theorem eq_of_exp (e : ∀ ξ : ℝ, Complex.exp (t * ξ * I) = Complex.exp (s * ξ * I)) : t = s := by
  by_contra n
  have n : (t - s : ℂ) ≠ 0 := mod_cast sub_ne_zero.2 n
  have := Complex.exp_eq_exp_iff_exp_sub_eq_one.1 (e (Real.pi / (t - s)))
  rw [← sub_mul, ← sub_mul] at this
  norm_num [mul_div_cancel₀ _ n] at this

theorem isOrtho_part (h : σ.Irreducible) (i : ρ.Irreducible) (n : ¬ (σ.char = ρ.char ∧ t = s)) : R.part σ t ⟂ R.part ρ s := by
  simp only [part, isOrtho_span, mem_iUnion₂]
  rintro _ ⟨v, hv, a, rfl⟩ _ ⟨w, hw, b, rfl⟩
  rw [inner_eq_zero_symm]
  by_contra ne
  obtain rfl : t = s := eq_of_exp fun ξ => by simpa [twist, σ.real, ρ.real, ne] using congr($(gram_comm hv hw (Z.real ξ)) a b)
  obtain ⟨U, u, e⟩ := h.unitary_of_ne_zero i (T := .of fun a b => ⟪w b, v a⟫_ℂ) (fun z => by simpa [twist] using gram_comm hv hw z)
    fun e => ne congr($e a b)
  exact n ⟨funext fun z => by rw [URep.char, e, Matrix.trace_mul_cycle, u, one_mul]; rfl, rfl⟩

private theorem le_of_char (h : σ.Irreducible) (i : ρ.Irreducible) (e : σ.char = ρ.char) : R.mult ρ t ≤ R.mult σ t ∧ R.part ρ t ≤ R.part σ t := by
  obtain ⟨U, u, e⟩ := h.exists_unitary i e
  have inv (v : ρ.ι → H) : mix Uᴴ (mix U v) = v := by simp [mix_mix, u]
  have mem (v) (m : v ∈ R.copies ρ t) : mix U v ∈ R.copies σ t := fun z a => by
    rw [mix_mix, show twist σ t z * U = U * twist ρ t z by simp [twist, e, Matrix.mul_assoc, u], ← mix_mix]
    simp [mix_apply U, m z]
  refine ⟨LinearMap.rank_le_of_injective ((mix U).restrict mem) fun v w e => Subtype.ext (Function.LeftInverse.injective inv congr($e.1)),
    part_le.2 fun v m a => ?_⟩
  rw [← inv v, mix_apply]
  exact sum_mem fun b _ => smul_mem _ _ (mem_part (mem v m) b)

theorem mult_congr (h : σ.Irreducible) (i : ρ.Irreducible) (e : σ.char = ρ.char) : R.mult σ t = R.mult ρ t :=
  (le_of_char i h e.symm).1.antisymm (le_of_char h i e).1

theorem part_congr (h : σ.Irreducible) (i : ρ.Irreducible) (e : σ.char = ρ.char) : R.part σ t = R.part ρ t :=
  (le_of_char i h e.symm).2.antisymm (le_of_char h i e).2

theorem exists_family (h : σ.Irreducible) (le : k ≤ R.mult σ t) :
    ∃ u : Fin k × σ.ι → H, R.Family σ t k u ∧ (∀ j, u j ∈ R.part σ t) ∧ (R.mult σ t = k → R.part σ t ≤ span ℂ (range u)) := by
  obtain ⟨c⟩ := h.1
  let f : R.copies σ t →ₗ[ℂ] H := .proj c ∘ₗ (R.copies σ t).subtype
  have inj : LinearMap.ker f = ⊥ := LinearMap.ker_eq_bot'.2 fun v (e : v.1 c = 0) => by
    ext a; simpa [e] using inner_copies h v.2 v.2 a a c
  obtain ⟨v, o⟩ : ∃ v : Fin k → R.copies σ t, Orthonormal ℂ (f ∘ v) := by
    obtain ⟨w, i⟩ := exists_linearIndependent_of_le_rank (le.trans (rank_range_of_injective f (LinearMap.ker_eq_bot.1 inj)).ge)
    have o := (InnerProductSpace.gramSchmidtNormed_orthonormal i).comp_linearIsometry (LinearMap.range f).subtypeₗᵢ
    choose v e using fun j => (InnerProductSpace.gramSchmidtNormed ℂ w j).2
    exact ⟨v, by simpa [Function.comp_def, e] using o⟩
  have on : Orthonormal ℂ fun p : Fin k × σ.ι => (v p.1).1 p.2 := orthonormal_iff_ite.2 fun p q => by
    rw [inner_copies h (v _).2 (v _).2 _ _ c, show ⟪(v p.1).1 c, (v q.1).1 c⟫_ℂ = _ from orthonormal_iff_ite.1 o p.1 q.1]
    grind
  refine ⟨_, ⟨on, fun z => ?_⟩, fun p => mem_part (v _).2 _, fun e => part_le.2 fun w m a => ?_⟩
  · have this (j a b) : ⟪(v j).1 a, (v j).1 b⟫_ℂ = _ := orthonormal_iff_ite.1 on (j, a) (j, b)
    simp [Fintype.sum_prod_type, (v _).2 z, mix_apply, inner_sum, inner_smul_right, this, Matrix.trace, apply_ite Complex.re]
  · have : Module.Finite ℂ (R.copies σ t) := Module.finite_of_rank_eq_nat e
    obtain ⟨x, eq⟩ := (mem_span_range_iff_exists_fun ℂ).1 <| (o.linearIndependent.of_comp.span_eq_top_of_card_eq_finrank'
      (by simp [Module.finrank_eq_of_rank_eq e])).ge (mem_top (x := ⟨w, m⟩))
    rw [show w a = ∑ j, x j • (v j).1 a by simpa using congr($(eq.symm).1 a)]
    exact sum_mem fun j _ => smul_mem _ _ (subset_span ⟨(j, a), rfl⟩)

theorem Family.card [Fintype ι] {u : ι → H} (f : R.Family σ t k u) : (Fintype.card ι : ℝ) = k * σ.dim := by
  simpa [f.orthonormal.1 _] using f.trace 1

theorem exists_family_pair (h : σ.Irreducible) (e : R.mult σ t = k) (e' : R.mult σ.bar (-t) = k') :
    ∃ (ι : Type) (_ : Fintype ι) (n : ℕ) (u : ι → H), 2 * n = weight σ t * (k + k') ∧ R.Family σ t n u ∧
      R.part σ t ⊔ R.part σ.bar (-t) ≤ span ℂ (range u) := by
  obtain ⟨u, f, m, sp⟩ := exists_family h e.ge
  unfold weight
  split_ifs with c
  · obtain ⟨c, rfl⟩ := c
    rw [neg_zero] at e' ⊢
    rw [mult_congr h.bar h (by simpa), e, Nat.cast_inj] at e'
    exact ⟨_, _, k, u, by omega, f, sup_le (sp e) ((part_congr h.bar h (by simpa)).le.trans (sp e))⟩
  obtain ⟨u', f', m', sp'⟩ := exists_family h.bar e'.ge
  have o := isOrtho_part (R := R) (t := -t) (s := t) h.bar h fun x => c ⟨by simpa using x.1, by linarith [x.2]⟩
  refine ⟨_, inferInstance, k + k', Sum.elim u u', rfl, ⟨⟨Sum.forall.2 ⟨f.1.1, f'.1.1⟩, ?_⟩, fun z => ?_⟩, ?_⟩
  · rintro (i | i) (j | j) n
    exacts [f.1.2 (by simpa using n), o.symm.inner_eq (m i) (m' j), o.inner_eq (m' i) (m j), f'.1.2 (by simpa using n)]
  · simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, f.trace, f'.trace, trace_twist_bar σ, Complex.conj_re, Nat.cast_add, add_mul]
  · rw [Sum.elim_range, span_union]
    exact sup_le_sup (sp e) (sp' e')

end GaussianFoundations.Points.UnitaryFlowRepresentation

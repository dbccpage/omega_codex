import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.ArchimedeanTestFunction.Minors

noncomputable section
namespace AutomorphicGLn.Family.Ground
open Matrix

variable {n : ℕ} {μ μ' l : Fin n → ℕ}

def Dominated (μ l : Fin n → ℕ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (T : Finset (Fin n)), IsUpperSet (T : Set (Fin n)) → ∑ j ∈ T, l (σ j) ≤ ∑ j ∈ T, μ j

def mono (l : Fin n → ℕ) (t : Fin n → ℂ) : ℂ := ∏ i, t i ^ l i

def weightSpan (μ : Fin n → ℕ) : Submodule ℂ ((Fin n → ℂ) → ℂ) := .span ℂ (mono '' {l | Dominated μ l})

theorem mul_mem_weightSpan {f g} (hf : f ∈ weightSpan μ) (hg : g ∈ weightSpan μ') : f * g ∈ weightSpan (μ + μ') := by
  have := Submodule.mul_mem_mul hf hg
  rw [weightSpan, weightSpan, Submodule.span_mul_span] at this
  refine Submodule.span_mono ?_ this
  rintro _ ⟨_, ⟨l, hl, rfl⟩, _, ⟨l', hl', rfl⟩, rfl⟩
  refine ⟨l + l', fun σ T hT => ?_, ?_⟩
  · simpa [Finset.sum_add_distrib] using add_le_add (hl σ T hT) (hl' σ T hT)
  · ext t; simp [mono, pow_add, Finset.prod_mul_distrib]

theorem prod_mem_weightSpan {ι : Type} (s : Finset ι) {f : ι → (Fin n → ℂ) → ℂ} {μ : ι → Fin n → ℕ}
    (h : ∀ i, f i ∈ weightSpan (μ i)) : ∏ i ∈ s, f i ∈ weightSpan (∑ i ∈ s, μ i) := by
  induction s using Finset.cons_induction with
  | empty => exact Submodule.subset_span ⟨0, fun σ T _ => by simp, by ext; simp [mono]⟩
  | cons a s _ ih => rw [Finset.prod_cons, Finset.sum_cons]; exact mul_mem_weightSpan (h a) ih

def step (i j : Fin n) : ℕ := if i ≤ j then 1 else 0

theorem prod_mem_step {i : Fin n} {f : {j // i ≤ j} → Fin n} (hf : f.Injective) :
    (fun t : Fin n → ℂ => ∏ j, t (f j)) ∈ weightSpan (step i) := by
  set s := Finset.univ.image f with hs
  refine Submodule.subset_span ⟨fun j => if j ∈ s then 1 else 0, fun σ T hT => ?_, ?_⟩
  · by_cases h : ∀ j ∈ T, i ≤ j
    · exact Finset.sum_le_sum fun j hj => by simp only [step, h j hj, ite_true]; split_ifs <;> simp
    push Not at h
    obtain ⟨j, hj, lt⟩ := h
    calc _ ≤ ∑ j, if σ j ∈ s then 1 else 0 := Finset.sum_le_sum_of_subset T.subset_univ
      _ = s.card := by rw [Equiv.sum_comp σ fun j => if j ∈ s then 1 else 0]; simp
      _ = ∑ j, step i j := by rw [hs, Finset.card_image_of_injective _ hf]; simp [step, Fintype.card_subtype]
      _ = _ := (Finset.sum_subset T.subset_univ fun x _ hx => ite_eq_right fun le => hx (hT (lt.le.trans le) hj)).symm
  · ext t
    simp only [mono, pow_ite, pow_one, pow_zero, Finset.prod_ite_mem, Finset.univ_inter]
    exact Finset.prod_image hf.injOn

theorem det_mem_weightSpan {i : Fin n} (A : Matrix {j // i ≤ j} (Fin n) ℂ) (B : (Fin n → ℂ) → Matrix (Fin n) {j // i ≤ j} ℂ)
    (h : ∀ f, (fun t => ((B t).submatrix f id).det) ∈ weightSpan μ) :
    (fun t => (A * diagonal t * B t).det) ∈ weightSpan (step i + μ) := by
  have e : (fun t => (A * diagonal t * B t).det) = ∑ f : {j // i ≤ j} → Fin n,
      (∏ j, A j (f j)) • ((fun t : Fin n → ℂ => ∏ j, t (f j)) * fun t => ((B t).submatrix f id).det) := by
    ext t; rw [det_mul_sum]; simp [Finset.prod_mul_distrib, mul_assoc]
  rw [e]
  refine Submodule.sum_mem _ fun f _ => Submodule.smul_mem _ _ ?_
  by_cases hf : f.Injective
  · exact mul_mem_weightSpan (prod_mem_step hf) (h f)
  obtain ⟨a, b, e, ne⟩ := Function.not_injective_iff.1 hf
  rw [show (fun t => ((B t).submatrix f id).det) = 0 from funext fun t => det_zero_of_row_eq ne (by ext; simp [e])]
  simp

theorem top_pow_mem (A B : Matrix (Fin n) (Fin n) ℂ) (m : ℕ) :
    (fun t => top (A * diagonal t * B) ^ m) ∈ weightSpan fun j : Fin n => 2 * m * (j.1 + 1) := by
  have h (i : Fin n) : (fun t => (rows i (A * diagonal t * B) * (rows i (A * diagonal t * B))ᵀ).det) ∈
      weightSpan (step i + (step i + 0)) := by
    have := det_mem_weightSpan (μ := step i + 0) (rows i A) (fun t => (rows i A * diagonal t * (B * Bᵀ))ᵀ) fun f => by
      simp only [← transpose_submatrix, det_transpose]
      refine det_mem_weightSpan (rows i A) (fun _ => (B * Bᵀ).submatrix id f) fun f' => ?_
      convert (weightSpan (0 : Fin n → ℕ)).smul_mem (((B * Bᵀ).submatrix id f).submatrix f' id).det
        (Submodule.subset_span ⟨0, fun σ T _ => by simp, rfl⟩) using 1
      ext; simp [mono]
    simpa only [rows_mul, transpose_mul, transpose_transpose, Matrix.mul_assoc] using this
  convert prod_mem_weightSpan (Finset.range m) fun _ => prod_mem_weightSpan Finset.univ h using 2
  · ext j
    have : ∑ i, step i j = j.1 + 1 := by simp [step, Finset.filter_ge_eq_Iic]
    simp only [Finset.sum_apply, Pi.add_apply, Finset.sum_add_distrib, this]; simp; ring
  · simp [top]

theorem Dominated.gap {H : ℕ} (h : Dominated (fun j => H * (j.1 + 1)) l) :
    (∃ σ : Equiv.Perm (Fin n), ∀ i, (l i : ℤ) = H * ((σ i).1 + 1)) ∨
      ∑ i, (l i : ℤ) ^ 2 + H ≤ ∑ i : Fin n, (H * (i.1 + 1) : ℤ) ^ 2 := by
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin n), Monotone (l ∘ σ) := ⟨_, Tuple.monotone_sort l⟩
  set δ : Fin n → ℤ := fun j => H * (j.1 + 1) - l (σ j) with hδ
  have h1 : 0 ≤ ∑ j, l (σ j) * δ j := by
    have e : ∑ j, l (σ j) * δ j = ∑ j, ∑ _x ∈ Finset.range (l (σ j)), δ j := by simp
    rw [e, Finset.sum_comm' (t' := Finset.range (∑ j, l j)) (s' := fun x => Finset.univ.filter fun j => x < l (σ j))]
    · refine Finset.sum_nonneg fun x _ => ?_
      simp only [hδ, Finset.sum_sub_distrib, sub_nonneg]
      exact_mod_cast h σ _ fun a b le ha => by simpa using lt_of_lt_of_le (by simpa using ha) (hσ le)
    · intro j x
      have := Finset.single_le_sum (f := l) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (σ j))
      simp; omega
  by_cases z : 1 ≤ ∑ j : Fin n, (j.1 + 1) * δ j
  · right
    have e : ∑ i : Fin n, (H * (i.1 + 1) : ℤ) ^ 2 =
        ∑ i, (l (σ i) : ℤ) ^ 2 + H * ∑ j : Fin n, (j.1 + 1) * δ j + ∑ j, l (σ j) * δ j := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, hδ]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [e, Equiv.sum_comp σ fun i => (l i : ℤ) ^ 2]; nlinarith
  · have e : ∑ j, δ j ^ 2 = H * ∑ j : Fin n, (j.1 + 1) * δ j - ∑ j, l (σ j) * δ j := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, hδ]
      exact Finset.sum_congr rfl fun _ _ => by ring
    refine .inl ⟨σ.symm, fun i => ?_⟩
    have h2 := Finset.single_le_sum (f := fun j => δ j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ (σ.symm i))
    have h3 : δ (σ.symm i) = 0 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by nlinarith) (sq_nonneg _))
    simpa [hδ, sub_eq_zero, eq_comm (a := (l i : ℤ))] using h3

theorem exists_separating {T : Type} [CommGroup T] (χ : T →* ℂ) (s : Finset (T →* ℂ)) (h : χ ∉ s) :
    ∃ c : T →₀ ℂ, Finsupp.linearCombination ℂ χ c = 1 ∧ ∀ χ' ∈ s, Finsupp.linearCombination ℂ χ' c = 0 := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨Finsupp.single 1 1, by simp, by simp⟩
  | cons a s _ ih =>
    rw [Finset.mem_cons, not_or] at h
    obtain ⟨c, h1, h2⟩ := ih h.2
    obtain ⟨t, ht⟩ := DFunLike.ne_iff.1 h.1
    have e (χ' : T →* ℂ) : Finsupp.linearCombination ℂ χ' (c.mapDomain (t * ·)) = χ' t * Finsupp.linearCombination ℂ χ' c := by
      rw [Finsupp.linearCombination_mapDomain]
      simp [Finsupp.linearCombination_apply, Finsupp.mul_sum, mul_left_comm]
    refine ⟨(χ t - a t)⁻¹ • (c.mapDomain (t * ·) - a t • c), ?_, fun χ' h' => ?_⟩
    · simp only [map_smul, map_sub, e, h1]; simp [sub_ne_zero.2 ht]
    · simp only [map_smul, map_sub, e]
      rcases Finset.mem_cons.1 h' with rfl | h'
      · simp
      · simp [h2 _ h']

theorem exists_killer (m : ℕ) {l : Fin n → ℤ} (h : ∀ l', Dominated (fun j => 2 * m * (j.1 + 1)) l' → l ≠ fun i => (l' i : ℤ)) :
    ∃ (s : Finset (Fin n → Circle)) (c : (Fin n → Circle) → ℂ), ∑ t ∈ s, c t * ∏ i, (t i : ℂ) ^ l i = 1 ∧
      ∀ A B, ∑ t ∈ s, c t * top (A * diagonal (fun i => (t i : ℂ)) * B) ^ m = 0 := by
  classical
  set μ := fun j : Fin n => 2 * m * (j.1 + 1)
  let χ (l : Fin n → ℤ) : (Fin n → Circle) →* ℂ :=
    ⟨⟨fun t => ∏ i, (t i : ℂ) ^ l i, by simp⟩, by simp [mul_zpow, Finset.prod_mul_distrib]⟩
  have inj : χ.Injective := fun l l' e => funext fun i => by
    by_contra ne
    have e' (l : Fin n → ℤ) (z : Circle) : χ l (Pi.mulSingle i z) = (z : ℂ) ^ l i :=
      (Fintype.prod_eq_single (f := fun j => ((Pi.mulSingle i z : Fin n → Circle) j : ℂ) ^ l j) i
        fun j hj => by simp [hj]).trans (by simp)
    have h1 := DFunLike.congr_fun e (Pi.mulSingle i (Circle.exp (Real.pi / (l i - l' i))))
    rw [e', e', ← div_eq_one_iff_eq (zpow_ne_zero _ (Circle.coe_ne_zero _)), ← zpow_sub₀ (Circle.coe_ne_zero _),
      Circle.coe_exp, ← Complex.exp_int_mul] at h1
    have ne' : (l i : ℂ) - l' i ≠ 0 := sub_ne_zero.2 (by exact_mod_cast ne)
    push_cast at h1
    rw [← mul_assoc, mul_div_cancel₀ _ ne', Complex.exp_pi_mul_I] at h1
    norm_num at h1
  have fin : {l | Dominated μ l}.Finite := (Set.finite_Iic fun _ : Fin n => ∑ j, μ j).subset fun l hl j =>
    (Finset.single_le_sum (f := l) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans
      (hl 1 Finset.univ (by simpa using isUpperSet_univ))
  obtain ⟨c, h1, h2⟩ := exists_separating (χ l) (fin.toFinset.image fun l' => χ fun i => l' i) (by
    simp only [Finset.mem_image, Set.Finite.mem_toFinset, not_exists, not_and]
    exact fun l' hl' e => h l' hl' (inj e).symm)
  refine ⟨c.support, c, h1, fun A B => ?_⟩
  suffices ∀ f ∈ weightSpan μ, ∑ t ∈ c.support, c t * f (fun i => t i) = 0 from this _ (top_pow_mem A B m)
  intro f hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨l', hl', rfl⟩ := hf
    simpa [χ, mono, Finsupp.linearCombination_apply, Finsupp.sum] using
      h2 _ (Finset.mem_image_of_mem _ (fin.mem_toFinset.2 hl'))
  | zero => simp
  | add f g _ _ hf hg => simp [mul_add, Finset.sum_add_distrib, hf, hg]
  | smul a f _ hf => simp [mul_left_comm _ a, ← Finset.mul_sum, hf]

end AutomorphicGLn.Family.Ground

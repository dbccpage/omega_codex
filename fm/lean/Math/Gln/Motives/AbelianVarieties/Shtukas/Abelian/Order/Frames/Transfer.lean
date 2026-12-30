import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Order.Frames.PolarisationCriterion

noncomputable section
namespace ShtukaTheory.Abelian.Order.WeilPolynomialFrames
open Matrix Filter Finset
open scoped ComplexConjugate

variable {I : Index} {ι κ μ : Type} [Fintype ι]

def cx (v : ι → ℤ) : ι → ℂ := fun a => v a

omit [Fintype ι] in
theorem complexCast_smul_sub_smul (a b : ℤ) (x y : ι → ℤ) : cx (a • x - b • y) = (a : ℂ) • cx x - (b : ℂ) • cx y := by ext; simp [cx]

theorem form_complexify (Q : Matrix ι ι ℤ) (x y) : form Q (cx x) (cx y) = (x ⬝ᵥ Q *ᵥ y : ℤ) := by
  simp [form_eq, cx, dotProduct, mulVec, Finset.mul_sum]

structure IsMod (M : Set (I → ι → ℤ)) : Prop where
  mod {x} : x ∈ M → ∀ a, (fun i => x i a) ∈ moderateIntegerSequences I
  comb {a b x y} : a ∈ moderateIntegerSequences I → b ∈ moderateIntegerSequences I → x ∈ M → y ∈ M → (fun i => a i • x i - b i • y i) ∈ M

variable {Q : I → Matrix ι ι ℤ} {M : Set (I → ι → ℤ)}

theorem gram (hQ : HasModerateEntries Q) (hM : IsMod M) (pos : ∀ x ∈ M, (∀ᶠ i in I.𝒰, x i = 0) ∨ ∀ᶠ i in I.𝒰, 0 < x i ⬝ᵥ Q i *ᵥ x i)
    (s : Finset κ) (v : κ → I → ι → ℤ) (hv : ∀ k, v k ∈ M) :
    ∀ᶠ i in I.𝒰, ∀ (c : κ → ℂ) t, t = ∑ k ∈ s, c k • cx (v k i) → t ≠ 0 → 0 < (form (Q i) t t).re := by
  classical
  induction s using Finset.induction_on generalizing v with
  | empty => simp
  | insert a s ha ih =>
  simp only [sum_insert ha]
  rcases pos _ (hv a) with zero | p
  · filter_upwards [ih v hv, zero] with i ih zero c t e
    exact ih c t (by rw [e, zero]; ext; simp [cx])
  let B (k l) (i : I) := v k i ⬝ᵥ Q i *ᵥ v l i
  have mB (k l) : B k l ∈ moderateIntegerSequences I :=
    mod_sum fun x => mul_mem (hM.mod (hv k) x) (mod_sum fun y => (moderateIntegerSequences I).mul_mem (hQ x y) (hM.mod (hv l) y))
  filter_upwards [p, ih _ fun k => hM.comb (add_mem (mB a a) (mB a a)) (add_mem (mB a k) (mB k a)) (hv k) (hv a)]
    with i p ih c t e ne
  simp only [complexCast_smul_sub_smul, Pi.add_apply] at ih
  have n : ((B a a i + B a a i : ℤ) : ℂ) ≠ 0 := by exact_mod_cast (add_pos p p).ne'
  specialize ih (fun k => c k / (B a a i + B a a i : ℤ)) _ rfl
  generalize hy : Finset.sum (M := ι → ℂ) s _ = y at ih
  obtain ⟨d, rfl⟩ : ∃ d : ℂ, t = d • cx (v a i) + y := by
    refine ⟨c a + ∑ k ∈ s, c k / (B a a i + B a a i : ℤ) * (B a k i + B k a i : ℤ), ?_⟩
    simp only [e, ← hy, smul_sub, smul_smul, div_mul_cancel₀ _ n, sum_sub_distrib, add_smul, Finset.sum_smul]
    abel
  have orth : form (Q i + (Q i)ᵀ) (cx (v a i)) y = 0 := by
    have (k : κ) : form (Q i + (Q i)ᵀ) (cx (v a i)) (cx (v k i)) = (B a k i + B k a i : ℤ) := by
      rw [form_add, form_transpose, form_complexify, form_complexify, map_intCast, Int.cast_add]
    simp only [form] at this
    simp only [← hy, form, map_sum, map_smul, map_sub, dotProduct_sum, dotProduct_smul, dotProduct_sub, this, smul_eq_mul]
    exact sum_eq_zero fun _ _ => by ring
  rw [form_add, form_transpose, add_eq_zero_iff_eq_neg] at orth
  have : form (Q i) (d • cx (v a i) + y) (d • cx (v a i) + y) = conj d * d * form (Q i) (cx (v a i)) (cx (v a i)) +
      conj d * form (Q i) (cx (v a i)) y + d * form (Q i) y (cx (v a i)) + form (Q i) y y := by simp [form]; ring
  have : (form (Q i) (d • cx (v a i) + y) (d • cx (v a i) + y)).re = Complex.normSq d * B a a i + (form (Q i) y y).re := by
    rw [this, orth, form_complexify]; simp [Complex.normSq_apply, B]; ring
  have p : (0 : ℝ) < B a a i := by exact_mod_cast p
  rw [this]
  by_cases z : y = 0
  · have : 0 < Complex.normSq d := Complex.normSq_pos.2 fun e => ne (by simp [e, z])
    simpa [z, form] using mul_pos this p
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (Complex.normSq_nonneg d) p.le) (ih z)

theorem eliminate [Fintype κ] (hQ : HasModerateEntries Q) {A : I → Matrix μ ι ℤ} (hA : HasModerateEntries A) (s : Finset μ) (hM : IsMod M)
    (pos : ∀ x ∈ M, (∀ e ∈ s, ∀ᶠ i in I.𝒰, (A i *ᵥ x i) e = 0) →
      (∀ᶠ i in I.𝒰, x i = 0) ∨ ∀ᶠ i in I.𝒰, 0 < x i ⬝ᵥ Q i *ᵥ x i) (v : κ → I → ι → ℤ) (hv : ∀ k, v k ∈ M) :
    ∀ᶠ i in I.𝒰, ∀ (c : κ → ℂ) t, t = ∑ k, c k • cx (v k i) → t ≠ 0 → (∀ e ∈ s, act (A i) t e = 0) →
      0 < (form (Q i) t t).re := by
  classical
  induction s using Finset.induction_on generalizing v M with
  | empty => exact (gram hQ hM (fun x m => pos x m (by simp)) univ v hv).mono fun i k c t e ne _ => k c t e ne
  | insert e s _ ih =>
  simp only [forall_mem_insert] at pos ⊢
  replace ih := ih (M := {x ∈ M | ∀ᶠ i in I.𝒰, (A i *ᵥ x i) e = 0}) ⟨fun m => hM.mod m.1, fun a b x y =>
    ⟨hM.comb a b x.1 y.1, by
      filter_upwards [x.2, y.2] with i x y
      simp only [mulVec_sub, mulVec_smul, Pi.sub_apply, Pi.smul_apply, x, y, smul_zero, sub_self]⟩⟩
    fun x m k => pos x m.1 ⟨m.2, k⟩
  by_cases all : ∀ k, ∀ᶠ i in I.𝒰, (A i *ᵥ v k i) e = 0
  · exact (ih v fun k => ⟨hv k, all k⟩).mono fun i k c t e ne z => k c t e ne z.2
  obtain ⟨a, ha⟩ := not_forall.1 all
  let l (k) (i : I) := (A i *ᵥ v k i) e
  have ml (k) : l k ∈ moderateIntegerSequences I := mod_sum fun y => (moderateIntegerSequences I).mul_mem (hA e y) (hM.mod (hv k) y)
  filter_upwards [Ultrafilter.eventually_not.2 ha, ih _ fun k => ⟨hM.comb (ml a) (ml k) (hv k) (hv a), .of_forall fun i => by
    simp only [mulVec_sub, mulVec_smul, Pi.sub_apply, Pi.smul_apply, l, smul_eq_mul]; ring⟩] with i n ih c t eq ne z
  refine ih (fun k => c k / l a i) t ?_ ne z.2
  have n : (l a i : ℂ) ≠ 0 := by exact_mod_cast n
  have : ∑ k, c k * l k i = 0 := by
    have (k : κ) : act (A i) (cx (v k i)) e = l k i := by simp [act_apply, cx, l, mulVec, dotProduct]
    simpa [eq, this] using z.1
  simp only [complexCast_smul_sub_smul, smul_sub, smul_smul, div_mul_cancel₀ _ n, sum_sub_distrib, ← Finset.sum_smul]
  simp [div_mul_eq_mul_div, ← sum_div, this, eq]

theorem transfer [Fintype μ] (hQ : HasModerateEntries Q) {A : I → Matrix μ ι ℤ} (hA : HasModerateEntries A)
    (pos : ∀ x : I → ι → ℤ, (∀ a, (fun i => x i a) ∈ moderateIntegerSequences I) → (∀ᶠ i in I.𝒰, A i *ᵥ x i = 0) →
      (∀ᶠ i in I.𝒰, x i = 0) ∨ ∀ᶠ i in I.𝒰, 0 < x i ⬝ᵥ Q i *ᵥ x i) :
    ∀ᶠ i in I.𝒰, ∀ t ≠ 0, act (A i) t = 0 → 0 < (form (Q i) t t).re := by
  classical
  filter_upwards [eliminate hQ hA univ (M := {x | ∀ a, (fun i => x i a) ∈ moderateIntegerSequences I})
    ⟨id, fun a b x y k => sub_mem (mul_mem a (x k)) (mul_mem b (y k))⟩
    (fun x m k => pos x m ((eventually_all.2 fun e => k e (mem_univ _)).mono fun _ => funext))
    (fun k _ => Pi.single k 1) fun k a => intCast_mem (moderateIntegerSequences I) ((Pi.single k 1 : ι → ℤ) a)] with i k t ne z
  exact k t t (by ext; simp [cx, Pi.single_apply]) ne (by simp [z])

end ShtukaTheory.Abelian.Order.WeilPolynomialFrames

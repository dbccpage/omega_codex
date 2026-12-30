import Gln.GaussianModel.SteinbergForms.Lamination.Lists.PullbackJets
import Gln.GaussianModel.SteinbergForms.Lamination.Lists.UpperBounds.TensorSpanningSets

noncomputable section
namespace SteinbergForms.Lam.Lists
open SteinbergRankThree SteinbergRankThree.Half SteinbergRankThree.Lam Filter Finset Function
open MvPowerSeries (coeff)
open scoped NNReal

variable [SteinbergRankThree.Datum] {𝔪 : ℕ} {ι : Type} [Fintype ι] {𝕜 : Coef} {f g : (ι → Pair 𝔪) → Cl} {n : ι → Fin 2 → ℕ} {B : ℝ≥0} {z : ι → Pair 𝔪}
  {γ : ι → Mats 𝔪} {D E : Finset (Var (ι → Pair 𝔪) →₀ ℕ)} {d : Var (ι → Pair 𝔪) →₀ ℕ} {o : ι}

def Flat (D : Finset (Var (ι → Pair 𝔪) →₀ ℕ)) (γ : ι → Mats 𝔪) (f : (ι → Pair 𝔪) → Cl) : Prop := ∀ x : Pair 𝔪, ∀ d ∈ D, coeff d (Half.taylor (γ · • x) f) = 0

def star (D : Finset (Var (ι → Pair 𝔪) →₀ ℕ)) (o : ι) (f : (ι → Pair 𝔪) → Cl) (z : ι → Pair 𝔪) : Cl := expand D (fun _ => z o) f z

structure IsRooted (o : ι) (D : Finset (Var (ι → Pair 𝔪) →₀ ℕ)) : Prop where
  lower : IsLower D
  root : ∀ d ∈ D, d.split o = 0

theorem Flat.mono (h : Flat D γ f) (l : E ⊆ D) (k : Mats 𝔪) : Flat E (γ * fun _ => k) f := fun x d m => by
  simpa only [Pi.mul_apply, mul_smul] using h (k • x) d (l m)

theorem Flat.subst {k : ι → Mats 𝔪} (l : IsLower D) (e : Flat D (k * γ) f) (h : IsFn 𝕜 f) (i : IsFn 𝕜 g) : Flat D γ fun z => g z * f (k • z) := fun x =>
  l.subst h i (by rw [show k • (γ · • x) = ((k * γ) · • x) from funext fun b => (mul_smul (k b) (γ b) x).symm]; exact e x)

theorem isFn_star (h : IsFn 𝕜 f) (D o) : IsFn 𝕜 (star D o f) := (isLinear_expand (isFn_pi fun _ => isFn_apply o) D).isFn h

theorem Flat.star (h : Flat D 1 f) (o) : star D o f = 0 :=
  funext fun z => sum_eq_zero fun d m => mul_eq_zero_of_left (by simpa only [Pi.one_apply, one_smul] using h (z o) d m) _

theorem coeff_star (r : IsRooted o D) (h : IsFn 𝕜 f) (m : d ∈ D) (x) :
    coeff d (Half.taylor (fun _ => x) (star D o f)) = coeff d (Half.taylor (fun _ => x) f) := by
  classical
  obtain ⟨𝕜', l, p⟩ := ((eventually_ge_atTop 𝕜).and (Coef.eventually_has fun _ : ι => x)).exists
  rw [← coeff_update (isFn_star h D o) (r.root d m), ← coeff_expand (f := f) m, ← coeff_update ((isLinear_expand (isFn_point p) D).isFn (h.mono l)) (r.root d m)]
  simp [star]

theorem flat_sub_star (r : IsRooted o D) (h : IsFn 𝕜 f) : Flat D 1 (f - star D o f) := fun x d m => by
  simp only [Pi.one_apply, one_smul, h.taylor_sub (isFn_star h D o), map_sub, coeff_star r h m, sub_self]

theorem star_le (h : IsFn 𝕜 f) (l : ∀ z ∈ region _ 0, ‖f z‖₊ ≤ B) (m : z ∈ region _ 0) (D o) : ‖star D o f z‖₊ ≤ B :=
  expand_le ⟨h, l⟩ (mem_region_pi.2 fun _ => mem_region_pi.1 m o) m

theorem coeff_le_of_pull (r : IsRooted o D) (h : IsFn 𝕜 f) {x : Pair 𝔪} {k : Mats 𝔪} {R : Fin 2 → ℕ} (m : ∀ e, x e ∈ region _ (R e)) (v : k • x ∈ region _ 0)
    (l : ∀ z ∈ region _ 0, ‖star D o (pull n (fun _ => k⁻¹) f) z‖₊ ≤ 1) (i : d ∈ D) :
    ‖coeff d (Half.taylor (fun _ => x) f)‖₊ ≤ ∏ e, ℓ ^ (R e * ∑ b, orders (d.split b) e) * canon (x e) ^ ∑ b, n b e := by
  have p := isFn_pull h n fun _ => k⁻¹
  rw [← pull_one (n := n) (f := f), ← inv_mul_cancel fun _ : ι => k, ← pull_pull]
  refine coeff_pull_le p fun c u => mul_le_of_le_one_of_le ?_ ?_
  · exact coeff_star r p (r.lower d i c u) (k • x) ▸ coeff_le_of_zero (mem_region_pi.2 fun _ => v) ⟨isFn_star p D o, l⟩ c
  rw [Finset.prod_comm]; simp only [mul_sum, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  exact prod_le_prod fun e _ => prod_le_prod fun b _ => entry_le (m e) (mem_region_pi.1 v e) ..

omit [Fintype ι] in
theorem exists_span {χ : ℝ} (s : Spans 𝔪 χ) : ∃ C R : ℕ, ∀ ε > 0, ∀ᶠ 𝕜 : Coef in atTop, ∃ n₀, ∀ (ι : Type) [Fintype ι] (n : ι → Fin 2 → ℕ) (o D)
    (k : Fin 2 → ℕ) (μ : ℕ), IsRooted o D → (∀ e, n₀ ≤ ∑ b, n b e) → (∀ e, μ ≤ k e) → (∀ d ∈ D, ∀ e, ∑ b, orders (d.split b) e ≤ k e) →
      ∃ t : Finset ((ι → Pair 𝔪) → Cl), (∀ f ∈ t, IsFn 𝕜 f) ∧ #t ≤ (∏ e, (χ + ε) * ((∑ b, n b e : ℕ) + C * k e) ^ 𝔪) * #D ∧ ∀ f, IsFn 𝕜 f →
        (∀ x ∈ region (Pair 𝔪) R, (∀ e, IsVertex (x e)) →
          ∃ k : Mats 𝔪, k • x ∈ region _ 0 ∧ ∀ z ∈ region _ 0, ‖star D o (pull n (fun _ => k⁻¹) f) z‖₊ ≤ 1) →
        star D o f ∈ Submodule.span 𝕜.int t ⊔ Sec 𝕜 (region _ 0) fun _ => (ℓ : ℝ≥0)⁻¹ ^ μ := by
  classical
  obtain ⟨R, C, s⟩ := exists_spans s
  refine ⟨C * (R + 1), R, fun ε p => (s ε p).mono fun 𝕜 => .imp fun n₀ s ι _ n o D k μ r big deep l => ?_⟩
  obtain ⟨t, i, c, s⟩ := s _ ((R + 1) * k ·) μ big fun e => le_mul_of_one_le_of_le R.succ_pos (deep e)
  have u (d) : IsFn 𝕜 fun z : ι → Pair 𝔪 => monomialAt (fun _ => z o) d z := isFn_monomial (isFn_pi fun _ => isFn_apply o) d
  refine ⟨image₂ (fun g d z => g (z o) * monomialAt (fun _ => z o) d z) t D, forall_mem_image₂.2 fun g h d _ => ((i g h).comp (isFn_apply o)).mul (u d), ?_, fun f h b => ?_⟩
  · refine (Nat.cast_le.2 (card_image₂_le ..)).trans ?_
    rw [Nat.cast_mul]; gcongr ?_ * _; simpa only [Nat.cast_mul, mul_assoc] using c
  unfold star expand; rw [← sum_fn]
  refine sum_mem fun d m => comp_mul_mem (g := fun x : Pair 𝔪 => coeff d (Half.taylor (fun _ => x) f))
    (s _ ⟨(h.coeff_taylor d).comp (isFn_pi fun _ => isFn_id), fun x a => ?_⟩ fun e z a x q v => ?_)
    ⟨u d, fun z r => by simpa using Dim.monomial_le (mem_region_pi.2 fun _ => mem_region_pi.1 r o) r d⟩ (isFn_apply o)
    (fun z r => mem_region_pi.1 r o) (fun g i => mem_image₂_of_mem i m) le_rfl
  · obtain ⟨k, v, w⟩ := b x (region_mono R.zero_le a) fun e => Hs.isVertex_of_mem (mem_region_pi.1 a e)
    simpa [canon_of_mem_region (mem_region_pi.1 a _)] using coeff_le_of_pull r h (mem_region_pi.1 a) v w m
  rw [mem_region_pi] at a
  obtain ⟨g, v, w⟩ := b (update z e x) (mem_region_pi.2 ((forall_update_iff z fun _ y => y ∈ region _ R).2 ⟨q, fun j _ => region_mono R.zero_le (a j)⟩))
    ((forall_update_iff z fun _ => IsVertex).2 ⟨v, fun j _ => Hs.isVertex_of_mem (a j)⟩)
  refine (coeff_le_of_pull (R := Pi.single e R) r h (fun j => by by_cases c : j = e <;> simp [c, q, a]) v w m).trans ?_
  rw [Fintype.prod_eq_single e fun j c => by simp [c, canon_of_mem_region (a j)], update_self, Pi.single_eq_same]
  exact mul_le_mul_left (pow_le_pow_right₀ one_lt_ell.le (Nat.mul_le_mul R.le_succ (l d m e))) _

end SteinbergForms.Lam.Lists

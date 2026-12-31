import Gln.Reciprocity.LocalLanglands.Compatibility.GroupPropositions

open Filter Complex
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace LocalLanglandsTheory.Gamma

theorem div_mul {f g : ℂ → ℂ} {d e : ℂ → ℤ} (hf : HasDiv f d) (hg : HasDiv g e) : HasDiv (fun s => f s * g s) fun s => d s + e s := by
  refine ⟨fun s hs => (hf.1 s hs).mul (hg.1 s hs), fun s => ?_⟩
  have h := meromorphicOrderAt_mul (hf.1 s trivial) (hg.1 s trivial)
  rw [hf.2, hg.2] at h
  push_cast
  exact h

theorem div_inv {f : ℂ → ℂ} {d : ℂ → ℤ} (hf : HasDiv f d) : HasDiv (fun s => (f s)⁻¹) fun s => - d s := by
  refine ⟨fun s hs => (hf.1 s hs).inv, fun s => ?_⟩
  have h := meromorphicOrderAt_inv (f := f) (x := s)
  rw [hf.2] at h
  exact h

theorem div_ne {f : ℂ → ℂ} (hf : Differentiable ℂ f) {s : ℂ} (h : f s ≠ 0) : meromorphicOrderAt f s = (0 : ℤ) := by
  have ha := hf.analyticAt s
  rw [meromorphicOrderAt_eq_int_iff ha.meromorphicAt]
  exact ⟨f, ha, h, by simp⟩

theorem div_comp {f : ℂ → ℂ} {d : ℂ → ℤ} (hf : HasDiv f d) (a b : ℂ) (ha : a ≠ 0) : HasDiv (fun s => f (a * s + b)) fun s => d (a * s + b) := by
  have hA : ∀ s, AnalyticAt ℂ (fun s : ℂ => a * s + b) s := fun s => by fun_prop
  have hm : ∀ s, MeromorphicAt (fun s => f (a * s + b)) s := fun s =>
    MeromorphicAt.comp_analyticAt (f := f) (g := fun s : ℂ => a * s + b) (hf.1 _ trivial) (hA s)
  refine ⟨fun s _ => hm s, fun s => ?_⟩
  have h := meromorphicOrderAt_comp_of_deriv_ne_zero (f := f) (hA s) (by simpa using ha)
  rw [hf.2] at h
  exact h

theorem div_lin (c : ℂ) (hc : c ≠ 0) : HasDiv (fun s => s * c) fun s => if s = 0 then 1 else 0 := by
  have hd : Differentiable ℂ fun s : ℂ => s * c := by fun_prop
  refine ⟨fun s _ => (hd.analyticAt s).meromorphicAt, fun s => ?_⟩
  by_cases h : s = 0
  · subst h
    rw [meromorphicOrderAt_eq_int_iff (hd.analyticAt 0).meromorphicAt]
    exact ⟨fun _ => c, analyticAt_const, hc, by simp⟩
  · simp only [if_neg h]
    exact div_ne hd (mul_ne_zero h hc)

def o (s : ℂ) : ℤ := (meromorphicOrderAt (fun s => (Gammaℝ s)⁻¹) s).untopD 0

theorem div_G : HasDiv (fun s => (Gammaℝ s)⁻¹) o := by
  have hm : MeromorphicOn (fun s => (Gammaℝ s)⁻¹) Set.univ := fun s _ => (differentiable_Gammaℝ_inv.analyticAt s).meromorphicAt
  refine ⟨hm, fun s => ?_⟩
  have h1 : meromorphicOrderAt (fun s => (Gammaℝ s)⁻¹) 1 ≠ ⊤ := by
    rw [div_ne differentiable_Gammaℝ_inv (by simp [Gammaℝ_one])]
    exact WithTop.coe_ne_top
  have h := hm.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ (Set.mem_univ 1) (Set.mem_univ s) h1
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 h
  rw [o, ← hn]
  rfl

theorem o_ne {s : ℂ} (h : o s ≠ 0) : s.im = 0 ∧ s.re ≤ 0 := by
  by_cases hs : Gammaℝ s = 0
  · obtain ⟨n, rfl⟩ := Gammaℝ_eq_zero_iff.1 hs
    simp
  · have h1 := div_ne differentiable_Gammaℝ_inv (inv_ne_zero hs)
    rw [div_G.2] at h1
    exact absurd (WithTop.coe_injective h1) h

theorem o_rec (s : ℂ) : o s = (if s = 0 then 1 else 0) + o (s + 2) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h := (div_mul (div_lin (2 * Real.pi)⁻¹ (by simp [hpi])) (div_comp div_G 1 2 one_ne_zero)).2 s
  have e : (fun s : ℂ => s * (2 * Real.pi : ℂ)⁻¹ * (Gammaℝ (1 * s + 2))⁻¹) = fun s => (Gammaℝ s)⁻¹ := by
    funext s
    by_cases hs : s = 0
    · have : Gammaℝ 0 = 0 := Gammaℝ_eq_zero_iff.2 ⟨0, by simp⟩
      simp [hs, this]
    · rw [one_mul, Gammaℝ_add_two hs]
      by_cases hg : Gammaℝ s = 0
      · simp [hg]
      · field_simp
  rw [e, div_G.2] at h
  simpa only [one_mul] using WithTop.coe_injective h

def GammaZeroOrder (μ : Multiset ℂ) (s : ℂ) : ℤ := (μ.map fun x => o (s + x)).sum
def GammaPoleOrder (μ : Multiset ℂ) (s : ℂ) : ℤ := (μ.map fun x => o (1 - s + conj x)).sum

theorem hasDiv_gammaRealQuotient (μ : Multiset ℂ) : HasDiv (GammaRealQuotient μ) fun s => GammaZeroOrder μ s - GammaPoleOrder μ s := by
  induction μ using Multiset.induction_on with
  | empty =>
    have e : GammaRealQuotient 0 = fun _ => 1 := by funext s; simp [GammaRealQuotient]
    rw [e]
    refine ⟨fun s _ => analyticAt_const.meromorphicAt, fun s => ?_⟩
    rw [div_ne (differentiable_const _) one_ne_zero]
    simp [GammaZeroOrder, GammaPoleOrder]
  | cons x μ ih =>
    have h := div_mul (div_mul (div_comp div_G 1 x one_ne_zero) (div_inv (div_comp div_G (-1) (1 + conj x) (by simp)))) ih
    have e : ∀ s : ℂ, -1 * s + (1 + conj x) = 1 - s + conj x := fun s => by ring
    simp only [e, one_mul] at h
    convert h using 1
    · funext s
      simp only [GammaRealQuotient, Multiset.map_cons, Multiset.prod_cons, div_eq_mul_inv]
    · funext s
      simp only [GammaZeroOrder, GammaPoleOrder, Multiset.map_cons, Multiset.sum_cons]
      ring

theorem gammaZeroOrder_eq_zero {μ : Multiset ℂ} {s : ℂ} (h : ∀ x ∈ μ, ¬ ((s + x).im = 0 ∧ (s + x).re ≤ 0)) : GammaZeroOrder μ s = 0 := by
  refine Multiset.sum_eq_zero fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hy
  by_contra h0
  exact h x hx (o_ne h0)

theorem Dp_zero {μ : Multiset ℂ} {s : ℂ} (h : ∀ x ∈ μ, ¬ ((1 - s + conj x).im = 0 ∧ (1 - s + conj x).re ≤ 0)) : GammaPoleOrder μ s = 0 := by
  refine Multiset.sum_eq_zero fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hy
  by_contra h0
  exact h x hx (o_ne h0)

theorem Dz_neg_eq_count_add (μ : Multiset ℂ) (a : ℂ) : GammaZeroOrder μ (-a) = μ.count a + GammaZeroOrder μ (-a + 2) := by
  induction μ using Multiset.induction_on with
  | empty => simp [GammaZeroOrder]
  | cons x μ ih =>
    simp only [GammaZeroOrder, Multiset.map_cons, Multiset.sum_cons, Multiset.count_cons] at ih ⊢
    have e : -a + 2 + x = -a + x + 2 := by ring
    rw [ih, o_rec (-a + x), e]
    by_cases h : a = x
    · simp [h]
      ring
    · have h' : -a + x ≠ 0 := fun h' => h (by linear_combination -h')
      simp [h, h']
      ring

theorem strip (μ : Multiset ℂ) : ∃ (d : ℂ → ℤ) (B : ℝ), HasDiv (GammaRealQuotient μ) d ∧ ∀ s, d s ≠ 0 → |s.im| ≤ B := by
  refine ⟨_, (μ.map fun x => |x.im|).sum, hasDiv_gammaRealQuotient μ, fun s hs => ?_⟩
  by_contra hB
  have hx : ∀ x ∈ μ, s.im + x.im ≠ 0 := fun x hx h => hB (by
    have h1 : s.im = -x.im := by linarith
    rw [h1, abs_neg]
    refine Multiset.single_le_sum (fun y hy => ?_) _ (Multiset.mem_map_of_mem _ hx)
    obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 hy
    exact abs_nonneg _)
  refine hs ?_
  show GammaZeroOrder μ s - GammaPoleOrder μ s = 0
  rw [gammaZeroOrder_eq_zero fun x h h' => hx x h (by simpa using h'.1), Dp_zero fun x h h' => hx x h (by have := h'.1; simp at this; linarith), sub_zero]

theorem unique (μ μ' : Multiset ℂ) (d : ℂ → ℤ) (h : ∀ x ∈ μ, 0 ≤ x.re) (h' : ∀ x ∈ μ', 0 ≤ x.re) (H : HasDiv (GammaRealQuotient μ) d) (H' : HasDiv (GammaRealQuotient μ') d) : μ = μ' := by
  have key : ∀ ν : Multiset ℂ, (∀ x ∈ ν, 0 ≤ x.re) → HasDiv (GammaRealQuotient ν) d → ∀ s, GammaZeroOrder ν s = if 0 < s.re then 0 else d s := fun ν hν Hν s => by
    split_ifs with hs
    · exact gammaZeroOrder_eq_zero fun x hx hh => by have := hh.2; have := hν x hx; simp at *; linarith
    · have e : d s = GammaZeroOrder ν s - GammaPoleOrder ν s := WithTop.coe_injective ((Hν.2 s).symm.trans ((hasDiv_gammaRealQuotient ν).2 s))
      rw [e, Dp_zero fun x hx hh => by have h2 := hh.2; have h3 := hν x hx; simp at h2; linarith, sub_zero]
  ext a
  have e := Dz_neg_eq_count_add μ a
  have e' := Dz_neg_eq_count_add μ' a
  rw [key μ h H, key μ h H] at e
  rw [key μ' h' H', key μ' h' H'] at e'
  omega

end LocalLanglandsTheory.Gamma

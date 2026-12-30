import Gln.Reciprocity.FontaineMazur.Automorphy.HasseWeil.CompletedLFunction

open Complex Filter Topology
open scoped ComplexConjugate Real

namespace FontaineMazurTheory.Automorphy.HasseWeil

variable {f g h A Q L Λ : ℂ → ℂ} {μ ν : Multiset ℂ}

theorem cancel (df : Differentiable ℂ f) (ne : f ≠ 0) (dg : Differentiable ℂ g) (dh : Differentiable ℂ h)
    (eq : ∀ s, f s * g s = f s * h s) (s : ℂ) : g s = h s := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 ne
  exact congrFun (AnalyticOnNhd.eq_of_eventuallyEq (fun s _ => dg.analyticAt s) (fun s _ => dh.analyticAt s)
    (((df z).continuousAt.eventually_ne hz).mono fun s k => mul_left_cancel₀ k (eq s))) s

private theorem cancel_gamma (a : ℂ) (dg : Differentiable ℂ g) (dh : Differentiable ℂ h)
    (eq : ∀ s, (Gammaℝ (s + a))⁻¹ * g s = (Gammaℝ (s + a))⁻¹ * h s) : ∀ s, g s = h s :=
  cancel (differentiable_Gammaℝ_inv.comp (differentiable_id.add_const a)) (Function.ne_iff.2 ⟨1 - a, by simp⟩) dg dh eq

private theorem antiperiodic : Function.Antiperiodic (fun z => (Gammaℝ z)⁻¹ * (Gammaℝ (2 - z))⁻¹) 2 := fun z => by
  have step (z : ℂ) : (Gammaℝ z)⁻¹ = z / 2 / π * (Gammaℝ (z + 2))⁻¹ := by
    rcases eq_or_ne z 0 with rfl | ne
    · simp [Gammaℝ_eq_zero_iff]
    · rw [Gammaℝ_add_two ne]; field_simp
  simp only [sub_add_cancel_right, step z, step (-z), neg_add_eq_sub]; ring

def Balanced (A : ℂ → ℂ) (μ ν : Multiset ℂ) : Prop := ∃ c, ∀ s, A s * invGamma ν (1 - s) = c * invGamma μ s * mirror A s

private theorem Balanced.swap {a b : ℂ} {t : ℕ} (h : Balanced A (a ::ₘ μ) (b ::ₘ ν)) (dA : Differentiable ℂ A) (e : 1 - b = a + t * 2) :
    Balanced A ((1 - b) ::ₘ μ) ((1 - a) ::ₘ ν) := by
  obtain ⟨c, h⟩ := h
  refine ⟨(-1) ^ t * c, cancel_gamma a (by fun_prop) (by fun_prop) fun s => ?_⟩
  have sine := antiperiodic.sub_nat_mul_eq t (x := s + (1 - b))
  have old := h s
  rw [show s + (1 - b) - t * 2 = s + a by rw [e]; ring, show 2 - (s + a) = 1 - s + (1 - a) by ring,
    show 2 - (s + (1 - b)) = 1 - s + b by ring] at sine
  simp only [invGamma_cons] at old ⊢
  linear_combination A s * invGamma ν (1 - s) * sine + (-1) ^ t * (Gammaℝ (s + (1 - b)))⁻¹ * old

theorem Balanced.exists_coprime (h : Balanced A μ ν) (dA : Differentiable ℂ A) :
    ∃ μ' ν', μ'.card = μ.card ∧ Balanced A μ' ν' ∧ ∀ s, invGamma μ' s = 0 → invGamma ν' (1 - s) ≠ 0 := by
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ b ∈ ν, -b.re ≤ C := (ν.finite_toSet.eventually_all.2 fun b _ => eventually_ge_atTop (-b.re)).exists
  induction hk : (μ.map fun a => ⌈C - a.re⌉₊).sum using Nat.strong_induction_on generalizing μ ν with | _ size ih =>
  by_cases! done : ∀ s, invGamma μ s = 0 → invGamma ν (1 - s) ≠ 0
  · exact ⟨μ, ν, rfl, h, done⟩
  simp only [invGamma_eq_zero] at done
  obtain ⟨s, ⟨a, ha, k, e₁⟩, b, hb, l, e₂⟩ := done
  obtain ⟨μ, rfl⟩ := Multiset.exists_cons_of_mem ha
  obtain ⟨ν, rfl⟩ := Multiset.exists_cons_of_mem hb
  have e : 1 - b = a + (k + l + 1 : ℕ) * 2 := by push_cast; linear_combination -e₁ - e₂
  have le : a.re + 2 ≤ 1 - b.re := by
    have : 1 - b.re = a.re + (k + l + 1) * 2 := by simpa using congrArg re e
    linarith [k.cast_nonneg (α := ℝ), l.cast_nonneg (α := ℝ)]
  rw [Multiset.forall_mem_cons] at hC
  simpa only [Multiset.card_cons] using ih _ (by
    simp only [← hk, Multiset.map_cons, Multiset.sum_cons, add_lt_add_iff_right, sub_re, one_re]
    exact (Nat.ceil_mono (show _ ≤ C + b.re by linarith)).trans_lt
      (Nat.lt_ceil.2 ((Nat.ceil_lt_add_one (by linarith [hC.1])).trans_le (by linarith))))
    (h.swap dA e) (Multiset.forall_mem_cons.2 ⟨by rw [sub_re, one_re]; linarith [hC.1], hC.2⟩) rfl

theorem shifts_unique (df : Differentiable ℂ f) (dg : Differentiable ℂ g) (eq : ∀ s, f s * invGamma μ s = g s * invGamma ν s)
    (hf : ∀ a ∈ ν, f (-a) ≠ 0) (hg : ∀ a ∈ μ, g (-a) ≠ 0) : μ = ν := by
  induction μ using Multiset.strongInductionOn generalizing ν with | _ μ ih =>
  by_cases empty : μ + ν = 0
  · rw [(add_eq_zero.1 empty).1, (add_eq_zero.1 empty).2]
  obtain ⟨a, mem, least⟩ := Multiset.exists_min_image re empty
  have first {ρ} (le : ρ ≤ μ + ν) : invGamma ρ (-a) = 0 ↔ a ∈ ρ := invGamma_eq_zero.trans ⟨fun ⟨b, hb, k, e⟩ => by
    obtain rfl := eq_add_of_neg_add_eq e
    have : (2 * k : ℝ) ≤ 0 := by simpa using least _ (Multiset.mem_of_le le hb)
    obtain rfl : k = 0 := by norm_cast at this; omega
    simpa using hb, fun ha => ⟨a, ha, 0, by simp⟩⟩
  have both := congrArg (· = 0) (eq (-a))
  simp only [mul_eq_zero, first (μ.le_add_right ν), first (ν.le_add_left μ), eq_iff_iff] at both
  obtain ⟨h₁, h₂⟩ : a ∈ μ ∧ a ∈ ν := (Multiset.mem_add.1 mem).elim (fun k => ⟨k, (both.1 (.inr k)).resolve_left (hg a k)⟩)
    fun k => ⟨(both.2 (.inr k)).resolve_left (hf a k), k⟩
  obtain ⟨μ, rfl⟩ := Multiset.exists_cons_of_mem h₁
  obtain ⟨ν, rfl⟩ := Multiset.exists_cons_of_mem h₂
  refine congrArg _ (ih μ (Multiset.lt_cons_self ..) (cancel_gamma a (by fun_prop) (by fun_prop) fun s => ?_)
    (Multiset.forall_mem_cons.1 hf).2 (Multiset.forall_mem_cons.1 hg).2)
  have := eq s
  simp only [invGamma_cons] at this
  linear_combination this

theorem Balanced.exists_symmetric (h : Balanced A μ ν) (dA : Differentiable ℂ A) (ne : A ≠ 0) : ∃ μ' c, μ'.card = μ.card ∧
    (∀ s, A s * mirror (invGamma μ') s = c * invGamma μ' s * mirror A s) ∧ ∀ s, invGamma μ' s = 0 → mirror (invGamma μ') s ≠ 0 := by
  obtain ⟨μ, ν, card, ⟨c, fe⟩, coprime⟩ := h.exists_coprime dA
  obtain ⟨ν, e⟩ : ∃ ν', ∀ s, invGamma ν (1 - s) = mirror (invGamma ν') s := ⟨ν.map conj, by simp [mirror, conj_invGamma]⟩
  simp only [e] at fe coprime
  have pole {ρ a} (ha : a ∈ ρ) : invGamma ρ (-a) = 0 := invGamma_eq_zero.2 ⟨a, ha, 0, by simp⟩
  have back (s) : mirror A s * invGamma ν s = conj c * mirror (invGamma μ) s * A s := by simpa [mirror] using congrArg conj (fe (1 - conj s))
  have c0 : c ≠ 0 := by
    rintro rfl
    obtain ⟨x, hx⟩ := (ν.finite_toSet.eventually_all.2 fun b _ => eventually_gt_atTop (-b.re)).exists
    have zero := cancel (g := mirror (invGamma ν)) dA ne (by fun_prop) (differentiable_const 0) (by simp [fe]) (1 - x)
    obtain ⟨b, hb, k, e⟩ := (invGamma_eq_zero (μ := ν) (s := x)).1 (by simpa [mirror] using zero)
    have : x + b.re = -(2 * k) := by simpa using congrArg re e
    linarith [hx b hb, k.cast_nonneg (α := ℝ)]
  obtain rfl : μ = ν := shifts_unique (f := fun s => c * conj c * mirror (invGamma μ) s) (g := mirror (invGamma ν)) (by fun_prop) (by fun_prop)
    (cancel dA ne (by fun_prop) (by fun_prop) fun s => by linear_combination -(c * invGamma μ s) * back s - invGamma ν s * fe s)
    (fun a ha => mul_ne_zero (by simpa) fun zero => coprime _ ((map_eq_zero _).1 zero) (by simp [mirror, pole ha])) fun a ha => coprime _ (pole ha)
  exact ⟨μ, c, card, fe, coprime⟩

theorem IsHalf.completed_of_equation {m : ℕ} {N : ℝ} (half : IsHalf L m Λ) (pos : 0 < N) (df : Differentiable ℂ f) (dQ : Differentiable ℂ Q)
    (poles : ∀ s, Q s = 0 → s.re = 1 ∧ f s ≠ 0) (far : ∀ᶠ s in comap re atTop, f s = Q s * L s)
    (fe : Balanced (fun s => (N : ℂ) ^ (s / 2) * mirror Q s * f s) μ ν) : ∃ μ' ξ, μ'.card = μ.card ∧ IsCompleted L N μ' m ξ := by
  have N0 := ofReal_ne_zero.2 pos.ne'
  have same {s : ℂ} (hs : 0 < s.re) : Q s * Λ s = (s - 1) ^ m * f s := by
    obtain ⟨x, hx, far⟩ := ((atTop_basis' (1 : ℝ)).comap re).eventually_iff.1 far
    exact ((dQ.differentiableOn.mul half.1).analyticOnNhd isOpen_half).eqOn_of_preconnected_of_eventuallyEq (z₀ := (x + 1 : ℝ))
      (g := fun s => (s - 1) ^ m * f s) (fun s _ => Differentiable.analyticAt (by fun_prop) s) (convex_halfSpace_re_gt 0).isPreconnected
      (show 0 < x + 1 by linarith) (((continuous_re.tendsto (x + 1 : ℝ)).eventually_const_lt (lt_add_one x)).mono fun s k => by
        simp only [Pi.mul_apply, far (x := s) k.le, half.eq s (hx.trans_lt k)]; ring) hs
  have Q0 {s : ℂ} (hs : 0 < s.re) : mirror Q s ≠ 0 := fun zero => hs.ne' (by simpa using (poles _ ((map_eq_zero _).1 zero)).1)
  obtain ⟨A, hA⟩ : ∃ A : ℂ → ℂ, A = fun s => (N : ℂ) ^ (s / 2) * mirror Q s * f s := ⟨_, rfl⟩
  have zeros {s : ℂ} (hs : 0 < s.re) (zero : A s = 0) : s.re = 1 / 2 := by
    have zero : f s = 0 := by simpa [hA, N0, Q0 hs] using zero
    exact half.zeros s hs ((mul_eq_zero.1 (by rw [same hs, zero, mul_zero])).resolve_left fun k => (poles s k).2 zero)
  obtain ⟨μ, c, card, fe, coprime⟩ := (hA ▸ fe : Balanced A μ ν).exists_symmetric
    (hA ▸ (((differentiable_id.div_const 2).const_cpow (.inl N0)).mul (differentiable_mirror dQ)).mul df)
    (Function.ne_iff.2 ⟨1, mt (zeros (s := 1) one_pos) (by simp)⟩)
  have shifts (a) (ha : a ∈ μ) : 0 ≤ a.re := by
    by_contra! neg
    have pole : invGamma μ (-a) = 0 := invGamma_eq_zero.2 ⟨a, ha, 0, by simp⟩
    have line : -a.re = 1 / 2 := zeros (s := -a) (by simpa) (by simpa [pole, coprime _ pole] using fe (-a))
    exact coprime _ pole (by rw [mirror, show 1 - conj (-a) = -a from Complex.ext (by simp; linarith) (by simp), pole, map_zero])
  obtain ⟨X, hX⟩ : ∃ X : ℂ → ℂ, ∀ s, X s = s ^ m * (N : ℂ) ^ (s / 2) * gammaFactor μ s * Λ s := ⟨_, fun _ => rfl⟩
  have link {s : ℂ} (hs : 0 < s.re) : Q s * mirror Q s * invGamma μ s * X s = (s * (s - 1)) ^ m * A s := by
    rw [hX, hA, gammaFactor_eq, mul_pow]
    linear_combination s ^ m * (N : ℂ) ^ (s / 2) * mirror Q s * (same hs + Q s * Λ s * mul_inv_cancel₀ (invGamma_ne_zero shifts hs))
  refine ⟨μ, (half.exists_isCompleted (ε := c) pos shifts hX (Eventually.frequently (eventually_nhdsWithin_of_eventually_nhds ?_))).imp fun _ => (⟨card, ·⟩)⟩
  filter_upwards [(isOpen_Ioo.preimage continuous_re).mem_nhds (show (1 / 2 : ℂ) ∈ re ⁻¹' Set.Ioo 0 1 by norm_num)] with s ⟨h₀, h₁⟩
  have h₂ : 0 < (1 - conj s).re := by simpa
  have back : mirror Q s * Q s * mirror (invGamma μ) s * mirror X s = (s * (s - 1)) ^ m * mirror A s := by
    rw [show s * (s - 1) = (1 - s) * (1 - s - 1) by ring]
    simpa [mirror] using congrArg conj (link h₂)
  refine mul_left_cancel₀ (a := Q s * mirror Q s * invGamma μ s * mirror (invGamma μ) s) (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (fun k => h₁.ne (poles s k).1) (Q0 h₀)) (invGamma_ne_zero shifts h₀)) ((map_ne_zero _).2 (invGamma_ne_zero shifts h₂))) ?_
  linear_combination mirror (invGamma μ) s * link h₀ - c * invGamma μ s * back + (s * (s - 1)) ^ m * fe s

end FontaineMazurTheory.Automorphy.HasseWeil

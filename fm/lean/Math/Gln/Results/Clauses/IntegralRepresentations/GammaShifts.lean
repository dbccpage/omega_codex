import Gln.Results.Clauses.IntegralRepresentations.FunctionalEquationStatements

set_option autoImplicit false

noncomputable section
namespace MainClauses.IntegralRep
open scoped ComplexConjugate

namespace GammaShifts

theorem eq_of_sum_eq {G : Type} [Monoid G] (S T : Multiset (G →* ℂ))
    (h : ∀ g, (S.map fun χ => χ g).sum = (T.map fun χ => χ g).sum) : S = T := by
  classical
  have key (M : Multiset (G →* ℂ)) (hM : M.toFinset ⊆ (S + T).toFinset) (g : G) :
      (M.map fun χ => χ g).sum = ∑ χ ∈ (S + T).toFinset, (M.count χ : ℂ) * χ g := by
    rw [Finset.sum_multiset_map_count]
    simp only [nsmul_eq_mul]
    refine Finset.sum_subset hM fun χ _ hχ => ?_
    simp [Multiset.count_eq_zero_of_notMem (mt Multiset.mem_toFinset.2 hχ)]
  refine Multiset.ext' fun χ => ?_
  by_cases hχ : χ ∈ (S + T).toFinset
  · have := linearIndependent_iff'ₛ.1 (linearIndependent_monoidHom G ℂ) (S + T).toFinset (fun χ => (S.count χ : ℂ))
      (fun χ => (T.count χ : ℂ)) (funext fun g => by
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [← key S (by simp), ← key T (by simp), h]) χ hχ
    exact_mod_cast this
  · rw [Multiset.mem_toFinset, Multiset.mem_add, not_or] at hχ
    rw [Multiset.count_eq_zero_of_notMem hχ.1, Multiset.count_eq_zero_of_notMem hχ.2]

def character (x : ℝ × ℝ) : Multiplicative (ℝ × ℝ) →* ℂ where
  toFun g := Complex.exp (x.1 * g.toAdd.1 * .I) * Complex.exp (x.2 * g.toAdd.2 * .I)
  map_one' := by simp
  map_mul' g g' := by
    simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, ← Complex.exp_add]
    push_cast
    ring_nf

theorem character_apply (x : ℝ × ℝ) (t θ : ℝ) :
    character x (.ofAdd (t, θ)) = Complex.exp (x.1 * t * .I) * Complex.exp (x.2 * θ * .I) := rfl

theorem eq_of_exp_eq {x y : ℝ} (h : ∀ t : ℝ, Complex.exp (x * t * .I) = Complex.exp (y * t * .I)) : x = y := by
  have hd (x : ℝ) : HasDerivAt (fun t : ℝ => Complex.exp (x * t * .I)) (x * .I) 0 := by
    simpa using ((((hasDerivAt_id (0 : ℝ)).ofReal_comp).const_mul (x : ℂ)).mul_const Complex.I).cexp
  have hx := hd x
  simp only [h] at hx
  simpa using hx.unique (hd y)

theorem character_injective : Function.Injective character := by
  intro x y h
  refine Prod.ext (eq_of_exp_eq fun t => ?_) (eq_of_exp_eq fun t => ?_)
  · simpa [character_apply] using DFunLike.congr_fun h (.ofAdd (t, 0))
  · simpa [character_apply] using DFunLike.congr_fun h (.ofAdd (0, t))

theorem frequencies {A B : Multiset ℝ} {C : Multiset (ℝ × ℕ)} {N w : ℕ} (H : HasTypes A B C N w) : ∃ h : Fin N → ℕ,
    ((A + B).map fun β => (β, (0 : ℝ))) + ((C.map fun e => (e.1, (e.2 : ℝ))) + C.map fun e => (e.1, -(e.2 : ℝ))) =
      Finset.univ.val.map fun i => ((0 : ℝ), 2 * (h i : ℝ) - w) := by
  obtain ⟨-, h, hw, H⟩ := H
  refine ⟨h, Multiset.map_injective character_injective (eq_of_sum_eq _ _ fun g => ?_)⟩
  obtain ⟨⟨t, θ⟩, rfl⟩ := Multiplicative.ofAdd.surjective g
  obtain ⟨u, hu⟩ : ∃ u : ℂ, u = Complex.exp (t / 2 + θ * .I) := ⟨_, rfl⟩
  have hn : ‖u‖ = Real.exp (t / 2) := by simp [hu, Complex.norm_exp]
  have hc : (‖u‖ : ℂ) = Complex.exp (t / 2) := by simp [hn]
  have hl : Real.log (‖u‖ ^ 2) = t := by rw [Real.log_pow, hn, Real.log_exp]; ring
  have hr (n : ℕ) : (2 * ((u / ‖u‖) ^ n).re : ℂ) = Complex.exp (n * θ * .I) + Complex.exp (-n * θ * .I) := by
    rw [Complex.re_eq_add_conj, hc, hu, ← Complex.exp_sub, add_sub_cancel_left, ← Complex.exp_nat_mul, ← Complex.exp_conj]
    simp only [map_mul, map_natCast, Complex.conj_ofReal, Complex.conj_I]
    ring_nf
  have hi (i) : u ^ h i * conj u ^ (w - h i) = (‖u‖ : ℂ) ^ w * Complex.exp ((2 * h i - w) * θ * .I) := by
    rw [hc, hu, ← Complex.exp_conj]
    simp only [← Complex.exp_nat_mul, ← Complex.exp_add, map_add, map_mul, map_div₀, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
      Nat.cast_sub (hw i)]
    ring_nf
  have E := H u (hu ▸ Complex.exp_ne_zero _)
  simp only [hl, hr, hi, ← Finset.mul_sum] at E
  have E := mul_left_cancel₀ (pow_ne_zero w (hc ▸ Complex.exp_ne_zero _)) E
  simp only [mul_add, Multiset.sum_map_add] at E
  simp only [Multiset.map_add, Multiset.map_map, Multiset.sum_add, Function.comp_def, character_apply, Finset.sum_map_val] at E ⊢
  simpa using E

open scoped Classical in
theorem count_shifts (D : CompletionData) {w h : ℕ} (hw : 2 * h < w) :
    (D.shifts w).count ((w : ℂ) / 2 - h + 1) = D.H.count h + (D.H.map (· + 1)).count h := by
  have h0 : (0 : ℂ) ≠ (w : ℂ) / 2 - h + 1 := fun e => by
    have : ((2 * h : ℕ) : ℂ) = (w + 2 : ℕ) := by push_cast; linear_combination 2 * e
    have := Nat.cast_injective this
    omega
  have h1 : (1 : ℂ) ≠ (w : ℂ) / 2 - h + 1 := fun e => by
    have : ((2 * h : ℕ) : ℂ) = w := by push_cast; linear_combination 2 * e
    exact hw.ne (Nat.cast_injective this)
  have hb : (D.H.bind fun h : ℕ => {(w : ℂ) / 2 - h, (w : ℂ) / 2 - h + 1}) =
      (D.H + D.H.map (· + 1)).map fun h : ℕ => (w : ℂ) / 2 - h + 1 := by
    simp only [Multiset.insert_eq_cons, Multiset.bind_cons, Multiset.bind_singleton, Multiset.map_add, Multiset.map_map]
    rw [add_comm]
    congr 1
    exact Multiset.map_congr rfl fun x _ => by simp only [Function.comp_apply]; push_cast; ring
  rw [CompletionData.shifts, hb, Multiset.count_add,
    Multiset.count_map_eq_count' (fun h : ℕ => (w : ℂ) / 2 - h + 1) _ fun x y e => by simpa using e]
  simp only [Multiset.count_add, Multiset.count_replicate, h0, h1, ↓reduceIte, zero_add]

theorem gamma_eq (D : CompletionData) (w : ℕ) (s : ℂ) :
    D.gamma w s = ((D.shifts w).map fun m => Complex.Gammaℝ (s - w / 2 + m)).prod := by
  simp only [CompletionData.gamma, CompletionData.shifts, Multiset.map_add, Multiset.prod_add, Multiset.map_replicate,
    Multiset.prod_replicate, add_zero, Multiset.map_bind, Multiset.prod_bind]
  congr 2
  refine Multiset.map_congr rfl fun h _ => ?_
  simp [← Complex.Gammaℝ_mul_Gammaℝ_add_one, ← add_assoc]

theorem re_shift_nonneg (D : CompletionData) {w : ℕ} (hD : ∀ h ∈ D.H, 2 * h < w) {m : ℂ} (hm : m ∈ D.shifts w) : 0 ≤ m.re := by
  simp only [CompletionData.shifts, Multiset.mem_add, Multiset.mem_replicate, Multiset.mem_bind, Multiset.insert_eq_cons,
    Multiset.mem_cons, Multiset.mem_singleton] at hm
  obtain (⟨-, rfl⟩ | ⟨-, rfl⟩) | ⟨h, hh, hm⟩ := hm
  · simp
  · simp
  · have : 2 * (h : ℝ) < w := by exact_mod_cast hD h hh
    obtain rfl | rfl := hm <;> simp <;> linarith

end GammaShifts

theorem shifts : St_shifts := by
  intro A B C N w H
  obtain ⟨h, E⟩ := GammaShifts.frequencies H
  have hAB (β) (hβ : β ∈ A + B) : β = 0 ∧ Even w := by
    obtain ⟨i, -, hi⟩ := Multiset.mem_map.1 (Multiset.mem_of_le E.le (Multiset.mem_add.2 (.inl (Multiset.mem_map_of_mem _ hβ))))
    rw [Prod.mk.injEq] at hi
    exact ⟨hi.1.symm, h i, by exact_mod_cast (by linarith [hi.2] : (w : ℝ) = h i + h i)⟩
  have hC (e) (he : e ∈ C) : e.1 = 0 ∧ 2 * ((w - e.2) / 2) + e.2 = w := by
    obtain ⟨i, -, hi⟩ := Multiset.mem_map.1
      (Multiset.mem_of_le E.le (Multiset.mem_add.2 (.inr (Multiset.mem_add.2 (.inr (Multiset.mem_map_of_mem _ he))))))
    rw [Prod.mk.injEq] at hi
    have : 2 * h i + e.2 = w := by exact_mod_cast (by linarith [hi.2] : 2 * (h i : ℝ) + e.2 = w)
    exact ⟨hi.1.symm, by omega⟩
  refine ⟨A.card, B.card, C.map fun e => (w - e.2) / 2, fun hw => ?_, ?_, ?_, fun Q η R => ?_⟩
  · have : A + B = 0 := Multiset.eq_zero_of_forall_notMem fun β hβ => Nat.not_even_iff_odd.2 hw (hAB β hβ).2
    simpa using this
  · refine Multiset.forall_mem_map_iff.2 fun e he => ?_
    have := (hC e he).2
    have := H.1 e he
    omega
  · simpa [two_mul] using congrArg Multiset.card E
  · simp only [weilShifts, CompletionData.shifts, ← Multiset.map_const', Multiset.bind_map]
    refine congrArg₂ _ (congrArg₂ _ (Multiset.map_congr rfl fun β hβ => ?_) (Multiset.map_congr rfl fun β hβ => ?_))
      (Multiset.bind_congr fun e he => ?_)
    · simp [(hAB β (Multiset.mem_add.2 (.inl hβ))).1]
    · simp [(hAB β (Multiset.mem_add.2 (.inr hβ))).1]
    · have h₁ : 2 * (((w - e.2) / 2 : ℕ) : ℂ) + e.2 = w := by exact_mod_cast (hC e he).2
      have h₂ : (w : ℂ) / 2 - ((w - e.2) / 2 : ℕ) = e.2 / 2 := by linear_combination -h₁ / 2
      simp [h₂, (hC e he).1]

theorem shifts_inj : St_shifts_inj := by
  classical
  intro D D' w hD hD' E
  have key (h : ℕ) (ih : (D.H.map (· + 1)).count h = (D'.H.map (· + 1)).count h) : D.H.count h = D'.H.count h := by
    by_cases hw : 2 * h < w
    · have := GammaShifts.count_shifts D hw
      rw [E, GammaShifts.count_shifts D' hw] at this
      omega
    · rw [Multiset.count_eq_zero_of_notMem (mt (hD h) hw), Multiset.count_eq_zero_of_notMem (mt (hD' h) hw)]
  have hH : D.H = D'.H := by
    ext h
    induction h with
    | zero => exact key 0 (by simp)
    | succ h ih => exact key _ (by rwa [Multiset.count_map_eq_count' _ _ (add_left_injective 1),
        Multiset.count_map_eq_count' _ _ (add_left_injective 1)])
  rw [CompletionData.shifts, CompletionData.shifts, hH, add_left_inj] at E
  exact ⟨by simpa [Multiset.count_replicate] using congrArg (Multiset.count 0) E,
    by simpa [Multiset.count_replicate] using congrArg (Multiset.count 1) E, hH⟩

theorem weak : St_weak := by
  intro K _ _ ℓ d w m _ U ι S D ξ H
  refine ⟨H.Q_pos, fun μ hμ => by linarith [GammaShifts.re_shift_nonneg D H.lt hμ], fun e he => ?_,
    fun s => ξ s / ((s - w / 2) * (s - w / 2 - 1)) ^ m, fun s _ => ?_, fun s hs => ?_, .of_forall fun s => ?_⟩
  · exact (H.norm_R e he).trans_lt (Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast e.1.2.one_lt) (by linarith))
  · exact (H.entire.analyticAt s).meromorphicAt.fun_div (AnalyticAt.meromorphicAt (by fun_prop))
  · obtain ⟨L, hL, e⟩ := H.product s hs
    have h₀ : s - w / 2 ≠ 0 := Complex.ne_zero_of_re_pos (by simp; linarith)
    have h₁ : s - w / 2 - 1 ≠ 0 := Complex.ne_zero_of_re_pos (by simp; linarith)
    refine ⟨L, hL, ?_⟩
    beta_reduce
    rw [e, mul_div_cancel_left₀ _ (pow_ne_zero _ (mul_ne_zero h₀ h₁)), GammaShifts.gamma_eq]
  · simp only [map_div₀, map_pow, map_mul, map_sub, map_add, map_natCast, map_one, map_ofNat, Complex.conj_conj]
    rw [H.equation s, mul_div_assoc]
    congr 3
    ring

end MainClauses.IntegralRep
end

set_option autoImplicit false

noncomputable section
namespace MainClauses.IntegralRep
open Filter Topology Complex
open scoped Classical

namespace GammaFactorDivisors

def HasOrder (f : ℂ → ℂ) (s : ℂ) (n : ℤ) : Prop := MeromorphicAt f s ∧ meromorphicOrderAt f s = n

theorem HasOrder.mul {f g : ℂ → ℂ} {s : ℂ} {a b : ℤ} (hf : HasOrder f s a) (hg : HasOrder g s b) :
    HasOrder (fun z => f z * g z) s (a + b) :=
  ⟨hf.1.mul hg.1, (meromorphicOrderAt_mul hf.1 hg.1).trans (by rw [hf.2, hg.2]; rfl)⟩

theorem HasOrder.inv {f : ℂ → ℂ} {s : ℂ} {a : ℤ} (hf : HasOrder f s a) : HasOrder (fun z => (f z)⁻¹) s (-a) :=
  ⟨hf.1.inv, (meromorphicOrderAt_inv (f := f)).trans (by rw [hf.2]; rfl)⟩

theorem hasOrder_of_analytic {f : ℂ → ℂ} {s : ℂ} {n : ℕ} (hf : AnalyticAt ℂ f s) (h : analyticOrderAt f s = n) : HasOrder f s n :=
  ⟨hf.meromorphicAt, by rw [hf.meromorphicOrderAt_eq, h]; rfl⟩

theorem hasOrder_prod {α : Type} {f : α → ℂ → ℂ} {s : ℂ} {n : α → ℕ} (h : ∀ a, HasOrder (f a) s (n a)) (A : Multiset α) :
    HasOrder (fun z => (A.map fun a => f a z).prod) s ((A.map n).sum : ℕ) := by
  induction A using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, Multiset.sum_zero]
    exact hasOrder_of_analytic analyticAt_const (analyticAt_const.analyticOrderAt_eq_zero.2 one_ne_zero)
  | cons a A ih => simpa only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, Nat.cast_add] using (h a).mul ih

def poleOrder (s m : ℂ) : ℕ := analyticOrderNatAt (fun z => (Gammaℝ (z + m))⁻¹) s

theorem analyticAt_gamma (s m : ℂ) : AnalyticAt ℂ (fun z => (Gammaℝ (z + m))⁻¹) s :=
  (differentiable_Gammaℝ_inv.comp (differentiable_id.add_const m)).analyticAt s

theorem analyticOrderAt_gamma (s m : ℂ) : analyticOrderAt (fun z => (Gammaℝ (z + m))⁻¹) s = poleOrder s m := by
  refine (Nat.cast_analyticOrderNatAt ?_).symm
  refine AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected (fun z _ => analyticAt_gamma z m) isPreconnected_univ
    (Set.mem_univ (1 - m)) (Set.mem_univ s) ?_
  rw [(analyticAt_gamma _ m).analyticOrderAt_eq_zero.2 (by simp)]
  simp

theorem poleOrder_eq_zero {s m : ℂ} : poleOrder s m = 0 ↔ ∀ n : ℕ, s + m ≠ -(2 * n) := by
  have h := (analyticAt_gamma s m).analyticOrderAt_eq_zero
  rwa [analyticOrderAt_gamma, Nat.cast_eq_zero, Ne, inv_eq_zero, Gammaℝ_eq_zero_iff, not_exists] at h

theorem sum_poleOrder_eq_zero {μ : Multiset ℂ} {a : ℂ} (h : ∀ m ∈ μ, a.re ≤ m.re) : (μ.map (poleOrder (-a))).sum = 0 ↔ a ∉ μ := by
  simp only [Multiset.sum_eq_zero_iff, Multiset.forall_mem_map_iff, poleOrder_eq_zero]
  refine ⟨fun H ha => H a ha 0 (by simp), fun ha m hm n hn => ha ?_⟩
  have hre : -a.re + m.re = -(2 * (n : ℝ)) := by simpa using congrArg re hn
  obtain rfl : n = 0 := Nat.cast_nonpos.1 (by linarith [h m hm] : (n : ℝ) ≤ 0)
  rwa [show a = m by simpa [neg_add_eq_zero] using hn]

theorem shifts_eq (μ μ' : Multiset ℂ) (h : ∀ s, (μ.map (poleOrder s)).sum = (μ'.map (poleOrder s)).sum) : μ = μ' := by
  induction μ using Multiset.strongInductionOn generalizing μ' with
  | ih μ ih =>
    by_cases h0 : μ + μ' = 0
    · obtain ⟨rfl, rfl⟩ := add_eq_zero.1 h0
      rfl
    obtain ⟨a, ha, hmin⟩ := Multiset.exists_min_image re h0
    simp only [Multiset.mem_add] at ha hmin
    have hiff : a ∈ μ ↔ a ∈ μ' := by
      rw [← not_iff_not, ← sum_poleOrder_eq_zero fun m hm => hmin m (.inl hm), h, sum_poleOrder_eq_zero fun m hm => hmin m (.inr hm)]
    obtain ⟨ν, rfl⟩ := Multiset.exists_cons_of_mem (ha.elim id hiff.2)
    obtain ⟨ν', rfl⟩ := Multiset.exists_cons_of_mem (ha.elim hiff.1 id)
    rw [ih ν (Multiset.lt_cons_self ν a) ν' fun s => by simpa using h s]

def term (s : ℂ) (e : Nat.Primes × ℂ) : ℂ := 1 - e.2 * (e.1 : ℂ) ^ (-s)

def zeroOrder (s : ℂ) (e : Nat.Primes × ℂ) : ℕ := if term s e = 0 then 1 else 0

theorem prime_ne_zero (p : Nat.Primes) : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 p.2.ne_zero

theorem log_pos (p : Nat.Primes) : 0 < Real.log p := Real.log_pos (Nat.one_lt_cast.2 p.2.one_lt)

theorem term_eq (s : ℂ) (e : Nat.Primes × ℂ) : term s e = 1 - e.2 * exp (-(Real.log e.1 * s)) := by
  rw [term, cpow_def_of_ne_zero (prime_ne_zero _), natCast_log, mul_neg]

theorem term_eq_zero {s : ℂ} {e : Nat.Primes × ℂ} : term s e = 0 ↔ e.2 = exp (Real.log e.1 * s) := by
  rw [term_eq, sub_eq_zero, exp_neg, eq_comm, mul_inv_eq_one₀ (exp_ne_zero _)]

theorem hasDerivAt_term (s : ℂ) (e : Nat.Primes × ℂ) : HasDerivAt (term · e) ((1 - term s e) * Real.log e.1) s := by
  simp only [term_eq]
  exact ((((hasDerivAt_id' s).const_mul (Real.log e.1 : ℂ)).fun_neg.cexp.const_mul e.2).const_sub 1).congr_deriv (by ring)

theorem hasOrder_term (s : ℂ) (e : Nat.Primes × ℂ) : HasOrder (term · e) s (zeroOrder s e) := by
  have ha : AnalyticAt ℂ (term · e) s := Differentiable.analyticAt (fun z => (hasDerivAt_term z e).differentiableAt) s
  refine hasOrder_of_analytic ha ?_
  unfold zeroOrder
  split_ifs with h
  · refine ha.analyticOrderAt_eq_one_of_zero_deriv_ne_zero h ?_
    rw [(hasDerivAt_term s e).deriv, h, sub_zero, one_mul]
    exact ofReal_ne_zero.2 (log_pos _).ne'
  · exact ha.analyticOrderAt_eq_zero.2 h

theorem prod_term_ne_zero (A : Multiset (Nat.Primes × ℂ)) : ∀ᶠ s in codiscrete ℂ, (A.map (term s)).prod ≠ 0 := by
  refine mem_codiscrete.2 fun s => ?_
  have h := hasOrder_prod (hasOrder_term s) A
  rw [disjoint_principal_right, compl_compl]
  exact (meromorphicOrderAt_ne_top_iff_eventually_ne_zero h.1).1 (h.2 ▸ WithTop.coe_ne_top)

theorem zeros_infinite {e : Nat.Primes × ℂ} (he : e.2 ≠ 0) : {s | term s e = 0}.Infinite := by
  have hl := ofReal_ne_zero.2 (log_pos e.1).ne'
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℤ => (log e.2 + k * (2 * Real.pi * I)) / Real.log e.1)
    (fun a b h => ?_) fun k => term_eq_zero.2 ?_
  · exact Int.cast_injective (mul_right_cancel₀ two_pi_I_ne_zero (add_left_cancel ((div_left_inj' hl).1 h)))
  · rw [mul_div_cancel₀ _ hl, exp_add, exp_log he, exp_int_mul_two_pi_mul_I, mul_one]

theorem zeros_progression {s t : ℂ} {e : Nat.Primes × ℂ} (hs : term s e = 0) (ht : term t e = 0) :
    s.re = t.re ∧ ∃ k : ℕ, Real.log e.1 * |s.im - t.im| = k * (2 * Real.pi) := by
  obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.1 ((term_eq_zero.1 hs).symm.trans (term_eq_zero.1 ht))
  have hl := log_pos e.1
  generalize Real.log e.1 = l at hk hl
  have him : l * s.im = l * t.im + k * (2 * Real.pi) := by simpa using congrArg im hk
  refine ⟨by simpa [hl.ne'] using congrArg re hk, k.natAbs, ?_⟩
  rw [← abs_of_pos hl, ← abs_mul, mul_sub, him, add_sub_cancel_left, abs_mul, abs_of_pos Real.two_pi_pos, Nat.cast_natAbs, Int.cast_abs]

theorem common_zeros {e e' : Nat.Primes × ℂ} (h : e ≠ e') : {s | term s e = 0 ∧ term s e' = 0}.Subsingleton := by
  intro s hs t ht
  obtain ⟨hre, a, ha⟩ := zeros_progression hs.1 ht.1
  obtain ⟨-, b, hb⟩ := zeros_progression hs.2 ht.2
  by_cases h0 : a = 0
  · rw [h0, Nat.cast_zero, zero_mul, mul_eq_zero_iff_left (log_pos _).ne', abs_eq_zero, sub_eq_zero] at ha
    exact Complex.ext hre ha
  have hlog : a * Real.log e'.1 = b * Real.log e.1 :=
    mul_right_cancel₀ Real.two_pi_pos.ne' (by linear_combination Real.log e.1 * hb - Real.log e'.1 * ha)
  have hpow : (e'.1 : ℕ) ^ a = (e.1 : ℕ) ^ b := by
    have H := congrArg Real.exp hlog
    rw [Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (Nat.cast_pos.2 e'.1.2.pos), Real.exp_log (Nat.cast_pos.2 e.1.2.pos)] at H
    exact_mod_cast H
  have hp : e'.1 = e.1 := Nat.Primes.coe_nat_injective (Nat.prime_eq_prime_of_dvd_pow e'.1.2 e.1.2 (hpow ▸ dvd_pow_self _ h0))
  exact absurd (Prod.ext hp.symm (by rw [term_eq_zero.1 hs.1, term_eq_zero.1 hs.2, hp])) h

theorem common_poles (e : Nat.Primes × ℂ) (m : ℂ) : {s | term s e = 0 ∧ poleOrder s m ≠ 0}.Subsingleton := by
  have him (s : ℂ) (h : poleOrder s m ≠ 0) : s.im + m.im = 0 := by
    obtain ⟨n, hn⟩ : ∃ n : ℕ, s + m = -(2 * n) := by simpa [poleOrder_eq_zero] using h
    simpa using congrArg im hn
  exact fun s hs t ht => Complex.ext (zeros_progression hs.1 ht.1).1 (by linarith [him s hs.2, him t ht.2])

theorem eventually_sum_poleOrder (e : Nat.Primes × ℂ) (μ : Multiset ℂ) :
    ∀ᶠ s in cofinite, term s e = 0 → (μ.map (poleOrder s)).sum = 0 := by
  induction μ using Multiset.induction_on with
  | empty => simp
  | cons m μ ih =>
    filter_upwards [ih, (common_poles e m).finite.eventually_cofinite_notMem] with s h₁ h₂ hs
    rw [Multiset.map_cons, Multiset.sum_cons, h₁ hs, add_zero]
    exact not_not.1 fun h => h₂ ⟨hs, h⟩

theorem eventually_sum_zeroOrder (e : Nat.Primes × ℂ) (A : Multiset (Nat.Primes × ℂ)) :
    ∀ᶠ s in cofinite, term s e = 0 → (A.map (zeroOrder s)).sum = A.count e := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons e' A ih =>
    rcases eq_or_ne e e' with rfl | h
    · filter_upwards [ih] with s h₁ hs
      rw [Multiset.map_cons, Multiset.sum_cons, h₁ hs]
      simp [zeroOrder, hs, add_comm]
    · filter_upwards [ih, (common_zeros h).finite.eventually_cofinite_notMem] with s h₁ h₂ hs
      have hs' : term s e' ≠ 0 := fun H => h₂ ⟨hs, H⟩
      rw [Multiset.map_cons, Multiset.sum_cons, h₁ hs]
      simp [zeroOrder, hs', h]

theorem prod_term_filter (A : Multiset (Nat.Primes × ℂ)) (s : ℂ) :
    ((A.filter (·.2 ≠ 0)).map (term s)).prod = (A.map (term s)).prod := by
  conv_rhs => rw [← Multiset.filter_add_not (·.2 ≠ 0) A, Multiset.map_add, Multiset.prod_add]
  rw [Multiset.prod_eq_one (s := (A.filter (¬ ·.2 ≠ 0)).map (term s)), mul_one]
  exact Multiset.forall_mem_map_iff.2 fun e he => by simp [term, not_not.1 (Multiset.mem_filter.1 he).2]

theorem prod_term_eq {μ μ' : Multiset ℂ} {A B : Multiset (Nat.Primes × ℂ)}
    (h : ∀ s, (A.map (zeroOrder s)).sum + (μ'.map (poleOrder s)).sum = (B.map (zeroOrder s)).sum + (μ.map (poleOrder s)).sum) (s : ℂ) :
    (A.map (term s)).prod = (B.map (term s)).prod := by
  suffices H : A.filter (·.2 ≠ 0) = B.filter (·.2 ≠ 0) by rw [← prod_term_filter, H, prod_term_filter]
  ext e
  rw [Multiset.count_filter, Multiset.count_filter]
  split_ifs with he
  · obtain ⟨t, ht, ⟨hA, hB⟩, hμ, hμ'⟩ := ((zeros_infinite he).frequently_cofinite.and_eventually
      (((eventually_sum_zeroOrder e A).and (eventually_sum_zeroOrder e B)).and
        ((eventually_sum_poleOrder e μ).and (eventually_sum_poleOrder e μ')))).exists
    simpa only [hA ht, hB ht, hμ ht, hμ' ht, add_zero] using h t
  · rfl

theorem hasOrder_total (μ : Multiset ℂ) (R : FiniteProduct) (s : ℂ) :
    HasOrder (fun z => (μ.map fun m => Gammaℝ (z + m)).prod * R.eval z) s
      (-((μ.map (poleOrder s)).sum : ℕ) + (((R.num.map (zeroOrder s)).sum : ℕ) + -((R.den.map (zeroOrder s)).sum : ℕ))) := by
  have h := (hasOrder_prod (fun m => hasOrder_of_analytic (analyticAt_gamma s m) (analyticOrderAt_gamma s m)) μ).inv
  simp only [Multiset.prod_map_inv, inv_inv] at h
  exact h.mul ((hasOrder_prod (hasOrder_term s) R.num).mul (hasOrder_prod (hasOrder_term s) R.den).inv)

end GammaFactorDivisors

open GammaFactorDivisors in
theorem divisors : St_divisors := by
  intro μ μ' R R' h
  have hord (s : ℂ) : ((R.num + R'.den).map (zeroOrder s)).sum + (μ'.map (poleOrder s)).sum =
      ((R'.num + R.den).map (zeroOrder s)).sum + (μ.map (poleOrder s)).sum := by
    have H := WithTop.coe_injective ((hasOrder_total μ R s).2.symm.trans ((h s).trans (hasOrder_total μ' R' s).2))
    simp only [Multiset.map_add, Multiset.sum_add]
    omega
  have hprod := prod_term_eq hord
  refine ⟨shifts_eq μ μ' fun s => ?_, ?_⟩
  · have H := WithTop.coe_injective ((hasOrder_prod (hasOrder_term s) (R.num + R'.den)).2.symm.trans
      ((congrArg (meromorphicOrderAt · s) (funext hprod)).trans (hasOrder_prod (hasOrder_term s) (R'.num + R.den)).2))
    have := hord s
    omega
  · filter_upwards [prod_term_ne_zero R.den, prod_term_ne_zero R'.den] with s h₁ h₂
    have H := hprod s
    simp only [Multiset.map_add, Multiset.prod_add] at H
    exact (div_eq_div_iff h₁ h₂).2 H

end MainClauses.IntegralRep

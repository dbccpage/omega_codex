import Gln.Reciprocity.LocalLanglands.Compatibility.GroupPropositions

open NumberField Filter Complex RamanujanSelberg
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace LocalLanglandsTheory.Two

theorem half {F G : ℂ → ℂ} (hF : Differentiable ℂ F) (hG : Differentiable ℂ G) (x : ℝ) (h : ∀ s : ℂ, x < s.re → F s = G s) : F = G := by
  have o : IsOpen {s : ℂ | x < s.re} := isOpen_lt continuous_const continuous_re
  have m : {s : ℂ | x < s.re} ∈ 𝓝 (((x + 1 : ℝ) : ℂ)) := o.mem_nhds (by simp)
  exact AnalyticOnNhd.eq_of_eventuallyEq (fun s _ => hF.analyticAt s) (fun s _ => hG.analyticAt s) (Filter.eventually_of_mem m h)

theorem ne {F : ℂ → ℂ} (hF : Differentiable ℂ F) (h : F ≠ 0) : ∀ᶠ s in codiscrete ℂ, F s ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h
  exact AnalyticOnNhd.preimage_zero_mem_codiscrete (x := x) (fun s _ => hF.analyticAt s) hx

theorem ne1 {F : ℂ → ℂ} (hF : Differentiable ℂ F) (h : F ≠ 0) : ∀ᶠ s in codiscrete ℂ, F (1 - s) ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h
  refine ne (F := fun s => F (1 - s)) (hF.comp (by fun_prop)) (Function.ne_iff.2 ⟨1 - x, ?_⟩)
  simpa using hx

theorem differentiable_conj_comp_conj {F : ℂ → ℂ} (hF : Differentiable ℂ F) : Differentiable ℂ fun s => conj (F (conj s)) := fun s => by
  have := (hF (conj s)).conj_conj
  rw [conj_conj] at this
  exact this

theorem conj_comp_conj_ne_zero {F : ℂ → ℂ} (h : F ≠ 0) : (fun s => conj (F (conj s))) ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h
  refine Function.ne_iff.2 ⟨conj x, ?_⟩
  simpa using hx

theorem differentiable_multiset_prod₂ {α : Type} (M : Multiset α) (F : α → ℂ → ℂ) (h : ∀ a ∈ M, Differentiable ℂ (F a)) : Differentiable ℂ fun s => (M.map fun a => F a s).prod := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact (h a (Multiset.mem_cons_self _ _)).mul (ih fun b hb => h b (Multiset.mem_cons_of_mem hb))

theorem fdiff {α : Type} (S : Finset α) (F : α → ℂ → ℂ) (h : ∀ a, Differentiable ℂ (F a)) : Differentiable ℂ fun s => ∏ a ∈ S, F a s :=
  differentiable_multiset_prod₂ S.val F fun a _ => h a

theorem off {ι : Type} {b l : ι → ℂ} {p a : ℂ} (S : Finset ι) (hb : HasProd b p) (hl : HasProd l a) (h : ∀ v ∉ S, l v = b v) :
    p * ∏ v ∈ S, l v = a * ∏ v ∈ S, b v := by
  have e : ∀ c : ι → ℂ, HasProd (fun v => if v ∈ S then c v else 1) (∏ v ∈ S, c v) := fun c => by
    have := hasProd_prod_of_ne_finset_one (s := S) (f := fun v => if v ∈ S then c v else 1) (L := SummationFilter.unconditional ι) fun v hv => if_neg hv
    rwa [Finset.prod_congr rfl fun v hv => if_pos hv] at this
  refine (hb.mul (e l)).unique ?_
  convert hl.mul (e b) using 2 with v
  split_ifs with hv
  · exact mul_comm _ _
  · rw [h v hv]

theorem key {ι : Type} {B L : ι → ℂ → ℂ} {N D f Q : ℂ → ℂ} (S : Finset ι) (x₀ : ℝ) (dB : ∀ v, Differentiable ℂ (B v)) (dL : ∀ v, Differentiable ℂ (L v))
    (dN : Differentiable ℂ N) (dD : Differentiable ℂ D) (df : Differentiable ℂ f) (dQ : Differentiable ℂ Q)
    (hB : ∀ s : ℂ, 1 < s.re → D s ≠ 0 ∧ HasProd (fun v => (B v s)⁻¹) (N s / D s))
    (hL : ∀ s : ℂ, x₀ < s.re → ∃ a, HasProd (fun v => (L v s)⁻¹) a ∧ f s = Q s * a) (h : ∀ v ∉ S, L v = B v) (s : ℂ)
    (h1 : ∏ v ∈ S, B v s ≠ 0) (h2 : ∏ v ∈ S, L v s ≠ 0) : N s * Q s * ∏ v ∈ S, B v s = f s * D s * ∏ v ∈ S, L v s := by
  have pB := fdiff S B dB
  have pL := fdiff S L dL
  have := half (F := fun s => (N s * Q s * ∏ v ∈ S, B v s) * ((∏ v ∈ S, B v s) * ∏ v ∈ S, L v s))
    (G := fun s => (f s * D s * ∏ v ∈ S, L v s) * ((∏ v ∈ S, B v s) * ∏ v ∈ S, L v s))
    (((dN.mul dQ).mul pB).mul (pB.mul pL)) (((df.mul dD).mul pL).mul (pB.mul pL)) (max 1 x₀) fun s hs => by
      obtain ⟨d0, hb⟩ := hB s ((le_max_left _ _).trans_lt hs)
      obtain ⟨a, hl, e⟩ := hL s ((le_max_right _ _).trans_lt hs)
      have o := off S hb hl fun v hv => by rw [h v hv]
      rw [Finset.prod_inv_distrib, Finset.prod_inv_distrib] at o
      by_cases h1 : ∏ v ∈ S, B v s = 0
      · simp [h1]
      by_cases h2 : ∏ v ∈ S, L v s = 0
      · simp [h2]
      generalize ∏ v ∈ S, B v s = x at *
      generalize ∏ v ∈ S, L v s = y at *
      have o' : N s * x = a * D s * y := by
        field_simp at o
        linear_combination o
      rw [e]
      linear_combination Q s * x * y * o'
  exact mul_right_cancel₀ (mul_ne_zero h1 h2) (congrFun this s)

def G (μ : Multiset ℂ) (s : ℂ) : ℂ := (μ.map fun x => (Gammaℝ (s + x))⁻¹).prod
def R (T : Multiset ℝ) (s : ℂ) : ℂ := (T.map fun τ : ℝ => (s - τ * I) * (s - 1 - τ * I)).prod

theorem G_diff (μ : Multiset ℂ) : Differentiable ℂ (G μ) :=
  differentiable_multiset_prod₂ μ (fun x s => (Gammaℝ (s + x))⁻¹) fun x _ => differentiable_Gammaℝ_inv.comp (f := fun s => s + x) (by fun_prop)
theorem R_diff (T : Multiset ℝ) : Differentiable ℂ (R T) := differentiable_multiset_prod₂ T (fun τ s => (s - τ * I) * (s - 1 - τ * I)) fun x _ => by fun_prop
theorem G_ne {μ : Multiset ℂ} (h : ∀ x ∈ μ, 0 ≤ x.re) {s : ℂ} (hs : 1 < s.re) : G μ s ≠ 0 := by
  refine Multiset.prod_ne_zero fun h0 => ?_
  obtain ⟨x, hx, e⟩ := Multiset.mem_map.1 h0
  have := h x hx
  exact Gammaℝ_ne_zero_of_re_pos (s := s + x) (by rw [add_re]; linarith) (inv_eq_zero.1 e)
theorem R_ne (T : Multiset ℝ) {s : ℂ} (hs : 1 < s.re) : R T s ≠ 0 := by
  refine Multiset.prod_ne_zero fun h0 => ?_
  obtain ⟨x, -, e⟩ := Multiset.mem_map.1 h0
  rcases mul_eq_zero.1 e with e | e <;> (have := congrArg re e; simp at this; linarith)
theorem pow_conj {C : ℝ} (h : 0 < C) (s : ℂ) : conj ((C : ℂ) ^ s) = (C : ℂ) ^ conj s := by
  have := cpow_conj (C : ℂ) s (by rw [arg_ofReal_of_nonneg h.le]; exact Real.pi_ne_zero.symm)
  rw [this, conj_ofReal]
theorem conj_gammaReal (s : ℂ) : conj (Gammaℝ s) = Gammaℝ (conj s) := by
  rw [Gammaℝ_def, Gammaℝ_def, map_mul, pow_conj Real.pi_pos, ← Gamma_conj]
  simp [map_ofNat]
theorem Gq_eq_div_conj (μ : Multiset ℂ) (s : ℂ) : GammaRealQuotient μ s = G μ s / conj (G μ (conj (1 - s))) := by
  unfold GammaRealQuotient G
  rw [Multiset.prod_map_div, map_multiset_prod, Multiset.map_map]
  congr 3
  funext x
  simp [conj_gammaReal]
theorem conj_R_conj_one_sub (T : Multiset ℝ) (s : ℂ) : conj (R T (conj (1 - s))) = R T s := by
  unfold R
  rw [map_multiset_prod, Multiset.map_map]
  congr 2
  funext x
  simp
  ring

end Two
open Two

theorem s_two : St_two := by
  rintro K _ _ B μ T C η Λ ⟨hμ, hC, -, dΛ, fe, hp⟩ h0
  have C0 : (C : ℂ) ≠ 0 := ofReal_ne_zero.2 hC.ne'
  have E0 : ∀ s : ℂ, (C : ℂ) ^ s ≠ 0 := fun s h => C0 ((cpow_eq_zero_iff _ _).1 h).1
  have hB : ∀ s : ℂ, 1 < s.re → (C : ℂ) ^ (s / 2) * R T s ≠ 0 ∧ HasProd (fun v => (B v s)⁻¹) (Λ s * G μ s / ((C : ℂ) ^ (s / 2) * R T s)) :=
    fun s hs => ⟨mul_ne_zero (E0 _) (R_ne T hs), hp s hs⟩
  refine ⟨?_, fun L L' f g Q γ x₀ S hv df dg dQ Q0 hL hγ hS => ?_⟩
  · rintro μ' T' C' η' Λ' ⟨-, -, -, -, -, hp'⟩ rfl
    refine h0 (half dΛ (differentiable_const 0) 1 fun s hs => ?_)
    have := (hB s hs).2.unique (hp' s hs)
    rw [Pi.zero_apply, zero_mul, zero_div, div_eq_zero_iff, mul_eq_zero] at this
    exact (this.resolve_right (hB s hs).1).resolve_right (G_ne hμ hs)
  have dN : Differentiable ℂ fun s => Λ s * G μ s := dΛ.mul (G_diff μ)
  have dD : Differentiable ℂ fun s : ℂ => (C : ℂ) ^ (s / 2) * R T s :=
    (Differentiable.const_cpow (by fun_prop) (Or.inl C0)).mul (R_diff T)
  have k1 := key S x₀ (fun v => (hv v).1) (fun v => (hv v).2.1) dN dD df dQ hB
    (fun s hs => let ⟨a, _, h1, h2, _⟩ := hL s hs; ⟨a, h1, h2⟩) fun v h => (hS v h).1
  have k2 := key (Q := fun s => Q (1 - s)) S x₀ (fun v => differentiable_conj_comp_conj (hv v).1) (fun v => (hv v).2.2.1) (differentiable_conj_comp_conj dN) (differentiable_conj_comp_conj dD) dg (dQ.comp (by fun_prop))
    (fun s hs => by
      obtain ⟨h1, h2⟩ := hB (conj s) (by simpa using hs)
      refine ⟨(map_ne_zero _).2 h1, ?_⟩
      have := h2.map (starRingEnd ℂ) continuous_conj
      rw [map_div₀] at this
      convert this using 2 with v
      exact (map_inv₀ _ _).symm)
    (fun s hs => let ⟨_, a, _, _, h⟩ := hL s hs; ⟨a, h⟩) fun v h => (hS v h).2
  have G0 : G μ ≠ 0 := Function.ne_iff.2 ⟨2, G_ne hμ (by norm_num)⟩
  filter_upwards [hγ, ne dQ Q0, ne1 (differentiable_conj_comp_conj dΛ) (conj_comp_conj_ne_zero h0), ne1 (differentiable_conj_comp_conj (G_diff μ)) (conj_comp_conj_ne_zero G0),
    (eventually_all_finset S).2 fun v _ => ne (hv v).1 (hv v).2.2.2.1, (eventually_all_finset S).2 fun v _ => ne (hv v).2.1 (hv v).2.2.2.2.1,
    (eventually_all_finset S).2 fun v _ => ne1 (differentiable_conj_comp_conj (hv v).1) (conj_comp_conj_ne_zero (hv v).2.2.2.1),
    (eventually_all_finset S).2 fun v _ => ne1 (hv v).2.2.1 (hv v).2.2.2.2.2] with s e q0 l0 g0 b1 b2 b3 b4
  have b3' := Finset.prod_ne_zero_iff.2 b3
  have b4' := Finset.prod_ne_zero_iff.2 b4
  have e1 := k1 s (Finset.prod_ne_zero_iff.2 b1) (Finset.prod_ne_zero_iff.2 b2)
  have e2 := k2 (1 - s) b3' b4'
  have c : 1 - conj s = conj (1 - s) := by simp
  have w : (C : ℂ) ^ (1 / 2 - s) = conj ((C : ℂ) ^ (conj (1 - s) / 2)) / (C : ℂ) ^ (s / 2) := by
    rw [pow_conj hC, ← cpow_sub _ _ C0]
    congr 1
    simp [map_ofNat]
    ring
  simp only [map_mul, conj_R_conj_one_sub, sub_sub_cancel] at e2
  rw [e, fe s, c] at e1
  simp only [ratio, c, Finset.prod_div_distrib, Gq_eq_div_conj, w]
  have E1 := E0 (s / 2)
  generalize ∏ v ∈ S, conj (B v (conj (1 - s))) = pb' at *
  generalize ∏ v ∈ S, L' v (1 - s) = pl' at *
  generalize conj (Λ (conj (1 - s))) = Λs at *
  generalize conj (G μ (conj (1 - s))) = g' at *
  generalize conj ((C : ℂ) ^ (conj (1 - s) / 2)) = E' at *
  field_simp
  refine mul_left_cancel₀ (mul_ne_zero l0 q0) ?_
  linear_combination E' * pl' * e1 - γ s * (C : ℂ) ^ (s / 2) * (∏ v ∈ S, L v s) * e2

end LocalLanglandsTheory

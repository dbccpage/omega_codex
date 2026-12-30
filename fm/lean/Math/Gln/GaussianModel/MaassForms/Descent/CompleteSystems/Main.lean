import Gln.GaussianModel.MaassForms.Descent.CompleteSystems.Kernel

namespace Maass.Descent.Systems
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Sheaf Places MeasureTheory Filter Topology Finset

theorem eventually_ceil {a b : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) (x y z : ℝ → ℝ) (t : ℝ) (l : x 0 * a + y 0 * b < z 0)
    (hx : Continuous x := by fun_prop) (hy : Continuous y := by fun_prop) (hz : Continuous z := by fun_prop) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 0 ×ˢ atTop, x p.1 * ⌈a * p.2⌉₊ + y p.1 * ⌈b * p.2⌉₊ + t < z p.1 * p.2 := by
  have f : Tendsto Prod.fst (𝓝 (0 : ℝ) ×ˢ (atTop : Filter ℝ)) _ := tendsto_fst
  have s : Tendsto Prod.snd (𝓝 (0 : ℝ) ×ˢ (atTop : Filter ℝ)) _ := tendsto_snd
  have := ((((hx.tendsto 0).comp f).mul ((tendsto_nat_ceil_mul_div_atTop a0).comp s)).add
    (((hy.tendsto 0).comp f).mul ((tendsto_nat_ceil_mul_div_atTop b0).comp s))).add (s.const_div_atTop t)
  filter_upwards [this.eventually_lt ((hz.tendsto 0).comp f) (by simpa), s.eventually_gt_atTop 0] with p h pos
  simpa only [Function.comp, ← mul_div_assoc, ← add_div, div_lt_iff₀ pos] using h

variable {Ω k₀ R : Lin} [World Ω] [Tensor k₀] [Complete k₀] [IsRich k₀] [Tensor R] {c : SitedFieldEmbedding k₀ R} {φ : Frobenius R} {ρ : SitedFieldEmbedding R Ω}

theorem Over.of_realisation (r : IsRealisation c ρ) : Over (ρ.comp c).range ((⊤ : Class R).image ρ.toHom) where
  rich := SitedFieldEmbedding.rich_range _
  neutral := by rintro _ _ _ ⟨X, -, rfl⟩; exact r.neutral X
  le := by rintro _ _ _ ⟨X, -, rfl⟩; exact ⟨c X, trivial, rfl⟩
  bdl := by rintro _ _ _ ⟨X, -, rfl⟩; exact r.bdl X
  old := by rintro _ _ _ ⟨X, -, rfl⟩; exact r.old X
  copy := by rintro _ g ⟨X, -, rfl⟩; exact ⟨perm g X, trivial, ρ.map_perm g X⟩
  minimiser := by
    rintro _ Λ ⟨X, -, rfl⟩ p
    obtain ⟨K, e⟩ := r.minimiser X p
    exact ⟨ρ (c K), ⟨K, trivial, rfl⟩, by simpa [cost] using e⟩

variable [Sheaves Ω] [Places Ω] [Counting]

theorem counts (h : IsTame c φ ρ) {Y : Set (Ω.Sub Unit)} (fin : Y.Finite) (t : ∀ V ∈ Y, (⊤ : Class R).image ρ.toHom V) (ne : ⊤ ∉ Y) {M η : ℝ}
    (M0 : 0 < M) (η0 : 0 < η) : ∃ᶠ i : ℕ in atTop, ∃ X, ρ X ≠ ⊤ ∧ degree (ρ X) ≤ η * φ.q ^ i ∧ ∃ u > 0,
      ∀ {S g d d' E V}, Copies ∅ S g → (∀ j, On (g j '' S)ᶜ (ρ X)) → Disjoint d d' → E ∈ Y → V ∈ Y → On S E → On S V →
        #d + #d' ≤ M * φ.q ^ i → φ.q ^ i ≤ M * (#d * degree E) →
          HasMultiplicity η (ρ X ⊔ power g d E ⊔ power g d' V) (u * (#d * degree E + #d' * degree V)) := by
  have fin' : {V | ρ V ∈ Y}.Finite := fin.preimage ρ.toEmb.isometry.injective.injOn
  refine (Counting.base fin'.toFinset h (by simpa) M0 η0).mono fun i ⟨X, x, deg, u, u0, H⟩ =>
    ⟨X, fun e => x (ρ.toEmb.eq_iff.1 (by simpa using e)), deg, u, u0, fun {S g d d' E V} cop off dis mE mV oE oV hi lo => ?_⟩
  obtain ⟨E, -, rfl⟩ := t E mE; obtain ⟨V, -, rfl⟩ := t V mV
  have b (A : R.Sub Unit) : Bdl (ρ A) := by simpa [φ.pow_zero] using (h.realisation 0).bdl A
  let B j := perm (g j) (if j ∈ d then E else V)
  have o j : On (g j '' S) (B j) := On.image (by split <;> simp_all) _
  have left j (m : j ∈ d) : ρ (B j) = perm (g j) (ρ E) := by simp [B, m]
  have right j (m : j ∈ d') : ρ (B j) = perm (g j) (ρ V) := by simp [B, disjoint_right.1 dis m]
  have sum : ∑ j : ↥(d ∪ d'), degree (ρ (B j)) = #d * degree (ρ E) + #d' * degree (ρ V) := by
    rw [sum_coe_sort _ fun j => degree (ρ (B j)), sum_union dis]
    simp +contextual only [left, right, degree_perm (b _), sum_const, nsmul_eq_mul]
  have := H ↥(d ∪ d') (B ·) (fun j => ⟨_, _, by split <;> simpa, rfl⟩) (fun j => (On.indep_compl (o j) (ρ.on_iff.1 (off j))).symm)
    (fun j j' n => On.indep (o j) (o j') (cop.pairwise (Subtype.coe_ne_coe.2 n)))
    (by rwa [Fintype.card_coe, card_union_of_disjoint dis, Nat.cast_add]) (by grw [sum, ← degree_nonneg (b V)]; simpa)
  rwa [sum, univ_eq_attach, sup_attach _ B, Hom.map_sup, Hom.map_finsetSup, sup_union, sup_congr rfl left, sup_congr rfl right, ← sup_assoc] at this

instance : LargeSystems where
  out {Ω k₀ R} _ _ _ _ _ _ _ c φ ρ α _ J w ε tame ex rat w0 ε0 := by
    have h := Over.of_realisation (c := c) (ρ := ρ) (by convert tame.realisation 0; ext1; simp [φ.pow_zero])
    obtain ⟨E, tE, nE⟩ : ∃ E : Ω.Sub Unit, (⊤ : Class R).image ρ.toHom E ∧ ¬Neutral E := ex.elim fun E n => ⟨_, ⟨E, trivial, rfl⟩, n⟩
    have E1 : E ≠ ⊤ := fun e => nE (e ▸ Neutral.top)
    have d0 : 0 < degree E := div_pos (not_le.1 fun l => nE (neutral_iff_le.2 ⟨h.bdl tE, l⟩)) (corank_pos E1)
    choose I tI lim using rat
    have j a : IsIdeal (J a) := ⟨(lim a).1, (lim a).2⟩
    have pick a : ∃ L > 0, ∃ δ > 0, L * (ε * w) = (∫ v, J a v) + ε * w / 2 ∧ (1 + L) * δ < ε * w / 2 := by
      have := (j a).integral_nonneg
      obtain ⟨δ, p, l⟩ := exists_pos_mul_lt (a := ε * w / 2) (by positivity) (1 + ((∫ v, J a v) + ε * w / 2) / (ε * w))
      exact ⟨_, by positivity, δ, p, by field_simp, l⟩
    choose L L0 δ δ0 eL lδ using pick
    choose θ b V C D V' f tV kC kD tV' using fun a => h.exists_factor (tI a) (lim a) (δ0 a)
    obtain ⟨b₀, slopes⟩ := exists_h0_le (h.bdl tE) E1 (m := (1 - ε / 2) * degree E) (by nlinarith)
    obtain ⟨x, x0, ex⟩ : ∃ x ≥ 0, x * degree E = w := ⟨w / degree E, by positivity, by field_simp⟩
    have θ0 a := inv_nonneg.2 (f a).pos.le
    obtain ⟨M, Mx, Mw, Mθ⟩ := ((eventually_gt_atTop x).and ((eventually_ge_atTop w⁻¹).and
      (eventually_all.2 fun a => eventually_gt_atTop (x + (θ a)⁻¹)))).exists
    have M0 := x0.trans_lt Mx
    have e₀ := eventually_ceil x0 le_rfl (fun _ => 1) (fun _ => 0) (fun _ => M) 0 (by simpa)
    have e₁ a := eventually_ceil x0 (θ0 a) (fun _ => 1) (fun _ => 1) (fun _ => M) 0 (by simpa using Mθ a)
    have e₂ a := eventually_ceil x0 (θ0 a) (fun γ => 4 * γ ^ 2 * degree E)
      (fun γ => degree (V a) - degree (V' a) + γ ^ 2 * (degree (V a) + 3 * degree (V' a)))
      (fun γ => L a * (ε * w - δ a - 2 * γ ^ 2 * ∫ v, J a v)) (L a * b a)
      (by linarith [(inv_mul_le_iff₀ (f a).pos).2 (f a).degree_le, eL a, lδ a])
    have e₃ := eventually_ceil x0 le_rfl (fun _ => (1 - ε / 2) * degree E) (fun _ => 0) (fun _ => w) 0 (by nlinarith)
    have e₄ := eventually_ceil x0 le_rfl (fun _ => ε / 2 * degree E) (fun _ => 0) (fun γ => ε * w - γ ^ 2) b₀ (by nlinarith)
    have e₅ : ∀ᶠ γ : ℝ in 𝓝 0, 1 + γ < (1 + ε) * (1 - 3 * γ) := ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa)
    have e₆ a : ∀ᶠ γ : ℝ in 𝓝 0, L a * (ε * w) < ((∫ v, J a v) + ε * w) * (1 - 3 * γ) :=
      ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by linarith [eL a, mul_pos ε0 w0])
    obtain ⟨γ, γ0, large, l₅, l₆⟩ :=
      (((eventually_all.2 e₁).and ((eventually_all.2 e₂).and (e₃.and (e₄.and e₀)))).curry.and (e₅.and (eventually_all.2 e₆))).exists_gt
    obtain ⟨i, ⟨X, X1, dX, u, u0, mult⟩, l₁, l₂, l₃, l₄, l₀⟩ := ((counts tame (Y := insert E (.range V ∪ .range V')) (Set.toFinite _)
      (by rintro _ (rfl | ⟨a, rfl⟩ | ⟨a, rfl⟩); exacts [tE, tV a, tV' a])
      (by rintro (e | ⟨a, e⟩ | ⟨a, e⟩); exacts [E1 e.symm, (f a).ne_top e, by simpa [← (f a).rk_eq, e] using corank_pos (f a).ne_top])
      M0 (pow_pos γ0 2)).and_eventually ((tendsto_pow_atTop_atTop_of_one_lt φ.one_lt).eventually large)).exists
    use i
    have r0 := pow_pos (one_pos.trans φ.one_lt) i
    generalize φ.q ^ i = r at *
    clear e₀ e₁ e₂ e₃ e₄ e₅ e₆ large
    dsimp only at l₀ l₁ l₂ l₃ l₄
    have big : r * w ≤ ⌈x * r⌉₊ * degree E := by grw [← Nat.le_ceil, ← ex]; linarith
    generalize ⌈x * r⌉₊ = n at *
    have n0 := (mul_pos r0 w0).trans_le big
    have lo : r ≤ M * (#(range n) * degree E) := by grw [card_range, ← big, ← Mw]; field_simp; rfl
    have hi : n ≤ M * r := by linarith
    obtain ⟨S, cS, oE, o⟩ := Site.exists_large ((eventually_on E).and (eventually_all.2 fun a =>
      (eventually_on (V a)).and ((eventually_on (C a)).and ((eventually_on (D a)).and (eventually_on (V' a))))))
    obtain ⟨U, cU, oX⟩ := exists_on (ρ X)
    obtain ⟨g, cop, dis⟩ := exists_copies ℕ Set.countable_empty cS cU (by simp)
    have off j : On (g j '' S)ᶜ (ρ X) := On.compl oX (dis j).symm
    have tA : (⊤ : Class R).image ρ.toHom (ρ X ⊔ power g (range n) E) :=
      Class.sup _ ⟨X, trivial, rfl⟩ (Class.finsetSup _ fun _ _ => h.copy _ tE)
    have ind : Indep (ρ X) (power g (range n) E) := ⟨U, oX, on_power oE fun j _ => (dis j).subset_compl_left⟩
    have A0 := corank_sup ind ▸ mul_pos (corank_pos X1) (corank_power (d := range n) cop oE ▸ pow_pos (corank_pos E1) _)
    have A1 : ρ X ⊔ power g (range n) E ≠ ⊤ := fun e => by simp [e] at A0
    obtain ⟨_, ⟨N, -, rfl⟩, complete, kernel⟩ := h.exists_complete (m := u * (n * degree E)) tA A1
      (by simpa [power] using mult (d' := ∅) cop off (by simp) (.inl rfl) (.inl rfl) oE oE (by simpa) lo) (by positivity) γ0 (mul_pos r0 w0) ε0 l₅.le
      ((slopes cop oE (h.bdl ⟨X, trivial, rfl⟩) X1 ind (by rw [card_range]; linarith)).trans
        (mul_le_mul_of_nonneg_right (by rw [card_range]; linarith) A0.le))
    have ⟨A, _, eA⟩ := tA
    refine ⟨N, A, eA ▸ complete, fun a => ?_⟩
    have m {W} (w : W ∈ Set.range V ∪ .range V') (o : On S W) := mult (d' := Ico n (n + ⌈(θ a)⁻¹ * r⌉₊)) cop off
      (by simp +contextual [Finset.disjoint_right]) (.inl rfl) (.inr w) oE o (by simpa using (l₁ a).le) lo
    obtain ⟨_, ⟨K, -, rfl⟩, lt⟩ := h.exists_kernel (U := U ∪ ⋃ j < n, g j '' S) (H := L a * (ε * w) * r) (j a) (f a) tA A1 ⟨tV a, kC a, kD a⟩ cop
      (fun j m => Disjoint.subset_compl_left (by simpa using ⟨dis j, fun k l => cop.pairwise (by grind)⟩))
      (Class.sup _ (On.inl oX) (On.inr (on_power oE fun j m => Set.subset_iUnion₂_of_subset j (mem_range.1 m) le_rfl))) (o a)
      (m (.inl ⟨a, rfl⟩) (o a).1) (m (.inr ⟨a, rfl⟩) (o a).2.2.2) (degree_nonneg (h.bdl (tV' a))) u0 (by rwa [card_range]) (L0 a).le r0.le
      (by simpa [mul_comm] using (inv_mul_le_iff₀ (f a).pos).1 (Nat.le_ceil ((θ a)⁻¹ * r))) (by simp; linarith [l₂ a])
    have J0 := (j a).integral_nonneg; have := L0 a
    have k := kernel _ _ ((j a).mul r0.le) ⟨K, trivial, rfl⟩ ?_ ?_
    · exact ⟨K ⊓ N, by simpa [eA] using k⟩
    · have : 0 < 1 - 3 * γ := pos_of_mul_pos_right (lt_trans (by positivity) l₅) (by positivity)
      grw [← van_nonneg ((j a).mul r0.le), l₆ a, mul_zero, add_zero] at lt
      grw [lt, integral_const_mul, ← big]; field_simp; rfl
    · refine le_of_mul_le_mul_left ?_ (mul_pos u0 this)
      linarith [rk_le_one ((ρ.comp c) K)]

end Maass.Descent.Systems

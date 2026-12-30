import Mathlib
import Gln.ZilberPink.Modular.Reduction.Statement

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModular.Z.UltrafilterGermLemmas

open Filter Polynomial Set Topology

noncomputable section

theorem germ_rep {β : Type} (g : Star β) : ∃ f : ℕ → β, (f : Star β) = g :=
  Filter.Germ.inductionOn g fun f => ⟨f, rfl⟩

theorem germ_eq_zero_iff {β : Type} [Zero β] (f : ℕ → β) :
    (f : Star β) = 0 ↔ ∀ᶠ m in hyp, f m = 0 := by
  show (f : Star β) = ((0 : ℕ → β) : Star β) ↔ _
  exact Filter.Germ.coe_eq

theorem starHom_coe {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (g : ℕ → A) :
    starHom f (g : Star A) = ((fun m => f (g m) : ℕ → B) : Star B) := rfl

theorem R2a_holds : ZilberPinkModular.Z.R2a := ZilberPinkModular.Z.r2a_holds

theorem R2b_holds : ZilberPinkModular.Z.R2b := by
  intro C _ _
  refine IsAlgClosed.of_exists_root _ fun p hmon hirr => ?_
  have hd0 : 0 < p.natDegree :=
    Polynomial.natDegree_pos_iff_degree_pos.2 (Polynomial.degree_pos_of_irreducible hirr)
  choose rep hrep using fun g : Star C => germ_rep g
  let q : ℕ → C[X] := fun m =>
    X ^ p.natDegree + ∑ i : Fin p.natDegree, Polynomial.C (rep (p.coeff i) m) * X ^ (i : ℕ)
  have hqdeg : ∀ m, (q m).degree ≠ 0 := by
    intro m
    have h1 : (q m).degree = (p.natDegree : WithBot ℕ) := by
      simp only [q]
      rw [Polynomial.degree_add_eq_left_of_degree_lt
        (by rw [Polynomial.degree_X_pow]; exact Polynomial.degree_sum_fin_lt _),
        Polynomial.degree_X_pow]
    rw [h1]
    exact_mod_cast hd0.ne'
  choose r hr using fun m => IsAlgClosed.exists_root (q m) (hqdeg m)
  have hfun : (r ^ p.natDegree + ∑ i : Fin p.natDegree, rep (p.coeff i) * r ^ (i : ℕ) : ℕ → C) = 0 := by
    funext m
    have := hr m
    simp only [Polynomial.IsRoot, q, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C] at this
    simpa [Finset.sum_apply] using this
  have hg := congrArg (Filter.Germ.coeRingHom hyp) hfun
  simp only [map_add, map_pow, map_sum, map_mul, map_zero, Filter.Germ.coe_coeRingHom] at hg
  simp only [hrep] at hg
  refine ⟨(r : Star C), ?_⟩
  conv_lhs => rw [hmon.as_sum]
  rw [Finset.sum_range]
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
  exact hg

theorem R2c_holds : ZilberPinkModular.Z.R2c := by
  intro C F _ _ _ D hD f hf
  obtain ⟨g, rfl⟩ := germ_rep f
  classical
  have hev : ∀ᶠ m in hyp, D (g m) = 0 := by
    have : ((D ∘ g : ℕ → F) : Star F) = 0 := by rw [← Filter.Germ.map_coe]; exact hf
    exact (germ_eq_zero_iff _).1 this
  refine ⟨((fun m => if h : D (g m) = 0 then Classical.choose (hD _ h) else 0 : ℕ → C) : Star C), ?_⟩
  rw [starHom_coe]
  refine Filter.Germ.coe_eq.2 ?_
  filter_upwards [hev] with m hm
  simp only [dif_pos hm]
  exact Classical.choose_spec (hD _ hm)

theorem R2d_holds : ZilberPinkModular.Z.R2d := by
  intro C F _ _ _ D
  letI : Algebra (Star C) (Star F) := (starHom (algebraMap C F)).toAlgebra
  refine ⟨{ toFun := Filter.Germ.map D
            map_add' := fun u v => Filter.Germ.inductionOn₂ u v fun u v =>
              congrArg Filter.Germ.ofFun (funext fun m => D.map_add (u m) (v m))
            map_smul' := fun c u => Filter.Germ.inductionOn₂ c u fun c u =>
              congrArg Filter.Germ.ofFun (funext fun m => by
                show D (algebraMap C F (c m) * u m) = c m • D (u m)
                rw [Algebra.smul_def, D.leibniz, D.map_algebraMap, smul_zero, add_zero, smul_eq_mul])
            map_one_eq_zero' := congrArg Filter.Germ.ofFun (funext fun _ => D.map_one_eq_zero)
            leibniz' := fun a b => Filter.Germ.inductionOn₂ a b fun a b =>
              congrArg Filter.Germ.ofFun (funext fun m => by
                show D (a m * b m) = a m * D (b m) + b m * D (a m)
                rw [D.leibniz, smul_eq_mul, smul_eq_mul]) }, fun f => rfl⟩

theorem sum_monomial_eq_zero_iff {R σ : Type} [CommSemiring R] (S : Finset (σ →₀ ℕ))
    (a : (σ →₀ ℕ) → R) :
    (∑ s ∈ S, MvPolynomial.monomial s (a s)) = 0 ↔ ∀ s ∈ S, a s = 0 := by
  classical
  constructor
  · intro h s hs
    have := congrArg (fun p : MvPolynomial _ _ => p.coeff s) h
    simpa [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, hs] using this
  · intro h
    exact Finset.sum_eq_zero fun s hs => by rw [h s hs, map_zero]

theorem germ_eval₂ {C F σ : Type} [Field C] [Field F] [Algebra C F] (S : Finset (σ →₀ ℕ))
    (c : (σ →₀ ℕ) → ℕ → C) (y : ℕ → σ → F) :
    MvPolynomial.eval₂ (starHom (algebraMap C F)) (fun i => (Filter.Germ.ofFun (fun m => y m i) : Star F))
      (∑ s ∈ S, MvPolynomial.monomial s (Filter.Germ.ofFun (c s) : Star C)) =
    Filter.Germ.ofFun (fun m =>
      MvPolynomial.eval₂ (algebraMap C F) (y m) (∑ s ∈ S, MvPolynomial.monomial s (c s m))) := by
  have hfun : (fun m => MvPolynomial.eval₂ (algebraMap C F) (y m)
      (∑ s ∈ S, MvPolynomial.monomial s (c s m))) =
      ∑ s ∈ S, (fun m => algebraMap C F (c s m)) * s.prod (fun n e => (fun m => y m n) ^ e) := by
    funext m
    simp [MvPolynomial.eval₂_sum, MvPolynomial.eval₂_monomial, Finset.sum_apply, Finsupp.prod,
      Finset.prod_apply]
  rw [hfun]
  show _ = Filter.Germ.coeRingHom hyp _
  simp only [map_sum, map_mul, map_finsuppProd, map_pow, Filter.Germ.coe_coeRingHom,
    MvPolynomial.eval₂_sum, MvPolynomial.eval₂_monomial, starHom_coe]

theorem R2e_holds : ZilberPinkModular.Z.R2e := by
  intro C F _ _ _ σ _ S c y
  constructor
  · rw [Ne, sum_monomial_eq_zero_iff]
    simp only [germ_eq_zero_iff]
    rw [← Filter.eventually_all_finset, ← (Filter.hyperfilter ℕ).eventually_not]
    simp only [Ne, sum_monomial_eq_zero_iff]
  · rw [germ_eval₂, germ_eq_zero_iff]

theorem R2f_holds : ZilberPinkModular.Z.R2f := by
  intro β _ f
  by_contra h
  have h1 := not_exists.1 h
  have h2 : ∀ b : β, ∀ᶠ m in hyp, f m ≠ b := fun b => (Filter.hyperfilter ℕ).eventually_not.2 (h1 b)
  have h3 : ∀ᶠ m in hyp, ∀ b : β, f m ≠ b := Filter.eventually_all.2 h2
  obtain ⟨m, hm⟩ := h3.exists
  exact hm (f m) rfl

theorem mem_analyticOnUnitIntervalAlgebra {f : OpenUnitInterval → ℂ} :
    f ∈ AnalyticOnUnitIntervalAlgebra ↔ ∃ F : ℝ → ℂ, AnalyticOnNhd ℝ F (Ioo 0 1) ∧ ∀ t : OpenUnitInterval, f t = F t := Iff.rfl

def half : OpenUnitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

theorem An_ne_zero_iff_exists_apply_ne_zero (f : AnalyticOnUnitIntervalAlgebra) : f ≠ 0 ↔ ∃ t : OpenUnitInterval, (f : OpenUnitInterval → ℂ) t ≠ 0 := by
  constructor
  · intro h
    by_contra h'
    push Not at h'
    exact h (Subtype.ext (funext h'))
  · rintro ⟨t, ht⟩ rfl
    exact ht rfl

theorem iso_zero {F : ℝ → ℂ} (hF : AnalyticOnNhd ℝ F (Ioo 0 1)) (h : ∃ t ∈ Ioo (0 : ℝ) 1, F t ≠ 0)
    {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) : ∀ᶠ z in 𝓝[≠] p, F z ≠ 0 := by
  rcases (hF p hp).eventually_eq_zero_or_eventually_ne_zero with h0 | h0
  · exfalso
    obtain ⟨t, ht, hFt⟩ := h
    exact hFt (hF.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ioo hp h0 ht)
  · exact h0

theorem exists_ne_of_ne {f : AnalyticOnUnitIntervalAlgebra} (hf : f ≠ 0) {F : ℝ → ℂ} (hfF : ∀ t : OpenUnitInterval, (f : OpenUnitInterval → ℂ) t = F t) :
    ∃ t ∈ Ioo (0 : ℝ) 1, F t ≠ 0 := by
  obtain ⟨t, ht⟩ := (An_ne_zero_iff_exists_apply_ne_zero f).1 hf
  exact ⟨t, t.2, by rwa [← hfF]⟩

theorem R3a_holds : ZilberPinkModular.Z.R3a := by
  letI : Nontrivial AnalyticOnUnitIntervalAlgebra := ⟨⟨0, 1, fun h => by
      have := congrArg (fun f : AnalyticOnUnitIntervalAlgebra => (f : OpenUnitInterval → ℂ) half) h
      simp at this⟩⟩
  letI : NoZeroDivisors AnalyticOnUnitIntervalAlgebra := ⟨fun {f g} hfg => by
      by_contra hne
      push Not at hne
      obtain ⟨F, hF, hfF⟩ := mem_analyticOnUnitIntervalAlgebra.1 f.2
      obtain ⟨G, hG, hgG⟩ := mem_analyticOnUnitIntervalAlgebra.1 g.2
      have e1 := iso_zero hF (exists_ne_of_ne hne.1 hfF) half.2
      have e2 := iso_zero hG (exists_ne_of_ne hne.2 hgG) half.2
      have e3 : ∀ᶠ z in 𝓝[≠] (half : ℝ), z ∈ Ioo (0 : ℝ) 1 :=
        nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds half.2)
      obtain ⟨z, hz1, hz2, hz3⟩ := (e1.and (e2.and e3)).exists
      have := congrArg (fun h : AnalyticOnUnitIntervalAlgebra => (h : OpenUnitInterval → ℂ) ⟨z, hz3⟩) hfg
      simp only [Subalgebra.coe_mul, Pi.mul_apply, hfF, hgG, ZeroMemClass.coe_zero, Pi.zero_apply,
        mul_eq_zero] at this
      rcases this with h | h
      exacts [hz1 h, hz2 h]⟩
  exact NoZeroDivisors.to_isDomain _

theorem R3b_holds : ZilberPinkModular.Z.R3b := by
  intro f hf hne
  obtain ⟨F, hF, hfF⟩ := mem_analyticOnUnitIntervalAlgebra.1 hf
  have hF' : ∃ t ∈ Ioo (0 : ℝ) 1, F t ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (funext fun t => by rw [hfF]; exact h t t.2)
  let Z : Set ℝ := {x | x ∈ Ioo (0 : ℝ) 1 ∧ F x = 0}
  have hZ : DiscreteTopology Z := by
    rw [discreteTopology_subtype_iff]
    intro x hx
    rw [Filter.inf_principal_eq_bot]
    exact (iso_zero hF hF' hx.1).mono fun z hz hzZ => hz hzZ.2
  have hZc : Z.Countable := Set.countable_coe_iff.1 (TopologicalSpace.separableSpace_iff_countable.1 inferInstance)
  refine (hZc.preimage Subtype.val_injective).mono ?_
  intro t ht
  exact ⟨t.2, by rw [← hfF]; exact ht⟩

theorem R3d_holds : ZilberPinkModular.Z.R3d := by
  haveI : IsDomain AnalyticOnUnitIntervalAlgebra := R3a_holds
  rintro f ⟨s, t, hst⟩ ⟨p, hp0, hpf⟩
  have hsplit := IsAlgClosed.splits p
  rw [hsplit.eq_prod_roots] at hpf
  simp only [map_mul, Polynomial.aeval_C, map_multiset_prod, Multiset.map_map, Function.comp_def,
    map_sub, Polynomial.aeval_X] at hpf
  rcases mul_eq_zero.1 hpf with h | h
  · exact hp0 (Polynomial.leadingCoeff_eq_zero.1 ((map_eq_zero_iff _ (algebraMap ℂ AnalyticOnUnitIntervalAlgebra).injective).1 h))
  · obtain ⟨a, -, ha⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 h)
    have hfa : f = algebraMap ℂ AnalyticOnUnitIntervalAlgebra a := sub_eq_zero.1 ha
    apply hst
    rw [hfa]
    simp

section Frac

variable {R A K : Type} [CommRing R] [CommRing A] [IsDomain A] [Algebra R A] [Field K]
  [Algebra A K] [IsFractionRing A K] [Algebra R K] [IsScalarTower R A K]

def fracVal (K : Type) [Field K] [Algebra A K] (d : Derivation R A A) (a b : A) : K :=
  (algebraMap A K (d a) * algebraMap A K b - algebraMap A K a * algebraMap A K (d b)) /
    algebraMap A K b ^ 2

omit [Algebra R K] [IsScalarTower R A K] in
theorem ne_zero_map {b : A} (hb : b ≠ 0) : algebraMap A K b ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective A K)).2 hb

omit [Algebra R K] [IsScalarTower R A K] in
theorem fracVal_eq (d : Derivation R A A) {u : K} {a b a' b' : A} (hb : b ≠ 0) (hb' : b' ≠ 0)
    (h : u * algebraMap A K b = algebraMap A K a) (h' : u * algebraMap A K b' = algebraMap A K a') :
    fracVal K d a b = fracVal K d a' b' := by
  have hB := ne_zero_map (K := K) hb
  have hB' := ne_zero_map (K := K) hb'
  have hab : a * b' = a' * b := IsFractionRing.injective A K (by
    rw [map_mul, map_mul, ← h, ← h']; ring)
  have hd := congrArg (algebraMap A K) (congrArg d hab)
  simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul] at hd
  unfold fracVal
  rw [div_eq_div_iff (pow_ne_zero 2 hB) (pow_ne_zero 2 hB')]
  rw [← h, ← h'] at hd ⊢
  linear_combination (algebraMap A K b * algebraMap A K b') * hd

def fractionFieldDerivation (K : Type) [Field K] [Algebra A K] [IsFractionRing A K] (d : Derivation R A A) (u : K) : K :=
  fracVal K d (IsLocalization.surj (nonZeroDivisors A) u).choose.1
    ((IsLocalization.surj (nonZeroDivisors A) u).choose.2 : A)

omit [Algebra R K] [IsScalarTower R A K] in
theorem fractionFieldDerivation_eq_fracVal (d : Derivation R A A) {u : K} {a b : A} (hb : b ≠ 0)
    (h : u * algebraMap A K b = algebraMap A K a) : fractionFieldDerivation K d u = fracVal K d a b :=
  fracVal_eq d (nonZeroDivisors.ne_zero (IsLocalization.surj (nonZeroDivisors A) u).choose.2.2) hb
    (IsLocalization.surj (nonZeroDivisors A) u).choose_spec h

theorem exists_frac_derivation (d : Derivation R A A) :
    ∃ D : Derivation R K K, (∀ a : A, D (algebraMap A K a) = algebraMap A K (d a)) ∧
      ∀ (u : K) (a b : A), b ≠ 0 → u * algebraMap A K b = algebraMap A K a → D u = fracVal K d a b := by
  refine ⟨{ toFun := fractionFieldDerivation K d
            map_add' := ?_
            map_smul' := ?_
            map_one_eq_zero' := ?_
            leibniz' := ?_ }, ?_, fun u a b hb h => fractionFieldDerivation_eq_fracVal d hb h⟩
  · intro u v
    obtain ⟨⟨a, b⟩, hu⟩ := IsLocalization.surj (nonZeroDivisors A) u
    obtain ⟨⟨a', b'⟩, hv⟩ := IsLocalization.surj (nonZeroDivisors A) v
    have hb := nonZeroDivisors.ne_zero b.2
    have hb' := nonZeroDivisors.ne_zero b'.2
    have hB := ne_zero_map (K := K) hb
    have hB' := ne_zero_map (K := K) hb'
    have huv : (u + v) * algebraMap A K ((b : A) * b') = algebraMap A K (a * b' + a' * b) := by
      simp only [map_mul, map_add]; rw [← hu, ← hv]; ring
    show fractionFieldDerivation K d (u + v) = fractionFieldDerivation K d u + fractionFieldDerivation K d v
    rw [fractionFieldDerivation_eq_fracVal d (mul_ne_zero hb hb') huv, fractionFieldDerivation_eq_fracVal d hb hu, fractionFieldDerivation_eq_fracVal d hb' hv]
    unfold fracVal
    simp only [Derivation.leibniz, map_add, smul_eq_mul, map_mul]
    field_simp
    ring
  · intro r u
    obtain ⟨⟨a, b⟩, hu⟩ := IsLocalization.surj (nonZeroDivisors A) u
    have hb := nonZeroDivisors.ne_zero b.2
    have hB := ne_zero_map (K := K) hb
    have hru : (r • u) * algebraMap A K (b : A) = algebraMap A K (algebraMap R A r * a) := by
      rw [Algebra.smul_def, IsScalarTower.algebraMap_apply R A K, map_mul, ← hu]; ring
    show fractionFieldDerivation K d (r • u) = (RingHom.id R r) • fractionFieldDerivation K d u
    rw [fractionFieldDerivation_eq_fracVal d hb hru, fractionFieldDerivation_eq_fracVal d hb hu, RingHom.id_apply, Algebra.smul_def,
      IsScalarTower.algebraMap_apply R A K]
    have hdr : d (algebraMap R A r * a) = algebraMap R A r * d a := by
      rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul]
    unfold fracVal
    rw [hdr]
    simp only [map_mul]
    field_simp
  · show fractionFieldDerivation K d 1 = 0
    rw [fractionFieldDerivation_eq_fracVal d one_ne_zero (by simp : (1 : K) * algebraMap A K 1 = algebraMap A K 1)]
    simp [fracVal]
  · intro u v
    obtain ⟨⟨a, b⟩, hu⟩ := IsLocalization.surj (nonZeroDivisors A) u
    obtain ⟨⟨a', b'⟩, hv⟩ := IsLocalization.surj (nonZeroDivisors A) v
    have hb := nonZeroDivisors.ne_zero b.2
    have hb' := nonZeroDivisors.ne_zero b'.2
    have hB := ne_zero_map (K := K) hb
    have hB' := ne_zero_map (K := K) hb'
    have huv : (u * v) * algebraMap A K ((b : A) * b') = algebraMap A K (a * a') := by
      rw [map_mul, map_mul, ← hu, ← hv]; ring
    show fractionFieldDerivation K d (u * v) = u • fractionFieldDerivation K d v + v • fractionFieldDerivation K d u
    rw [fractionFieldDerivation_eq_fracVal d (mul_ne_zero hb hb') huv, fractionFieldDerivation_eq_fracVal d hb hu, fractionFieldDerivation_eq_fracVal d hb' hv,
      smul_eq_mul, smul_eq_mul, eq_div_of_mul_eq hB hu, eq_div_of_mul_eq hB' hv]
    unfold fracVal
    simp only [Derivation.leibniz, map_add, smul_eq_mul, map_mul]
    field_simp
    ring
  · intro a
    show fractionFieldDerivation K d _ = _
    rw [fractionFieldDerivation_eq_fracVal d one_ne_zero (by simp : algebraMap A K a * algebraMap A K 1 = algebraMap A K a)]
    simp [fracVal]

end Frac

theorem extendByZeroToReal_eventuallyEq {f : OpenUnitInterval → ℂ} {F : ℝ → ℂ} (hfF : ∀ t : OpenUnitInterval, f t = F t) (t : OpenUnitInterval) :
    extendByZeroToReal f =ᶠ[𝓝 (t : ℝ)] F := by
  filter_upwards [isOpen_Ioo.mem_nhds t.2] with x hx
  simp only [extendByZeroToReal, dif_pos hx]
  exact hfF ⟨x, hx⟩

theorem dt_eq_deriv {f : OpenUnitInterval → ℂ} {F : ℝ → ℂ} (hfF : ∀ t : OpenUnitInterval, f t = F t) (t : OpenUnitInterval) :
    dt f t = deriv F t := (extendByZeroToReal_eventuallyEq hfF t).deriv_eq

theorem dt_mem_analyticOnUnitIntervalAlgebra {f : OpenUnitInterval → ℂ} (hf : f ∈ AnalyticOnUnitIntervalAlgebra) : dt f ∈ AnalyticOnUnitIntervalAlgebra := by
  obtain ⟨F, hF, hfF⟩ := mem_analyticOnUnitIntervalAlgebra.1 hf
  exact mem_analyticOnUnitIntervalAlgebra.2 ⟨deriv F, hF.deriv, dt_eq_deriv hfF⟩

def dA : Derivation ℂ AnalyticOnUnitIntervalAlgebra AnalyticOnUnitIntervalAlgebra where
  toFun f := ⟨dt f, dt_mem_analyticOnUnitIntervalAlgebra f.2⟩
  map_add' f g := by
    obtain ⟨F, hF, hfF⟩ := mem_analyticOnUnitIntervalAlgebra.1 f.2
    obtain ⟨G, hG, hgG⟩ := mem_analyticOnUnitIntervalAlgebra.1 g.2
    have hfg : ∀ t : OpenUnitInterval, ((f + g : AnalyticOnUnitIntervalAlgebra) : OpenUnitInterval → ℂ) t = (F + G) t := fun t => by simp [hfF, hgG]
    apply Subtype.ext
    funext t
    show dt ((f + g : AnalyticOnUnitIntervalAlgebra) : OpenUnitInterval → ℂ) t = dt f t + dt g t
    rw [dt_eq_deriv hfg, dt_eq_deriv hfF, dt_eq_deriv hgG,
      deriv_add (hF t t.2).differentiableAt (hG t t.2).differentiableAt]
  map_smul' c f := by
    obtain ⟨F, hF, hfF⟩ := mem_analyticOnUnitIntervalAlgebra.1 f.2
    have hcf : ∀ t : OpenUnitInterval, ((c • f : AnalyticOnUnitIntervalAlgebra) : OpenUnitInterval → ℂ) t = (fun x => c * F x) t := fun t => by
      simp [hfF]
    apply Subtype.ext
    funext t
    show dt ((c • f : AnalyticOnUnitIntervalAlgebra) : OpenUnitInterval → ℂ) t = c * dt f t
    rw [dt_eq_deriv (F := fun x => c * F x) hcf, dt_eq_deriv hfF, deriv_const_mul c (hF t t.2).differentiableAt]
  map_one_eq_zero' := by
    have h1 : ∀ t : OpenUnitInterval, ((1 : AnalyticOnUnitIntervalAlgebra) : OpenUnitInterval → ℂ) t = (fun _ : ℝ => (1 : ℂ)) t := fun t => rfl
    apply Subtype.ext
    funext t
    show dt ((1 : AnalyticOnUnitIntervalAlgebra) : OpenUnitInterval → ℂ) t = 0
    rw [dt_eq_deriv (F := fun _ : ℝ => (1 : ℂ)) h1, deriv_const]
  leibniz' f g := by
    obtain ⟨F, hF, hfF⟩ := mem_analyticOnUnitIntervalAlgebra.1 f.2
    obtain ⟨G, hG, hgG⟩ := mem_analyticOnUnitIntervalAlgebra.1 g.2
    have hfg : ∀ t : OpenUnitInterval, ((f * g : AnalyticOnUnitIntervalAlgebra) : OpenUnitInterval → ℂ) t = (F * G) t := fun t => by simp [hfF, hgG]
    apply Subtype.ext
    funext t
    show dt ((f * g : AnalyticOnUnitIntervalAlgebra) : OpenUnitInterval → ℂ) t = (f : OpenUnitInterval → ℂ) t * dt g t + (g : OpenUnitInterval → ℂ) t * dt f t
    rw [dt_eq_deriv hfg, dt_eq_deriv hfF, dt_eq_deriv hgG,
      deriv_mul (hF t t.2).differentiableAt (hG t t.2).differentiableAt, hfF, hgG]
    ring

theorem coe_dA_eq_dt (f : AnalyticOnUnitIntervalAlgebra) : ((dA f : AnalyticOnUnitIntervalAlgebra) : OpenUnitInterval → ℂ) = dt f := rfl

theorem ratio_const {F G : ℝ → ℂ} (hF : AnalyticOnNhd ℝ F (Ioo 0 1))
    (hG : AnalyticOnNhd ℝ G (Ioo 0 1)) (hG0 : ∃ t ∈ Ioo (0 : ℝ) 1, G t ≠ 0)
    (hW : ∀ t ∈ Ioo (0 : ℝ) 1, deriv F t * G t = F t * deriv G t) :
    ∃ c : ℂ, ∀ t ∈ Ioo (0 : ℝ) 1, F t = c * G t := by
  obtain ⟨t0, ht0, hGt0⟩ := hG0
  have hev : ∀ᶠ t in 𝓝 t0, t ∈ Ioo (0 : ℝ) 1 ∧ G t ≠ 0 :=
    (show ∀ᶠ t in 𝓝 t0, t ∈ Ioo (0 : ℝ) 1 from isOpen_Ioo.mem_nhds ht0).and ((hG t0 ht0).continuousAt.eventually_ne hGt0)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have heq : EqOn (F / G) (fun _ => F t0 / G t0) (Metric.ball t0 ε) := by
    apply IsOpen.eqOn_of_deriv_eq Metric.isOpen_ball (convex_ball t0 ε).isPreconnected
    · intro t ht
      exact ((hF t (hball t ht).1).differentiableAt.div (hG t (hball t ht).1).differentiableAt
        (hball t ht).2).differentiableWithinAt
    · exact differentiableOn_const _
    · intro t ht
      obtain ⟨h1, h2⟩ := hball t ht
      have hd := ((hF t h1).differentiableAt.hasDerivAt).div ((hG t h1).differentiableAt.hasDerivAt) h2
      rw [hd.deriv, deriv_const, hW t h1, sub_self, zero_div]
    · exact Metric.mem_ball_self hε
    · rfl
  have hH : AnalyticOnNhd ℝ (fun t => F t - F t0 / G t0 * G t) (Ioo 0 1) :=
    hF.sub (analyticOnNhd_const.mul hG)
  have hz : (fun t => F t - F t0 / G t0 * G t) =ᶠ[𝓝 t0] 0 := by
    filter_upwards [Metric.ball_mem_nhds t0 hε] with t ht
    have h1 := heq ht
    have h2 := (hball t ht).2
    simp only [Pi.div_apply] at h1
    rw [div_eq_iff h2] at h1
    simp [← h1]
  refine ⟨F t0 / G t0, fun t ht => ?_⟩
  have := hH.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ioo ht0 hz ht
  simpa [sub_eq_zero] using this

theorem R3c_holds : ZilberPinkModular.Z.R3c := by
  intro inst
  obtain ⟨D, hD1, hD2⟩ := exists_frac_derivation (R := ℂ) (A := AnalyticOnUnitIntervalAlgebra) (K := FractionRing AnalyticOnUnitIntervalAlgebra) dA
  refine ⟨D, fun f => ⟨dA f, rfl, hD1 f⟩, ?_⟩
  intro u hu
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors AnalyticOnUnitIntervalAlgebra) u
  have hb : (b : AnalyticOnUnitIntervalAlgebra) ≠ 0 := nonZeroDivisors.ne_zero b.2
  have hB := ne_zero_map (K := FractionRing AnalyticOnUnitIntervalAlgebra) hb
  rw [hD2 u a b hb hab] at hu
  have hw : dA a * (b : AnalyticOnUnitIntervalAlgebra) = a * dA b := by
    unfold fracVal at hu
    rw [div_eq_zero_iff, sub_eq_zero] at hu
    rcases hu with hu | hu
    · exact IsFractionRing.injective AnalyticOnUnitIntervalAlgebra (FractionRing AnalyticOnUnitIntervalAlgebra) (by rw [map_mul, map_mul]; exact hu)
    · exact absurd ((pow_eq_zero_iff two_ne_zero).1 hu) hB
  obtain ⟨A', hA', haA⟩ := mem_analyticOnUnitIntervalAlgebra.1 a.2
  obtain ⟨B', hB', hbB⟩ := mem_analyticOnUnitIntervalAlgebra.1 (b : AnalyticOnUnitIntervalAlgebra).2
  have hW : ∀ t ∈ Ioo (0 : ℝ) 1, deriv A' t * B' t = A' t * deriv B' t := by
    intro t ht
    have := congrArg (fun g : AnalyticOnUnitIntervalAlgebra => (g : OpenUnitInterval → ℂ) ⟨t, ht⟩) hw
    simp only [Subalgebra.coe_mul, Pi.mul_apply, coe_dA_eq_dt] at this
    rwa [dt_eq_deriv haA, dt_eq_deriv hbB, haA, hbB] at this
  obtain ⟨c, hc⟩ := ratio_const hA' hB' (exists_ne_of_ne hb hbB) hW
  refine ⟨c, ?_⟩
  have hac : a = algebraMap ℂ AnalyticOnUnitIntervalAlgebra c * (b : AnalyticOnUnitIntervalAlgebra) := by
    apply Subtype.ext
    funext t
    simp [haA, hbB, hc t t.2]
  apply mul_right_cancel₀ hB
  rw [hab, hac, map_mul, ← IsScalarTower.algebraMap_apply]

end

end ZilberPinkModular.Z.UltrafilterGermLemmas

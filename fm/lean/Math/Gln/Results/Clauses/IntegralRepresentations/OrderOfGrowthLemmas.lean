import Gln.Results.Clauses.IntegralRepresentations.FunctionalEquationStatements
import Gln.Results.Clauses.IntegralRepresentations.AdmissibleSystemsLemmas

set_option autoImplicit false

noncomputable section
namespace MainClauses.IntegralRep.OrderOfGrowthLemmas
open NumberField IsDedekindDomain Polynomial Filter Topology Matrix

theorem mul_rpow_le (A : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) : ∃ C : ℝ, ∀ x : ℝ, 0 ≤ x → A * x ^ a ≤ C + x ^ b := by
  obtain ⟨M, hM⟩ := eventually_atTop.1 ((tendsto_rpow_atTop (sub_pos.2 hab)).eventually_ge_atTop A)
  refine ⟨|A| * |M| ^ a, fun x hx => ?_⟩
  rcases le_or_gt x |M| with h | h
  · exact le_add_of_le_of_nonneg (by gcongr; exact le_abs_self A) (by positivity)
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    calc A * x ^ a ≤ x ^ (b - a) * x ^ a := by gcongr; exact hM x ((le_abs_self M).trans h.le)
      _ = x ^ b := by rw [← Real.rpow_add ((abs_nonneg M).trans_lt h), sub_add_cancel]

theorem growth_of_le {F : ℂ → ℂ} {c : ℝ}
    (h : ∀ δ > (0 : ℝ), ∃ C A : ℝ, ∀ s : ℂ, c ≤ s.re → ‖F s‖ ≤ C * Real.exp (A * ‖s‖ ^ (1 + δ))) : Growth F c := by
  intro δ hδ
  obtain ⟨C, A, h⟩ := h (δ / 2) (half_pos hδ)
  obtain ⟨B, hB⟩ := mul_rpow_le A (a := 1 + δ / 2) (b := 1 + δ) (by linarith) (by linarith)
  refine ⟨|C| * Real.exp B, fun s hs => (h s hs).trans ?_⟩
  rw [mul_assoc, ← Real.exp_add]
  exact mul_le_mul (le_abs_self C) (Real.exp_le_exp.2 (hB _ (norm_nonneg s))) (Real.exp_pos _).le (abs_nonneg C)

theorem growth_of_bounded {F : ℂ → ℂ} {c : ℝ} (B : ℝ) (h : ∀ s : ℂ, c ≤ s.re → ‖F s‖ ≤ B) : Growth F c :=
  growth_of_le fun _ _ => ⟨B, 0, by simpa using h⟩

theorem growth_mul {F G : ℂ → ℂ} {c : ℝ} (hF : Growth F c) (hG : Growth G c) : Growth (fun s => F s * G s) c := by
  refine growth_of_le fun δ hδ => ?_
  obtain ⟨A, hA⟩ := hF δ hδ
  obtain ⟨B, hB⟩ := hG δ hδ
  refine ⟨A * B, 2, fun s hs => (norm_mul_le_of_le (hA s hs) (hB s hs)).trans_eq ?_⟩
  rw [two_mul, Real.exp_add]
  ring

theorem growth_of_plane {F : ℂ → ℂ} (h : ∀ δ > (0 : ℝ), ∃ C : ℝ, ∀ s, ‖F s‖ ≤ C * Real.exp (‖s‖ ^ (1 + δ))) : Growth F (1 / 2) :=
  fun δ hδ => (h δ hδ).imp fun _ h s _ => h s

theorem growth_exp {g : ℂ → ℂ} (h : ∃ C : ℝ, ∀ s : ℂ, 1 / 2 ≤ s.re → ‖g s‖ ≤ C * (2 + ‖s‖) * Real.log (2 + ‖s‖)) :
    Growth (fun s => Complex.exp (g s)) (1 / 2) := by
  obtain ⟨C, h⟩ := h
  refine growth_of_le fun δ hδ => ⟨1, |C| / δ * 5 ^ (1 + δ), fun s hs => ?_⟩
  have h1 := hs.trans (Complex.re_le_norm s)
  have h2 : 0 ≤ Real.log (2 + ‖s‖) := Real.log_nonneg (by linarith)
  rw [one_mul, Complex.norm_exp, Real.exp_le_exp]
  calc (g s).re ≤ C * (2 + ‖s‖) * Real.log (2 + ‖s‖) := (Complex.re_le_norm _).trans (h s hs)
    _ ≤ |C| * (2 + ‖s‖) * ((2 + ‖s‖) ^ δ / δ) := by
      gcongr
      exacts [le_abs_self C, Real.log_le_rpow_div (by positivity) hδ]
    _ = |C| / δ * (2 + ‖s‖) ^ (1 + δ) := by rw [Real.rpow_add (by positivity), Real.rpow_one]; ring
    _ ≤ |C| / δ * (5 * ‖s‖) ^ (1 + δ) := by gcongr; linarith
    _ = _ := by rw [Real.mul_rpow (by norm_num) (norm_nonneg s), mul_assoc]

structure GrowthUnit (u : ℂ → ℂ) : Prop where
  ne_zero (s : ℂ) : 1 / 2 ≤ s.re → u s ≠ 0
  growth : Growth u (1 / 2)
  growth_inv : Growth (fun s => (u s)⁻¹) (1 / 2)

theorem unit_of_bounds {u : ℂ → ℂ} (a b : ℝ) (ha : 0 < a) (h : ∀ s : ℂ, 1 / 2 ≤ s.re → a ≤ ‖u s‖ ∧ ‖u s‖ ≤ b) : GrowthUnit u :=
  ⟨fun s hs => norm_pos_iff.1 (ha.trans_le (h s hs).1), growth_of_bounded b fun s hs => (h s hs).2,
    growth_of_bounded a⁻¹ fun s hs => (norm_inv _).trans_le (inv_anti₀ ha (h s hs).1)⟩

theorem unit_one : GrowthUnit fun _ => 1 := unit_of_bounds 1 1 one_pos (by simp)

theorem GrowthUnit.mul {u v : ℂ → ℂ} (hu : GrowthUnit u) (hv : GrowthUnit v) : GrowthUnit fun s => u s * v s :=
  ⟨fun s hs => mul_ne_zero (hu.ne_zero s hs) (hv.ne_zero s hs), growth_mul hu.growth hv.growth, by
    simpa only [mul_inv] using growth_mul hu.growth_inv hv.growth_inv⟩

theorem GrowthUnit.inv {u : ℂ → ℂ} (hu : GrowthUnit u) : GrowthUnit fun s => (u s)⁻¹ :=
  ⟨fun s hs => inv_ne_zero (hu.ne_zero s hs), hu.growth_inv, by simpa only [inv_inv] using hu.growth⟩

theorem GrowthUnit.div {u v : ℂ → ℂ} (hu : GrowthUnit u) (hv : GrowthUnit v) : GrowthUnit fun s => u s / v s := hu.mul hv.inv

theorem GrowthUnit.cancel {u G : ℂ → ℂ} (hu : GrowthUnit u) (hG : Growth G (1 / 2)) (F : ℂ → ℂ)
    (h : ∀ s : ℂ, 0 < s.re → G s = u s * F s) : Growth F (1 / 2) := fun δ hδ =>
  (growth_mul hu.growth_inv hG δ hδ).imp fun C hC s hs => by
    simpa only [h s (by linarith), inv_mul_cancel_left₀ (hu.ne_zero s hs)] using hC s hs

theorem unit_multiset_prod {I : Type} (t : Multiset I) {u : I → ℂ → ℂ} (h : ∀ i ∈ t, GrowthUnit (u i)) :
    GrowthUnit fun s => (t.map fun i => u i s).prod := by
  induction t using Multiset.induction_on with
  | empty => simpa using unit_one
  | cons i t ih => simpa using (h i (by simp)).mul (ih fun j hj => h j (by simp [hj]))

theorem unit_prod {I : Type} (t : Finset I) {u : I → ℂ → ℂ} (h : ∀ i ∈ t, GrowthUnit (u i)) : GrowthUnit fun s => ∏ i ∈ t, u i s :=
  unit_multiset_prod t.1 h

theorem unit_finprod {I : Type} {t : Set I} (ht : t.Finite) {u : I → ℂ → ℂ} (h : ∀ i, GrowthUnit (u i)) :
    GrowthUnit fun s => ∏ᶠ i ∈ t, u i s := by
  simpa only [finprod_mem_eq_finite_toFinset_prod _ ht] using unit_prod ht.toFinset fun i _ => h i

theorem unit_exp {g : ℂ → ℂ} (h : ∃ C : ℝ, ∀ s : ℂ, 1 / 2 ≤ s.re → ‖g s‖ ≤ C * (2 + ‖s‖) * Real.log (2 + ‖s‖)) :
    GrowthUnit fun s => Complex.exp (g s) :=
  ⟨fun _ _ => Complex.exp_ne_zero _, growth_exp h, by
    simpa only [Complex.exp_neg] using growth_exp (g := fun s => -g s) (by simpa only [norm_neg] using h)⟩

theorem unit_pow (m : ℕ) : GrowthUnit fun s => s ^ m := by
  have h1 (s : ℂ) (hs : 1 / 2 ≤ s.re) := hs.trans (Complex.re_le_norm s)
  have h : GrowthUnit fun s => s := by
    refine ⟨fun s hs => norm_pos_iff.1 (one_half_pos.trans_le (h1 s hs)), fun δ hδ => ?_,
      growth_of_bounded _ fun s hs => (norm_inv _).trans_le (inv_anti₀ one_half_pos (h1 s hs))⟩
    obtain ⟨C, hC⟩ := mul_rpow_le 1 zero_le_one (lt_add_of_pos_right 1 hδ)
    refine ⟨Real.exp C, fun s _ => ?_⟩
    have := hC _ (norm_nonneg s)
    rw [Real.rpow_one] at this
    rw [← Real.exp_add]
    linarith [Real.add_one_le_exp (C + ‖s‖ ^ (1 + δ))]
  simpa using unit_prod (Finset.range m) fun _ _ => h

theorem unit_cpow {Q : ℝ} (hQ : 0 < Q) : GrowthUnit fun s => (Q : ℂ) ^ s := by
  simp only [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 hQ.ne')]
  have h2 := Real.log_pos one_lt_two
  refine unit_exp ⟨‖Complex.log Q‖ / Real.log 2, fun s _ => ?_⟩
  calc _ = ‖Complex.log Q‖ / Real.log 2 * ‖s‖ * Real.log 2 := by rw [norm_mul]; field_simp
    _ ≤ _ := by gcongr <;> linarith [norm_nonneg s]

theorem exists_ratio {q : ℕ} (hq : 2 ≤ q) {c : ℝ} (hc : 0 < c) : ∃ x : ℝ, 0 ≤ x ∧ x < 1 ∧ ∀ s : ℂ, c ≤ s.re → ‖(q : ℂ) ^ (-s)‖ ≤ x := by
  have h : (1 : ℝ) < q := by exact_mod_cast hq
  refine ⟨(q : ℝ) ^ (-c), by positivity, Real.rpow_lt_one_of_one_lt_of_neg h (by linarith), fun s hs => ?_⟩
  rw [Complex.norm_natCast_cpow_of_pos (by omega)]
  exact Real.rpow_le_rpow_of_exponent_le h.le (by simpa using hs)

theorem norm_div_pnat_le {z : ℂ} {B : ℝ} (h : ‖z‖ ≤ B) (j : ℕ+) : ‖z / ((j : ℕ) : ℂ)‖ ≤ B := by
  rw [norm_div, Complex.norm_natCast]
  exact (div_le_self (norm_nonneg z) (Nat.one_le_cast.2 j.2)).trans h

theorem series_bounded {q : ℕ} (hq : 2 ≤ q) {c : ℕ+ → ℂ} {B : ℝ} (hc : ∀ j, ‖c j‖ ≤ B) :
    ∃ C : ℝ, ∀ s : ℂ, 1 / 2 ≤ s.re → ‖∑' j : ℕ+, c j * (q : ℂ) ^ (-((j : ℕ) : ℂ) * s)‖ ≤ C := by
  obtain ⟨x, h0, h1, hx⟩ := exists_ratio hq one_half_pos
  obtain ⟨C, hC⟩ := ((summable_geometric_of_lt_one h0 h1).mul_left B).comp_injective PNat.coe_injective
  refine ⟨C, fun s hs => tsum_of_norm_bounded hC fun j => norm_mul_le_of_le (hc j) ?_⟩
  rw [neg_mul_comm, Complex.cpow_nat_mul, norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hx s hs) _

theorem unit_exp_of_bounded {g : ℂ → ℂ} (h : ∃ C : ℝ, ∀ s : ℂ, 1 / 2 ≤ s.re → ‖g s‖ ≤ C) : GrowthUnit fun s => Complex.exp (g s) := by
  obtain ⟨C, h⟩ := h
  refine unit_of_bounds (Real.exp (-C)) (Real.exp C) (Real.exp_pos _) fun s hs => ?_
  simpa only [Complex.norm_exp, Real.exp_le_exp, abs_le] using (Complex.abs_re_le_norm _).trans (h s hs)

theorem unit_factorOf {α : Multiset ℂ} {q : ℕ} (hq : 2 ≤ q) (hα : ∀ z ∈ α, ‖z‖ ≤ 1) : GrowthUnit (factorOf α q) := by
  obtain ⟨x, -, h1, hx⟩ := exists_ratio hq one_half_pos
  refine (unit_multiset_prod α (u := fun z s => 1 - z * (q : ℂ) ^ (-s)) fun z hz =>
    unit_of_bounds (1 - x) (1 + x) (sub_pos.2 h1) fun s hs => ?_).inv
  have h := norm_mul_le_of_le (hα z hz) (hx s hs)
  constructor <;> linarith [norm_sub_norm_le 1 (z * (q : ℂ) ^ (-s)), norm_sub_le 1 (z * (q : ℂ) ^ (-s)), norm_one (α := ℂ)]

theorem differentiableOn_factorOf {α : Multiset ℂ} {q : ℕ} (hq : 2 ≤ q) (hα : ∀ z ∈ α, ‖z‖ ≤ 1) :
    DifferentiableOn ℂ (factorOf α q) {s | 0 < s.re} := by
  unfold factorOf
  induction α using Multiset.induction_on with
  | empty => simp
  | cons z α ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, mul_inv]
    have hd : Differentiable ℂ fun s : ℂ => 1 - z * (q : ℂ) ^ (-s) :=
      ((differentiable_neg.const_cpow (.inl (Nat.cast_ne_zero.2 (by omega)))).const_mul z).const_sub 1
    refine (hd.differentiableOn.inv fun s hs e => ?_).mul (ih fun y hy => hα y (by simp [hy]))
    obtain ⟨x, -, h1, hx⟩ := exists_ratio hq (c := s.re) hs
    have h := norm_mul_le_of_le (hα z (by simp)) (hx s le_rfl)
    rw [← sub_eq_zero.1 e, norm_one] at h
    linarith

theorem growth_of_omit {P : Type} {f g : P → ℂ → ℂ} {S₀ S : Set P} {m : ℕ} {G F : ℂ → ℂ} (hS : S.Finite) (h₀ : S₀ ⊆ S)
    (hu : ∀ v, GrowthUnit (g v)) (hd : ∀ v, DifferentiableOn ℂ (g v) {s | 0 < s.re}) (he : ∀ v ∉ S, f v = g v) (hG : IsPartialLForFactors g S₀ 0 m G)
    (hF : IsPartialLForFactors f S 0 m F) (h : Growth G (1 / 2)) : Growth F (1 / 2) := by
  obtain ⟨t, ht⟩ := (hS.subset (t := S \ S₀) fun _ hv => hv.1).exists_finset_coe
  have ho (c : ℝ) : IsOpen {s : ℂ | c < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have dG : DifferentiableOn ℂ G {s | 0 < s.re} := by simpa using hG.holomorphic
  have dF : DifferentiableOn ℂ (fun s => (∏ v ∈ t, g v s) * F s) {s | 0 < s.re} :=
    (DifferentiableOn.fun_finsetProd fun v _ => hd v).mul (by simpa using hF.holomorphic)
  refine (unit_prod t fun v _ => hu v).cancel h F fun s hs => (dG.analyticOnNhd (ho 0)).eqOn_of_preconnected_of_eventuallyEq
    (dF.analyticOnNhd (ho 0)) (convex_halfSpace_re_gt 0).isPreconnected (z₀ := 2) (by simp) ?_ hs
  filter_upwards [(ho 1).mem_nhds (x := 2) (by simp)] with s hs
  have p₁ : HasProd (fun v : (S₀ᶜ : Set P) => g v s) (G s / (s - 1) ^ m) := by simpa using hG.hasProd s (by simpa using hs)
  have p₂ : HasProd (fun v : (Sᶜ : Set P) => g v s) (F s / (s - 1) ^ m) := by
    simpa [fun v : (Sᶜ : Set P) => he v v.2] using hF.hasProd s (by simpa using hs)
  have p₃ := HasProd.mul_disjoint (f := fun v => g v s) (s := t) (t := Sᶜ)
    (Set.disjoint_left.2 fun v hv hn => hn (ht ▸ hv).1) (t.hasProd fun v => g v s) p₂
  have e : (t : Set P) ∪ Sᶜ = S₀ᶜ := by rw [ht]; grind
  rw [e, ← mul_div_assoc] at p₃
  exact (div_left_inj' (pow_ne_zero m (sub_ne_zero.2 fun e => by simp [e] at hs))).1 (p₁.unique p₃)

theorem norm_le_of_mem_map (α : Multiset ℂ) : ∀ z ∈ α.map fun z : ℂ => z / (‖z‖ : ℂ), ‖z‖ ≤ 1 := by
  intro z hz
  obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 hz
  simpa using div_self_le_one ‖z‖

variable {k : IntermediateField ℚ Qbar} [NumberField k] {ℓ d : ℕ} [Fact ℓ.Prime]

theorem unit_unitaryFactor (hpl : St_places) (U : k.fixingSubgroup →* Mat d ℂ) (φ : Place k → k.fixingSubgroup) (v : Place k) :
    GrowthUnit (AdmissibleSystemComparison.unitaryFactor U φ v) := unit_factorOf ((hpl k).two_le v) (norm_le_of_mem_map _)

theorem finite_over (hpl : St_places) (X : Set (Place k)) {p : ℕ} (hp : p.Prime) : {v ∈ X | LiesOver v p}.Finite :=
  ((hpl k).finite_over p hp).1.subset fun _ hv => hv.2

open scoped Classical in
theorem growth_of_iso (hpl : St_places) (hs : St_sub_facts) (hiso : St_iso_charpoly) (ι : ℚ_[ℓ] →+* ℂ) {e : ℕ}
    (T : k.fixingSubgroup →* Mat d ℂ) (U : k.fixingSubgroup →* Mat e ℂ) (h : Iso T U) (S X : Set (Place k)) (hS : S.Finite)
    (hX : ∀ v ∉ S, v ∈ X) (φ : Place k → k.fixingSubgroup) (hφ : ∀ v ∉ S, ∀ σ, (ofSub k).Frob v σ → IsConj (U σ) (U (φ v)))
    (Q : Prop) {_ : Decidable Q} (hQ : Q ↔ ∃ j : ℤ, ∀ σ, U σ = ι ((ofSub k).cyc ℓ σ) ^ j • 1) (G : ℂ → ℂ)
    (hG : IsPartialLForFactors (AdmissibleSystemComparison.unitaryFactor U φ) Xᶜ 0 (if Q then 1 else 0) G) (hg : Growth G (1 / 2)) (α : Place k → Multiset ℂ) (F : ℂ → ℂ)
    (hα : ∀ v ∉ S, ∀ σ, (ofSub k).Frob v σ → α v = (T σ).charpoly.roots.map fun z : ℂ => z / (‖z‖ : ℂ))
    (hF : IsPartialLForFactors (fun v => factorOf (α v) (norm v)) S 0 (if ∃ j : ℤ, ∀ σ, T σ = ι ((ofSub k).cyc ℓ σ) ^ j • 1 then 1 else 0) F) :
    Growth F (1 / 2) := by
  obtain ⟨-, hc, -, h', hscalar⟩ := hiso _ ℂ d e T U h
  have hQ' : Q ↔ ∃ j : ℤ, ∀ σ, T σ = ι ((ofSub k).cyc ℓ σ) ^ j • 1 :=
    hQ.trans (exists_congr fun j => ⟨(hiso _ ℂ e d U T h').2.2.2.2 _, hscalar _⟩)
  rw [if_congr hQ' rfl rfl] at hG
  refine growth_of_omit (S₀ := Xᶜ) hS (fun v hv => by_contra fun hn => hv (hX v hn)) (unit_unitaryFactor hpl U φ)
    (fun v => differentiableOn_factorOf ((hpl k).two_le v) (norm_le_of_mem_map _)) (fun v hv => ?_) hG hF hg
  obtain ⟨σ, hσ⟩ := (hs k).frob v
  rw [AdmissibleSystemComparison.unitaryFactor, hα v hv σ hσ, (hc σ).1, AdmissibleSystemComparison.charpoly_of_isConj (hφ v hv σ hσ)]

end MainClauses.IntegralRep.OrderOfGrowthLemmas

import Gln.GaussianModel.MaassForms.TwoLegs.Patterns.GaussianModelDigits
import Gln.GaussianModel.MaassForms.TwoLegs.Patterns.FiniteModel

noncomputable section
namespace SteinbergRankThree.Line.Patterns
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.Motives.Readings.Values Filter Topology Finset MeasureTheory ProbabilityTheory
open Maass.Legs.Patterns hiding Model HasModels dist_step_le eventually_sum_le
open scoped Classical
variable {L : Lin} [World L] {ε ρ : ℝ}

theorem tail_pos (t) : 0 < tail t := measureReal_nonneg.trans_lt (tail_strictAnti (lt_add_one t))

theorem exists_tail (h : ρ ∈ Set.Ioo 0 1) : ∃ t, tail t = ρ := by
  have := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
  have e t : tail t = 1 - cdf (gaussianReal 0 1) t := by
    rw [cdf_eq_real, ← probReal_compl_eq_one_sub measurableSet_Iic, Set.compl_Iic, measureReal_congr Ioi_ae_eq_Ici, tail]
  exact mem_range_of_exists_le_of_exists_ge continuous_tail
    (((tendsto_cdf_atTop (gaussianReal 0 1)).eventually_const_le (sub_lt_self 1 h.1)).exists.imp fun t _ => by linarith [e t])
    (((tendsto_cdf_atBot (gaussianReal 0 1)).eventually_le_const (sub_pos.2 h.2)).exists.imp fun t _ => by linarith [e t])

theorem tail_succ_le (s) : tail (s + 1) ≤ Real.exp (-s) * tail s := by
  have i := integrable_gaussianPDFReal 0 1
  rw [tail_eq, tail_eq, ← integral_const_mul, ← (measurePreserving_add_right volume (1 : ℝ)).setIntegral_preimage_emb (measurableEmbedding_addRight 1),
    Set.preimage_add_const_Ici, add_sub_cancel_right]
  refine setIntegral_mono_on (i.comp_add_right 1).integrableOn (i.const_mul _).integrableOn measurableSet_Ici fun x (l : s ≤ x) => ?_
  rw [gaussianPDFReal, gaussianPDFReal, mul_left_comm, ← Real.exp_add]
  gcongr; push_cast; linarith

theorem dist_step_le (y z : L.SubspaceFlag) (t) {h : ℝ} (p : 0 < h) : dist (y t) (z t) ≤ rk (y (t - h)) - rk (y (t + h)) + 2 * (d2 y z / h) ^ 2 := by
  have a := exc_le_chebyshev y z (lt_add_of_pos_right t p)
  have b := exc_le_chebyshev z y (sub_lt_self t p)
  rw [add_sub_cancel_left] at a; rw [sub_sub_cancel, d2_comm] at b
  linarith [dist_eq_excess_add_excess (y t) (z t), excess_triangle₄ (y t) (y (t + h)) (z t), excess_triangle₄ (z t) (y (t - h)) (y t),
    excess_of_ge₂ (y.antitone (lt_add_of_pos_right t p).le), excess_of_ge₂ (y.antitone (sub_lt_self t p).le)]

variable (L) in
theorem eventually_sum_le (p : 0 < ε) (l : ρ ∈ Set.Ioo 0 1) : ∀ᶠ j : ℕ in atTop, ∀ B : ℕ → L.Sub Unit, Pairwise (fun a b => GaussianFoundations.Indep (B a) (B b)) →
    (∀ a, rk (B a) ≤ ρ) → ∀ (τ : Aut L) {K : Lin} [Ranked K] {C : Class L} (e : PartialRankEmbedding C K) (X) (M : ℕ → L.Sub Unit), (∀ i, C (M i)) →
      ∑ i ∈ range j, (rk (X ⊓ e (M i)) - exc (M i) (τ • B i)) ≤ j * (rk X * ρ + ε) := by
  filter_upwards [eventually_sum_min_binTail (half_pos p)] with j h B i r τ K _ C e X M m
  have s := sum_sorted_le (X := fun i => (M i, B i)) (j := j) (C ·.1) (fun Y => -(rk (X ⊓ e Y.1) - exc Y.1 (τ • Y.2))) C.sup C.inf (fun {a b} x y => by
    have key {L : Lin} [Ranked L] (a b c d : L.Sub Unit) : rk (a ⊓ c) + rk (b ⊓ d) ≤ rk ((a ⊔ b) ⊓ (c ⊔ d)) + rk ((a ⊓ b) ⊓ (c ⊓ d)) := by
      rw [← rk_sup_add_inf, inf_inf_inf_comm]; gcongr rk ?_ + _; exact sup_le (inf_le_inf le_sup_left le_sup_left) (inf_le_inf le_sup_right le_sup_right)
    have := key X X (e a.1) (e b.1)
    rw [sup_idem, inf_idem] at this
    simp [x, y, excess_eq_rank_sub_rank_inf₂]; linarith [key a.1 b.1 (τ • a.2) (τ • b.2), rk_sup_add_inf a.1 b.1]) fun _ _ => m _
  simp only [sum_neg_distrib, neg_le_neg_iff, map_sorted (α := L.Sub Unit × L.Sub Unit) Prod.fst rfl rfl (fun _ _ => rfl) fun _ _ => rfl,
    map_sorted (α := L.Sub Unit × L.Sub Unit) Prod.snd rfl rfl (fun _ _ => rfl) fun _ _ => rfl] at s
  refine s.trans ((sum_le_sum fun k _ => le_min ((sub_le_self _ (exc_nonneg ..)).trans (rk_mono inf_le_left)) ?_).trans
    ((h ρ _ 1 l.1.le l.2.le (rk_nonneg X) zero_le_one).trans ?_))
  · grw [inf_le_right, e.rk_eq (C.sorted fun _ _ => m _), excess_eq_rank_sub_rank_inf₂, sub_sub_cancel, inf_le_right]
    simpa [sorted_eq_atLeast (i.set_pairwise _)] using rk_atLeast_le (s := range j) (i.set_pairwise _) l.2.le (fun a _ => r a) (k + 1)
  · have : rk X ≤ 1 := by simpa using rk_mono (le_top (a := X))
    gcongr _ * ?_; nlinarith

variable (L) in
structure Model (Ω G H : Type) (j : ℕ) (ρ c η ε δ : ℝ) where
  Y : (Ω → G) → L.Sub Unit
  neutral {q} : Uniform q → Neutral (Y q)
  rk_eq {q} : Uniform q → rk (Y q) = ρ
  indep {q : Ω → Fin j → G} {K : Lin} [Ranked K] {C : Class L} (e : PartialRankEmbedding C K) (X) {M : Fin j → L.Sub Unit} : Uniform q → (∀ i, C (M i)) →
    ∑ i, (rk (X ⊓ e (M i)) - exc (M i) (Y (q · i))) ≤ j * (rk X * ρ + ε)
  factor {Q : Ω → H} : Uniform Q → ∃ Z, Neutral Z ∧ rk Z = c ∧ ∀ ψ : H → G, Uniform ψ → exc Z (Y fun x => ψ (Q x)) ≤ η
  rare {q q' : Ω → G} : Uniform q → Uniform q' → pr (fun x => q x ≠ q' x) ≤ δ → dist (Y q) (Y q') ≤ ε

local instance instFactLtOfNat_gaussianModel : Fact (1 < 2) := ⟨one_lt_two⟩

section
variable (R : SitedCharts L 2 ℕ) {T : Finset ℕ} {n : ℕ}

theorem rk_value (c : #T = n) (p : 0 < n) (t) : rk ((ofCharts R).value T (t * √n)) = tail t := by
  subst c
  have e := gaussianReal_map_mul_const (μ := 0) (v := 1) √(#T)
  have p : 0 < √(#T) := by positivity
  rw [← law_Ici, show ((ofCharts R).value T).law = _ from (R.law_ones T).trans (.trans (by congr <;> [simp; (ext; simp)]) e.symm),
    map_measureReal_apply (by fun_prop) measurableSet_Ici, Set.preimage_mul_const_Ici₀ _ p, mul_div_cancel_right₀ _ p.ne', tail]

theorem value_union [d : DecidableEq ℕ] {S} (h : Disjoint S T) : (ofCharts R).value (S ∪ T) = (ofCharts R).value S + (ofCharts R).value T := by
  simp [ofCharts, @ones_union _ _ _ d h, R.q_add]

def gaussian : Gaussian L ℕ (Fin 2) := ⟨ofCharts R, R.site, fun T t => by simpa using! R.on_q (ones T) t, fun _ => R.neutral_q _,
  fun t => tendsto_const_nhds.congr' ((tendsto_comap.eventually_gt_atTop 0).mono fun _ p => (rk_value R rfl p t).symm),
  tendsto_const_nhds.congr fun p => by rw [value_union (d := _) R p.disjoint]; simp⟩

theorem exists_chart {α : Type} {k : _ → α} (h : Reads k n) : ∃ (τ : Aut L) (T : _), #T = n ∧ (ofCharts R).flag k = τ • (ofCharts R).value T :=
  let ⟨_, T, _, _, c, e⟩ := h.exists_chart h.finitary.choose_spec
  ⟨_, T, c, (ofCharts R).flag_eq e⟩

theorem flag_spec {α : Type} {k : _ → α} (h : Reads k n) (p : 0 < n) (t) :
    Neutral ((ofCharts R).flag k (t * √n)) ∧ rk ((ofCharts R).flag k (t * √n)) = tail t := by
  obtain ⟨τ, T, c, e⟩ := exists_chart R h
  rw [e]; exact ⟨(in_neutral_aut ..).2 ((gaussian R).neutral T) _, by rw [Aut.smul_apply, Aut.rk_smul, rk_value R c p]⟩

theorem exists_near (t) (p : 0 < ε) : ∃ η > 0, ∀ T, 0 < #T → ∀ z, d2 ((ofCharts R).value T) z ≤ η * √(#T) →
    dist ((ofCharts R).value T (t * √(#T))) (z (t * √(#T))) ≤ ε := by
  have c : Continuous fun h => tail (t - h) - tail (t + h) + 2 * h ^ 2 := by fun_prop
  obtain ⟨h, q, l⟩ := ((c.tendsto' 0 0 (by simp)).eventually_le_const p).exists_gt
  refine ⟨h * h, by positivity, fun T n z d => (dist_step_le _ z _ (h := h * √(#T)) (by positivity)).trans (le_trans ?_ l)⟩
  have := d2_nonneg ((ofCharts R).value T) z
  rw [← sub_mul, ← add_mul, rk_value R rfl n, rk_value R rfl n]; gcongr; rwa [div_le_iff₀ (by positivity), ← mul_assoc]

end

variable (L) in
theorem exists_model [HasReadings L] {b : ℕ} (pb : 0 < b) (r : ρ ∈ Set.Ioo 0 1) {η : ℝ} (pη : 0 < η) : ∃ c > 0, ∀ ε > 0, ∃ j > 0, ∃ δ > 0, ∀ᶠ n in atTop,
    ∀ (Ω G H : Type) [Power 2 Ω], Nat.card G = 2 ^ n → Nat.card H = 2 ^ ((b + 1) * n) → Nonempty (Model L Ω G H j ρ c (η * c) ε δ) := by
  obtain ⟨R, -⟩ := HasReadings.sited (L := L) 2 ℕ
  obtain ⟨t, rfl⟩ := exists_tail r
  obtain ⟨s, huge, small⟩ := (((tendsto_id.atTop_mul_const (sub_pos.2 (Real.sqrt_lt_sqrt b.cast_nonneg (lt_add_one _)))).eventually_ge_atTop (t + √b)).and
    (Real.tendsto_exp_neg_atTop_nhds_zero.eventually_le_const pη)).exists
  refine ⟨_, tail_pos s, fun ε p => ?_⟩
  obtain ⟨j, sum, pj⟩ := ((eventually_sum_le L p r).and (eventually_gt_atTop 0)).exists
  obtain ⟨κ, pκ, near⟩ := exists_near R t p
  obtain ⟨δ, pδ, C, rare⟩ := (ofCharts R).usually (half_pos pκ)
  refine ⟨j, pj, δ, pδ, ?_⟩
  filter_upwards [eventually_gt_atTop 0, ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (half_pos pκ)).eventually_ge_atTop C]
    with n pn (big : C ≤ κ / 2 * √n) Ω G H ⟨w, cΩ⟩ cG cH
  obtain ⟨π, σ, -⟩ := exists_samples (I := ℕ) (A := Fin 2) cΩ ∅
  have reads {q : Ω → G} (u : Uniform q) := (σ.comp u).reads (n := n) cG
  refine ⟨fun q => (ofCharts R).flag (fun x => q (π x)) (t * √n), fun u => (flag_spec R (reads u) pn t).1, fun u => (flag_spec R (reads u) pn t).2,
    fun {q K _ _} e X M u m => ?_, fun {Q} u => ?_, fun {q q'} u u' h => ?_⟩
  · obtain ⟨τ, T, c, dj, h⟩ := (gaussian R).exists_indep (n := n) cG (σ.comp u)
    refine le_of_eq_of_le ?_ (sum (fun i => (gaussian R).value (T i) (t * √n)) (fun a b n => (gaussian R).indep (dj n) _ _) (fun a => (rk_value R (c a) pn t).le) τ e X
      (fun i => M ⟨i % j, i.mod_lt pj⟩) fun _ => m _)
    rw [sum_range]; simp only [Nat.mod_eq_of_lt (Fin.is_lt _), ← Aut.smul_apply, ← h]; rfl
  · have Q := (σ.comp u).reads (n := (b + 1) * n) cH
    have Z := flag_spec R Q (by positivity) s
    refine ⟨_, Z.1, Z.2, fun ψ v => ?_⟩
    obtain ⟨γ, S, T, sub, cS, cT, e⟩ := (reads (v.comp u)).exists_nested Q fun _ _ => congrArg ψ
    have l := add_le_sup ((ofCharts R).value S) ((ofCharts R).value (T \ S)) (a := t * √n) (b := (s + 1) * √(b * n : ℕ)) (c := s * √((b + 1) * n : ℕ)) (by
      push_cast; simp only [Real.sqrt_mul' _ n.cast_nonneg]
      linarith [mul_le_mul_of_nonneg_right (id huge : _ ≤ s * _) (Real.sqrt_nonneg n)])
    rw [← value_union R disjoint_sdiff, union_sdiff_of_subset sub] at l
    have w := rk_value R (T := T \ S) (n := b * n) (by rw [card_sdiff_of_subset sub]; lia) (by positivity) (s + 1)
    simp only [(ofCharts R).flag_eq fun x y => (e x y).1, (ofCharts R).flag_eq fun x y => (e x y).2, Aut.smul_apply, excess_eq_rank_sub_rank_inf₂, ← Aut.smul_inf, Aut.rk_smul]
    have key {X Y W : L.Sub Unit} (l : X ≤ Y ⊔ W) : rk X - rk (X ⊓ Y) ≤ rk W := by
      linarith [rk_sup_add_inf X Y, rk_sup_add_inf Y W, rk_mono (sup_le l le_sup_left), rk_nonneg (Y ⊓ W)]
    grw [key l, w, tail_succ_le, small]; exact (tail_pos s).le
  · have k := rare (reads u) (reads u') (σ.finitary.map fun x => q x ≠ q' x) ((σ.pr _).trans_le h) (by grind)
    obtain ⟨τ, T, rfl, e⟩ := exists_chart R (reads u)
    obtain ⟨z, e'⟩ := MulAction.surjective τ ((ofCharts R).flag fun x => q' (π x))
    simp [e, ← e'] at k
    simpa only [e, ← e', Aut.smul_apply, dist_eq_rk, ← Aut.smul_inf, ← Aut.smul_sup, Aut.rk_smul] using near T pn z (by linarith)

end SteinbergRankThree.Line.Patterns

import Gln.Motives.AbelianVarieties.Shtukas.Theta.ProofSteps
import Gln.Motives.AbelianVarieties.Shtukas.Theta.UpperBound.RampFunction
import Gln.Motives.AbelianVarieties.Shtukas.Theta.UpperBound.SolutionCount
import Gln.Motives.AbelianVarieties.Shtukas.Basic.Size
open scoped FiniteCoverTheory.Flags

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ShtukaTheory.Theta.UpperProof
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory ProbabilityTheory Filter Topology Finset

theorem integrable_gauss (v : NNReal) : Integrable (fun x : ℝ => x) (gaussianReal 0 v) :=
  memLp_one_iff_integrable.1 (memLp_id_gaussianReal 1)

theorem r₀_eq {σ : ℝ} (h : 0 ≤ σ) (θ : ℝ) : r₀ σ θ = ∫ x, max (√σ * x - θ) 0 ∂gaussianReal 0 1 := by
  rw [← integral_map (φ := (√σ * ·)) (f := fun x => max (x - θ) 0) (by fun_prop) (by fun_prop), gaussianReal_map_const_mul, r₀]
  congr 2
  · simp
  · ext; simp [h]

theorem r₀_le {σ v : ℝ} (h : 0 ≤ σ) (k : 0 ≤ v) (θ : ℝ) : r₀ v θ ≤ r₀ σ θ + |√v - √σ| * ∫ x, |x| ∂gaussianReal 0 1 := by
  have i (c : ℝ) : Integrable (fun x => max (c * x - θ) 0) (gaussianReal 0 1) :=
    (((integrable_gauss 1).const_mul c).sub (integrable_const θ)).pos_part
  have j := (integrable_gauss 1).abs.const_mul |√v - √σ|
  rw [r₀_eq h, r₀_eq k, ← integral_const_mul, ← integral_add (i _) j]
  refine integral_mono (i _) ((i _).add j) fun x => max_le ?_ (by positivity)
  linarith [le_max_left (√σ * x - θ) 0, (le_abs_self _).trans_eq (abs_mul (√v - √σ) x)]

theorem d1_le_dist {S : System} {Ω : Type} (y z : S.Flag Ω) : dist₁ y z ≤ dist y z := by
  simpa only [System.rate_eq, Real.sqrt_one, one_mul] using d1_le y z

section
variable (S : System) {Ω κ : Type} [Finite Ω] [Nonempty Ω] [Fintype κ] {q : κ → Setoid Ω} (h : IsChart q) (c : κ → ℝ) (u : ℝ)
include h

theorem law : MeasurePreserving (fun x => c ⬝ᵥ x / u) (gauss q) (gaussianReal 0 (‖S.chart q c‖ ^ 2 / u ^ 2).toNNReal) := by
  refine ⟨by fun_prop, ?_⟩
  have e : (fun x => c ⬝ᵥ x / u) = ((u⁻¹ • c) ⬝ᵥ ·) := by ext; simp [div_eq_inv_mul]
  rw [e, gauss, Chart.map_dot_gaussian, S.size_chart_sq h, sum_div]
  congr 3; ext k
  rw [Real.coe_toNNReal _ (ent_nonneg _), Pi.smul_apply, smul_eq_mul]; ring

theorem call_eq (θ : ℝ) : Integrable (fun x => max (c ⬝ᵥ x / u - θ) 0) (gauss q) ∧
    ∫ x, max (c ⬝ᵥ x / u - θ) 0 ∂gauss q = r₀ (‖S.chart q c‖ ^ 2 / u ^ 2) θ :=
  ⟨(law S h c u).integrable_comp_of_integrable ((integrable_gauss _).sub (integrable_const θ)).pos_part,
    by rw [r₀, ← (law S h c u).map_eq, integral_map (by fun_prop) (by fun_prop)]⟩

theorem sq_eq : Integrable (fun x => (c ⬝ᵥ x / u) ^ 2) (gauss q) ∧
    ∫ x, (c ⬝ᵥ x / u) ^ 2 ∂gauss q = ‖S.chart q c‖ ^ 2 / u ^ 2 :=
  ⟨(law S h c u).integrable_comp_of_integrable (memLp_id_gaussianReal 2).integrable_sq, by
    rw [← integral_map (φ := fun x => c ⬝ᵥ x / u) (f := fun x => x ^ 2) (by fun_prop) (by fun_prop), (law S h c u).map_eq,
      Chart.integral_sq_gaussian, Real.coe_toNNReal _ (by positivity)]⟩

end

variable {ℓ : ℕ} [Fact ℓ.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}

theorem sum_cls (hn : n ≠ 0) (φ : (ι → ZMod ℓ) → ℝ) (s : ℝ) : s * ∑ a : Tors ℓ ι n, φ (cls a) = unit ℓ ι n s * ∑ b, φ b := by
  have add (a b : Tors ℓ ι n) : cls (a + b) = cls a + cls b := by
    ext k; simp [cls, ZMod.cast_add (dvd_pow_self ℓ hn)]
  have shift (b) : ∑ a : Tors ℓ ι n, φ (cls a + b) = ∑ a : Tors ℓ ι n, φ (cls a) := by
    choose c hc using fun k => ZMod.castHom_surjective (dvd_pow_self ℓ hn) (b k)
    obtain rfl : cls c = b := by ext k; simpa [cls] using hc k
    simp only [← add]; exact Equiv.sum_comp (Equiv.addRight c) fun a => φ (cls a)
  have e := sum_comm (s := univ) (t := univ) (f := fun b (a : Tors ℓ ι n) => φ (cls a + b))
  have k (a) : ∑ b, φ (a + b) = ∑ b, φ b := Equiv.sum_comp (Equiv.addLeft a) φ
  have : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne ℓ)
  simp only [shift, k, sum_const, card_univ, nsmul_eq_mul] at e
  rw [Fintype.card_fun, ZMod.card, Nat.cast_pow] at e
  rw [unit]; field_simp; linear_combination s * e

theorem order_le {q : ℝ} (h : 0 < q) (x : ℝ) : q * (q - x - (1 + x ^ 2) / q) ≤ min (2 * q ^ 2) (q * (q - x) - 1) := by
  rw [mul_sub, mul_div_cancel₀ _ h.ne']
  exact le_min (by nlinarith [sq_nonneg (x + q), sq_nonneg x, sq_nonneg q]) (by linarith [sq_nonneg x])

theorem sol_le {W : HeightedPlaceSystem} {V : Type} [AddCommGroup V] [Finite V] (hn : n ≠ 0) (kill : ∀ x : V, ℓ ^ n • x = 0)
    (K : Counts W (Tors ℓ ι n) (V × (ι → V))) {G : Germs (Tors ℓ ι n)} (hD : 0 < G.D) (m : Cosets ℓ ι) {s u θ η θ' Δ : ℝ} {q : ℕ}
    (hs : 0 < s) (hu : 0 < u) (hq : 0 < q) (hη : 0 < η) (hθ : θ + η ≤ q) {ω : W.Place} (hΔ : 0 < Δ) (reg : G.Regular (W.pri ω))
    (y : W.Flag V) (D : AddSubgroup V) {P : W.L (V × (ι → V))}
    (hP : P = ⊤ ∧ θ' = θ ∨ P = (W.quot (big ι D)) (-θ * u) ∧ θ' = θ + η) :
    K.loc ω Δ G (grid G q s) (fun a j => .var (cond W m q θ η (fun j => y ((q - j / q) * u)) P a j)) ≤ unit ℓ ι n s *
      (r₀ (‖W.quot (big ι D)‖ ^ 2 / u ^ 2) θ' + (Fintype.card ι + 1) * (1 + ‖W.quot (big ι D)‖ ^ 2 / u ^ 2) / q +
        ℓ ^ Fintype.card ι * (2 * (Fintype.card ι + 1) * q ^ 2) *
          ((‖((W.red ω Δ).flag y) + ((W.R ω Δ).quot D)‖ + 3) / u)) := by
  classical
  have hq' : (0 : ℝ) < q := Nat.cast_pos.2 hq
  have hℓ : (0 : ℝ) < ℓ := Nat.cast_pos.2 (NeZero.pos ℓ)
  have un : 0 < unit ℓ ι n s := by unfold unit; positivity
  have ok : (grid G q s).HasPositiveParameters := by constructor <;> simp only [grid] <;> positivity
  obtain ⟨κ, _, r, ρ, c, hr, hΛ, hc, ramp⟩ := exists_rampFunction_chart W.toSystem D kill m.indep
  obtain ⟨E⟩ := exists_events W hr
  set N : ℝ := Fintype.card ι + 1 with hN
  have N1 : 1 ≤ N := by simp [N]
  set f := W.red ω Δ
  have mono : Monotone (f.sub (Ω := V × (ι → V))) := (f.subFlagMap₂ (Ω := V × (ι → V))).monotone
  set err := ‖f.flag y + ((W.R ω Δ).quot D)‖ + 3
  have err0 : 0 ≤ err := add_nonneg (GaussianFoundations.Flag.norm_nonneg _) (by norm_num)
  have hγ (a : Tors ℓ ι n) : γ V a = (sh V fun k => (a k).val).toEquiv := Equiv.ext fun _ => rfl
  obtain ⟨T, nT, eT, hT⟩ : ∃ T, E.Nice T ∧ (∀ a : Tors ℓ ι n, W.map (γ V a) P = E.ev T) ∧
      ∀ x, (∑ k, c k) ⬝ᵥ x / u - θ - (if x ∈ T then 0 else η) ≤ max ((∑ k, c k) ⬝ᵥ x / u - θ') 0 := by
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hP
    · exact ⟨.univ, E.nice_const True, fun a => (W.mapM (γ V a)).top.trans E.univ.symm, fun x => by
        simp only [Set.mem_univ, ↓reduceIte, sub_zero, le_max_left]⟩
    · refine ⟨_, E.nice_half (-∑ k, c k) (-θ * u), fun a => ?_, fun x => ?_⟩
      · rw [← E.cut_eq, ← hΛ, ← W.cut_move, hγ, W.move_quot, map_big]
      split_ifs with h
      · rw [Set.mem_ofPred_eq, neg_dotProduct, neg_mul, neg_le_neg_iff, ← div_le_iff₀ hu] at h
        exact le_max_of_le_right (by linarith)
      · exact le_max_of_le_left (by linarith)
  obtain ⟨a₀, h, M, hh, hM, gr⟩ := Chart.exists_steps (W.total_eq _) (W.chart r ρ) (lo := -q * u) (hi := q * u) (by nlinarith) one_pos
  let C (k : ℕ) : Set (κ → ℝ) := if k = 0 then ∅ else if k < M then {x | a₀ - k * h ≤ ρ ⬝ᵥ x} else .univ
  have ch : E.Chain M C := by
    refine ⟨fun i j le => ?_, fun k => ?_, by simp [C], by simp [C]; omega⟩
    · simp only [C]
      split_ifs <;> first | omega | exact le_top | exact bot_le | exact fun x k => le_trans (α := ℝ) (by gcongr) k
    · simp only [C]; split_ifs; exacts [E.nice_const False, E.nice_half _ _, E.nice_const True]
  have eC : (fun k => f.sub (E.ev (C k))) = Chart.steps ((W.R ω Δ).chart r ρ) a₀ h M := by
    ext k; simp only [C, Chart.steps]
    split_ifs
    · rw [E.empty]; exact (f.subFlagMap₂ (Ω := V × (ι → V))).bot
    · rw [← E.cut_eq, ← f.cut_flag, f.flag_chart hr]
    · rw [E.univ]; exact (f.subFlagMap₂ (Ω := V × (ι → V))).top
  let o₀ (x : κ → ℝ) : ℝ := q * (N * q + θ + if x ∈ T then 0 else η)
  let o₁ (k : Option ι) (x : κ → ℝ) : ℝ := min (2 * q ^ 2) (q * (q - c k ⬝ᵥ x / u) - 1)
  let o (b : ι → ZMod ℓ) (x : κ → ℝ) : ℝ := (if b = 0 then o₀ x else 0) + ∑ k, if b = m.a k then o₁ k x else 0
  have cases (b) : (b = 0 ∧ o b = o₀) ∨ (∃ k, b = m.a k ∧ o b = o₁ k) ∨ (b ≠ 0 ∧ o b = 0) := by
    by_cases z : b = 0
    · exact .inl ⟨z, by ext; simp [o, z, (m.ne _).symm]⟩
    by_cases e : ∃ k, b = m.a k
    · obtain ⟨k, rfl⟩ := e
      exact .inr (.inl ⟨k, rfl, by ext; simp [-Fintype.sum_option, o, z, m.indep.injective.eq_iff]⟩)
    · exact .inr (.inr ⟨z, by ext; simp [o, z, not_exists.1 e]⟩)
  have half (k) (j : ℝ) (x : κ → ℝ) : q * (q - c k ⬝ᵥ x / u) - 1 ≤ j ↔ (q - (j + 1) / q) * u ≤ c k ⬝ᵥ x := by
    rw [← le_div_iff₀ hu, sub_le_iff_le_add, ← le_div_iff₀' hq', sub_le_comm]
  have i₁ (k) : Integrable (fun x => (1 + (c k ⬝ᵥ x / u) ^ 2) / q) (gauss r) :=
    ((integrable_const 1).add (sq_eq W.toSystem hr (c k) u).1).div_const _
  have i₂ := integrable_finsetSum univ fun k _ => i₁ k
  have call := call_eq W.toSystem hr (∑ k, c k) u θ'
  refine (ch.loc_le (f := fun a => o (cls a)) (δ := q * (err / u)) K hΔ ok reg (fun a x => ?_) (fun a j => ?_)
    ((call.1.add i₂).const_mul (unit ℓ ι n s)) (fun x => ?_) fun a j => ?_).trans ?_
  · simp only [grid]; push_cast; rw [← hN]
    obtain ⟨-, e⟩ | ⟨k, -, e⟩ | ⟨-, e⟩ := cases (cls a) <;> rw [e]
    · simp only [o₀]; split_ifs <;> nlinarith [mul_pos hq' hq']
    · exact (min_le_left _ _).trans (by nlinarith [mul_pos hq' hq'])
    · rw [Pi.zero_apply]; positivity
  · obtain ⟨-, e⟩ | ⟨k, -, e⟩ | ⟨-, e⟩ := cases (cls a) <;> rw [e]
    · convert (nT.inter (E.nice_const (q * (N * q + θ) ≤ j))).union (nT.compl.inter (E.nice_const (q * (N * q + θ + η) ≤ j))) using 1
      ext x; by_cases h : x ∈ T <;> simp [o₀, h]
    · simp only [o₁, min_le_iff, half, Set.ofPred_or]; exact (E.nice_const _).union (E.nice_half _ _)
    · exact E.nice_const ((0 : ℝ) ≤ j)
  · refine max_le ?_ (mul_nonneg un.le (add_nonneg (le_max_right _ _) (sum_nonneg fun _ _ => by positivity)))
    have e : ∑ b, o b x = o₀ x + ∑ k, o₁ k x := by
      simp only [o, sum_add_distrib]; rw [sum_comm]; simp [-Fintype.sum_option]
    have le := sum_le_sum fun k (_ : k ∈ univ) => order_le hq' (c k ⬝ᵥ x / u)
    rw [← mul_sum, ← le_div_iff₀' hq', sum_sub_distrib, sum_sub_distrib, ← sum_div, ← sum_dotProduct, sum_const, card_univ,
      Fintype.card_option, nsmul_eq_mul, Nat.cast_succ, ← hN] at le
    simp only [grid]
    rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hD.ne'), div_mul_eq_mul_div, sum_cls hn (o · x), e, ← hN, mul_div_assoc, add_div,
      mul_div_cancel_left₀ _ hq'.ne', mul_comm _ (unit ..), ← mul_sub, Pi.add_apply]
    exact mul_le_mul_of_nonneg_left (by linarith [hT x]) un.le
  · have nice : E.Nice {x | o (cls a) x ≤ j} := by
      obtain ⟨-, e⟩ | ⟨k, -, e⟩ | ⟨-, e⟩ := cases (cls a) <;> rw [e]
      · convert (nT.inter (E.nice_const (q * (N * q + θ) ≤ j))).union (nT.compl.inter (E.nice_const (q * (N * q + θ + η) ≤ j))) using 1
        ext x; by_cases h : x ∈ T <;> simp [o₀, h]
      · simp only [o₁, min_le_iff, half, Set.ofPred_or]; exact (E.nice_const _).union (E.nice_half _ _)
      · exact E.nice_const ((0 : ℝ) ≤ j)
    have easy {Q} (h : Q ≤ E.ev {x | o (cls a) x ≤ j}) :
        grGap M (fun k => f.sub (E.ev (C k))) (f.sub Q) (f.sub (E.ev {x | o (cls a) x ≤ j})) ≤ q * (err / u) :=
      (grGap_of_le (mono h)).trans_le (by positivity)
    have all {Q} (h : ∀ x, o (cls a) x ≤ j) : Q ≤ E.ev {x | o (cls a) x ≤ j} := by simp [h]
    obtain ⟨z, e⟩ | ⟨k, z, e⟩ | ⟨-, e⟩ := cases (cls a)
    · refine easy ?_
      simp only [cond, eq_true z, ↓reduceIte, ← hN, div_lt_iff₀' hq']
      split_ifs with p p'
      · exact (W.mapM (γ V a)).bot.trans_le bot_le
      · rw [eT]; exact E.mono nT.1 nice.1 fun x h => by simpa [e, o₀, h] using p
      · exact all fun x => by simp only [e, o₀]; split_ifs <;> linarith
    · by_cases lt : j < 2 * q ^ 2
      swap
      · exact easy (all fun x => by rw [e]; exact (min_le_left _ _).trans (by exact_mod_cast not_lt.1 lt))
      have hj : ((j : ℝ) + 1) / q ≤ 2 * q := by rw [div_le_iff₀ hq', mul_assoc, ← sq]; exact_mod_cast lt
      have b := (mul_gradedGap_le_gradedFlagDist ((W.R ω Δ).move (γ V a) ((W.R ω Δ).oplus (f.flag y) 0)) ((W.R ω Δ).chart r (c k))
        (s := (q - (j + 1) / q) * u) (t := (q - j / q) * u) (by gcongr; linarith) (by gcongr; simp)
        (mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) hu.le)).trans
        (gr ((W.R ω Δ).total_eq _) ((W.R ω Δ).chart r ρ) (fun t => by rw [← f.flag_chart hr, f.cut_flag]; exact f.len_sub _) _ _)
      have d := (d1_le_dist _ _).trans (ramp _ f k (fun k => (a k).val) (f.flag y) (congrFun z))
      rw [← hγ] at d
      rw [show ((q : ℝ) - j / q) * u - (q - (j + 1) / q) * u = u / q by ring, ← le_div_iff₀' (by positivity)] at b
      rw [eC]
      refine (grGap_mono (le_of_eq ?_) ?_).trans (b.trans ?_)
      · simp only [cond, z, m.ne, ↓reduceIte, lt, exists_apply_eq_apply', and_self]
        rw [System.cut_move, System.cut_oplus_zero, f.cut_flag, f.sub_map, f.sub_inl]
      · rw [← f.flag_chart hr, f.cut_flag, E.cut_eq]
        exact mono (E.mono (measurable_half _ _) nice.1 fun x h => by rw [e]; exact min_le_of_right_le ((half k j x).2 h))
      · rw [div_div_eq_mul_div, mul_comm, mul_div_assoc]; gcongr; simp only [err]; linarith
    · exact easy (all (by simp [e]))
  · have neg : ‖W.chart r (∑ k, c k)‖ ^ 2 = ‖W.quot (big ι D)‖ ^ 2 := by
      rw [hΛ, W.size_chart_sq hr, W.size_chart_sq hr]; simp only [Pi.neg_apply, neg_sq]
    rw [integral_const_mul, integral_add' call.1 i₂, call.2, neg, integral_finsetSum _ fun k _ => i₁ k, mul_add _ (_ + _)]
    refine add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) un.le) (le_of_eq ?_)
    · refine (sum_le_sum (g := fun _ => (1 + ‖W.quot (big ι D)‖ ^ 2 / u ^ 2) / q) fun k _ => ?_).trans_eq
        (by simp [N, mul_div_assoc])
      rw [integral_div, integral_add (integrable_const _) (sq_eq W.toSystem hr (c k) u).1, (sq_eq W.toSystem hr (c k) u).2]
      simp only [integral_const, probReal_univ, one_smul]
      gcongr (1 + ?_ / _) / _; exact hc k
    · simp only [grid, unit, N]; push_cast; field_simp

end UpperProof

open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped in
open AbelianMotives.Flags UpperProof Filter Topology MeasureTheory ProbabilityTheory in
instance upper (W : HeightedPlaceSystem) : Upper W where
  le {I ℓ} _ ι _ _ Y θ η ε hη hε := by
    have σ0 : 0 ≤ Y.σ ι := mul_nonneg (by positivity) Y.var_pos.le
    have v : Tendsto (fun i => ‖Y.bigΛ ι i‖ ^ 2 / √(I.U i) ^ 2) I.𝒰 (𝓝 (Y.σ ι)) := by
      refine (Y.size.tendsto.const_mul _).congr fun i => ?_
      rw [Coeff.bigΛ, W.size_quot_sq, I.sq_sqrt, AddSubgroup.index_prod, AddSubgroup.index_pi, Finset.prod_const, ← pow_succ']
      simp [mul_div_assoc]
    obtain ⟨r, co⟩ := Y.coords
    have kill (i) (x : Y.V i) : ℓ ^ Y.n i • x = 0 := by
      obtain ⟨e, -⟩ := co i
      exact e.injective (by rw [map_nsmul, map_zero]; ext k; rw [Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_self]; simp)
    have ne : ∀ᶠ i in I.𝒰, Y.n i ≠ 0 := by
      filter_upwards [(Y.size.tendsto_atTop Y.var_pos).eventually_gt_atTop 1] with i h z
      have : Y.D i = ⊤ := top_unique fun x _ => by rw [show x = 0 by simpa [z] using kill i x]; exact zero_mem _
      simp [this] at h
    filter_upwards [eventually_gt_atTop 0, tendsto_natCast_atTop_atTop.eventually_ge_atTop (θ + η),
      (tendsto_const_div_atTop_nhds_zero_nat ((Fintype.card ι + 1) * (1 + Y.σ ι))).eventually_lt_const hε] with q hq hθ small T ω Δ reg opp
    have err : Tendsto (fun i => ‖((W.red (ω i) (Δ i)).flag (Y.y i)) + ((W.R (ω i) (Δ i)).quot (Y.D i))‖ / √(I.U i))
        I.𝒰 (𝓝 0) := by
      refine tendsto_order.2 ⟨fun a h => .of_forall fun i => h.trans_le (div_nonneg (GaussianFoundations.Flag.norm_nonneg _) (Real.sqrt_nonneg _)), fun a h => ?_⟩
      filter_upwards [opp (a ^ 2 / 2) (by positivity)] with i k
      rw [Coeff.Λ, ← (W.red (ω i) (Δ i)).size_flag, ← (W.red (ω i) (Δ i)).size_flag (W.quot _), System.Hom.flag_quot] at k
      rw [div_lt_iff₀ (I.sqrt_pos i)]
      refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
      rw [size_sq_coneAdd, mul_pow, I.sq_sqrt]
      linarith [mul_pos (pow_pos h 2) (I.U_pos i)]
    have lim := (((v.sqrt.sub_const √(Y.σ ι)).abs.mul_const (∫ x, |x| ∂gaussianReal 0 1)).add
      (((v.const_add 1).const_mul ((Fintype.card ι : ℝ) + 1)).div_const (q : ℝ))).add
      ((err.add (I.tendsto_sqrt.const_div_atTop 3)).const_mul ((ℓ : ℝ) ^ Fintype.card ι * (2 * (Fintype.card ι + 1) * q ^ 2)))
    filter_upwards [ne, reg, lim.eventually_lt_const (u := ε) (by simpa using small)] with i ne reg lt
    rw [← add_div] at lt
    have hℓ : (0 : ℝ) < ℓ := Nat.cast_pos.2 (NeZero.pos ℓ)
    have un : 0 < unit ℓ ι (Y.n i) (T.s i) := by have := T.s_pos i; unfold unit; positivity
    have key {P θ'} (h : P = ⊤ ∧ θ' = θ ∨ P = step W (Y.bigΛ ι) (-θ) i ∧ θ' = θ + η) :
        T.sol q θ η i (ω i) (Δ i) P ≤ r₀ (Y.σ ι) θ' + ε := by
      refine ((div_le_iff₀' un).2 (sol_le ne (kill i) (T.K i) (Fintype.card_pos.trans_le (T.card_le i)) (T.m i) (T.s_pos i)
        (I.sqrt_pos i) hq hη hθ reg.1 reg.2 (Y.y i) (Y.D i) h)).trans ?_
      rw [show W.quot (big ι (Y.D i)) = Y.bigΛ ι i from rfl]
      linarith [r₀_le (v := ‖Y.bigΛ ι i‖ ^ 2 / √(I.U i) ^ 2) σ0 (by positivity) θ']
    exact ⟨key (.inl ⟨rfl, rfl⟩), key (.inr ⟨rfl, rfl⟩)⟩

end ShtukaTheory.Theta

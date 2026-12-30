import Gln.GaussianModel.TensorProducts.CutsAndConvexity.Detection
import Gln.GaussianModel.TensorProducts.CutsAndConvexity.BinaryDigits
import Gln.GaussianModel.TensorProducts.CutsAndConvexity.EntryTime

noncomputable section
namespace GaussianTensorProducts
open Grand Grand.𝔸 Grand.Limit Real Ages Theory Finset

variable {I P ι : Type} {r : I → ℕ} [Fintype I] [Setting I r P] {R Q B K δ : ι → ℝ} {𝒯 : Theory R P} {n : ℕ} {c : ι → P → Chain n}
  {x H U V θ a : ι → P → ℝ} {N : ι → ℕ} {φ : ι → (Fin n → 𝔸) → ℝ} {ψ : ι → Test (Fin n) ℝ}

namespace Ages

def total (c : Chain n) (x : ℝ) (φ : (Fin n → 𝔸) → ℝ) : ℝ := ∑' u, φ (located c u) * if 0 < ageOf c x u then 1 else 0

theorem IsCleanCutAtScale.cell (h : IsCleanCutAtScale 𝒯 c K x H) {i p} (m : p ∈ 𝒯.good i) (e : Euc (Fin n)) :
    ∃ u, ∀ φ : (Fin n → 𝔸) → ℝ, (∀ v, φ v ≠ 0 → 2 * K i * ‖real v - e‖ ≤ 1) → ages (c i p) (x i p) φ = φ (located (c i p) u) * ageOf (c i p) (x i p) u ∧
      total (c i p) (x i p) φ = φ (located (c i p) u) * if 0 < ageOf (c i p) (x i p) u then 1 else 0 := by
  obtain ⟨u, only⟩ : ∃ u, ∀ u', 0 < ageOf (c i p) (x i p) u' ∧ 2 * K i * ‖u' - e‖ ≤ 1 → u' = u := by
    by_cases ex : ∃ u, 0 < ageOf (c i p) (x i p) u ∧ 2 * K i * ‖u - e‖ ≤ 1
    exacts [ex.imp fun _ a _ b => h.eq m b.1 a.1 e b.2 a.2, ⟨0, fun u a => (ex ⟨u, a⟩).elim⟩]
  refine ⟨u, fun φ s => ?_⟩
  have (u') (a : 0 < ageOf (c i p) (x i p) u') (z : φ (located (c i p) u') ≠ 0) := only u' ⟨a, by simpa using s _ z⟩
  exact ⟨ages_eq_single this, tsum_eq_single u fun u' _ => by grind⟩

theorem Swaps.extend (h : Swaps 𝒯 V θ a x) (s : 𝒯.Slim U) (g : 𝒯.Good a) (g' : 𝒯.Good x) (z : ∀ i p, 0 ≤ a i p)
    (e : ∀ i, ∀ p ∈ 𝒯.good i, U i p = V i p ∨ θ i p = 0 ∧ a i p = 0) : Swaps 𝒯 U θ a x := by
  have same : 𝒯.Null fun i => (cut (U i) - cut (V i)) * lab fun p => θ i p := .of_zero (by tame) fun i p m t => by
    obtain e | e := e i p m <;> simp [cut_apply, e]
  refine ⟨((IsTest.congr_null (Y := fun i => cut (V i) * lab fun p => θ i p) h.1 (Null.zero.congr fun i => ?_)).of_lives s
    (.of_tame (S := fun i => {p | U i p = V i p}) h.1.tame fun i p m ne t => by simp [(e i p m).resolve_left ne]) fun _ _ _ => Eq.le).congr_null
      ((same.neg.mul_left (.cut s)).congr fun i => ?_), ((h.2.add (((Lives.layer s h.1.slim).mul (.dv g fun i p _ => z i p)).null fun i p m k =>
        k.2 ((e i p m).resolve_left k.1).2)).sub (same.mul (.dv g'))).congr fun i => by ring⟩
  · linear_combination (lab fun p => θ i p) * cut_mul_self (V i)
  linear_combination -(lab fun p => θ i p) * cut_mul_self (U i)

theorem Parent.null {y W} (h : Parent 𝒯 c K W y) (back : 𝒯.Slim fun i p => y i p - x i p) {e : ι → Euc (Fin n)} (le : ∀ i, ‖e i‖ ≤ W i) {M : ι → ℝ} (hM : Bounded R M)
    (fine : ∀ i, 4 * K i * big (R i) ≤ M i) (s : 𝒯.Slim U)
    (old : ∀ i, ∀ p ∈ 𝒯.good i, 0 < U i p → ∃ u, 0 < ageOf (c i p) (x i p) u ∧ M i * ‖u - e i‖ ≤ 1) :
    𝒯.Null fun i => cut (U i) * (dv (fun p => ages (c i p) (x i p) (hat (M i) (e i))) - dv (x i)) := by
  have t := h.timely
  have four (i) : 4 * K i ≤ M i := by nlinarith [fine i, t.pos i, one_le_big (R i)]
  have rough : 𝒯.Rough c (fun i => W i + 1 / 2) _ := rough_hat hM (e := e) (fun i => by linarith [four i, t.one_le i]) (by simpa)
  have cx := h.isCut back h.bounded fun _ => le_rfl
  have gy := (t.good_ages_of_tentFunction (.sub .zero h.good) h.bounded h.wide rough).sub h.good
  obtain ⟨F, gF, cF, -, minus⟩ := cx.good.exists_good_cvx_add_sub
  have t' : IsCleanCutAtScale 𝒯 c K x F := { t with clean m := (t.clean m).mono le_rfl (sub_nonneg.1 (back.nonneg _ _ m)), anchor := cF, cvx := minus }
  have cell (i v) (z : hat (M i) (e i) v ≠ 0) : 2 * K i * ‖real v - e i‖ ≤ 1 := by nlinarith [of_hat z, four i, norm_nonneg (real v - e i)]
  have age {i p} (m : p ∈ 𝒯.good i) (u) : ageOf (c i p) (x i p) u = max (ageOf (c i p) (y i p) u - (y i p - x i p)) 0 := by
    rw [← ageOf_sub (back.nonneg i p m), sub_sub_cancel]
  have later {i p u} (m : p ∈ 𝒯.good i) (a : 0 < ageOf (c i p) (x i p) u) : 0 < ageOf (c i p) (y i p) u := by
    have := back.nonneg i p m; rw [age m] at a; grind only [max_def]
  obtain ⟨Y, cv, size, near⟩ := (t.convex_add_ages_of_cell rough (h.bounded.add (.const _)) (fun _ _ => ⟨hat_nonneg, hat_le_one⟩) e cell).congr
    (v := fun i p => ages (c i p) (y i p) (hat (M i) (e i)) - y i p) fun _ _ _ => by ring
  obtain ⟨G, unit, size', δ, d, value⟩ := t.exists_unit (h.bounded.of_nonneg (fun _ => norm_nonneg _) le)
  have flat : 𝒯.IsFlat U Y := .of_concave (.of_dominates (gy.near near.symm) size (cv · |>.dominates) size) cv (fun i => .of_unit (unit i)) size' <|
    ((IsNegligibleAtGoodPlaces.abs near).add (idle d.abs)).of_le fun i p m => by
      have := majorant_pos p
      rw [abs_of_nonneg (by positivity), abs_of_nonneg (a := _ + _ * _) (by positivity)]
      obtain z | z := (s.nonneg i p m).eq_or_lt'
      · exact min_le_of_left_le (by rw [z, abs_zero]; positivity)
      obtain ⟨u, a, l⟩ := old i p m z
      dsimp only
      grw [min_le_right, ← le_abs_self (δ i), ← value i p m u (later m a) (by nlinarith [fine i, norm_nonneg (u - e i)]), t.ages_hat m (later m a) (four i) l,
        add_comm |_|, ← abs_sub]
      exact le_of_eq (congrArg abs (by ring))
  refine ((Null.flat s ⟨Y, flat, near⟩).add (((Lives.cut s).mul (.dv (((cx.good_ages' rough).sub cx.good).sub gy) fun i p m => ?_)).null
    fun i p m k => k.2 ?_)).congr fun i => by simp only [divisor_sub₂]; ring
  · obtain ⟨u, eq⟩ := t.cell m (e i)
    have : _ ≤ ages (c i p) (x i p) (hat (M i) (e i)) := (t'.summable rough m).le_tsum u fun _ _ => mul_nonneg hat_nonneg (ageOf_nonneg ..)
    rw [(eq _ (cell i)).1]
    linarith [mul_le_mul_of_nonneg_left ((le_max_left ..).trans (age m u).ge) (hat_nonneg (k := M i) (e := e i) (v := located (c i p) u)),
      mul_le_of_le_one_left (back.nonneg i p m) (hat_le_one (k := M i) (e := e i) (v := located (c i p) u))]
  obtain ⟨u, a, l⟩ := old i p m k.1
  rw [t.ages_hat m (later m a) (four i) l, t'.ages_hat m a (four i) l]
  rw [age m] at a ⊢; grind only [max_def]

theorem swaps_of_nonneg (h : 𝒯.IsCut c Q x) (k : 𝒯.Rough c Q φ) (z : ∀ i v, 0 ≤ φ i v) (b : Bounded R B) (B0 : ∀ i, 0 ≤ B i) (s : 𝒯.Slim U)
    (old : ∀ i, ∀ p ∈ 𝒯.good i, ∀ u, 0 < ageOf (c i p) (x i p) u → φ i (located (c i p) u) ≠ 0 → U i p ≤ B i * ageOf (c i p) (x i p) u) :
    Swaps 𝒯 U (fun i p => total (c i p) (x i p) (φ i)) (fun i p => ages (c i p) (x i p) (φ i)) x := by
  obtain ⟨y, K, W, par, wide, back⟩ := h.exists_parent
  obtain ⟨F, -, cF, -, minus⟩ := h.good.exists_good_cvx_add_sub
  have t : IsCleanCutAtScale 𝒯 c K x F := { par.timely with clean m := (par.timely.clean m).mono le_rfl (sub_nonneg.1 (back.nonneg _ _ m)), anchor := cF, cvx := minus }
  obtain ⟨M, hM, fine⟩ : ∃ M : ι → ℝ, Bounded R M ∧ ∀ i, 4 * K i * big (R i) ≤ M i := ⟨_, by have := t.bounded; bounded, fun _ => le_rfl⟩
  have four (i) : 4 * K i ≤ M i := by nlinarith [fine i, t.pos i, one_le_big (R i)]
  clear cF minus
  wlog cell : ∃ e : ι → Euc (Fin n), ∀ i, ‖e i‖ ≤ Q i ∧ ∀ v, φ i v ≠ 0 → 2 * M i * ‖real v - e i‖ ≤ 1 generalizing ι
  · obtain ⟨S, net⟩ := exists_cells n h.bounded ((Bounded.const 4).mul hM) fun i => by linarith [t.pos i, four i]
    refine (Swaps.sum (w := fun i e p => total (c i p) (x i p) fun v => φ i v * share (4 * M i) (S i) e v)
      (u := fun i e p => ages (c i p) (x i p) fun v => φ i v * share (4 * M i) (S i) e v) s net.card
      (this (h.comp _) ((k.comp _).mul (net.lip ((Bounded.const 4).mul hM)) fun _ _ => abs_share_le) (fun _ _ => mul_nonneg (z ..) share_nonneg) (b.comp _) (B0 ·.1) (s.comp _)
        (fun e p m u a ne => old e.1 p m u a (left_ne_zero_of_mul ne)) _ _ _ ⟨par.1.comp _, par.2.comp _, par.3.comp _, par.4.comp _⟩ (wide ·.1) (back.comp _) _ (t.comp _) _
        (hM.comp _) (fine ·.1) (four ·.1) ⟨(·.2), fun e => ⟨net.le e.1 _ e.2.2, fun v ne => by linarith [of_hat (left_ne_zero_of_mul (right_ne_zero_of_mul ne))]⟩⟩)).near
          h.good .zero (fun i p m _ => ?_) ((Null.idle (.of_zero fun i p m => sub_eq_zero.2 (t.ages_share k net m id rfl).symm)).mul_left (.cut s))
    exact abs_nonpos_iff.2 (sub_eq_zero.2 (t.ages_share k net m (fun a => if 0 < a then 1 else 0) (by simp)))
  choose e le supp using cell
  have big' : 𝒯.Rough c (fun i => Q i + 1 / 2) _ := rough_hat hM (e := e) (fun i => by linarith [four i, t.one_le i]) (by simpa)
  have small : 𝒯.Rough c (fun i => Q i + 1 / 2) _ := rough_hat ((Bounded.const 2).mul hM) (e := e) (fun i => by linarith [four i, t.one_le i]) (by simpa)
  have c₀ (i v) (z : φ i v ≠ 0) : 2 * K i * ‖real v - e i‖ ≤ 1 := by nlinarith [supp i v z, four i, norm_nonneg (real v - e i)]
  have c₁ (i v) (z : hat (2 * M i) (e i) v ≠ 0) : 2 * K i * ‖real v - e i‖ ≤ 1 := by nlinarith [of_hat z, four i, norm_nonneg (real v - e i)]
  have c₂ (i v) (z : hat (M i) (e i) v ≠ 0) : 2 * K i * ‖real v - e i‖ ≤ 1 := by nlinarith [of_hat z, four i, norm_nonneg (real v - e i)]
  have map {i p} (m : p ∈ 𝒯.good i) (f : ℝ → ℝ) :
      (ages (c i p) (x i p) fun v => hat (M i) (e i) v * f (φ i v)) = f (total (c i p) (x i p) (φ i)) * ages (c i p) (x i p) (hat (M i) (e i)) := by
    obtain ⟨u, eq⟩ := t.cell m (e i)
    rw [(eq (fun v => hat (M i) (e i) v * f (φ i v)) fun v z => c₂ i v (left_ne_zero_of_mul z)).1, (eq _ (c₂ i)).1, (eq _ (c₀ i)).2]
    obtain a | a := (ageOf_nonneg (c i p) (x i p) u).eq_or_lt' <;> simp [a]; ring
  have eq {i p} (m : p ∈ 𝒯.good i) : ages (c i p) (x i p) (φ i) = total (c i p) (x i p) (φ i) * ages (c i p) (x i p) (hat (M i) (e i)) := by
    refine .trans (congrArg _ (funext fun v => ?_)) (map m id)
    by_cases z : φ i v = 0; exacts [by simp [z], by rw [hat_eq_one (by linarith [supp i v z]), one_mul, id]]
  obtain ⟨A, hA, A1, bound⟩ := k.bound
  have slim := s.min_good ((h.good_ages' small).const_mul b) fun i _ _ => mul_nonneg (B0 i) (ages_nonneg fun _ => hat_nonneg)
  have detect : Detects 𝒯 (fun i => exp (-big (R i))) (fun i p => total (c i p) (x i p) (φ i)) fun i p => ages (c i p) (x i p) (hat (M i) (e i)) := by
    classical
    intro κ j S
    let f (k t) := if (S k).Nonempty then max (1 - exp (big (R (j k))) * Metric.infDist t (S k)) 0 else 0
    have f0 (k t) : 0 ≤ f k t := by positivity
    have f1 (k t) : f k t ≤ 1 := by unfold f; split_ifs <;> simp [exp_pos, Metric.infDist_nonneg]
    refine ⟨_, (h.comp j).good_ages' ((big'.comp j).mul (χ := fun k v => f k (φ (j k) v)) ((k.lip.comp j).of_le (huge_exp Bounded.self.big) fun k u v => ?_)
      fun _ _ => (abs_of_nonneg (f0 ..)).trans_le (f1 ..)), fun k p m => ?_⟩
    · unfold f; split_ifs
      · grw [abs_max_sub_max_le_abs, sub_sub_sub_cancel_left, ← mul_sub, abs_mul, abs_exp, ← dist_eq, (Metric.lipschitz_infDist_pt (S k)).dist_le_mul, dist_comm]
        simp [dist_eq]
      simp [exp_pos]
    have a0 := ages_nonneg (c := c (j k) p) (x := x (j k) p) (φ := hat (M (j k)) (e (j k))) fun _ => hat_nonneg
    dsimp only; rw [map m]
    refine ⟨mul_nonneg (f0 ..) a0, mul_le_of_le_one_left a0 (f1 ..), fun mem => by simp [f, Set.nonempty_of_mem mem, Metric.infDist_zero_of_mem mem], fun z => ?_⟩
    obtain ⟨ne, l⟩ := ite_ne_right_iff.1 (left_ne_zero_of_mul z)
    exact ((Metric.infDist_lt_iff ne).1 (by rw [exp_neg, ← one_div, lt_div_iff₀' (exp_pos _)]; simpa using l)).imp fun _ => .imp_right le_of_lt
  have main := (detect.swaps slim (h.good_ages' big') b B0 (negligible_exp R) (fun _ => le_rfl) hA fun i p m => by
    obtain ⟨u, eq⟩ := t.cell m (e i)
    have := B0 i
    have := ageOf_nonneg (c i p) (x i p) u
    rw [(eq _ (c₁ i)).1, (eq _ (c₂ i)).1, (eq _ (c₀ i)).2]
    exact ⟨min_le_of_right_le (by unfold hat; gcongr; linarith [four i, t.pos i]), fun _ => by
      split_ifs <;> simp [z, le_of_abs_le (bound ..), zero_le_one.trans (A1 i)]⟩).2 ((h.good_ages k).congr fun _ _ => eq)
  have flat := par.null back (fun i => (le i).trans (wide i)) hM fine slim fun i p m pos => by
    obtain ⟨u, eq⟩ := t.cell m (e i)
    obtain ⟨x, y⟩ := mul_ne_zero_iff.1 ((eq _ (c₁ i)).1 ▸ right_ne_zero_of_mul (lt_min_iff.1 pos).2.ne')
    exact ⟨u, (ageOf_nonneg ..).lt_of_ne' y, by have := of_hat x; rw [real_located] at this; linarith⟩
  refine Swaps.extend ⟨main.1, ((main.2.add (flat.mul main.1.tame)).add ((Null.near (.of_eq fun _ _ => eq)).mul_left (.cut slim))).congr fun i => ?_⟩ s
    (h.good_ages k) h.good (fun i _ => ages_nonneg (z i)) fun i p m => ?_
  · rw [mul_mul_mul_comm, cut_mul_self]; ring
  obtain ⟨u, val⟩ := t.cell m (e i)
  rw [eq m, (val _ (c₀ i)).2, (val _ (c₁ i)).1]
  by_cases a : 0 < ageOf (c i p) (x i p) u; swap; simp [a]
  by_cases z : φ i (located (c i p) u) = 0; simp [z]
  exact .inl (by rw [hat_eq_one (supp i _ z), one_mul, min_eq_left (old i p m u a z)])

theorem swaps (h : 𝒯.IsCut c Q x) (k : 𝒯.Rough c Q φ) (b : Bounded R B) (s : 𝒯.Slim U)
    (old : ∀ i, ∀ p ∈ 𝒯.good i, 0 < U i p → ∀ u, 0 < ageOf (c i p) (x i p) u → φ i (located (c i p) u) ≠ 0 → U i p ≤ B i * ageOf (c i p) (x i p) u) :
    Swaps 𝒯 U (fun i p => total (c i p) (x i p) (φ i)) (fun i p => ages (c i p) (x i p) (φ i)) x := by
  obtain ⟨K, H, t, -⟩ := h.exists_timely
  have rough (a : ℝ) : 𝒯.Rough c Q fun i v => max (a * φ i v) 0 := by simpa using (k.const_mul (.const a)).max (k.const_mul (.const 0))
  have part (a) := swaps_of_nonneg h (rough a) (by simp) b.abs (by simp) s fun i p m u pos ne => (le_or_gt _ 0).elim (·.trans (by positivity)) fun z =>
    (old i p m z u pos fun e => by simp [e] at ne).trans (by grw [← le_abs_self])
  have sum {i p} (m : p ∈ 𝒯.good i) (f : ℝ → ℝ) (z : f 0 = 0) : ∑' u, max (1 * φ i (located (c i p) u)) 0 * f (ageOf (c i p) (x i p) u) +
      -1 * ∑' u, max (-1 * φ i (located (c i p) u)) 0 * f (ageOf (c i p) (x i p) u) = ∑' u, φ i (located (c i p) u) * f (ageOf (c i p) (x i p) u) := by
    have := fun a => (t.clean m).summable_mul (inv_pos.2 (t.pos i)) ((rough a).support (i := i)) f z
    rw [neg_one_mul, ← sub_eq_add_neg, ← (this 1).tsum_sub (this _)]; simp [← sub_mul]
  exact ((part 1).add ((part (-1)).const_mul (.const (-1)))).near h.good .zero
    (fun i p m _ => abs_nonpos_iff.2 (sub_eq_zero.2 (sum m (fun a => if 0 < a then 1 else 0) (by simp))))
    ((Null.idle (.of_zero fun i p m => sub_eq_zero.2 (sum m id rfl).symm)).mul_left (.cut s))

theorem le_mul_of_le {U K t a : ℝ} (pos : 0 < U) (l : U ≤ K * t) (z : 0 ≤ t) (h : t ≤ a) : U ≤ K * a :=
  l.trans (mul_le_mul_of_nonneg_left h (pos_of_mul_pos_left (pos.trans_le l) z).le)

theorem exists_rough_le_mul_ageOf (h : 𝒯.IsCut c Q x) (k : 𝒯.Probes c Q ψ) (d : Negligible R δ)
    (old : ∀ i, ∀ p ∈ 𝒯.good i, 0 < U i p → ∃ t < x i p, U i p ≤ K i * (x i p - t) ∧ |θ i p - (c i p).mass 1 t (ψ i)| ≤ δ i ∧
      ∀ t' < x i p, ∀ v ∈ (c i p).group 1 t', δ i < |ψ i v| → (ψ i).level • real v ∈ points (c i p) t) :
    ∃ (φ : _) (ε : ι → ℝ), 𝒯.Rough c Q φ ∧ Negligible R ε ∧
      𝒯.Near (fun i p => (c i p).before 1 (x i p) (ψ i)) (fun i p => ψ i 0 * x i p + ages (c i p) (x i p) (φ i)) ∧
      ∀ i, ∀ p ∈ 𝒯.good i, 0 < U i p → |ψ i 0 + total (c i p) (x i p) (φ i) - θ i p| ≤ ε i ∧
        ∀ u, 0 < ageOf (c i p) (x i p) u → φ i (located (c i p) u) ≠ 0 → U i p ≤ K i * ageOf (c i p) (x i p) u := by
  obtain ⟨_, _, t, -⟩ := h.exists_timely
  obtain ⟨ε, e, pos, rough⟩ := exists_trimmed k d
  obtain ⟨near, η, hη, mass⟩ := t.near_before k.level k.seminorm rough e fun i v _ => abs_sub_trimmed (pos i).1 _ v
  refine ⟨_, _, rough, hη.add d, near, fun i p m z => ?_⟩
  obtain ⟨t, lt, le, value, old⟩ := old i p m z
  have o := h.sharp.off k.level m
  have key (u) (a : 0 < ageOf (c i p) (x i p) u) (ne : trimmed (ε i) (ψ i) (located (c i p) u) ≠ 0) : x i p - t ≤ ageOf (c i p) (x i p) u :=
    le_ageOf (ne_zero_of_ageOf a) (by
      simpa [← Nat.cast_smul_eq_nsmul ℚ] using old _ (sub_lt_self _ a) _ ((c i p).inv_smul_mem_group 1 o.sharp o.leg (located_mem_of_ageOf a).2) ((pos i).2.trans_lt (of_trimmed ne)))
  have := mass i p m t lt
  rw [show ∑' _, _ = total (c i p) (x i p) (trimmed (ε i) (ψ i)) from tsum_congr fun u => by have := key u; grind only] at this
  exact ⟨by rw [abs_le] at this value ⊢; constructor <;> linarith, fun u a ne => le_mul_of_le z le (sub_nonneg.2 lt.le) (key u a ne)⟩

end Ages

namespace Theory.IsCut
variable (h : 𝒯.IsCut c Q x)
include h

theorem label {k : ℕ} {w : ι → P → ℂ} (a : 𝒯.IsLevel c N) (b : Bounded R K) (s : 𝒯.Slim U)
    (lip : ∀ i, ∀ p ∈ 𝒯.good i, 0 < U i p → ‖w i p‖ ≤ K i ∧ ∃ t, U i p ≤ K i * (x i p - t) ∧ ∃ v : Fin k → Fin n → 𝔸,
      (∀ j, v j ∈ (c i p).group 1 t ∧ finite (v j) ∈ lattice (Fin n) 1 ∧ real (v j) ≠ 0 ∧ ‖real (v j)‖ + 1 ≤ Q i) ∧
      ∀ q ∈ 𝒯.good i, 0 < U i q → ∀ t' < x i q, ∀ ε, 0 < ε → ε ≤ exp (-K i) → (∀ j, ∃ u ∈ (c i q).group 1 t', Close (N i) ε u (v j)) →
        ‖w i q - w i p‖ ≤ exp (K i) * ε) : 𝒯.Label U w := by
  choose! bound t old v mem lip using lip
  have part (f : ℂ →+ ℝ) (le : ∀ z, |f z| ≤ ‖z‖) : 𝒯.Label U fun i p => f (w i p) := by
    refine Detects.label (fun κ e S => ?_) s (negligible_exp R) b fun i p m z => (le _).trans (bound i p m z)
    obtain ⟨D, slim, sees⟩ := (h.comp e).exists_detector (fun k => v (e k) '' {p | p ∈ 𝒯.good (e k) ∧ 0 < U (e k) p ∧ f (w (e k) p) ∈ S k}) (isLevel_comp a e)
      ((b.add Bounded.self.big).comp e) ((s.div_const (.inv_of_le one_pos fun i => one_le_big (K i)) fun _ => (big_pos _).le).comp e)
      fun k => Set.forall_mem_image.2 fun p m j => (mem _ p m.1 m.2.1 j).2
    refine ⟨_, slim.good.const_mul (b.big.comp e), fun k p m => ?_⟩
    obtain ⟨up, lo, near⟩ := sees k p m
    have pos := big_pos (K (e k))
    rw [le_div_iff₀' pos] at up
    have D0 := mul_nonneg pos.le (slim.nonneg k p m)
    refine ⟨D0, up, fun hS => up.antisymm ((le_or_gt _ 0).elim (·.trans D0) fun z => ?_), fun ne => ?_⟩
    · have K0 := (norm_nonneg _).trans (bound _ p m z)
      have := pos_of_mul_pos_right (z.trans_le (old _ p m z)) K0
      exact (div_le_iff₀' pos).1 ((le_min le_rfl (by grw [div_le_iff₀' pos, ← le_big, old _ p m z])).trans (lo _ _ ⟨p, ⟨m, z, hS⟩, rfl⟩ (mem _ p m z · |>.1)))
    have z := (slim.nonneg k p m).lt_of_ne' (right_ne_zero_of_mul ne)
    obtain ⟨_, ⟨q, ⟨mq, zq, hS⟩, rfl⟩, close⟩ := near z
    refine ⟨_, hS, ?_⟩
    grw [← map_sub, le, lip _ q mq zq p m ((mul_pos pos z).trans_le up) _ (sub_lt_self _ z) _ (exp_pos _) (by simp [(big_pos _).le]) close, ← exp_add]; simp
  simpa using (part Complex.reAddGroupHom Complex.abs_re_le_norm).add ((part Complex.imAddGroupHom Complex.abs_im_le_norm).mul (.const s (.const .I)))

theorem null_before (k : 𝒯.Probes c Q ψ) (b : Bounded R K) (d : Negligible R δ) (s : 𝒯.Slim U)
    (old : ∀ i, ∀ p ∈ 𝒯.good i, 0 < U i p → ∃ t < x i p, U i p ≤ K i * (x i p - t) ∧ |θ i p - (c i p).mass 1 t (ψ i)| ≤ δ i ∧
      ∀ t' < x i p, ∀ v ∈ (c i p).group 1 t', δ i < |ψ i v| → (ψ i).level • real v ∈ points (c i p) t) :
    𝒯.Label U (fun i p => θ i p) ∧
      𝒯.Null fun i => cut (U i) * (dv (fun p => (c i p).before 1 (x i p) (ψ i)) - lab (fun p => θ i p) * dv (x i)) := by
  obtain ⟨φ, ε, rough, e, near, old⟩ := exists_rough_le_mul_ageOf h k d old
  have := ((Swaps.const s ((k.seminorm 0).of_le fun i => (ψ i).norm_le_seminorm 0 0)).add (swaps h rough b s fun i p m z => (old i p m z).2)).near h.good e
    (fun i p m z => (old i p m z).1) ((Null.idle near).mul_left (.cut s))
  exact ⟨this.1, this.2⟩

theorem null_age (k : 𝒯.Rough c Q φ) (b : Bounded R K) (s : 𝒯.Slim U)
    (old : ∀ i, ∀ p ∈ 𝒯.good i, 0 < U i p → ∃ t < x i p, U i p ≤ K i * (x i p - t) ∧ ∃ v ∈ (c i p).group 1 t, finite v ∈ lattice (Fin n) 1 ∧ real v ≠ 0 ∧
      θ i p = φ i v ∧ ∀ t' < x i p, ∀ v' ∈ (c i p).group 1 t', finite v' ∈ lattice (Fin n) 1 → real v' ≠ 0 → φ i v' ≠ 0 → real v' = real v) :
    𝒯.Label U (fun i p => θ i p) ∧ 𝒯.Null fun i => cut (U i) * (dv (fun p => ages (c i p) (x i p) (φ i)) - lab (fun p => θ i p) * dv (x i)) := by
  choose! t lt le v gr int ne value only using old
  replace only {i p} (m z u) (a : 0 < ageOf (c i p) (x i p) u) (n : φ i (located (c i p) u) ≠ 0) : u = real (v i p) :=
    real_located.symm.trans (only i p m z _ (sub_lt_self _ a) _ (located_mem_of_ageOf a).2 (located_mem_of_ageOf a).1 (ne_zero_of_ageOf a) n)
  have age {i p} (m z) := le_ageOf (x := x i p) (ne i p m z) ⟨v i p, gr i p m z, rfl, int i p m z⟩
  obtain ⟨_, _, timely, -⟩ := h.exists_timely
  obtain ⟨N, _, lev, -, rough⟩ := id k
  have := (swaps h k b s fun i p m z u a n => le_mul_of_le z (le i p m z) (sub_nonneg.2 (lt i p m z).le) (only m z u a n ▸ age m z)).near (w' := θ) h.good .zero
    (fun i p m z => by
      rw [total, tsum_eq_single (real (v i p)) fun u _ => by have := only m z u; grind only, ite_eq_left ((sub_pos.2 (lt i p m z)).trans_le (age m z)),
        (rough i).eq ((h.sharp.off lev m).located (timely.clean m _ (lt i p m z)).1 (gr i p m z) (int i p m z) (ne i p m z)), value i p m z]; simp)
    ((Null.idle Near.refl).mul_left (.cut s))
  exact ⟨this.1, this.2⟩

end Theory.IsCut
end GaussianTensorProducts

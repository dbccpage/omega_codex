import Gln.GaussianModel.FormsAsCovers.MainTheorem.Tempered.NewtonSeries.Smoothing
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Tempered.NewtonSeries.Projection

noncomputable section

namespace FormsAsCovers.Summit.Tempered.Series

open Infinity Newton Tail Finset
open True.ResonantSeries (Scheme PartialSumsConverge DecaysGeometrically)
open scoped Polynomial

variable {n k : ℕ} {κ : Type} {Q : ℂ[X][X]} {t δ : ℝ}

def rest (G : FormOperator n) : FormOperator n := d₁ * G * d₂ + (G * d₂ - d₂ * G) * d₁

theorem rest_eq (G : FormOperator n) : rest G = d₁ * d₂ * G - hat G := by simp only [rest, hat]; noncomm_ring

theorem nice_smoother (ε L) : Nice 0 (smoother ε L : FormOperator n) ∧ Nice (-1) (homotopy ε L : FormOperator n) := by
  have k (δ : ℂ) : Nice (-1) (K₁ δ : FormOperator n) := by
    refine ⟨.K₁ δ, True.ResonantSeries.tail_kernel_mem_firm δ, K₁_of δ _ Capelli.ops_le_special (Capelli.mem_special.2 fun e a b ne => FormOperator.ext fun W x m => ?_) fun j i e =>
      Capelli.mul_special fun h d x _ => congr(tw e (($((right_K₁ δ ⟨h, d⟩).2.1 x)).mulVec (Pi.single j 1) i))⟩
    let B (v : Flat n) : FormOperator n := .of (fun W x => W (hop (δ • v) x))
      (fun W x m => (contDiffAt_comp_hop W δ (x, v) m).comp (f := fun x => (x, v)) x (by fun_prop)) (by simp) (by simp)
    have ap (v : Flat n) (W : Forms n) (x) (m : x ∈ dom n) : B v W x = W (hop (δ • v) x) := FormOperator.of_apply m
    have c (v : Flat n) := commute_apply (Capelli.mem_special.1 (Thom.pull_sym (B := B v) _ (.id ℂ _) (ap v)
      (fun _ => flatTranslate_mem_dom _) (fun γ => (right_K₁ δ γ).2.2 _) (by simp) (by simp)).1 e a b ne) W
    have s : SmoothFam (B · W) := fun z m => (contDiffAt_comp_hop W δ z m).congr_of_eventuallyEq
      (Filter.eventually_of_mem ((isOpen_dom.preimage continuous_fst).mem_nhds m) fun y => ap y.2 W y.1)
    rw [Module.End.mul_apply, s.op_integral (Thom.R_diffOps e a b) (newton n) (fun x m => by simp only [avg_apply _ _ _ m, ap _ _ x m]) x m]
    simp only [c, Module.End.mul_apply, avg_apply _ _ _ m, ap _ _ x m]
  induction L with
  | nil => exact ⟨.one, .zero⟩
  | cons d L h => exact ⟨(Nice.one.sub (k _).hat).mul h.1, h.2.add ((k _).mul h.1)⟩

theorem soft_spreads {c} {T : ℝ → FormOperator n} (s : Soft c T) : T ∈ spreads n := mild_spreads <| by
  induction s with
  | mono j φ b => convert mul_mem (pow_mem IsMild.radius.mem j) (mul_mem (IsMild.conv φ.kernel).mem (IsMild.op b.mem).mem) using 1; ext1; simp [smul_pow, mollify, -Complex.coe_smul]
  | zero => exact zero_mem _
  | add _ _ a b => exact add_mem a b

namespace ProjectedNewtonOperators

variable (N : ProjectedNewtonOperators n Q) (π : SmoothingParameters) (j : ℕ)

def G : FormOperator n := N.K + homotopy 1 π.weak * N.P 1 + ∑ i ∈ range j, (π.Psi (2 * 2 ^ i) * N.S (2 ^ i) + π.bridge (2 ^ i) * N.P (2 ^ i))

theorem nice : Nice (-1) (N.G π j) :=
  have s := nice_smoother (n := n)
  have l (R r) : Nice (-1) (π.link R r : FormOperator n) := ((s _ _).1.mul (s _ _).2).sub ((s _ _).2.mul (s _ _).1)
  (N.k.add ((s _ _).2.mul (N.p.nice 1 one_pos))).add (.sum _ fun i => ((s _ _).1.mul (N.s.nice _ (by positivity))).add (((l _ _).sub (l _ _)).mul (N.p.nice _ (by positivity))))

theorem hat_G : hat (N.G π j) = 1 - π.Psi (2 ^ j) * N.P (2 ^ j) := by
  have add (A B : FormOperator n) : hat (A + B) = hat A + hat B := by simp only [hat]; noncomm_ring
  have mul {R} (p : 0 < R) (A : FormOperator n) := (hat_mul (A := A) (N.comm R p).1 (N.comm R p).2).1
  induction j with
  | zero => simp [G, add, mul one_pos, N.hat_K, hat_homotopy, SmoothingParameters.Psi, sub_mul]
  | succ j h =>
    rw [G, sum_range_succ, ← add_assoc, ← G, add, h, add, mul (by positivity), π.hat_bridge, pow_succ', SmoothingParameters.Psi, SmoothingParameters.Psi, (hat_mul (d₁_smoother ..) (d₂_smoother ..)).2,
      N.hat_S _ (by positivity)]
    noncomm_ring

theorem nice_total : Nice 0 (1 + rest (N.G π j)) := rest_eq (N.G π j) ▸ Nice.one.add ((Nice.dd.mul (N.nice π j)).sub (N.nice π j).hat)

def scheme : Scheme n where
  op j := 1 + rest (N.G π j)
  fine j := (N.nice_total π j).1
  mem j := (N.nice_total π j).2.1
  fibre j b c _ p q := have k := (N.nice π j).1.ideal b c; by simpa [rest] using add_mem (d₁_ideal (k _ q)) (sub_mem (k _ (d₂_ideal p)) (d₂_ideal (k _ p)))

theorem d₁_op (W) : d₁ ((N.scheme π).op j W) = π.Psi (2 ^ j) (N.P (2 ^ j) (d₁ W)) := by
  simp [scheme, rest_eq, commute_apply (d₁_hat _)]; simp [hat_G]

theorem d₂_op (W) : d₂ ((N.scheme π).op j W) = π.Psi (2 ^ j) (N.P (2 ^ j) (d₂ W)) := by
  simp [scheme, rest_eq, commute_apply (d₂_hat _), d₂_d₁_apply]; simp [hat_G]

def inc (R : ℝ) : FormOperator n := rest (π.Psi (2 * R) * N.S R + π.bridge R * N.P R)

theorem op_succ (W) : (N.scheme π).op (j + 1) W - (N.scheme π).op j W = N.inc π (2 ^ j) W := by
  have (A B : FormOperator n) : 1 + rest (A + B) - (1 + rest A) = rest B := by simp only [rest]; noncomm_ring
  rw [inc, ← this (N.G π j)]; simp only [scheme, G, sum_range_succ, add_assoc, LinearMap.sub_apply]

theorem inc_spreads : N.inc π ∈ spreads n := by
  have s (f : ℝ → ℝ) := smoother_spreads (n := n) fun R => f R ^ π.e
  have l (f : ℝ → ℝ) := sub_mem (mul_mem (s f π.weak).1 (s id π.strong).2) (mul_mem (s f π.weak).2 (s id π.strong).1)
  have g := add_mem (mul_mem (s (2 * ·) π.weak).1 (soft_spreads N.s.soft)) (mul_mem (sub_mem (l id) (l (2 * ·))) (soft_spreads N.p.soft))
  have p := diff_spreads (ops_le (d₁_mem (n := n))); have q := diff_spreads (ops_le (d₂_mem (n := n)))
  exact add_mem (mul_mem (mul_mem p g) q) (mul_mem (sub_mem (mul_mem g q) (mul_mem q g)) p)

end ProjectedNewtonOperators

theorem isDegree_dyWedgeOperator {K} {V : Forms n} (g : IsDegree K V) (e) : IsDegree (K + 1) (dyWedgeOperator e V) := fun x s h => by
  rw [dyWedgeOperator, wedgeOp_apply, Finset.sum_apply]
  refine sum_eq_zero fun b _ => ?_
  by_cases y : idx e b ∈ s
  · simp [ExteriorFockSpace.wedge_apply, g x (s.erase (idx e b)) (by have := card_erase_add_one y; omega)]
  · simp [ExteriorFockSpace.wedge_apply, y]

theorem order_six {ht} {W : κ → Forms (k + 2)} (m : W ∈ tame ht κ) (s : ∀ i, Capelli.Slides (W i)) (g : ∀ i, IsDegree (2 * k + 2) (W i)) :
    In ht 6 fun i => dyWedgeOperator false (dyWedgeOperator true (d₁ (d₂ (W i)))) := by
  have dy (e : Bool) : (dyWedgeOperator e : FormOperator (k + 2)) = mul (detCoef.bar e) * keep (true, e) :=
    FormOperator.ext fun W x _ => by simp [dyWedgeOperator, wedgeOp_apply, keep, clOp_apply, clAt, cl, kept, smul_sum, mul_smul, -Fintype.sum_sum_type]
  have det (e : Bool) := (actsWithDegree_times_of_mem_steady (n := k + 2) (steady_base isBase_detCoef)).mul e
  convert ((many (j := 2) (d := 2 * k + 4) (tame_op m (mul_mem d₁_mem d₂_mem)) (fun i x s h => (g i).d₂.d₁ x s (by omega)) (by omega)).leaf
    fun i => (Fine.dd.leaf 0 _ (isLeafForm_iff.1 (s i).leaf)).2).op (j := 6) ((det false).mul (w := 0) (det true)) using 2
  simp only [dy, Module.End.mul_apply, keep, ← commute_apply (mul_clOp ..)]; rfl

theorem ProjectedNewtonOperators.settles (N : ProjectedNewtonOperators (k + 2) Q) {π q r} {W : κ → Forms (k + 2)} (w : ∀ i, W i ∈ within _ r) (f₀ : Smoothed π q δ (2 * k + 3) fun R i => rest (N.S R) (W i))
    (f₁ : Smoothed π q δ (2 * k + 3) fun R i => N.P R (d₁ (W i))) (f₂ : Smoothed π q δ (2 * k + 3) fun R i => N.P R (d₂ (W i)))
    (f₃ : Smoothed π q δ (2 * k + 3) fun R i => N.P R (d₁ (d₂ (W i)))) (f₄ : Smoothed π q δ (2 * k + 4) fun R i => N.P R (dyWedgeOperator false (dyWedgeOperator true (d₁ (d₂ (W i)))))) :
    PartialSumsConverge q (2⁻¹ - δ) fun j i => (N.scheme π).op j (W i) := by
  have last {V : κ → Forms (k + 2)} {d} (f : Smoothed π q δ d fun R i => N.P R (V i)) (w : ∀ i, V i ∈ within _ r) :
      DecaysGeometrically q (2⁻¹ - δ) d fun j i => π.Psi (2 ^ j) (N.P (2 ^ j) (V i)) := DecaysWithDerivatives.wanes (W := V) (T := π.Psi * N.P) (by simpa using (f 1 (.inl rfl) 1 le_rfl).1)
    (mul_mem (smoother_spreads (· ^ π.e) _).1 (soft_spreads N.p.soft)) w
  have p := diffOps_within (r := r) (ops_le (d₁_mem (n := k + 2))); have q := diffOps_within (r := r) (ops_le (d₂_mem (n := k + 2)))
  have dd (j V) : d₁ (d₂ ((N.scheme π).op j V)) = π.Psi (2 ^ j) (N.P (2 ^ j) (d₁ (d₂ V))) := by
    rw [N.d₂_op, SmoothingParameters.Psi, commute_apply (d₁_smoother ..), commute_apply (N.comm _ (pow_pos two_pos _)).1]
  refine ⟨?_, by simpa only [N.d₁_op] using! last f₁ fun i => p _ (w i), by simpa only [N.d₂_op] using! last f₂ fun i => q _ (w i),
    by simpa only [dd] using! last f₃ fun i => p _ (q _ (w i)), ?_⟩
  · replace f₁ := f₁ d₂ (by simp); replace f₂ := f₂ d₁ (by simp); replace f₃ := f₃ 1 (.inl rfl)
    simp only [N.op_succ]
    refine DecaysWithDerivatives.wanes (T := N.inc π) (((f₀ 1 (.inl rfl) 2 one_le_two).1.add ((((f₂ 1 le_rfl).2.sub (f₂ 2 one_le_two).2).sub ((f₃ 1 le_rfl).2.sub (f₃ 2 one_le_two).2)).sub
      ((f₁ 1 le_rfl).2.sub (f₁ 2 one_le_two).2))).congr fun R p i => ?_) (N.inc_spreads π) w
    simp [ProjectedNewtonOperators.inc, rest, SmoothingParameters.bridge, SmoothingParameters.Psi, d₂_d₁_apply, commute_apply (d₁_smoother ..), commute_apply (d₂_smoother ..)]; abel
  have (j : ℕ) (V) := commute_apply ((Fine.smoother ((2 ^ j) ^ π.e) π.weak).1.dy.mul_right (N.p.nice _ (pow_pos two_pos j)).1.dy) V
  simp only [Module.End.mul_apply] at this
  simpa only [dd, SmoothingParameters.Psi, this] using! last f₄ fun i => diffOps_within (dyWedgeOperator_diffOps _) _ (diffOps_within (dyWedgeOperator_diffOps _) _ (p _ (q _ (w i))))

theorem exists_settles (k q : ℕ) (one : Q.evalEval 0 0 = 1) (o : 0 ≤ t) (p : 0 < δ) (h : t < 1 - 2 * δ) {ε} (le : δ ≤ ε) :
    ∃ π : Scheme (k + 2), (∀ j, π.op j ∈ Capelli.special _) ∧ ∀ {κ : Type} {W : κ → Forms (k + 2)} {r}, W ∈ tame (xi t) κ → (∀ i, Capelli.Slides (W i)) →
      (∀ i, IsDegree (2 * k + 2) (W i)) → (∀ i, W i ∈ within _ r) → (∀ T ∈ steps (k + 2), Falls ε fun R i => project Q T R (W i)) →
      PartialSumsConverge q (2⁻¹ - δ) fun j i => π.op j (W i) := by
  obtain ⟨⟨N⟩, π, plan⟩ := And.intro (nonempty_projectedNewtonOperators (k + 2) one) (exists_smoothed_of_decaysWithDerivatives k q p (by linarith))
  refine ⟨N.scheme π, fun j => (N.nice_total π j).2.2, fun {κ W r} m s g w falls => ?_⟩
  obtain ⟨a, b⟩ := source_order m s g
  have i₁ : (d₁ : FormOperator (k + 2)) = d₁ ∨ (d₁ : FormOperator (k + 2)) = d₂ := .inl rfl; have i₂ : (d₂ : FormOperator (k + 2)) = d₁ ∨ (d₂ : FormOperator (k + 2)) = d₂ := .inr rfl
  have low {c d T T' F} (im : Image Q c d T T') (f : Shape F) (mem : (F <| T ·) ∈ steps (k + 2)) : DecaysWithDerivatives 0 δ δ (2 * k + 3) fun R i => F (T' R) (W i) :=
    (decaysWithDerivatives_of_falls (falls _ mem) le).congr fun R p i => im.eq f R p _ (Submodule.mem_iSup_of_mem 0 (isLeafForm_iff.1 (s i).leaf))
  have deg {K V R} (p : 0 < R) (g : IsDegree K V) : IsDegree K (N.P R V) := g.op ((N.p.nice R p).1.scales _) (by simp)
  have each {V : κ → Forms (k + 2)} {l : ℤ} {K : ℕ} (v : In (xi t) l V) (g : ∀ i, IsDegree K (V i)) (le : K + 1 ≤ 2 * (k + 1) + l) :=
    plan (d := 2 * k + 3) (v.sharp (d := -l) N.p.soft o h) (fun R p i => deg p (g i)) (by rify at le; push_cast; linarith) (Nat.le_succ _)
  refine N.settles w ?_ (each a (g · |>.d₁) (by omega) (low N.p (.right i₁ .id) (by simp [steps]))) (each b (g · |>.d₂) (by omega) (low N.p (.right i₂ .id) (by simp [steps])))
    (each (b.op (j := 3) deg_d₁) (g · |>.d₂.d₁) (by omega) ((low N.p (.right i₂ (.left i₁ .id)) (by simp [steps])).congr fun R p i => commute_apply (N.comm R p).1 _)) ?_
  · refine plan (K := 2 * k + 2) (c := -1) (u := 1 - 2 * δ) ?_
      (fun R p i => (g i).op ((rest_eq (N.S R) ▸ (Fine.dd.mul (N.s.nice R p).1).sub (N.s.nice R p).1.hat).scales _) (by simp)) (by push_cast; linarith) (Nat.le_succ _)
      (low N.s ((Shape.right i₂ (.left i₁ .id)).add (.right i₁ (.sub (.right i₂ .id) (.left i₂ .id)))) (by simp [steps, rest]))
    simpa [rest, sub_eq_add_neg] using ((b.sharp (d := 0) N.s.soft o h).op (j := -1) deg_d₁).add
      (((a.op (j := 3) deg_d₂).sharp N.s.soft o h).add ((a.sharp (d := 0) N.s.soft o h).op deg_d₂.neg))
  have six := (order_six m s g).sharp (d := -6) N.p.soft o h
  have g R (p : 0 < R) i := deg p (isDegree_dyWedgeOperator (isDegree_dyWedgeOperator (g i).d₂.d₁ true) false)
  exact plan six g (by push_cast; linarith) le_rfl (decaysWithDerivatives_of_sharp six p.le g)

end FormsAsCovers.Summit.Tempered.Series

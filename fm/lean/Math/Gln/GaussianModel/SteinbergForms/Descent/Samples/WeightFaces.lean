import Gln.GaussianModel.SteinbergForms.Descent.Samples.TailsAndCentralRanks
import Gln.GaussianModel.SteinbergForms.Descent.WildLangton

noncomputable section

namespace SteinbergForms.Descent.Sample
open SteinbergRankThree.Picard.Slices Angles Angle Angle.Form Filter Topology Real Finset

variable {I : Type} [DecidableEq I] {C : Type 1} [Triangles C] {w : Weight I} {F G W : Form I} {J S : Finset I} {γ η : ℝ} {h n s : ℕ}

def pin (w : Weight I) (J S : Finset I) : Weight I := fun T => (if ∀ k ∈ J, k ∈ T ↔ k ∈ S then (w T).1 else 0, (w T).2)

theorem pin_insert (w : Weight I) (J S k) : pin w (insert k J) S = (pin w J S).face k (k ∈ S) := by
  funext T; simp only [pin, Weight.face, forall_mem_insert, ite_and, decide_eq_true_eq]

theorem stable_pin (s : w.IsStable) (J S) : (pin w J S).IsStable := by
  induction J using Finset.induction with
  | empty => convert s; funext T; simp [pin]
  | insert k J _ ih => rw [pin_insert]; exact stable_face ih ..

theorem on_mul (l : F.coins ⊆ J) (s : S ⊆ J) (d : Disjoint J W.coins) : (F.on S).mul W.weight J = (F + W).on S := by
  funext T
  rw [disjoint_left] at d
  simp only [on, weight, Weight.mul, F.congr (S := T ∩ J) (T := T) (by grind), W.congr (S := T \ J) (T := T) (by grind), add_log, Complex.add_re,
    Complex.add_im, exp_add, ite_zero_mul_ite_zero, add_coins]
  congr 2; rw [Angle.sdiff_eq_iff, Angle.sdiff_eq_iff]; simp only [subset_iff, eq_iff_iff, mem_inter, Finset.mem_sdiff, mem_union]; grind

section
variable [Fintype I] (K : Conditions I C)

theorem le_pins (s : w.IsStable) (J : Finset I) : K.σ w ≤ ∑ S ∈ J.powerset, K.σ (pin w J S) := by
  induction J using Finset.induction with
  | empty => simp [show pin w ∅ ∅ = w by funext T; simp [pin]]
  | insert k J n ih =>
    rw [sum_powerset_insert n, ← sum_add_distrib]
    refine ih.trans (sum_le_sum fun S m => ?_)
    have e : pin w J (insert k S) = pin w J S := by funext T; unfold pin; congr 2; grind
    simpa [pin_insert, e, notMem_mono (mem_powerset.1 m) n] using K.le_faces k (stable_pin s J S)

theorem h_stretch (s : w.IsStable) {t : ℝ} (p : 0 < t) (n : ℤ) (E) : (K.σ (w.stretch (t * Complex.I))).h (n * π) E = t * (K.σ w).h (n * π) E := by
  have key {θ} (z : sin θ = 0) : (K.σ (w.stretch (t * Complex.I))).χ θ E = t * (K.σ w).χ θ E := by
    have e : (cos θ + t * Complex.I * sin θ) * Complex.exp (-θ * Complex.I) = 1 := by
      rw [← Complex.ofReal_neg, Complex.exp_ofReal_mul_I]; simp only [sin_neg, cos_neg, z]; norm_num [-Complex.ofReal_cos]
      norm_cast; nlinarith [sin_sq_add_cos_sq θ]
    have := K.χ_stretch (ν := t * Complex.I) θ E s (by simpa)
    rw [e] at this; simpa using this
  simp only [Angles.h, key (sin_int_mul_pi n), key (θ := n * π + π) (by simp), mul_add]

theorem h_delta (R S : Finset I) (E) (n : ℤ) : (K.at (delta R) S).h (n * π) E = 0 := by
  have := h_stretch K (stable_on (stable_delta R) S) two_pos n E
  rw [show ((delta R).on S).stretch ((2 : ℝ) * Complex.I) = (delta R).on S from funext fun T => ?_] at this
  · rw [Conditions.at]; linarith
  have z : sin ((delta R).on S T).2 = 0 := by simp [on, sum_ite]
  simp only [Weight.stretch]; generalize (delta R).on S T = x at z
  have e : (cos x.2 + (2 : ℝ) * Complex.I * sin x.2) * Complex.exp (-x.2 * Complex.I) = 1 := by
    rw [← Complex.ofReal_neg, Complex.exp_ofReal_mul_I]; simp only [sin_neg, cos_neg, z]; norm_num [-Complex.ofReal_cos]
    norm_cast; nlinarith [sin_sq_add_cos_sq x.2]
  rw [e]; simp
end

theorem moves_step_add (p : 0 < η) (small : 4 * η < π) : ∀ᶠ γ in 𝓝[>] 0, ∀ {I : Type} [DecidableEq I] [Fintype I] {C : Type 1} [Triangles C] (K : Conditions I C)
    {h s n} (c : (Fin h × Fin s) × Fin n ↪ I) {W : Form I}, W.IsBlockProduct → Disjoint (univ.map c) W.coins → ∀ P S,
    (∀ k ∉ P, Moves (K.at (vertex c γ (insert k P) univ + W) S) (K.at (vertex c γ P univ + W) S) (-(4 * η)) (4 * η)) ∧
      ∀ T, ∀ b ∉ T, Moves (K.at (vertex c γ P (insert b T) + W) S) (K.at (vertex c γ P T + W) S) (-η) η := by
  have arg {f : ℝ → ℂ} (c : Continuous f) (z : f 0 = 2⁻¹) : ∀ᶠ γ in 𝓝[>] 0, |(f γ).arg| < η / 2 := nhdsWithin_le_nhds <|
    ((Complex.continuousAt_arg (.inl (by simp [z]))).comp' c.continuousAt).abs.eventually_lt_const (by simpa [z, Complex.arg_inv, pi_ne_zero.symm])
  have lo (γ : ℝ) (p : 0 < γ) : 1 ≤ (Complex.I - γ / bias γ).im := by simpa using (im_div_nonpos (τ := bias γ) ⟨p, p.le⟩).1
  filter_upwards [self_mem_nhdsWithin, arg continuous_bias bias_zero, arg (f := (1 - bias ·)) (by fun_prop) (by norm_num),
    eventually_turns (g := fun γ => Complex.I - γ / (bias γ - 1)) (by fun_prop (disch := simp)) (by fun_prop (disch := norm_num)) (by simp) (by simp) lo p,
    eventually_turns (by fun_prop (disch := simp)) continuousAt_const (by simp) rfl lo p,
    eventually_turns (g := fun γ => Complex.I - γ) continuousAt_const (by fun_prop) rfl (by simp) (by simp) p] with γ (q : 0 < γ) u v T₁ T₂ T₃
  intro I _ _ C _ K h s n c W hW dW P S
  have ok {J : Finset I} (k) (_ : k ∈ J) : 0 < (bias γ).im ∧ 0 ≤ γ := ⟨q, q.le⟩
  obtain ⟨_, _⟩ := abs_lt.1 u
  obtain ⟨_, _⟩ := abs_lt.1 v
  have dP : Disjoint (P.map c) W.coins := dW.mono_left (by simp)
  have join {G : Form I} {b} (H : G.IsBlockProduct) (sub : G.coins ⊆ P.map c) (d : Disjoint G.coins (part c P b)) :
    (G + W).IsBlockProduct ∧ Disjoint (G + W).coins (part c P b) := ⟨H.add hW (dP.mono_left sub), disjoint_union_left.2 ⟨d, (dP.mono_left (part_subset ..)).symm⟩⟩
  refine ⟨fun k nk => ?_, fun T b nb => ?_⟩
  · obtain ⟨G, H, sub, d, x, y⟩ := exists_rest c P (κ := fun _ => Complex.I) q (by simp) k.1.1
    obtain ⟨H, d⟩ := join H sub d
    obtain ⟨_, _, L⟩ := (H.good K).pencil ok d S
    have nP : c k ∉ P.map c := by simpa
    have x := x Complex.I
    rw [Function.update_eq_self] at x
    simp only [vertex_eq, mem_univ, ↓reduceIte, x, y k rfl]; rw [add_right_comm G, add_right_comm G _ W]
    exact (((mass_le_mass_heavy_insert (x := -(2 * η)) (y := 2 * η) ok one_pos (H.good K)
      (disjoint_insert_right.2 ⟨notMem_union.2 ⟨notMem_mono sub nP, disjoint_left.1 dW (by simp)⟩, d⟩) (notMem_mono (part_subset ..) nP)
      (fun _ q => (H.add (.heavy ok q) d).good K) (T₁.mono (by linarith) (by linarith)) (by linarith) (by linarith) (by linarith) S).2.1.trans
        (rot_moves _ _)).trans (L.moves T₂)).mono (by rw [Complex.log_im]; linarith) (by rw [Complex.log_im]; linarith)
  · obtain ⟨G, H, sub, d, x, -⟩ := exists_rest c P (κ := fun b => if b ∈ T then Complex.I else Complex.I - γ) q (fun _ => by split <;> simp) b
    obtain ⟨H, d⟩ := join H sub d
    obtain ⟨_, _, L⟩ := (H.good K).pencil ok d S
    have := L.moves T₃
    rw [add_right_comm G W, add_right_comm G W] at this
    simp only [← x, vertex_eq] at this ⊢
    convert this <;> grind

variable (h s γ) in
structure Slow (d : ℕ) : Prop where
  pos : 0 < γ
  moves {I : Type} [DecidableEq I] [Fintype I] {C : Type 1} [Triangles C] (K : Conditions I C) {n} (c : (Fin h × Fin s) × Fin n ↪ I) {W : Form I} :
    W.IsBlockProduct → Disjoint (univ.map c) W.coins → ∀ pick T S, Moves (K.at (factor c γ + W) S) (K.at (vertex c γ (unselectedIndices pick) T + W) S) (-(1 / 4)) (1 / 4)
  small {n : ℕ} (T) (R : Finset ((Fin h × Fin s) × Fin n)) : #R ≤ d → |(coef γ T R).im| ≤ 1 / 4 ∧ (coef γ T R).re ≤ 1 / 4

theorem exists_slow (h s d : ℕ) : ∃ γ, Slow γ h s d := by
  obtain ⟨δ, q, small⟩ := exists_pos_mul_lt (by norm_num : (0 : ℝ) < 1 / 4) (4 * (h * s) + h + 4)
  have : 0 ≤ (4 * (h * s) + h) * δ := by positivity
  obtain ⟨γ, m, pγ, k⟩ := ((moves_step_add q (by linarith [pi_gt_three])).and (eventually_mem_nhdsWithin.and
    (nhdsWithin_le_nhds (coef_small (η := 1 / 4) h d (by norm_num))))).exists
  refine ⟨γ, pγ, fun K n c W H d pick T S => ?_, k _ _⟩
  have x := moves_compl (fun P => K.at (vertex c γ P univ + W) S) (fun P => (m K c H d P S).1) (unselectedIndices pick)
  have y := moves_compl (fun T => K.at (vertex c γ (unselectedIndices pick) T + W) S) (m K c H d _ S).2 T
  have : #(unselectedIndices (s := s) pick)ᶜ * (4 * δ) + #Tᶜ * δ ≤ 1 / 4 := by grw [card_picked_le, card_le_univ]; simp; linarith
  exact (x.trans y).mono

variable (h n s) in
abbrev Coin := (Fin h × Fin s) × Fin n

@[simp] theorem picked_apply (pick : Fin h → Fin n) (k : Fin h × Fin s) : picked pick k = (k, pick k.1) := id rfl
@[simp, grind =] theorem mem_unselectedIndices {pick : Fin h → Fin n} {k : Coin h n s} : k ∈ unselectedIndices pick ↔ k.2 ≠ pick k.1.1 := by simp [unselectedIndices]
@[simp high, grind =] theorem mem_picked {pick : Fin h → Fin n} {k : Coin h n s} {S : Finset _} : k ∈ S.map (picked pick) ↔ k.1 ∈ S ∧ k.2 = pick k.1.1 := by
  obtain ⟨a, b⟩ := k; simp only [Finset.mem_map, picked_apply]; grind

@[to_additive] theorem prod_block {M : Type} [CommMonoid M] (pick : Fin h → Fin n) (b) (f : Coin h n s → M) :
    ∏ k with k.1.1 = b, f k = (∏ j, f ((b, j), pick b)) * ∏ k ∈ unselectedIndices pick with k.1.1 = b, f k := by
  rw [← prod_image (g := fun j => ((b, j), pick b)) (by simp +contextual [Set.InjOn]), ← prod_union (by simp [disjoint_left])]
  congr 1; ext ⟨⟨a, j⟩, i⟩; simp; grind

theorem exists_charge_le (h s : ℕ) (p : 0 < γ) : ∃ M > 0, ∀ {n} {C : Type 1} [Triangles C] (K : Conditions (Coin h n s) C) (pick E),
    ‖(K.at (factor (.refl _) γ) ∅).Z E‖ ≤ M * ∑ S : Finset _, ∑ T, ‖(K.at (vertex (.refl _) γ (unselectedIndices pick) T) (S.map (picked pick))).Z E‖ := by
  let a (S : Finset (Fin h × Fin s)) (b) : ℂ := ∏ j, if (b, j) ∈ S then bias γ else 1 - bias γ
  let t (S : Finset (Fin h × Fin s)) (b) : ℂ := ∑ j, (if (b, j) ∈ S then bias γ else bias γ - 1)⁻¹
  let c (S) (T : Finset (Fin h)) : ℂ := ∏ b, a S b * if b ∈ T then 1 - t S b else t S b
  obtain ⟨M, pM, l⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun S => eventually_all.2 fun T => eventually_ge_atTop ‖c S T‖)).exists
  refine ⟨M, pM, fun {n C} _ K pick E => ?_⟩
  suffices (K.at (factor (.refl _) γ) ∅).Z E = ∑ S, ∑ T, c S T * (K.at (vertex (.refl _) γ (unselectedIndices pick) T) (S.map (picked pick))).Z E by
    simp only [this, mul_sum]; exact norm_sum_le_of_le _ fun S _ => norm_sum_le_of_le _ fun T _ => norm_mul_le_of_le (l S T) le_rfl
  simp only [at_Z K (isHeavy_vertex_of_pos _ _ _ p).stable, mul_sum, vertex_coins, map_refl]
  rw [sum_comm_cycle]; congr! 1 with U
  rw [Fintype.sum_eq_single (univ.filter fun k : Fin h × Fin s => picked pick k ∈ U), ite_eq_left (by grind), ite_eq_left (by rw [Angle.sdiff_eq_iff]; simp +contextual)]
  swap
  · intro S m; rw [ite_eq_right]; simp
    contrapose m; ext k; simpa using (Angle.sdiff_eq_iff.1 m (picked pick k) (by simp)).symm
  simp only [← mul_assoc, ← sum_mul]; congr 2
  generalize e : (univ.filter fun k : Fin h × Fin s => picked pick k ∈ U) = S
  let f (b κ) := ((heavy {k ∈ unselectedIndices pick | k.1.1 = b} (fun _ => bias γ) (fun _ => γ) κ).log U).exp
  trans ∏ b, (a S b * (1 - t S b) * f b Complex.I + a S b * t S b * f b (Complex.I - γ))
  · simp only [vertex, sum_log, Complex.exp_sum, map_refl, mem_univ, ↓reduceIte, f]; congr! 1 with b
    iterate 3 rw [exp_log_heavy_eq_mul (fun _ _ => ⟨p, p.le⟩) (by simp)]
    simp only [exp_plain (τ := fun _ => bias γ) fun _ _ => p]
    rw [prod_block pick, sum_block pick]
    simp only [a, t, ← e, mem_filter_univ, picked_apply, div_eq_mul_inv, ← mul_sum]; ring
  rw [Fintype.prod_add]; congr! 1 with T
  simp only [c, vertex, sum_log, Complex.exp_sum, map_refl]
  rw [← prod_mul_distrib, ← prod_mul_prod_compl T]
  congr 1 <;> refine prod_congr rfl fun b m => ?_
  exacts [by simp only [m, ↓reduceIte, f], by simp only [mem_compl.1 m, ↓reduceIte, f]]

end SteinbergForms.Descent.Sample

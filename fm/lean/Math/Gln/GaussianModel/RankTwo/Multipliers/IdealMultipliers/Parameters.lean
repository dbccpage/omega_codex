import Gln.GaussianModel.RankTwo.Multipliers.IdealMultipliers.Poles
import Gln.GaussianModel.RankTwo.Multipliers.IdealMultipliers.BallPartition

noncomputable section
namespace RankTwoForms.Label
open GaussianFoundations GaussianFoundations.Galois Maass Surf Algebraicity₂ Finset Filter Topology

variable {K F : Ground} {e : K.Hom F} {O : Origin K} {B : Ball} {Q : Residue e} {b : ℕ} {u : ℕ → ℕ} {M V Λ : ℝ}

variable (O B u b M V Λ) in
def Descends (γ : ℕ → K.S.SystemClass₂) : Prop := ∀ (q : ℕ) (Y : Type) [Finite Y] (l : Y → Fin q → ℕ), 0 < q → q ≤ b ^ 60 → (∀ y j, 0 < l y j ∧ b ^ 12 * l y j ≤ M) →
  (∀ y, 2 * O.weight B * ∑ j, (l y j : ℝ) ^ 2 + M ^ 2 / b ^ 11 ≤ M ^ 2 * V) → ∃ W, (K.S.V.family.scale u).Rational W ∧
    (∀ y, HasSections O B u (l y) (b ^ 60)⁻¹ W) ∧ ∀ᶠ n in hyperfilter ℕ,
      K.S.Fixed (W n) ∧ ‖K.S.cls (W n) - (M * u n) • γ n‖ ≤ M * u n / b ^ 60 ∧ (W n ^ b ^ 5).hull K.S.V.const Λ ≤ Λ / 2

theorem pow_gap {x : ℝ} (big : 100 ≤ x) (m n : ℕ) (h : m < n := by omega) : 1 ≤ x ^ m ∧ 100 * x ^ m ≤ x ^ n :=
  ⟨one_le_pow₀ (by linarith), by grw [big, ← pow_succ']; exact pow_le_pow_right₀ (by linarith) h⟩

theorem exists_round {R T : ℝ} (r : 1 ≤ R) (t : 16 * R ^ 3 ≤ T) : ∃ p : ℕ, 0 < p ∧ (T / p) ^ 2 ∈ Set.Icc (R ^ 2) (R ^ 2 + 1 / 4) := by
  have r0 : 0 < R := by linarith
  have t0 : 0 < T := lt_of_lt_of_le (by positivity) t
  have lo := (le_div_iff₀ r0).1 (Nat.floor_le (div_pos t0 r0).le)
  have hi := (div_lt_iff₀ r0).1 (Nat.lt_floor_add_one (T / R))
  generalize ⌊T / R⌋₊ = p at *
  have l : 15 * R ^ 2 ≤ p := by nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 2) r) r0.le]
  have p0 : (0 : ℝ) < p := lt_of_lt_of_le (by positivity) l
  have a : R ≤ T / p := (le_div_iff₀' p0).2 lo
  have c : (T / p - R) * (15 * R) ≤ 1 := by nlinarith [div_mul_cancel₀ T p0.ne', mul_le_mul_of_nonneg_left l (sub_nonneg.2 a)]
  have : T / p - R ≤ R := by nlinarith
  exact ⟨p, mod_cast p0, by gcongr, by nlinarith⟩

theorem le_add_rulings {α β : K.S.SystemClass₂} {t : ℝ} (h : 4 * ‖α - β‖ ≤ t) : α ≼ β + t • (1, 0) := by
  refine ⟨fun i => ?_, fun {γ} n => ?_⟩
  · have := fst_le_norm (α - β) i
    simp at this ⊢
    linarith [norm_nonneg (α - β)]
  · have := (le_abs_self _).trans (abs_dot_le γ (α - β))
    have t0 : 0 ≤ t := le_trans (by positivity) h
    grw [mul_left_comm, h, n.norm_le] at this
    simp at this ⊢
    linarith

theorem ultrapower_cl_diag (e : K.Hom F) {I : Type} (𝒰 : Ultrafilter I) (α) : (e.upow 𝒰).cl ((K.diag 𝒰).cl α) = (F.diag 𝒰).cl (e.cl α) := by
  rw [← Ground.Hom.cl_comp, ← Ground.Hom.cl_comp, show (e.upow 𝒰).comp (K.diag 𝒰) = (F.diag 𝒰).comp e from Ground.Hom.ext (by simp)]

theorem abs_square_sub_le (α β : K.S.SystemClass₂) : |dot α α - dot β β| ≤ 4 * (‖α - β‖ * (‖α‖ + ‖β‖)) := by
  grw [← norm_add_le, ← abs_dot_le]
  simp [dot_comm α β]

theorem exists_layer (e : K.Hom F) {W} (big : (100 : ℝ) ≤ b) (w : K.S.Fixed W) (l : Λ ∈ Set.Icc 1 (b ^ b : ℝ)) (h : (W ^ b ^ 5).hull K.S.V.const Λ ≤ Λ / 2) :
    ∃ X μ, 1 ≤ μ ∧ μ ≤ Λ ∧ Absorbs F.S.V.const F.S.V.field (b : ℝ)⁻¹ μ X ((Fun.map e.emb).sysMap W) := by
  have b0 : (0 : ℝ) < b := by linarith
  refine exists_absorbs (J := 2 * b * b * b) (L := b ^ 5) F.S.rich F.S.V.le (fixed_map e w).isOver (by positivity) l.1 (l.2.trans ?_) ?_ ?_
  · rw [pow_mul]
    gcongr
    refine le_trans ?_ (one_add_mul_le_pow (le_trans (b := 0) (by simp) (by positivity)) _)
    push_cast; field_simp; linarith
  · push_cast; field_simp; linarith
  · have o := (w.pow (b ^ 5)).isOver
    obtain ⟨c, q⟩ := e.change
    obtain ⟨N, A, s⟩ := (W ^ b ^ 5).exists_rep
    rw [← s, Sys.over_sys] at o
    have : rawHull F.S.V.const Λ (c.toPartialFieldEmb N) (c.toPartialFieldEmb A) = _ := c.rawHull o.1 o.2.1 (zero_le_one.trans l.1)
    rw [q] at this
    rwa [← map_pow, ← s, SitedFieldEmbedding.sysMap_sys, Sys.hull_sys, show rawHull _ Λ (Fun.map e.emb N) (Fun.map e.emb A) = _ from this, Emb.excess_hom_eq, ← Sys.hull_sys, s]

theorem exists_term {γ : ℕ → Q.N.S.SystemClass₂} {U : Set F.S.SystemClass₂} (small : O.Small B) (big : (100 : ℝ) ≤ b) (heavy : 2 ≤ b * √(O.weight B)) (light : √(O.weight B) ≤ b)
    (deg : O.degree B ≤ b) (top : Tendsto u (hyperfilter ℕ) atTop) (large : b ^ 60 ≤ M) (price : Λ ∈ Set.Icc 1 (b ^ b : ℝ)) (nef : ∀ n, Nef (γ n))
    (square : Tendsto (fun n => dot (γ n) (γ n)) (hyperfilter ℕ) (𝓝 V)) (bdd : ∀ P ∈ U, 3 / 2 ≤ dot P P ∧ 2 * ‖P‖ + 1 ≤ b)
    (far : ∀ᶠ n in hyperfilter ℕ, ∃ P ∈ U, Nef P ∧ ‖Q.far.cl P - Q.near.cl (γ n)‖ ≤ (b ^ 60 : ℝ)⁻¹) (desc : Descends (O.map Q.base) B b u M V Λ γ) :
    ∃ P ∈ U, ∃ (σ : ℝ) (q : _), 0 ≤ σ ∧ Nonempty (Term (Q.upow (tower q)) b Λ ((F.diag _).cl (σ • P))) := by
  have b0 : (0 : ℝ) < b := by linarith
  have b1 : 0 < b := mod_cast b0
  have near {n P} (m : P ∈ U) (c : ‖Q.far.cl P - Q.near.cl (γ n)‖ ≤ (b ^ 60 : ℝ)⁻¹) : ‖γ n‖ ≤ b ∧ |dot P P - dot (γ n) (γ n)| ≤ (b ^ 11 : ℝ)⁻¹ := by
    have h := abs_square_sub_le (Q.far.cl P) (Q.near.cl (γ n))
    have k := norm_le_insert (Q.far.cl P) (Q.near.cl (γ n))
    have := inv_le_one_of_one_le₀ (pow_gap big 60 61).1
    simp only [norm_cl, IsChange.dot_cl] at h k
    refine ⟨by linarith [bdd P m, norm_nonneg P], ?_⟩
    grw [h, show ‖P‖ + ‖γ n‖ ≤ b by linarith [bdd P m], c]
    field_simp; linarith [pow_gap big 0 48]
  have tiny : (b ^ 10 : ℝ) * (b ^ 11 : ℝ)⁻¹ ≤ 1 / 100 := by field_simp; linarith
  have V1 : 1 ≤ V := ge_of_tendsto square <| far.mono fun n ⟨P, m, _, c⟩ => by
    nlinarith [(abs_le.1 (near m c).2).2, (bdd P m).1, (pow_gap big 10 11).1, inv_pos.2 (pow_pos b0 11)]
  obtain ⟨G⟩ := nonempty_groups (ι := Fin b × Bool) small (pow_pos b1 17)
  rw [show Fintype.card (Fin b × Bool) * (b ^ 17) ^ 2 = 2 * b ^ 35 by simp; ring, Nat.cast_pow] at G
  generalize hq : 2 * b ^ 35 = q, hh : b ^ 17 * √(O.weight B) = h at G
  have h0 := G.pos
  have hq' : (q : ℝ) = 2 * b ^ 35 := mod_cast hq.symm
  have lo : 2 * b ^ 16 ≤ h := by grw [heavy, ← hh]; linarith
  have vol : 2 * used b + 1 / 4 ∈ Set.Icc (b ^ 9 : ℝ) (b ^ 10 - 1) := by
    constructor <;> unfold used <;> linarith [pow_gap big 9 10, pow_gap big 5 9, pow_gap big 1 5]
  have M0 : 0 < M := lt_of_lt_of_le (by positivity) large
  have R1 := (pow_gap big 9 10).1.trans vol.1
  obtain ⟨p, p0, round⟩ := exists_round (T := M / h * √V) (Real.one_le_sqrt.2 R1) <| by
    grw [← Real.one_le_sqrt.2 V1, Real.sqrt_le_iff.2 ⟨(pow_pos b0 5).le, by linarith [vol.2]⟩, mul_one, le_div_iff₀ h0, ← hh, light]
    linarith [pow_gap big 33 60]
  have p1 : (0 : ℝ) < p := mod_cast p0
  obtain ⟨σ, σ0, rfl⟩ : ∃ σ > 0, M = σ * (p * h) := ⟨M / (p * h), by positivity, by field_simp⟩
  rw [show σ * (p * h) / h * √V / p = σ * √V by field_simp, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)] at round
  have σ2 : σ ^ 2 ≤ b ^ 10 := by nlinarith only [round.2, vol.2, V1, sq_nonneg σ]
  have σ5 : σ ≤ b ^ 5 := le_of_sq_le_sq (by linarith only [σ2]) (by positivity)
  have fine : σ ^ 2 * (b ^ 11 : ℝ)⁻¹ ≤ 1 / 100 := by grw [σ2, tiny]
  have σ1 : 1 ≤ σ := by
    have : V ≤ 4 * (b * b) := le_of_tendsto square <| far.mono fun n ⟨P, m, _, c⟩ => by grw [le_abs_self (dot ..), abs_dot_le, (near m c).1, (near m c).1]
    by_contra! l
    linarith [round.1, vol.1, pow_gap big 2 9, mul_le_of_le_one_left (zero_le_one.trans V1) (pow_le_one₀ (n := 2) σ0.le l.le)]
  let s (y j) := selects y (G.of j)
  have one (y j) : s y j ≤ 1 := by simp only [s, selects]; split_ifs <;> simp
  obtain ⟨W, r, sec, w⟩ := desc q _ (fun y j => b ^ 4 * p + s y j * p) (by subst hq; positivity) (by rify; linarith [pow_gap big 35 60])
    (fun y j => ⟨by positivity, by grw [one, ← σ1, ← lo]; push_cast; nlinarith only [pow_gap big 12 16, p1]⟩) fun y => by
      have := G.sum fun i => (b ^ 4 * p + selects y i * p) ^ 2
      have k (a) : ∑ t, (b ^ 4 * p + selects y (a, t) * p : ℝ) ^ 2 = p ^ 2 * ((b ^ 4) ^ 2 + (b ^ 4 + 1) ^ 2) := by
        cases c : y a <;> simp [selects, c] <;> ring
      simp only [Fintype.sum_prod_type, k, sum_const, card_fin, nsmul_eq_mul] at this
      have l : 2 * used b + σ ^ 2 * (b ^ 11 : ℝ)⁻¹ ≤ σ ^ 2 * V := by linarith only [fine, round.1]
      push_cast
      rw [small.proper.weight_map]
      unfold used at l
      linear_combination (p * h) ^ 2 * l + 2 * this
  have key := eventually_multiplied (θ := (b ^ 30)⁻¹) (ε := p * h / b ^ 7) (C := σ * (p * h) * (b + 1 / b ^ 60)) (η := (b : ℝ)⁻¹) (Λ := Λ) small top Q.base s one default
    (l := b ^ 4 * p) (by positivity) p0 (by positivity) (by positivity) r (by rwa [inv_pow, ← pow_mul]) <| by
      filter_upwards [w, far] with n w ⟨P, m, _, c⟩
      refine ⟨w.1, ?_, exists_layer (Q.N.diag _) big w.1 price w.2.2⟩
      grw [norm_le_insert' _ ((σ * (p * h) * u n) • γ n), w.2.1, norm_smul, (near m c).1, Real.norm_of_nonneg (by positivity)]
      exact le_of_eq (by ring)
  have lim (i) := ((G.tendsto_add i).comp (tendsto_smul_top top p0)).eventually (Metric.closedBall_mem_nhds _ (inv_pos.2 (pow_pos b0 7)))
  obtain ⟨n, ⟨A, a, ⟨m⟩⟩, w, ⟨P, mem, nP, c⟩, lim, sq, u0⟩ := (key.and <| w.and <| far.and <| (eventually_all.2 lim).and <|
    (square.eventually (Metric.closedBall_mem_nhds _ (inv_pos.2 (pow_pos b0 11)))).and (top.eventually_gt_atTop 0)).exists
  have u1 : (0 : ℝ) < u n := mod_cast u0
  have thin : 4 * O.degree B * b ^ 6 ≤ h * (b ^ 6 : ℝ)⁻¹ := by grw [deg, ← lo]; field_simp; linarith [pow_gap big 0 3]
  have scale {x : ℝ} (l : |x| ≤ (b ^ 11 : ℝ)⁻¹) := abs_le.1 (show |σ ^ 2 * x| ≤ 1 / 100 by grw [abs_mul, l, abs_sq, fine])
  have sum (v : _ → ℝ) : (p * u n * h) • ∑ i, v i • G.add (fun j => ((p * u n : ℕ) : ℝ)⁻¹ • (K.upow _).S.div (O.ideal (K.centres q j) B (p * u n))) i =
      ∑ j, v (G.of j) • (K.upow _).S.div (O.ideal (K.centres q j) B (p * u n)) := by
    simp only [G.sum_add, smul_sum, smul_smul]
    exact sum_congr rfl fun _ _ => by push_cast; congr 1; field_simp
  refine ⟨P, mem, σ, q, σ0.le, ⟨{
    A, y₀ := default, f := G.unit, ξ' := (Q.N.diag _).cl (σ • γ n), ν := p * u n * h, θ := (b ^ 6)⁻¹, D := b ^ 6, D' := b ^ 20
    d := G.add fun j => ((p * u n : ℕ) : ℝ)⁻¹ • (K.upow _).S.div (O.ideal (K.centres q j) B (p * u n))
    orthonormal := G.orthonormal, unit_pos := by positivity, nonneg := by positivity, large := le_rfl, le := by linarith [pow_gap big 6 20], small := inv_mul_le_one
    far := G.leaves e (nP.smul σ0.le) (by positivity) thin, near := G.leaves Q.base ((nef n).smul σ0.le) (by positivity) thin
    norm_le := ?_, whole_le := ?_, close := ?_, near_le i := ?_, source y := ?_, least := ?_, square := ?_, square' := ?_, multiplied := m.mono fun y => ?_ }⟩⟩
  · grw [norm_cl, norm_smul, Real.norm_of_nonneg σ0.le, σ5, show ‖P‖ ≤ b by linarith [bdd P mem], ← pow_succ]
  · have f := O.fixed_prod B.members
    have d : ‖K.S.cls (O.prod B.members)‖ ≤ b := (nef_cls _).norm_le.trans (by simpa [Origin.degree, add_comm] using deg)
    have : ∏ j, (O.ideal (K.centres q j) B (p * u n)).whole = (Fun.map (K.diag _).emb).sysMap (O.prod B.members ^ (p * u n * q)) := by
      simp only [Origin.whole_ideal, Ground.centres, prod_const, card_fin, map_pow, pow_mul]
    grw [a.whole, this, Balls.cls_map _ (f.pow _), norm_cl, cls_pow f, norm_smul, d, ← lo, Real.norm_natCast]
    push_cast [hq']; linarith only
  · change ‖(Q.far.upow _).cl _ - (Q.near.upow _).cl _‖ * _ ≤ _
    grw [ultrapower_cl_diag, ultrapower_cl_diag, ← map_sub, norm_cl, map_smul, map_smul, ← smul_sub, norm_smul, c, Real.norm_of_nonneg σ0.le, σ5]
    field_simp; linarith [pow_gap big 35 36]
  · refine (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.1 (lim i)) b0.le).trans_eq (by field_simp)
  · rw [a.source, ← sum (selects y ·)]
    simp [Fintype.sum_prod_type, selects, -Fintype.univ_bool]
  · have := sum 1
    simp only [Pi.one_apply, one_smul] at this
    rw [a.least, ← this]
  · simp only [IsChange.dot_cl, dot_smul_left, dot_smul_right, abs_le]
    constructor <;> linarith only [scale sq, scale (near mem c).2, round.1, round.2]
  · simp only [IsChange.dot_cl, dot_smul_left, dot_smul_right]
    linarith only [scale sq, round.1]
  · have : ∑ j, ((b ^ 4 * p : ℕ) + s default j * p + s y j * p : ℝ) • O.divisor (K.centres q j) B =
        (p * h) • comb G.unit fun i => b ^ 4 + selects default i + selects y i := by
      simp only [G.comb_eq, smul_sum, smul_smul]
      exact sum_congr rfl fun _ _ => by push_cast; congr 1; field_simp; rfl
    refine (le_add_rulings (α := (Q.N.diag (tower q)).cl (Q.N.S.cls (W n))) (β := (Q.N.diag _).cl ((σ * (p * h) * u n) • γ n))
      (t := u n * (p * h / b ^ 6 - (2 * (b ^ 30 : ℝ)⁻¹ * √(O.weight B) * (q * (b ^ 4 * p + 2 * p)) + p * h / b ^ 7))) ?_).congr ?_
    · grw [← map_sub, norm_cl, w.2.1, σ5, hq', show √(O.weight B) = h / b ^ 17 by rw [← hh]; field_simp]
      field_simp
      linarith only [pow_gap big 0 49, pow_gap big 48 49, pow_gap big 47 49, pow_gap big 43 49]
    · rw [this, ← cl_comb (Q.base.upow (tower q))]
      simp only [map_smul]
      push_cast
      module

end RankTwoForms.Label

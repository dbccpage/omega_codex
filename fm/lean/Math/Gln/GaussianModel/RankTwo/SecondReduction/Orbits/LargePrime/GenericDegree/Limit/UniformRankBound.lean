import Gln.GaussianModel.RankTwo.Points.Line.Bezout
import Gln.GaussianModel.RankTwo.Lattices.IdentityComponent

namespace RankTwoForms.Integers.Orbits.Sharp.Limit
open GaussianFoundations Maass Lattices Planes Filter Real Finset Points.Line
open scoped Topology MatrixGroups
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {Q : Width τ} [Q.Linear] (Φ : Planes.Frame W Q) {κ α : Type} [Finite κ]
  {A : Qbar → L.Sub Unit} {Z : Finset α} {c : α → Qbar} {a n w v e o δ η : ℝ}

theorem ht_sub_le {I : L.Sub κ} {X : L.Sub Unit} (i : Bdl I) (x : Bdl X) (z : 0 ≤ o) (l : I ≤ Φ.polys κ o) (off : On Φ.sitesᶜ X) :
    ht (X.pow κ) - ht (I ⊔ X.pow κ) ≤ o * ht X := by
  obtain ⟨p, k⟩ := Φ.neutral_polys (κ := κ) (v := o)
  have h := ht_sup_add_inf p (Class.sup _ i (Class.pow _ x))
  rw [← sup_assoc, sup_of_le_left l, ht_sup_pow p x (indep_polys Φ off), k] at h
  rw [ht_pow x]
  nlinarith [rk_polys_le (κ := κ) Φ.toActs z, ht_nonneg x,
    ht_nonneg (show Bdl (Φ.polys κ o ⊓ (I ⊔ X.pow κ)) from Class.inf _ p (Class.sup _ i (Class.pow _ x)))]

theorem share_le (σ : 0 < Q.scale) (off : ∀ z, On Φ.sitesᶜ (A z)) (rat : IsRational W w (a * Q.scale) n A) (inj : c.Injective) (hv : 0 ≤ v) (p : 0 < o) (le : o ≤ e)
    (big : 2 * v < #Z * e) (reg : ∀ j ∈ Z, Regular W A (e * Q.scale) δ (c j)) {z} (r : Regular W A (e * Q.scale) δ z) {K}
    (k : K ≤ Φ.polys κ v ⊓ conditions Φ.toActs κ A Z c fun _ => e) : exc K (condition Φ.toActs κ z o (A z)) ≤ o * (2 * (n * a + 1) / (#Z * e) + 5 * δ) := by
  have he := p.trans_le le
  have d := r.nonneg (mul_pos he σ)
  have div {γ : ℝ} (g : 0 < γ) := exists_divided Φ σ off inj.injOn p hv (fun j m => ⟨le, reg j m⟩) k g
  simp only [sum_const, nsmul_eq_mul] at div
  generalize #Z * e = m at *
  have m0 : 0 < m := by linarith
  refine le_of_forall_pos_le_add fun ε pos => ?_
  obtain ⟨γ, g, lγ⟩ := exists_pos_mul_lt (mul_pos pos m0) (2 * m + 2)
  obtain ⟨η, q, lη⟩ := exists_pos_mul_lt σ (1 + 3 * m * Q.scale)
  obtain ⟨ζ, ⟨I, i, s, h⟩, first, near, l, Y, y, y₁, y₂⟩ := ((div g).and <| (eventually_exc_condition_le Φ σ K z (off z) p.le (mul_pos two_pos (mul_pos he σ)) g).and <|
    Eventually.and r <| (tendsto_log.eventually_gt_atTop 0).and (rat.degree q)).exists
  obtain ⟨X, x, oX, eq⟩ := exists_tiltHt' (Λ := 3 * m * (Q.scale * log ζ)) (by positivity) (A ζ)
  replace oX := oX _ (off ζ)
  have t : ht X ≤ (n * a + 1 - 3 * m * dist X (A ζ)) * (Q.scale * log ζ) := by
    have := eq.trans_le (tiltHt_le (by positivity) y _)
    grw [y₁, y₂] at this; nlinarith
  obtain ⟨u, h⟩ := h X oX
  replace h := le_of_mul_le_mul_right (((h x).trans (ht_sub_le Φ i x p.le s oX)).trans ((mul_le_mul_of_nonneg_left t p.le).trans_eq (mul_assoc ..).symm)) (mul_pos σ l)
  grw [excess_le_dist₂ (A ζ) X, dist_comm] at h
  grw [first _ (off ζ), near, excess_triangle₄ K (condition Φ.toActs κ ζ o X), excess_condition_le Φ oX (off ζ) p.le, excess_le_dist₂ X]
  refine le_of_mul_le_mul_right ?_ m0
  rw [show (o * (2 * (n * a + 1) / m + 5 * δ) + ε) * m = o * (2 * (n * a + 1) + 5 * δ * m) + ε * m by field]
  nlinarith [mul_le_mul_of_nonneg_right (abs_le.1 u).1 m0.le, mul_nonneg (sub_pos.2 big).le (exc_nonneg I (X.pow κ)), mul_nonneg (mul_pos p m0).le (dist_nonneg (x := X) (y := A ζ))]

theorem excess_finset_inf_le_sum (K : L.Sub κ) (s : Finset α) (X : α → L.Sub κ) : exc K (s.inf X) ≤ ∑ a ∈ s, exc K (X a) := by
  induction s using Finset.cons_induction with
  | empty => simp [excess_eq_zero₂.2]
  | cons a s _ ih => rw [inf_cons, sum_cons]; grw [excess_inf_le₂, ih]

variable (W) in
theorem principle (n a M : ℝ) (hw : 0 < w) (hn : 0 ≤ n) (ha : 0 ≤ a) (p : 0 < η) : ∀ᶠ M' : ℝ in atTop, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {Q : Width τ} [Q.Linear] (Φ : Planes.Frame W Q)
    (κ : Type) [Finite κ] {A} {Z : Finset Qbar} {c : Qbar → Qbar} {S : Finset Qbar} {o v}, 0 < Q.scale → (∀ z, On Φ.sitesᶜ (A z)) → IsRational W w (a * Q.scale) n A → c.Injective →
      M' * Q.scale ≤ #Z * ε → Jets S id o (ε / Q.scale) → ∑ z ∈ S, o z ≤ M → v ∈ Set.Icc 0 M →
        rankOn Φ.toActs κ v ⊤ A S id o ≤ rankOn Φ.toActs κ v ⊤ A Z c (fun _ => ε / Q.scale) + η := by
  classical
  obtain ⟨h, lh, h0, h1⟩ := (((((by fun_prop : Continuous fun h => M * (5 * (n * √h))).tendsto' 0 0 (by simp)).eventually_le_const
    (by positivity : 0 < η / 3)).filter_mono nhdsWithin_le_nhds).and (Ioc_mem_nhdsGT one_pos)).exists
  filter_upwards [eventually_gt_atTop (2 * M + 1), ((tendsto_atTop_add_const_right _ (-1) tendsto_id).const_div_atTop (M * (2 * (n * a + 1)))).eventually_le_const
    (by positivity : 0 < η / 3)] with M' big lM
  filter_upwards [nhdsWithin_le_nhds (((continuous_const_mul (n * (a / w / h ^ 2))).tendsto' 0 0 (by simp)).eventually_le_const (by positivity : 0 < min 1 (η / 3))),
    Ioc_mem_nhdsGT (mul_pos h0 hw)] with ε small ⟨ε0, ε1⟩ Q _ Φ κ _ A Z c S o v σ off rat inj many J mass hv
  obtain ⟨T, few, reg⟩ := rat.regular h0 h1
  have e0 := J.pos
  replace reg z (m : z ∉ T) : Regular W A (ε / Q.scale * Q.scale) (n * √h) z := (reg z m).mono (mul_pos e0 σ) (by rwa [div_mul_cancel₀ _ σ.ne']) le_rfl
  replace few : #T * (ε / Q.scale) ≤ min 1 (η / 3) := by grw [few, ← small]; exact le_of_eq (by field)
  replace many : M' ≤ #Z * (ε / Q.scale) := by rwa [mul_div_assoc', le_div_iff₀ σ]
  rw [le_min_iff] at few
  generalize ε / Q.scale = e at *
  have m : M' - 1 ≤ #{j ∈ Z | c j ∉ T} * e := by
    have : (#Z : ℝ) ≤ #T + #{j ∈ Z | c j ∉ T} := mod_cast (card_filter_add_card_filter_not (s := Z) (c · ∈ T)).ge.trans
      (Nat.add_le_add_right (card_le_card_of_injOn c (fun _ m => (mem_filter.1 m).2) inj.injOn) _)
    nlinarith [few.1]
  have M0 := hv.1.trans hv.2
  have M1 : 0 < M' - 1 := by linarith
  set K := Φ.polys κ v ⊓ (⊤ : L.Sub Unit).pow κ ⊓ conditions Φ.toActs κ A Z c fun _ => e
  have key (z) (i : z ∈ S) : exc K (condition Φ.toActs κ z (o z) (A z)) ≤ o z * (2 * (n * a + 1) / (M' - 1) + 5 * (n * √h)) + if z ∈ T then e else 0 := by
    have z0 := J.nonneg z i
    have crude : exc K (condition Φ.toActs κ z (o z) (A z)) ≤ o z := (excess_condition_le_of_le_pow Φ (Class.top _) (off z) z0 (inf_le_left.trans inf_le_right)).trans
      (mul_le_of_le_one_right z0 ((excess_le_rk₂ ..).trans (rk_le_one _)))
    split
    · exact le_add_of_nonneg_of_le (by positivity) (crude.trans (J.le z i))
    obtain z0 | z0 := z0.eq_or_lt'
    · simpa [z0] using crude
    grw [share_le Φ σ off rat inj hv.1 z0 (J.le z i) (Z := {j ∈ Z | c j ∉ T}) (K := K) (by linarith [hv.2]) (fun j m => reg _ (mem_filter.1 m).2) (reg z ‹_›)
      (inf_le_inf inf_le_left (Finset.inf_mono (filter_subset ..))), ← m, add_zero]
  refine (excess_triangle₄ _ K _).trans (add_le_add (by simp [rankOn, excess_eq_rank_sub_rank_inf₂, K]) ((excess_finset_inf_le_sum ..).trans ((sum_le_sum key).trans ?_)))
  rw [sum_add_distrib, ← sum_mul, sum_ite_mem, sum_const, nsmul_eq_mul]
  grw [mass, inter_subset_right, mul_add, mul_div_assoc']
  rw [id, ← sub_eq_add_neg] at lM
  linarith [few.2]

theorem exists_normal (g : G) : ∀ᶠ q : RayPrime in cofinite, ∃ (γ : SL(2, FldInt)) (k : G), γ 1 0 = 0 ∧ size k ≤ 4 * size fricke * (2 + Adele.cellSize) * (2 * Leg.maxSkew) ∧
    g * fricke * dil q.leg⁻¹ * ofSL γ = k * dil (.real (markLen (mark g) ^ (2 * fldDeg)) / q.leg) := by
  have pos := (unimodular_iff.1 (mark_ne_zero g)).1
  obtain ⟨x, val, cls, -⟩ := Leg.exists_val (x := .ofReal (markAt (mark g))) (fun v => by simpa using (pos v).ne') fun v _ => (pos v).le
  obtain ⟨n, bal⟩ := x.exists_balanced_fst
  obtain ⟨u, unit⟩ := Leg.exists_unit n
  have sq (s : Leg) : (s * s).root = s.val := by rw [Leg.root_mul, Leg.root_mul_self]
  obtain ⟨k, e⟩ : ∃ k, k = g * slide (-angle g) * dil (x * x) := ⟨_, rfl⟩
  have one (v) : markAt (mark k) v = 1 := by
    have := congrArg (‖·.1 v‖) x.val_inv_mul
    simpa [e, mark_mul_dil, sq, markAt_smul, val, abs_of_pos (pos v), -Leg.val_inv_mul] using this
  have small : size k ≤ 4 := by
    grw [size_le_mark, norm_coMark_le one_pos fun v => (one v).ge,
      (pi_norm_le_iff_of_nonempty (mark k)).2 fun i => (Adele.norm_le_iff le_rfl).2 fun v => (le_markAt ..).trans (one v).le]
    norm_num [e, angle_mul_dil, angle_mul_slide]
  have len : markLen (mark g) ^ (2 * fldDeg) = (x * x : Leg) := by
    have : markLen (mark k) = 1 := by simp [markLen, one]
    rw [e, markLen_mul_dil, mark_mul_slide, legCls_mul, cls, add_zero, auxNorm_zero, mul_one] at this
    rw [eq_of_div_eq_one this, fldRoot_pow (Leg.pos _)]
  obtain ⟨b, eb⟩ : ∃ b : Leg, b = .exp (0, (x * .unit (n, 0)).log.2 + (x * .unit (n, 0)).log.2) := ⟨_, rfl⟩
  replace bal : ‖(x * .unit (n, 0)).log.2‖ ≤ 2⁻¹ := max_le bal (show ‖Leg.cls _‖ ≤ _ by rw [legCls_mul, cls, Leg.cls_unit_zero]; simp)
  have turn : size (dil b) ≤ 2 * Leg.maxSkew := by
    grw [size_dil_le, Leg.skew_le_maxSkew (s := b) (eb ▸ (norm_add_le_of_le bal bal).trans (by linarith [Leg.one_le_maxTurn]))]; simp [eb, fldRoot]
  filter_upwards [((tendsto_pow_atTop two_ne_zero).comp (tendsto_fldRoot.comp (tendsto_natCast_atTop_atTop.comp RayPrime.tendsto_val))).eventually_ge_atTop
    (‖(x * x).val‖ * Leg.maxSkew)] with q (big : _ ≤ fldRoot q.1 ^ 2)
  have near : ‖(x * x).val * q.leg⁻¹.val‖ ≤ 1 := (Adele.norm_le_iff le_rfl).2 fun v => (norm_mul_le_of_le (Adele.norm_apply_le _ v) (q.leg⁻¹.norm_val_apply v).2).trans (by
    grw [Leg.skew_inv, q.skew_le, ← mul_assoc, big, Leg.coe_inv, fldRoot_inv, q.coe_leg]; exact le_of_eq (by field))
  obtain ⟨j, l⟩ : ∃ j : FldInt, ‖j - q.gen * angle g‖ ≤ Adele.cellSize := ⟨_, norm_sub_rev (E := Adele) .. ▸ Adele.norm_sub_floor _⟩
  let δ : SL(2, FldInt) := ⟨!![u, 0; 0, u⁻¹.val], by simp⟩
  have diag : ofSL δ = dil (.unit (n, 0) * .unit (n, 0)) := by
    have : ((u⁻¹.val : FldInt) : Adele) = (Leg.unit (n, 0))⁻¹.val := left_inv_eq_right_inv (by rw [unit, ← map_mul]; simp) (Leg.val_mul_inv _)
    apply ext_entries <;> simp only [ofSL_apply] <;> simp [coe_dil, sq, δ, unit, ← this]
  have mul {g h a b} (x : size g ≤ a) (y : size h ≤ b) : size (g * h) ≤ a * b := (size_mul_le ..).trans (mul_le_mul x y (size_pos _).le ((size_pos _).le.trans x))
  refine ⟨upper j * δ, k * fricke * upper ((x * x).val * q.leg⁻¹.val * (j - q.gen * angle g)) * dil b, by rw [mul_entry]; simp [δ],
    mul (mul (mul small le_rfl) (by grw [size_upper, norm_mul_le_of_le near l, one_mul])) turn, ?_⟩
  have e₁ (θ : Adele) (h : G) : slide (-θ) * (fricke * (upper (-θ) * h)) = fricke * h := by rw [← mul_assoc fricke, fricke_mul_upper, neg_neg, ← slide_inv]; group
  have e₂ (r) (h : G) : dil r * (fricke * (dil r * h)) = fricke * h := by rw [← mul_assoc, dil_mul_fricke]; group
  rw [mul_assoc _ (dil b), ← dil_mul, len, show b * (.real (x * x : Leg) / q.leg) = x * x * (q.leg⁻¹ * (.unit (n, 0) * .unit (n, 0))) by
      ext : 2 <;> simp [eb, show (Leg.unit (n, 0)).log.1 = 0 from rfl, -Leg.coe_mul] <;> abel,
    show (x * x).val * q.leg⁻¹.val * (j - q.gen * angle g) = (x * x).val * (-angle g + q.leg⁻¹.val * j) by linear_combination -(x * x).val * angle g * q.val_inv_mul_gen,
    dil_mul (x * x), mul_assoc (k * fricke), ← mul_assoc (upper _), ← dil_mul_upper, dil_mul q.leg⁻¹, upper_add, e, map_mul, ofSL_upper, diag]
  simp only [mul_assoc, e₂, e₁]
  rw [← mul_assoc (dil _), dil_mul_upper, mul_assoc]

end RankTwoForms.Integers.Orbits.Sharp.Limit

import Gln.GaussianModel.RankTwo.Heights.Sections.AlmostMinimisers
import Gln.GaussianModel.RankTwo.GenericSurface.Bases.SmallBases

noncomputable section
namespace RankTwoForms.Heights.Sections
open GaussianFoundations GaussianFoundations.Galois Maass Bases Real Filter Member

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {k F : SubField Ω} {h : Fin 2 → Height k F} {C : ℕ} {N B Γ Γ' : Ω.Sub Unit} {X Y M M' : Sys Ω}
  {ν ν' μ Λ u K K' ε ζ w q : ℝ}

theorem weightedDegree_le_weight (s i) : halfWeightedDegree s i ≤ weight s := Multiset.sum_map_le_sum_map _ _ fun m _ => by
  have : 0 ≤ Lattices.size m.g := by rw [Lattices.size_eq]; positivity
  have a := m.pos 0; have b := m.pos 1
  have l : m.scale i ≤ m.size := le_trans (by fin_cases i <;> simp [a.le, b.le]) (le_mul_of_one_le_right (add_pos a b).le (by simp [skew]))
  exact mul_le_mul l (by linarith) (by positivity) m.size_pos.le

omit [Complete Ω] in
theorem unnormalizedHull_sys_sup_le (g : k Γ') (z : 0 ≤ Λ) (Γ B M) : (sys (Γ ⊔ Γ') (B ⊔ Γ') * M).raw k Λ ≤ (sys Γ (B ⊔ Γ') * M).raw k Λ := by
  obtain ⟨P, A, S, _, _, _, -, p, a, rfl⟩ := M.exists_apart₄ Γ Γ' B B
  rw [sys_mul (by sites) (by sites) p a, sys_mul (by sites) (by sites) p a, Sys.raw_sys_eq_unnormalisedHull, Sys.raw_sys_eq_unnormalisedHull, Indep.sup_inf (by sites) (by sites),
    ← unnormalisedHull_sup_of_le (N := Γ ⊓ P) g z (by order)]
  exact unnormalisedHull_mono z le_rfl (by order) le_rfl

theorem exists_pad_piece {A : Spanning h C} (x : A.Alg (sys N B)) (g : Gauge A M u K ζ) (g' : Gauge A M' u K' ζ) (q : excess h M u K (sys N B) ≤ 4 * ζ ^ 2)
    (q' : excess h M' u K' (sys N B) ≤ 4 * ζ ^ 2) (kΓ : k Γ) (a : Almost k ν (ζ ^ 2 * exc N B * μ) N B (Γ ⊔ Γ'))
    (a' : Almost k ν' (ζ ^ 2 * exc N B * μ) N B Γ') (p : 0 < μ) (z0 : 0 < ζ) (z1 : ζ ≤ 1) (w0 : 0 < w) (lo : (1 + ζ) * μ ≤ ν) (hi : ν ≤ ν')
    (wide : ∀ {D D'}, Almost k ν (ζ ^ 2 * exc N B * μ) N B D → Almost k ν' (ζ ^ 2 * exc N B * μ) N B D' → w * exc N B ≤ exc D B - exc D' B) :
    w * exc N B ≤ exc Γ (B ⊔ Γ') ∧ ∃ P, A.Alg P ∧ P.hull k μ = μ ∧ (∀ Λ ≥ 0, P.hull k Λ ≤ ν' + ζ ^ 2 / w * μ) ∧ excess h M' u K' P ≤ 6 * ζ ^ 2 / w ∧
      (∀ X : Sys Ω, X.Over k F → ∀ Λ ≥ 0, (P * X).hull k Λ ≤ (sys Γ (B ⊔ Γ') * X).hull k Λ + 26 * ζ / w * Λ) ∧
      ∀ Λ ≥ 1, (sys Γ (B ⊔ Γ') * M).hull k Λ ≤ (P * M).hull k Λ + 26 * ζ / w * Λ := by
  have r0 := (Sys.over_sys.1 x.1).2.2
  have sh {ν D} (a : Almost k ν (ζ ^ 2 * exc N B * μ) N B D) (l : (1 + ζ) * μ ≤ ν) : Almost k ν (ζ ^ 2 * exc N B * μ) N B (minimiser k μ D B) ∧
      exc D B - exc (minimiser k μ D B) B ∈ Set.Icc 0 (ζ * exc N B) := by
    have z := mul_pos z0 p
    have s := a.shrink p.le (by linarith)
    have n := excess_sup_right_eq_sub (isMinimiser a.mem p.le B).le B ▸ exc_nonneg ..
    exact ⟨s.1, n, le_of_mul_le_mul_left (by linear_combination s.2 + mul_le_mul_of_nonneg_right l n) z⟩
  obtain ⟨d, s0, s⟩ := sh a lo
  obtain ⟨d', s0', s'⟩ := sh a' (lo.trans hi)
  have m := isMinimiser a.mem p.le B
  have m' := isMinimiser a'.mem p.le B
  have le := minimiser_mono (A := B) a'.mem a.mem p.le le_rfl le_sup_right le_rfl
  generalize minimiser k μ (Γ ⊔ Γ') B = D, minimiser k μ Γ' B = D' at *
  have rO : exc Γ (B ⊔ Γ') = exc (Γ ⊔ Γ') B - exc Γ' B := by simp only [exc, sup_comm B, sup_assoc]; ring
  have rP := excess_sup_right_eq_sub le B
  have wO := rO ▸ wide a a'
  have wP := rP ▸ wide d d'
  have wr := mul_pos w0 r0
  have div {r s t c : ℝ} (l : w * exc N B ≤ r) (c0 : 0 ≤ c) (e : r * s ≤ r * t + c * exc N B) : s ≤ t + c / w :=
    le_of_mul_le_mul_left (by linear_combination e + c / w * l - exc N B * div_mul_cancel₀ c w0.ne') (wr.trans_le l)
  have xD := alg_sub x d.mem (by linarith [exc_nonneg D' B])
  have xP := alg_piece x d.mem d'.mem (wr.trans_le wP)
  have one {M K} (g : Gauge A M u K ζ) (q : excess h M u K (sys N B) ≤ 4 * ζ ^ 2) :=
    g.step (b := 4) x d p (fun _ l => m.unnormalisedHull_self l.1 l.2 le_rfl) z0 z1 le_rfl (by linear_combination exc N B * q)
  have two {M K} (g : Gauge A M u K ζ) (q : excess h M u K (sys N B) ≤ 4 * ζ ^ 2) :=
    g.step xD (d'.restrict d.mem le d.le) p (fun _ l => m'.unnormalisedHull_self l.1 l.2 le_rfl) z0 z1 (by grw [d.le]) (one g q).1
  refine ⟨wO, _, xP, ?_, fun Λ z => ?_, ?_, fun X o Λ z => ?_, fun Λ o => ?_⟩
  · rw [Sys.hull_sys, m.unnormalisedHull_self p.le le_rfl le_sup_left, mul_div_cancel_right₀ _ (wr.trans_le wP).ne']
  · rw [div_mul_eq_mul_div, Sys.hull_sys]
    refine div wP (by positivity) ?_
    grw [mul_div_cancel₀ _ (wr.trans_le wP).ne', rawHull_le z d'.mem, excess_eq_zero₂.2 (le_sup_right : D' ≤ B ⊔ D'), rP]
    linarith [(d'.restrict d.mem le d.le).cost_excess_add_mul_excess_le d.mem, excess_self₃ D]
  · simpa using div (t := 0) (c := 6 * ζ ^ 2) (s := excess h M' u K' _) wP (by positivity) (by linear_combination (two g' q').2.1)
  · rw [div_mul_eq_mul_div]
    refine div wP (by positivity) ?_
    have e := (Sys.unnormalizedHull_mul_mono (k := k) z m.le le_rfl X).trans (Sys.mul_le_quot_add z a.mem o.1 (B ⊔ D') Γ')
    grw [sup_assoc, sup_of_le_right m'.le, unnormalizedHull_sys_sup_le a'.mem z, excess_sup_right_eq_sub m'.le] at e
    have r := o.pos
    have b := Sys.hull_le (Sys.source_mem_mul (X := sys Γ (B ⊔ Γ')) (by simpa) o.1) z
    have c := mul_le_mul_of_nonneg_right (show exc Γ (B ⊔ Γ') ≤ exc D (B ⊔ D') + ζ * exc N B by linarith) (Sys.hull_nonneg (k := k) (X := sys Γ (B ⊔ Γ') * X) z)
    linear_combination e / X.rank + Sys.excess_mul_hull_mul d.mem o z (B ⊔ D') - Sys.excess_mul_hull_mul kΓ o z (B ⊔ Γ') + c + ζ * exc N B * (b + 24 * z) + Λ * s' +
      Λ * mul_div_cancel_right₀ (exc Γ' B - exc D' B) r.ne'
  · have z := zero_le_one.trans o
    have oM := g.alg.1
    rw [div_mul_eq_mul_div]
    refine div wO (by positivity) ?_
    have e := Sys.mul_le_quot_add z a.source oM.1 (B ⊔ D) (Γ ⊔ Γ')
    rw [sup_assoc, sup_of_le_right m.le, excess_sup_right_eq_sub m.le] at e
    have f := Sys.unnormalizedHull_mul_mono (k := k) z (le_sup_left : Γ ≤ Γ ⊔ Γ') (sup_le_sup_left m'.le B) M
    have r := oM.pos
    have c := mul_le_mul_of_nonneg_right (show exc D (B ⊔ D') ≤ exc Γ (B ⊔ Γ') + ζ * exc N B by linarith) (Sys.hull_nonneg (k := k) (X := sys D (B ⊔ D') * M) z)
    have i := (one g q).2.2 Λ o
    have j := (two g q).2.2 Λ o
    simp only [Sys.excess_mul_hull_mul a.source oM z, Sys.excess_mul_hull_mul d.mem oM z, Sys.excess_mul_hull_mul d'.mem oM z, Sys.excess_mul_hull_mul kΓ oM z] at i j c ⊢
    linear_combination (e + f + Sys.mul_add_quot d'.mem z (le.trans m.le) B M + Sys.mul_add_quot a.mem z a.le B M) / M.rank + i + j + c +
      ζ * exc N B * (xP.1.mul oM).hull_le z + Λ * s + Λ * mul_div_cancel_right₀ (exc (Γ ⊔ Γ') B - exc D B) r.ne'

theorem exists_wide (C : ℝ) (c0 : 0 ≤ C) (q1 : 1 < q) (lq : log q ≤ 1 / 4) (r : k.Rich) (le : k ≤ F) : ∃ w > 0, ∀ X : Sys Ω, X.Over k F → ent k (X ^ 2) ≤ ent k X + C →
    ∃ μ > 0, ∀ {N B D D' ζ}, 0 < exc N B → (∀ Λ ≥ 0, (sys N B).hull k Λ = X.hull k Λ) → 0 < ζ → 1 + ζ ≤ q → 2 * ζ ≤ w →
      Almost k (q * μ) (ζ ^ 2 * exc N B * μ) N B D → Almost k (q ^ 4 * μ) (ζ ^ 2 * exc N B * μ) N B D' → w * exc N B ≤ exc D B - exc D' B := by
  have q0 := one_pos.trans q1
  refine ⟨1 / (8 * (⌈8 * (2 * C + 1) / log q⌉₊ + 1)) / 2, by positivity, fun X x e => ?_⟩
  obtain ⟨L⟩ := nonempty_layers x le q1
  obtain ⟨l, -, big, e⟩ := L.exists_weight_bound₂ (D := 2 * C + 1) le_rfl (by norm_num) lq (by positivity) (by linarith [L.deviation r e])
  obtain ⟨μ, p, eq⟩ : ∃ μ > 0, q ^ l = q ^ 2 * μ := ⟨q ^ l / q ^ 2, by positivity, by field⟩
  rw [Chain.w, e, layerOf, Sys.rank_sys, excess_sup_right_eq_sub (minimiser_mono x.1 x.1 (by positivity) (pow_le_pow_right₀ q1.le l.le_succ) le_rfl le_rfl), pow_succ' q l, eq,
    sub_div] at big
  refine ⟨μ, p, fun {N B D D' ζ} r0 same z0 zq zw a a' => ?_⟩
  have t {ν ν' e D} (a : Almost k ν e N B D) (z : 0 ≤ ν') : (ν' - ν) * (exc (minimiser k ν' X.source X.kernel) X.kernel / X.rank * exc N B - exc D B) ≤ e := by
    have s {Λ} (z : 0 ≤ Λ) := (div_eq_iff r0.ne').1 ((Sys.hull_sys ..).symm.trans (same Λ z))
    have := x.pos
    simp only [Sys.hull] at s
    linear_combination a.cost + rawHull_le (N := N) (A := B) z a.mem + s a.1 - s z + (isMinimiser x.1 z X.kernel).tangent a.1 / X.rank * exc N B
  have b {c s : ℝ} (c1 : 1 ≤ c) (e : c * (q - 1) * μ * s ≤ ζ ^ 2 * exc N B * μ) : s ≤ ζ * exc N B := le_of_not_gt fun l => e.not_gt <| calc
    _ = 1 * ζ * μ * (ζ * exc N B) := by ring
    _ < 1 * ζ * μ * s := by gcongr
    _ ≤ _ := by have := (mul_pos z0 r0).trans l; gcongr; linarith
  have i := b q1.le (le_of_eq_of_le (congrArg (· * _) (by ring)) (t (ν' := q ^ 2 * μ) a (by positivity)))
  have j := t (ν' := q * (q ^ 2 * μ)) a' (by positivity)
  rw [← neg_mul_neg] at j
  linear_combination i + b (one_le_pow₀ (n := 3) q1.le) (le_of_eq_of_le (congrArg (· * _) (by ring)) j) + exc N B * (big + zw)

variable {V : Variety Ω (Fin 2)} (A : Spanning V.height C)

theorem exists_upper (e0 : 0 < ε) (e1 : ε ≤ 1) : ∃ δ > 0, ∀ {θ ζ u d b : ℝ} {B} (t : Finset (Sys Ω)), 0 < ζ → ζ ≤ θ → θ ≤ 1 → 48 * θ ≤ (ε / 9) ^ 6 → 0 < u → u ≤ d →
    A.Alg B → (∀ i, 2 * d + deg V.height B i ≤ b) → ∃ M K t', Set.Finite t' ∧ Gauge A M u K ζ ∧ ∀ {P O : Sys Ω} {κ}, A.Pad P κ (fun _ => d) 0 (θ ^ 2) t' →
      O.Over V.const V.field → (∀ X : Sys Ω, X.Over V.const V.field → ∀ Λ ≥ 0, (P * X).hull V.const Λ ≤ (O * X).hull V.const Λ + θ * Λ) →
      (∀ Λ ≥ 1, (O * M).hull V.const Λ ≤ (P * M).hull V.const Λ + θ * Λ) → ∀ X ∈ t, X.Over V.const V.field → ∀ a, (∀ i, b / ζ ^ 2 ≤ δ * a i) → ∀ Λ ≥ 0,
        (O * B * X).hull V.const (Λ * κ) / κ ≤ V.hull X a Λ + 4 * ε * Λ := by
  obtain ⟨δ, δ0, up⟩ := A.frequently_le e0
  refine ⟨δ, δ0, fun {θ ζ u d b B} t z0 zt t1 small u0 ud aB db => ?_⟩
  have t0 := z0.trans_le zt
  have z1 := zt.trans t1
  have ub : u ≤ b := by linarith [db 0, deg_nonneg V.height B 0]
  have b0 := u0.trans_le ub
  have a0 : 0 < b / ζ ^ 2 := by positivity
  have ba := le_div_self b0.le (pow_pos z0 2) (pow_le_one₀ z0.le z1)
  have za := mul_div_cancel₀ b (pow_pos z0 2).ne'
  generalize b / ζ ^ 2 = a at *
  have ta : b ≤ θ ^ 2 * a := by grw [← za, zt]
  obtain ⟨E, E0, aE⟩ : ∃ E > 0, θ ^ 2 * E = 4 * a := ⟨4 * a / θ ^ 2, by positivity, by field⟩
  obtain ⟨M, δ', -, sm⟩ := A.exists_suits (fun _ => E0) u0 t0 t1 t0
  generalize M 0 * M 1 = M at sm
  obtain ⟨⟨T, κ'⟩, up, ⟨_, st⟩, ⟨_, sz⟩, _, ⟨c, pT, l⟩, tn⟩ := ((up a a0 t).and_eventually <| (A.eventually_exists_suits (fun _ => a0) u0 t0 t1).and <|
    (A.eventually_exists_suits (fun _ => a0) u0 z0 z1).and (A.eventually_isApproximatePadding (fun _ => a0) (lt_min sm.δ0 (pow_pos t0 2)) (Set.finite_singleton M))).exists
  have tm := pT.near_one sm (by simp) (by simp) (fun i => by linarith [(l i).1]) rfl fun i => by linarith [(l i).2.1]
  rw [Fin.prod_univ_two] at tn
  obtain ⟨ρ, η, f, r0, fe⟩ := sz.fine
  refine ⟨_, _, {T * B, M * B}, by simp, gauge (ζ := ζ) f sz.alg aB le_rfl (by linarith) (by linarith [mul_nonneg r0 sz.δ0.le])
    fun i => by linarith [sz.deg_le i, db i], fun {P O κ} p o lo hi X m x a' le Λ z => ?_⟩
  have k0 := p.unit_pos
  have nt := p.near st st.δ0.le le_rfl (fun _ => ud) aB (by simp) fun i => by linarith [db i]
  have nm := p.near sm sm.δ0.le le_rfl (fun _ => ud) aB (by simp) fun i => by linarith [db i]
  have := below (η := 16 * θ) (κ' := κ) A.rich st.alg.1 (o.mul aB.1) sm.alg.1 e0 e1 le_rfl (by positivity) (by linarith) pT.unit_pos k0 (by positivity) (by positivity)
    (tn.mono (min_le_of_right_le (by nlinarith only [t0, t1]))) (tm.mono (by linarith)) (fun Λ z => ?_) ?_ X x.top Λ z
  · rw [padHull] at this; linarith [up X m x a' le Λ z]
  · obtain l | l := le_total Λ 1
    · have d0 := u0.trans_le ud
      have da : d ≤ a := by linarith [db 0, deg_nonneg V.height B 0]
      grw [((o.mul aB.1).mul st.alg.1).hull_le z, ← mul_self_le_mul_self d0.le da, ← p.one_le]
      linarith [mul_nonneg t0.le z]
    grw [mul_right_comm, mul_assoc, hi Λ l, ← mul_assoc, nt.le z]
    linarith
  · have := lo _ (sm.alg.mul aB).1 (κ * (E * E)) (by positivity)
    rw [← mul_assoc P, ← mul_assoc O, mul_right_comm O] at this
    rw [one_mul]
    linarith [nm.ge (by positivity) le_rfl]

theorem exists_isBaseAt_almost_minimisers (e0 : 0 < ε) (e1 : ε ≤ 1) : ∃ c > 0, ∀ z > 0, ∀ t, ∃ s s' ν ν', weight s ≤ z ∧ weight s' ≤ z ∧ 0 < ν ∧ 0 < ν' ∧
    ∀ {Y : Sys Ω} {N B D Γ Γ'}, Y.Over V.const V.const → A.prod s * Y = sys N B → Almost V.const ν (c * ν * exc N B) N B D →
      Almost V.const ν' (c * ν' * exc N B) N B Γ' → V.const Γ → D ⊔ Γ' = Γ ⊔ Γ' →
        c * exc N B ≤ exc Γ (B ⊔ Γ') ∧ ∃ κ, V.IsBaseAt t (c * z) z (4 * ε) (sys Γ (B ⊔ Γ') * A.prod s') κ := by
  obtain ⟨η, η0, c₁, c0, base⟩ := A.exists_isBaseAt e0
  obtain ⟨δ, δ0, up⟩ := exists_upper A e0 e1
  obtain ⟨θ, t0, hθ⟩ := Degree.exists_small (b := 0) (fun θ => max (θ - ε) (max (θ ^ 2 - η) (48 * θ - (ε / 9) ^ 6))) (by simp [e0, η0])
  simp only [max_lt_iff, sub_neg] at hθ
  have t1 : θ ≤ 1 := by linarith
  have t2 := pow_le_one₀ (n := 2) t0.le t1
  obtain ⟨q, q1, lq⟩ : ∃ q > 1, log q = θ ^ 2 / 15 := ⟨_, one_lt_exp_iff.2 (by positivity), log_exp _⟩
  have q0 := one_pos.trans q1
  obtain ⟨w, w0, wide⟩ := exists_wide (C + 4) (by positivity) q1 (by linarith) A.rich V.le
  obtain ⟨ζ, ζ0, hζ⟩ := Degree.exists_small (b := 0) (fun ζ => max (max (ζ - θ) (max (1 + ζ - q) (2 * ζ - w)))
    (max (q ^ 4 + ζ ^ 2 / w - q ^ 5) (max (6 * ζ ^ 2 / w - (θ ^ 2 / 15) ^ 2) (26 * ζ / w - θ)))) (by simp [t0, q1, w0, pow_lt_pow_iff_right₀])
  obtain ⟨r, r0, hr⟩ := Degree.exists_small (b := 0) (fun r => max (r / w + r / c₁ - 1) (max (6000 / ζ ^ 2 * r - 1) ((2 * r + r / c₁) / ζ ^ 2 - δ))) (by simp [δ0])
  obtain ⟨c, cp, hc⟩ := Degree.exists_small (b := 0) (fun c => max (c - w) (max (c - c₁ * r) (c * (q + q ^ 4) - ζ ^ 2))) (by simp [w0, c0, r0, ζ0])
  simp only [max_lt_iff, sub_neg] at hζ hr hc
  obtain ⟨⟨zt, zq, zw⟩, z5, z6, z26⟩ := hζ
  have z1 : ζ ≤ 1 := by linarith
  have z2 := pow_le_one₀ (n := 2) ζ0.le z1
  refine ⟨c, cp, fun z z0 t => ?_⟩
  have d0 := mul_pos r0 z0
  have dz : r * z / c₁ ≤ z := by linear_combination z * (hr.1 + div_pos r0 w0)
  obtain ⟨u, u0, du⟩ : ∃ u > 0, (1 + 3 * (θ ^ 2 / 15)) * u = r * z := ⟨r * z / (1 + 3 * (θ ^ 2 / 15)), by positivity, by field⟩
  have ud : u ≤ r * z := du ▸ le_mul_of_one_le_left u0.le (by simp; positivity)
  obtain ⟨t₁, s', f₁, ws, base⟩ := base _ d0 t
  have ds (i) := (A.deg_prod s' i).trans ((weightedDegree_le_weight ..).trans ws)
  obtain ⟨M, K, t₂, f₂, g, up⟩ := up (b := 2 * (r * z) + r * z / c₁) t ζ0 zt.le t1 hθ.2.2.le u0 ud (A.alg s') fun i => by grw [ds]
  obtain ⟨M', K', g', abs⟩ := exists_gauge A (f₁.union f₂) u0 ζ0 z1 (by positivity) (by linarith) du
  obtain ⟨s, wt, pow, ab⟩ := A.exists_absorbs (t := {M, M'}) (pow_pos ζ0 2) z2 u0 (by simp)
  obtain ⟨μ, p, wide⟩ := wide _ (A.alg s).1 (by grw [pow 2 one_le_two, Nat.cast_ofNat, log_le_sub_one_of_pos two_pos]; linarith)
  refine ⟨s, s', q * μ, q ^ 4 * μ, by grw [wt, ud, ← mul_assoc, hr.2.1, one_mul], ws.trans dz, by positivity, by positivity, fun {Y N B D Γ Γ'} y e a a' kΓ eq => ?_⟩
  have aY : A.Alg Y := ⟨y.mono le_rfl V.le, Class.le_adjoin _ _ y.2⟩
  have x := e ▸ (A.alg s).mul aY
  have ⟨n, fB, ρ0⟩ := Sys.over_sys.1 x.1
  have en {X} (a : A.Alg X) : ent V.const (X * Y) = ent V.const X :=
    congrArg (· - 1) (Descent.Counting.area_congr fun _ => Sys.hull_mul_const A.rich a.1.1 y)
  replace ab : A.Absorbs (sys N B) (fun _ => u) (ent V.const (sys N B) - 2 * log u + ζ ^ 2) {M, M'} := by
    refine ⟨x, fun i => ?_, fun X m a b l => ?_⟩
    · grw [← e, ab.1.rat.deg_mul aY.rat, ab.2, (rat_of_tilt (d := fun _ => 0) aY.1 fun i _ l => by simpa using ((V.height i).tilt_const y.1 y.2 l).le).2, add_zero]
    · rw [← e, mul_right_comm, en ab.1, en (ab.1.mul a)]; exact ab.3 X m a b l
  have q4 : q * μ ≤ q ^ 4 * μ := by gcongr; exact le_self_pow₀ q1.le (by simp)
  have err : c * (q * μ) * exc N B + c * (q ^ 4 * μ) * exc N B ≤ ζ ^ 2 * exc N B * μ := by linear_combination exc N B * μ * hc.2.2.le
  have aΓ := eq ▸ (a.sup a' q4).mono err
  obtain ⟨wO, P, aP, full, top, ex, lo, hi⟩ := exists_pad_piece x g g' (g.small (by simp) ab) (g'.small (by simp) ab) kΓ aΓ
    (a'.mono (by linarith [a.error_nonneg])) p ζ0 z1 w0 (by gcongr) q4
    (wide ρ0 (fun _ l => e ▸ Sys.hull_mul_const A.rich (A.alg s).1.1 y l) ζ0 zq.le zw.le)
  replace lo (X o Λ) (z : Λ ≥ 0) := (lo X o Λ z).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right z26.le z))
  replace hi (Λ) (z : Λ ≥ 1) := (hi Λ z).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right z26.le (by linarith)))
  have pad : A.Pad P (max 1 μ / (r * z) ^ 2) (fun _ => r * z) 0 (θ ^ 2) (t₁ ∪ t₂) := by
    have e : max 1 μ / (r * z) ^ 2 * (r * z * (r * z)) = max 1 μ := by field
    have b := abs P aP (ex.trans z6.le)
    have l := ent_le_log (μ := q ^ 5 * max 1 μ) aP.1.1 (one_le_mul_of_one_le_of_one_le (one_le_pow₀ q1.le) (by simp))
      fun Λ z => by grw [top Λ z, ← add_mul, z5, ← le_max_right]
    rw [log_mul (by positivity) (by positivity), log_pow, Nat.cast_ofNat] at l
    refine ⟨⟨aP, b.2, fun X m x e h => ?_⟩, fun _ => d0, by simp [e], ?_⟩
    · rw [log_div (by positivity) (by positivity), log_pow, Nat.cast_ofNat]; linarith [b.3 X m x e h]
    · rw [e, cap_eq aP.1.1 (le_max_left ..), add_zero]
      obtain h | h := max_choice 1 μ <;> rw [h]
      exacts [aP.1.hull_of_le_one zero_le_one le_rfl, full]
  have b := (base _ _ (pad.mono le_rfl hθ.2.1.le Set.subset_union_left)).mono le_rfl (show c * z ≤ _ by linear_combination z * hc.2.1.le) dz le_rfl
  have aO := alg_piece x kΓ a'.mem ((mul_pos w0 ρ0).trans_le wO)
  have aB := aO.mul (A.alg s')
  refine ⟨by grw [hc.1, wO], _, aB.1, b.pos, b.one_le, fun i Λ l => ?_, fun {X a Λ} x l z => ?_, fun {X a Λ} m x l z =>
    up (pad.mono le_rfl le_rfl Set.subset_union_right) aO.1 lo hi X m x a (fun i => by grw [← l i, ← hr.2.2]; exact le_of_eq (by ring)) Λ z⟩
  · grw [aB.rat.tilt_le i l, aO.rat.deg_mul (A.alg s').rat, ds, (rat_of_tilt (d := fun _ => r * z / w) aO.1 fun i Λ l => ?_).2]
    · linear_combination z * hr.1.le
    have t := Yomdin.IsSuperadditive.tilt (V.height i) l
    have i₁ := t.add_le a'.mem n fB a'.le
    have i₂ := t.add_le kΓ n (Class.sup _ fB (V.le a'.mem)) (le_sup_left.trans aΓ.le)
    have z (N B) := mul_nonneg (exc_nonneg N B) ((V.height i).tilt_nonneg (sys N B) l)
    simp only [Sys.rank_sys] at i₁ i₂
    rw [le_div_iff₀ w0]
    refine le_of_mul_le_mul_right ?_ ρ0
    linear_combination i₁ + i₂ + z Γ' B + z N (B ⊔ Γ' ⊔ Γ) + exc N B * (x.rat.tilt_le i l + ab.2 i + ud) +
      mul_le_mul_of_nonneg_right wO ((V.height i).tilt_nonneg (sys Γ (B ⊔ Γ')) l)
  · have k0 := b.pos
    grw [b.lower x l z, mul_assoc, lo _ ((A.alg s').1.mul x) _ (by positivity), add_div, ← mul_assoc θ, mul_div_cancel_right₀ _ k0.ne', hθ.1, mul_assoc (sys ..)]
    linarith [mul_nonneg e0.le z]

end RankTwoForms.Heights.Sections

import Gln.GaussianModel.RankTwo.Multipliers.Jets.Schwarz

namespace RankTwoForms.Origin.Small
open GaussianFoundations GaussianFoundations.Galois Maass Varieties Lin.Sub Filter Topology SubsystemClass Hulls

variable {K : Ground} {O : Origin K} {B : Ball} {u : ℕ → ℕ} {P : ℕ → Sys (Fun K.k)} {ε Λ d : ℝ}

theorem hull_le (h : O.Small B) (t : Tendsto u (hyperfilter ℕ) atTop) (p : (K.scaled u).Rational P) (v : O.variation B u P ≤ ε) (e : 0 < ε)
    (b : ∀ i, 1 + (K.S.cls (O.prod B.members)).1 i + (K.scaled u).deg P i ≤ d) :
    ∀ᶠ n in hyperfilter ℕ, ∀ Λ ≥ 0, (P n).hull K.S.V.const Λ ≤ 7 * ε * Λ + 2 * (d / ε) ^ 2 / O.weight B := by
  have line := O.line_power t B.members
  obtain ⟨T, c⟩ := exists_computes (𝓕 := K.scaled u) (X := fun m : ℕ => O.power B.members u * P ^ m) fun m => (line.rational.mul (p.pow m)).over
  have w := T.line.rational.mul (line.rational.mul p)
  have deg (i) : (K.scaled u).degree i ((K.scaled u).cls (T.sys * (O.power B.members u * P))) ∈ Set.Icc 1 d := by
    have := tendsto_nhds_unique tendsto_const_nhds ((Nagata.hasTerms_pow t (O.fixed_prod B.members)).fst t i)
    rw [degree_cls line.rational] at this
    rw [degree_cls w, deg_mul T.line.rational (line.rational.mul p), deg_mul line.rational p, T.isPad.box.even.deg_eq, Pi.one_apply]
    constructor <;> linarith [b i, deg_nonneg (𝓕 := K.scaled u) P i, deg_nonneg (𝓕 := K.scaled u) (O.power B.members u) i]
  have d0 : 0 < d := one_pos.trans_le ((deg 0).1.trans (deg 0).2)
  have q0 : 0 < (d / ε) ^ 2 := by positivity
  have few : (K.scaled u).hullIn (T.sys * (O.power B.members u * P)) T.κ ((d / ε) ^ 2) ≤ ε * (d / ε) ^ 2 := by
    rw [(pow_one P ▸ c 1 : T.Computes (O.power B.members u * P)) _ q0.le]
    refine abs_le_of_sq_le_sq' ((hull_pow_le w q0.le).trans ?_) (by positivity) |>.2
    grw [volume_eq_vol (.cls _), vol_eq_dot, dot_self_le_degrees, mul_le_mul (deg 0).2 (deg 1).2 (zero_le_one.trans (deg 1).1) d0.le]
    apply le_of_eq; norm_num; field_simp
  have η : 0 < ε / 100 := by positivity
  filter_upwards [p.over, Stable.eventually_hull_le w.over T.isPad.unit_pos q0.le (few.trans_lt (lt_mul_left (by positivity) (by norm_num : (1 : ℝ) < 1.1))),
    h.mass t T .one ((c 0).counts (line.mul .one)) (lt_add_one _) η, h.schwarz_whole t T p η,
    O.eventually_centreImageRankLeak_kernel_le B p.over (v.trans_lt (by linarith : ε < 1.1 * ε))] with n o few mass sch var Λ l
  have w0 := h.weight_pos
  have κ0 := T.isPad.unit_pos n
  generalize (d / ε) ^ 2 = q at *
  obtain e1 | e1 := le_total 1 ε
  · exact (o.hull_le l).trans (le_add_of_le_of_nonneg (by nlinarith only [e1, l]) (by positivity))
  obtain ⟨H, N, A, s⟩ := (O.moving B (u n) * full (T.sys n * 1)).exists_rep
  have ⟨m, whole, ρ⟩ := O.moving_of_eq B _ ((T.over n).mul .one) s
  obtain ⟨R, m, leak, j⟩ : ∃ R, K.Moving R N A ∧ O.centreImageRankLeak B (u n) R N A ≤ ε / 100 * exc N A ∧
      |exc N R - O.weight B * T.κ n * exc N A| ≤ ε / 100 * (O.weight B * T.κ n * exc N A) :=
    have r := isMinimiser m.source (mul_nonneg (add_nonneg (Growth.vol_nonneg (.cls _)) zero_le_one) κ0.le) A
    ⟨_, m.sup (.of_const r.mem m.source m.kernel r.le), (mass H N A _ s r).2⟩
  obtain ⟨M, D, S, or, on, oa, -, om, od, eq⟩ := (P n).exists_apart₄ R N A ⊥
  have ⟨km, fd, r0⟩ := Sys.over_sys.1 (eq ▸ o)
  replace whole : sys (N ⊓ M) (A ⊔ D) = T.sys n * O.prod B.members ^ u n * P n := by rw [← sys_mul on oa om od, whole, eq, mul_one, mul_comm (T.sys n)]
  obtain ⟨J, min⟩ : ∃ J, IsMinimiser K.S.V.const (q * T.κ n) (N ⊓ M) (A ⊔ D) J := ⟨_, isMinimiser (Class.inf _ m.source km) (by positivity) _⟩
  rw [← mul_assoc, Pi.mul_apply, Pi.mul_apply, ← whole, Sys.hull_sys, excess_inf_sup_of_on_compl₂ on oa om od, div_le_iff₀ (mul_pos ρ r0)] at few
  have mj := Ground.Moving.of_const min.mem min.source (Class.sup _ m.kernel fd) min.le
  have mk := (Ground.Moving.of_const min.source min.source mj.kernel le_rfl).inf (Class.sup _ m.part fd)
  have share : exc J (A ⊔ D) ≤ 1.1 * ε * (exc N A * exc M D) := le_of_mul_le_mul_left (by linarith only [min.mul_share_le.trans few]) (mul_pos q0 κ0)
  replace sch := sch _ _ _ whole (mk.sup mj).part (mk.sup mj).le
  rw [exc_sup_eq_sub_of_le min.le, excess_self_inf₃, excess_inf_right_of_le₂ min.le, excess_inf_sup_of_on_compl₂ on oa om od, excess_inf_sup_of_on_compl₂ on or om od] at sch
  have ⟨lo, hi⟩ := abs_le.1 j
  have small : exc J (R ⊔ D) ≤ 6.65 * ε * (O.weight B * T.κ n * exc N A * exc M D) := by
    linear_combination sch + exc M D * hi + 3 * (O.weight B * T.κ n) * (O.centreImageRankLeak_sup_le B (u n) mk mj + O.centreImageRankLeak_le_excess_of_const B (u n) mj min.mem + share +
      O.centreImageRankLeak_add_le B (u n) m km fd or on oa om od + exc M D * leak + exc N A * var M D eq)
  have key := le_unnormalisedHull_inf_sup (B := R) K.S.V.rich l km m.source om od (by rwa [compl_compl]) (by rwa [compl_compl])
  grw [inf_comm, sup_comm, rawHull_le (N := N ⊓ M) l min.mem, small, min.corank_le_unnormalisedHull.trans few] at key
  have : 0 ≤ rawHull K.S.V.const Λ M D := unnormalisedHull_nonneg l
  rw [← eq, Sys.hull_sys, div_le_iff₀ r0]
  refine le_of_mul_le_mul_left ?_ (by positivity : 0 < 0.95 * (O.weight B * T.κ n * exc N A))
  linear_combination key + rawHull K.S.V.const Λ M D * (lo + O.weight B * T.κ n * exc N A * (by linarith only [e1] : ε / 100 ≤ 0.05)) +
    T.κ n * exc N A * exc M D * (0.8 * q0.le + 1.1 * q * e1 - 1.9 * div_mul_cancel₀ q w0.ne')

theorem hullIn_le (h : O.Small B) (t : Tendsto u (hyperfilter ℕ) atTop) (p : (K.scaled u).Rational P) (v : O.variation B u P ≤ ε) (e : 0 < ε)
    (b : ∀ i, 1 + (K.S.cls (O.prod B.members)).1 i + (K.scaled u).deg P i ≤ d) (l : 0 ≤ Λ) :
    (K.scaled u).hullIn P 1 Λ ≤ 7 * ε * Λ + 2 * (d / ε) ^ 2 / O.weight B :=
  le_of_tendsto (tendsto_hullIn p.over (fun _ => one_pos) l) <| (h.hull_le t p v e b).mono fun n h => by
    rw [Pi.one_apply, mul_one, div_one]; exact h Λ l

end RankTwoForms.Origin.Small

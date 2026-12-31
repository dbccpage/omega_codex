import Gln.GaussianModel.SteinbergForms.Definite.WangSpecialCase.Model.Chow
import Gln.GaussianModel.SteinbergForms.Definite.WangSpecialCase.Model.SpecialPointTranslation
import Gln.GaussianModel.SteinbergForms.Definite.WangSpecialCase.Deformation.Defs

noncomputable section

namespace SteinbergForms.Definite.Wang.Coordinates

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Motives Maass RankTwoForms SteinbergRankThree.Half Theta CM SteinbergForms.Deform SteinbergForms.Model Filter Topology MeasureTheory Set
open SteinbergRankThree (AdicField)

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {num : Qbar →+* Cl} {z : Hs₂} {t h : (Full D)ˣ} {R : Set Site}
variable (𝒟 : HasTurns K num z t) (vertex : z ∈ region Hs₂ 0) (fit : t ∈ fits {column}) {X : Variety K 𝔾 Lam.Point}
  (frames : X.frames = Lam.frames K) {p : Pattern K D} (level : p.AtLevel) (countable : R.Countable) (on : p.In (On R))
include 𝒟 vertex fit frames level countable on

set_option maxHeartbeats 800000 in
theorem exists_sections (𝒰 : Ultrafilter ℕ) : ∃ C : ℕ, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ w ∈ Icc (ε ^ C) (ε ^ C)⁻¹, ∀ h, Plain h → modulus h = 1 → ∃ V ∈ 𝓝 (1 : Gd),
    ∀ r : ℕ → Width, (∀ i, (r i).Pos ∧ r i 0 ≤ r i 1) → ∃ (U : ℕ → _) (Y : ℕ → _),
      (∀ i, U i ∈ X.full.frames ∧ (U i).width = w • r i ∧ (U i).space = ⊤ ∧ Disjoint R (U i).sites) ∧
        ∀ κ, IsTurn κ → ∀ᶠ y in Length.typical, ∀ᶠ i in 𝒰, ∀ (g : NormOneGroup D FullAdeleRing) u, g.1 ∈ fits {column} → G.toGc u ∈ realFactor.rotations → Full.toG g * u = y →
          Sections (G := 𝔾) (fun ψ => (U i).K ((address κ)⁻¹ • Lam.place (G.toGc y) z) (r i • ψ)) V w (ε ^ C) ε (Y i) (p.value (special K num (t * (g.1 * κ)) h (r i))) := by
  obtain ⟨d, c, c0, regular⟩ := exists_regular_adic
  have d0 := p.degree_pos
  have s0 := p.slack_pos
  obtain ⟨M, m₀, m₁, m₂, m₃⟩ := ((eventually_ge_atTop (1 : ℝ)).and ((eventually_ge_atTop p.degree⁻¹).and ((eventually_ge_atTop (p.degree + p.slack)).and
    (eventually_all.2 fun a => eventually_ge_atTop (|p.order a| + p.slack))))).exists
  obtain ⟨b, deform⟩ := 𝒟 (Option (Fin p.n)) (·.elim p.probe p.site) (level.imp fun _ h => Option.rec h.1 h.2) M (by linarith)
  obtain ⟨C, chow⟩ := chow (K := K) (α := Fin p.n) b
  have lim (a : ℝ) {b : ℝ} (h : 0 < b) : ∀ᶠ ε in 𝓝[>] 0, a * ε < b := nhdsWithin_le_nhds (((continuous_const_mul a).tendsto' 0 0 (mul_zero _)).eventually_lt_const h)
  have pow : Tendsto (fun ε : ℝ => ε ^ (3 * d + 2)) (𝓝[>] 0) (𝓝[>] 0) :=
    ((continuous_pow _).tendsto' 0 0 (by simp)).inf (tendsto_principal_principal.2 fun _ h => pow_pos h.out _)
  refine ⟨(3 * d + 2) * C + 1, ?_⟩
  filter_upwards [self_mem_nhdsWithin, lim 2 one_pos, lim 9 (mul_pos c0 s0), lim 1 (mul_pos c0 d0), lim (p.degree + p.slack) c0, lim Lam.rate one_pos,
    pow.eventually chow, lim 1 Lam.rate_pos] with ε (e0 : 0 < ε) e₁ e₂ e₃ e₄ e₅ ⟨W, ⟨W2, W1⟩, chow⟩ e₆
  have W0 := one_pos.trans_le W2
  have e1 : ε ≤ 1 := by linarith
  have r0 := Lam.rate_pos
  obtain ⟨n, n₁, n₂⟩ : ∃ n : ℕ, 8 / ε ≤ n ∧ n * ε ≤ 9 := ⟨_, Nat.le_ceil _, by grw [Nat.ceil_lt_add_one (by positivity)]; field_simp; linarith⟩
  have n0 : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) n₁
  have : NeZero n := ⟨mod_cast n0.ne'⟩
  have tiny : ε ^ (3 * d + 2) ≤ ε / 2 := (pow_le_pow_of_le_one e0.le e1 le_add_self).trans (by nlinarith only [e0, e₁])
  refine ⟨Lam.rate * W, ⟨by grw [← W2, pow_le_of_le_one e0.le e1 (by simp)]; linarith only [e₆],
    by grw [W1, pow_succ _ (_ * C), pow_mul]; field_simp; exact e₅.le⟩, fun h plain mod => ?_⟩
  obtain ⟨B, bound, deform⟩ := deform h plain mod
  obtain ⟨δ, δ0, V, nhd, chow⟩ := chow B bound
  refine ⟨V, nhd, fun r pos => ?_⟩
  let τ (j : ℕ) := p.slack * ((min j n : ℕ) / n)
  have τ0 (j) : 0 ≤ τ j := by positivity
  have τ1 (j) : τ j ≤ p.slack := mul_le_of_le_one_right s0.le ((div_le_one n0).2 (by simp))
  choose 𝒳 fixed computes using fun i j => deform (p.degree + τ j) ⟨by linarith [inv_le_of_inv_le₀ d0 m₁, τ0 j], by linarith [τ1 j]⟩
    (·.elim (ε ^ 2) (p.order · - τ j)) (Option.rec ((abs_sq ε).trans_le ((pow_le_one₀ e0.le e1).trans m₀)) fun a =>
      (abs_sub ..).trans (by linarith [abs_of_nonneg (τ0 j), τ1 j, m₃ a])) (r i) (pos i).1 (pos i).2
  obtain ⟨_, m, -⟩ := X.exists_frame Width.pos_one
  obtain ⟨A, -⟩ := frames.le m
  choose A width _ off using fun i => Lam.exists_framing_disjoint A.label ((pos i).1.smul W0) countable
  choose S le key using fun i j => chow (r i) (pos i).1 (𝒳 i j) (𝒳 i (j + 1)) (fun g u m => fixed _ _ g u (G.toGc_eq_one.2 m ▸ one_mem _)) (A i) (width i)
    p.mark (fun a => On.mono (on.mark a) (off i).subset_compl_right)
  choose U Y copy space away stack using fun i => p.exists_sections n on countable (T := (A i).frame) (off i) (le i)
  replace width (i) : (A i).frame.width = (Lam.rate * W) • r i := (congrArg _ (width i)).trans (mul_smul ..).symm
  refine ⟨U, Y, fun i => ⟨⟨_, frames.ge ⟨A i, 1, Frame.translate_one _⟩, copy i⟩, (copy i).width.trans (width i), space i, away i⟩, fun κ turn => ?_⟩
  obtain ⟨𝔡⟩ := nonempty_shift turn
  filter_upwards [𝔡.tendsto.eventually <| eventually_all.2 fun j : Fin n =>
    eventually_generic 𝒰 (fun i => (pos i).1) (𝒳 · j) (𝒳 · (j + 1)) (fun _ => p.mark) (𝔡.mem vertex) δ0] with y generic
  filter_upwards [eventually_all.2 generic] with i generic g u fits rot e
  rw [← 𝔡.place]
  replace fits := mul_mem fits ((turn_plain turn).fits _)
  replace rot : G.toGc (G.conj (Full.toAddr κ⁻¹) u) ∈ realFactor.rotations := by
    obtain ⟨a, m, e⟩ := rot
    exact ⟨a, m, by rw [← LeafGroup.conj_toGc, ← e]; exact (conj_incl (turn_plain (turn_inv turn)) a).symm⟩
  have reg : p.Regular (special K num (t * (g.1 * κ)) h (r i)) d c := regular (.inr rfl) (mul_mem (mul_mem fit fits) ((plain.dilate _).fits _)) p num _
  have computes (j) : ((𝒳 i j).fibre (𝔡.move y) 1 (unitMat 𝔡.δ • z)).Computes (p.config (special K num (t * (g.1 * κ)) h (r i)) (τ j) (ε ^ 2)) := by
    rw [← e, 𝔡.move_mul, fixed _ _ _ _ rot, Pattern.config]
    convert 𝔡.computes _ vertex (computes i j _ (mul_mem (mem_units g) turn.unit) fits (turn.norm.imp fun _ e => by simp [e.1]) _ (𝔡.move (Full.toG g))
      (by simp [𝔡.val_move])) using 3 with a
    cases a <;> rfl
  generalize special K num (t * (g.1 * κ)) h (r i) = x at reg computes
  have gap {a b : ℝ} (e : a - b = 1) : ε ^ 2 < c * (p.slack * (a / n) - p.slack * (b / n)) := by
    rw [← mul_sub, ← sub_div, e]; field_simp; nlinarith only [e0, n₂, e₂]
  have mass (j) : ε ^ (3 * d + 2) ≤ (p.config x (τ j) (ε ^ 2)).mass := by
    have := τ0 j
    refine le_trans ?_ (reg.mass this (by positivity) (by nlinarith only [e0, e1, e₃, mul_nonneg c0.le this]))
    grw [pow_le_pow_of_le_one e0.le e1 le_self_add, pow_mul, τ1]; gcongr; field_simp; linarith only [e₄]
  have param {j} (l : j ≤ n) : τ j = p.slack * (j / n) := by simp only [τ, min_eq_left l]
  have key (j) (l : j < n) := key i j _ (𝔡.mem vertex) (𝔡.move y) _ _ (generic ⟨j, l⟩) (computes _) (computes _) (by
    rw [param l.le, param l]; exact reg.fills (by positivity) (by positivity) (by positivity) (gap (by simp)).le (gap (by simp)).le) (mass _) (mass _)
  refine ⟨le_trans ?_ ((stack i x (ε ^ (3 * d + 2)) (by positivity)).1 fun j l => le_trans ?_ (key j l).1), fun {f η} s le ⟨η0, η1⟩ =>
    (stack i x _ (by positivity)).2 _ _ fun j l => le_trans (excess_mono₃ le_rfl (sup_le_sup ?_ ?_)) (((key j l).2 _ s (isClosed_tsupport f).measurableSet η
      ⟨η0, η1.trans (pow_mul ε .. ▸ pow_le_pow_of_le_one e0.le e1 le_self_add)⟩).trans ?_)⟩
  · grw [tiny, ← n₁]; field_simp; linarith
  · refine mul_le_mul_of_nonneg_right (sub_le_sub_right ?_ _) (rk_nonneg _)
    rw [param l.le]
    simpa using (reg.fills_step (by positivity) (gap (a := j) (b := j - 1) (by simp)).le).excess_le_reading_of_fills (param l.le ▸ (pow_pos e0 _).trans_le (mass j)) ⊥
  · refine (A i).source.sub_mono (Lam.cellKer_anti fun ⟨u, a⟩ m => ?_)
    change (u, a) ∈ r i • (fun _ => η : Width) • Cell.cube f at m
    rw [Cell.scale_scale (pos i).1, Cell.mem_scale_cube ((pos i).1.mul (Width.pos_const.2 η0))] at m
    exact ⟨subset_closure fun e => (m.1 0).asymm (by simpa [e] using m.2 0), fun k =>
      (m.2 k).le.trans ((mul_le_of_le_one_right (mul_pos ((pos i).1 k) η0).le (le u)).trans_eq (mul_comm ..))⟩
  · rw [param l]; exact reg.span_le_step (by positivity) (by positivity) (gap (by push_cast; ring))
  · rw [(A i).frame.rk_space, width, DimGroup.vol_smul, DimGroup.vol_smul, div_pow]
    have := 𝔾.vol_pos (pos i).1; have := Lam.cellUnit_pos (A i).label.toCuts
    grw [tiny.trans (half_le_self e0.le)]
    refine le_of_eq (show _ = _ * (Lam.cellUnit (A i).label.toCuts * _) by field_simp)

theorem exists_limit (𝒰 : Ultrafilter ℕ) (free : (𝒰 : Filter ℕ) ≤ atTop) : ∃ C : ℕ, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ w ∈ Icc (ε ^ C) (ε ^ C)⁻¹,
    ∀ h, Plain h → modulus h = 1 → ∃ V ∈ 𝓝 (1 : Gd), ∀ s : Width, s.Pos → ∃ U ∈ Variety.limits 𝒰 ratio fun _ => X.full,
      U.width = w • s ∧ U.space = ⊤ ∧ Disjoint R U.sites ∧ ∃ Y, ∀ κ, IsTurn κ → ∀ᶠ y in Length.typical, ∀ (g : NormOneGroup D FullAdeleRing) u, g.1 ∈ fits {column} →
        G.toGc u ∈ realFactor.rotations → Full.toG g * u = y → Sections (G := 𝔾) (fun ψ => U.K (fun _ => (address κ)⁻¹ • Lam.place (G.toGc y) z) (s • ψ)) V w (ε ^ C) ε Y
          (ulim 𝒰 fun i => p.value (special K num (t * (g.1 * κ)) h (ratio i * s))) := by
  refine (exists_sections 𝒟 vertex fit frames level countable on 𝒰).imp fun C e => (e.and eventually_mem_nhdsWithin).mono
    fun ε ⟨⟨w, q, k⟩, e0⟩ => ⟨w, q, fun h a b => ?_⟩
  replace q := (pow_pos e0.out C).trans_le q.1
  refine (k h a b).imp fun V => .imp_right fun k s pos => ?_
  have r (i) := (ratio_pos i).mul pos
  let P (i) := (ratio i * s) 0 ≤ (ratio i * s) 1
  have late : ∀ᶠ i in 𝒰, P i := free ((tendsto_natCast_atTop_atTop.eventually_ge_atTop (s 0 / s 1)).mono fun i l =>
    show 1 * s 0 ≤ (i + 1) * s 1 by linarith [(div_le_iff₀ (pos 1)).1 l, pos 1])
  obtain ⟨U, Y, good, k⟩ := k (fun i => if P i then ratio i * s else 1) fun i => by split; exacts [⟨r i, ‹_›⟩, by simp]
  have (i : ℕ) : ∃ T, (T ∈ X.full.frames ∧ T.width = ratio i * w • s ∧ T.space = ⊤ ∧ Disjoint R T.sites) ∧ (P i → T = U i) := by
    by_cases e : P i
    · exact ⟨U i, by simpa only [ite_eq_left e, mul_smul_comm] using good i, fun _ => rfl⟩
    obtain ⟨T, m, width⟩ := X.exists_frame ((ratio_pos i).mul (pos.smul q))
    obtain ⟨U, c, r, o⟩ := T.exists_copy_on (R := Rᶜ) fun f => not_countable_univ (union_compl_self R ▸ countable.union f.countable)
    exact ⟨U, ⟨⟨T, m, c⟩, c.width.trans width, eq_of_le_of_rk_le le_top (by simp [r]), (subset_compl_iff_disjoint_left.1 o)⟩, fun h => (e h).elim⟩
  choose T good eq using this
  obtain ⟨U, m, a, b, c, Z, l⟩ := Model.exists_limit (V := V) (w := w) (θ := ε ^ C) (ε := ε) 𝒰 X.full countable (pos.smul q) good Y
  refine ⟨U, m, a, b, c, Z, fun κ turn => (k κ turn).mono fun y k g u a b c => l s _ _ (fun _ => Pattern.on_value _ on) ?_⟩
  filter_upwards [k, late] with i k e
  simpa only [ite_eq_left e, eq i e, Cell.scale_scale (ratio_pos i)] using k g u a b c

end SteinbergForms.Definite.Wang.Coordinates

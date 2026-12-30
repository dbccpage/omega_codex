import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Terms.NarrowUnitSurjectivity
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Free.ApproximateSections
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.UniformModulus.Defs

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Model Model.Over Matrix NearSectionPair
open Grand.Limit (Divisors)

local notation "Cv" => Grand.Limit.IsConvex

variable {P F ρ ι : Type} [Divisors P] [OpField F] [Fintype ρ] [DecidableEq ρ] {d p q : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {B : Ground} {A : B.Tame tripleUltrafilter} {ε t : ℝ}

theorem exists_units {D : P → ℝ} (cv : Cv D) {s : ℕ × ℕ × ℕ → Y.Ring} (m : ∀ q, s q ∈ Y.all.sec D) (unit : IsUnit (Y.seq s)) : ∃ t, Y.seq t = Y.seq s ∧ ∀ q, t q ∈ Y.all.sec D ∧ IsUnit (t q) := by
  choose z n x l u using fun q => Model.Over.exists_completion cv (m q)
  have null : mk₃ (UltraPower.mk late <| x ·) = 0 := norm_le_zero_iff.1 <|
    (le_of_tendsto_of_tendsto' (tendsto_mk₃ _) ((tendsto_mk₃ (Y.fn <| s ·)).const_sub 1) l).trans (sub_nonpos.2 (show 1 ≤ ‖Y.seq s‖ from
      le_trans (by simp) (rank_mul_le_left _ unit.unit⁻¹.1)))
  refine ⟨s + z * (Y.const <| x ·), ?_, fun q => ⟨add_mem (m q) (add_zero D ▸ Y.all.mul (n q) (Y.const_mem_sec _)), u q⟩⟩
  rw [map_add, map_mul, show Y.seq (Y.const <| x ·) = emb Y.flat.C _ (mk₃ (UltraPower.mk late <| x ·)) from (congrArg mk₃ (funext fun _ => fn_const ..)).trans (emb_mk₃ _).symm, null, map_zero, mul_zero, add_zero]

theorem exists_longer (R : Inner Y H A) (h : B.SplitsAt tripleUltrafilter) (c : B.Cell tripleUltrafilter) (m) {a u b : Deg H} {s} (j : Joins a (a + u) s) (unit : IsUnit (Y.seq s)) (p : Cv u.1) (q : Cv (b - (a + u)).1) :
    ∃ t, Joins a b t ∧ (∀ q, IsUnit (t q)) ∧ Mx.rk (R.on c m a b t) ≤ Mx.rk (R.on c m a (a + u) s) := by
  obtain ⟨⟨t, e, k⟩, z, mem, inv, -⟩ := And.intro (exists_units (by rwa [add_sub_cancel_left]) j.3 unit) (Free.exists_scalar (Y := Y) q)
  have x : Joins a (a + u) t := ⟨j.1, j.2, (k · |>.1)⟩
  have y : Joins (a + u) b fun _ => z := ⟨j.2, Near.Second.convex_of j.2 q zero_le_one (by module), fun _ => mem⟩
  refine ⟨_, y.mul x, fun q => inv.mul (k q).2, ?_⟩
  have sub : Joins a (a + u) (t - s) := ⟨j.1, j.2, fun q => sub_mem (x.3 q) (j.3 q)⟩
  have same := R.add sub j
  rw [sub_add_cancel, R.null sub (by rw [map_sub, e, sub_self]), zero_add] at same
  rw [Inner.on, ← R.mul x y, h.mat_mul _ _ (R.isLocal y) (R.isLocal x), same]; exact Mx.rk_mul_le_right ..

theorem eventually_steps {a b t : ℝ} (a0 : 0 < a) (b0 : 0 < b) (t0 : 0 < t) (lt : a < t * b) : ∀ᶠ m : ℕ in atTop, ∃ j k : ℕ, k ≤ t * j ∧ a * m ≤ k ∧ j + 2 ≤ b * (m + 1) := by
  filter_upwards [(tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.2 lt)).eventually_ge_atTop (1 + 3 * t), (tendsto_natCast_atTop_atTop.const_mul_atTop b0).eventually_ge_atTop 2] with m x y
  refine ⟨⌊b * m - 2⌋₊, ⌈a * m⌉₊, ?_, Nat.le_ceil _, by linarith [Nat.floor_le (sub_nonneg.2 y)]⟩
  grw [(Nat.ceil_lt_add_one (by positivity)).le, ← (Nat.sub_one_lt_floor _).le]; linarith

section
variable [Consts Y.C F] [Serves Y.C F] {S : Exchange Y.C F} {T : NearSectionPair H S} {M : Y.Mod H} {a b o : Deg H} {N : Sites T A}

theorem rk_twisted {L : Flat fun _ => M} {n : Deg H → ℕ} (R : ∀ a : Deg H, Cv a.1 → N.Row L (a + o) (n a)) (p : Cv a.1) (q : Cv b.1) {i j : ℕ} (h : T.Spans L fun _ : Unit => a + o)
    (e : b = a + T.deg (i, j)) : Mx.rk (R a p).P = Mx.rk (R b q).P := by
  have k (v) : T.total L (fun _ : Unit => a + o) v - mass (⊥ : Submodule Y.flat.Cᵐᵒᵖ (T.Rows L (fun _ : Unit => a + o) v)) = dim M (a + o + T.deg v) := by
    rw [mass, Rk.eq_zero le_rfl, ENNReal.toReal_zero, sub_zero, NearSectionPair.total, mass, Rk_power, Fintype.card_unit, Nat.cast_one, _root_.one_mul]
    exact tendsto_nhds_unique (L.tendsto_dim (a + o + T.deg v)) tendsto_const_nhds
  refine tendsto_nhds_unique ((Tendsto.comp ((h.grows (N := fun _ => ⊥) (fun _ _ _ _ => (Submodule.map_bot _).le)
    (((R a p).generates.tendsto_dim (R a p).1.1).congr fun _ => by rw [k])).shift (i, j)) tendsto_atTop_diagonal).congr fun n => ?_) ((R b q).generates.tendsto_dim (R b q).1.1)
  dsimp only [Function.comp]; rw [k, sq, e, map_add, whole_apply, whole_apply]; congr 2; abel

variable (M N o) in
structure Weighted where
  w : ℝ
  pos : 0 < w
  {Q : Y.Mod H}
  taut : IsTaut Q
  multiple : IsMultiple w M Q
  {L : Flat fun _ => Q} {n : Deg H → ℕ}
  R (a : Deg H) : Cv a.1 → N.Row L (a + o) (n a)
  few {a : Deg H} (c : Cv a.1) : n a ≤ ⌈Mx.rk (R a c).P⌉₊

variable (σ : Weighted M o N)

theorem Weighted.tendsto_twist (h : T.Spans σ.L fun _ : Unit => a + o) (c : Cv a.1) (p0 : 0 < p) (q0 : 0 < q) :
    Tendsto (fun n : ℕ => σ.w / (p * q) * (dim M (a + o + n • T.deg (p, q)) / n ^ 2)) atTop (𝓝 (Mx.rk (σ.R a c).P)) := by
  have e (v) : T.total σ.L (fun _ : Unit => a + o) v - mass (⊥ : Submodule Y.flat.Cᵐᵒᵖ (T.Rows σ.L (fun _ : Unit => a + o) v)) = dim σ.Q (a + o + T.deg v) := by
    rw [mass, Rk.eq_zero le_rfl, ENNReal.toReal_zero, sub_zero, NearSectionPair.total, mass, Rk_power, Fintype.card_unit, Nat.cast_one, _root_.one_mul]
    exact tendsto_nhds_unique (σ.L.tendsto_dim (a + o + T.deg v)) tendsto_const_nhds
  refine (Tendsto.comp (f := fun i : ℕ => (i * p, i * q))
    (h.grows (N := fun _ => ⊥) (fun _ _ _ _ => (Submodule.map_bot _).le) (((σ.R a c).generates.tendsto_dim (σ.R a c).1.1).congr fun _ => by rw [e]))
    (tendsto_atTop_mono (fun i => Prod.mk_le_mk.2 ⟨by nlinarith, by nlinarith⟩) tendsto_atTop_diagonal)).congr fun i => ?_
  dsimp only [Function.comp]
  rw [e, σ.multiple.dim, show whole (i * p, i * q) = i • ((p, q) : ℝ × ℝ) by simp [whole_apply], map_nsmul]; push_cast; ring

theorem Weighted.tendsto_length (h : T.Spans σ.L fun _ : Unit => a + o) (c : Cv a.1) (p0 : 0 < p) (q0 : 0 < q) :
    Tendsto (fun i : ℕ => σ.w / (p * q) * (dim M (a + o + T.deg (p, q) + 2 ^ i • T.deg (p, q)) / (2 ^ i + 1) ^ 2)) atTop (𝓝 (Mx.rk (σ.R a c).P)) :=
  ((σ.tendsto_twist h c p0 q0).comp (tendsto_atTop_mono (g := (2 ^ · + 1)) (fun i : ℕ => i.lt_two_pow_self.le.step) tendsto_id)).congr fun i => by
    rw [Function.comp, succ_nsmul', ← add_assoc]; push_cast; rfl

theorem Weighted.length_twist (h : T.Spans σ.L fun _ : Unit => a + o) (h' : T.Spans σ.L fun _ : Unit => b + o) (c c') (p0 : 0 < p) (q0 : 0 < q) (k : ℕ) (e : b = a + k • T.deg (p, q)) :
    Mx.rk (σ.R b c').P = Mx.rk (σ.R a c).P := by
  have t := ((σ.tendsto_twist h c p0 q0).comp (tendsto_add_atTop_nat k)).mul (((tendsto_const_div_atTop_nhds_zero_nat (k : ℝ)).const_add 1).pow 2)
  rw [add_zero, one_pow, _root_.mul_one] at t
  refine tendsto_nhds_unique_of_eventuallyEq (σ.tendsto_twist h' c' p0 q0) t ((eventually_gt_atTop 0).mono fun n z => ?_)
  dsimp only [Function.comp]; rw [show a + o + (n + k) • T.deg (p, q) = b + o + n • T.deg (p, q) by rw [e]; module]; push_cast; field_simp

end

variable [NeZero d] {𝔉 : Products.Lat.Frame ι X H} (W : Products.Lat.Stage 𝔉) {μ K Λ : ℝ}

set_option maxHeartbeats 3200000 in
theorem exists_isSlim (pos : μ ∈ Set.Ioc 0 1) (K0 : 0 < K) (k : ℕ) (Λ0 : 0 < Λ) {r : ℝ → ℝ} (r0 : ∀ δ > 0, 0 < r δ) : ∃ V, ∃ late ∈ 𝔉.𝒰, ∀ ω > 0, ∀ᶠ θ : ℝ in 𝓝[>] 0, ∀ n ∈ late,
    ∀ {F : Type} [OpField F] [Consts (W.Y n).C F] [Serves (W.Y n).C F] {S : Exchange (W.Y n).C F} {T : NearSectionPair H S} {B : Ground} {A : B.Tame tripleUltrafilter} {N : Sites T A} {Z : Products.GradedSubmodules (W.M n)} {E o}
      {p q : ℕ} {ψ : ℝ × ℝ} (σ : Weighted (Y := W.Y n) (Products.GradedSubmodules.quot Z) o N), letI G := 𝔉.deg 1 n
      0 < p → 0 < q → σ.w / (p * q) * W.unit n ≤ Λ → AreLong (W.Y n) K G (T.deg (p, 0)) (T.deg (0, q)) → T.HasPencils → 0 < ψ.1 → 0 < ψ.2 → (∀ δ > 0, HasSmallSampleLoss S.toTwin N.Φ (r δ • ψ) δ) →
      (∀ a : Deg H, Cv a.1 → T.Spells σ.L (a + o)) → IsTaut (W.M n) → Ends.IsTied Z k E → 0 ∈ E → Cv o.1 →
      (∀ e ∈ E, Cv (o + T.deg (p, q) + e - (3 * μ) • G).1 ∧ Cv (K • G - (o + T.deg (p, q) + e)).1) → (Sites.inner σ.R).IsSlim (K • G) (T.deg ψ) V (θ * μ / K) (2 * ω) := by
  obtain ⟨⟨m, κ, κ0, loss⟩, ⟨late, large, slim⟩, V, V0, size⟩ := And.intro (Ends.exists_modulus W pos (3 * K)) (And.intro (exists_oblique W pos K) (exists_dim W (2 * K)))
  refine ⟨V * Λ, _, loss.and (size.and large), fun ω ω0 => ?_⟩
  obtain ⟨⟨t, t0, slim⟩, δ, δ0, tiny⟩ := And.intro (slim (ω / 6 / Λ) (by positivity)) (exists_pos_mul_lt (show 0 < ω / 2 - ω / 3 by linarith only [ω0]) ⌈V * Λ + ω⌉₊)
  specialize r0 δ δ0; have μ0 := pos.1
  filter_upwards [Ioo_mem_nhdsGT t0, Ioc_mem_nhdsGT one_pos, nhdsWithin_le_nhds ((((continuous_const (y := m)).mul (Real.continuous_rpow_const κ0.le)).tendsto' 0 0
    (by simp [κ0.ne'])).eventually_le_const (show 0 < ω / Λ / (4 * (k + 1)) by positivity)), Ioo_mem_nhdsGT (show 0 < t * r δ * K / μ by positivity)]
    with θ short one (small : m * θ ^ κ ≤ _) ⟨θ0, ratio⟩ n ⟨loss, size, mem⟩ F _ _ _ S T B A N Z E o p q ψ σ p0 q0 weight legs pencils ψ₁ ψ₂ deep spells taut tied zero co room
  replace slim := @slim n mem
  have sum : T.deg (p, 0) + T.deg (0, q) = T.deg (p, q) := by rw [← map_add]; simp
  have add {x y z : Deg H} (c : Cv x.1) (k : Cv y.1) (e : z = x + y := by module) : Cv z.1 := e ▸ c.add k
  have spans {a : Deg H} (c : Cv a.1) := pencils.spans (a := fun _ : Unit => a + o) (((isFed (W.isTame.regular n)).quot Z).multiple σ.multiple σ.taut.1) σ.L fun _ => c.add co
  have lim {a : Deg H} (c : Cv a.1) := σ.tendsto_length (spans c) c p0 q0
  have ends {x u : Deg H} (c : Cv u.1) (m : x ∈ [0, u]) : Cv x.1 ∧ Cv (u - x).1 := by
    obtain e | e := List.mem_pair.1 m <;> rw [e]
    exacts [⟨.zero, by rwa [sub_zero]⟩, ⟨c, by rw [sub_self]; exact .zero⟩]
  have w0 := σ.pos; have u0 := W.pos n; have := (W.isTame.plain n).space
  have cv : Cv (θ • μ • 𝔉.deg 1 n).1 := ((legs.big.smul pos.1).smul one.1).1
  have long : Cv (T.deg (p, q)).1 := sum ▸ legs.pencil.1.1.add legs.pencil.2.1
  have bound {a : Deg H} (c : Cv a.1) (high : Cv (K • 𝔉.deg 1 n - a).1) : Mx.rk (σ.R a c).P ≤ V * Λ := le_of_tendsto' (lim c) fun i => by
    have r := (legs.pencil.1.reach_sq legs.pencil.2 (W.isTame.regular n) (a := a + o + T.deg (p, q)) (by rw [sum]; exact add c co) (2 ^ i)).dim_le ((W.isTame.plain n).isOver _).finite
    rw [sum] at r; push_cast at r
    grw [dim_quot_le, r, size _ (add (add c co rfl) long rfl) (add high (room 0 zero).2), ← weight]; exact le_of_eq (by field_simp)
  have near {a δ : Deg H} (c : Cv a.1) (high : Cv (K • 𝔉.deg 1 n - a).1) (x : Cv δ.1) (y : Cv (θ • μ • 𝔉.deg 1 n - δ).1) : |Mx.rk (σ.R a c).P - Mx.rk (σ.R (a + δ) (c.add x)).P| ≤ ω := by
    obtain ⟨z, mem, unit, -⟩ := Free.exists_scalar (Y := W.Y n) x
    refine le_of_tendsto' ((lim c).sub (lim (a := a + δ) (c.add x))).abs fun i => ?_
    have gap (e) : a + δ + o + T.deg (p, q) + e - (a + o + T.deg (p, q) + e) = δ := by abel
    have r := tied.generic (a := a + o + T.deg (p, q)) (b := a + δ + o + T.deg (p, q)) (s := z) (η := m * θ ^ κ * W.unit n) taut (W.isTame.regular n) zero (legs.twice · |>.1) (legs.twice · |>.2)
      (fun e m => Near.Second.convex_of (add c (room e m).1 rfl) (𝔉.convex_deg 1 n) (mul_pos three_pos pos.1).le (by module)) (add x (y := 0) .zero) (fun e m u i v j => by
        replace i := ends legs.pencil.1.1 i; replace j := ends legs.pencil.2.1 j
        exact loss θ one _ _ (Near.Second.convex_of (add (add c (room e m).1 rfl) (add i.1 j.1 rfl) rfl) (𝔉.convex_deg 1 n) pos.1.le (by module))
          (add (add high (room e m).2 rfl) (add legs.le (add i.2 j.2 rfl) rfl))
          (by rwa [gap]) (by rwa [gap]) z (by rwa [gap]) unit) i
    rw [sum] at r
    rw [← mul_sub, ← sub_div, abs_mul, abs_div _ (_ ^ 2), abs_of_pos (by positivity), abs_sq]
    grw [Ends.abs_dim_le (s := z) (length_quot_ne_top Z), r, small, ← le_add_of_nonneg_right (a := (2 : ℝ) ^ i) zero_le_one]
    exact le_trans (le_of_eq (by field_simp)) ((mul_le_mul_of_nonneg_left weight (div_pos ω0 Λ0).le).trans_eq (div_mul_cancel₀ _ Λ0.ne'))
  have step : (θ * μ / K) • K • 𝔉.deg 1 n = θ • μ • 𝔉.deg 1 n := by rw [smul_smul, div_mul_cancel₀ _ K0.ne', mul_smul]
  refine ⟨fun {a} c high => ?_, ?_⟩
  · rw [step, Inner.length, Inner.length, Sites.rk_one σ.R c, Sites.rk_one σ.R (a := a + θ • μ • 𝔉.deg 1 n) (c.add cv)]
    exact ⟨bound c high, by linarith only [ω0, (abs_le.1 (near c high cv (by rw [sub_self]; exact .zero))).1]⟩
  have steps {x : ℝ} {p : ℕ} (x0 : 0 < x) (p0 : 0 < p) := eventually_steps (a := θ * μ / K * x / p) (b := r δ * x / p) (by positivity) (by positivity) t0
    (lt_of_lt_of_eq (b := t * r δ * K / μ * μ / K * x / p) (by gcongr) (by field_simp))
  filter_upwards [steps ψ₁ p0, steps ψ₂ q0] with m ⟨i, k, few, x, low⟩ ⟨i', k', few', y, low'⟩ box same a c high s₀ j₀ unit
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at low low'; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at x y
  obtain ⟨b, eq⟩ : ∃ b, b = a + θ • μ • 𝔉.deg 1 n + (k • T.deg (p, 0) + k' • T.deg (0, q)) := ⟨_, rfl⟩
  have twist (i j : ℕ) : T.deg ((i * p : ℕ), (j * q : ℕ)) = i • T.deg (p, 0) + j • T.deg (0, q) := by rw [← map_nsmul, ← map_nsmul, ← map_add]; simp
  have many (i j : ℕ) : Cv (i • T.deg (p, 0) + j • T.deg (0, q)).1 := twist i j ▸ T.isConvex ⟨Nat.cast_nonneg _, Nat.cast_nonneg _⟩
  obtain ⟨s, j, us, less⟩ := exists_longer (Sites.inner σ.R) N.splits box m (b := b) j₀ unit
    (by rw [smul_add, step, ← map_nsmul, ← map_smul]; exact cv.add (T.isConvex ⟨by dsimp; positivity, by dsimp; positivity⟩))
    (by rw [eq, smul_add, step, ← add_assoc a, add_sub_add_left_eq_sub, ← twist, ← map_nsmul, ← map_smul, ← map_sub]
        exact T.isConvex ⟨by simp; linarith only [x], by simp; linarith only [y]⟩)
  have close := abs_le.1 (near c high cv (by rw [sub_self]; exact .zero))
  rw [rk_twisted σ.R (c.add cv) j.2 (spans (c.add cv)) (eq.trans (congrArg _ (twist k k').symm))] at close
  have f := j.isFree T o
  have gap (x : Deg H) : b + x - (a + x) = θ • μ • 𝔉.deg 1 n + (k • T.deg (p, 0) + k' • T.deg (0, q)) := by rw [eq]; abel
  replace cv := add cv (many k k') rfl
  obtain ⟨g, moved⟩ := exists_move_eq T.free s
  have onto := (deep δ δ0).onto (t := ω / 3) (ε := ω) (m := m) (i := (i + 2) * p) (j := (i' + 2) * q) (by positivity)
    (tiny.trans_le' (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((σ.few j.2).trans (Nat.ceil_mono (by linarith only [close.1, bound c high])))) δ0.le))
    (σ.R a c).1.1 (σ.R b j.2).1.1 (spells a c) box (f.maps σ.Q) ⟨by positivity, by positivity⟩ (by push_cast; exact ⟨low, low'⟩) same <| by
      refine le_trans (b := .ofReal (σ.w * (ω / 6 / Λ * W.unit n * ((i' + 1) * (i + 1))))) ?_ (ENNReal.ofReal_le_ofReal ?_)
      · have sec l := (W.Y n).hasSwaps.copy g (Model.Over.mem_shift (Model.Over.mem_shift (j.3 l) o) (T.deg (((i + 2) * p : ℕ), ((i' + 2) * q : ℕ))))
        rw [LinearMap.ext (Maps.lim_ofSeq σ.L f.mem f.lies (Free.seq_mem f.mem (gap _ ▸ cv))), moved]
        exact Generic.flat_seq_le σ.taut.1 σ.L (s := g • s) (by positivity) sec (by rwa [add_sub_add_right_eq_sub, gap]) fun l => coker_multiple σ.multiple σ.taut.1 w0.le (by positivity) <|
          slim (u := T.deg (p, 0)) (v := T.deg (0, q)) (a := a + o + 2 • T.deg (p, q)) ⟨T.nonneg ⟨p.cast_nonneg, le_rfl⟩, T.nonneg ⟨le_rfl, q.cast_nonneg⟩⟩ legs (by rw [sum]; exact add c (room 0 zero).1)
            (add (add high (room 0 zero).2 rfl) (sum ▸ legs.le : Cv (K • 𝔉.deg 1 n - T.deg (p, q)).1)) θ short i k i' k' few few' _ _ (by rw [twist, ← sum]; module) (by rw [eq]; abel) _ (sec l)
            ((us l).map (MulSemiringAction.toRingHom _ _ g))
      push_cast; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at weight
      grw [show (i + 1 : ℝ) ≤ i + 2 by linarith only, show (i' + 1 : ℝ) ≤ i' + 2 by linarith only]; field_simp; linarith only [weight]
  rw [← sec_eq _ _ f, ← Sites.rk_on σ.R box m j] at onto
  linarith only [onto, close.2, less, Sites.rk_one σ.R c]

end FormsAsCovers.Summit.Prime.Yoneda

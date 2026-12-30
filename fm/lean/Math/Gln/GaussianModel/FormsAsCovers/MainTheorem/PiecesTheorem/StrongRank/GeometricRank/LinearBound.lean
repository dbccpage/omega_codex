import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.GeometricRank.NaturalTests
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.GoodTest.NearlyFinite
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.ProductWithLine.SingleLine

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Strong
open Filter Topology Summit.Main _root_.FormsAsCovers.Summit.Joint Far.Short Robustness
open Robustness.Good (spot dim prime)
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Summit.Fibres (polars)
open FormsAsCovers.Summit.Transport (IsAmple Dom cost cost_twist_constant_pos)

theorem nearly_of_cauchy {P Q : Type} [Divisors P] [Divisors Q] {d m} [NeZero d] (X : Summit.Model Q d) {ζ : Summit.Exact.Class P} {V U Z} {σ : Q → P × ℝ}
    (k : ζ.IsCauchy V U Z (Summit.Exact.modelConstantsCost d) m) (pulls : Summit.Exact.Pulls σ) (cv : IsConvex (U + Z)) : ∀ᶠ H in polars Q, IsNearly X (ExactTestTheory.exact d ζ V σ H 1) := by
  have dom {u : Q → ℝ} (c : IsConvex u) := Fibres.polars_mem (Tests.Space.mem_div (Y := convex _) c)
  choose J cauchy using fun n : ℕ => k (1 / (n + 1)) (by positivity)
  filter_upwards [eventually_countable_forall.2 fun n => ExactTestTheory.eventually_stage (cauchy n _ _ pulls), dom Divisors.majorant_mem, dom (pulls cv)] with H cauchy big mem ε pos
  obtain ⟨R, one, -, above⟩ := ((eventually_ge_atTop 1).and ((IsAmple.polar (A := X.self.all.rich H)).eventually ⟨_, mem⟩)).exists
  obtain ⟨n, small⟩ := exists_nat_one_div_lt (show 0 < ε / R ^ (m + 1) by positivity)
  have eq (j) : (ζ.pull (σ · |>.1)).poly (Summit.Exact.point (V ∘ Prod.fst) Prod.snd ∘ σ) j = (ζ.line V j).rename (· ∘ σ) := by
    rw [Summit.Exact.Class.line, ← Summit.Exact.Class.pull_poly, Summit.Exact.Class.pull_pull]; rfl
  refine ⟨.proj 0 ∘ₗ Fibres.derive H (Tests.Cox.const d 0) ((ζ.line V (J n)).rename (· ∘ σ)), derive_mem _ _, fun _ _ _ _ E has => ?_⟩
  obtain ⟨S⟩ := ExactTestTheory.nonempty_stage (h := (convex Q).polar H) .polar big has
  rw [ExactTestTheory.exact, one_smul, LinearMap.sub_apply, Fibres.hilbertTest, LinearMap.comp_apply]
  refine abs_limit_sub_le ((eventually_ge_atTop (J n)).mono fun j late => ?_)
  have := cauchy n S.T S.nef S.fit R one (S.nef.2 (by rw [S.polar]; exact ⟨above, sub_mem (R • (convex _).polar H).2 mem⟩)) _ le_rfl j late S.test (M := S.ob) trivial
  rw [← S.op, map_sub, mul_one, S.mass] at this
  simp only [LinearMap.pi_apply, eq]
  exact this.trans (mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).1 small.le) (Transport.size_nonneg ..))

variable {G : Given} {C : Choices G} [C.HasGrids] {a : Choices.signs} (short : IsSound (C.shortWing a))

theorem core_le (s j p) : core (C.shortWing a) s [] j p ≤ ExactTestTheory.strict (C.T.moved C.k · |>.chain.z) C.classes.V j (spot C s p) := by
  have e : (C.T.moved C.k (spot C s p).1).chain.z = C.fast p.1 := Summit.Exact.scale_z.trans (Infinity.Pole.legs_det (C.pr p.1)).1.symm
  have : 0 ≤ j * C.fast p.1 := mul_nonneg j.cast_nonneg ((C.shortWing a).grid.first.nonneg p)
  change C.classes.V (spot C s p).1 - (max (spot C s p).2 0 + 0) - j • C.fast p.1 ≤ _
  rw [ExactTestTheory.strict, e, nsmul_eq_mul]
  exact le_min (by linarith only [this, le_max_left (spot C s p).2 0]) (by linarith only [le_max_right (spot C s p).2 0])

include short

theorem eventually_terms (s b) : ∀ᶠ H in polars _, ∀ j,
    ∀ u ∈ (((C.classes.far.ζ b).pull (spot C s · |>.1)).poly (Summit.Exact.point (C.classes.V ∘ Prod.fst) Prod.snd ∘ spot C s) j).vars, u ∈ Deg H := by
  have k := Good.hasEnds s short (g := 1) (by rw [Good.turn_one]; exact fun _ => id) b
  rw [Good.turn_one] at k
  exact eventually_countable_forall.2 fun j => Fibres.polars_vars (k.valid.poly (Summit.Exact.point_div k.div.1 k.unit) le_sup_right j)

theorem eventually_nearly (s b) : ∀ᶠ H in polars _, IsNearly C.total.line (prime C s b H 1) :=
  nearly_of_cauchy _ ((C.classes.far.cauchy b).lower short.costs) (Good.pulls_spot s short) (Divisors.add_mem C.classes.far.convex (Good.convex_wall C))

set_option maxHeartbeats 3200000 in
theorem exists_linear_bound_of_isBig (long : IsSound (C.oneFactorWithLines a)) (five : HasFive (C.oneFactorWithLines a)) (s : ℚ) (b : Bool) {c} (sloped : ExactTestTheory.IsSloped C.classes.far.Z c) :
    ∃ δ > (0 : ℝ), ∃ U, IsConvex U ∧ ∃ A > 0, ∀ K > 0, ∀ Δ > 0, ∀ᶠ j in atTop, ∀ᶠ H in polars _, C.total.line.IsBig H.1 → ∀ ⦃h Z z : Deg H⦄ ⦃N : ℕ → ℝ⦄ ⦃y : ℝ⦄,
      letI 𝒵 i : Set _ := {(N i • z).1}; ExactTestTheory.IsSlender C.total.line (spot C s) C.classes.far.Z c K h Z N 𝒵 → Tendsto N atTop atTop → 0 ≤ h.1 → IsConvex (h.1 - U) → 0 ≤ Z.1 →
      IsConvex (K • Z.1 - ((walls (C.shortWing a) s).sum + pencils (C.shortWing a))) → 0 ≤ y → z.1 = y • (core (C.shortWing a) s [] j)⁺ → (convex _).Dominates (δ • Z.1) z →
        ExactTestTheory.IsLinear C.total.line atTop (h + N · • Z) 𝒵 (prime C s b H <| N ·) A ∧ ∀ ⦃W⦄ ⦃u : Deg H⦄, IsConvex W → 0 ≤ W → IsConvex (u.1 - δ⁻¹ • W) →
          Transport.Deep C.total.line atTop (H := fun _ => H) (prime C s b H <| N ·) (insert W <| 𝒵 ·) (h + u + N · • Z) Δ := by
  obtain ⟨l₁, l₂, l₃⟩ := least_base short s
  obtain ⟨δ, δ0, U, cU, R, R1, bound⟩ := five.single long short s b l₁ l₂ l₃
  obtain ⟨L, L0, narrow⟩ := ExactTestTheory.exists_narrow (dim C.total.line)
  have pulls := Good.pulls_spot s short; have cH := C.classes.far.convex; have cW := Good.convex_wall C; have B0 := C.classes.far.pos; have R0 := one_pos.trans_le R1
  have := cost_twist_constant_pos (dim C.total.line) 1
  obtain ⟨S, rich, full⟩ := ExactTestTheory.hasFull (d := dim C.total.line) (C.classes.far.exact b) B0 short.costs pulls cH cW
  have k := Good.hasEnds s short (g := 1) (by rw [Good.turn_one]; exact fun _ => id) b
  rw [Good.turn_one, Function.comp_id] at k
  refine ⟨δ, δ0, δ⁻¹ • U + C.classes.far.H ∘ spot C s, (cU.const_mul (inv_pos.2 δ0).le).add (pulls cH), L * (C.classes.far.B * 1 ^ (Grand.frank G.n - 1 + 1)), by positivity, fun K K0 Δ Δ0 => ?_⟩
  obtain ⟨Δ₁, p₁, own⟩ := narrow K K0.le (C.classes.far.B * 1 ^ (Grand.frank G.n - 1 + 1)) (by positivity)
  obtain ⟨M, M0, hM⟩ : ∃ M > 0, δ * M = R * K := ⟨R * K / δ, by positivity, by field_simp⟩
  filter_upwards [ExactTestTheory.eventually_ends (Q := C.T.P × ℝ) k.walled.choose_spec p₁, bound (Δ / (M * cost (dim C.total.line) 1)) (by positivity)] with j ends bound
  filter_upwards [ends k, bound.boundary δ0 (by positivity), own pulls cW sloped, ExactTestTheory.polars_le rich] with H ends bound own rich big h Z z N y slender top h0 dom Z0 above y0 eq small
  have N0 (i) := one_pos.trans_le (slender.one i); have am := slender.ample
  have cZ : IsConvex Z.1 := ((above.add l₁.1).const_mul (inv_pos.2 K0).le).congr fun _ => by dsimp; field_simp; ring
  have lies {t : ℝ} (pos : 0 < t) : t • z.1 ∈ Set.Icc 0 ((t * y) • (core (C.shortWing a) s [] j)⁺) := by
    rw [eq, smul_smul]; exact ⟨smul_nonneg (by positivity) (posPart_nonneg _), le_rfl⟩
  refine ⟨own slender fun p cv => ?_, fun W u cv W0 more => ?_⟩
  · have fits (i) := ExactTestTheory.above (u := C.classes.far.H ∘ spot C s) (h := h + N i • Z) (am.add (cZ.const_mul (N0 i).le)) (cv i) (pulls cW) (slender.one i) le_rfl
      (((dom.add (cU.const_mul (inv_pos.2 δ0).le)).add (cZ.const_mul (N0 i).le)).congr fun _ => by dsimp; ring)
    refine ⟨.of_thin (B := 0) fun _ _ => Eventually.mono (full C.total.line (l := atTop) (H := fun _ => H) le_rfl (.of_forall fun i => ⟨rich, (fits i).1, slender.one i, (fits i).2⟩))
      fun _ k _ _ _ _ _ e => (k (ExactTestTheory.Belongs.along e)).trans (by simp), fun _ e => ?_⟩
    obtain ⟨_, l, k⟩ := ends (X := C.total.line) (𝒵 := fun i => {(N i • z).1}) top (fun i => ⟨N i • z, rfl, (lies (N0 i)).1, _, mul_nonneg (N0 i).le y0,
      (lies (N0 i)).2.trans (smul_le_smul_of_nonneg_left (posPart_mono (core_le s j)) (mul_nonneg (N0 i).le y0))⟩) e fits
    exact (k.isLinear fun _ _ => Layers.abs_limit_le).mono l
  have := Far.Spare.deep_smul (bound big (l := atTop) (N := (N · / M)) (𝒵 := fun i => {(N i • z).1}) (h := h) (b := M • Z) (K := M • z.1)
    (fun i => ⟨div_pos (N0 i) M0, by rw [smul_smul, div_mul_cancel₀ _ M0.ne']; rfl⟩) (top.atTop_div_const M0) am h0 (smul_nonneg M0.le Z0)
    (((dom.add (pulls cH)).const_mul δ0.le).congr fun _ => by dsimp; field_simp; ring) ((above.const_mul R0.le).congr fun _ => by dsimp; rw [← mul_assoc δ, hM]; ring) (lies M0)
    (smul_comm M δ Z.1 ▸ dominates_smul small M0.le) cv W0 more) M0
  convert this using 2 with i i
  · rw [Pick.test_eq _ rfl rfl]; exact ((smul_smul ..).trans (congrArg (· • _) (mul_div_cancel₀ _ M0.ne'))).symm
  · rw [smul_smul, div_mul_cancel₀ _ M0.ne']
  field_simp

end FormsAsCovers.Summit.Prime.Strong

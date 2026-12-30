import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Norm.DeepSequences
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Norm.Gluing
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.FiniteTestNatural

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Strong
open CategoryTheory RamanujanBound RamanujanBound.Axes FormsAsCovers.Language Filter Topology Set
open Transport hiding along
open Robustness.Hodge (Under HasDeepSizeBound thinOf)
open Grand.Limit (Divisors IsConvex majorant)
open FormsAsCovers.Tests.Space (polar)
open FormsAsCovers.Tests.Filtration (of_mem)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {R : Type} [Ring R] [BigLength R] {E F : (Y.all.axes H).Mod R}
  {b g h h' k : Deg H} {a c m r K : ℝ} {ω : ℝ → ℝ} [NeZero d] {ζ η : ℝ} {n₀ : ℕ} {U : P → ℝ}
open Robustness.Ranks (Kind IsDeep)
open Generic (Alike Casts IsNear window reach)
open scoped NNReal

omit [NeZero d] in
theorem loss_mul (n : h ∈ (Y.all.rich H).nef) (l : Dom (Y.all.rich H) h g) {s} (m : s ∈ Y.all.deg H g) (t) :
    loss h (g + k) (t * s) E ≤ (1 + cost d 1) * (loss h g s E + loss h k t E) := by
  refine le_trans (b := loss h g s E + cost d 1 * loss h k t E) ?_ (by linarith only [loss_nonneg h k t E, mul_nonneg (cost_twist_constant_pos d 1).le (loss_nonneg h g s E)])
  grw [← loss_tw n ((one_smul ℝ h).symm ▸ l), loss_eq_sum, loss_eq_sum, loss_eq_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => by rw [lossAt_tw, add_assoc, add_comm k]; exact lossAt_mul (by simpa) ..

variable (Y H) in
abbrev bare : Kind (Y.all.deg H) := ⟨∅, ∅, ∅⟩

variable (X U g ω n₀ ζ η) in
structure RankMatchedComplexes where
  Y : X.Over
  h : Deg H
  R : Bool → Type
  [ring : ∀ j, Ring (R j)]
  [algebra : ∀ j, Algebra ℚ (R j)]
  [big : ∀ j, BigLength (R j)]
  Q (j) : (Y.all.axes H).Mod (R j)
  V (j) : GrMod (Y.all.deg H) (ModuleCat.{0} (R j))
  μ : ℝ≥0
  pos : 0 < μ
  ne : h ≠ 0
  inside : IsConvex (h.1 - U)
  rest : h - g ∈ (Y.all.rich H).nef
  thick (j) : Thick (Q j) h ∧ size h (Q j) ≤ μ
  mild : ∀ n ≥ n₀, ∃ z ∈ injective Y H, z ∈ Y.all.deg H ((n : ℝ)⁻¹ • (h - g)) ∧
    ∀ j, thin (injective Y H) h ((n : ℝ)⁻¹ • g) (Q j) + loss h ((n : ℝ)⁻¹ • (h - g)) z (Q j) ≤ (ω (n : ℝ)⁻¹ + ζ) * μ
  alike : Alike (R := fun j _ => R j) (window (bare Y H) h (reach d)) (pure ()) (fun _ _ => μ⁻¹) fun j _ => V j
  near (j) : ∃ M, Casts (V j) ((Frame.rowModuleFunctor _ _).obj M) (bare Y H) h (reach d) (η * μ) ∧ Generic.NearCommonModule (bare Y H) h (reach d) M (Language.Thick.coh 0 (Q j)) (η * μ)
  regular (j) : ∀ n ∈ Finset.Icc 1 (reach d), Frame.irreg (Q j) (n • h) ≤ η * μ

namespace RankMatchedComplexes
attribute [instance] ring algebra big
variable (T : RankMatchedComplexes X g ω ζ η n₀ U)

abbrev kind : Kind (T.Y.all.deg H) :=
  ⟨{x ∈ injective T.Y H | ∀ θ : ℝ, x ∈ T.Y.all.deg H (θ • T.h) → ∀ j, loss T.h (θ • T.h) x (T.Q j) ≤ (1 + cost d 1) * (|ω θ + ζ| * T.μ)}, ∅, ∅⟩

theorem has (j) : T.kind.Has T.h (T.Q j) := by
  constructor
  any_goals exact fun _ => False.elim
  exact squeeze_zero (fun _ => thin_nonneg ..) (fun _ => thin_le_of (thin_nonneg ..) fun _ u m => loss_le_thin u.1 m) (thick_iff.1 (T.thick j).1)

theorem gauge_le {θ : ℝ} (p : 0 ≤ θ) : ∑ j, T.kind.gauge T.h θ (T.Q j) ≤ 2 * ((1 + cost d 1) * |ω θ + ζ| + θ) * T.μ :=
  have := cost_twist_constant_pos d 1
  (Finset.sum_le_sum fun j _ => add_le_add (thin_le_of (by positivity) fun _ (u : _ ∈ T.kind.U) m => u.2 θ m j) (mul_le_mul_of_nonneg_left (T.thick j).2 p)).trans_eq (by simp; ring)

theorem sees (nef : g ∈ (T.Y.all.rich H).nef) : Sees g T.h T.kind n₀ := fun n l => by
  obtain ⟨z, i, mem, le⟩ := T.mild n l
  have := cost_twist_constant_pos d 1
  have nh : T.h ∈ (T.Y.all.rich H).nef := sub_add_cancel T.h g ▸ add_mem T.rest nef
  have key {a b x y} (e : a + b = T.h) (na : a ∈ (T.Y.all.rich H).nef) (nb : b ∈ (T.Y.all.rich H).nef) (i : x ∈ injective T.Y H) (j : y ∈ injective T.Y H)
      (u : x ∈ T.Y.all.deg H ((n : ℝ)⁻¹ • a)) (v : y ∈ T.Y.all.deg H ((n : ℝ)⁻¹ • b))
      (le : ∀ j, loss T.h ((n : ℝ)⁻¹ • a) x (T.Q j) + loss T.h ((n : ℝ)⁻¹ • b) y (T.Q j) ≤ (ω (n : ℝ)⁻¹ + ζ) * T.μ) : y * x ∈ T.kind.U := by
    refine ⟨mul_mem_injective j i, fun θ m k => ?_⟩
    obtain ⟨c, s, sec, unit, eq⟩ := mul_mem_injective j i
    have same := DirectSum.degree_eq_of_mem_mem (T.Y.all.deg H) m (SetLike.mul_mem_graded v u) fun z =>
      unit.ne_zero ((T.Y.all.value_of sec).symm.trans (by rw [eq, z, map_zero]))
    obtain rfl : θ = (n : ℝ)⁻¹ := smul_left_injective ℝ T.ne (same.trans (by rw [← smul_add, add_comm, e]))
    grw [same, add_comm, loss_mul nh (one_smul ℝ T.h ▸ ((Dom.of_nef na (by rwa [← e, add_sub_cancel_left]) : Dom _ T.h a).smul (by positivity)).of_le nh n.cast_inv_le_one) u, le, ← le_abs_self]
  exact ⟨z, mem, fun x j m => ⟨key (add_sub_cancel ..) nef T.rest j i m mem fun k => by grw [loss_le_thin j m, le],
    key (sub_add_cancel ..) T.rest nef i j mem m fun k => by grw [loss_le_thin j m, add_comm, le]⟩⟩

end RankMatchedComplexes

set_option maxHeartbeats 1600000 in
theorem HasNorm.agree {𝒯} (norm : HasNorm X 𝒯 U ∅ b a) (a0 : 0 < a) (nb : IsConvex b.1) (r0 : 0 < r) (lim : Tendsto ω (𝓝[>] 0) (𝓝 0)) (η0 : 0 ≤ η) (n₀) {ε : ℝ} (ε0 : 0 < ε) :
    ∀ᶠ N : ℝ in atTop, ∀ T : RankMatchedComplexes X (r • (polar H + N • b)) ω N⁻¹ η n₀ U, ∀ τ ∈ 𝒯 T.h,
      |τ (T.Q true).obj.chi - τ (T.Q false).obj.chi| ≤ (a * Generic.Scale.slack d * η + ε) * T.μ := by
  by_contra bad
  obtain ⟨N, late, bad⟩ := exists_seq_forall_of_frequently ((not_eventually.1 bad).and_eventually (eventually_ge_atTop 0))
  simp only [not_forall, forall_and] at bad
  obtain ⟨bad, N0⟩ := bad
  choose T τ admits no using bad
  replace late := late.mono_left Nat.hyperfilter_le_atTop
  have o (i) : Holds (X := X) (T i).h (polar H + N i • b) r := ⟨r0, add_mem (by exact H.2) ((X.self.all.rich H).nef.smul_mem (x := b) (N0 i) nb), (T i).rest⟩
  have am (i) : IsAmple ((T i).Y.all.rich H) (T i).h := ⟨r, r0, (o i).round (N0 i) nb⟩
  have μ0 (i) : (0 : ℝ) < (T i).μ := (T i).pos
  have long : AreLong b U (Y := (T · |>.Y)) (T · |>.h) (T · |>.kind) (hyperfilter ℕ) :=
    ⟨nb, r, r0, n₀, N, late, .of_forall fun i => ⟨o i, (T i).inside, (T i).sees ((X.self.all.rich H).nef.smul_mem r0.le (o i).low)⟩⟩
  choose M casts roof using fun i => (T i).near
  choose S _ _ _ V F A B chi light near under ends using fun i => Alike.exists_pair (κ := (T i).kind) (M := M i) (Q := (T i).Q) (T i).alike (am i) (Frame.moves ..) rfl rfl
    (mul_nonneg η0 (μ0 i).le) (fun j => ⟨(casts i j).1, (casts i j).2⟩) fun j => ⟨(T i).has j, roof i j, (T i).regular j⟩
  have small {δ : ℝ} (p : 0 < δ) : ∀ᶠ θ in 𝓝[>] 0, ∀ᶠ i in hyperfilter ℕ, θ ∈ Icc 0 1 ∧ (4 * reach d) ^ 2 * ∑ j, (T i).kind.gauge (T i).h θ ((T i).Q j) ≤ δ * (T i).μ := by
    have := ((((((lim.comp tendsto_fst).add (late.inv_tendsto_atTop.comp tendsto_snd)).abs.const_mul (1 + cost d 1)).add (tendsto_fst.mono_right nhdsWithin_le_nhds)).const_mul 2).const_mul
      ((4 * reach d : ℝ) ^ 2)).eventually_le_const (u := δ) (by simpa)
    filter_upwards [this.curry, Icc_mem_nhdsGT one_pos] with θ k m
    exact k.mono fun i l => ⟨m, by grw [(T i).gauge_le m.1, ← mul_assoc]; exact mul_le_mul_of_nonneg_right l (μ0 i).le⟩
  obtain ⟨σ, ext⟩ := (Generic.exists_reach d).choose_spec.2 (hyperfilter ℕ) (L := stage S (T · |>.kind) am) (.of_forall fun _ => ⟨fun _ => False.elim, fun _ => False.elim⟩)
    (norm.isDeepTest (c := a⁻¹) (by rw [abs_inv, abs_of_pos a0]; exact inv_mul_le_one) long (.of_forall admits))
  rw [← Generic.reach_def] at ext
  simp only [NNReal.coe_inv, mul_left_comm _ η, fun i => inv_mul_cancel₀ (μ0 i).ne', mul_one] at near
  obtain ⟨δ, δ0, lt⟩ := exists_pos_mul_lt ε0 (2 * a + 4)
  have middle (j) := Generic.abs_rank_sub (L := stage S (T · |>.kind) am) (M := V) (Q := (F · j)) ext (fun _ p => (small p).mono fun θ k =>
    k.mono fun i l => ⟨(near i j).has, (under i j θ l.1).trans ((inv_mul_le_iff₀' (μ0 i)).2 l.2)⟩) (.of_forall (near · j)) δ0
  have side (j) (G : ∀ i, _) (m : ∀ i, G i ∈ [A i j, B i j]) := norm.deep (R := (T · |>.R j)) (E := G) (μ := (T · |>.μ)) long (.of_forall fun i => (ends i j _ (m i)).1)
    (fun _ p => (small p).mono fun θ k => k.mono fun i l => ((ends i j _ (m i)).2 θ l.1).trans l.2) δ0
  obtain ⟨i, all⟩ := (eventually_all.2 fun j => (middle j).and ((side j (A · j) fun _ => .head _).and (side j (B · j) fun _ => .tail _ (.head _)))).exists
  have p := μ0 i
  have key (j) : |τ i ((T i).Q j).obj.chi - (T i).μ * a * σ V| ≤ (a * Generic.Scale.slack d * η / 2 + (a + 2) * δ) * (T i).μ := by
    obtain ⟨x, y, z⟩ := all j
    replace y := abs_le.1 (y (by simp [IsAnnihilatedByEquations]) _ (admits i)); replace z := abs_le.1 (z (by simp [IsAnnihilatedByEquations]) _ (admits i))
    have e : (T i).μ * a * (a⁻¹ * τ i (F i j).obj.chi) = τ i ((T i).Q j).obj.chi - τ i (A i j).obj.chi - τ i (B i j).obj.chi := by
      rw [chi, map_smul, map_sub, map_sub, smul_eq_mul, NNReal.coe_inv]; field_simp
    rw [Generic.Scale.slack, abs_le]
    constructor <;> linarith only [y.1, y.2, z.1, z.2, e, mul_le_mul_of_nonneg_left (abs_le.1 x).1 (mul_pos p a0).le, mul_le_mul_of_nonneg_left (abs_le.1 x).2 (mul_pos p a0).le,
      mul_le_mul_of_nonneg_left (light i j) a0.le]
  exact no i (by grw [abs_sub_le _ ((T i).μ * a * σ V), key, abs_sub_comm, key, ← lt]; linarith only)

end FormsAsCovers.Summit.Strong

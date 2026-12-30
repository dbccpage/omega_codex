import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.UniformModulus.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Moduli.UniformOverCells

set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Prime.Inner
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Maass Summit.Prime.Strong Set
open Robustness.Covers (Cvx)
variable {B : Ground} {P ν : Type} [Limit.Divisors P] {d m : ℕ} {X : Model P d} {Y Y' : X.Over} {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} {h : B.SplitsAt tripleUltrafilter} {f : Y.C →ₒ B.E}
  {G Z Ψ : Deg H} {𝓩 : Set (Deg H)} {V θ ε ω : ℝ}

def Under (G Z a : Deg H) : Prop := ∃ t ≥ (0 : ℝ), Cvx (a - t • Z) ∧ Cvx (G - (a - t • Z))

variable (h f G 𝓩 V θ ε) in
structure IsThin (R : Inner Y H A) (L : B.Cell tripleUltrafilter → ℕ → Deg H → Deg H → ℝ → Prop) : Prop where
  source : R.Source h f L
  size : ∀ Z ∈ 𝓩, ∀ a, Under G Z a → R.length a ≤ V ∧ R.n a ≤ V + 1
  thin : ∀ᶠ m : ℕ in atTop, ∀ Z ∈ 𝓩, ∀ a, Under G Z a → ∀ v, Cvx v → Cvx (θ • (G + m • Z) - v) →
    R.length (a + v) ≤ R.length a + ε ∧ ∀ {c : B.Cell tripleUltrafilter} (U : c.Cover), L U.cell m a v ε

variable (h f G 𝓩) in
def AreThin (R : ν → Inner Y H A) : Prop := ∃ V > 0, ∀ ε > 0, ∃ θ > 0, ∀ i, ∃ L, (R i).IsThin h f G 𝓩 V θ ε L

theorem IsThin.mono {R : Inner Y H A} {L V' θ'} (k : R.IsThin h f G 𝓩 V θ ε L) (cG : Cvx G) (cZ : ∀ Z ∈ 𝓩, Cvx Z) (x : V ≤ V') (y : θ' ≤ θ) : R.IsThin h f G 𝓩 V' θ' ε L :=
  ⟨k.1, fun Z i a u => (k.2 Z i a u).imp x.trans' (add_le_add x le_rfl).trans', k.3.mono fun m k Z i a u v c l =>
    k Z i a u v c (l.add ((cG.add ((cZ Z i).smul m.cast_nonneg)).smul (sub_nonneg.2 y))).congr⟩

theorem areThin_of_finite [Finite ν] {R : ν → Inner Y H A} (cG : Cvx G) (cZ : ∀ Z ∈ 𝓩, Cvx Z) (k : ∀ i, ∃ V, ∀ ε > 0, ∃ θ > 0, ∃ L, (R i).IsThin h f G 𝓩 V θ ε L) : AreThin h f G 𝓩 R := by
  choose V θ θ0 L k using k
  obtain ⟨W, W0, le⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 (eventually_ge_atTop <| V ·))).exists
  exact ⟨W, W0, fun ε z => (eventually_all.2 (eventually_le_nhds <| θ0 · ε z)).exists_gt.imp fun _ => .imp_right fun l i => ⟨_, (k i ε z).mono cG cZ (le i) (l i)⟩⟩

namespace AreThin
variable {R : ν → Inner Y H A} (k : AreThin h f G 𝓩 R) (consts : ∀ x, f x ∈ B.consts) (cG : Cvx G) (cZ : ∀ Z ∈ 𝓩, Cvx Z)
include k

theorem exists_dim : ∃ V > 0, ∀ i, ∀ Z ∈ 𝓩, ∀ a, Weak.ample H a → Under G Z a → ∀ c (O : CellChoice f c) m, (((R i).rows h c m).map (O.φ m)).dim a ≤ V :=
  k.imp fun _ => .imp_right fun k i Z base a g low c _ m => let ⟨_, _, k⟩ := k 1 one_pos
    ((Weak.Action.rk_map ..).trans ((R i).dim_rows h c m g)).trans_le ((k i).choose_spec.size Z base a low).1

include consts cG cZ

theorem eventually_kernels (r : ℝ) (ω0 : 0 < ω) : ∀ᶠ θ : ℝ in 𝓝[>] 0, ∀ i, ∀ᶠ m : ℕ in atTop, ∀ (c : B.Cell tripleUltrafilter) (O : CellChoice f c), c.Within r → ∀ Z ∈ 𝓩, ∀ a, Weak.ample H a →
    Under G Z a → (((R i).rows h c m).map (O.φ m)).Kernels a (θ • (G + m • Z)) ω := by
  obtain ⟨⟨ε, ε0, lt⟩, V, -, k⟩ := And.intro (exists_pos_mul_lt ω0 ((r + 1) * 4)) k
  obtain ⟨ρ, ρ0, k⟩ := k ε ε0
  filter_upwards [Ioc_mem_nhdsGT ρ0] with θ ⟨θ0, le⟩ i
  obtain ⟨L, S, -, thin⟩ := k i
  filter_upwards [thin] with m thin c O within Z base a g low s sec unit
  obtain ⟨n, few, covered⟩ := within.1
  obtain ⟨U, count⟩ := Ground.Cell.exists_cover covered
  have cp : Cvx (G + m • Z) := (cG.add ((cZ Z base).smul m.cast_nonneg)).congr
  obtain ⟨grow, thin⟩ := thin Z base a low _ (cp.smul θ0.le) (cp.smul (sub_nonneg.2 le)).congr
  let _ := O.consts m
  have := (S.cut U (O.plain_of consts U m)).2.snd.2 g (cp.smul θ0.le) (thin U) ε0.le |>.2 grow s sec unit
  exact (Weak.Action.rk_map ..).trans_le (this.trans (add_le_add (Weak.Action.rk_map ..).ge (by grw [count, Nat.cast_succ, few]; linarith only [lt])))

omit cG in
set_option maxHeartbeats 1000000 in
theorem exists_uniform_modulus_terms {p g : Deg H} {N : ℝ} (base : Z ∈ 𝓩) (pos : 0 ≤ Z.1) (am : Weak.ample H p) (eff : ∃ δ > (0 : ℝ), δ • H.1 ≤ p.1) (cg : Cvx g) (below : Cvx (G - (N • p + g))) (r : ℝ) :
    ∃ V, ∀ ω > 0, ∀ᶠ θ : ℝ in 𝓝[>] 0, ∀ i (c : B.Cell tripleUltrafilter) (O : CellChoice f c), c.Within r → ∀ᶠ m : ℕ in atTop, ∀ x ∈ Icc 1 N, ∀ t ≥ (0 : ℝ), ∀ a, x • (p + m • Z) + g + t • Z = a →
      letI T := ((R i).rows h c m).map (O.φ m); T.dim a ≤ V ∧ Weak.StrongHallCondition (O.χ m) T a (θ ^ 3 • (p + m • Z)) ω := by
  refine k.imp fun V ⟨V0, k⟩ ω ω0 => ?_
  obtain ⟨ε, ε0, lt⟩ := exists_pos_mul_lt ω0 ((r + 1) * 13)
  obtain ⟨ρ, ρ0, k⟩ := k ε ε0
  filter_upwards [Ioc_mem_nhdsGT one_half_pos, (tendsto_pos (φ := fun x => x + x ^ 3) (by fun_prop) (by simp) fun _ _ => by positivity).eventually (Ioc_mem_nhdsGT ρ0),
    (tendsto_pos (φ := (3 ^ d * · * ((V + 1 + 1) ^ 2 * V))) (by fun_prop) (by simp) fun _ _ => by positivity).eventually (Ioc_mem_nhdsGT ε0)] with θ ⟨θ0, half⟩ narrow small i c O within
  obtain ⟨⟨L, S, size, thin⟩, n, few, covered⟩ := And.intro (k i) within.1
  obtain ⟨U, count⟩ := Ground.Cell.exists_cover covered
  let O' : CellChoice f c := { O with V := U, plain := O.plain_of consts U }
  replace lt : (O'.V.k : ℝ) * 13 * ε < ω := by grw [show O'.V.k = n + 1 from count, Nat.cast_succ, few]; exact lt
  filter_upwards [thin] with m thin x ⟨lo, hi⟩ t t0 a e
  subst e
  have cp : Cvx p := Weak.isConvex_of_ample am; have cZ := cZ Z base; have θ3 := pow_pos θ0 3
  have cv : Cvx (p + m • Z) := (cp.add (cZ.smul m.cast_nonneg)).congr
  have row {y : ℝ} (z : 0 < y) (l : y ≤ x) : letI a := y • (p + m • Z) + g + t • Z; Weak.ample H a ∧ Under G Z a :=
    ⟨(Weak.ample H).add ((Weak.ample H).add (Transport.IsAmple.smul (A := Y.all.rich H) ((Weak.ample H).add am (Products.Rough.convex_nsmul cZ m)) z) cg) (cZ.smul t0),
      y * m + t, by positivity, ((cp.smul z.le).add cg).congr, (below.add (cp.smul (sub_nonneg.2 (l.trans hi)))).congr⟩
  obtain ⟨⟨ga, ua⟩, gb, ub⟩ := And.intro (row (one_pos.trans_le lo) le_rfl) (row (y := x - θ) (by linarith only [lo, half]) (sub_le_self _ θ0.le))
  replace thin {a} (u : Under G Z a) {y : ℝ} (z : 0 < y) (l : y ≤ θ + θ ^ 3) := thin Z base a u _ (cv.smul z.le)
    ((((below.add cg).add (cp.smul (sub_nonneg.2 (lo.trans hi)))).smul ρ0.le).add (cv.smul (sub_nonneg.2 (l.trans narrow.2)))).congr
  obtain ⟨grow, last⟩ := thin ua θ3 (le_add_of_nonneg_left θ0.le)
  have step : (x - θ) • (p + m • Z) + g + t • Z + θ • (p + m • Z) = x • (p + m • Z) + g + t • Z := by module
  exact ⟨((Weak.Action.rk_map ..).trans ((R i).dim_rows h c m ga)).trans_le (size Z base _ ua).1, hall O' h S ga (cv.smul θ3.le)
    (let _ := O.consts m; fun s n u => (((S.cut O'.V (O'.plain m)).2.snd.2 ga (cv.smul θ3.le) (last _) ε0.le).2 grow s n u).trans (by gcongr; linarith only [ε0]))
    (kernels_new O' h S gb cv (eff.imp fun _ => .imp_right (le_add_of_le_of_nonneg · (nsmul_nonneg pos m))) ⟨θ0, by linarith only [half]⟩ (by positivity)
      (by have : 0 ≤ (R i).length ((x - θ) • (p + m • Z) + g + t • Z) := Mx.rk_nonneg _; grw [(size Z base _ ub).2, (size Z base _ ub).1]) ε0 small.2
      ((thin ub narrow.1 le_rfl).2 _) step (step ▸ (thin ub θ0 (le_add_of_nonneg_right θ3.le)).1) grow) (by linarith only [lt])⟩
end AreThin

end FormsAsCovers.Summit.Prime.Inner

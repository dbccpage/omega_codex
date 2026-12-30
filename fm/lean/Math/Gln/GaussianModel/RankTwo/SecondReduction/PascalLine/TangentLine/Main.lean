import Gln.GaussianModel.RankTwo.SecondReduction.PascalLine.TangentLine.StandardCoordinates
import Gln.GaussianModel.RankTwo.SecondReduction.PascalLine.TangentLine.Defs
import Gln.GaussianModel.RankTwo.Square.Crossings.Main
import Gln.GaussianModel.RankTwo.Square.Kernels.Existence
import Gln.GaussianModel.Foundations.Moduli.Integers.TripodFamilies

noncomputable section
namespace RankTwoForms.Integers.Pascal
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Moduli GaussianFoundations.Moduli.Tripod GaussianFoundations.Places Lin.Sub Set Filter Tangent
variable {L : Lin} [World L] [Sheaves L] [Places L] {ε : ℝ}

theorem Tangent.exists_starts (c : SmoothCurve L) (p : 0 < ε) : ∃ (N : ℕ) (W : Rough L (Fin (N + 1))), Starts W 0 ∧ W.In c.Alg ∧
    (∀ (Ω : Lin) [Tensor Ω] (x : c.Valued Ω), Moved c x → (W.map (x ·)).Near ε) ∧ ∀ᶠ s in c.stages, W.Close ε (c.tripod s c.self) := by
  obtain ⟨γ, g, _, close⟩ := close_of_ranks p
  obtain ⟨η, e, small⟩ := exists_pos_mul_lt (lt_min g p) 8; rw [lt_min_iff] at small
  have l : η ≤ γ := by linarith
  obtain ⟨δ, d, unit⟩ := exists_unit e; have d' := lt_min d one_pos
  obtain ⟨s, valid, near, cauchy⟩ := (c.eventually_validStage.and ((eventually_near_value c d').and ((moved_self c).cauchy δ d).curry)).exists
  have : Nonempty (Fin s.n × Fin s.k × Fin s.k) := ⟨⟨0, valid.n⟩, ⟨0, valid.k⟩, 0, valid.k⟩
  have alg := c.alg_tripod s
  dsimp only at cauchy; generalize c.tripod s c.self = V at *
  have v : V.Near (min δ 1) := near L c.self (moved_self c)
  have u : |exc (V.A 1) V.zero / V.unit - 1| ≤ δ := by
    simpa [v.step_A] using (v.rk_step (t := 1) d' (one_le_inv_iff₀.2 ⟨d', by simp⟩) 0 0).trans (min_le_left ..)
  obtain ⟨v, keep⟩ := unit (v.of_le d' (by simp)) u
  obtain ⟨N, U, one, hU, aU, le, like, value⟩ := exists_times c v.1 alg
  have app {M : Type} [AddCommGroup M] (y : Unit → M) : (coord (0 : Fin (N + 1))).app y 0 = y () := by simp [coord, Function.extend_def]
  obtain ⟨W, zero, same, first, w, aW, like', bound⟩ := exists_project c (H := .map (coord 0) ⊤) hU aU (by in_class) (by in_class)
    (bot_unique fun _ ⟨k, h⟩ => by
      obtain ⟨y, -, rfl⟩ := Lin.Sub.mem_map.1 h
      simp [show y = 0 from funext fun _ => by simpa [app, funext_iff] using k]) le
    (by
      rw [rk_map_eq fun y _ h => funext fun _ => (app y).symm.trans (congrFun h 0), ← hU.step_A]
      exact (value c.self _).trans (by simpa using (congrArg (exc · V.zero / exc (V.A 1) V.zero) (v.step_A 1)).trans (div_self v.unit_pos.ne'))) e
  replace like t := (like t).trans (like' t)
  have n : W.Near η := ⟨w, fun t x a y b z => by
    have k := (like t).rk_step v.1 w (p := (t, a, b)) le_rfl
    rw [add_zero, zero_mul, abs_nonpos_iff, sub_eq_zero] at k
    exact (congrArg (|· - _|) k).ge.trans (v.2 t x a y b z)⟩
  refine ⟨N, W, ⟨zero, same.trans one, first⟩, aW, fun Ω _ x m => near_value x (n.of_le e (by linarith)) aW fun t ht a ha b hb => ?_,
    cauchy.mono fun s h => close ((keep h).mono e l) (n.of_le e l) ((keep h).right.of_le e l) fun τ _ => ?_⟩
  · have sub : Icc 0 ε⁻¹ ⊆ Icc 0 η⁻¹ := by gcongr; linarith
    have k := (abs_le.1 ((unit ((near Ω x m).of_le d' (by simp)) u).1.2 t (sub ht) a (sub ha) b (sub hb))).2
    grw [same, one, div_one, excess_le_rk₂, bound, value]
    exact (add_le_add_left (sub_le_iff_le_add.1 k) _).trans (by linarith)
  rw [← ranks_swap v.1 h.right.1, ← ranks_swap w h.right.1]
  exact (like _ h.right.1 _ le_rfl).trans (by simpa using g.le)

private theorem same_trans {I J K : Type} {ι : I → Type} {κ : J → Type} {μ : K → Type} [∀ i, Finite (ι i)] [∀ i, Finite (κ i)] [∀ i, Finite (μ i)]
    {l l''} {l' : Filter J} [l'.NeBot] {U : ∀ i, Rough L (ι i)} {V : ∀ i, Rough L (κ i)} {W : ∀ i, Rough L (μ i)} (h : Same l l' U V) (k : Same l' l'' V W) :
    Same l l'' U W := fun _ p =>
  let ⟨δ, d, H⟩ := close_trans p
  ((h δ d).curry.prod_mk (k.symm δ d).curry).mono fun _ h => let ⟨_, a, b⟩ := (h.1.and h.2).exists; H a b.symm

theorem Tangent.moves {Θ : Integers.Theta L} (Q : Square Θ) {v ℓ} (len : posFlow.HasLength (Q.curve.stab v) ℓ) :
    ¬∀ t, ∃ u ∈ Q.normal.big.stab v, Q.O.Z.pos u = t := fun all => by
  obtain ⟨k, ne, pow⟩ := Q.O.exists_pow_mem
  obtain ⟨z, m, pos⟩ := all (ℓ / 2 / k)
  obtain ⟨n, e⟩ := len.dvd (posFlow.of (Q.O.posn ⟨_, pow z⟩)) fun ι _ B a => by
    rw [← Q.tr_eq_curve_tr _ a, ← Q.O.act_eq _ (Q.mem_of_alg a), ← Q.normal.tr_eq _ (Q.normal.alg_le a)]
    exact pow_mem m k B (Q.normal.alg_le a)
  replace e : ℓ / 2 = n * ℓ := by simpa [Q.O.toLogPosition_fst, pos, mul_div_cancel₀, ne] using e
  have : 1 = 2 * n := by rify; exact mul_right_cancel₀ len.pos.ne' (by linarith)
  omega

theorem nonempty_tangents {Θ : Integers.Theta L} (Q : Square Θ) [s : Q.Swaps] : Nonempty (Tangents Q) := by
  obtain ⟨c₀, const, code, -, arith, lift⟩ := s.line
  let c : SmoothCurve L := ⟨c₀, const ▸ s.out, ((c₀.hasZeros (Join.weilBound ℚ).zeta).out arith).binomial⟩
  replace code : ∀ z, c.A z = _ := code
  have old {ι : Type} [Finite ι] {X : L.Sub ι} (a : c.Alg X) : Q.O.old.field X :=
    c.alg_le Q.O.old.field.closed (fun _ _ _ k => Q.O.old.constants_le (c.C.neutral k)) (fun g z => Q.O.old.field.perm_mem g (code z ▸ Q.O.old.mem _)) a
  have raw {ι : Type} [Finite ι] {X : L.Sub ι} (t) (a : c.Alg X) : Θ.trNorm t X = c.tr (Flow.line.real t) X := by
    refine c.alg_ext ((Θ.trNorm t).toPartialRankEmbedding.restrict fun _ _ _ a => Q.O.auxiliary_comparison (old a)) _
      (fun X k => (Θ.tr_neutral _ (c.C.neutral k)).trans (c.tr_const k).symm) (fun g z => show Θ.trNorm t _ = _ from ?_) a
    rw [Curve.tr_perm, Curve.tr_code, code, code, (Θ.trNorm t).map_perm g (Q.O.auxiliary_comparison (Q.O.old.mem _)), Q.O.tr_code_eq_shift]; rfl
  have moves {x} (u : 0 < Q.unit x) : Moved c (c.place x.2) := .of_ne_top (c.isRegular_place _) fun h =>
    moves Q (Q.onOrbit u).length fun t => lift (h.ge (Subgroup.mem_top _))
  have pos (n : ℕ) : 0 < 1 / (n + 1 : ℝ) := by positivity
  have small {ε : ℝ} (p : 0 < ε) := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (ge_mem_nhds p)
  have mem {ι : Type} [Finite ι] {V : Rough L ι} (h : V.In c.Alg) : V.In Θ.field.toClass := h.map (f := id) fun _ a => Q.O.auxiliary_comparison (old a)
  have tr {ι : Type} [Finite ι] {V : Rough L ι} (h : V.In c.Alg) ξ : V.map (Θ.trNorm ξ ·) = V.map (c.flow ξ ·) := h.map_congr fun _ => raw ξ
  choose N V starts alg near close using fun n => exists_starts c (pos n)
  refine ⟨N, V, starts, fun n => (alg n).map (f := id) fun _ => old, fun n => (near n L c.self (moved_self c)).exists_on, fun ε p => (small p).mono fun n l x ξ u => ?_, fun ξ => ?_⟩
  · rw [← Rough.map_map (Θ.trNorm ξ ·) (val x.2 ·), tr (alg n)]
    exact (near n _ _ ((moves u).shift ξ)).of_le (pos n) l
  have same : Same atTop c.stages V (c.tripod · c.self) := fun ε p => by
    obtain ⟨δ, d, trans⟩ := close_trans p
    refine ((small d).prod_mk ((moved_self c).cauchy δ d).curry).mono fun n h => ?_
    obtain ⟨_, a, b⟩ := ((close n.1).and h.2).exists
    exact trans (a.mono (pos _) h.1) b.symm
  have moved : Same atTop c.stages (fun n => (V n).map (Θ.trNorm ξ ·)) (c.tripod · (c.shift ξ c.self)) := fun ε p => by
    obtain ⟨δ, d, map⟩ := SpecZ.close_map p
    refine (same δ d).mono fun n h => ?_
    beta_reduce; rw [c.tripod_eq_map_tripod_self _ _ (c.flow ξ) fun _ _ => rfl, ← tr (c.alg_tripod _)]
    exact (map (Θ.trNorm ξ) (mem (alg _)) (mem (c.alg_tripod _))).1 h
  rw [← prod_atTop_atTop_eq]
  exact same_trans (same_trans same (sameTangent_iff_same.1 ((moved_self c).sameTangent_shift ξ))) (moved.symm.rescale (Real.exp_pos ξ))

end RankTwoForms.Integers.Pascal

import Gln.GaussianModel.Foundations.Moduli.Height.Main
import Gln.GaussianModel.Foundations.Moduli.Subcurve.Main
import Gln.GaussianModel.Foundations.CodesAndCurves.Rigidity.Main
import Gln.GaussianModel.Foundations.Statement.Moduli

noncomputable section
namespace GaussianFoundations.Moduli
open Lin.Sub Galois Filter Topology GaussianFoundations.Flow GaussianFoundations.Rigid
open _root_.GaussianFoundations.Moduli.Height
variable {L L' : Lin} [World L] [Sheaves L] [Places L] [World L'] {c : SmoothCurve L} {τ : PartialFieldEmb c.field L'} {B : L.Sub Unit}

namespace Same

theorem code_moves (c : SmoothCurve L) : c.flow 1 (c.A 1) ≠ c.A 1 := fun h => by
  simpa using congrArg line.pos (c.injective ((c.tr_code ..).symm.trans h))

theorem off_step (o : Off c B) (a : ℝ) : Off c (step ⊥ B a) :=
  have b : IsSubbundlePair ⊥ B := ⟨Bdl.bot, o.bdl, bot_le⟩
  ⟨c.square.alg_step (Class.bot _) o.alg b a, bundle_step b a, on_step b (Class.bot _) o.on a⟩

variable (M : Measures c τ)
include M

theorem finiteHeight_image_step (o : Off c B) {a : ℝ} (l : a < 0) : Bdl (τ (step ⊥ B a)) := by
  have b : IsSubbundlePair ⊥ B := ⟨Bdl.bot, o.bdl, bot_le⟩
  have f : c.Flowing c.field := ⟨c.consts_le, le_rfl, fun _ _ => c.alg_tr _, _, inferInstance, _, _, c.alg_code 1, code_moves c⟩
  obtain ⟨Ω, _, _, j, N, G, _, _, _, _, ⟨E⟩, le⟩ := Finiteness.out c f
  exact bdl_apply_of_largest f E le M (off_step o a) (neg_pos.2 l) ((slopesGe_iff (subquotient_left_step b a)).1 (slopesGe_step b a)) (off_step o a).alg fun _ _ => .rfl

theorem grows (a : c.Alg B) (b : Bdl (τ B)) : ∃ C, ∀ z, Bdl (τ (c.tr z B)) ∧ ht (τ (c.tr z B)) ≤ C * line.exp z :=
  ⟨ht (τ B), fun z => (M.flow a b z).imp_right fun e => by rw [e, mul_comm]⟩

variable [Sheaves L'] (P : Rules.SmoothingHypothesisPrice L')
include P

theorem exists_factor (o : Off c B) (b : Bdl (τ B)) {ξ} (moves : c.flow ξ B ≠ B) :
    ∃ d ≥ 0, ht (τ B) = d * ht B ∧ ∀ a, ht (τ (step ⊥ B a)) = d * ht (step ⊥ B a) := by
  obtain ⟨s, rfl⟩ : ∃ s : Subcurve.Seed c.toCurve, s.B = B := ⟨⟨B, o.alg, o.bdl, o.on, Subcurve.injective_tr o.alg o.bdl moves⟩, rfl⟩
  obtain ⟨φ, e⟩ : ∃ φ : PartialRankEmbedding s.curve.Alg L', ∀ {ι : Type} [Finite ι] (X : L.Sub ι), τ X = φ X := ⟨τ.toPartialRankEmbedding.restrict s.alg_le, fun _ => rfl⟩
  have code z : c.tr z s.B = s.curve.A z := by rw [Subcurve.Seed.curve]
  have H : IsImage s.curve.C.toClass φ :=
    ⟨fun g _ x => by simpa only [e] using τ.map_perm g (s.alg_le x), fun x => by simpa only [e] using M.neutral x⟩
  obtain ⟨d, S⟩ := H.scales P (by simpa only [e, code] using grows M o.alg b)
  have q : IsSubbundlePair ⊥ s.B := ⟨Bdl.bot, o.bdl, bot_le⟩
  have m : s.curve.Alg s.B := by simpa [← code] using s.curve.alg_code 1
  simp only [e]
  exact ⟨d, S.nonneg, S.ht_eq m o.bdl, fun a => S.ht_eq (s.curve.square.alg_step (Class.bot _) m q a) (bundle_step q a)⟩

theorem bundle_image (o : Off c B) {ξ} (moves : c.flow ξ B ≠ B) : Bdl (τ B) := by
  have q : IsSubbundlePair ⊥ B := ⟨Bdl.bot, o.bdl, bot_le⟩
  have near {ε : ℝ} (pos : 0 < ε) := Metric.tendsto_nhds.1 (tendsto_step_atBot q) ε pos
  have move : ∀ᶠ a in atBot, c.flow ξ (step ⊥ B a) ≠ step ⊥ B a := (near (half_pos (dist_pos.2 moves))).mono fun a l e => by
    linarith [e ▸ (c.flow ξ).dist_eq (off_step o a).alg o.alg, dist_triangle_left (c.flow ξ B) B (step ⊥ B a)]
  obtain ⟨t, first⟩ := move.exists
  have ne : ht (step ⊥ B t) ≠ 0 := fun h => first (c.tr_const (c.const_of_neutral (off_step o t).alg ⟨bundle_step q t, h⟩))
  refine (bdl_and_height_le_of_approximation (a := ht (τ (step ⊥ B t)) / ht (step ⊥ B t) * ht B) fun ε pos => ?_).1
  obtain ⟨a, near, move, neg, l⟩ := ((near pos).and (move.and ((eventually_lt_atBot 0).and (eventually_le_atBot t)))).exists
  have b := finiteHeight_image_step M o neg
  obtain ⟨d, d₀, e, steps⟩ := exists_factor M P (off_step o a) b move
  specialize steps t
  rw [step_sub_step q, max_eq_right l] at steps
  refine ⟨_, b, (τ.dist_eq (off_step o a).alg o.alg).trans_le near.le, le_add_of_le_of_nonneg ?_ pos.le⟩
  rw [e, steps, mul_div_cancel_right₀ _ ne]; gcongr d * ?_
  nlinarith [ht_step_le_right q a, rk_mono (step_le q a)]

theorem exists_scales (ne : ¬Neutral (τ (c.A 1))) :
    ∃ d > 0, Scales τ.toPartialRankEmbedding d ∧ ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, c.Alg X → Bdl (τ X) → Bdl X := by
  have b := bundle_image M P ⟨c.alg_code 1, c.bdl 1, c.off 1⟩ (code_moves c)
  have H : IsImage (P := c.Alg) c.C.toClass τ.toPartialRankEmbedding := ⟨τ.map_perm, M.neutral⟩
  have g := grows M (c.alg_code 1) b
  simp only [Curve.tr_code, one_mul] at g
  obtain ⟨d, S⟩ := H.scales P g
  obtain ⟨u, S'⟩ := H.scales_one P g fun h => ne ⟨b, h⟩
  refine ⟨d, S.nonneg.lt_of_ne' fun h => ne ⟨b, by simpa [h] using S.ht_eq (c.alg_code 1) (c.bdl 1)⟩, S, fun x b => ?_⟩
  have a := c.alg_tr u⁻¹ x
  have := S'.subbundle_of_image_subbundle (C := c.C)
    (fun t p => (Rules.hasManyDisjointDivisors_sheaves c.toCurve t p).imp fun _ k => ⟨k.1, fun i => ⟨(k.2 i).1, (k.2 i).2.imp fun _ k =>
      ⟨fun n => have ⟨κ, _, X, f, r, k⟩ := k.1 n; ⟨κ, _, X, f, c.reg_le_alg r, k⟩, k.2⟩⟩⟩)
    (fun _ a _ p => ((measures_self c).dense a p).imp fun _ => and_assoc.2) (fun _ _ _ => c.alg_of_const) a
    (show Bdl (τ (c.tr u _)) by simpa using b)
  simpa using (c.bundle_translate_and_height a this u).1

end Same

theorem oneCurve [Sheaves L'] [Places L'] (c : SmoothCurve L) (c' : SmoothCurve L') : OneCurve c c' := by
  intro τ e ext consts field comm
  have alg {ι : Type} [Finite ι] {X : L.Sub ι} (x : c.Alg X) : c'.Alg (τ X) := field.le ⟨X, x, rfl⟩
  have tr {ι : Type} [Finite ι] {X : L.Sub ι} (x : c.Alg X) (u) : τ (c.tr u X) = c'.tr u (τ X) := comm (line.pos u) x
  have M : Measures c τ := ⟨fun x => c'.C.neutral (consts.le ⟨_, x, (ext x).symm⟩), fun x b u => tr x u ▸ c'.bundle_translate_and_height (alg x) b u, fun x pos => by
    obtain ⟨_, m, b, near⟩ := (measures_self c').dense (alg x) pos
    obtain ⟨B, a, rfl⟩ := field.ge m
    exact ⟨B, a, b, (τ.dist_eq x a).ge.trans_lt near⟩⟩
  obtain ⟨d, pos, S, back⟩ := Same.exists_scales M c'.square.prices fun n => Same.code_moves c <| by
    have a := c.alg_code 1
    rw [← dist_eq_zero, ← τ.dist_eq (c.alg_tr _ a) a, tr a, c'.tr_const (c'.const_of_neutral (alg a) n), dist_self]
  exact ⟨d, pos, fun _ _ X x => ⟨⟨back x, S.bdl x⟩, S.ht_eq x, fun _ x' => S.h0_eq x' x⟩⟩

end GaussianFoundations.Moduli

import Gln.GaussianModel.FormsAsCovers.SheafTests.TotalSpace.HeckeRecurrence
import Gln.GaussianModel.FormsAsCovers.SheafTests.TotalSpace.RapidDecay
import Gln.GaussianModel.FormsAsCovers.SheafTests.TotalSpace.ClippedTests
import Gln.GaussianModel.FormsAsCovers.SheafTests.TotalSpace.CuspFormWeights
import Gln.GaussianModel.FormsAsCovers.Boundary.GoodPrimes.BoundedLatticeDuration

namespace FormsAsCovers.Tests.Box
open Grand Global NumberField Filter Space FormsAsCovers.Tests.Cusp Real Sheaves Hecke
open Grand.Limit (Divisors majorant)
open FormsAsCovers.Boundary.Good (IsBase OnBoundary InTube norms)
open FormsAsCovers.Graph (Pair graph)
open FormsAsCovers.Period (total total_comp)
open FormsAsCovers.Tube (view)

variable {n N : ℕ} {P : Type} (Z Z' : P → ℝ)

abbrev Special := {p // 0 < Z p ∧ 0 < Z' p}

def base : PointedCone ℝ (Special Z Z' → ℝ) where
  carrier := {V | 0 ≤ V ∧ ∃ C ≥ 0, ∀ p : Special Z Z', C * Z' p < Z p → V p ≤ C * Z p}
  zero_mem' := ⟨le_rfl, 0, by simp⟩
  add_mem' := fun ⟨a, C, c, l⟩ ⟨b, C', c', k⟩ => ⟨add_nonneg a b, C + C', add_nonneg c c', fun p lt => by
    have := p.2.2
    grw [Pi.add_apply, l p (by nlinarith), k p (by nlinarith), add_mul]⟩
  smul_mem' := fun ⟨r, h⟩ V ⟨a, C, c, l⟩ => ⟨smul_nonneg h a, (r + 1) * C, by positivity, fun p lt => by
    change r * V p ≤ _
    grw [l p (by nlinarith [mul_nonneg c p.2.2.le])]
    nlinarith [p.2.1]⟩

namespace Over
variable {Z Z'} [Divisors P] {Ω : Set P} [HasField n] {G : Good n N} {x : P → Pair n} (o : Over Ω G x Z Z') [IsPrincipalIdealRing (𝓞 (Fld n))]
  (h : Places Ω (fun p => (x p).chain) fun p => graph (x p).det) [NeZero n] [FormsAsCovers.Graph.IsGauss (Fld n)] [Subsingleton (InfinitePlace (Fld n))]
include o h

local notation "𝐒" => Good.S Ω (fun p => Pair.chain (x p)) G

theorem isBase : IsBase (base Z Z') fun p => view (x p.1).chain 1 := by
  let i (p : Special Z Z') : Ω := ⟨p, o.inside p.2.1⟩
  have e (p : Special Z Z') : Z p = (x p).chain.fieldAnomaly G.b := congrFun o.eq (i p)
  have e' (p : Special Z Z') : Z' p = (x p).chain.fieldMirror.fieldAnomaly G.b :=
    have e : Z' p = max _ 0 := congrFun o.eq' (i p)
    e.trans (max_eq_left (le_of_lt (by simpa [e] using p.2.2)))
  have prog (p : Special Z Z') : Graph.IsProgression (graph (x p).det) (Graph.step G.v) (Z p) (Z' p) := by
    have := G.progression h (p := i p) (o.special ▸ lt_inf_iff.2 p.2)
    rwa [← o.eq, ← o.eq'] at this
  have fin (p : Special Z Z') := let ⟨_, k⟩ := (prog p).support; (x p).isFinite_det.1 (Graph.isFinite_of_graph (x p).det_fixed ((k _).2 ⟨0, rfl⟩))
  refine Boundary.Good.isBase (fun p => h.fixed (i p)) (fun p => h.tropical (i p)) fin (fun _ => And.left) (fun d z => ?_) fun B => ?_
  · obtain ⟨C, -, k⟩ := G.exists_zp_eq_mul_fieldAnomaly z
    refine ⟨fun p => |C| * (Z p + Z' p), (base Z Z').smul_mem (x := fun p : Special Z Z' => Z p + Z' p) (abs_nonneg C) ?_, fun p => ?_⟩
    · exact ⟨fun p => (add_pos p.2.1 p.2.2).le, 2, zero_le_two, fun p _ => by linarith [p.2.2]⟩
    have a := k _ (x p).fixed (fin p).1 (e p ▸ p.2.1)
    have b := k _ (x p).fixed.isFixed_fieldMirror (by simpa using (fin p).2) (e' p ▸ p.2.2)
    rw [← e] at a
    rw [← e', Chain.fmirror_zp_eq_mirror_zp] at b
    refine ⟨a.trans_le ?_, b.trans_le ?_⟩ <;> nlinarith [p.2.1, p.2.2, le_abs_self C, abs_nonneg C]
  refine ⟨fun p => if exp B * Z' p < Z p then Z p else max (Z p) (graph (x p).det (log (Z' p / Z p))),
    ⟨fun p => by dsimp; split_ifs <;> simp [p.2.1.le], exp B + 1, by positivity, fun p l => ?_⟩, fun p σ l => ?_⟩
  · dsimp only
    rw [ite_eq_left (by linarith [p.2.2])]
    nlinarith [p.2.1, exp_pos B]
  obtain le | lt := le_or_gt (graph (x p).det σ) (Z p)
  · exact le.trans (by dsimp only; split_ifs <;> simp)
  have eq := (prog p).eq ((min_le_left ..).trans_lt lt)
  have := p.2.2
  dsimp only
  rw [ite_eq_right (not_lt.2 (by rw [← eq]; gcongr; linarith [abs_le.1 l]))]
  exact le_max_of_le_right (by rw [← eq, div_mul_cancel_right₀ this.ne', exp_neg, inv_inv, log_exp])

variable (dets : Graph.IsChains fun p => (x p).det) [NeZero N] (K : Charts Ω (fun p => (x p).chain) (fun p => graph (x p).det) N) {σ : ℝ} {u : P → ℝ}
  {φ : RamanujanBound.Cusp.GA (frank n) (Fld n) → ℂ} {α : Fin (frank n) → ℂ} (t : IsTame N φ) (hα : RamanujanBound.Statement.HasSatake G.v φ α)
  {ψ : ℝ → ℂ} (l : LocallyLipschitz ψ) (s : ψ.support ⊆ Metric.closedBall σ (1 / 4))
include t l s

theorem isTest : ∀ᶠ T in (total P).rich ×ˢ (space Ω).rich, ∀ ⦃ρ a χ⦄, Local Subtype.val T.1 T.2 (Z ⊓ Z') ρ → T.2.IsTest (T.2.LiesOn 𝐒) a χ →
    ∃ c, T.1.IsTest (fun _ => True) c fun M => K.net.test T.2 (weight N φ ψ) 𝐒 χ (ρ (T.1.cone Z' (T.1.cone Z M))) := by
  filter_upwards [(o.legs h).isTest.prod_inl _, ((G.fibre h).isTest K (σ := σ) (t.isWeight l (.of_support_subset_isCompact (isCompact_closedBall ..) s))
    fun _ m => s (support_weight m)).prod_inr _] with T ⟨_, _, res⟩ test ρ a χ loc k
  obtain ⟨_, -, comp⟩ := o.special ▸ loc.isTest
  exact ⟨_, res (comp (test a χ k).choose_spec)⟩

include dets hα

theorem vanishes (d : u ∈ (total P).Div) (on : OnBoundary (base Z Z') (fun p => view (x p.1).chain 1) (u ∘ Subtype.val)) :
    ∀ᶠ T in (total P).rich ×ˢ (space Ω).rich, ∀ ⦃ρ a χ⦄, Local Subtype.val T.1 T.2 (Z ⊓ Z') ρ → T.2.HasAngles 𝐒 → T.2.IsTest (T.2.LiesOn 𝐒) a χ →
      ∀ ε > (0 : ℝ), ∀ M, T.1.Kills (u - ε • majorant) M → K.net.test T.2 (weight N φ ψ) 𝐒 χ (ρ (T.1.cone Z' (T.1.cone Z M))) = 0 := by
  have U : Boundary.HasUnits fun p => view (x p).chain 1 := ⟨(K.units.smul _).unit, (K.units.smul _).bound⟩
  obtain ⟨b, hb, quick⟩ := isRapid t l.continuous (.of_support_subset_isCompact (isCompact_closedBall ..) s) (ℓ := Graph.step G.v) (by linarith [G.le_step])
  obtain ⟨g, ne, recurs⟩ := o.recurs h dets K t hα l s
  set f := fun j : ℤ => weight N φ fun s => ψ (s + j * Graph.step G.v)
  have near {j u} (z : ψ (u + (j : ℤ) * Graph.step G.v) ≠ 0) : |u - (σ - j * Graph.step G.v)| ≤ 1 / 4 := by rw [sub_sub_eq_add_sub]; exact s z
  have w (j) : IsWeight (f j) := t.isWeight (l.comp (LocallyLipschitz.id.add (.const _)))
    (.of_support_subset_isCompact (isCompact_closedBall (σ - j * Graph.step G.v) (1 / 4)) fun _ => near)
  have sp (j) : (f j).support ⊆ {z | |spot z - (σ - j * Graph.step G.v)| ≤ 1 / 4} := fun _ m => near (support_weight m)
  obtain ⟨𝒮, countable, div, rich⟩ := rapid_on (f := Subtype.val) (h := u) U (o.isBase h) (let ⟨H, a, b⟩ := exists_dominates d; ⟨H, a, b⟩) on hb
  have := countable.to_subtype
  let I := {i : ℤ × ℕ × 𝒮 // ∃ V ∈ base Z Z', ∀ p : Special Z Z', InTube (view (x p.1).chain 1) (b ^ i.1 / b ^ i.2.1) (b ^ (-i.1) / b ^ i.2.1) → i.2.2.1 p ≤ V p}
  choose V mem le using fun i : I => i.2
  choose c pos bound using fun i => (mem i).2
  let W (i : I) := (i.1.2.2.1 - c i • Z) ⊓ (Z - c i • Z') ⊓ Z'
  have clips := exists_clips K hb quick (fun j => (w j).rapid K le_rfl)
    (fun j => let ⟨C, k⟩ := (G.fibre h).admits K (σ - j * Graph.step G.v); ⟨C, k.1, k.2, k.3, fun i p a b c => k.le i p a b (sp j c)⟩)
    (G.fibre h).convexOn (Set.countable_range fun i => W i ∘ Subtype.val) <| Set.range_subset_iff.2 fun i => total_comp _ <|
      inf_div (inf_div (sub_mem (div i.1.2.2.2) (Submodule.smul_mem _ _ o.div)) (sub_mem o.div (Submodule.smul_mem _ _ o.div'))) o.div'
  have legs := o.legs h
  filter_upwards [rich.prod_inl _, clips.prod_inr _, recurs, legs.isTest.prod_inl _, (eventually_countable_forall.2 fun j => (G.fibre h).isTest K (w j) (sp j)).prod_inr _,
    (eventually_countable_forall.2 fun i : I => legs.generic (div i.1.2.2.2) (pos i)).prod_inl _]
  rintro ⟨T, T'⟩ rich clips recurs ⟨c₁, _, res⟩ tests generic ρ a χ loc an test ε hε M kills
  dsimp only at *
  obtain ⟨c₂, _, comp⟩ := o.special ▸ loc.isTest
  obtain ⟨A, hA, clips⟩ := clips a χ test
  choose _ tests using fun j => tests j a χ test
  have add (j) := (res (comp (tests j))).additive
  replace rich := rich (fun j M => K.net.test T' (f j) 𝐒 χ (ρ (T.cone Z' (T.cone Z M))))
    ⟨g, ne, fun D j => ⟨Finset.sum_induction _ (T.Additive _) (fun _ _ => .add) (fun _ _ _ _ _ _ _ => by simp) fun e _ => (add _).smul _, fun M _ _ => by
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, zero_mul, abs_nonpos_iff] using recurs loc an test M j⟩⟩ ⟨A, hA, fun k => ?_⟩ 0
  · have := T.mass_nonneg M
    rw [show weight N φ ψ = f 0 by simp [f]]
    refine abs_nonpos_iff.1 (le_of_forall_gt_imp_ge_of_dense fun δ hδ => ?_)
    grw [(rich.null (f := id) hb hε (δ / (T.mass M + 1)) (by positivity)).2 M trivial kills, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨C, _, clips⟩ := clips k
  refine ⟨c₁ * c₂ * C, by positivity, fun j J D m misses => ⟨add j, fun M _ kills => ?_⟩⟩
  let i : I := ⟨(j, J, ⟨D, m⟩), misses⟩
  obtain ⟨r, small, eq⟩ := clips j J _ ⟨i, rfl⟩ fun p tube => le_of_not_gt fun lt => by
    obtain ⟨⟨a, b⟩, z⟩ : (c i * Z p < D p ∧ c i * Z' p < Z p) ∧ 0 < Z' p := by simpa [W] using lt
    exact a.not_ge ((le i ⟨p, (mul_nonneg (pos i) z.le).trans_lt b, z⟩ tube).trans (bound i _ b))
  have := generic i (comp ((tests j).add (small.smul (-1)))) (fun M a b => by simp [eq _ (o.special ▸ loc.liesOn a a) (loc.liesOn a b)]) M kills.liesOn
  simp only [Function.comp_apply, neg_smul, one_smul, Pi.add_apply, Pi.neg_apply, add_neg_eq_zero] at this
  exact (congrArg abs this).trans_le (((res (comp small)).le (M := M) trivial).trans_eq (by ring))

end Over
end FormsAsCovers.Tests.Box

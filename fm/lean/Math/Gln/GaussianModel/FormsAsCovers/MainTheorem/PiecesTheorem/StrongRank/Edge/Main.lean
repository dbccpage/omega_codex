import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Edge.LiftsAlongRay
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Edge.BlindProductSequences

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Rays.Edge
open Prime.Inner Inner.Folding Inner.Folding.Term
open GaussianFoundations.Laurent QuaternionForms Filter Topology Finset Summit.Prime.Strong
open Generic (koszul)
open Transport.Frame (gauge_eq)
open Tests.Filtration (of_mem of_mul)
open scoped ENNReal


set_option maxHeartbeats 1600000 in
theorem exists_edge (d k n : ℕ) [NeZero d] (n0 : 0 < n) : ∃ rim, ∃ j ∈ Icc 1 rim, ∃ C > (0 : ℝ), ∀ ℓ ≥ (0 : ℝ), ∀ α > (0 : ℝ), ∃ T, ∀ {B : Ground} {P ν : Type} [Grand.Limit.Divisors P] {N K W : ℕ} [NeZero N]
    {𝕏 : Model P d} {𝕐 : 𝕏.Over} {H} {A : B.Tame tripleUltrafilter} [Fintype ν] [DecidableEq ν] {𝔸 : ν → Window 𝕐 H d} {R Q : Inner 𝕐 H A} {h} {first : ν → Deg H}
    {F : Q.Folding fun l : Finset (Fin (d + 1)) × ν => first l.2 + #l.1 • (𝔸 l.2).h} {p : Q.Poles h} {f} {Θ : Ray 𝕐 H N} [Algebra ℚ (Op A.L)] [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)]
    {c : B.Cell tripleUltrafilter} (S : F.Term p R f Θ W) (O : CellChoice f c) (ρ : (S.weak O).FiniteModuleReading K) {τ Z U v x V ε η} {r : ℕ}, Spans R → n ≤ r → K ≤ n ∧ K ≤ W → Θ.𝔹.h = (k + (d + 2)) • v → k + (d + 2) ∣ N →
    (∀ᶠ m in Θ.D.𝒰, IsKilled S O m (V m) ∧ Transport.AreSmall 𝕐 {(V m).1} ((n : ℝ)⁻¹ • Θ.D.h m)) →
    Robustness.Ranks.IsRank Θ.D.𝒰 (L := fun m => Robustness.Values.stage (O.𝕋 m) (Θ.D.ample m) (bare 𝕐 H)) K τ → HasBlindSmallBoundaryRank Θ O k n x (r • x) V ε τ → ε ∈ Set.Icc 0 1 →
    HasTinyBoundary 𝕏 Θ.𝔹.h Θ.Φ (T * r) x → 0 < η → Sees S k j rim Z U v x ℓ η → |τ (ρ.mod (S.sub O (Z true)) (S.sub O (Z false)))| ≤ C * (α + ε * ℓ) + C * N * η := by
  obtain ⟨j, j0, C, C0, main⟩ := blind_exists_rank_boundary_independent d k n n0
  obtain ⟨G, G0, eG⟩ : ∃ G > d, (d + 2) * 2 ^ IsPole.stepCount d = G := ⟨_, lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_right _ (by positivity)), rfl⟩
  have G1 : (1 : ℝ) ≤ G := mod_cast G0.pos; have := G0.pos
  refine ⟨(j + (d + 1) * last d j + IsPole.stepCount d) * (k + (d + 2)), j, mem_Icc.2 ⟨j0, le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))⟩, C * (2 * G), by positivity, fun ℓ ℓ0 α α0 => ?_⟩
  obtain ⟨T, T0, many⟩ := ((eventually_gt_atTop 0).and ((tendsto_natCast_atTop_atTop.atTop_mul_const α0).eventually_ge_atTop ((d + 1) * ℓ))).exists
  refine ⟨2 * (d + 1) * (T + 1), ?_⟩
  intro B P ν _ N K W _ 𝕏 𝕐 H A _ _ 𝔸 R Q h first F p f Θ _ _ c S O ρ τ Z U v x V ε η r spans long few step divides killed rank ⟨τ', agrees, blind⟩ ⟨ε0, ε1⟩ ⟨⟨cx, x0⟩, w₀, t₀, under₀, neg₀⟩ η0 sees
  have N1 : (1 : ℝ) ≤ N := mod_cast NeZero.pos N; have N0 := NeZero.pos N
  obtain ⟨δ, δ0, eδ⟩ : ∃ δ > 0, δ = 2 * G * (α + N * η) := ⟨_, by positivity, rfl⟩
  have less : α ≤ δ ∧ 2 * (G * η) ≤ δ ∧ N * (η + η) ≤ δ := ⟨by grw [eδ, ← G1, ← N1]; linarith only [α0, η0], by grw [eδ, ← α0.le, ← N1]; linarith only, by grw [eδ, ← G1]; linarith only [α0]⟩
  have am := (fine_step step divides.choose_spec 0).1
  obtain ⟨M, same, reads⟩ := sees.reads O ρ few.2 η0 rank
  obtain ⟨g, cg, dies⟩ := sees.rim (T := 2 * (d + 1) * (T + 1)) S O spans ⟨⟨cx, x0⟩, w₀, ⟨t₀.1, t₀.gap 2 (by
    have := n0.trans_le long; rw [mul_assoc, mul_assoc]; exact Nat.le_mul_of_pos_right _ (by positivity))⟩, under₀, neg₀⟩ j0 δ0 (by
      nlinarith only [less.2.1, G1, η0, show (d + 1 : ℝ) ≤ G from mod_cast G0])
  obtain ⟨w, tw, under, neg, e0, tx⟩ : ∃ w, IsTiny Θ.𝔹.h (2 * (d + 1) * (T + 1)) w ∧ w.1 ≤ (r • x).1 ∧ 𝕏.Negligible Θ.Φ (r • x - w).1 ∧ 0 ≤ (r • x).1 ∧ IsTiny (r • x) n x :=
    ⟨r • w₀, ⟨t₀.1.times r, t₀.2.of⟩, nsmul_le_nsmul_right under₀ r, by rw [show r • x - r • w₀ = (r : ℝ) • (x - w₀) by module]; exact neg₀.smul (Θ.le.1.trans Θ.le.2) (sub_nonneg.2 under₀) r,
      nsmul_nonneg x0 r, cx, cx.gap r n⟩
  generalize r • x = e at agrees blind under neg e0 tx
  have ce : Nef e := (tx.gap 0).of
  have ignores := (isFirm O (S.ready.twist S.cv) (spans.twist S.cv)).ignores (v := e - w) (n := 2 * (d + 1) * (T + 1)) (A := (d + 1) * (j + 1)) (κ := fun m => N * (Θ.β * (m + 1)))
    (𝓡 := insert (j • Θ.𝔹.h + g) (fine j v (k + (d + 2)))) (sub_nonneg.2 under) neg Θ.ample.1 ⟨tw.1, ce.of⟩ (.insert _ ((Set.finite_Icc ..).image _))
    (Set.forall_mem_insert.2 ⟨(Weak.ample H).add (Robustness.Values.ample_nsmul (Y := 𝕐) Θ.ample.1 j0) cg, Set.forall_mem_image.2 fun y i => Robustness.Values.ample_nsmul (Y := 𝕐) am (by have := i.1; omega)⟩)
    (ENNReal.ofReal_pos.2 δ0) (by positivity) (tendsto_poles S)
  rw [same]
  refine (main (V := placed (R.twist S.cv) h O) (X := part S O (U · false)) (Y := part S O (U · true)) (T := T) rank agrees blind (uniform O (S.ready.twist S.cv) ce e0 n) ⟨few.1, T0, ⟨ε0, ε1⟩, δ0, ℓ0⟩
    (by grw [many, less.1]) (reads.mono fun _ l => casts_less l le_rfl less.2.2) ?_).trans
      (by rw [eδ]; nlinarith only [G1, show 0 ≤ C * (ε * ℓ) by positivity])
  filter_upwards [sees.level O step divides rfl η0 (eG ▸ less.2.1), dies, ignores, killed] with m ⟨u, ⟨i, eu⟩, ray, flaws⟩ ⟨tg, dies⟩ ignores ⟨killed, small⟩
  obtain ⟨ι, of, val⟩ := O.exists_of (h := h) (S.ready.twist S.cv).sound m
  rw [← Θ.on.degree] at ignores
  exact ⟨u, w, g, ⟨ι, of, fun a q => ⟨val a q ▸ odd_part (U := (U · true)) S O (sees.ext m true) q, by rw [Generic.elen_eq_top_bot, gauge_eq]; exact Weak.Cone.ne_top _ q _ _, killed a q⟩⟩,
    ⟨(spans.twist S.cv).isLean O m, fun _ => sees.part_le O⟩, ⟨ray, eu ▸ (Weak.ample H).add am (Nef.times Θ.cvx i)⟩, ⟨small, x0, tx, tw.ray m, tg⟩, ⟨(Θ.D.ample m).axes, rfl, flaws⟩,
    ignores (Set.forall_mem_insert.2 ⟨⟨_, .inl rfl, j * (N * (Θ.β * (m + 1))), by rw [Θ.on.degree]; module⟩,
      Set.forall_mem_image.2 fun y l => ⟨y • v, .inr ⟨y, l, rfl⟩, y * i, by rw [eu]; module⟩⟩), dies⟩

end FormsAsCovers.Summit.Prime.Rays.Edge

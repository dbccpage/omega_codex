import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RayComparison.WeightBounds
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.GeometricRank.DeterminantThetaUnits

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Strong
open Filter Topology Summit.Main
open Grand (Chain)
open Grand.Limit (Divisors)
open Infinity.True (IsBasic)

local notation "Cvx" => Grand.Limit.IsConvex


set_option maxHeartbeats 3200000 in
theorem eventually_steady (G : Given) : ∀ᶠ C : Choices G in choices G, ∀ [C.HasGrids] {m} (_ : IsMajor C m) (Θ : Robustness.Polytopes.Thetas G.n) (s : ℚ) {P : Type} [Divisors P] {d} {X : Summit.Model P d} {π}
    (f : C.total.Hom X (· ∘ π)), letI pr p := C.pr (π p); ∀ z ∈ Choices.signs, Tests.Flat.IsUnits (pr · |>.chain) → Generic.HasNarrowDenominators X (C.fast ∘ π) (Fibres.sharp pr) → (Fibres.sharp pr).Nonempty →
      (∃ t, ∀ p, |(-C.bandData.B s) p| ≤ t * m p) ∧ ∃ T : Factor X C.total pr (Fibres.weightOf C.N (z • G.φ) (Fibres.cutoffAt G.n C.bandData.ρ s)) (-s) π (C.bandData.B s) C.fast
        (Θ.Q fun p => (C.pr p).chain) ((basics (C.pr · |>.det) m).pull (π := π) fun _ => f.isPull.convex),
      (T.ζ = C.bandData.ζ z s ∧ T.r = Real.exp s) ∧ ∃ a c M, (Grand.Limit.IsConvex (rounds C a s c) ∧ 0 ≤ rounds C a s c ∧ 0 ≤ c) ∧ (Grand.Limit.IsConvex M ∧ (C.bandData.B s)⁺ ≤ M) ∧ T.Z = rounds C a s c + M ∘ Prod.fst ∧
      ∃ ι > 0, BoundsBandWeight C.total.line (fun H => T.r⁻¹ • lineTest (Robustness.Good.dim C.total) T.ζ (C.bandData.B s) T.r H) (Θ.Q fun p => (C.pr p).chain) (rounds C a s c) (C.bandData.B s)
        (fun i => strict (C.bandData.B s - (i : ℝ) • C.fast) T.r) ι := by
  filter_upwards [Far.Short.five G, Far.Short.points G] with C five sound _ m major Θ s P _ d X π f z sign units fading some
  obtain ⟨⟨short, -⟩, long, -⟩ := sound.1 ⟨z, sign⟩
  have place : Summit.Exact.Pulls (Summit.Exact.place (P := C.T.P) C.k (-s)) := Summit.Exact.pulls_place _
  have mid : Summit.Exact.Pulls fun p : C.T.P => (Summit.Exact.place C.k (-s) p, (0 : ℝ)) := fun _ k => place (convex_mid k)
  obtain ⟨g, moved⟩ := Far.exists_scale (G := G) (-s)
  obtain ⟨t, t0, gauge⟩ := major.moved g
  simp only [← moved] at gauge
  have eq := C.classes.class_params_eq.2.2.2 s; have m0 (p) : 0 ≤ m p := major.nonneg p
  obtain ⟨⟨M, band⟩, M', wall⟩ := And.intro C.classes.outer.own.le C.classes.far.base.le
  replace band (p) : |(-C.bandData.B s) p| ≤ |M| * t * m p := eq ▸ (band (Summit.Exact.place C.k (-s) p) _ (mul_nonneg t0 (m0 p)) (gauge · p)).trans
    (by simpa [mul_assoc] using mul_le_mul_of_nonneg_right (le_abs_self M) (mul_nonneg t0 (m0 p)))
  have top := major.basic.smul (t := |M| * t) (by positivity)
  refine ⟨⟨_, band⟩, exists_steady short long (five.1 _) Θ s ⟨top.convex C.family.dets (zero_mem _), fun p => (max_le (neg_le_abs _ |>.trans_eq' (neg_neg _)) (abs_nonneg _)).trans (band p)⟩
    f sign units fading some ?_⟩
  have mem {u} (basic le) : u ∘ π ∈ ((basics (C.pr · |>.det) m).pull (π := π) fun _ => f.isPull.convex).1 := ⟨u, mem_basics basic le, rfl⟩
  simp only [List.forall_mem_cons]
  exact ⟨mem (basic_place (mid.basic C.classes.far.base.basic)) ⟨M' * t, fun p => (wall (Summit.Exact.place C.k (-s) p, 0) _ (mul_nonneg t0 (m0 p)) (gauge · p)).trans (by simp [mul_assoc])⟩,
    mem (eq ▸ basic_place (place.basic C.classes.outer.own.basic)) ⟨_, band⟩, mem basic_z (leg_le major.unit),
    mem basic_mirror (leg_le fun φ => by simpa only [Chain.mirror_G] using major.unit _),
    mem top ⟨_, fun p => (abs_of_nonneg (mul_nonneg (by positivity) (m0 p))).le⟩, nofun⟩

end FormsAsCovers.Summit.Prime.Strong

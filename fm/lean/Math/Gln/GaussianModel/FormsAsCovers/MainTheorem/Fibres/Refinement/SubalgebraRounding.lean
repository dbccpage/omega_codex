import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.BoxSums
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Densities.ProportionalDensities
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.ProductWithLine.DirectImages

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer
open CategoryTheory RamanujanBound Filter Topology Transport Finset Robustness.Ranks
open Grand.Limit (Divisors)
open Language.Thick (coh)
open Summit.Generic (reach window)
open scoped NNReal

attribute [local instance] Abelian.hasFiniteBiproducts

theorem mrank_restrict {G B S B' S' R α β : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [Ring B'] [SetLike S' B']
    [AddSubgroupClass S' B'] {ℬ : G → S'} [GradedRing ℬ] [Ring R] [BigLength R] [Fintype α] [Fintype β] {M : GrMod ℬ (GenericFibreTheory.Rational.Spaces R)} (f : B →+* B') (mem) {a : α → G} {b : β → G}
    {s : α → β → B} (m : ∀ i j, s i j ∈ 𝒜 (b j - a i)) : mrank (𝒜 := 𝒜) a b s (M.restrict (.id G) f mem) = mrank a b (f <| s · ·) M :=
  congrArg (rank <| Limits.biproduct.matrix ·) (funext₂ fun i j => GrMod.restrict_act _ _ _ _ (m i j))

set_option maxHeartbeats 800000 in
theorem eventually_rounded (d : ℕ) [NeZero d] : ∀ᶠ N : ℕ in atTop, ∀ {P A R : Type} [Divisors P] [Ring A] [Algebra ℚ A] [Ring R] [Algebra ℚ R] [BigLength R]
    {F : Tests.Filtration (convex P) d A} {H} {𝔸 : Language.Rich (F.axes H)} (𝔹) [Transport.Same (F.axes H) 𝔹] {moves am U μ η ν} {c : ℝ≥0} {M : GrMod (F.deg H) (GenericFibreTheory.Rational.Spaces R)}, 0 < c →
    IsThickNearlyRegular ⟨⟨𝔸, ⟨R⟩⟩, moves, 𝔹.h, am, ⟨U, ∅, ∅⟩⟩ 𝔹 N {a | ∃ n ∈ Icc 1 (reach d), a = n • 𝔹.h} M (μ / c) (η / c) ν →
    ∃ χ : Deg H → ℝ, ∀ {X : Summit.Model P d} {Y : X.Over} (ring mem), letI φ : Y.all.Map F H H := ⟨.id _, ring, mem⟩
      φ.IsProper → (∀ s ∈ injective Y H, φ.alg s ∈ U) → ∃ T : FormsAsCovers.Summit.Strong.Rounded Y 𝔹.h (N * η) (ν · * (2 * N * μ)), T.chi = χ ∧ T.c = c ∧
        ∀ {α β : Type} [Fintype α] [Fintype β] (a : α → _) (b : β → _) (s), (∀ i j, s i j ∈ Y.all.deg H (b j - a i)) →
          Grand.ParametrisedFamilies.gauge _ (Summit.Generic.matrix T.V a b s).range ⊥ = .ofReal (mrank a b (φ.alg <| s · ·) M) := by
  filter_upwards [eventually_rounding d (reach d)] with N round P A R _ _ _ _ _ _ F H 𝔸 𝔹 same moves am U μ η ν c M c0 fair
  obtain ⟨E, ⟨⟨f, comm, near⟩, reg⟩, light, thick⟩ : ∃ E : (F.axes H).Mod R, Rounds {a | ∃ n ∈ Icc 1 (reach d), a = n • 𝔹.h} M E (N * (η / c)) ∧ size 𝔹.h E ≤ N * (μ / c) ∧
      ∀ {s g} {δ : ℝ}, s ∈ U → s ∈ F.deg H g → 0 ≤ δ → δ ≤ 1 → Dom 𝔸 (δ • 𝔹.h) g → loss 𝔹.h g s E ≤ ν δ * (N * (μ / c)) :=
    (@round ⟨⟨𝔸, ⟨R⟩⟩, moves, 𝔹.h, am, ⟨U, ∅, ∅⟩⟩ 𝔹 same rfl _ _ _ _ _
      (by rintro _ ⟨n, m, rfl⟩; exact ⟨nsmul_mem am.nef n, nef_sub am.nef (mem_Icc.1 m).2⟩) fair).imp fun _ k => ⟨k.1, k.2.2⟩
  refine ⟨(c : ℝ) • E.obj.chi, fun {X Y} ring mem proper sub => ?_⟩
  let φ : Y.all.Map F H H := ⟨.id _, ring, mem⟩
  obtain ⟨Q, e⟩ : ∃ Q : (Y.all.axes H).Mod R, ∀ j, Nonempty (coh j Q ≅ φ.res (coh j E)) := ⟨_, (Far.Line.coh_direct proper.axes · E)⟩
  have lens (a j) : len ((coh j Q).obj a) = len ((coh j E).obj a) := len_congr ((GrMod.eval _ _ a).mapIso (e j).some)
  have rows (a) : Tests.Mods.row Q a = Tests.Mods.row E a := (hasSum_row ..).unique (by simpa only [lens] using hasSum_row E a)
  have loss {a b s} (m : s ∈ Y.all.deg H (b - a)) (j) : isoError ((coh j Q).act a b s) = isoError ((coh j E).act a b (φ.alg s)) := by
    have k := congrArg rank ((e j).some.hom.comm a b s)
    have iso (a) : IsIso ((e j).some.hom.app a) := ((GrMod.eval _ _ a).mapIso (e j).some).isIso_hom
    rw [rank_comp_mono, rank_epi_comp, GrMod.restrict_act _ _ _ _ m] at k
    simp only [isoError_eq, lens, k]; rfl
  have inside : window (⟨∅, ∅, ∅⟩ : Kind (Y.all.deg H)) 𝔹.h (reach d) ⊆ {a | ∃ n ∈ Icc 1 (reach d), a = n • 𝔹.h} := fun _ => .imp fun _ => .imp_right (by simp)
  have shades := (IsNearIsoOn.iso (e 0).some.symm (M := φ.res M) ⟨f, fun a b _ m => by
    rw [GrMod.restrict_act _ _ _ _ m, GrMod.restrict_act _ _ _ _ m]; exact comm a b (φ.alg_mem _ _ m), near⟩).mono inside (mul_div_assoc ..).ge
  refine ⟨⟨R, Q, (Frame.rowModuleFunctor _ _).obj (φ.res M), c, c0, fun θ m => ?_, ⟨_, shades.casts, _, 𝟙 _, 𝟙 _, fun n m => ⟨⟨nofun, nofun, nofun⟩, ?_⟩⟩,
    fun n m => by rw [Frame.irreg, rows, lens, mul_div_assoc]; exact reg _ ⟨n, m, rfl⟩⟩, congrArg ((c : ℝ) • ·) (funext fun a => finsum_congr fun j => ?_),
    rfl, fun a b s m => by dsimp only; rw [gauge_range_eq_rank, mrank_restrict φ.alg φ.alg_mem m]⟩
  · have μ0 := (size_nonneg ..).trans light; have := m.1
    grw [Kind.gauge, thin_le_of (U := injective Y H) (g := θ • 𝔹.h) (mul_nonneg (m.1.trans (fair.le m.1)) μ0) fun s o deg => le_of_eq_of_le (sum_congr rfl fun n _ => tsum_congr (loss (by simpa)))
      (thick (sub s o) (φ.alg_mem _ _ deg) m.1 m.2 (.refl (𝔸.nef.smul_mem m.1 am.nef))), show size 𝔹.h Q ≤ _ from le_of_eq_of_le (by simp only [size_eq_sum, rows]) light]
    exact le_trans (b := 2 * (ν θ * (N * (μ / c)))) (by linarith [mul_le_mul_of_nonneg_right (fair.le m.1) μ0]) (le_of_eq (by ring))
  · exact and_self_iff.2 ((isoError_of_isIso (𝟙 _)).trans_le ((isoError_nonneg _).trans ((near ⟨_, n, m, rfl⟩).trans (mul_div_assoc ..).ge)))
  exact congrArg _ (by simpa only [Language.Thick.len_coh] using lens a j)

end FormsAsCovers.Summit.Fibres.Finer

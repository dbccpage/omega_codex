import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SideComparison.ShortLattice.FreeCover
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.SquareData
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankFunctions.RankPullback

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Robustness
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit Robustness.Bridge Set Filter Tests.Filtration Far.Halves Join.Short
open scoped ENNReal NNReal Grand.Volume
variable {Ω : Lin} [World Ω] [Arith Ω] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {c : Blur.ModuleRanks.Setup Ω n} {P ι : Type} [Divisors P] {d N r k l ν : ℕ}
  {X X₁ : Summit.Model P d} {H : (convex P).Convex} {T : ℚ} {θ : ℝ} {m K Λ δ η : ℝ≥0}

namespace Middle.Input.Sheet
variable [Variety.Consts (Legs c) X.self.Fn] {far : Bool} {E : Scene c X N far} {D : Input E T m} (S : D.Sheet) (O : E.Over X₁ H) (𝓑 : Set E.β) (M : Formal (Bridge.Terms E.f) S.k)
  (x : Row (Bridge.Terms E.f) S.k M.Ω)

structure IsSlim (ν : ℕ) (p : E.I × ℕ → Deg H) (r : ℕ) (θ : ℝ) (K Λ : ℝ≥0) : Prop where
  built : S.IsBuilt
  formed : Formed E.S (range D.row) _ (S.U · x.src)
  size : ∃ κ ≤ K, S.HasSize x.src ν κ
  twist : M.e + x.deg ∈ Icc 0 1
  grid : ∃ level, D.IsGrid O 𝓑 level r θ Λ
  wide : 2 * r + d + 3 ≤ N
  flat (q) (t : ℝ) : IsConvex (t • (O.h q - p q)).1

variable {S O 𝓑 M x} {p : E.I × ℕ → Deg H} (h : S.IsSlim O 𝓑 M x ν p r θ K Λ)
include h

theorem IsSlim.size_le (t : ℝ) : ∀ᶠ q in E.T.𝒰, ∀ y ≤ t, ν * S.size O 𝓑 x.src (M.e + x.deg) (y • p q) q ≤ bound d (2 * frank n - 2) N K m t :=
  let ⟨_, le, has⟩ := h.size; let ⟨_, grid⟩ := h.grid; has.eventually_le h.built grid le h.twist h.flat h.wide t

theorem IsSlim.bounded (t : ℝ) : ∀ᶠ q in E.T.𝒰, Gauged.gauge ((S.side O 𝓑 M x ν q).G.row (t • p q)) ⊥ ≤ bound d (2 * frank n - 2) N K m t :=
  (h.size_le t).mono fun q k => (gauge_side x q _).1.trans (k t le_rfl)

theorem IsSlim.jump (mesh : θ ∈ Icc 0 (1 / 32)) (lt : Join.Short.slope (2 * frank n - 2) r K m Λ * θ < δ) (pos : ∀ᶠ q in E.T.𝒰, 0 ≤ (p q).1) : ∀ᶠ q in E.T.𝒰,
    letI G := (S.side O 𝓑 M x ν q).G; G.IsFinite ∧ ∀ t ∈ Icc (1 / 8 : ℝ) (2 * r + 2), Gauged.gauge (G.row ((t + θ) • p q)) (G.row ((t - θ) • p q)) ≤ δ := by
  obtain ⟨⟨_, le, has⟩, _, grid⟩ := And.intro h.size h.grid
  filter_upwards [has.eventually_near h.built grid le h.twist h.flat mesh lt, pos] with q near pos
  have key := gauge_side (O := O) (𝓑 := 𝓑) (ν := ν) x q
  exact ⟨fun a => ne_top_of_le_ne_top (key a).2.1 (key a).1, fun t i => (ENNReal.add_le_add_iff_right (key _).2.1).1
    (((key ((t - θ) • p q)).2.2 ((t + θ) • p q) (smul_le_smul_of_nonneg_right (by linarith [mesh.1]) pos)).trans (near t i))⟩

end Middle.Input.Sheet

abbrev Whole.Charts.slower (C : Whole.Charts X) (sub : ∀ {D s}, s ∈ C.model.self.all.sec D → C.model.self.fn s ∈ X.self.secs D) : Slower X C.model := ⟨.id X.self.Fn, sub⟩

namespace Whole.Net
variable {P₀ : Type} [Divisors P₀] {d₀ : ℕ} [NeZero d] {X₀ : Summit.Model P₀ d₀} {π : (P₀ → ℝ) →ₗ[ℝ] P → ℝ} {half : Half X₀ X π} {Q : ℕ → P₀ → ℝ} (R : Net half Q H)
  (B : half.AveragingModelData c.M.X Q true) {U : Set (X.self.all.Alg H)} {Z : Level → Set (RamanujanBound.Axes.Form (X.self.all.deg H))} (own : ∀ j, ∃ D, IsConvex D ∧ B.Z.W j = π D) (𝓡 : R.Rows N)

abbrev toOver (F : Level → Type) [∀ q, OpField (F q)] [∀ q, Algebra ℚ (F q)] (f : Slower X X₁) (cv : ∀ q, IsConvex (R.ray q).1) :
    letI := B.consts; (R.scene B F U Z own 𝓡).Over X₁ H :=
  letI := B.consts
  { toSlower := f
    deg _ := .id
    deg_eq _ _ := rfl
    val _ a _ := fun ⟨s, m, e⟩ => ⟨X.self.all.of a s, of_mem .., congrArg Variety.ev ((congrArg X.self.fn (value_of m)).trans e)⟩
    h q := R.h q.1 + R.ray q
    ω q := R.ω q.1
    ray := R.ray
    h_eq _ := rfl
    ω_eq _ := rfl
    reads q := (R.exists_regraded_reading q).choose_spec.2.1
    nef q := ⟨(R.ample q).nef, let ⟨_, k, e⟩ := R.own q.1; e ▸ half.pull k, cv q⟩ }

variable {R B own 𝓡} {𝕋 : Level → Summit.Near.EvenSiteBaseChange X.self} {C : Charts X} {p : Level → Deg H} {cv : ∀ q, IsConvex (R.ray q).1}
  {sub : ∀ {D s}, s ∈ C.model.self.all.sec D → C.model.self.fn s ∈ X.self.secs D}
set_option maxHeartbeats 1600000

def _root_.FormsAsCovers.Summit.Robustness.Whole.IsOdd.slow {𝕋 : Summit.Near.EvenSiteBaseChange X.self} {S : Loom X} {v : Parts _ _ ι} (o : IsOdd 𝕋 S v)
    (sub : ∀ {D s}, s ∈ C.model.self.all.sec D → C.model.self.fn s ∈ X.self.secs D) : IsOddForSlower (X := X) (X₁ := C.model) (Values.slowCopier 𝕋 C) (C.slower sub) S v :=
  ⟨o.j, o.ρ, o.eq, o.same, (⟨·, rfl⟩), o.closed, o.injects, o.spans⟩

theorem eventually_hasBed (t : ℝ) : letI := B.consts; letI O := R.toOver B (U := U) (Z := Z) (X₁ := C.model) own 𝓡 (𝕋 · |>.base.C) (C.slower sub) cv
    ∀ {D : Middle.Input (R.scene B (𝕋 · |>.base.C) U Z own 𝓡) T m} {S : D.Sheet} {𝓑 M x}, S.IsSlim O 𝓑 M x ν p r θ K Λ → (∀ q, Nonempty (IsOdd (𝕋 q) (B.nearlyExactPairing q.1.1) (allRows D q))) →
    ∀ᶠ q in levels, (S.side O 𝓑 M x ν q).HasFreeCover (Values.slowCopier (𝕋 q) C) (p q) (bound d (2 * frank n - 2) N K m t) t := by
  let := B.consts
  intro D S 𝓑 M x h odd
  exact (h.size_le _).mono fun q le => ProductCoverDatum.hasBed (X := X) (X₁ := C.model) (S := B.nearlyExactPairing q.1.1) ((odd q).some.slow sub) R.big.nonneg
    (nonempty_productCoverDatum S (R.toOver B (X₁ := C.model) own 𝓡 (𝕋 · |>.base.C) (C.slower sub) cv) 𝓑 M ν q h.built h.formed).some le

theorem isTame [Finite ι] {g : ι → Level → Deg H} (mesh : θ ∈ Icc 0 (1 / 32)) (lt : Join.Short.slope (2 * frank n - 2) r K m Λ * θ < δ) (row : l < N) (pη : 0 < η)
    (pos : ∀ᶠ q in levels, 0 ≤ (p q).1) (unit : ∀ᶠ q in levels, (∀ i, 0 ≤ (g i q).1) ∧
      ∃ u : X.self.Fnˣ, u.1 ∈ X.self.secs ↑(R.h q.1 + R.ray q - p q) ∧ u⁻¹.1 ∈ X.self.secs ↑(p q - (R.h q.1 + R.ray q))) :
    letI := B.consts; letI O := R.toOver B (U := U) (Z := Z) (X₁ := C.model) own 𝓡 (𝕋 · |>.base.C) (C.slower sub) cv
    ∀ {D : Middle.Input (R.scene B (𝕋 · |>.base.C) U Z own 𝓡) T m} {S : D.Sheet} {𝓑 M x}, S.IsSlim O 𝓑 M x ν p r θ K Λ → (∀ q, Nonempty (IsOdd (𝕋 q) (B.nearlyExactPairing q.1.1) (allRows D q))) →
    (R.scene B (𝕋 · |>.base.C) U Z own 𝓡).terms.Good {x} →
    (∀ i, ∀ j ∈ Icc 1 k, D.Clears l j fun q => j • (R.h q.1 + R.ray q) + g i q) →
    ∀ᶠ q in levels, (S.side O 𝓑 M x ν q).IsTame (Values.slowCopier (𝕋 q) C) (p q) (range (g · q |>.1)) k (l + 1) r θ (bound d (2 * frank n - 2) N K m (d + 2)) δ η := by
  let := B.consts
  intro D S 𝓑 M x h odd good clears
  exact ((eventually_hasBed _ h odd).and ((h.jump mesh lt pos).and (Middle.Input.Sheet.eventually_small_equations (O := R.toOver B (X₁ := C.model) own 𝓡 (𝕋 · |>.base.C) (C.slower sub) cv)
    (𝓑 := 𝓑) (ν := ν) (M := M) h.built good row clears pη unit))).mono fun _ k => ⟨k.2.1.1, inf_le_left, k.2.1.2, k.1, k.2.2⟩

end Whole.Net
end FormsAsCovers.Summit.Robustness

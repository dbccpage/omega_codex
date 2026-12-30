import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Divisors.PulledBackBands
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Rays.RaysForAllCovers
import Gln.GaussianModel.FormsAsCovers.MainTheorem.MainTheorem.ChoicesExist
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Divisors.DeterminantDivisors

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
open GaussianFoundations.Laurent QuaternionForms RamanujanBound Ram Grand.Variety Grand.GradedComplexes Filter Topology Products Products.Rough Prime.Yoneda Finset
open Grand.Limit (Divisors IsConvex)
open Free (act)
open Model.Over (Flat)
open Transport (Dom IsAmple)
open GaussianFoundations.Ideles (Place)

variable {G : Main.Given} (𝕊 : Main.Scene G) (P : Type) [Divisors P]

structure LocalTestData where
  place : P → 𝕊.T.P
  unit : ∀ u ∈ Grand.Limit.units 𝕊.T.P, u ∘ place ∈ Grand.Limit.units P
  convex ⦃u : 𝕊.T.P → ℝ⦄ : IsConvex u → IsConvex (u ∘ place)
  pr : P → Graph.Pair G.n
  family : Infinity.True.IsFamily pr
  det (p) : (pr p).det = (𝕊.T.place (place p)).1.det
  N : ℕ
  [pos : NeZero N]
  φ : Cusp.GA (Grand.frank G.n) (Grand.Fld G.n) → ℂ
  tame : Tests.Cusp.IsTame N φ
  satake : ∀ᶠ v in cofinite, Statement.HasSatake v φ (G.α v)
  (ρ ψ : ℝ → ℝ) (σ s w v : ℝ)
  cut : IsCutoff σ ρ
  narrow : 0 < w ∧ w < v ∧ v ≤ 1 / 64
  Z : P → ℝ
  recipe : Summit.Generic.PullbackFormula Z pr (weightOf N φ ρ) s
  bad : Finset (Place (Grand.Fld G.n))
  profile : Continuous ψ ∧ HasCompactSupport ψ ∧ 0 ≤ ψ ∧ ∀ t, |t - σ| ≤ v → 0 < ψ (-t)
  supportCondition : ∀ 𝔭 ∉ bad, ∀ p, Graph.IsFinite (pr p).det → 0 < Summit.Cover.leg (pr · |>.det) 𝔭 p → Graph.band (pr p).det ψ ≤ Z p
  factors : List ((P → Graph.Pair G.n) × ℂ)
  few : factors.length ≤ 2
  families : ∀ x ∈ factors, Infinity.True.IsFamily x.1 ∧ ∀ p, (x.1 p).det = (pr p).det
  o : ℕ := 0

attribute [instance] LocalTestData.pos

namespace LocalTestData
variable {𝕊 P} (δ : LocalTestData 𝕊 P)

def pull : (𝕊.base.Place → ℝ) →ₗ[ℝ] P → ℝ := .funLeft ℝ ℝ δ.place ∘ₗ 𝕊.base.pull

theorem pull_convex ⦃u⦄ (c : IsConvex u) : IsConvex (δ.pull u) := δ.convex (𝕊.base.isPull.convex c)

theorem above : IsAbove (n := Graph.base G.n) (chainOf (Far.Wild.Base.chained 𝕊.T 𝕊.target.square.full)) (δ.pr · |>.det) (δ.pull ∘ₗ lowering 𝕊.target.square.full) :=
  funext δ.det ▸ isAbove_over _ δ.unit

theorem chains : Graph.IsChains (chainOf 𝕊.base) := 𝕊.base_chains

instance (priority := high) plains : HasPlainBands (δ.pr · |>.det) :=
  have k : Follows (𝕊.det δ.o) (δ.pr · |>.det) (.funLeft ℝ ℝ δ.place ∘ₗ 𝕊.cut δ.o : _ →ₗ[ℝ] _) := by rw [funext δ.det]; exact (𝕊.follows_cut δ.o).comp (follows_comp δ.place)
  pullbackPlainBands k (fun _ c => δ.convex (Main.Scene.isLean_cut c).descends.convex) (𝕊.basic_chains δ.o) (k.isAbove (by
    rintro _ ⟨f, rfl⟩
    exact δ.unit (𝕊.cut δ.o _) (Set.mem_of_eq_of_mem (funext fun p => by obtain e | e := 𝕊.cut_cases δ.o p <;> simp [e]) (𝕊.T.places.dets.unit f))))

def testRoofFunction : ℕ → ℝ → ℝ := (exists_roofs δ.σ δ.narrow.1 δ.narrow.2.1 δ.narrow.2.2).choose

theorem isRoof_and_tsupport_and_eq (k) : IsRoof (δ.testRoofFunction k) δ.σ ∧ (∀ t ∈ tsupport (δ.testRoofFunction k), |t - δ.σ| ≤ δ.v) ∧ ∀ t, |t - δ.σ| ≤ δ.w → δ.testRoofFunction k t = k + 2 :=
  (exists_roofs δ.σ δ.narrow.1 δ.narrow.2.1 δ.narrow.2.2).choose_spec k

variable {d : ℕ} [NeZero d]

def Suits (d : ℕ) [NeZero d] (k : ℕ) (Ψ : P → ℝ) (H : (Summit.convex P).Convex) : Prop := (Finer.fast (δ.pr · |>.det) ∈ Deg H ∧ Finer.slow (δ.pr · |>.det) ∈ Deg H) ∧
  ∃ n, ∀ {X : Summit.Model P d} {Y : X.Over} {y y' Φ B : Deg H} {l l' e : ℝ}, y.1 = Finer.fast (δ.pr · |>.det) ∧ y'.1 = Finer.slow (δ.pr · |>.det) →
    Slant X Φ.1 (l⁻¹ • y).1 (l'⁻¹ • y').1 e → IsConvex (Φ.1 - Ψ) → B.1 = δ.Z → ∀ u ≥ 0, ∀ᶠ t : ℕ in atTop, ∀ᶠ b : ℕ in 𝓟 (.Ici n), ∀ {D : Summit.Generic.Scale ℕ (Y.all.rich H)} {h N}, 0 < N →
      IsAmple (Y.all.rich H) h → D.IsOn (plane (l⁻¹ • y) (l'⁻¹ • y') u) B h (Φ + t • (l⁻¹ • y + l'⁻¹ • y')) b N → Nonempty (IsSuited D (δ.pr · |>.det) (δ.testRoofFunction k) δ.bad h l l')

theorem exists_suits (k) : ∃ Ψ, 𝕊.IsLean δ.o Ψ ∧ ∀ᶠ H in polars P, δ.Suits d k (Ψ ∘ δ.place) H := by
  obtain ⟨roof, near, -⟩ := δ.isRoof_and_tsupport_and_eq k
  obtain ⟨⟨L, dom, -⟩, C, le⟩ := And.intro (roof.isPlain (𝕊.basic_chains δ.o)).dom
    (roof.exists_le δ.family.dets δ.profile.1 δ.profile.2.1 δ.profile.2.2.1 fun t m => δ.profile.2.2.2 t (near t m))
  have plain := roof.isPlain δ.family.dets; have div := plain.dom.choose_spec.1.div
  refine ⟨_, Main.Scene.isLean_cut dom.convex, ?_⟩
  filter_upwards [FormsAsCovers.Summit.Fibres.polars_mem div, FormsAsCovers.Summit.Fibres.polars_mem (Tests.Space.mem_div (FormsAsCovers.Period.Plain.leg_convex δ.family.dets.fixed (unit_fast δ.family.dets) (Classical.arbitrary _)).2.2),
    FormsAsCovers.Summit.Fibres.polars_mem (Tests.Space.mem_div (convex_slow δ.family.dets (Classical.arbitrary _))), eventually_countable_forall.2 fun k : ℕ =>
      FormsAsCovers.Summit.Fibres.polars_mem (Tests.Space.sup_div (sub_mem div (Submodule.smul_mem _ (k : ℝ) δ.recipe.eff.1)) (zero_mem _))] with H band fast slow rest
  refine ⟨⟨fast, slow⟩, (power d + 1) * (⌈C⌉₊ + 1), fun {X Y y y' Φ B l l' e} poles slant big eq u u0 => ?_⟩
  have side {v} (c : IsConvex (L + v)) : IsConvex (Φ.1 + 𝕊.cut δ.o v ∘ δ.place) := by convert big.add (δ.convex (Main.Scene.isLean_cut c).descends.convex) using 2; simp; ring
  exact eventually_suited _ _ _ (band := ⟨_, band⟩) (k := ⌈C⌉₊) poles slant rfl ⟨plain.nonneg, eq ▸ δ.recipe.eff.2⟩ ⟨side dom.1, 
    (congrArg (IsConvex <| Φ.1 + · ∘ δ.place) (map_neg (𝕊.cut δ.o) (roofBand 2 (δ.testRoofFunction k) (𝕊.det δ.o)))).mp (side dom.2)⟩ (eq ▸ rest)
    (fun 𝔭 m p f q => (le p f.1).trans (mul_le_mul (Nat.le_ceil C) (eq ▸ δ.supportCondition 𝔭 m p f q) (Graph.band_nonneg _ δ.profile.2.2.1) (Nat.cast_nonneg _))) u0

end LocalTestData
end FormsAsCovers.Summit.Fibres.Finer.FibreRefinement

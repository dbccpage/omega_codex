import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.RelativeRows
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.LatticeQuotients.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Regrading
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Free.EvenSites
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.StabilityConditions.EvenSites

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Robustness.Whole
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit Filter Topology Bridge Far.Halves Tests.Filtration
open Grand.Variety (late)
open Transport (IsAmple)
open scoped Grand.Volume

abbrev Level := (ℕ × ℕ) × ℕ

def pairs : Ultrafilter (ℕ × ℕ) := late.bind fun i => late.map (i, ·)
def levels : Ultrafilter Level := pairs.bind fun i => late.map (i, ·)

theorem eventually_pairs {p : ℕ × ℕ → Prop} : (∀ᶠ q in pairs, p q) ↔ ∀ᶠ i in late, ∀ᶠ n in late, p (i, n) := .rfl
theorem eventually_levels {p : Level → Prop} : (∀ᶠ q in levels, p q) ↔ ∀ᶠ i in pairs, ∀ᶠ n in late, p (i, n) := .rfl

@[simp] theorem map_levels : levels.map Prod.fst = pairs := Ultrafilter.ext fun s => (eventually_levels (p := (·.1 ∈ s))).trans (by simp only [eventually_const]; rfl)

abbrev pairLevelIndexing : LevelIndexing (ℕ × ℕ) := ⟨Prod.fst, Prod.snd⟩

theorem runs : pairLevelIndexing.Runs (levels.map Prod.fst) := map_levels ▸ ⟨fun s m => (eventually_pairs (p := (·.1 ∈ s))).2 (by simpa only [eventually_const] using! m),
  fun j => eventually_pairs.2 (.of_forall fun i => Nat.hyperfilter_le_atTop (eventually_ge_atTop (j i)))⟩

variable {Ω : Lin} [World Ω] [Arith Ω] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {c : Blur.ModuleRanks.Setup Ω n} {P₀ P : Type} [Divisors P₀] [Divisors P] {d₀ d : ℕ}
  [NeZero d] {X₀ : Summit.Model P₀ d₀} {X : Summit.Model P d} {π : (P₀ → ℝ) →ₗ[ℝ] P → ℝ} (half : Half X₀ X π) (Q : ℕ → P₀ → ℝ) (H : (convex P).Convex)

variable (X) in
abbrev sectional : Sectional X (X.self.all.deg H) := 
  ⟨(Variety.ev.comp X.self.fn).comp X.self.all.value, (Deg H).subtype.toAddMonoidHom, fun m => ⟨_, Summit.Model.Over.toEven_mem (value_mem m), Summit.Model.Over.fn_toEven ..⟩⟩

def under (Z : P → ℝ) : Set (P → ℝ) := {E ∈ half.cone | ∃ n : ℕ, E ≤ n • Z}

structure IsBase (Z : P → ℝ) : Prop where
  out : ∃ s : Finset (P → ℝ), (∀ u ∈ s, half.Common u) ∧ span₀ id s = Z
  mem : Z ∈ half.cone
  slopes : ∃ D E, IsConvex D ∧ E ∈ half.cone ∧ majorant ≤ π D + E ∧ ∀ b ≥ (0 : ℝ), ∀ c ≥ (0 : ℝ), b • π half.B.Z + c • E ∈ under half Z
  polytope (D) : IsPolytope D → 0 ≤ D → half.polytope D ∈ under half Z
  big : Tendsto (fun n : ℕ => X.vol (X.first + (n : ℝ) • Z)) atTop atTop

structure Rays where
  Z : Deg H
  base : IsBase half Z
  (h ω : ℕ × ℕ → Deg H)
  ample (i) : IsAmple (X.self.all.rich H) (h i)
  big : X.IsBig H
  nef (i) : IsConvex (ω i).1
  le (i) : 0 ≤ (ω i).1 ∧ π (Q i.2) ≤ (ω i).1 ∧ (h i).1 ≤ (ω i).1
  below : ∀ a > (1 : ℝ), ∀ᶠ i in pairs, ∃ m, half.Below (ω i) (a • π (Q m))
  k : ℕ
  scale : Level → ℕ
  top (i) : Tendsto (scale ⟨i, ·⟩) late atTop

namespace Rays
variable {half Q H} (R : Rays half Q H)

abbrev row (b : ℕ) (q : Level) : Deg H := (b * R.scale q : ℝ) • R.Z

theorem row_nef (b q) : R.row b q ∈ (X.self.all.rich H).nef := Divisors.smul_mem (by positivity) (half.convex R.base.mem)

theorem isAmple (q : Level) : IsAmple (X.self.all.rich H) (R.h q.1 + R.row R.k q) := (R.ample _).add (R.row_nef ..)

theorem vol_pos {h : Deg H} (big : X.IsBig H) : IsAmple (X.self.all.rich H) h → 0 < X.vol h
  | am@⟨t, p, l⟩ => lt_of_lt_of_le (by rw [X.vol_smul H.2 p.le]; exact mul_pos (pow_pos p d) big.pos)
    ((Summit.Model.Effective.of_convex (X := X) l).vol_le (A := t • H.1) (B := h.1) (Divisors.smul_mem p.le H.2) am.nef)

set_option linter.defProp false in
def exists_regrade_reading (q : Level) := exists_regrade (g := R.ω q.1 + R.row R.k q) (R.isAmple q) (vol_pos R.big (R.isAmple q)) (add_le_add (R.le q.1).2.2 le_rfl)

variable (B : half.AveragingModelData c.M.X Q) (F : Level → Type) [∀ q, OpField (F q)] [∀ q, Algebra ℚ (F q)] (U : Set (X.self.all.Alg H)) (Z : Level → Set (RamanujanBound.Axes.Form (X.self.all.deg H)))

abbrev stage (q : Level) : Ranks.Stage d := ⟨⟨X.self.all.rich H, ⟨(F q)ᵐᵒᵖ⟩⟩, Transport.Frame.moves X.self H, _, R.isAmple q, ⟨U, Z q, ∅⟩⟩

abbrev scene (N : ℕ) (pos : 0 < N) (𝓑 : Finset ℕ) (mem : ∀ t ∈ Finset.Icc 1 N, t * R.k ∈ 𝓑) : letI := B.consts; Middle.Scene c X N :=
  letI := B.consts
  letI index (t : Finset.Icc 1 N) : 𝓑 := ⟨t * R.k, mem t t.2⟩
  have top : Tendsto Prod.fst (levels.map Prod.fst : Filter (ℕ × ℕ)) atTop := runs.term.mono_right Nat.hyperfilter_le_atTop
  { β := 𝓑
    L := R.stage F U Z
    T := .of levels fun q => .id (F q)ᵐᵒᵖ
    nested _ h := eventually_levels.2 (map_levels ▸ h)
    gauge _ := rfl
    S i := (B.nearlyExactPairing i.1).pairing
    k := UltraPower X.k tripleUltrafilter
    F i := B.lifted (B.weaves i.1)
    𝓔 := under half R.Z
    slopes := let ⟨_, _, a, b, l, m⟩ := R.base.slopes; Half.hasSlopes_of (fun i : ℕ × ℕ => B.weaves i.1) a b l m
    const _ := rfl
    free := B.isFree top runs R.base.polytope
    ρ _ := sectional X H
    ω q := R.ω q.1
    base b := R.row b
    le q := (R.le q.1).2.1
    smul _ _ := rfl
    bounded _ g := Summit.Model.exists_convex_ge (H := H) g
    𝒮 a b q := half.monomials (((b.1 - a.1) * R.scale q : ℝ) • R.Z.1)
    rows t := by
      obtain ⟨s, common, e⟩ := R.base.out
      obtain ⟨D, cv, l, k⟩ := B.rows top common (e ▸ R.base.mem) (e ▸ R.base.big) R.nef (R.le · |>.1) (map_levels ▸ R.below) t
      refine ⟨D, cv, ?_, fun a b => eventually_levels.2 (.of_forall fun i => ((R.top i).eventually (k a b i)).mono fun m k => ?_)⟩
      · exact l
      rw [e] at k; refine le_trans (le_of_eq (congrArg _ ?_)) k
      simp [degree]; module
    ψ q := (R.exists_regrade_reading q).choose
    regrades q _ _ _ m := ((R.exists_regrade_reading q).choose_spec.2.2 m).imp fun _ => .imp_right (congrArg (Variety.ev.comp X.self.fn))
    window := .image index .univ
    card := Finset.card_image_le.trans (by simp)
    index t := ⟨index ⟨max 1 (min t N), by grind⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    eq t m q := by
      rw [← Nat.cast_smul_eq_nsmul ℝ]
      refine ((R.exists_regrade_reading q).choose_spec.2.1 t t.cast_nonneg).trans ?_
      simp only [degree, index, row, show max 1 (min t N) = t by grind]; push_cast; module
    unit _ := rfl }

end Rays
end FormsAsCovers.Summit.Robustness.Whole

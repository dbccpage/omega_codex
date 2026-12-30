import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Faces.ThreeRows
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Faces.NearlyRegularInterior
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Terms.ImageRanks
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Terms.InteriorFaces

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Interior
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter
open FormsAsCovers.Summit.Products.Lat (grid Dir)
open FormsAsCovers.Summit.Fibres.Finer.FibreRefinement (DensityRay)
local notation "Cvx" => Grand.Limit.IsConvex
variable {P ι τ : Type} [Limit.Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex}

theorem kernel_one {V : Ends.Wide Y H} (K : ∀ a, Submodule Y.flat.Cᵐᵒᵖ (V.obj a)) : Term.kernel (1 : Sect Y H) K = K := funext fun a => by
  have key {b} (e : b = a) : (K b).comap (Ends.nearSectionMul V a b 1) = K a := by subst e; rw [Ends.wideMul_self_one]; rfl
  exact Eq.trans (congrArg (fun s => (K (a + 0)).comap (Ends.nearSectionMul V a (a + 0) s)) ((congrArg _ (map_one Y.steady)).trans (map_one _))) (key (add_zero a))

variable [NeZero d] {F : Products.Lat.Frame ι X H} {E : Products.Lat.Stage F} {𝒬 : Term.Query E} {I : Numbers} {π : Term.TestConstants d F.r₁} {D₁ D₂ : Deg H} {z₁ z₂ : ι → Deg H} {β : ι → ℕ}
  {x : 𝒬.Spot} (s : Sited I π D₁ D₂ z₁ z₂ β x)

structure View.HasCorner {n : ι} (V : View x.own n) (o z z' : Deg H) (α β : ℕ) (σ : ℝ) : Prop where
  isTrue : V.IsTrue
  multiple : Summit.Model.Over.IsMultiple σ (Products.GradedSubmodules.quot (x.own.N n)) V.M
  wide : Ends.IsWide (V := 𝒬.ready.all 𝒬.ν 𝒬.ν' n) ((𝒬.site x.r x.g).N n).1
  weight : 0 < σ ∧ σ * 𝒬.stage.unit n / ((α + 1) * (β + 1)) = V.w
  below : Cvx (o - V.T.deg 1).1 ∧ ∃ k : ℕ, V.o = k • V.T.deg 1 + o
  legs : Fibres.Finer.FibreRefinement.IsLeg X z.1 ∧ Fibres.Finer.FibreRefinement.IsLeg X z'.1
  steps : (β + 1) • z = F.deg (𝒬.L.up 1) n ∧ (α + 1) • z' = F.deg (Dir.slow.by 1) n
  unit : ∃ m φ, (X.val m · φ) = (o + α • z' - F.deg x.g n).1

structure Sited.QuotientReading where
  U : s.B.Use
  high : s.f.b ≤ U.b
  Z : 𝒬.stage.Sub
  {τ : Type}
  all : τ → Products.Lat.Point
  le : (𝒬.site x.r x.g).N ≤ Z
  eq (n : ι) : (Z n).1 = Term.kernel (V := 𝒬.ready.all 𝒬.ν 𝒬.ν' n) ((1 * cond U.e s.B.τ 1) n) ((𝒬.site x.r x.g).N n).1
  mem ⦃r l⦄ : r + l ≤ boxRowBound X I.N → Products.Generic.IsFamily 𝒬.L (x.g + U.after r l) (fun _ => Z) ∧ ∃ k, all k = U.after r l

namespace Sited
variable {lead : ℕ} (suit : I.Suit X lead)

abbrev onSpot (U : s.B.Use) (mesh : I.Divide 𝒬.q₂) (whole : U.e = false := by rfl) (high : s.f.b ≤ U.b := by exact le_rfl) : s.QuotientReading :=
  ⟨U, high, (𝒬.site x.r x.g).N, fun k : Finset.Iic 𝒬.q₂ × Finset.Iio 𝒬.q₂ => grid 𝒬.q₂ k.1 k.2 0, le_rfl, fun n => by rw [whole, Bool.cond_false, mul_one]; exact (kernel_one (V := 𝒬.ready.all 𝒬.ν 𝒬.ν' n) _).symm,
    s.mem_spot suit U mesh⟩

abbrev onSide (k : Fin (d + 1)) (mesh : 0 < 𝒬.M.q ∧ I.q₀ * (I.k * I.T) ∣ 𝒬.M.q ∧ π.q ∣ 𝒬.M.q) (fine : I.Divide 𝒬.M.q')
    (N : Term.Neutral (𝒬.site x.r (x.g + grid 𝒬.M.q' 0 (s.place.side.row k) 0)) 𝒬.M ((s.place.side.endo 𝒬.ready 𝒬.ν 𝒬.ν').pull (𝒬.site x.r x.g).N) x.m) : s.QuotientReading :=
  ⟨s.first suit k, le_self_add, _, fun a : Finset.Iic 𝒬.M.q => grid 𝒬.M.q' 0 (s.place.side.row k) 0 + Products.Steps.tick .one 𝒬.M.q a, s.place.side.le_pull 𝒬.ready 𝒬.ν 𝒬.ν' x.r 𝒬.s 𝒬.t,
    fun n => by rw [Bool.cond_true, one_mul, ← s.same.2.2.2.2]; rfl, s.mem_side suit k mesh fine N⟩

namespace QuotientReading
variable {s} (R : s.QuotientReading) (label : Products.Lat.Point) (drift : Summit.Strong.smalls F)

abbrev course := R.U.course (𝒬.site x.r x.g) R.Z R.all label drift ⟨x.given.1, x.given.2.1⟩ R.mem

variable {n : ι} {V : View x.own n} {o z z' : Deg H} {α β : ℕ} {σ : ℝ}

theorem corner (k : V.HasCorner o z z' α β σ) : (R.course label drift).Corner n o z z' α β :=
  ⟨k.legs, k.steps.1, k.steps.2, Products.Rough.convex_of (convex_plus k.below.1 (V.T.isConvex zero_le_one)) (by simp), by simpa using k.unit⟩

theorem rounds (k : V.HasCorner o z z' α β σ) {κ μ η Q} (tame : Products.Rough.IsTame (F.deg 1 n) κ (μ * 𝒬.stage.unit n) Q)
    (r : (𝒬.site x.r x.g).Rounds R.all (fun _ _ => R.Z) η n Q) : (R.course label drift).Rounds n κ μ η Q :=
  ⟨tame, r, by rw [R.eq]; exact (Term.exists_keptOff _ k.wide).imp fun _ => And.right⟩

variable (V o) in
def Labels {g 𝒱 θ c} (ω : DensityRay X 𝒱 g z z' θ c) (η y δ : ℝ) : Prop := ∀ ⦃c⦄, o + F.deg (s.B.corner s.f.b) n = c → ∀ J : Face c (V.odd.ker (1 * s.B.σ R.U.i n)) V.Z,
  V.Labels J ω (value n (R.U.rest s.f.b)) (max (Summit.Strong.rowCost d * (V.w * (η * x.m))) (boxConstCost X I.N * (cond R.U.i (I.μ₁ * x.m) (I.μ₂ * x.m) * V.w))) y δ

include suit in
set_option maxHeartbeats 800000 in
theorem eventually_labels : ∀ᶠ n in F.𝒰, ∀ {V : View x.own n} {o z z' α β σ g 𝒱 θ c η y δ} {ω : DensityRay X 𝒱 g z z' θ c}, V.HasCorner o z z' α β σ → value n (R.U.step + R.U.w) = g →
    (R.course label drift).Gives n ω σ V.w (η * x.m) (value n R.U.w) o (R.U.edge n) y δ → R.Labels V o ω η y δ := by
  refine (R.U.eventually_labels (S' := 𝒬.site x.r x.g) (label := label) (drift := drift) (given := ⟨x.given.1, x.given.2.1⟩) (mem := R.mem) x.given.1 suit.small).mono ?_
  rintro n labels V o z z' α β σ _ 𝒱 θ c η y δ ω k rfl gives _ rfl
  have cv := value_convex n (R.U.rest s.f.b); rw [R.U.value_rest R.high] at cv ⊢
  rw [← R.U.sect_eq]; intro J
  obtain ⟨g, sum⟩ := exists_add_of_le (show s.B.corner s.f.b ≤ point R.U.row from le_add_right (add_le_add (grid_mono zero_le R.high) le_add_self))
  have h := k.isTrue; have := h.taut.space
  obtain ⟨⟨J₀⟩, _, below⟩ := And.intro (J.nonempty h.pencils h.taut h.liftingCondition (Products.Rough.convex_of (convex_plus k.below.1 (F.convex_deg (s.B.corner s.f.b) n)) (by abel))
    (V.odd.isUniformUpTo_ker_and_rest h.taut ((1 * cond R.U.e s.B.τ 1) n) 1).1 (V.odd.fg_ker _)) k.below.2
  have : ∀ a, IsLat (((E.pow 𝒬.ν').pow 𝒬.ν).Y n).flat.C ((𝒬.ready.all 𝒬.ν 𝒬.ν' n).obj a) := (𝒬.stage.isTame.plain n).space
  refine labels V (h.interior _) (h.interior _) (h.rest ..) J₀ J (sites := .refl _) h.taut.1 (c := F.deg (s.B.corner s.f.b) n) (by rw [below, add_assoc]) cv
    (gives (Products.Rough.convex_of (convex_plus (F.convex_deg g n) ((tiny R.U.row).2.2 n).1) (by change F.deg (point R.U.row) n + (tiny R.U.row).1 n - _ = _; rw [sum, F.deg_add _ g]; abel))) fun {_ _} _ _ _ _ _ m => ?_
  rw [R.eq]; exact Term.face_copies _ k.multiple (𝒬.ready.taut_pow 𝒬.ν 𝒬.ν' n) (𝒬.ready.follows 𝒬.ν 𝒬.ν' x.r 𝒬.s 𝒬.t n).2 J₀ _ m

end QuotientReading
end Sited
end FormsAsCovers.Summit.Prime.Interior

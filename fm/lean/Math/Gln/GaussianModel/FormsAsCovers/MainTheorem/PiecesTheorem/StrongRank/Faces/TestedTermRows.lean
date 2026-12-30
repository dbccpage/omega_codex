import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Faces.ReadRow
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Labels.TermRoundings

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime
open Filter
open FormsAsCovers.Summit.Products.Lat (grid Dir)
open FormsAsCovers.Summit.Products.Rough (convex_of)
local notation "Cvx" => Grand.Limit.IsConvex
variable {P ι : Type} [Grand.Limit.Divisors P] {d : ℕ} [NeZero d] {X : Model P d} {H : (convex P).Convex} {F : Products.Lat.Frame ι X H} {E : Products.Lat.Stage F}

namespace Interior.Sited
variable {𝒬 : Term.Query E} {I : Numbers} {π : Term.TestConstants d F.r₁} {D₁ D₂ : Deg H} {z₁ z₂ : ι → Deg H} {β : ι → ℕ} {x : 𝒬.Spot} (s : Sited I π D₁ D₂ z₁ z₂ β x)

structure Lands (lead : ℕ) (U : s.B.Use) (c : rows F) : Prop where
  roomy ⦃M⦄ : boxRowCount X I.N < M → 4 * (M + lead) ≤ I.M → U.Roomy M
  out : ∃ r x y, s.B.Has U.i r x y ∧ x = U.a + boxRowCount X I.N * (U.x + U.u) ∧ y + s.f.b = U.b + boxRowCount X I.N * (U.y + U.v) ∧ r + flat (U.j • grid I.u₁ 1 0 0, 0) = c

variable {lead : ℕ} (suit : I.Suit X lead)

theorem has_steps (i) (k : ℕ) : s.B.Has i (k • s.f.layout.g) 0 (k * (s.f.y + s.f.y)) :=
  Box.Has.smul (x := 0) ⟨s.f.layout.second.1.1, by simpa only [zero_smul] using! s.f.layout.second.1.2⟩ k

theorem lands_second (c : Bool) : s.Lands lead (s.second suit c) (boxRowCount X I.N • s.f.layout.g + c.toNat • flat (grid (I.q₀ * (I.k * I.T)) (I.q₀ * (I.k * I.T)) 0 0, s.f.layout.top)) :=
  ⟨fun _ l k => ⟨zero_le, .inr ⟨rfl, by cases c <;> simp, rfl⟩, (s.rooms l k).1.2.2.2.2⟩, _, _, _,
    (s.has_steps false (boxRowCount X I.N)).add (((s.second suit c).has_flat (I.q₀ * (I.k * I.T)) 0 s.f.layout.top).smul c.toNat), by cases c <;> simp, by simp [add_comm],
    by rw [show (s.second suit c).j = 0 from rfl, zero_smul]; exact (congrArg _ (map_zero flat)).trans (add_zero _)⟩

theorem base_eq (r) : r + flat (grid (I.q₀ * (I.k * I.T)) (I.A * (I.k * I.T)) 0 0, s.f.layout.ξ) + flat (s.B.s • grid I.u₁ 1 0 0, 0) = r + s.f.layout.base := by
  rw [add_assoc, ← map_add, Prod.mk_add_mk, add_zero]

include suit in
theorem has_row (k : ℕ) : letI L := s.f.layout; s.B.Has true (lead • (I.k • L.v + L.e) + k • L.g + flat (grid (I.q₀ * (I.k * I.T)) (I.A * (I.k * I.T)) 0 0, L.ξ))
    (left X I lead + boxRowCount X I.N * (I.k * I.T + 1)) (k * (s.f.y + s.f.y)) := by
  have := (((s.first suit 0).has_stride.smul lead).add (s.has_steps true k)).add ((s.first suit 0).has_flat (I.A * (I.k * I.T)) 0 s.f.layout.ξ)
  rw [(s.steps_eq suit true 0).2.1] at this; rw [(s.rooms row_lt suit.large.1).2.1]; simpa only [add_zero, mul_zero, zero_add] using this

theorem lands_first (k : Fin (d + 1)) : letI L := s.f.layout; s.Lands lead (s.first suit k) (lead • (I.k • L.v + L.e) + (k + I.o) • L.g + L.base) :=
  ⟨fun _ l m => have a := (s.rooms l m).1; ⟨a.2.1, .inl ⟨a.2.2.1, rfl⟩, zero_le, (s.first suit k).room.2.2.2⟩, _, _, _, s.has_row suit _, rfl, by simp [add_comm], s.base_eq _⟩

theorem lands_double : letI L := s.f.layout; s.Lands lead (s.double suit) (lead • (I.k • L.v + L.e) + boxRowCount X I.N • L.g + L.base) :=
  ⟨fun _ l m => have a := (s.rooms l m).1; ⟨a.2.1, .inl ⟨a.2.2.1, rfl⟩, a.2.2.2.2⟩, _, _, _, s.has_row suit _, rfl, by simp [add_comm], s.base_eq _⟩

variable {s} in
theorem Lands.eventually_moves {R : s.QuotientReading} {c} (h : s.Lands lead R.U c) {k : ℕ} (large : 4 * (k + 2 * boxRowCount X I.N + I.N + 1 + lead) ≤ I.M) :
    ∀ᶠ n in F.𝒰, ∀ {V : View x.own n} {o o' z z' α β σ ρ} (J : Face o' (V.odd.ker (1 * s.B.σ R.U.i n)) V.Z), V.HasCorner o z z' α β σ → o + F.deg (s.B.corner s.f.b) n = o' →
      (middle d + 3) * (cond R.U.i (I.μ₁ * x.m) (I.μ₂ * x.m) * V.w) ≤ ρ →
      Moves J.inner k (value n (R.U.step + R.U.w)) (degree F n (point (R.U.rest s.f.b))) (value n (R.U.rest s.f.b)) (value n c) ρ := by
  obtain ⟨r, _, _, has, first, second, rfl⟩ := h.out
  refine (R.U.eventually_moves (h.roomy (by omega) large) R.high has first second).mono fun n moves V o o' z z' α β σ ρ J corner eq le => ?_
  obtain ⟨l, below⟩ := corner.below.2
  exact moves (l := l) J (corner.isTrue.interior _) (by rw [below, add_assoc, ← eq]; rfl) le

end Interior.Sited

namespace Term.Stand.TestedTerm
open QuaternionForms hiding len img
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Variety Powers Closed
variable {𝕃 : Lin} [World 𝕃] [Arith 𝕃] {n₀ : ℕ} [HasField n₀] [NeZero n₀] [IsPrincipalIdealRing (NumberField.RingOfIntegers (Fld n₀))] [FormsAsCovers.Graph.IsGauss (Fld n₀)] {Z : GaussianFoundations.Flow}
  {𝓦 : Integers.Cover (thetaCode 𝕃) Z} {Λ : LanglandsGroupTheory.Labels 𝓦 (Fld n₀)} {P₀ : Type} [FormsAsCovers.Graph.Meets 1 P₀] {W : Counted P₀} {A : W.Atlas} {pull : (P₀ → ℝ) → P → ℝ}
  {towerLevels : ℕ → LieCover Λ} {i₀ : Op (Far.Const 𝕃) →ₒ X.k} {κ₀} {S : Settled i₀ κ₀ E}
attribute [local instance] Settled.field
variable {𝒮 : Stand A pull towerLevels S} {place : ∀ x : 𝒮.𝒬.Spot, x.Place 𝒮.π} {w : Weight Λ} {rows shared : Set Site} {count : (rows ∪ shared).Countable} {apart : Disjoint rows shared}
  {x : Query.Task place} {r : ℕ} (t : 𝒮.TestedTerm w count apart x r)

theorem corner_eq {I D₁ D₂ z₁ z₂ β} (s : Interior.Sited I 𝒮.π D₁ D₂ z₁ z₂ β x.toSpot) (e : s.place = place x.toSpot) :
    Ends.corner F x.g t.n (t.Φ.baseComparison₃.legs true) + F.deg (s.B.corner s.f.b) t.n = Ends.corner F (x.job 𝒮.late).g t.n (t.Φ.baseComparison₃.legs true) := by
  rw [← s.corner.1, e]; exact add_eq_of_eq_sub (Job.Data.corner_eq (J := x.job 𝒮.late) ⟨rfl, by simp [grid, Dir.by]⟩ _).symm

set_option maxHeartbeats 1600000 in
theorem hasCorner {C e} (fits : t.Φ.Fits F w.zone count apart t.inf C t.n t.steps ((x.job 𝒮.late).β t.n) (x.job 𝒮.late).L.f) (eq : (x.job 𝒮.late).g = x.g + e ∧ e .slow = 0) (late)
    (j am) {u v} (legs : t.T.HasLegs u v) : Interior.View.HasCorner (x := x.toSpot) (t.T.view (s := 𝒮.𝒬.s) (t := 𝒮.𝒬.t) fits eq late x.r rfl j am)
      (Ends.corner F x.g t.n (t.Φ.baseComparison₃.legs true)) u v t.steps ((place x.toSpot).β t.n) t.T.V.w := by
  have high := corner_high (T := t.Φ.baseComparison₃) x.g fits.fast (by simpa only [Nat.cast_zero, Nat.cast_one] using (fits.same 0 1).2.1) late.1 late.2
  have : ∀ a, IsLat (S.stage.Y t.n).flat.C ((𝒮.𝒬.ready.all 𝒮.𝒬.ν 𝒮.𝒬.ν' t.n).obj a) := (𝒮.𝒬.stage.isTame.plain t.n).space
  refine ⟨⟨t.Φ.base.hasPencils t.Φ.U t.Φ.Λ t.Φ.dom, t.T.V.taut,
    ((Yoneda.isFed (((S.stage.pow 𝒮.𝒬.ν').pow 𝒮.𝒬.ν).isTame.regular t.n)).quot _).multiple t.T.V.multiple t.T.V.taut.1, ?_⟩, t.T.V.multiple,
    Ends.isWide F.big (𝒮.𝒬.ready.taut_pow 𝒮.𝒬.ν 𝒮.𝒬.ν' t.n) ((x.job 𝒮.late).follows t.n).2 t.T.V.cast, ⟨t.T.V.pos, eq_div_of_mul_eq x.pos.ne' ((mul_comm ..).trans t.T.weight)⟩,
    ⟨high, j, rfl⟩, legs.legs, ⟨legs.fast, legs.slow⟩, legs.exists_corner.imp fun _ => .imp fun _ k => k.trans (congrArg Subtype.val ?_)⟩
  · change Cvx (j • t.Φ.baseComparison₃.deg 1 + _ - _ : Deg H).1
    rw [add_sub_assoc]; exact Limit.Divisors.add_mem ((convex P).Convex.nsmul_mem (t.Φ.baseComparison₃.isConvex zero_le_one) j) high
  rw [← Job.Data.corner_eq (n := t.n) eq, show F.deg (x.job 𝒮.late).g t.n = F.deg x.g t.n + F.deg e t.n from (congrArg (F.deg · t.n) eq.1).trans (F.deg_add ..)]; abel

end Term.Stand.TestedTerm
end FormsAsCovers.Summit.Prime

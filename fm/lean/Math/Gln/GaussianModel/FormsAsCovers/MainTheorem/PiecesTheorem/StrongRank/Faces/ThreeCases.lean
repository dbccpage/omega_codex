import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Faces.TestedTermRows
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Faces.Twists

set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Prime.Interior.Sited
open FormsAsCovers.Summit.Products.Lat (grid Dir)
variable {P ι : Type} [Grand.Limit.Divisors P] {d : ℕ} [NeZero d] {X : Model P d} {H : (convex P).Convex} {F : Products.Lat.Frame ι X H} {E : Products.Lat.Stage F} {𝒬 : Term.Query E}
  {I : Numbers} {π : Term.TestConstants d F.r₁} {D₁ D₂ : Deg H} {z₁ z₂ : ι → Deg H} {β : ι → ℕ} {x : 𝒬.Spot} (s : Sited I π D₁ D₂ z₁ z₂ β x)

structure IsAdmissibleReading (R : s.QuotientReading) (k : Option (Fin 2)) (lead : ℕ) (label : Products.Lat.Point) (row : rows F) : Prop where
  reads : s.Reads R.U label
  lands : s.Lands lead R.U row
  factor : cond R.U.e (some 1) (cond R.U.i none (some 0)) = k
  padded : ∃ μ, R.U.ν = μ + s.f.ν
  exists_reading_decomposition : ∃ ν μ, R.U.κ = s.κ + (I.A + lead) • ν ∧ R.U.ν = ν + μ
  strict (n : ι) : ∃ δ > (0 : ℝ), δ • H.1 ≤ (value n (R.U.step + R.U.w)).1

variable {lead : ℕ} (suit : I.Suit X lead)
  (strict : ∀ n, letI L := s.f.layout; (∃ δ > (0 : ℝ), δ • H.1 ≤ (value n L.g).1) ∧ ∃ δ > (0 : ℝ), δ • H.1 ≤ (value n (I.k • L.v + L.e)).1)
include strict

theorem isAdmissibleReading_second (mesh c) : s.IsAdmissibleReading (s.onSpot suit (s.second suit c) mesh) (some 0) lead (cond c (Dir.one.by 1) 0)
    (boxRowCount X I.N • s.f.layout.g + c.toNat • flat (grid (I.q₀ * (I.k * I.T)) (I.q₀ * (I.k * I.T)) 0 0, s.f.layout.top)) :=
  ⟨s.reads_second suit c, s.lands_second suit c, rfl, ⟨0, (zero_add _).symm⟩, ⟨0, s.f.ν, by rw [smul_zero, add_zero], (zero_add _).symm⟩, (strict · |>.1)⟩

theorem isAdmissibleReading_first (k ticks fine N) : letI L := s.f.layout
    s.IsAdmissibleReading (s.onSide suit k ticks fine N) (some 1) lead (grid 𝒬.M.q' 0 (s.place.side.row k) 0 + s.column lead) (lead • (I.k • L.v + L.e) + (k + I.o) • L.g + L.base) :=
  ⟨s.reads_first suit k le_rfl, s.lands_first suit k, rfl, ⟨I.k • s.f.layout.ν, rfl⟩, ⟨I.k • s.f.layout.ν, s.f.ν, rfl, rfl⟩,
    fun n => by rw [(s.steps_eq suit true k).2.1]; exact (strict n).2⟩

theorem isAdmissibleReading_double (mesh) : letI L := s.f.layout; s.IsAdmissibleReading (s.onSpot suit (s.double suit) mesh) none lead (s.column lead) (lead • (I.k • L.v + L.e) + boxRowCount X I.N • L.g + L.base) := by
  refine ⟨s.reads_double suit le_rfl, s.lands_double suit, rfl, ⟨I.k • s.f.layout.ν + s.f.ν, rfl⟩, ⟨I.k • s.f.layout.ν, s.f.ν + s.f.ν, rfl, add_assoc (I.k • s.f.layout.ν) s.f.ν s.f.ν⟩, fun n => ?_⟩
  obtain ⟨⟨δ, p, x⟩, ε, q, y⟩ := strict n
  exact ⟨ε + δ, add_pos q p, by rw [(s.steps_eq suit true 0).2.2, add_smul, (value n).map_add _ s.f.layout.g, Submodule.coe_add]; exact add_le_add y x⟩

end FormsAsCovers.Summit.Prime.Interior.Sited

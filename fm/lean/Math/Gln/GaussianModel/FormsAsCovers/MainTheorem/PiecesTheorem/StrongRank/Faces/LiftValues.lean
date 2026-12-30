import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Faces.CaseHypotheses
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Faces.AbstractValues
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Faces.TestMultiples

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Main
open Filter Topology Choices GaussianFoundations.Laurent
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Powers Closed
open Grand.Limit (IsConvex majorant)
open FormsAsCovers.Summit.Prime.Interior (Sited)
open FormsAsCovers.Summit.Products.Lat (grid Dir)
variable {G : Given} (C : Choices G) [C.HasGrids]

theorem cutoff_sq {ρ τ : ℝ} (h : |ρ| ≤ 1 ∧ |ρ - 1| ≤ τ) : |ρ ^ 2| ≤ 1 ∧ |ρ ^ 2 - 1| ≤ 2 * τ :=
  ⟨by grw [abs_pow, h.1, one_pow], by grw [show ρ ^ 2 - 1 = (ρ + 1) * (ρ - 1) by ring, abs_mul, abs_add_le, h.1, h.2]; norm_num⟩

theorem cutoff_pow {x r ρ : ℝ} {n : ℕ} (two : n = 2) (e : x = r * ρ) : x ^ n = r ^ 2 * ρ ^ 2 := by rw [two, e, mul_pow]

set_option maxHeartbeats 3200000 in
theorem eventually_hasDensityValues (A : C.FilterPositions) (N₀ : ℕ) : ∀ᶠ N : ℕ in atTop, ∃ (M : ℕ) (E : ℝ), 0 < E ∧ ∀ a, ∀ w₀ ∈ Set.Ioc (0 : ℚ≥0) 1, ∀ K ≥ (0 : ℝ),
    ∃ B D : Option (Fin 2) → ℝ, (∀ k, 0 < B k ∧ 0 ≤ D k) ∧ ∀ (s : ℝ) (Q : Fin 2 → C.T.P → ℝ), (∀ i, ∃ U, Fibres.Polytope.Exceeds C.total (C.fast + ∑ j, ![C.slow] j) majorant U (Q i)) →
    ∀ {𝓛} (_ : A.FarTestFamily a 𝓛) {edge : Fin 2 → ℕ → C.T.P → ℝ}, (∀ i l, IsConvex (edge i l) ∧ 0 ≤ edge i l) → ∀ᶠ H in Fibres.polars C.Top,
    ∀ {F : C.Frame Q H} {𝔼 : Products.Lat.Stage F.frame} {𝒬 : Prime.Term.Query 𝔼} {π : Prime.Term.TestConstants C.dim F.frame.r₁} {place : ∀ x : 𝒬.Spot, x.Place π} {x : Prime.Term.Query.Task place}
      {I D₁ D₂ z₁ z₂ β} {Z : Sited I π D₁ D₂ z₁ z₂ β x.toSpot} {lead} {κ ε : ℝ} (μ : ℝ), F.IsReadable Z w₀ K edge lead → Z.place = place x.toSpot → I.N = N₀ → 4 * (M + lead) ≤ I.M → 0 < κ →
      0 < 𝒬.M.η → 0 < 𝒬.M.C * 𝒬.M.ε → 0 < ε → ∀ᶠ n in F.frame.𝒰,
      ∀ {L Ω : Lin} [World L] [GaussianFoundations.Sheaves L] [Places L] [Tensor Ω] [Complete Ω] [Products Ω] {ℛ} {𝕜 : SubField Ω} [Grand.Volume.Exact 𝕜] [Prime.Wild 𝕜] {ι}
        (hosts : Prime.ContainsCurveConstants (L := C.L) (L' := L) ℛ 𝕜 ι) (w : Prime.Weight C.Λ) {sites shared count apart}
        (cell : ((hosts.banded w.zone).ground (rows := sites) (shared := shared) count apart).Cell tripleUltrafilter) {view : Prime.Interior.View x.own n} {_ : Algebra ℚ (Op view.A.L)}
        {_ : ∀ (c : view.B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)} {Θ : Prime.Strong.Ray C.top.self H N} {c} {p q : ℕ} {ρ : C(w.zone.Space, ℝ)} {u v m r τ : ℝ} {V j},
        view.HasAdaptedRay (fun k t => Fibres.Finer.IsGroundTest C s a Θ.z t k) (C.powerCellTest s a H w (fun m => (hosts.banded w.zone).length (cell.slow m)) u v) Θ c (Z.B.corner Z.f.b) p q →
        (q + 1) * u = 𝒬.L.f * (legUnit * F.N' n) ∧ (p + 1) * v = legUnit * ⌈Real.exp (F.L n / 9)⌉₊ * F.N n → view.w = m / x.m → 0 < r →
        (∀ v, Fibres.cutoffAt G.n C.bandData.ρ s (GaussianFoundations.Flow.pos _ (w.graph v)) = r * ρ v) → (∀ v, |ρ v| ≤ 1 ∧ |ρ v - 1| ≤ τ) →
        (∀ z ∈ tsupport w.ψ, |GaussianFoundations.Flow.pos _ z| ≤ |A.y₁| + 1) → (C.tower.towerLevels.C j).Carries w.ψ → x.Rounds κ μ n V → Θ.W.1 = (C.bandData.B s ∘ C.place 0)⁺ →
        letI label (r : ℝ) (k p V) := r * m * (w.mean hosts (F.solution a ((𝒬.site x.r x.g).add p) k j n V ∘ (C.tower.towerLevels.C j).q) cell.slow / x.m)
        letI gap (r : ℝ) (k) (η τ : ℝ) := r * m * (w.gapAt hosts C.tower.towerLevels.C (D k * (1 + 4 * η) + 1) j cell.slow + 3 * ε + τ * (D k * (1 + 4 * η) + 1))
        Z.HasDensityValues view Θ c (C.IsTwisted s a Θ.z (F.N n)) lead E 𝒬.M.η (𝒬.M.C * 𝒬.M.ε) m (r * B (some 1)) (r * B (some 0)) (r ^ 2 * B none)
          (fun k => label r (some 1) (grid 𝒬.M.q' 0 (Z.place.side.row k) 0 + Z.column lead) ((x.neutral k).Q n)) (fun i => label r (some 0) (cond i (Dir.one.by 1) 0) V)
          (label (r ^ 2) none (Z.column lead) V) (gap r (some 1) (𝒬.M.C * 𝒬.M.ε) τ) (gap r (some 0) 𝒬.M.η τ) (gap (r ^ 2) none 𝒬.M.η (2 * τ)) := by
  refine (eventually_worths C A N₀).mono fun N => .imp fun M => .imp fun E => .imp_right fun all a w₀ mem K K0 => ?_
  choose B B0 D D0 all using fun k => all a k w₀ mem K K0
  refine ⟨B, D, fun k => ⟨B0 k, D0 k⟩, fun s Q exceeds 𝓛 Φ edge edges => (all (some 1) s Q (fun i _ => exceeds i) Φ.first edges).mp
    ((all (some 0) s Q (fun i _ => exceeds i) Φ.second edges).mp ((all none s Q (fun i _ => exceeds i) Φ.both edges).mono ?_))⟩
  clear all
  intro H double second first F 𝔼 𝒬 π place x I D₁ D₂ z₁ z₂ β Z lead κ ε μ read placed same room κ0 η0 e0 ε0
  obtain ⟨neutral, eqs⟩ := Z.exists_neutral placed x.neutral
  refine (eventually_all.2 fun k => (first (neutral k).μ (read.isRead (Z.isAdmissibleReading_first read.suit read.strict k read.ticks read.fine (neutral k)))
    same room (neutral k).pos e0 ε0).and (neutral k).rounds).mp
    ((eventually_all.2 fun i => second μ (read.isRead (Z.isAdmissibleReading_second read.suit read.strict read.mesh i)) same room κ0 η0 ε0).mp
    ((double μ (read.isRead (Z.isAdmissibleReading_double read.suit read.strict read.mesh)) same room κ0 η0 ε0).mono ?_))
  clear first second double
  intro n double second first L Ω _ _ _ _ _ _ ℛ 𝕜 _ _ ι hosts w sites shared count apart cell view _ _ Θ c p q ρ u v m r τ V j aimed steps weight r0 cutoff near slab on rounds supportCondition
  refine Sited.worths (mesh := read.mesh) (fine := read.fine) (ticks := read.ticks) (neutral := neutral) (g₁ := (Fibres.Finer.IsGroundTest C s a Θ.z · (some 1)))
    (k₁ := F.N n ^ (C.factorParameters a (some 1)).lines.length) read.suit
    (fun i => second i hosts w cell aimed steps weight r0 (fun v => (pow_one _).trans (cutoff v)) near slab on rounds.1 rounds.2) (fun k => ?_)
    (double hosts w cell (ρ := ρ ^ (2 : ℕ)) aimed steps weight (pow_pos r0 2) (fun v => cutoff_pow (by rfl) (cutoff v)) (cutoff_sq <| near ·) slab on rounds.1 rounds.2)
    ((posPart_nonneg _).trans supportCondition.ge) (fun _ _ h => h.exists_isGroundTest_isTurned supportCondition) (fun _ _ h => h.exists_isGroundTest_isTurned supportCondition) fun _ _ h => h.exists_isGroundTest_isTurned supportCondition
  beta_reduce; rw [← eqs k]
  exact (first k).1 hosts w cell aimed steps weight r0 (fun v => (pow_one _).trans (cutoff v)) near slab on (first k).2.1 (Prime.Interior.rounds_add (S := 𝒬.site x.r x.g) (first k).2.2)

end FormsAsCovers.Summit.Main

import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Faces.PowerCellTest
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Faces.LiftLabels
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Labels.TestEquality

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Main
open Filter Topology Choices GaussianFoundations.Laurent
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Powers Closed
open Grand.Limit (IsConvex majorant)
open FormsAsCovers.Summit.Fibres (polars)
open FormsAsCovers.Summit.Prime.Interior (Sited View IsConvexUpToNegligible value)
open FormsAsCovers.Summit.Products.Lat (grid)
variable {G : Given} {C : Choices G}

structure Choices.Frame.IsRead {Q H} (F : C.Frame Q H) {E : Products.Lat.Stage F.frame} {𝒬 : Prime.Term.Query E} {I π D₁ D₂ z₁ z₂ β} {x : 𝒬.Spot} {s : Sited I π D₁ D₂ z₁ z₂ β x} (R : s.QuotientReading)
    (k : Option (Fin 2)) (t : ℚ≥0) (K : ℝ) (edge : Fin 2 → ℕ → C.T.P → ℝ) (lead : ℕ) (label : Products.Lat.Point) (drift : Strong.smalls F.frame) (row : Prime.Interior.rows F.frame) : Prop where
  suit : I.Suit C.top lead
  fine : I.Divide 𝒬.M.q'
  reads : s.Reads R.U label
  lands : s.Lands lead R.U row
  factor : cond R.U.e (some 1) (cond R.U.i none (some 0)) = k
  width : t ≤ (2 * I.q₀ : ℚ≥0)⁻¹
  large : (2 * I.M + I.A + 1 + 2 * Prime.Interior.boxRowCount C.top I.N : ℕ) ≤ K
  sides : ∃ b : Deg H, b.1 = C.poles ∧ (∀ n, (∃ l, (z₁ n).1 = edge 1 l ∘ C.place 1) ∧ IsConvexUpToNegligible F.frame b (grid I.u₁ 1 0 0) (z₁ n) n) ∧
    ∀ n, (∃ l, (z₂ n).1 = edge 0 l ∘ C.place 0) ∧ IsConvexUpToNegligible F.frame b (grid I.u₂ 0 1 0) (z₂ n) n
  dom (n : F.ι) : Transport.Dom (C.top.self.all.rich H) (K • R.U.ν.1 n) (drift.1 n - (Prime.Interior.tiny R.U.row).1 n)
  round : ∃ γ : ℕ → ℝ, (∀ L, 0 < γ L) ∧ ∀ᶠ n in F.frame.𝒰, IsConvex (R.U.ν.1 n - γ (F.L n) • Tests.Space.polar H).1
  strict (n : F.ι) : ∃ δ > (0 : ℝ), δ • H.1 ≤ (value n (R.U.step + R.U.w)).1

variable [C.HasGrids]

variable (C) in
set_option maxHeartbeats 3200000 in
theorem eventually_worths (A : C.FilterPositions) (N₀ : ℕ) : ∀ᶠ N : ℕ in atTop, ∃ (M : ℕ) (E : ℝ), 0 < E ∧ ∀ (a) (k : Option (Fin 2)), ∀ w₀ ∈ Set.Ioc (0 : ℚ≥0) 1, ∀ K ≥ (0 : ℝ),
    ∃ B > (0 : ℝ), ∃ D ≥ (0 : ℝ), ∀ (s : ℝ) (Q : Fin 2 → C.T.P → ℝ), (∀ i, k.getD i = i → ∃ U, Fibres.Polytope.Exceeds C.total (C.fast + ∑ j, ![C.slow] j) majorant U (Q i)) →
    ∀ {𝓛} (_ : Fibres.Flight C.dim C.N G.φ C.recurrence (FilterPositions.towerLevels C (k.getD 0)) (C.factorParameters a k) (|A.y₁| + 1) 𝓛) {edge : Fin 2 → ℕ → C.T.P → ℝ},
    (∀ i l, IsConvex (edge i l) ∧ 0 ≤ edge i l) → ∀ᶠ H in polars C.Top, ∀ {F : C.Frame Q H} {𝔼 : Products.Lat.Stage F.frame} {𝒬 : Prime.Term.Query 𝔼} {x : 𝒬.Spot} {I π D₁ D₂ z₁ z₂ β}
      {Z : Sited I π D₁ D₂ z₁ z₂ β x} {R : Z.QuotientReading} {lead label row} {κ η ε : ℝ} (μ : ℝ), F.IsRead R k w₀ K edge lead label (Z.drift R.U) row → I.N = N₀ → 4 * (M + lead) ≤ I.M →
      0 < κ → 0 < η → 0 < ε → ∀ᶠ n in F.frame.𝒰,
      ∀ {L Ω : Lin} [World L] [GaussianFoundations.Sheaves L] [Places L] [Tensor Ω] [Complete Ω] [Products Ω] {ℛ} {𝕜 : SubField Ω} [Grand.Volume.Exact 𝕜] [Prime.Wild 𝕜] {ι}
        (hosts : Prime.ContainsCurveConstants (L := C.L) (L' := L) ℛ 𝕜 ι) (w : Prime.Weight C.Λ) {sites shared count apart}
        (cell : ((hosts.banded w.zone).ground (rows := sites) (shared := shared) count apart).Cell tripleUltrafilter) {view : Prime.Interior.View x.own n} {_ : Algebra ℚ (Op view.A.L)}
        {_ : ∀ (c : view.B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)} {Θ : Prime.Strong.Ray C.top.self H N} {c} {p q : ℕ} {ρ : C(w.zone.Space, ℝ)} {u v m r τ : ℝ} {V j},
        view.HasAdaptedRay (fun k t => Fibres.Finer.IsGroundTest C s a Θ.z t k) (C.powerCellTest s a H w (fun m => (hosts.banded w.zone).length (cell.slow m)) u v) Θ c (Z.B.corner Z.f.b) p q →
        (q + 1) * u = 𝒬.L.f * (legUnit * F.N' n) ∧ (p + 1) * v = legUnit * ⌈Real.exp (F.L n / 9)⌉₊ * F.N n → view.w = m / x.m → 0 < r →
        (∀ v, Fibres.cutoffAt G.n C.bandData.ρ s (GaussianFoundations.Flow.pos _ (w.graph v)) ^ (Fibres.Finer.factorConditions C s a k).factors.length = r * ρ v) → (∀ v, |ρ v| ≤ 1 ∧ |ρ v - 1| ≤ τ) →
        (∀ z ∈ tsupport w.ψ, |GaussianFoundations.Flow.pos _ z| ≤ |A.y₁| + 1) → (C.tower.towerLevels.C j).Carries w.ψ → Products.Rough.IsTame (F.frame.deg 1 n) κ (μ * 𝒬.stage.unit n) V →
        (𝒬.site x.r x.g).Rounds R.all (fun _ _ => R.Z) (η * x.m) n V →
        R.HasTestValue view Θ c (Fibres.Finer.IsGroundTest C s a Θ.z · k) (F.N n ^ (C.factorParameters a k).lines.length) label row E η m (r * B)
          (r * m * (w.mean hosts (F.solution a ((𝒬.site x.r x.g).add label) k j n V ∘ (C.tower.towerLevels.C j).q) cell.slow / x.m))
          (r * m * (w.gapAt hosts C.tower.towerLevels.C (D * (1 + 4 * η) + 1) j cell.slow + 3 * ε + τ * (D * (1 + 4 * η) + 1))) := by
  refine (Prime.Interior.eventually_face_value C.top N₀).mono ?_
  rintro N ⟨M, E, E0, worth⟩
  refine ⟨M, E, E0, fun a k w₀ mem K K0 => (C.exists_lift_label_readings a k A mem.1 mem.2 K0).imp fun B => .imp_right (.imp fun D => .imp_right ?_)⟩
  intro readings s Q exceeds 𝓛 flight edge edges
  refine (readings Q exceeds flight edges).mono ?_
  intro H readings F 𝔼 𝒬 x I π D₁ D₂ z₁ z₂ β Z R lead label row κ η ε μ read same room κ0 η0 ε0
  obtain ⟨⟨b, poles, first, second⟩, γ, γ0, round⟩ := And.intro read.sides read.round
  refine (readings F R (Z.drift R.U) μ read.suit read.fine read.reads read.factor read.width read.large poles first second read.dom γ0 round κ0 η0 ε0).mp
    ((worth R same room read.lands).mono ?_)
  intro n worth readings L Ω _ _ _ _ _ _ ℛ 𝕜 _ _ ι hosts w sites shared count apart cell view _ _ Θ c p q ρ u v m r τ V j aimed steps weight r0 cutoff near slab on tame rounds t l e ground l0
    norm tolerance
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, aim, rfl, corner, sum, ⟨_, lent⟩, onto, poles⟩ := aimed
  have N0 : 0 < F.N n ^ (C.factorParameters a k).lines.length := pow_pos (F.pos n).1 _
  obtain ⟨ω, dyadic, labels⟩ := readings hosts w cell corner rfl rfl (div_pos r0 l0) slab near fun _ _ => rfl
  replace lent := lent ground (R.U.isAmple n) (read.strict n) (R.U.vol_pos n) (div_pos l0 N0) (fun b h cv _ _ _ _ _ has => Prime.Interior.abs_le_div N0 (norm b h cv has)) fun i j χ =>
    F.meanTest_eq (𝒬.site x.r x.g) steps.1 steps.2 a k (ψ := (Fibres.cutoffAt G.n C.bandData.ρ s · ^ (Fibres.Finer.factorConditions C s a k).factors.length)) (c := r / l)
      (l := l / F.N n ^ (C.factorParameters a k).lines.length) cutoff (by rw [inv_div, div_mul_comm]) ((hosts.banded w.zone).length (cell.slow i)) j ((R.course label (Z.drift R.U)).twist n) χ
  have mass : x.m * view.w = m := by rw [weight, mul_div_cancel₀ _ x.pos.ne']
  exact (worth (aim := aim) corner sum lent (labels tame rounds on) dyadic onto poles N0.le η0 (by rw [mass]; exact tolerance)).rescale N0.ne' l0.ne' mass

end FormsAsCovers.Summit.Main

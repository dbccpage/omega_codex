import Gln.GaussianModel.FormsAsCovers.MainTheorem.MainTheorem.FarTestBounds
import Gln.GaussianModel.FormsAsCovers.MainTheorem.MainTheorem.PieceTests
import Gln.GaussianModel.FormsAsCovers.MainTheorem.MainTheorem.TermEstimates
import Gln.GaussianModel.FormsAsCovers.MainTheorem.MainTheorem.PlacesAndLift
import Gln.GaussianModel.FormsAsCovers.MainTheorem.MainTheorem.FlowFixedPoints
import Gln.GaussianModel.FormsAsCovers.MainTheorem.MainTheorem.Cutoff

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Main
open Grand Grand.Limit FormsAsCovers.Graph FormsAsCovers.Close Filter Topology Fibres Choices
open GaussianFoundations (Lin)
open GaussianFoundations.Laurent.UltraPower (diag)
open Prime.Term (TestConstants Densities Stand Query groundConsts)

variable (G : Given)

set_option maxHeartbeats 1600000 in
theorem exists_assembled_tests : ∃ Θ : Choices G → Robustness.Polytopes.Thetas G.n, (∀ C A, Θ { C with atlases := A } = Θ C) ∧ ∀ᶠ C : Choices G in choices G, letI Θ := Θ C
    ∀ [C.HasGrids], C.IsTied → C.total.NearlyContainsPolytopes → ∀ A : C.FilterPositions, ∀ᶠ r : ℝ in atTop, ∀ β > 0, ∀ drift, ∀ᶠ j in atTop, ∃ n₁ R₁, IsPolytope R₁ ∧ R₁ ∘ C.total.val n₁ ∈ Set.Icc 0 majorant ∧
    ∀ (first : ∀ a, A.First a) (r₁ : ℕ), ∃ᶠ q in atTop, ∃ π : TestConstants C.dim r₁, π.drift = drift ∧ 24 * π.rows * π.α ≤ β * π.k * π.lift ∧ π.q ∣ q ∧
      ∀ K ≥ 1, ∀ᶠ cost in atTop, ∀ᶠ η in 𝓝[>] 0, ∃ letters, ∀ᶠ ε in 𝓝[>] 0, ∀ size, ∀ᶠ j₂ in atTop, ∃ n R, IsPolytope R ∧ R ∘ C.total.val n ∈ Set.Icc 0 majorant ∧
      ∀ a 𝓛 (Φ : A.FarTestFamily a 𝓛), Φ.first = first a → ∃ p, ∀ᶠ H in polars C.Top, (∃ δ > (0 : ℝ), δ • majorant ≤ H.1) →
      ∀ F : C.Frame ![C.polytope Θ r j₂ + R ∘ C.total.val n, C.polytope Θ r j + R₁ ∘ C.total.val n₁] H, F.Has p → ∀ e : F.frame.r₁ = r₁, F.frame.IsFull →
        ∃ᶠ q₂ in atTop, ∃ q' > 0, ∀ᶠ η' in 𝓝[>] 0, F.IsServed a (e ▸ π) size letters q q₂ q' (|A.y₁| + 1) K ε η' cost η := by
  obtain ⟨Θ, early, decides⟩ := decides G
  refine ⟨Θ, early, ?_⟩
  filter_upwards [decides, lifted G, eventually_shared (G := G) (p := fun C A => ∀ B : Prime.Term.Footing C.toScene A C.surface.F, B.AbsorbsExponent)
    fun C _ _ => (Prime.Term.Footing.eventually_stocked C).mono fun _ h _ => h] with C decides lifted shared _ risen inscribes A
  obtain ⟨𝔸, stocked, ⟨g, inclusion⟩, ⟨S⟩⟩ := shared risen
  obtain ⟨e, e0, least, l0, cutoff⟩ := C.exists_cutoff S.radius.1
  obtain ⟨T, cover⟩ := exists_positions e0 (|A.y₁| + 1)
  replace cover (u) (mem : u ∈ Set.Icc (-(|A.y₁| + 1)) (|A.y₁| + 1)) : ∃ s ∈ T, |u - s| < S.w ∧ least ≤ cutoffAt G.n C.bandData.ρ s u :=
    (cover u).imp fun s => .imp_right fun ⟨_, near, le⟩ => cutoff s u (le u ⟨mem_of_mem_nhds near, mem⟩)
  obtain ⟨δ, ⟨m, m0, h, range, lifted⟩, decides, tied⟩ := ((lifted (Θ C) risen inscribes g S A T least l0).and_eventually
    ((eventually_all.2 fun p : T × (Fin 2 → signs) => decides risen inscribes g inclusion S (stocked _) p.1 p.2).and (eventually_all.2 (C.tied g S A)))).exists
  obtain ⟨U, -, r₀, pos, exceeds⟩ := Fibres.Polytope.true_exceeds C.T C.atlases.one (Θ C)
  filter_upwards [lifted, eventually_all.2 (decides · m m0 h range), eventually_ge_atTop r₀] with r lifted decides large β β0 drift
  obtain ⟨k, ⟨α, α0, lifted⟩, decides, tied⟩ := ((lifted β β0 drift).and ((eventually_all.2 (decides · least l0)).and (eventually_all.2 (tied · m m0 h range)))).exists
  filter_upwards [lifted, eventually_all.2 (decides · α α0), exceeds] with j lifted decides exceeds
  have : Nonempty C.Offer := ⟨⟨0, .zero, 0⟩⟩
  choose! offer decides using fun s a (m : s ∈ T) => decides (⟨s, m⟩, a)
  obtain ⟨wish, n₁, R₁, poly, mem, lifted⟩ := lifted offer
  replace exceeds : Polytope.Exceeds C.total (C.fast + ∑ j, ![C.slow] j) majorant U (C.polytope (Θ C) r j + R₁ ∘ C.total.val n₁) :=
    exceeds_add (exceeds_larger exceeds.1 ((one_le_div pos).2 large) (by rw [smul_smul, div_mul_cancel₀ _ pos.ne'])) (C.total.isConvex poly)
  refine ⟨n₁, R₁, poly, mem, fun first r₁ => ((lifted first r₁).and_eventually (eventually_gt_atTop C.dim)).mono ?_⟩
  rintro q ⟨⟨π, eq, drift, small, mesh, lifted⟩, room⟩
  refine ⟨π, drift, small, mesh, fun K one => ?_⟩
  filter_upwards [lifted K one, eventually_all.2 fun p : T × _ => decides p.1 p.2 p.1.2 wish n₁ R₁ poly mem π eq K one, eventually_ge_atTop 0,
    eventually_ge_atTop (Prime.Term.quotientValueConstCost C.dim)] with cost lifted decides c0 c1
  filter_upwards [eventually_all.2 decides, eventually_mem_nhdsWithin] with η decides η0
  refine (eventually_all.2 decides).exists.imp fun letters decides => ?_
  filter_upwards [lifted η η0 letters, eventually_all.2 decides, π.eventually_reads K c0 c1] with ε lifted decides reads size
  filter_upwards [lifted size, eventually_all.2 (decides · size)] with j₂ lifted decides
  obtain ⟨n, R, poly, mem, lifted⟩ := lifted
  refine ⟨n, R, poly, mem, fun a 𝓛 Φ e => (lifted a 𝓛 Φ e).imp fun p lifted => ?_⟩
  filter_upwards [lifted, eventually_all.2 fun s : T => decides (s, a) n R poly mem,
    tied a q room ![C.polytope (Θ C) r j₂ + R ∘ C.total.val n, C.polytope (Θ C) r j + R₁ ∘ C.total.val n₁] ⟨U, exceeds⟩ Φ] with H lifted decides tied large F has e full
  subst e
  refine (lifted large F has rfl full).mono fun q₂ => .imp fun q' => .imp_right (Eventually.mono · fun η' lifted => ?_)
  obtain ⟨κ, lifted, decides⟩ := (lifted.and (eventually_all.2 (decides · large F rfl full))).exists
  refine ⟨𝔸, ground g, κ, ?_⟩
  intro _ 𝕊 i home 𝒬 θ γ late same margins k₀ _ emb all
  let 𝔅 : AssembledFrameData F g κ a π size letters (|A.y₁| + 1) K ε cost η := ⟨𝕊, home, 𝒬, θ, γ, late, same, ⟨margins.2.1, margins.2.2.1⟩, k₀, emb, all⟩
  obtain ⟨P, terms, lifts⟩ := lifted 𝔅 ⟨margins.1, margins.2.2.2⟩
  replace tied := tied P full ⟨margins.1, eq.2⟩ reads
  replace decides (s) (m : s ∈ T) := decides ⟨s, m⟩ 𝔅 P (terms s)
  have serves := P.serves S risen fun u mem => (cover u mem).imp fun s k =>
    ⟨k.2.1, tied s u (l0.trans_le k.2.2), lifts s k.1 u k.2.1 k.2.2, fun c le => decides s k.1 c (k.2.2.trans le)⟩
  exact ⟨P.place, serves⟩

end FormsAsCovers.Summit.Main

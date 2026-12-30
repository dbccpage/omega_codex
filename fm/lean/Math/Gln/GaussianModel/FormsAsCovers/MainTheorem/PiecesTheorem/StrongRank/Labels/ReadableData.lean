import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Faces.CaseHypotheses
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.LiftData.StepsAndTwists
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Frame.PolytopeVolumeRatio
import Gln.GaussianModel.FormsAsCovers.MainTheorem.MainTheorem.LiftWeight

set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Main.Choices
open Filter Topology
open FormsAsCovers.Summit.Prime.Interior
open FormsAsCovers.Summit.Products.Lat (grid)
variable {G : Given} {C : Choices G} {Q : Fin 2 → C.T.P → ℝ} {H : (Summit.convex C.Top).Convex} {F : C.Frame Q H} {E : Products.Lat.Stage F.frame} {𝒬 : Prime.Term.Query E}
  {I : Prime.Interior.Numbers} {π : Prime.Term.TestConstants C.dim F.frame.r₁} {β : F.ι → ℕ} {x : 𝒬.Spot} {lead : ℕ}

variable (C) in
theorem eventually_suit (N o lead : ℕ) : ∀ᶠ M : ℕ in atTop, ∀ᶠ θ₁ : ℝ in 𝓝[>] 0, ∀ᶠ θ₂ : ℝ in 𝓝[>] 0, ∀ {k A q₀ T u₁ u₂ μ₁ μ₂},
    (Prime.Interior.Numbers.mk N k A M o q₀ T u₁ u₂ μ₁ μ₂ θ₁ θ₂).Suit C.top lead := by
  filter_upwards [eventually_ge_atTop (4 * (boxRowBound C.top N + lead)), eventually_gt_atTop (C.dim + o)] with M room large
  filter_upwards [Ioc_mem_nhdsGT one_half_pos, nhdsWithin_le_nhds ((tendsto_id.const_mul (Fibres.Finer.FibreRefinement.faceCount C.top : ℝ)).eventually_le_const ((mul_zero _).trans_lt one_pos))]
    with θ₁ first spare
  filter_upwards [Ioc_mem_nhdsGT first.1] with θ₂ second
  intros; exact ⟨⟨room, large⟩, ⟨second.1, second.2, first.2⟩, spare⟩

variable (F) in
include F in
theorem Frame.poles_mem (n : F.ι) : C.poles ∈ Deg H := by
  obtain ⟨_, _, -⟩ := F.pos n
  rw [show C.poles = C.fast ∘ C.place 0 + C.slow ∘ C.place 0 from congrArg (· ∘ C.place 0) C.poles_add]
  exact (Deg H).add_mem ((Submodule.smul_mem_iff _ (by positivity)).1 (F.fast n ▸ (F.frame.fast.deg n).2)) ((Submodule.smul_mem_iff _ (by positivity)).1 (F.slow n ▸ (F.frame.slow.deg n).2))

theorem Frame.isReadable [C.HasGrids] {D₁ D₂} {P₁ : C.ExtraPolytope D₁} {P₂ : C.ExtraPolytope D₂} (O₁ : P₁.FactorPolytopeData F 1 (grid I.u₁ 1 0 0)) (O₂ : P₂.FactorPolytopeData F 0 (grid I.u₂ 0 1 0)) (Z : Sited I π O₁.D O₂.D O₁.z O₂.z β x)
    (suit : I.Suit C.top lead) (mesh : 0 < 𝒬.q₂ ∧ I.q₀ * (I.k * I.T) * I.u₁ * I.u₂ ∣ 𝒬.q₂ ∧ 𝒬.q₂ ∣ 𝒬.M.q') (ticks : 0 < 𝒬.M.q ∧ I.q₀ * (I.k * I.T) ∣ 𝒬.M.q ∧ π.q ∣ 𝒬.M.q)
    (padded : F.IsPadded Z.f.ν) (strict : ∀ n i, ∃ δ > (0 : ℝ), δ • Grand.Limit.majorant ≤ (Z.stride n i).1) :
    F.IsReadable Z (2 * I.q₀ : ℚ≥0)⁻¹ (2 * I.M + I.A + 1 + 2 * boxRowCount C.top I.N : ℕ) ![P₂.edge, P₁.edge] lead := by
  have divide {q} (pos : 0 < q) (k : I.q₀ * (I.k * I.T) * I.u₁ * I.u₂ ∣ q) : I.Divide q :=
    ⟨pos, dvd_of_mul_right_dvd (dvd_of_mul_right_dvd k), dvd_of_mul_left_dvd (dvd_of_mul_right_dvd k), dvd_of_mul_left_dvd k⟩
  have above {a : C.Top → ℝ} : (∃ δ > (0 : ℝ), δ • Grand.Limit.majorant ≤ a) → ∃ δ > (0 : ℝ), δ • H.1 ≤ a := by
    rintro ⟨δ, pos, le⟩
    obtain ⟨c, c0, bound⟩ := Near.exists_majorant (A := H.1) H.2
    obtain rfl | c0 := c0.eq_or_lt
    · exact ⟨1, one_pos, fun p => le_trans (by simpa using (le_abs_self _).trans (bound p) |>.trans (by simpa using mul_nonneg pos.le (Grand.Limit.majorant_pos p).le)) (le p)⟩
    exact ⟨δ / c, by positivity, fun p => le_trans (le_of_le_of_eq (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (bound p)) (by positivity))
      (by simp only [Pi.smul_apply, smul_eq_mul]; field_simp)) (le p)⟩
  exact ⟨suit, divide mesh.1 mesh.2.1, divide Z.place.b.pos (mesh.2.1.trans mesh.2.2), ticks, le_rfl, le_rfl, ⟨⟨_, F.poles_mem (nonempty_of_neBot F.frame.𝒰.1).some⟩, rfl,
    fun n => have k := O₁.spare n; ⟨k.1, _, k.2.1, k.2.2.1, k.2.2.2.2⟩, fun n => have k := O₂.spare n; ⟨k.1, _, k.2.1, k.2.2.1, k.2.2.2.2⟩⟩, padded.round,
    fun n => ⟨above (strict n 0), by rw [map_add, map_nsmul]; exact above (strict n 1)⟩⟩

end FormsAsCovers.Summit.Main.Choices

import Gln.GaussianModel.FormsAsCovers.FibrePowers.Cover.Factor
import Gln.GaussianModel.FormsAsCovers.SheavesAsTuples.JointHeights.Main

noncomputable section
namespace FormsAsCovers.Tuples
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass FormsAsCovers.Powers
open Grand.Volume (Exact)

variable {I : Type} {𝒰 : Ultrafilter I} [Unbounded (𝒰 : Filter I)] {w : I → ℝ}

theorem Sum.swaps_of_exact {Ω : Lin} [Tensor Ω] [Complete Ω] (k : SubField Ω) [Exact k] : k.Swaps ⊤ := fun g R c f ι _ X _ ε p => by
  obtain ⟨θ, m, u, o, e⟩ := Exact.exchanges (k := k) {⟨X⟩} (by simp) (by simp) g R c f
  exact ⟨_, m, Op.lies_iff.1 o, Op.isPacking_graph.2 u, (dist_eq_zero.2 (e _ rfl)).trans_lt p⟩

theorem jointHeights_factor (𝓕 : Factor) (pos : ∀ i, 0 < w i) : jointHeights 𝒰 𝓕.H w = separateHeights 𝒰 𝓕.H w :=
  jointHeights_eq 𝓕.upLow 𝓕.stable.rich 𝓕.stable.scales pos

variable {L : Lin} [World L] [Grand.Arith L] {F : CoverField L}

theorem jointHeights_square (𝓜 : F.Moderate) (pos : ∀ i, 0 < w i) : jointHeights 𝒰 F.sqSizes w = separateHeights 𝒰 F.sqSizes w :=
  jointHeights_eq 𝓜.sq_upLow (Exact.rich _) F.sqScales pos

omit [Unbounded (𝒰 : Filter I)] in
theorem jointHeights_sqSizes_rich : (jointHeights 𝒰 F.sqSizes w).Rich := jointHeights_rich_of_hasPackings Exact.packings (Sum.swaps_of_exact _)

theorem algClosedIn_square (𝓜 : F.Moderate) (pos : ∀ i, 0 < w i) : AlgClosedIn (jointHeights 𝒰 F.sqSizes w) ⊤ :=
  have s : (Neutral : Class (Cover.ConstantUltralimit L)).HasSwaps := (Cover.constantModelUltralimit L).hasSwaps fun _ => Integers.Large.swaps
  algClosedIn_jointHeights 𝓜.sq_upLow (Exact.rich _) F.sqScales pos (Sum.swaps_of_exact _) (F.forall_sqSizes.2 ⟨s, s⟩)

end FormsAsCovers.Tuples

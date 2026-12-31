import Gln.GaussianModel.MaassForms.AdicConstants.Chart
import Gln.GaussianModel.MaassForms.AdicConstants.LargeMatrices.Defs
import Gln.GaussianModel.Foundations.Motives.Readings.Splitting.Defs

noncomputable section
namespace Maass
open Filter GaussianFoundations GaussianFoundations.Motives
variable {K : Type} [Field K] [NumberField K] {L : Lin} [World L] {ι κ : ℕ → Type} {a : ∀ n, Matrix (ι n) (κ n) K}

theorem Adic.Admissible.of_found (h : GaussianFoundations.Admissible a) : Adic.Admissible (τ := .factorial) a := h.imp fun _ h => .of_forall fun n v => h v n

theorem Adic.SizeLe.of_found {D} (h : GaussianFoundations.SizeLe a D) : Adic.SizeLe (τ := .factorial) a D := fun v c l => Nat.hyperfilter_le_atTop (h v c l)

theorem Chart.kernel_site_one {τ : Scale} {A : Type*} [Zero A] [One A] (s) : (site τ s).kernel (A := A) (fun _ => 1) = (unit τ).kernel fun _ => 1 := by
  ext i x y
  have a : ∃ u c, Set.EqOn x ((site τ s).emb i u c) (site τ s).sites := ⟨x s, (), by simp [site]⟩
  have b : ∃ u c, Set.EqOn x ((unit τ).emb i u c) (unit τ).sites := ⟨(), (), by simp⟩
  simp only [kernel_one]; congr 1; exact propext (and_congr_right' (iff_of_true a b))

@[simps site div graph] def Wide.large (𝓦 : Wide .factorial K L) (one : 𝓦.unit = 1) (s : Site) : LargeMatrices K L where
  __ := 𝓦
  divisorDegree_div v := (𝓦.divisorDegree_div v).trans one
  site := s
  act := .mk' ⟨⟨fun a => AddMonoidHom.mk' (fun u => 𝓦.act ((Chart.site _ s).kernel a.1) (fun _ => u) ()) fun _ _ => congrFun (map_add (𝓦.act _) _ _) (),
      AddMonoidHom.ext fun u => congr($((congrArg 𝓦.act (Chart.kernel_site_one s)).trans 𝓦.act_unit) (fun _ => u) ())⟩,
    fun a b => AddMonoidHom.ext fun u => congr($(𝓦.act_mul (.site _ s) (.of_found a.2) (.of_found b.2)) (fun _ => u) ())⟩
    fun a b => AddMonoidHom.ext fun u => congr($(𝓦.act_add (.site _ s) (.of_found a.2) (.of_found b.2)) (fun _ => u) ())
  graph a := (𝓦.act ((Chart.site _ s).kernel a.1)).graph
  mem_graph _ _ := Lin.Map.mem_graph.trans ⟨(congrFun · ()), fun h => funext fun _ => h⟩
  on_graph a := by simpa [Class.HasMap] using 𝓦.on_act (.site _ s) (.of_found a.2)
  bdl_graph a := 𝓦.bdl_graph _ (.of_found a.2)
  act_congr {a b} h := AddMonoidHom.ext fun u =>
    congr($(𝓦.act_congr (.site _ s) (.of_found a.2) (.of_found b.2) (Nat.hyperfilter_le_atTop h)) (fun _ => u) ())
  deg_graph {a _} h := 𝓦.deg_graph _ (.of_found a.2) (.of_found h)

class ExistsChargedBitsAllSizes : Prop where
  out (K : Type) [Field K] [NumberField K] : ∃ (L : Lin) (_ : World L) (𝓦 : Wide .factorial K L), 𝓦.unit = 1 ∧ (Neutral : Class L).HasSwaps ∧
    ∃ (B : GaussianFoundations.Statement.BitPermutationGraphs L) (C : ℝ), ∀ ξ, TestsBoundedBy.HasKurtosisBound C (B.q ξ)

class WideGaussian : Prop where
  out : ∃ C : ℝ, ∀ (K : Type) [Field K] [NumberField K], ∃ (L : Lin) (_ : World L) (𝓦 : Wide .factorial K L) (B : GaussianFoundations.Statement.BitPermutationGraphs L),
    𝓦.unit = 1 ∧ (∀ ξ, TestsBoundedBy.HasKurtosisBound C (B.q ξ)) ∧ (Neutral : Class L).HasSwaps ∧ HasReadings L

end Maass

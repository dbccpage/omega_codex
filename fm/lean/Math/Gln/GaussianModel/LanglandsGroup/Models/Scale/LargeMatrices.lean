import Gln.GaussianModel.LanglandsGroup.Models.Scale.Theta.Matrices
import Gln.GaussianModel.MaassForms.TwoLegs.ExactSolutions.CoordinateRanks

noncomputable section
namespace LanglandsGroupTheory.AnyScale
open Filter GaussianFoundations Maass
variable {τ : Scale} {K : Type} [Field K] [NumberField K] {L : Lin} [World L] {ι κ : ℕ → Type} {a : ∀ n, Matrix (ι n) (κ n) K}

variable (τ) in
def member (i : τ) : ℕ := τ.N i - 1

theorem size_member (i) : size (member τ i) = τ.N i := by have := τ.N_pos i; unfold size member; omega

theorem Admissible.member (h : Admissible a) : Adic.Admissible fun i => a (member τ i) :=
  h.imp fun _ h => .of_forall fun i v u u' => (h v _ u u').trans_eq (by rw [size_member])

theorem SizeLe.member {D} (h : SizeLe a D) : Adic.SizeLe (fun i => a (member τ i)) D := fun v c l =>
  have t : Tendsto (AnyScale.member τ) τ.𝒰 atTop := (tendsto_sub_atTop_nat 1).comp τ.tendsto_N
  (t.eventually (h v c l)).mono fun i h u u' => (h u u').trans_eq (by rw [size_member])

theorem exists_large (𝓦 : Wide τ K L) (one : 𝓦.unit = 1) : ∃ 𝓜 : LargeMatrices K L, 𝓜.div = 𝓦.div := by
  obtain ⟨R, -, full⟩ := Legs.Exact.exists_chart (ι := fun i => Fin (size (member τ i))) 𝓦.toMatrices (Scale.Poly.N.mono (by simp [size_member]))
    (.of_forall fun _ => ⟨0, size_pos _⟩) Set.countable_empty
  let f (a : Large K) := 𝓦.act (R.kernel fun i => a.1 (member τ i))
  have adm (a : Large K) := Admissible.member (τ := τ) a.2
  exact ⟨{
    div := 𝓦.div, div_nonneg := 𝓦.div_nonneg, div_inf := 𝓦.div_inf
    divisorDegree_div v := (𝓦.divisorDegree_div v).trans one
    sites := R.sites
    act := .mk' ⟨⟨fun a => AddMonoidHom.mk' (fun u => f a (fun _ => u) ()) fun _ _ => congrFun (map_add (f a) _ _) (),
        AddMonoidHom.ext fun u => congr($full (fun _ => u) ())⟩,
      fun a b => AddMonoidHom.ext fun u => congr($(𝓦.act_mul R (adm a) (adm b)) (fun _ => u) ())⟩
      fun a b => AddMonoidHom.ext fun u => congr($(𝓦.act_add R (adm a) (adm b)) (fun _ => u) ())
    graph a := (f a).graph
    mem_graph _ _ := Lin.Map.mem_graph.trans ⟨(congrFun · ()), fun h => funext fun _ => h⟩
    on_graph a := 𝓦.on_act R (adm a)
    isBundleGraph₂ a := 𝓦.bdl_graph R (adm a)
    deg_graph {a _} h := 𝓦.deg_graph R (adm a) h.member }, rfl⟩

end LanglandsGroupTheory.AnyScale

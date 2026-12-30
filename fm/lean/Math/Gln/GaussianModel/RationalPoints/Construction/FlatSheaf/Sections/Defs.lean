import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Sections.ValueSheaf
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.FlatStages

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat
open Lin.Sub Filter Topology
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] {U I ι : Type} [AddCommGroup U] [Module ℝ U]
  [ShiftRightModule c.spectrum U] [Finite ι]

variable (c) in
structure PolesAndGrids (S : Set Site) where
  F : ℕ → Axis c
  w : ℕ → ℝ
  pole : ℕ → Pole c
  Γ : Type
  𝒱 : Ultrafilter Γ
  grid : Γ → Grid c
  sites : Set Site
  countable : sites.Countable
  disjoint : Disjoint S sites
  subset (m) : (F m).sites ⊆ sites
  nonempty (m) : (F m).sites.Nonempty
  on (m) : On (sites \ (F m).sites) (pole m).B
  good (γ) : (grid γ).Good
  dom (m γ) : (grid γ).y.Dom (pole m).B
  lt_w (m γ) : (grid γ).ε < w m
  w_lt (m) : w m < (F m).width
  order : Tendsto (fun m => (pole m).order) atTop atTop
  wide : Tendsto (fun m => w m - (pole m).order) atTop atTop
  thin : Tendsto grid 𝒱 (Grid.thin c)

namespace PolesAndGrids
variable {S : Set Site} (τ : PolesAndGrids c S) (𝒰 : Ultrafilter I)

variable (I) in
abbrev Index : Type := I × ℕ × τ.Γ

def ultra : Ultrafilter (τ.Index I) := 𝒰.bind fun n => (hyperfilter ℕ).bind fun m => τ.𝒱.map (n, m, ·)

variable {𝒰}

theorem eventually_iff {p : τ.Index I → Prop} : (∀ᶠ i in τ.ultra 𝒰, p i) ↔ ∀ᶠ n in 𝒰, ∀ᶠ m in hyperfilter ℕ, ∀ᶠ γ in τ.𝒱, p (n, m, γ) := .rfl

theorem eventually {p : τ.Index I → Prop} (h : ∀ᶠ n in 𝒰, ∀ᶠ m in atTop, ∀ᶠ γ in τ.𝒱, p (n, m, γ)) : ∀ᶠ i in τ.ultra 𝒰, p i :=
  τ.eventually_iff.2 (h.mono fun _ h => Nat.hyperfilter_le_atTop h)

theorem tendsto_fst : Tendsto Prod.fst (τ.ultra 𝒰 : Filter (τ.Index I)) 𝒰 :=
  fun _ h => τ.eventually (mem_of_superset h fun _ h => .of_forall fun _ => .of_forall fun _ => h)

instance [Unbounded (𝒰 : Filter I)] : Unbounded (τ.ultra 𝒰 : Filter (τ.Index I)) := .of_tendsto τ.tendsto_fst

end PolesAndGrids

variable [FiniteDimensional ℝ U]

structure Stages.Rounds (W : Stages c U I) (𝒰 : Ultrafilter I) (g : ∀ n, (W n).J → Form U) : Prop where
  near (q : Form U) : q.PosDef → ∀ᶠ n in 𝒰, ∀ x, (W n).sum (fun j => (W n j).size * (g n j x - (W n j).form x) ^ 2) ≤ q x ^ 2
  eventuallyExistsGoodCover (q : Form U) : q.PosDef → ∀ᶠ n in 𝒰, ∃ E : (W n).Cover, E.Good W.sites q ∧
    ∃ (centre : E.M → Form U) (T : Finset (Form U)), (∀ j, g n j - centre (E.index j).1 ∈ T) ∧ E.Small ((T.card + 1 : ℝ)⁻¹ • q)

structure Master (W : Stages c U I) extends PolesAndGrids c W.sites where
  x : U
  round (n : I) : (W n).J → Form U

namespace Master
variable {W : Stages c U I} (M : Master W) (N : Submodule ℝ c.spectrum.N) [IsProbeSpace N]

@[reducible] def spot (i : M.Index I) (j : (W i.1).J) : Spot c U where
  P := W i.1 j
  x := M.x
  S := W.sites
  F := M.F i.2.1
  w := M.w i.2.1
  pole := M.pole i.2.1
  grid := M.grid i.2.2
  subset := W.subset ..
  on_lo := W.on_lo ..
  on_hi := W.on_hi ..
  disjoint := M.disjoint.mono_right (M.subset _)
  notMem m := (M.nonempty _).elim fun _ h => Set.disjoint_left.1 M.disjoint (W.subset _ j (Vars.sites_subset _ m h)) (M.subset _ h)
  pole_off := On.mono (M.on _) (Set.diff_subset.trans M.disjoint.subset_compl_left)
  pole_on := On.mono (M.on _) fun _ h => h.2
  good := M.good _
  dom := M.dom ..
  lt_w := M.lt_w ..
  w_lt := M.w_lt _

abbrev Part : Type := ∀ i : M.Index I, (W i.1).J → Finset ℕ

abbrev first (A : ℝ) : M.Part := fun i _ => (M.grid i.2.2).even A

variable (s : M.Part)

def HasDegree (A : ℝ) : Prop := ∃ C, ∀ i j, |(s i j).card * (M.grid i.2.2).ε - A| ≤ C * (M.grid i.2.2).ε

variable [c.spectrum.Growth]

@[reducible] def piece (i : M.Index I) (j : (W i.1).J) : Piece c (U × N) where
  vars := (M.spot i j).vars
  probe := (M.spot i j).probe N ((M.round i.1 j).kappaMap M.x)
  lo := (M.spot i j).Φ (s i j) (W i.1 j).lo
  hi := (M.spot i j).Φ (s i j) (W i.1 j).hi
  form := .comap .fst (W i.1 j).form
  subq p := by
    rw [Spot.testMap_eq_update]
    exact Spot.subquotient_values (fun _ => (M.spot i j).has_lo) (fun _ => (M.spot i j).has_hi) (fun _ => (W i.1 j).subq _) _

@[reducible] def stages : Stages c (U × N) (M.Index I) where
  stage i := ⟨(W i.1).J, M.piece N s i, fun j => (W i.1).weight j * (2 * (M.F i.2.1).width / ((s i j).card * (M.grid i.2.2).ε)), fun j => by
    have := (W i.1).nonneg j; have := (M.F i.2.1).width_pos; have := (M.good i.2.2).pos; positivity⟩
  sites := W.sites ∪ M.sites
  countable := W.countable.union M.countable
  subset i j := (M.spot i j).new.vars_sites.trans_subset (Set.union_subset ((M.subset _).trans Set.subset_union_right) ((W.subset _ j).trans Set.subset_union_left))
  on_lo i j := Spot.on_values (fun _ => (M.spot i j).has_lo) Set.subset_union_left ((M.subset _).trans Set.subset_union_right) (On.mono (M.on _) fun _ h => .inr h.1)
  on_hi i j := Spot.on_values (fun _ => (M.spot i j).has_hi) Set.subset_union_left ((M.subset _).trans Set.subset_union_right) (On.mono (M.on _) fun _ h => .inr h.1)

abbrev Φ (X : W.Family ι) (i : M.Index I) (j : (W i.1).J) : L.Sub ι := (M.spot i j).Φ (s i j) (X i.1 j)
abbrev Ψ (a : ℝ) (X : W.Family ι) (i : M.Index I) (j : (W i.1).J) : L.Sub ι := (M.spot i j).Ψ (s i j) a (X i.1 j)

variable {N} {𝒰 : Ultrafilter I} {k : Type} [Field k] [Module k L.M] [Scalars k L] {K : Lin} [Ranked K] [Module k K.M] [Linear k K] {F : FlatSheaf k U K}

structure Realises (Λ : W.Limit 𝒰 k K) (G : F.Values N) (A : ℝ) where
  limit : (M.stages N (M.first A)).Limit (M.ultra 𝒰) k G.lin
  gives : limit.Gives G.sheaf
  to_Φ {ι : Type} [Finite ι] {X : W.Family ι} {Y} : Λ.To X Y → limit.To (M.Φ (M.first A) X) (G.Φ Y)
  to_T {ι : Type} [Finite ι] {a} : a ≤ A → limit.To (M.Ψ (M.first A) a W.top) ((G.T a).pow ι)
  to_Ψ {ι : Type} [Finite ι] {X : W.Family ι} {Y a} : Λ.To X Y → W.Fin X → W.Best 𝒰 X M.x → a ≤ A → limit.To (M.Ψ (M.first A) a X) (G.Ψ a Y)

end Master
end GaussianFoundations.Points.Construction.Flat

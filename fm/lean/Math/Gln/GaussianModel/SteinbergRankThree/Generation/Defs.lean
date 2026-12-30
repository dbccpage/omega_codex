import Gln.GaussianModel.SteinbergRankThree.Surface.FunctionField

noncomputable section

namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P]

namespace CoordinateGeneration

variable (G) in
structure Test where
  U : Type
  [fintype : Fintype U]
  [inhabited : Inhabited U]
  move : U → G
  width : ℝ
  profile : Profile G

attribute [instance] Test.fintype Test.inhabited

structure Test.IsLarge (t : Test G) (H : Set G) (W : Profile G → ℝ → ℝ) : Prop where
  mem (u) : t.move u ∈ H
  pos : 0 < t.width
  profile_pos : 0 < t.profile 1
  dense : ∃ δ > 0, W t.profile δ ≤ t.width ∧ δ * t.width ^ 4 ≤ Fintype.card t.U

variable {m : ℕ} (t : Fin m → Test G)

def Kills (x : P) (α : Fin m → Profile G) (A B : Profile G) (T₀ : Frame Ω G P) (T T' : Fin m → Frame Ω G P) : Prop :=
  let Z := T₀.space ⊓ univ.inf fun i => (T i).space ⊓ (T' i).space
  (Z ⊓ T₀.K x B).pow (∀ i, (t i).U) ≤
    (univ.sup fun i => ((Z ⊓ T₀.K x A).pow (∀ i, (t i).U)).map (.pull fun u => Function.update u i default)) ⊔
      inter fun u : ∀ i, (t i).U => (univ.sup fun i => Z ⊓ (T i).K x ((α i).about ((t i).move (u i))) ⊔
        Z ⊓ T₀.D (T' i) ((α i).about ((t i).move (u i)))).comap (.pull fun _ => u)

structure Carries (F : Set (Frame Ω G P)) (s : ℝ) (T₀ : Frame Ω G P) (T T' : Fin m → Frame Ω G P) : Prop where
  mem_root : T₀ ∈ F
  mem (i) : T i ∈ F ∧ T' i ∈ F
  width (i) : (T i).width = s * (t i).width ∧ (T' i).width = s * (t i).width
  root (i) : Disjoint T₀.sites (T i).sites ∧ Disjoint T₀.sites (T' i).sites
  pairwise : Pairwise fun a b => Disjoint (Sum.elim T T' a).sites (Sum.elim T T' b).sites

def Isolates (F : Set (Frame Ω G P)) (x : P) (E : Profile G) (j : ℕ) (w : ℝ) : Prop :=
  ∀ s > 0, ∀ T₀ T T', Carries t F s T₀ T T' → s * w ≤ T₀.width →
    Kills t x (fun i => s • (t i).profile) ((j * s) • E) (((j + 1) * s) • E) T₀ T T'

def HasTests (F : Set (Frame Ω G P)) (H : Set G) (x : P) : Prop :=
  ∀ W, ∃ (m : ℕ) (t : Fin m → Test G) (E : Profile G), (∀ i, (t i).IsLarge H W) ∧ tsupport E ⊆ H ∧ ∀ j, ∃ w, Isolates t F x E j w

variable [IsRich Ω] {S : Surface Ω G P} (v : S.Var) (𝔽 : SubField Ω)

def HasEquation (T T' : Frame Ω G P) (α : Profile G) (c δ : ℝ) : Prop := ∃ B Y X X' : Ω.Sub Unit,
  𝔽 B ∧ v.const Y ∧ v.const X ∧ v.const X' ∧ On (T.sites ∪ T'.sites)ᶜ B ∧ On (T.sites ∪ T'.sites)ᶜ Y ∧ On T'.sitesᶜ X ∧ On T.sitesᶜ X' ∧
    X ≤ T.space ∧ X' ≤ T'.space ∧
      exc (T.space ⊓ T'.space) (X ⊓ T'.space ⊔ T.space ⊓ X' ⊔ T.space ⊓ T'.space ⊓ Y) ≤ δ * (rk T.space * rk T'.space) ∧
        rk B + rk Y + exc X (T.K v.pt α ⊔ T.space ⊓ B) / (T.unit * α.area) + exc X' (T'.K v.pt α ⊔ T'.space ⊓ B) / (T'.unit * α.area) ≤ 1 - c

def Varies (l : Filter ℝ) : Prop := ∃ c > 0, ∀ᶠ α in thin G, ∀ δ > 0, ∀ᶠ w in atTop, ∀ᶠ s in l, ∃ T ∈ v.frames, ∃ T' ∈ v.frames,
  T.width = s * w ∧ T'.width = s * w ∧ Disjoint T.sites T'.sites ∧ HasEquation v 𝔽 T T' (s • α) c δ

structure IsCoordinates (H : Set G) : Prop where
  const_le : v.const ≤ 𝔽
  le_field : 𝔽 ≤ v.field
  act_mem {g} {B : Ω.Sub Unit} : g ∈ H → 𝔽 B → 𝔽 (v.act g B)
  moves {g} : g ∈ H → g ≠ 1 → ∃ B : Ω.Sub Unit, 𝔽 B ∧ v.act g B ≠ B
  varies : ∃ l : Filter ℝ, l.NeBot ∧ l ≤ 𝓝[>] 0 ∧ Varies v 𝔽 l

end CoordinateGeneration
end SteinbergRankThree

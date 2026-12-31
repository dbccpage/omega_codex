import Gln.GaussianModel.SteinbergForms.HodgeMetric.Lengths.FamilyValue

noncomputable section
namespace SteinbergForms.Canonical
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filling
open Cover.Lengths (Reads value)

variable [SteinbergRankThree.Datum] {n : ℕ} {K : Lin} [Tensor K] [ValuedField K] {ι : Type} [Finite ι]

section
variable {G : DimGroup} {P : Type}

variable (K G P) in
structure Stalk where
  space : K.Sub Unit
  K : P → Cell G → K.Sub Unit
  width : Width
  unit : ℝ
  sites : Set Site
  width_pos : width.Pos
  unit_pos : 0 < unit
  countable : sites.Countable
  on_space : On sites space
  on_K (x ψ) : On sites (K x ψ)
  rk_space : rk space = unit * G.vol width
  K_le (x ψ) : K x ψ ≤ space
  K_anti (x) {ψ φ} : ψ ≤ φ → K x φ ≤ K x ψ

attribute [simp] Stalk.K_le

@[simps space K unit sites, simps -fullyApplied width] def Stalk.move (T : Stalk K G P) (g : Equiv.Perm Site) : Stalk K G P :=
  { T with
    space := perm g T.space
    K x ψ := perm g (T.K x ψ)
    sites := g '' T.sites
    countable := T.countable.image g
    on_space := On.image T.on_space g
    on_K _ _ := On.image (T.on_K ..) g
    rk_space := by simpa using T.rk_space
    K_le _ _ := (perm g).mono (T.K_le _ _)
    K_anti x _ _ l := (perm g).mono (T.K_anti x l) }

def Stalk.block (T : ι → Stalk K G P) (ψ : ι → Cell G) (x : P) : K.Sub (ι × Unit) := .pi fun i => (T i).K x (ψ i)

variable (K G P) in
structure Stalks where
  frames : Set (Stalk K G P)
  bound : ℝ
  nhd : Set G

structure Stalks.Fits (S : Stalks K G P) (T : Stalk K G P) (ψ : Cell G) : Prop where
  mem : T ∈ S.frames
  small : ψ.supp ⊆ S.nhd
  wide : S.bound • ψ.peak ≤ T.width

structure Stalks.IsStar (S : Stalks K G P) (T : Stalk K G P) {k} (L : Fin k → Stalk K G P) (α : Fin k → Cell G) : Prop where
  mem : T ∈ S.frames
  wide : S.bound • ∑ i, (α i).peak ≤ T.width
  fits (i) : S.Fits (L i) (α i)
  root (i) : Disjoint T.sites (L i).sites
  leaves : Pairwise fun i j => Disjoint (L i).sites (L j).sites
end

structure Star {G : DimGroup} {P : Type} (V : Stalks K G P) (R : Stalk K G P) {k} (N : Fin k → Stalk K G P) (χ : Fin k → Cell G)
    (Γ : K.Sub Unit) : Prop where
  on : On (R.sites ∪ ⋃ i, (N i).sites) Γ
  le : exc (R.space ⊓ Finset.univ.inf fun i => (N i).space) Γ ≤
    R.unit * G.vol (R.width + ∑ i, ((N i).width + V.bound • (χ i).peak)) * ∏ i, ((N i).unit * (χ i).area)

def HasJets {Y : Fibre n K} {D} (φ : K.Map Unit (Fin (Y.dim D))) (Γ : K.Sub Unit) (A : Y.Pt → K.Sub Unit) : Prop :=
  ∀ E, ((Y.gauss.jet D E).comp φ).image Γ ≤ (value Y A).pow _

structure Target (Y : Fibre n K) where
  G : DimGroup
  P : Type
  V : Stalks K G P
  pt : Y.Pt → P
  IsPack (D) (R : Stalk K G P) (φ : K.Map Unit (Fin (Y.dim D))) : Prop
  dim : G.m + 1 = n
  bound_pos : 0 < V.bound
  nhd_mem : V.nhd ∈ nhds 1
  move_mem {N} : N ∈ V.frames → ∀ g, N.move g ∈ V.frames
  exc_K {N ψ} : V.Fits N ψ → ∀ x, exc N.space (N.K x ψ) = N.unit * ψ.area
  reads {N ψ} : V.Fits N ψ → Disjoint Y.sites N.sites → Reads Y (fun y => N.K (pt y) ψ) (value Y fun y => N.K (pt y) ψ)
  boxes {R k N} {χ : Fin k → Cell G} : V.IsStar R N χ →
    ∃ Γ, Star V R N χ Γ ∧ ∀ y {α} {β : Fin k → _}, (∀ i, InGraphs (χ i) α (β i)) → Γ ≤ R.K (pt y) α ⊔ Finset.univ.sup fun i => (N i).K (pt y) (β i)
  root {D R φ k N} {χ : Fin k → Cell G} : IsPack D R φ → V.IsStar R N χ → ∃ Γ, Star V R N χ Γ ∧ HasJets φ Γ fun y => Finset.univ.sup fun i => (N i).K (pt y) (χ i)
  both {D D' R R' φ φ' k N g j} {χ : Fin k → Cell G} {d : Fin k → ℝ} : IsPack D R φ → IsPack D' R' φ' → V.IsStar R N χ → N j = R'.move g →
    (χ j).star.supp ⊆ V.nhd → (∀ i ≠ j, (∀ s ∈ (N i).sites, g s = s) ∧ InGraphs (χ i) (χ j).star ((χ i).lower (d i))) →
    letI A y := (Finset.univ.erase j).sup fun i => (N i).K (pt y) ((χ i).lower (d i))
    ∃ Γ, Star V R N χ Γ ∧ (HasJets φ Γ fun y => A y ⊔ perm g (R'.K (pt y) (χ j))) ∧ HasJets φ' (perm g⁻¹ Γ) fun y => A y ⊔ perm g⁻¹ (R.K (pt y) (χ j).star)

namespace Target
variable {Y : Fibre n K} (X : Target Y)

structure Pack (w : Width) (D : Filling.Divisor n) where
  R : Stalk K X.G X.P
  sites : Set Site
  Q : K.Sub Unit
  φ : K.Map Unit (Fin (Y.dim D))
  mem : R ∈ X.V.frames
  width_eq : R.width = w
  disjoint : Disjoint Y.sites sites
  sites_eq : R.sites = Y.sites ∪ sites
  on_Q : On sites Q
  on_φ : On R.sites φ.graph
  onto : φ.act (ball 0) = lat (Y.frame D ⊓ Q.pow _)
  compl : IsCompl R.space φ.ker
  is : X.IsPack D R φ

def Packs (div : Width → Filling.Divisor n) : Prop :=
  ∀ w : Width, w.Pos → ∀ U : Set Site, U.Countable → ∃ p : X.Pack w (div w), Disjoint U p.sites

def IsLine (w : Width) (η : ℝ) (B : Y.Pt → K.Sub ι) : Prop := ∃ (r : ℕ) (L : Fin r → Stalk K X.G X.P) (χ : Fin r → Cell X.G) (κ : Type) (_ : Fintype κ) (f : K.Map ι κ),
  (∀ j, X.V.Fits (L j) (χ j)) ∧ (Pairwise fun i j => Disjoint (L i).sites (L j).sites) ∧ (∀ i, ∑ j, (L j).width i ≤ w i + η ∧ X.V.bound * ∑ j, (χ j).peak i ≤ η) ∧
    Fintype.card κ * ∏ j, ((L j).unit * (χ j).area) ≤ 1 + η ∧ f.range ≤ (Finset.univ.inf fun j => (L j).space).pow _ ∧
    (Y.gauss.mean fun y => exc (f.preimage ((Finset.univ.sup fun j => (L j).K (X.pt y) (χ j)).pow _)) (B y)) ≤ η

theorem pair {R N χ} (f : X.V.Fits R χ) (f' : X.V.Fits N χ) (d : Disjoint R.sites N.sites) :
    ∃ Γ, Star X.V R ![N] ![χ] Γ ∧ ∀ y {α β}, InGraphs χ α β → Γ ≤ R.K (X.pt y) α ⊔ N.K (X.pt y) β :=
  have ⟨Γ, s, h⟩ := X.boxes (N := ![N]) (χ := ![χ]) ⟨f.mem, by simpa using f.wide, by simpa, by simpa, Subsingleton.pairwise⟩
  ⟨Γ, s, fun y α β i => by simpa using h y (α := α) (β := ![β]) (by simpa)⟩

def IsFun (A : Y.Pt → K.Sub ι) : Prop := ∀ θ > 0, ∀ ε > 0, ∃ (κ : Type) (_ : Finite κ) (T : κ → Stalk K X.G X.P) (ψ : κ → Cell X.G) (R : K.Sub (κ × Unit ⊕ ι)),
  (∀ i, X.V.Fits (T i) (ψ i)) ∧ (Y.gauss.mean fun y => distMod θ (R.relImage (Stalk.block T ψ (X.pt y))) (A y)) ≤ ε

end SteinbergForms.Canonical.Target

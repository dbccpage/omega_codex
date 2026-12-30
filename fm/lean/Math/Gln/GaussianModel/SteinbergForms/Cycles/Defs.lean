import Gln.GaussianModel.SteinbergForms.Variety.GroundFields
import Gln.GaussianModel.MaassForms.RichFields.RichSubfields

noncomputable section
namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology MeasureTheory
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P : Type} [MulAction G P] {ι ι' κ : Type} [Fintype ι] [Fintype ι'] [Fintype κ]

variable (Ω G P ι) in
@[ext] structure Tuple where
  frame : ι → Frame Ω G P
  disjoint : Pairwise fun i j => Disjoint (frame i).sites (frame j).sites

namespace Tuple
variable (T : Tuple Ω G P ι)
def space : Ω.Sub Unit := Finset.univ.inf fun i => (T.frame i).space
def sites : Set Site := ⋃ i, (T.frame i).sites
def unit : ℝ := ∏ i, (T.frame i).unit
@[simps] def move (g : Equiv.Perm Site) : Tuple Ω G P ι :=
  ⟨fun i => (T.frame i).move g, fun _ _ n => (Set.disjoint_image_iff g.injective).2 (T.disjoint n)⟩
structure Within {S : Variety Ω G P} (F : S.Ground) (v : ℝ) : Prop where
  mem (i) : T.frame i ∈ F.frames
  width (i a) : (T.frame i).width a ∈ Set.Icc v⁻¹ v
end Tuple

variable (Ω G P ι) in
@[ext] structure Sheaf extends Tuple Ω G P ι where
  cell : ι → Cell G
  rel : Ω.Sub Unit

namespace Sheaf
variable (S : Variety Ω G P) (Y : Sheaf Ω G P ι)

structure LiesOn (U : Set Site) : Prop where
  frame (i) : (Y.frame i).sites ⊆ U
  rel : On U Y.rel

def null (M : Tuple Ω G P κ) (π : ι → κ) (g : ι → G) : Ω.Sub Unit :=
  Y.space ⊓ M.space ⊓ Y.rel ⊔ Finset.univ.sup fun i =>
    Y.space ⊓ M.space ⊓ ((M.frame (π i)).translate (g i)⁻¹).D (Y.frame i) (Y.cell i)

def number (M : Tuple Ω G P κ) (π : ι → κ) (g : ι → G) : ℝ := exc (Y.space ⊓ M.space) (Y.null M π g) / (Y.unit * M.unit)

def HasPoly (π : ι → κ) (g : ι → G) (w : ℝ) (p : MvPolynomial (κ × Fin 2) ℝ) : Prop :=
  ∀ M : Tuple Ω G P κ, (∀ k, M.frame k ∈ S.frames) → (∀ k a, w ≤ (M.frame k).width a) → Y.LiesOn M.sitesᶜ →
    Y.number M π g = p.eval fun k => (M.frame k.1).width k.2

open Classical in
def poly (π : ι → κ) (g : ι → G) : MvPolynomial (κ × Fin 2) ℝ := if h : ∃ p w, Y.HasPoly S π g w p then h.choose else 0

def euler (π : ι → κ) (g : ι → G) : ℝ := (Y.poly S π g).eval 0

def chi (σ : κ ⊕ κ ≃ ι) (g : κ → G) : ℝ := Y.euler S (fun i => (σ.symm i).elim id id) fun i => (σ.symm i).elim 1 g

def pair (σ : κ ⊕ κ ≃ ι) (e : κ → G → ℝ) : ℝ := ∫ g : κ → G, (∏ k, e k (g k)) * Y.chi S σ g

@[simps!] def move (g : Equiv.Perm Site) : Sheaf Ω G P ι := ⟨Y.toTuple.move g, Y.cell, perm g Y.rel⟩

@[simps] def translate (g : ι → G) : Sheaf Ω G P ι :=
  ⟨⟨fun i => (Y.frame i).translate (g i), Y.disjoint⟩, fun i => (g i)⁻¹ • (Y.cell i).about (g i), Y.rel⟩

@[simps] def reindex (e : ι' ≃ ι) : Sheaf Ω G P ι' :=
  ⟨⟨fun i => Y.frame (e i), fun _ _ n => Y.disjoint (e.injective.ne n)⟩, fun i => Y.cell (e i), Y.rel⟩

@[simps] def mul (Y' : Sheaf Ω G P ι') {U : Set Site} (h : Y.LiesOn U) (h' : Y'.LiesOn Uᶜ) : Sheaf Ω G P (ι ⊕ ι') where
  frame := Sum.elim Y.frame Y'.frame
  disjoint := by
    rintro (i | i) (j | j) n
    exacts [Y.disjoint (by simpa using n), disjoint_compl_right.mono (h.frame i) (h'.frame j), disjoint_compl_left.mono (h'.frame i) (h.frame j),
      Y'.disjoint (by simpa using n)]
  cell := Sum.elim Y.cell Y'.cell
  rel := Y.space ⊓ Y.rel ⊓ Y'.space ⊔ Y.space ⊓ (Y'.space ⊓ Y'.rel)

theorem exists_liesOn : ∃ U, U.Countable ∧ Y.LiesOn U := by
  obtain ⟨U, c, o⟩ := exists_on Y.rel
  exact ⟨U ∪ Y.sites, c.union (Set.countable_iUnion fun i => (Y.frame i).countable),
    fun i => (Set.subset_iUnion (fun i => (Y.frame i).sites) i).trans Set.subset_union_right, On.mono o Set.subset_union_left⟩

variable {Y} in
theorem LiesOn.move {U : Set Site} (h : Y.LiesOn U) (g : Equiv.Perm Site) : (Y.move g).LiesOn (g '' U) :=
  ⟨fun i => Set.image_mono (h.frame i), On.image h.rel g⟩

variable {Y} in
theorem LiesOn.mono {U V : Set Site} (h : Y.LiesOn U) (l : U ⊆ V) : Y.LiesOn V := ⟨fun i => (h.frame i).trans l, On.mono h.rel l⟩

theorem exists_apart (Y' : Sheaf Ω G P ι') : ∃ p : Set Site × Equiv.Perm Site, Y.LiesOn p.1 ∧ (Y'.move p.2).LiesOn p.1ᶜ := by
  obtain ⟨U, c, h⟩ := Y.exists_liesOn
  obtain ⟨V, d, k⟩ := Y'.exists_liesOn
  obtain ⟨g, -, e⟩ := exists_perm_disjoint Set.countable_empty d c (Set.disjoint_empty U)
  exact ⟨(U, g), h, (k.move g).mono e.subset_compl_left⟩

def box (Y' : Sheaf Ω G P ι') : Sheaf Ω G P (ι ⊕ ι') := Y.mul _ (Y.exists_apart Y').choose_spec.1 (Y.exists_apart Y').choose_spec.2

variable {S} (F : S.Ground) (v ε : ℝ) (cells : Finset (Cell G))

structure Splitting where
  (M M' : Tuple Ω G P ι)
  (C C' : Ω.Sub Unit)
  (φ p : Ω.Map Unit Unit)
  sites : Set Site
  apart : Y.LiesOn sitesᶜ
  lies : M.sites ∪ M'.sites ⊆ sites ∧ On (sites \ M.sites) C ∧ On (sites \ M'.sites) C' ∧ On sites φ.graph
  within : M.Within F v ∧ M'.Within F v
  fits (i) : S.Fits (M.frame i) (Y.cell i) ∧ S.Fits (M'.frame i) (Y.cell i)
  const : F.const C ∧ F.const C' ∧ F.const φ.graph ∧ F.const p.graph
  pos : 0 < rk C'
  rk_le : rk C * M.unit ≤ v * (rk C' * M'.unit)
  onto : φ.image (C ⊓ M.space) = C' ⊓ M'.space
  into : p.image (C ⊓ M.space ⊓ Y.space) ≤ C' ⊓ Y.null M' id 1
  fixes : rk ((φ - p).image (C ⊓ Y.null M id 1)) ≤ ε * (Y.unit * (rk C' * M'.unit))
  local_φ (i x) : ∀ ψ ∈ cells, S.Fits (M.frame i) ψ → S.Fits (M'.frame i) ψ →
    exc (φ.image (C ⊓ M.space ⊓ (M.frame i).K x ψ)) ((M'.frame i).K x ψ) ≤ ε * (rk C' * M'.unit)
  local_p (i x) : ∀ ψ ∈ cells, S.Fits (M.frame i) ψ → S.Fits (M'.frame i) ψ →
    exc (p.image (C ⊓ M.space ⊓ Y.space ⊓ (M.frame i).K x ψ)) ((M'.frame i).K x ψ) ≤ ε * (Y.unit * (rk C' * M'.unit))

structure IsBundle : Prop where
  within : Y.Within F v
  fits (i) : S.Fits (Y.frame i) (Y.cell i)
  const : F.const Y.rel
  split : ∀ ε > 0, ∀ cells, Nonempty (Y.Splitting F v ε cells)
  spare (i a) : S.bound * (Y.cell i).peak a < (Y.frame i).width a

end Sheaf

def Variety.Ground.Obeys {S : Variety Ω G P} (F : S.Ground) (e : G → ℝ) (c : (κ ⊕ κ ≃ ι) → ℝ) : Prop :=
  ∀ (Y : Sheaf Ω G P ι) v, Y.IsBundle F v → ∑ᶠ σ, c σ * Y.pair S σ (fun _ => e) = 0

end SteinbergForms

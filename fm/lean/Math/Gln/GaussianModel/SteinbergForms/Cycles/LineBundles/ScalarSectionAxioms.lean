import Gln.GaussianModel.SteinbergForms.Variety.GroundFields

noncomputable section
namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P α : Type} [MulAction G P] [Fintype α] [DecidableEq α] {S : Variety Ω G P}

variable (Ω G P) in
@[ext] structure FrameWithGenericSections where
  frame : Frame Ω G P
  cell : Cell G
  sites : Set Site
  gen : ℕ → Ω.Sub Unit
  countable : sites.Countable
  subset : frame.sites ⊆ sites
  on_gen (r : ℕ) : On sites (gen r)
  gen_le (r) : gen r ≤ frame.space
  gen_one_le : gen 1 ≤ gen 2

namespace FrameWithGenericSections

def size (t : FrameWithGenericSections Ω G P) : ℝ := t.frame.unit * t.cell.area

@[simps] def move (t : FrameWithGenericSections Ω G P) (g : Equiv.Perm Site) : FrameWithGenericSections Ω G P :=
  ⟨t.frame.move g, t.cell, g '' t.sites, fun r => perm g (t.gen r), t.countable.image g, Set.image_mono t.subset, fun r => On.image (t.on_gen r) g,
    fun r => by simpa using t.gen_le r, by simpa using t.gen_one_le⟩

section
variable (R : Frame Ω G P) (t : α → FrameWithGenericSections Ω G P) (s e : Finset α)

def span : Ω.Sub Unit := R.space ⊓ s.inf fun a => (t a).frame.space

def frameDiagonalSum : Ω.Sub Unit := s.sup fun a => R.D (t a).frame (t a).cell

def unit : ℝ := R.unit * ∏ a ∈ s, (t a).size

def width : Width := ∑ a ∈ s, (t a).frame.width

def kernel : Ω.Sub Unit := span R t s ⊓ e.inf fun a => (t a).gen 2 ⊓ frameDiagonalSum R t (insert a s)

structure Obey (r : ℕ) (ε δ η : ℝ) : Prop where
  regular (s : Finset α) : exc (span R t univ) (frameDiagonalSum R t univ ⊔ s.sup fun a => (t a).gen 1) ≤
    (∑ u ∈ s.powerset, (-1) ^ #u * G.vol (R.width + width t uᶜ) + ε) * unit R t univ
  onto (s : Finset α) : exc (span R t univ) (frameDiagonalSum R t univ ⊔ span R t univ ⊓ s.inf fun a => (t a).gen r) ≤ ε * unit R t univ
  kernel_le (e : Finset α) : (∀ a ∈ e, ∀ i, (t a).frame.width i ≤ δ) → (∀ i, width t e i + η ≤ R.width i + width t eᶜ i) →
    exc (kernel R t eᶜ e) (frameDiagonalSum R t eᶜ) ≤ (G.vol (R.width + width t eᶜ - width t e) + η) * unit R t univ
  le_kernel (s e : Finset α) (b : α) : b ∉ s → insert b s = eᶜ → (∀ a ∈ e, ∀ i, (t a).frame.width i ≤ δ) →
    (∀ i, width t e i + η ≤ R.width i + width t s i) →
      (G.vol (R.width + width t eᶜ - width t e) - η) * unit R t univ ≤ exc (kernel R t s e ⊓ (t b).frame.space) (frameDiagonalSum R t eᶜ)

end

structure AreGood (F : S.Ground) (r : ℕ → ℕ) (δ : ℕ → ℝ) (n : ℕ) (good : Set (FrameWithGenericSections Ω G P)) : Prop where
  mem {t} : t ∈ good → t.frame ∈ F.frames
  const {t} : t ∈ good → ∀ r, F.const (t.gen r)
  rk_gen {t} : t ∈ good → ∀ r ≤ n, rk (t.gen r) = r * t.size
  move {t} : t ∈ good → ∀ g, t.move g ∈ good
  thin {w : Width} (w' : Width) : w.Pos → ∀ᶠ ψ in G.thin, ∀ T ∈ F.frames, T.width ∈ Set.Icc w w' → ∃ t ∈ good, t.frame = T ∧ t.cell = ψ
  obey {α : Type} [Fintype α] [DecidableEq α] {R} {t : α → FrameWithGenericSections Ω G P} {v : ℕ} : R ∈ F.frames → (∀ a, t a ∈ good) →
    (∀ a, Disjoint R.sites (t a).sites) → Pairwise (fun a b => Disjoint (t a).sites (t b).sites) → Fintype.card α ≤ n → v ≤ n →
      (∀ i, (v : ℝ)⁻¹ ≤ R.width i ∧ R.width i + width t univ i ≤ v) → Obey R t (r v) (n : ℝ)⁻¹ (δ v) (v : ℝ)⁻¹

end FrameWithGenericSections
end SteinbergForms

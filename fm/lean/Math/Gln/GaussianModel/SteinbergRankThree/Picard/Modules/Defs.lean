import Gln.GaussianModel.SteinbergRankThree.Surface.Variety

namespace SteinbergRankThree.Picard.Modules

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hodge Filter Topology Finset

noncomputable section

variable {Ω : Lin} {h : ℕ}

def koszul (t : ℕ → Fin h → Ω.Map Unit Unit) (f : Finset (Fin h) → Unit → Ω.M) (I : Finset (Fin h)) : Unit → Ω.M :=
  ∑ c ∈ I, (-1 : ℤ) ^ #(I.filter (· < c)) • t #(I.erase c) c (f (I.erase c))

def Exact [Ranked Ω] (t : ℕ → Fin h → Ω.Map Unit Unit) (N Z : ℕ → Ω.Sub Unit) (ε : ℝ) : Prop :=
  ∃ R : Ω.Sub (Finset (Fin h)), rk R ≤ ε ∧ ∀ f, (∀ I, f I ∈ N #I) → (∀ I, koszul t f I ∈ Z #I) →
    ∃ g, ∃ r ∈ R, ∀ I, g I ∈ N #I ∧ f I - koszul t g I - (fun _ => r I) ∈ Z #I

structure Acts (t : ℕ → Fin h → Ω.Map Unit Unit) (N : ℕ → Ω.Sub Unit) : Prop where
  mem {a x} (c) : x ∈ N a → t a c x ∈ N (a + 1)
  comm {a x} (c d) : x ∈ N a → t (a + 1) c (t a d x) = t (a + 1) d (t a c x)

variable [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} (v : S.Var)

structure IsLocal (f : Ω.Map Unit Unit) (T T' : Frame Ω G P) : Prop where
  const : v.const f.graph
  space : f.image T.space ≤ T'.space
  K (ψ) : f.image (T.K v.pt ψ) ≤ T'.K v.pt ψ

structure Leaf (h : ℕ) where
  frame : ℕ → Frame Ω G P
  op : ℕ → Fin h → Ω.Map Unit Unit
  step : ℝ
  length : ℕ
  sites : Set Site
  step_pos : 0 < step
  countable : sites.Countable
  mem (a) : frame a ∈ v.frames
  width_eq {a} : a ≤ length → (frame a).width = (frame 0).width + a * step
  width_le (a) : (frame 0).width ≤ (frame a).width
  unit_eq (a) : (frame a).unit = (frame 0).unit
  sites_le (a) : (frame a).sites ⊆ sites
  on_op (a c) : On sites (op a c).graph
  isLocal (a c) : IsLocal v (op a c) (frame a) (frame (a + 1))
  acts : Acts op fun a => (frame a).space

structure LeafFamily where
  h : ℕ
  leaves : Set (Leaf v h)
  exists_leaf {w d : ℝ} {R : Set Site} (n) : 0 < w → 0 < d → R.Countable →
    ∃ B ∈ leaves, (B.frame 0).width = w ∧ B.step = d ∧ n ≤ B.length ∧ Disjoint B.sites R

variable {v}

structure Branch (𝓛 : LeafFamily v) (J : ℕ) where
  root : Frame Ω G P
  leaf : Fin J → Leaf v 𝓛.h
  α : Fin J → Profile G
  root_mem : root ∈ v.frames
  leaf_mem (j) : leaf j ∈ 𝓛.leaves
  ne_zero (j) : α j ≠ 0
  apart (j) : Disjoint root.sites (leaf j).sites
  disjoint : Pairwise fun i j => Disjoint (leaf i).sites (leaf j).sites

def Order (u w : ℕ → ℝ) : Prop := ∃ c > 0, Tendsto (fun n => w n / u n) (hyperfilter ℕ) (𝓝 c)

namespace Branch

variable {𝓛 : LeafFamily v} {J : ℕ} (b : Branch 𝓛 J) (k : Fin J → ℕ)

def sites : Set Site := b.root.sites ∪ ⋃ j, (b.leaf j).sites

def space : Ω.Sub Unit := b.root.space ⊓ Stars.spaces fun j => (b.leaf j).frame (k j)

def branchRelations (T : Frame Ω G P) (β : Profile G) : Ω.Sub Unit := b.root.D T β ⊔ Stars.starRelations₂ b.root (fun j => (b.leaf j).frame (k j)) b.α

def unit : ℝ := rk b.root.space * Stars.jets (fun j => (b.leaf j).frame 0) b.α

structure Thin (u : ℕ → ℝ) (b : ℕ → Branch 𝓛 J) : Prop where
  root (n) : (b n).root.width = u n
  start (j) : ∃ C, ∀ᶠ n in hyperfilter ℕ, (((b n).leaf j).frame 0).width ∈ Set.Icc 1 (C * u n)
  step (j) : ∃ C, ∀ᶠ n in hyperfilter ℕ, ((b n).leaf j).step ∈ Set.Icc 1 (C * u n)
  long (j) : Tendsto (fun n => ((b n).leaf j).length) (hyperfilter ℕ) atTop
  thin (j) : Tendsto (fun n => (b n).α j) (hyperfilter ℕ) (Maass.thin G)

end Branch

variable (v) in
structure Test (h : ℕ) where
  frame : ℕ → Frame Ω G P
  (space coef rel : ℕ → Ω.Sub Unit)
  op : ℕ → Fin h → Ω.Map Unit Unit
  sites : Set Site
  countable : sites.Countable
  mem (a) : frame a ∈ v.frames
  sites_le (a) : (frame a).sites ⊆ sites
  const_space (a) : v.const (space a)
  const_coef (a) : v.const (coef a)
  const_rel (a) : v.const (rel a)
  on_space (a) : On sites (space a)
  on_coef (a) : On (sites \ (frame a).sites) (coef a)
  on_rel (a) : On (sites \ (frame a).sites) (rel a)
  on_op (a c) : On sites (op a c).graph
  le (a) : space a ≤ (frame a).space ⊓ coef a
  isLocal (a c) : IsLocal v (op a c) (frame a) (frame (a + 1))
  op_coef (a c) : (op a c).image (coef a) ≤ coef (a + 1)
  op_rel (a c) : (op a c).image (rel a) ≤ rel (a + 1)
  acts : Acts op space

structure Test.Regular {𝓛 : LeafFamily v} {J : ℕ} (X : Test v h) (β : Profile G) (b : Branch 𝓛 J) (k : Fin J → ℕ) (ε : ℝ) : Prop where
  own : Exact X.op (fun a => X.space a ⊓ b.space k) (fun a => X.rel a ⊔ b.branchRelations k (X.frame a) β) ε
  leaf {a} (j) : a ≤ h → Exact (fun d => (b.leaf j).op (k j + d)) (fun d => X.space a ⊓ b.space (k + Pi.single j d))
    (fun d => X.rel a ⊔ b.branchRelations (k + Pi.single j d) (X.frame a) β) ε

variable (Ω G P) in
structure Root where
  frame : Frame Ω G P
  (source null : Ω.Sub Unit)
  sites : Set Site
  unit : ℝ

def Root.rootRelations (r : Root Ω G P) (T : Frame Ω G P) (β : Profile G) : Ω.Sub Unit := r.frame.D T β ⊔ r.null

def IsFlat (𝓛 : LeafFamily v) (h : ℕ) (u : ℕ → ℝ) (β : Profile G) (T : ℕ → ℕ → Frame Ω G P) (r : ℕ → Root Ω G P) : Prop :=
  ∀ (X : ℕ → Test v h) (κ : ℕ → ℝ), (∀ n, (X n).frame = T n) → (∀ n, Disjoint (r n).sites (X n).sites) → (∀ n, 0 < κ n) →
    (∀ a ≤ h, ∃ C, ∀ᶠ n in hyperfilter ℕ, rk (T n a).space * exc ((X n).coef a) ((X n).rel a) ≤ C * κ n) →
    (∀ (I) (b : ℕ → Branch 𝓛 I), Branch.Thin u b → (∀ n, Disjoint (b n).sites (X n).sites) → ∀ k, ∀ ε > 0,
      ∀ᶠ n in hyperfilter ℕ, (X n).Regular (u n • β) (b n) k (ε * (κ n * (b n).unit))) →
    ∀ ε > 0, ∀ᶠ n in hyperfilter ℕ,
      Exact (X n).op (fun a => (X n).space a ⊓ (r n).source) (fun a => (X n).rel a ⊔ (r n).rootRelations (T n a) (u n • β)) (ε * (κ n * (r n).unit))

variable (v) in
structure Wide (u : ℕ → ℝ) (T : ℕ → Frame Ω G P) : Prop where
  mem (n) : T n ∈ v.frames
  le (n) : u n ≤ (T n).width
  order : Order u fun n => (T n).width

variable (S) in
structure IsCell (β : Profile G) : Prop where
  ne_zero : β ≠ 0
  small : tsupport β ⊆ interior S.nhd
  small_star : tsupport β.star ⊆ interior S.nhd
  wide : 100 * S.bound * β.peak ≤ 1

end

end SteinbergRankThree.Picard.Modules

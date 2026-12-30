import Gln.GaussianModel.SteinbergForms.Cycles.Basic

noncomputable section
namespace SteinbergForms.Cycle
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P ι κ n n' : Type} [MulAction G P] [Fintype ι] [Fintype κ] [Finite n] [Finite n']
  {S : Variety Ω G P} (F : S.Ground) (U : Set Site)
set_option linter.unusedSectionVars false

variable (Ω G P ι) in
@[ext] structure Stop extends Tuple Ω G P ι where
  cell : ι → Cell G

def Stop.edgeDiagonal (T : Stop Ω G P ι) (M : Tuple Ω G P κ) (π : ι → κ) (g : ι → G) : Ω.Sub Unit :=
  univ.sup fun i => T.space ⊓ M.space ⊓ ((M.frame (π i)).translate (g i)⁻¹).D (T.frame i) (T.cell i)

structure Stop.IsSlim (T : Stop Ω G P ι) (F : S.Ground) (v : ℝ) : Prop where
  mem (i) : T.frame i ∈ F.frames
  width (i a) : (T.frame i).width a ∈ Set.Icc 1 v
  small (i) : (T.cell i).supp ⊆ S.nhd
  peak (i a) : 2 * S.bound * (T.cell i).peak a ≤ 1

def IsPath (v : ℝ) : Set Site → List (Stop Ω G P ι) → Prop
  | _, [] => True
  | U, T :: l => T.IsSlim F v ∧ Disjoint U T.sites ∧ IsPath v (U ∪ T.sites) l

def spaces (l : List (Stop Ω G P ι)) : Ω.Sub Unit := l.foldr (·.space ⊓ ·) ⊤
def sitesOf (l : List (Stop Ω G P ι)) : Set Site := l.foldr (·.sites ∪ ·) ∅

@[simp] def edges : Stop Ω G P ι → List (Stop Ω G P ι) → List (Ω.Sub Unit)
  | _, [] => []
  | T, T' :: l => T.edgeDiagonal T'.toTuple id 1 :: edges T' l

def Distributes {α : Type} [Lattice α] (s : Set α) : Prop := ∃ L : Sublattice α, s ⊆ L ∧ ∀ a ∈ L, ∀ b ∈ L, ∀ c ∈ L, a ⊓ (b ⊔ c) = a ⊓ b ⊔ a ⊓ c

def units (l : List (Stop Ω G P ι)) : ℝ := (l.map (·.unit)).prod

variable (Ω G P ι n) in
@[ext] structure Term extends Stop Ω G P ι where
  (source rel : Ω.Sub n)

namespace Term
variable (Y : Term Ω G P ι n) (M : Tuple Ω G P κ) (π : ι → κ) (g : ι → G)

def top : Ω.Sub n := Y.source ⊓ Y.space.pow n
def null : Ω.Sub n := Y.rel ⊓ M.space.pow n ⊔ Y.top ⊓ (Y.edgeDiagonal M π g).pow n
def number : ℝ := exc (Y.top ⊓ M.space.pow n) (Y.null M π g) / M.unit
def hang (T : Stop Ω G P ι) : Term Ω G P ι n := ⟨T, Y.top, Y.null T.toTuple id 1⟩

@[simp] theorem hang_toStop (T) : (Y.hang T).toStop = T := rfl
@[simp] theorem hang_source (T) : (Y.hang T).source = Y.top := rfl
theorem hang_rel (T) : (Y.hang T).rel = Y.null T.toTuple id 1 := rfl
def along (l : List (Stop Ω G P ι)) : Term Ω G P ι n := l.foldl hang Y

def Flat (l : List (Stop Ω G P ι)) (E : Ω.Sub Unit := ⊤) (ξ : Ω.Sub Unit := ⊥) : Prop :=
  Distributes (insert (Y.rel ⊓ (spaces l ⊓ E).pow n) ((Y.top ⊓ (spaces l ⊓ E).pow n ⊓ ·.pow n) '' {D | D ∈ ξ :: edges Y.toStop l}))

structure Valid (F : S.Ground) (U : Set Site) : Prop where
  mem (i) : Y.frame i ∈ F.frames
  fits (i) : S.Fits (Y.frame i) (Y.cell i)
  const : F.const Y.source ∧ F.const Y.rel
  sites : Y.sites ⊆ U
  on_source : On (U \ Y.sites) Y.source
  on_rel : On U Y.rel
  rel_le : Y.rel ≤ Y.top

def IsSumOfHangingFrames (Y : Term Ω G P ι n) (F : S.Ground) (U : Set Site) : Prop := ∃ (T : n → Stop Ω G P ι) (C : n → Ω.Sub Unit) (v : ℝ),
  (∀ a, (T a).IsSlim F v ∧ (T a).sites ⊆ U \ Y.sites ∧ On (U \ ((T a).sites ∪ Y.sites)) (C a)) ∧
    Y.source = (inter fun a => (C a ⊓ (T a).space).comap (.pull fun _ => a)) ∧
    Y.rel = inter fun a => (C a ⊓ (T a).edgeDiagonal Y.toTuple id 1).comap (.pull fun _ => a)

end Term

def _root_.SteinbergForms.Sheaf.term (Y : Sheaf Ω G P ι) : Term Ω G P ι Unit := ⟨⟨Y.toTuple, Y.cell⟩, ⊤, Y.space ⊓ Y.rel⟩

variable (Ω G P ι n) in
@[ext] structure Complex extends Stop Ω G P ι where
  (source rel : ℕ → Ω.Sub n)
  d : ℕ → Ω.Map n n

namespace Complex
variable (Y : Complex Ω G P ι n) (A : Complex Ω G P ι n') (f : ℕ → Ω.Map n' n)

def term (a : ℕ) : Term Ω G P ι n := ⟨Y.toStop, Y.source a, Y.rel a⟩
def top (a : ℕ) : Ω.Sub n := Y.source a ⊓ Y.space.pow n
def hang (T : Stop Ω G P ι) : Complex Ω G P ι n := ⟨T, Y.top, fun a => (Y.term a).null T.toTuple id 1, Y.d⟩
def along (l : List (Stop Ω G P ι)) : Complex Ω G P ι n := l.foldl hang Y
def bounds (a : ℕ) : Ω.Sub n := Y.rel a ⊔ (Y.d a).image (Y.top (a + 1))
def coker (a : ℕ) : Term Ω G P ι n := ⟨Y.toStop, Y.source a, Y.bounds a⟩
def cycles : ℕ → Ω.Sub n
  | 0 => Y.top 0
  | a + 1 => Y.top (a + 1) ⊓ (Y.d a).preimage (Y.rel a)
def homology (a : ℕ) : ℝ := exc (Y.cycles a) (Y.bounds a)
def gap (M : Tuple Ω G P ι) (a : ℕ) : ℝ := (Y.hang ⟨M, 0⟩).homology a / M.unit

structure Valid (F : S.Ground) (U : Set Site) : Prop where
  term (a) : (Y.term a).Valid F U
  const (a) : F.const (Y.d a).graph
  on_d (a) : On (U \ Y.sites) (Y.d a).graph
  source (a) : (Y.d a).image (Y.source (a + 1)) ≤ Y.source a
  rel (a) : (Y.d a).image (Y.rel (a + 1)) ≤ Y.rel a
  square (a) : (Y.d a).image ((Y.d (a + 1)).image (Y.top (a + 2))) ≤ Y.rel a

structure IsMap (F : S.Ground) (U : Set Site) : Prop where
  stop : A.toStop = Y.toStop
  const (a) : F.const (f a).graph
  on_f (a) : On (U \ Y.sites) (f a).graph
  source (a) : (f a).image (A.source a) ≤ Y.source a
  rel (a) : (f a).image (A.rel a) ≤ Y.rel a
  comm (a) : ∀ x ∈ A.top (a + 1), Y.d a (f (a + 1) x) - f a (A.d a x) ∈ Y.rel a

def cone : Complex Ω G P ι (n ⊕ n') where
  toStop := Y.toStop
  source a := (Y.source a).prod (A.source (a - 1))
  rel a := (Y.rel a).prod (A.rel (a - 1))
  d a := ((Y.d a).copair (f a)).pair (Lin.Map.copair 0 (-A.d (a - 1)))

end Complex
end SteinbergForms.Cycle

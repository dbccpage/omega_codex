import Gln.GaussianModel.SteinbergRankThree.Frames.Inclusions.Defs
import Gln.GaussianModel.SteinbergRankThree.Surface.Copies

noncomputable section

namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} (v : S.Var)

def steps (q : ℕ → Ω.Map Unit Unit) (i : ℕ) : ℕ → Ω.Map Unit Unit
  | 0 => 1
  | a + 1 => q (i + a) * steps q i a

structure Carrier (V : Set G) (ψ : Profile G) (w u : ℝ) (a n : ℕ) where
  T : ℕ → Frame Ω G P
  (src leaf : Frame Ω G P)
  (R R' : Set Site)
  Scalar (d : ℕ) : (ℕ → Ω.Map Unit Unit) → Prop
  Form : (ℕ → Ω.Map Unit Unit) → Prop
  (q Λ : ℕ → Ω.Map Unit Unit)
  ι : Type
  finite : Finite ι
  (ξ M : ι → ℕ → Ω.Map Unit Unit)
  scalar_q : Scalar 1 q
  scalar_ξ (b) : Scalar a (ξ b)
  form_Λ : Form Λ
  form_M (b) : Form (M b)
  mem (i) : T i ∈ v.frames
  mem_src : src ∈ v.frames
  mem_leaf : leaf ∈ v.frames
  width_eq {i} : i ≤ n → (T i).width = w + i * u
  width_src : src.width = u
  width_leaf : leaf.width = (a + 2) * u
  unit_eq {i} : i ≤ n → (T i).unit = (T 0).unit
  unit_src : src.unit = leaf.unit
  countable : (R ∪ R').Countable
  disjoint : Disjoint R R'
  sites (i) : (T i).sites ⊆ R
  sites_src : src.sites ⊆ R'
  sites_leaf : leaf.sites ⊆ R'
  const_scalar {d x} : Scalar d x → ∀ i, v.const (x i).graph
  const_form {x} : Form x → ∀ i, v.const (x i).graph
  on_scalar {d x} : Scalar d x → ∀ i, On R (x i).graph
  on_form {x} : Form x → ∀ i, On (R ∪ R') (x i).graph
  scalar_K {d x i} : Scalar d x → i + d ≤ n → ∀ β, (x i).image ((T i).K v.pt β) ≤ (T (i + d)).K v.pt β
  form_K {x i} : Form x → i < n → ∀ β α, (x i).image ((T i).K v.pt β ⊓ src.K v.pt α) ≤ (T (i + 1)).K v.pt β ⊓ leaf.K v.pt α
  comm_scalar {d e x y i} : Scalar d x → Scalar e y → i + d + e ≤ n → ∀ f ∈ (T i).space, y (i + d) (x i f) = x (i + e) (y i f)
  comm_form {d x y i} : Scalar d x → Form y → i + d < n → ∀ f ∈ (T i).space ⊓ src.space, y (i + d) (x i f) = x (i + 1) (y i f)
  comm_Λ {i} {g : Equiv.Perm Site} {Λ' : ℕ → Ω.Map Unit Unit} : i + 1 < n → (∀ s ∈ R, g s = s) → Disjoint R' (g '' R') →
    (∀ j, (Λ' j).graph = perm g (Λ j).graph) → ∀ x ∈ (T i).space ⊓ src.space ⊓ perm g src.space, Λ' (i + 1) (Λ i x) = Λ (i + 1) (Λ' i x)
  spans {i} : i + a ≤ n → (T (i + a)).space ≤ ⨆ b, (ξ b i).image (T i).space
  divides {i} (b) : i + a < n → ∀ f ∈ (T i).space ⊓ src.space, Λ (i + a) (ξ b i f) - steps q (i + 1) a (M b i f) ∈ (T (i + a + 1)).D leaf ψ
  q_onto {i} {β : Profile G} : i < n → tsupport β ⊆ V → S.Fits (T i) β → (T (i + 1)).space ≤ (q i).image (T i).space ⊔ (T (i + 1)).K v.pt β
  Λ_onto {i} {β α : Profile G} : i < n → tsupport β ⊆ V → tsupport α ⊆ V → S.Fits (T i) β → S.Fits src α → InGraphs ψ β α →
    (T (i + 1)).space ⊓ leaf.space ≤ (Λ i).image ((T i).space ⊓ src.space) ⊔ (T (i + 1)).box leaf v.pt β α

def HasCarriers : Prop := ∃ C > 0, ∃ V ∈ 𝓝 (1 : G), ∀ (ψ : Profile G) (w u a n), tsupport ψ ⊆ V → 0 < u → C * ψ.peak ≤ u → C * u ≤ w →
  Nonempty (v.Carrier V ψ w u a n)

def HasCopies : Prop := ∀ {T T' α}, T ∈ v.frames → T' ∈ v.frames → S.Fits T α → α ≠ 0 → T.width = T'.width → ∀ ε > 0,
  Into v.const ε (v.pad T α) (v.pad T' α)

end SteinbergRankThree.Surface.Var

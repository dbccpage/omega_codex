import Gln.GaussianModel.SteinbergForms.Frames.FrameInclusion
import Gln.GaussianModel.SteinbergRankThree.Frames.Forms.Defs

noncomputable section

namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology
open SteinbergRankThree.Surface.Var (steps)

variable {Ω : Lin} [Tensor Ω] {G : DimGroup} {P : Type} [MulAction G P]

def Cell.Within (β : Cell G) (V : Set G) (t : Width) : Prop := β.supp ⊆ V ∧ β.peak ≤ t

namespace Correction

structure Layout (a : ℕ) where
  R : Fin 2 → Set Site
  ι : Type
  [fintype : Fintype ι]
  countable (e) : (R e).Countable
  disjoint : Disjoint (R 0) (R 1)

attribute [instance] Layout.fintype

@[simp] def Layout.deg {a} (d : Layout a) : Option d.ι → ℕ
  | none => 1
  | some _ => a

structure Carrier (k : SubField Ω) (F : Set (Frame Ω G P)) (pts : Set P) {a} (d : Layout a) (n : ℕ) (V : Set G) (t t' w u : Width) where
  T : Fin 2 → ℕ → Frame Ω G P
  pt : P
  (ξ Λ : Option d.ι → ℕ → Ω.Map Unit Unit)
  pt_mem : pt ∈ pts
  mem (e i) : T e i ∈ F
  width_eq (e i) : (T e i).width = ![w, u] e + (i ⊓ n : ℕ) * u
  unit_eq (e i) : (T e i).unit = (T e 0).unit
  sites (e i) : (T e i).sites ⊆ d.R e
  const_scalar (b i) : k (ξ b i).graph
  const_form (b i) : k (Λ b i).graph
  on_scalar (b i) : On (d.R 0) (ξ b i).graph
  on_form (b i) : On (d.R 0 ∪ d.R 1) (Λ b i).graph
  scalar_K {x} (b) {i} : x ∈ pts → i + d.deg b ≤ n → ∀ β, (ξ b i).image ((T 0 i).K x β) ≤ (T 0 (i + d.deg b)).K x β
  form_K {x} (b) {i} : x ∈ pts → i < n → ∀ β α, (Λ b i).image ((T 0 i).K x β ⊓ (T 1 0).K x α) ≤ (T 0 (i + 1)).K x β ⊓ (T 1 (a + 1)).K x α
  comm_scalar (b c) {i} : i + d.deg b + d.deg c ≤ n → ξ c (i + d.deg b) * ξ b i = ξ b (i + d.deg c) * ξ c i
  comm_form (b c) {i} : i + d.deg b < n → Λ c (i + d.deg b) * ξ b i = ξ b (i + 1) * Λ c i
  comm_copy {i} {g : Equiv.Perm Site} : i + 1 < n → (∀ s ∈ d.R 0, g s = s) → Disjoint (d.R 1) (g '' d.R 1) →
    (perm g).onMap (Λ none (i + 1)) * Λ none i = Λ none (i + 1) * (perm g).onMap (Λ none i)
  spans {i} : i + a ≤ n → (T 0 (i + a)).space ≤ Finset.univ.sup fun b => (ξ (some b) i).image (T 0 i).space
  divides {x} (b : d.ι) {i} {β α : Cell G} : x ∈ pts → i + a < n → β.Within V t → α.Within V t →
    (Λ none (i + a) * ξ b i - steps (ξ none) (i + 1) a * Λ b i).image ((T 0 i).space ⊓ (T 1 0).space) ≤ (T 0 (i + a + 1)).K x β ⊔ (T 1 (a + 1)).K x α
  scalar_onto {i} {β : Cell G} : i < n → β.Within V t' → (T 0 (i + 1)).space ≤ (ξ none i).image (T 0 i).space ⊔ (T 0 (i + 1)).K pt β
  form_onto {i} {β α : Cell G} : i < n → β.Within V t → α.Within V t → (T 0 (i + 1)).space ⊓ (T 1 (a + 1)).space ≤
    (Λ none i).image ((T 0 i).space ⊓ (T 1 0).space) ⊔ ((T 0 (i + 1)).K pt β ⊔ (T 1 (a + 1)).K pt α)

structure Sizes (C bound : ℝ) (t t' w u : Width) : Prop where
  pos : t.Pos
  thin : C • t ≤ u
  wide : C • u ≤ w
  thick : bound • t' ≤ w

end Correction

namespace Variety
open Correction
variable [Complete Ω] {S : Variety Ω G P}

variable (S) in
def CarriesOn (k : SubField Ω) (F : Set (Frame Ω G P)) (pts : Set P) : Prop := ∃ C ≥ S.bound, ∃ V ∈ 𝓝 (1 : G), V ⊆ S.nhd ∧
  ∀ {t t' w u a n}, Sizes C S.bound t t' w u → a < n → ∃ d : Layout a, Nonempty (Carrier k F pts d n V t t' w u)

def HasCarriers {I : Type} {K : I → Lin} [∀ i, Tensor (K i)] (F : ∀ i, Set (Frame (K i) G P)) (bound : ℝ) (nhd : Set G) : Prop :=
  ∃ C ≥ bound, ∃ V ∈ 𝓝 (1 : G), V ⊆ nhd ∧ ∀ {t t' w u a n}, Sizes C bound t t' w u → a < n → ∃ d : Layout a, ∃ r > 0, ∀ j, ∀ s ≥ 1,
    ∃ c : Carrier ⊤ (F j) .univ d n V (s * t) (s * t') (s * w) (s * u), ∀ e i, r ≤ rk (c.T e i).space

structure Var.Carries (v : S.Var) : Prop where
  carriers : S.CarriesOn v.const v.frames {v.pt}
  copies {T T' α} : T ∈ v.frames → T' ∈ v.frames → S.Fits T α → α ≠ 0 → T.width = T'.width → ∀ ε > 0, Into v.const ε (v.pad T α) (v.pad T' α)

end Variety
end SteinbergForms

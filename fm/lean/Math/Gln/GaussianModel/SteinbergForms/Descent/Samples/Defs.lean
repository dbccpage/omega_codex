import Gln.GaussianModel.SteinbergForms.Descent.DeFinetti.Defs

noncomputable section

namespace SteinbergForms.Descent
open GaussianFoundations GaussianFoundations.Galois Maass Filter Finset
open GaussianFoundations.Laurent (Op)

variable {K F : Lin} [Tensor K] [Tensor F] {e : SitedFieldEmbedding K F} {h n s d : ℕ} {α : Type} {δ : ℝ}

variable (h n s) in
abbrev Vertex := Σ _ : Fin h → Fin n, Finset (Fin h × Fin s ⊕ Fin h)

def Vertex.of (pick : Fin h → Fin n) : Finset (Fin h × Fin s ⊕ Fin h) ↪o Vertex h n s :=
  .ofMapLEIff (⟨pick, ·⟩) fun _ _ => Sigma.mk_le_mk_iff (α := fun _ => Finset _)

structure Sampling (X : Input e ((Fin h × Fin s) × Fin n) α d δ) (B ε η : ℝ) where
  L : Layout K (Vertex h n s)
  W : α → ℕ → Rep F (Vertex h n s)
  𝒢 : ℕ → Set (Rep F (Vertex h n s))
  unit : ℝ
  x : (Fin h × Fin s) × Fin n → K.Sub Unit
  spare : (Fin h × Fin s) × Fin n → Set Site
  p : (Fin h → Fin n) → Finset (Fin h) → Finset ((Fin h × Fin s) × Fin n) → ℝ
  narrow : L.Narrow e 𝒢
  slices (a) : L.Slices (W a) 𝒢
  unit_pos : 0 < unit
  rest_subset : X.rest ⊆ L.rest
  shared_eq : L.shared = ⋃ k, X.sites k ∪ spare k
  U_eq (v) : L.U v = L.rest ∪ ⋃ k ∉ v.2.toLeftᶜ.map (picked v.1), X.sites k
  disjoint_spare : Pairwise fun k l => Disjoint (spare k) (spare l)
  spare_fresh (k l) : Disjoint (spare k) (X.sites l)
  on_x (k) : On (X.sites k ∪ spare k) (x k)
  rk_x (k) : rk (x k) = X.μ
  regular (pick : Fin h → Fin n) (a) : (X.Y a).Regular (fun k => e (if k.2 = pick k.1.1 then x k else X.y k)) X.μ_pos d ε
  p_nonneg (pick T R) : 0 ≤ p pick T R
  p_support {pick T R} : p pick T R ≠ 0 → #R ≤ d ∧ ∀ k, picked pick k ∉ R
  sum_p_le (pick T) : ∑ R, p pick T R ≤ n ^ (d + 1)
  sum_p_empty (pick) : ∑ T, (-1) ^ (h - #T) * p pick T ∅ = 1
  wild_le (pick a S T) : ∀ᶠ m in atTop, ‖(W a m).f ⟨pick, S.disjSum T⟩ ⟨pick, S.disjSum T⟩‖ / unit ≤
    ∑ R, p pick T R * ((X.Y a).restrict (fun k => e (X.y k)) X.μ_pos R).rank (S.map (picked pick)) + ε * X.μ ^ #S
  bounds (pick a T) : ∀ᶠ m in atTop, ∀ C : Matrix (Finset (Fin h × Fin s)) (Finset (Fin h × Fin s)) (Op F),
    (∀ S' S, (¬S ≤ S' → C S' S = 0) ∧ On (L.U ⟨pick, S.disjSum T⟩)ᶜ (C S' S).graph) →
    ∀ t : Finset (Fin h × Fin s) → F.Sub Unit, (∀ S', On (L.U ⟨pick, S'.disjSum T⟩)ᶜ (t S') ∧ ∀ S, (C S' S).range ≤ t S') →
      let r := ‖value (fun S' S => (W a m).f ⟨pick, S'.disjSum T⟩ ⟨pick, S.disjSum T⟩) C‖ / unit
      let error := ε * ∑ S, X.μ ^ #S * (rk (t S) + ∑ S', ‖C S' S‖)
      ∑ R, p pick T R * ((((X.Y a).restrict (fun k => e (X.y k)) X.μ_pos R).comap (·.map (picked pick)) fun _ _ => map_subset_map.2).dg.rank C /
        ((X.Y a).unit * X.μ ^ #R)) ≤ r + error ∧
      r ≤ B * ∑ R with ∀ k, picked pick k ∉ R, ((X.Y a).comap (·.map (picked pick) ∪ R) fun _ _ l => union_subset_union_left (map_subset_map.2 l)).dg.rank C /
        ((X.Y a).unit * X.μ ^ #R) + error
  defect {N : Lin} [Tensor N] [Complete N] [IsRich N] (j : SitedFieldEmbedding K N) (D : α → Diagram N (Vertex h n s)) {H : Set Site} : H.Countable → Disjoint H L.shared →
    (∀ a, (D a).LiesOn (H ∪ L.U ·)) → (∀ a, ∑ t, L.c t * (D a).dg.rank ((L.C t).map (·.map j.toHom)) ≤ 0) →
      (∀ a v r, (∀ᶠ m in atTop, ‖(W a m).f v v‖ / unit ≤ r) → (D a).rank v ≤ r) →
        ∃ pick, ∀ (a) (i : Fin h → Fin s) (S : Finset (Fin h × Fin s)), (∀ b, (b, i b) ∉ S) →
          ((((D a).comap (Vertex.of pick) (Vertex.of pick).monotone).toTwoTermComplex.koszul ⊤ (.ofFn .inr)).koszul (Sum.elim (fun k => j (x (picked pick k))) ⊤)
            (.ofFn fun b => .inl (b, i b))).size (S.disjSum ∅) ≤ η * (D a).unit * X.μ ^ (#S + h)

variable (e) in
def Samples : Prop := ∀ d N : ℕ, ∃ h > 0, ∀ (s : ℕ) (α : Type) [Finite α], ∀ᶠ n : ℕ in atTop, ∃ B, ∀ ε > 0, ∃ δ > 0,
  ∀ X : Input e ((Fin h × Fin s) × Fin n) α d δ, Nonempty (Sampling X B ε (1 / n ^ N))

end SteinbergForms.Descent

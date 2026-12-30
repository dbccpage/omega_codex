import Gln.GaussianModel.MaassForms.RichFields.Mixture
import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.Operators

noncomputable section
namespace Maass.HardSubspace₂
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Finset Equiv
open scoped BigOperators
variable {K K' : Lin} [Tensor K] [Tensor K'] {R : ℕ}

def width {α : Type*} [Fintype α] (Q : Partition K α) (X : K.Sub Unit) : ℝ := rk X - ∑ a, rk (X ⊓ Q a)

def IsMixture {α : Type*} [Fintype α] (Q : Partition K α) (g : α → Op K) (f : Op K) : Prop := ∀ a, ∀ x ∈ Q a, f (x ()) = g a (x ())

structure Table (K : Lin) [Tensor K] (S₀ : Set Site) (R : ℕ) (α : Type) [Fintype α] (δ : ℝ) where
  (S P : Fin R → Set Site)
  S_off (j) : Disjoint S₀ (S j)
  P_off (i) : Disjoint S₀ (P i)
  S_S : Pairwise fun j j' => Disjoint (S j) (S j')
  P_P : Pairwise fun i i' => Disjoint (P i) (P i')
  S_P (j i) : Disjoint (S j) (P i)
  θ : Fin R → Fin R → (Op K)ˣ
  θ_on (i j) : On (S j ∪ P i) (θ i j).1.graph
  part : Fin R → Partition K α
  part_on (i) : (part i).In (On (P i))
  rk_part (i a) : rk (part i a) = (Fintype.card α : ℝ)⁻¹
  φ : Fin R → α → (Op K)ˣ
  φ_on (j a) : On (S j) (φ j a).1.graph
  near (i j) : ∃ f, IsMixture (part i) (fun a => φ j a) f ∧ ‖(θ i j).1 - f‖ ≤ δ

structure HardSubspace (K : Lin) [Tensor K] (A : ℕ) where
  (b L m R : ℕ)
  (η σ : ℝ)
  two_le_b : 2 ≤ b
  b_le_L : b ≤ L
  le_m : L ^ (A * b) ≤ m
  m_eq : ∃ e, m = 2 ^ e
  R_pos : 0 < R
  η_pos : 0 < η
  σ_pos : 0 < σ
  y : Fin R → Fin b × Fin b → Bool
  Q : Partition K (Perm (Fin R))
  U : K.Sub Unit
  S₀ : Set Site
  countable : S₀.Countable
  Q_on : Q.In (On S₀)
  U_on : On S₀ U
  spread (i) : ∃ B B' : Fin R → K.Sub Unit, (∀ j, On S₀ (B j) ∧ On S₀ (B' j) ∧ B j ≤ B' j ∧ B' j ≤ Q.map (· i) j) ∧
    univ.sup B ≤ U ∧ U ≤ univ.sup B' ∧ ∑ j, (rk (B' j) - rk (B j)) ≤ σ
  wide {Ω : Lin} [Tensor Ω] (e : SitedFieldEmbedding K Ω) (X : Ω.Sub Unit) : dist X (e U) ≤ η →
    σ / L ≤ 𝔼 i, ∑ p, width ((Q.image e.toEmb).map fun π => y (π i) p) X
  still {Ω : Lin} [Tensor Ω] (e : SitedFieldEmbedding K Ω) {α : Type} [Fintype α] (t : Table Ω S₀ R α (1 / L)) (Ψ : Op Ω) : Fintype.card α = m →
    IsMixture (Q.image e.toEmb) (fun π => (List.ofFn fun i => (t.θ i (π i)).1).prod) Ψ →
    A * Real.log L * dist (turn Ψ.graph (e U)) (e U) ≤ η

def HardSubspace.map {A} (h : HardSubspace K A) (e : SitedFieldEmbedding K K') : HardSubspace K' A where
  __ := h
  Q := h.Q.image e.toEmb
  U := e h.U
  Q_on := h.Q_on.emb e
  U_on := e.on h.U_on
  spread i := by
    obtain ⟨B, B', o, l, u, s⟩ := h.spread i
    refine ⟨fun j => e (B j), fun j => e (B' j), fun j => ⟨e.on (o j).1, e.on (o j).2.1, e.mono (o j).2.2.1, ?_⟩, ?_, ?_, by simpa using s⟩
    · have := e.mono (o j).2.2.2
      rw [Partition.map_apply, e.map_finsetSup] at this; rwa [Partition.map_apply]
    · simpa using e.mono l
    · simpa using e.mono u
  wide e' := h.wide (e'.comp e)
  still e' := h.still (e'.comp e)

def HardSubspaces (k : SubField K) : Prop := ∀ A, Nonempty (HardSubspace k.lin A)

theorem HardSubspaces.map [Complete K'] {k : SubField K} {k' : SubField K'} (h : HardSubspaces k) (e : SitedFieldEmbedding k.lin K')
    (l : ∀ ⦃ι : Type⦄ [Finite ι] (X : k.lin.Sub ι), k' (e X)) : HardSubspaces k' := by
  obtain ⟨i, -⟩ := k'.incl.exists_lift e (by simpa only [SubField.range_incl] using l)
  exact fun A => (h A).map (·.map i)

theorem HardSubspaces.mono [Complete K] {k k' : SubField K} (h : HardSubspaces k) (l : k ≤ k') : HardSubspaces k' :=
  h.map k.incl fun _ _ X => l (k.incl_mem X)

end Maass.HardSubspace₂

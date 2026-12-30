import Gln.GaussianModel.RankTwo.Algebraicity.Blinding.Defs
import Gln.GaussianModel.RankTwo.Algebraicity.DeFinetti.Defs
import Gln.GaussianModel.MaassForms.RichFields.UltraproductRepresentatives
import Gln.GaussianModel.MaassForms.RemoteFields.Point.Stacks

noncomputable section
namespace RankTwoForms.Hybrid.EigenvalueCorrelation.BlindTypicalPointUltraproduct
open GaussianFoundations GaussianFoundations.Galois Maass Algebraicity₂ Algebraicity₂.BlindNearClassOrthogonality Filter Topology

variable {N M Ω : Lin} [Tensor N] [Tensor M] [Tensor Ω] {m n : ℕ} {R : Set Site} {r r' : ℝ}

def gap (σ : SitedFieldEmbedding N Ω) (f : SitedFieldEmbedding M Ω) (Z Z' : M.Sub (Fin m × Fin n)) (b : N.Sub (Fin n)) : ℝ := rk (σ (b.right _) ⊓ f Z) - rk (σ (b.right _) ⊓ f Z')

def Bound (σ : SitedFieldEmbedding N Ω) (f : SitedFieldEmbedding M Ω) (Z Z' : M.Sub (Fin m × Fin n)) (R : Set Site) (r : ℝ) : Prop := ∀ b, On R b → gap σ f Z Z' b ≤ r

section
variable {I : Type} (𝒰 : Ultrafilter I) {N F Ω : I → Lin} [∀ i, Tensor (N i)] [∀ i, Tensor (F i)] [∀ i, Tensor (Ω i)]

theorem tendsto_gap (σ : ∀ i, SitedFieldEmbedding (N i) (Ω i)) (f : ∀ i, SitedFieldEmbedding (F i) (Ω i)) (Z Z' : ∀ i, (F i).Sub (Fin m × Fin n)) (b : ∀ i, (N i).Sub (Fin n)) [HasLim Z] [HasLim Z'] [HasLim b] :
    Tendsto (fun i => gap (σ i) (f i) (Z i) (Z' i) (b i)) 𝒰 (𝓝 (gap (.uprod 𝒰 σ) (.uprod 𝒰 f) (ulim 𝒰 Z) (ulim 𝒰 Z') (ulim 𝒰 b))) := by
  have (Z : ∀ i, (F i).Sub (Fin m × Fin n)) [HasLim Z] := tendsto_rk_ultralimit 𝒰 fun i => (σ i (b i)).right (Fin m) ⊓ f i (Z i)
  simpa [gap] using (this Z).sub (this Z')

variable {σ : ∀ i, SitedFieldEmbedding (N i) (Ω i)}

protected theorem Bound.ulim [∀ i, Complete (N i)] {f : ∀ i, SitedFieldEmbedding M (Ω i)} {Z Z' : M.Sub (Fin m × Fin n)} (h : ∀ i, Bound (σ i) (f i) Z Z' R r) :
    Bound (.uprod 𝒰 σ) (.ulim 𝒰 f) Z Z' R r := fun b o => by
  obtain ⟨b, _, ob, rfl⟩ := exists_ultralimit_on o
  simpa [gap] using le_of_tendsto' (tendsto_gap 𝒰 σ f (fun _ => Z) (fun _ => Z') b) fun i => h i _ (ob i)

variable {𝒰} in
theorem Bound.eventually {f : ∀ i, SitedFieldEmbedding (F i) (Ω i)} {Z Z' : ∀ i, (F i).Sub (Fin m × Fin n)} [HasLim Z] [HasLim Z']
    (h : Bound (.uprod 𝒰 σ) (.uprod 𝒰 f) (ulim 𝒰 Z) (ulim 𝒰 Z') Rᶜ r) (c : R.Countable) (l : r < r') : ∀ᶠ i in 𝒰, Bound (σ i) (f i) (Z i) (Z' i) Rᶜ r' := by
  obtain ⟨S, s, z⟩ := HasLim.exists_on Z; obtain ⟨S', s', z'⟩ := HasLim.exists_on Z'
  replace s := (s.union s').union c
  obtain ⟨u, inj, new⟩ := Site.exists_new ℕ s
  have (i : I) : ∃ b, On Rᶜ b ∧ On (S ∪ S' ∪ R ∪ .range u) b ∧ (gap (σ i) (f i) (Z i) (Z' i) b ≤ r' → Bound (σ i) (f i) (Z i) (Z' i) Rᶜ r') := by
    by_cases k : Bound (σ i) (f i) (Z i) (Z' i) Rᶜ r'; · exact ⟨⊤, by simp [k]⟩
    obtain ⟨b, o, k⟩ := not_forall₂.1 k
    obtain ⟨T, t, d, ob⟩ := exists_on_union (S ∪ S' ∪ R) b
    obtain ⟨g, fix, into⟩ := Remote.exists_perm_into s t (Set.infinite_range_of_injective inj) d (Set.disjoint_right.2 (Set.forall_mem_range.2 new))
    refine ⟨perm g b, ?_, On.mono (On.image ob g) (by rw [Set.image_union, Site.image_of_fix fix]; gcongr), fun l => (k (l.trans_eq' ?_)).elim⟩
    · simpa [g.image_compl, Site.image_of_fix fun x m => fix x (.inr m)] using On.image o g
    conv_lhs => rw [← On.fixed (On.inl (On.inl (z i))) fix, ← On.fixed (On.inl (On.inr (z' i))) fix]
    simp only [gap, ← Lax.map_right, SitedFieldEmbedding.map_perm, ← Hom.map_inf, Emb.rk_eq]
  choose b o ob k using this
  have := HasLim.of_on (s.union (Set.countable_range u)) ob
  exact ((tendsto_gap 𝒰 σ f Z Z' b).eventually_le_const ((h _ (on_ultralimit (.of_forall o))).trans_lt l)).mono k

end

variable {K N C M : Ground} {j : K.Hom N} {e : K.Hom M}

def Mimics (τ : C.Hom M) (p : Pair j e) : Prop := ∀ V W ε, ε < p.inner V W → ∀ ⦃m n⦄ ⦃Z : K.k.Sub (Fin m × Fin n)⦄ ⦃Z' R r⦄, Set.Countable R →
  Bound τ.emb (.id _) (e.emb Z) Z' Rᶜ r → ∀ b, On Rᶜ b → ∀ r' > r, ∃ q : Pair j e, ε ≤ q.inner V W ∧ gap q.left.emb q.right.emb (e.emb Z) Z' b ≤ r'

def Typical (p : Pair j e) : Prop := ∀ ⦃C : Ground⦄ (i : K.Hom C) (τ : C.Hom M), τ.comp i = e → IsClosure (⊤ : SubField C.k) ⊤ → Mimics τ p

def IsLimit (Q : Residue e) : Prop := ∀ ⦃m n⦄ (Z Z' : M.k.Sub (Fin m × Fin n)) R r,
  (∀ (N : Ground) (j : K.Hom N) (p : Pair j e), Typical p → Bound p.left.emb p.right.emb Z Z' R r) → Bound Q.near.emb Q.far.emb Z Z' R r

protected theorem IsLimit.uprod {I : Type} (𝒰 : Ultrafilter I) {Q : I → Residue e} (h : ∀ i, IsLimit (Q i)) : IsLimit (.uprod 𝒰 Q) :=
  fun _ _ Z Z' R r k => .ulim 𝒰 fun i => h i Z Z' R r k

end RankTwoForms.Hybrid.EigenvalueCorrelation.BlindTypicalPointUltraproduct

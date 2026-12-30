import Gln.GaussianModel.Foundations.Statement.Nullstellensatz.Types

noncomputable section
namespace GaussianFoundations.Nullstellensatz
open Galois Equiv Filter Topology

variable {I ι : Type} [Finite ι] {𝒰 : Ultrafilter I} {K K' : I → Lin} {L Ω Ω' : Lin}

theorem exists_fUltra (𝒰 : Ultrafilter I) [Unbounded (𝒰 : Filter I)] (K : I → Lin) [∀ i, Tensor (K i)] :
    ∃ (Ω : Lin) (_ : Tensor Ω) (_ : Complete Ω) (Λ : SitedUltraproduct 𝒰 K Ω), Λ.Termwise :=
  let ⟨Ω, t, Λ, h⟩ := UltraOn.exists_tensor 𝒰 (.supported K)
  ⟨Ω, t, Λ.complete Families.closed_supported, Λ, h⟩

variable [∀ i, Sited (K i)] [∀ i, Sited (K' i)] [Sited L] [Sited Ω] [Sited Ω']

theorem supported_of_on {X : ∀ i, (K i).Sub ι} {S : Set Site} (c : S.Countable) (h : ∀ i, On S (X i)) : Families.supported K X := ⟨S, c, h⟩

theorem supported_fEmb (σ : ∀ i, SitedFieldEmbedding (K i) (K' i)) {X : ∀ i, (K i).Sub ι} (h : Families.supported K X) :
    Families.supported K' fun i => σ i (X i) :=
  let ⟨S, c, o⟩ := h; ⟨S, c, fun i => (σ i).on (o i)⟩

namespace SitedUltraproduct
variable (Λ : SitedUltraproduct 𝒰 K Ω) [Λ.Termwise] (Λ' : SitedUltraproduct 𝒰 K' Ω') [Λ'.Termwise]

def into (σ : ∀ i, SitedFieldEmbedding L (K i)) : SitedFieldEmbedding L Ω :=
  ⟨Λ.limEmb (fun i => (σ i).toEmb) fun X => supported_fEmb σ (Families.supported_const X),
    fun g X => by simpa using Λ.lim_perm g (supported_fEmb σ (Families.supported_const X))⟩

theorem into_apply (σ : ∀ i, SitedFieldEmbedding L (K i)) (X : L.Sub ι) : Λ.into σ X = Λ.lim fun i => σ i X := rfl

def diagonal (Λ : SitedUltraproduct 𝒰 (fun _ => L) Ω) [Λ.Termwise] : SitedFieldEmbedding L Ω := Λ.into fun _ => .id L

theorem diagonal_apply (Λ : SitedUltraproduct 𝒰 (fun _ => L) Ω) [Λ.Termwise] (X : L.Sub ι) : Λ.diagonal X = Λ.lim fun _ => X := rfl

theorem exists_fEmb (σ : ∀ i, SitedFieldEmbedding (K i) (K' i)) : ∃ τ : SitedFieldEmbedding Ω Ω', ∀ {ι : Type} [Finite ι] {X : ∀ i, (K i).Sub ι},
    Families.supported K X → τ (Λ.lim X) = Λ'.lim fun i => σ i (X i) := by
  obtain ⟨τ, h⟩ := Λ.exists_emb Λ' (fun i => (σ i).toEmb) (supported_fEmb σ)
  refine ⟨⟨τ, fun g X => ?_⟩, h⟩
  obtain ⟨X, p, rfl⟩ := Λ.surjective X
  rw [← Λ.lim_perm g p, h (Families.perm_mem _ g p), h p, ← Λ'.lim_perm g (supported_fEmb σ p)]; simp

def fEmb (σ : ∀ i, SitedFieldEmbedding (K i) (K' i)) : SitedFieldEmbedding Ω Ω' := (Λ.exists_fEmb Λ' σ).choose

theorem fEmb_lim (σ : ∀ i, SitedFieldEmbedding (K i) (K' i)) {X : ∀ i, (K i).Sub ι} (h : Families.supported K X) :
    Λ.fEmb Λ' σ (Λ.lim X) = Λ'.lim fun i => σ i (X i) := (Λ.exists_fEmb Λ' σ).choose_spec h

end SitedUltraproduct
end GaussianFoundations.Nullstellensatz

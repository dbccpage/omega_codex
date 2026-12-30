import Gln.GaussianModel.MaassForms.Curve.IsomorphicFrames
import Gln.GaussianModel.MaassForms.Descent.Hypotheses

namespace Maass.Descent
open GaussianFoundations GaussianFoundations.Galois Filter Topology

def NearFrame {Ω : Lin} [Tensor Ω] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] (T : Frame Ω G P) (x : P) (s : Finset (Profile G))
    (δ : ℝ) (N : Ω.Sub Unit) (K : Profile G → Ω.Sub Unit) : Prop :=
  NearIso ⊤ δ N (fun ψ : s => K ψ) (T.K 0) fun ψ => T.K (ψ.1.about x)

class NearFrames : Prop where
  near {G : HaarGroup} (S : Scene G) {T} (s : Finset (Profile G)) {δ : ℝ} : T ∈ S.v.frames → 0 < T.width → 0 < δ →
    ∃ ε > 0, ∃ s' : Finset (Profile G), ∀ (N A : S.Ω.Sub Unit) (K : Profile G → S.Ω.Sub Unit), IsComplete T.width ε N A →
      (∀ ψ ∈ s', IsKernel T.width ε N A (S.ord ψ) (K ψ)) → NearFrame T S.x s δ N K
  generate {G : HaarGroup} (S : Scene G) {k F : SubField S.Ω} {ι : Type} [Finite ι] {B : S.Ω.Sub ι} : k.Rich → k ≤ F → k ≤ S.v.const →
    (∀ w > 0, ∀ ε > 0, ∀ s : Finset (Profile G), ∃ N A : S.Ω.Sub Unit, k N ∧ F A ∧ old k A ∧ IsComplete w ε N A ∧
      ∀ ψ ∈ s, ∃ K, k K ∧ IsKernel w ε N A (S.ord ψ) K) →
    (∀ ε > 0, ∃ᶠ g in farAt G S.x, ∃ b, k b ∧ dist (S.v.val (g • S.x) B) b ≤ ε) → F B

class ExactFrames : Prop where
  exists_copy {Ω k₀ : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] [Tensor k₀] [Complete k₀] [IsRich k₀] {G : HaarGroup} {P : Type} [MulAction G P]
    [Points G P] {C : Curve Ω G P} {T} (j : SitedFieldEmbedding k₀ Ω) (x : P) : T ∈ C.frames → 0 < T.width →
    (∀ s, ∀ δ > 0, ∃ (N : k₀.Sub Unit) (K : Profile G → k₀.Sub Unit), (∀ ψ, K ψ ≤ N) ∧ NearFrame T x s δ (j N) fun ψ => j (K ψ)) →
      ∃ U, T.IsCopy U ∧ U.Over j.range x
  image {Ω Ω' k₀ : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] [Tensor Ω'] [Complete Ω'] [IsRich Ω'] [Tensor k₀] [Complete k₀] [IsRich k₀]
    {G : HaarGroup} {P P' : Type} [MulAction G P] [Points G P] [MulAction G P'] [Points G P'] {C : Curve Ω G P} {C' : Curve Ω' G P'} {T T'}
    (j : SitedFieldEmbedding k₀ Ω) (j' : SitedFieldEmbedding k₀ Ω') (x : P) (x' : P') (e : G ≃ₜ* G) {t : ℝ} (p : 0 < t) {U : Profile G → k₀.Sub Unit} :
    T ∈ C.frames → T' ∈ C'.frames → 0 < T.width → T'.width = (HaarGroup.Level.ofEquiv e t p).scale * T.width →
    (∀ s s', ∀ δ > 0, ∃ (N : k₀.Sub Unit) (K : Profile G → k₀.Sub Unit), (∀ ψ, K ψ ≤ N) ∧
      (NearFrame T x s δ (j N) fun ψ => j (K ((HaarGroup.Level.ofEquiv e t p).profile ψ))) ∧ NearFrame T' x' s' δ (j' N) fun ψ => j' (K ψ)) →
    (∀ ψ, T.K (ψ.about x) = j (U ψ)) →
      ∃ U', T'.IsCopy U' ∧ U'.sites = T.sites ∧ ∀ ψ, U'.K (((HaarGroup.Level.ofEquiv e t p).profile ψ).about x') = j' (U ψ)

end Maass.Descent

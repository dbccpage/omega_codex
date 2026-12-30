import Gln.GaussianModel.SteinbergForms.Frames.JetSystems.NearlyFrame
import Gln.GaussianModel.SteinbergForms.Frames.ThickPoints.Main
import Gln.GaussianModel.SteinbergForms.Variety.NearlyRational

namespace SteinbergForms.Functions.Realisation.Obeys
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Cell

variable {G : DimGroup} {Φ : Type} [Group Φ] [TopologicalSpace Φ] {E Fn : Lin} [Tensor E] [Complete E] [Tensor Fn] [Complete Fn]
  {𝓕 : Functions G Φ E Fn} [IsRich E] {𝒯 : Set (Fn.Sub Unit)} {ρ : 𝓕.Realisation} {κ ε : ℝ} (h : ρ.Obeys 𝒯) (p : 0 < κ) (w : ρ.v.HasWronskians κ)
include h p w

theorem exists_nearIso {I J : Type} [Finite I] [Finite J] {σ : I → 𝓕.Realisation} {τ : I → Scaling G} (k : ∀ i, (σ i).Obeys 𝒯)
    (w' : ∀ i, (σ i).v.HasWronskians κ) (a : ∀ i, ρ.Agrees (σ i) (τ i)) (aut : ∀ i g, (τ i).aut (ρ.aut g) = (σ i).aut g)
    {T : ∀ i, Frame (σ i).Ω G (σ i).P} (m : ∀ i, T i ∈ (σ i).v.frames ∧ (T i).width = (τ i).scale) {ψ : J → Cell G}
    (low : ∀ j, ρ.S.bound • (ψ j).peak ≤ 1) (low' : ∀ i j, (σ i).S.bound • (ψ j).peak ≤ 1) (e : 0 < ε) :
    ∃ (N : _) (A : J → Fn.Sub Unit), 𝓕.const.range N ∧ (∀ j, A j ≤ N) ∧ ∀ i,
      NearIso (σ i).v.const ε (T i).space (fun j => (T i).K (σ i).v.pt ((τ i).app (ψ j))) ((σ i).emb N) fun j => (σ i).emb (A j) := by
  let 𝒜 : 𝓕.Atlas (Option I) := ⟨Option.rec ρ σ, Option.rec 1 τ, none, rfl, Option.rec h.agrees_self a, Option.rec (fun _ => rfl) aut, p, h.balls,
    Option.rec h.rates fun i => (k i).rates, Option.rec h.corrects fun i => (k i).corrects, Option.rec w w'⟩
  obtain ⟨U, u⟩ := ρ.v.exists_frame Width.pos_one
  obtain ⟨N, A, n, le, near⟩ := 𝒜.exists_nearIso (T := Option.rec U T) (ψ := ψ) (Option.rec u m) (Option.rec low low') e
  exact ⟨N, A, n, le, fun i => near (some i)⟩

theorem nearFrames (R : ρ.v.RationalField Φ) (const : ∀ X : E.Sub Unit, R.const (ρ.emb (𝓕.const X))) (field : ∀ X : Fn.Sub Unit, R.field (ρ.emb X))
    (act : ∀ φ (X : Fn.Sub Unit), R.act φ (ρ.emb X) = ρ.emb (𝓕.act φ X)) (scale : ∀ φ, (R.scaling φ).scale = (𝓕.scaling φ).scale)
    (aut : ∀ φ g, (R.scaling φ).aut (ρ.aut g) = ρ.aut ((𝓕.scaling φ).aut g)) : R.NearFrames := by
  choose T m using fun φ => ρ.v.exists_frame (R.scaling φ).scale_pos
  have agrees φ : ρ.Agrees (ρ.conj φ) (R.scaling φ) := by
    obtain ⟨τ, s, a, k⟩ := h.agrees_conj φ
    rwa [show τ = R.scaling φ from Scaling.ext (s.trans (scale φ).symm) (DFunLike.ext _ _ (ρ.aut.surjective.forall.2 fun g => (a g).trans (aut φ g).symm))] at k
  refine ⟨1, T, by simpa using m, _, thin_peak_le (Width.pos_one.smul (inv_pos.2 ρ.S.bound_pos)), fun t _ ψ small ε e => ?_⟩
  have low j : ρ.S.bound • (ψ j).peak ≤ 1 := fun i => (le_inv_mul_iff₀ ρ.S.bound_pos).1 (small j i)
  obtain ⟨_, A, ⟨N, -, rfl⟩, le, near⟩ := h.exists_nearIso p w (fun φ : t => h.conj φ) (fun _ => w) (fun φ => agrees φ) (fun φ => aut φ)
    (T := fun φ => T φ) (fun φ => m φ) low (fun _ => low) e
  exact ⟨_, fun j => ρ.emb (A j), const N, fun j => ⟨field _, ρ.emb.mono (le j)⟩, fun φ i => by simpa only [act] using! near ⟨φ, i⟩⟩

end SteinbergForms.Functions.Realisation.Obeys

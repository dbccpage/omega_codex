import Gln.GaussianModel.FormsAsCovers.NearClass.RealPlaces.CuspWeights
import Gln.GaussianModel.FormsAsCovers.NearClass.RealPlaces.Thom

namespace FormsAsCovers.Near.Copy
open Grand Filter Topology NumberField Infinity Arch
open Grand.Limit hiding Tame
open FormsAsCovers.Graph (Pair IsDivisor IsGauss)
open FormsAsCovers.Tests.Flat (IsUnits std)
open FormsAsCovers.Tests.Global (frames mark span)
open FormsAsCovers.Tests.Cusp (IsTame weight)
open scoped ContDiff Classical

variable {n j N d : ℕ} {P : Type} [Divisors P] [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] {pr : P → Pair n} {W D : P → ℝ} {ε δ : ℝ}
  {t l : Fin (frank n) → Fin n → ℤ}

variable (N) in
theorem exists_cusp_parts [NeZero N] (pδ : 0 < δ) (pε : 0 < ε) : ∃ η > 0,
    ∀ {ι : GL (Fin (frank n)) ℂ ≃ₜ* GL (Fin (frank n)) (mixedEmbedding.mixedSpace (Fld n))} {v}, (∀ g i j, (ι g i j).2 v = g i j) → ∀ {φ χ},
    IsTame N φ → (∀ D ∈ Capelli.envelope (frank n), ∃ ψ, Capelli.Takes ι D φ ψ ∧ Grand.Cusp.Decays ψ) → ContDiff ℝ ∞ χ → (∀ σ, χ σ ≠ 0 → |σ| < η) →
      ∃ f : Parts n δ, (∀ i y, f.w i y ≠ 0 → n * dist y std ≤ min δ ε) ∧
        ∀ x ∈ frames n, HasSum (fun i => f.c i * push (mark N (f.h i).1) (f.w i) (span N x)) (weight N φ χ (span N x)) :=
  (exists_parts n N (lt_min pδ pε)).imp fun _ => .imp_right fun parts _ _ e _ _ tame decays smooth narrow =>
    let ⟨f, sum⟩ := parts _ (isRapid_weight e tame decays smooth (.of_support_subset_isCompact isCompact_Icc fun σ m => abs_le.1 (narrow σ m).le))
      fun _ ne => narrow _ (Tests.Cusp.support_weight ne)
    ⟨{ f with support := fun i y ne => (le_min_iff.1 (f.support i y ne)).1 }, f.support, sum⟩

def Tubes.GivesNear (T : Tubes j N d pr W D ε δ t l) (Θ : Tests.Poly (Many n P j)) : Prop :=
  ∀ (f : Parts n δ) {Y} (hY : IsWhole Y) (s C : ℕ) (K : ℝ), ∀ᶠ H in Polar.large P, ∀ F : Norm.Setup Y, F.z = (fun p => (pr p).chain.z) → F.H = H → F.C = C →
    ∀ {k m : ℕ} {κ : Type} [Fintype κ] {A : Norm.Atlas k F.toFibre} {τ} {u : κ → P → ℝ}, IsDivisor τ → W ≤ τ → D ∈ F.Tame → (∀ k, u k ∈ F.Tame) →
      Expansion A m τ W D u ((T.copies f hY s).patches Θ) → ∃ B ζ, IsNear F τ W D u ((T.copies f hY s).patches Θ) K B ζ

theorem exists_true [IsGauss (Fld n)] {i : 𝓞 (Fld n)} (hi : i * i = -1) (two : fdeg n = 2) (U : IsUnits fun p => (pr p).chain) {y : ℝ} (py : 0 < y)
    (good : ∀ p, pr p ∈ Pole.good n y) : ∃ K t l, IsBases i K t l ∧ ∀ᶠ N in atTop, ∀ᶠ j in atTop, ∀ᶠ ε in 𝓝[>] 0, ∃ δ > 0, ∃ d ≠ 0, ∃ M ≥ 0,
      ∀ W D, IsConvex (-W) → IsQuarter pr N d M W → IsDivisor D → 0 ≤ D → D ≤ W ⊔ 0 → ∃ (T : Tubes j N d pr W D ε δ t l) (u : Thom.Slot (frank n) → (whole (Many n P j)).Div),
        (∀ s h p b x, Sees K N pr ε h p b x → (u s).1 (h, p) = (pr p).chain.z * slot s (Polar.move (.of (toComplex K h.1.1.1)) 1 x)) ∧
        (∃ c, ∀ q : Many n P j, max |T.data.ξ q - (u (.inl false)).1 q| |T.data.η q - (u (.inl true)).1 q| ≤ c * (q.1.size ^ j * (pr q.2).chain.z)) ∧
        letI Θ := Thom.thomPoly (Thom.slots fun s => MvPolynomial.X (R := ℝ) (u s).1)
        IsThom (whole _) (frank n) (fun q : Many n P j => q.1.size ^ j * (pr q.2).chain.z) (u (.inl false)) (u (.inl true)) Θ ∧ T.GivesNear Θ := by
  obtain ⟨K, t, l, rot, pair, ages⟩ := Pole.exists_bases hi two
  obtain ⟨N₀, tubes⟩ := exists_tubes hi two ⟨rot, pair, ages⟩ U py good
  obtain ⟨N₁, r, pos, thom⟩ := exists_thom hi U rot
  refine ⟨K, t, l, ⟨rot, pair, ages⟩, ?_⟩
  filter_upwards [eventually_gt_atTop N₀, eventually_gt_atTop N₁] with N a b
  filter_upwards [tubes, thom N b] with j tubes thom
  filter_upwards [tubes, Ioc_mem_nhdsGT pos] with ε tubes small
  obtain ⟨δ, pδ, d, nd, M, pM, tubes⟩ := tubes N a
  refine ⟨δ, pδ, d, nd, M, pM, fun W D concavity under dD pD le => ?_⟩
  obtain ⟨T⟩ := tubes W D (concavity.isDivisor.neg.congr (by simp)) under dD pD le
  obtain ⟨u, values, ⟨c, close⟩, thom⟩ := thom ε small.2 T
  exact ⟨T, u, values, ⟨c, close⟩, thom, fun f _ hY => T.exists_near f hY U concavity (isWhole.div.1 (u _).2) (isWhole.div.1 (u _).2) close thom⟩

end FormsAsCovers.Near.Copy

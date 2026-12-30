import Gln.GaussianModel.SteinbergForms.Canonical.RationalModel.Cox.Defs
import Gln.GaussianModel.SteinbergForms.FilledFibre.Restriction.Main

namespace SteinbergForms.Filling.Stokes

open GaussianFoundations Maass RankTwoForms ValuedField MeasureTheory Filter Set
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Setting Pt)

variable [SteinbergRankThree.Datum] {σ : Scale} {K K' : Lin} [Tensor K] [ValuedField K] [AdicField σ K] [Tensor K'] [ValuedField K'] {m j : ℕ} {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L : Setting K (m + 1) Γ G} [m.AtLeastTwo] {X : Region L} {lab : Set (Fin (m + 1) → ℚ_[ℓ]) → Set G}

theorem Region.Restriction.Bounds.hasScheme {Y : Fibre (m + 1) K'} {ρ : X.Restriction Y} {pt Z} (h : ρ.Bounds pt) (big : (10 * (m + 1)) ^ 6 ≤ ℓ)
    (kind : ∀ y ∈ X.A.set 0, Cover.Points.HasKind j y) (col : Colouring L lab) (z : ∀ᶠ y in Y.gauss.mean.ae, side lab j (Z y) ∈ pt y) : Y.HasScheme Z (ℓ ^ j) := by
  intro S c
  obtain ⟨B, γ, φ, δ, pos, pw, part, ideal, mono⟩ := X.exists_cut c big kind col
  let f : X.B →+* Y.Germ := (X.annulus (Y := fun _ => Y) fun _ => ρ).germ 0
  refine ⟨B, γ, f.comp φ, δ, pos, fun s => Y.germs_anti subset_union_right (h.germs (part s).choose_spec), (congrArg f pw).trans (Germ.coe_eq.2 (ρ.res_power δ)),
    fun {p t w s} m => ⟨h.mem_sec (c := c) (std_mem _) (by simpa using ideal p 0 w s (γ.ideal_anti p w zero_le m)), h.low z (by positivity) (ideal _ _ _ _ m)⟩, fun e => ?_⟩
  obtain ⟨u, e, a, b⟩ := mono e
  exact ⟨u.map f.toMonoidHom, congrArg f e, h.mem_sec (gap_mem _) a, h.mem_sec (neg_mem (gap_mem _)) b⟩

theorem Passage.hasScheme [IsTopologicalGroup G] [WeaklyLocallyCompactSpace G] [SigmaCompactSpace G] {𝒦 : Ultrafilter ℕ} {S : Shared L} {B : Fin 2 → Built 𝒦 S}
    (p : Passage B X) (big : (10 * (m + 1)) ^ 6 ≤ ℓ) (kind : ∀ y ∈ X.A.set 0, Cover.Points.HasKind j y) (col : Colouring L lab) (i) :
    (B i).fibre.HasScheme (fun y => sideOf j lab ((B i).place y)) (ℓ ^ j) := (p.bounds i).hasScheme big kind col (.of_forall fun _ => side_mem _)

end SteinbergForms.Filling.Stokes

import Gln.GaussianModel.SteinbergForms.Crossing.Vectors.PathPermutation
import Gln.GaussianModel.SteinbergForms.Crossing.Sections.PairingLimit

noncomputable section
namespace SteinbergForms.Sections.Mapping
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Filter Topology Filling Lifting

variable [SteinbergRankThree.Datum] {K : Lin} [Tensor K] [ValuedField K] [HasRationals K] {n : ℕ} [n.AtLeastTwo] {G : DimGroup} {Ω : Lin} [Tensor Ω] [Complete Ω] {P : Type}
  [MulAction G P] {V : Variety Ω G P} {F : V.Ground} {Y : Fibre n K} {μ : Mapping G Y}

structure Over.Pairing (o : μ.Over F) (𝒰 : Ultrafilter ℕ) (e : G → ℝ) (Z : Bool → Y.Pt → Bool) (q : Bool → ℕ) [∀ c, NeZero (q c)] (D : Bool → Filling.Divisor n) (x : ℝ) where
  {S U W : Bool → Set Site}
  {L : ℕ}
  A (c : Bool) : Acting (S c) (q c) Y (Z c)
  ℓ (c : Bool) : Line F (W c)
  room (c : Bool) : Room (S c) (U c) (W c) Y
  three : 2 < n
  wide (c : Bool) : μ.Wide (D c)
  long : max n (2 * G.m) < L
  π : Equiv.Perm Site
  countableNonfixed : {s | π s ≠ s}.Countable
  fix (c : Bool) : ∀ s ∈ (S c)ᶜ ∪ W c, π s = s
  away : Disjoint Y.sites (π '' Y.sites)
  apart : Disjoint ((S true)ᶜ ∪ W true) ((S false)ᶜ ∪ W false)
  R : Field.Frames.Box fun c => ((A c).frames (wide c).ample).moved (cond c 1 π)
  big : ℝ
  z : (Bool → ℕ → Cell G) → ℝ
  two (β : Bool → ℕ → Cell G) (slim : ∀ c t, Cyc.FitsUnitWidthFrames V (β c t) ∧ Cyc.FitsUnitWidthFrames V (β c t).star) (fix : ∀ c, ∀ s ∈ W c, cond c 1 π s = s) :
    letI p (c) := (o.path (A c) (ℓ c) (room c) three (wide c) long (slim c)).moved fun s m => fix c s ((ℓ c).sites_path (β c) (L + 1) m)
    R.Two 𝒰 e big (p true) (p false) (z β)
  tendsto : Tendsto (fun β => z β / ∏ c, (ℓ c).scale (β c) L) (Filter.pi fun _ => nested G.thin) (𝓝 x)

end SteinbergForms.Sections.Mapping

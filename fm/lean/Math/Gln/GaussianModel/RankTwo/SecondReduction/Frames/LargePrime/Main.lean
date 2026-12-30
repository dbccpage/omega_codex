import Gln.GaussianModel.RankTwo.SecondReduction.Frames.LargePrime.BoundedFrames
import Gln.GaussianModel.RankTwo.SecondReduction.Frames.Main
import Gln.GaussianModel.RankTwo.Points.RandomPoints.HaarLaw
import Gln.GaussianModel.RankTwo.SecondReduction.LeafDensity.Main

noncomputable section
namespace RankTwoForms.Integers
open GaussianFoundations GaussianFoundations.Galois Maass Planes Points Frames ValuedField Filter
open RankTwoForms.Integers.Dense (plain)

variable {τ : Scale} {L Ω : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {F : Far W} [F.Principal]

def _root_.RankTwoForms.Points.Far.IsMixed (F : Far W) (Y : Rules W) : Prop := ∀ ⦃α : Type⦄ [Fintype α] [F.Principal] ⦃p : α → Equiv.Perm Site⦄,
  (Pairwise fun a b => Disjoint (p a '' Y.sites) (p b '' Y.sites)) → ∀ m {T : Set Site}, T.Countable →
    ∃ Λ : Levels W, Disjoint T Λ.sites ∧ (∀ a, Disjoint Λ.sites (p a '' Y.sites)) ∧ Dense.Mixed Λ (plain F Y p m) (1 / 2 ^ Fintype.card α)

def _root_.RankTwoForms.Points.Far.LongDense (F : Far W) (Y : Rules W) : Prop := F.IsMixed Y ∧ ∃ᶠ s in F.subsequenceFilter, s.far.IsMixed Y

theorem typical_longDense [HasCopies L] (Y : Coordinate W) {Θ : Theta L} (Q : Square Θ) [Q.Crossings] [Q.Pointwise] [Q.Taylor] [Q.HasMembers Y]
    [Points.Levels.Reciprocal Θ Y.toRules] (same : ∀ p, Θ.primes.div p = W.primes.div p) : ∀ᶠ F in typicalFar W, F.LongDense Y.toRules :=
  have ⟨Λ, _⟩ := Levels.exists_fresh (W := W) Set.countable_empty
  have h : ∀ᶠ F in typicalFar W, F.IsMixed Y.toRules := (Dense.typical_allMixed Λ Y Q same).mono fun _ h _ _ _ _ => Dense.AllMixed.exists h
  h.and ((Far.typical_subsequenceFilter h).mono fun _ => Eventually.frequently)

def _root_.RankTwoForms.Planes.Frame.HasPolys (Ψ : Frame W (.N τ)) : Prop := ∀ (F : Far W) [Countable F.I], ∃ P : F.Polys, P.frame = Ψ

section
variable {Y : Rules W} {α : Type} [Fintype α] {p : α → Equiv.Perm Site} (d : Pairwise fun a b => Disjoint (p a '' Y.sites) (p b '' Y.sites)) (m : α → Member)
  {Ψ : Frame W (.N τ)} (polys : Ψ.HasPolys) (off : Disjoint Ψ.sites (⋃ a, p a '' Y.sites))
include d polys off

theorem Frames.sameShares_of_countable [Countable F.I] (h : F.IsMixed Y) : SameShares F Y p m Ψ := fun k _ ε e => by
  obtain ⟨P, rfl⟩ := polys F
  obtain ⟨Λ, new, fresh, h⟩ := h d m P.low.countable
  have one : ∀ᶠ i in F.𝒰, ¬((F.q i : ℕ) : ℤ) ∣ (1 : F.I → ℤ) i := .of_forall fun i h => (F.prime_q i).not_dvd_one (Int.natCast_dvd_natCast.1 h)
  filter_upwards [Dense.mirrors new (Dense.isPlain_plain (F := F) d (fun a => (P.sites_frame ▸ Set.disjoint_iUnion_right.1 off a).union_left (fresh a)) m)
    h 1 one k e] with n h
  filter_upwards [h, eventually_ge_atTop n] with k h fit
  filter_upwards [h, eventually_gt_atTop 0] with l h pos
  rwa [← relations_low d m off P rfl one (evenly_nonneg n l) (by simpa [mass_evenly _ pos]), P.sites_frame, ← funext₂ (fixed_eq (F := F))]

theorem Frames.isDense_plain (h : F.LongDense Y) (P : F.PrimePolys Ψ) :
    IsDense P.row F.gauss F.w F.plane ⊤ (plain F Y p m) fun g k => plain F Y p m (F.fixed g k) := by
  have o (z) : On P.sitesᶜ (plain F Y p m z) := P.sites_eq ▸ On.compl (on_plain m z) off
  obtain ⟨Λ, -, fresh, mixed⟩ := h.1 d m Set.countable_empty
  have k := Dense.isPlain_plain (F := F) d fresh m
  refine ⟨Class.top _, .of_on countable_sites (on_plain m), o, fun _ _ => o _, by simpa only [fixed_eq] using continuous_plain m, fun t z ε e => ?_,
    agree (Dense.sameExponents F.plane_law k.1 k.off k.off countable_sites (on_plain m) k.rk_eq k.longRows mixed) k.1 _⟩
  filter_upwards [sameShares_of_subsequenceFilter d m off (h.2.mono fun s => sameShares_of_countable (F := s.far) d m polys off) (t + 1) (by positivity) ε e] with n h
  filter_upwards [h, eventually_ge_atTop n] with k h fit
  filter_upwards [h, eventually_gt_atTop 0] with l h pos
  simp only [fixed_eq]
  rw [relations_prime d m off P (evenly_nonneg n l) (by simpa [mass_evenly _ pos]), P.sites_eq]
  exact h.mono fun R h θ q M Y a b c => h θ q M Y a b ((twist_le_twist (by simp) le_rfl).trans c)

end

variable {Y : Coordinate W} {R : S.Realises Y} (N : Piece S)

theorem Piece.isDense {f} (h : F.LongDense Y.toRules) (E : F.Embeds R f) (hw : (F.sample R f).IsGeneric F.w) (hg : (F.sample R f).IsGeneric F.gauss)
    {Ψ : Frame W (.N τ)} (polys : Ψ.HasPolys) (off : Disjoint Ψ.sites (⋃ a, N.copy a '' S.sites)) (P : F.PrimePolys Ψ) : N.IsDense Y f P := by
  have d := R.sites_eq ▸ N.apart
  have o {X : S.const.lin.Sub Unit} (h) : On P.sitesᶜ X := P.sites_eq ▸ On.compl h off
  have := (isDense_plain d N.member polys (R.sites_eq ▸ off) h P).piece P.scaled (tame _ E hw hg d (o N.on_C)) (tame _ E hw hg d (o N.on_C')) (f.mono N.le)
  simp only [fixed_eq] at this; exact this

theorem Piece.hasFrames [HasCopies L] {Θ : Theta L} {Q : Square Θ} [Q.Crossings] [Q.HasMembers Y] {Φ : HugePrime Q W} [Φ.Bounds] {f}
    (fin : Y.sites.Finite) (h : Φ.toFar.LongDense Y.toRules) (E : Φ.toFar.Embeds R f) (hw : (Φ.toFar.sample R f).IsGeneric Φ.toFar.w)
    (hg : (Φ.toFar.sample R f).IsGeneric Φ.toFar.gauss) : N.HasFrames Y f Φ.finite.mods := N.hasFrames_of_dense fin E fun T t => by
  obtain ⟨Ψ, d, polys⟩ := Far.exists_frame_polys (W := W) (t.union (R.sites_eq ▸ countable_sites (Y := Y.toRules) (p := N.copy) : (⋃ a, N.copy a '' S.sites).Countable))
  obtain ⟨P⟩ : Nonempty (Φ.toFar.PrimePolys Ψ) := inferInstance
  rw [Set.disjoint_union_left] at d
  exact ⟨Ψ, P, P.sites_eq ▸ d.1.symm, N.isDense h E hw hg polys d.2.symm P⟩

end RankTwoForms.Integers

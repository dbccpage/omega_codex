import Gln.GaussianModel.RankTwo.SecondReduction.Frames.FramesAtLargePrime
import Gln.GaussianModel.RankTwo.SecondReduction.LeafDensity.Rows.Main

noncomputable section
namespace RankTwoForms.Integers.Frames
open GaussianFoundations GaussianFoundations.Galois Maass Planes Points Filter ValuedField
open RankTwoForms.Integers.Dense (plain)

variable {τ : Scale} {L Ω : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {F : Far W} [F.Principal] [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {Y : Coordinate W}
  {R : S.Realises Y} {f : SitedFieldEmbedding S.const.lin F.K} {α : Type} [Fintype α] {p : α → Equiv.Perm Site} (m : α → Member) {C C' : S.const.lin.Sub Unit}
  (E : F.Embeds R f) (hw : (F.sample R f).IsGeneric F.w) (hg : (F.sample R f).IsGeneric F.gauss) (d : Pairwise fun a b => Disjoint (p a '' Y.sites) (p b '' Y.sites))
  (same : Dense.SameExponents (plain F Y.toRules p m)) (l : C' ≤ C)
include E hw hg d same l

theorem isDense [Countable F.I] (P : F.Chart) (o : ∀ a, Disjoint P.low.sites (p a '' Y.sites)) (c : On P.low.sitesᶜ C) (c' : On P.low.sitesᶜ C')
    (mixed : ∀ Λ : Levels W, (∀ a, Disjoint Λ.sites (p a '' Y.sites)) → Dense.Mixed Λ (plain F Y.toRules p m) (1 / 2 ^ Fintype.card α)) :
    IsDense (row P) F.gauss F.w F.plane (f C) (plain F Y.toRules p m · ⊔ f C') fun g k => plain F Y.toRules p m (F.fixed g k) ⊔ f C' := by
  obtain ⟨Λ, fresh⟩ := Levels.exists_fresh (W := W) (P.low.countable.union (Set.countable_iUnion fun a => Y.countable.image (p a)))
  simp only [Set.disjoint_union_left, Set.disjoint_iUnion_left] at fresh
  have h := Dense.isPlain_plain (F := F) (Y := Y.toRules) d (fun a => (o a).union_left (fresh.2 a).symm) m
  obtain ⟨T, t, j, k⟩ := h.exists_on
  have off (z) := On.compl (k z) (j.mono_left Set.subset_union_left)
  exact .piece ⟨Class.top _, .of_on t k, off, fun _ _ => off _, fun k => h.toIsKernel.continuous fun i => (Lattices.fricke, -(k * intEmb (F.p i).gen)),
    fun d _ _ => Dense.mirrors fresh.1 h (mixed Λ fun a => (fresh.2 a).symm) _ _ d, agree same h.1 _⟩ (scaled P) (tame m E hw hg d c) (tame m E hw hg d c') (f.mono l)

end RankTwoForms.Integers.Frames

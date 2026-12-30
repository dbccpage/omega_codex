import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.NearlyRegularModules.Defs
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.NearlyRegularModules.RightExactRanks

namespace FormsAsCovers.Blur.Letters
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes ZeroObject

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r e b : ℕ} {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] {L M N : GradedModule₂ 𝒜 R} {l : List (GradedModule₂ 𝒜 R)} {C η : ℝ}

variable [BigLength R] {t : 𝔸.Mod R → ℝ}

namespace IsFinite

theorem zero (z : IsZero M) : IsFinite M := fun a => by simp [elength_zero (GrMod.isZero_iff.1 z a)]

theorem of_mono (h : IsFinite N) (f : M ⟶ N) [Mono f] : IsFinite M := fun a => ne_top_of_le_ne_top (h a) (objectLength_le_of_mono (f.app a))

theorem of_epi (h : IsFinite M) (f : M ⟶ N) [Epi f] : IsFinite N := fun a => ne_top_of_le_ne_top (h a) (objectLength_le_of_epi (f.app a))

theorem ext_iff {T : ShortComplex (GradedModule₂ 𝒜 R)} (t : T.ShortExact) : IsFinite T.X₂ ↔ IsFinite T.X₁ ∧ IsFinite T.X₃ := by
  have e a : elen (T.X₂.obj a) = elen (T.X₁.obj a) + elen (T.X₃.obj a) := elength_add _ ((GrMod.shortExact_iff T).1 t a)
  simp [IsFinite, e, forall_and]

theorem biprod (m : IsFinite M) (n : IsFinite N) : IsFinite (M ⊞ N) := (ext_iff (ShortComplex.Splitting.ofHasBinaryBiproduct M N).shortExact).2 ⟨m, n⟩

end IsFinite

theorem IsTest.neg (h : IsTest t) : IsTest fun E => -t E := ⟨h.additive.map (-.id ℝ), fun E => (abs_neg _).trans_le (h.bound E)⟩

namespace Rounding

variable (o : Rounding 𝔸 (IsFinite (R := R)) e b C)

theorem irr_zero (z : IsZero M) : o.irr M = 0 := by linarith [o.sum (.zero z) (.zero z) (z.iso ((biprod_isZero_iff ..).2 ⟨z, z⟩))]

theorem test_near (h : IsTest t) (m : IsFinite M) (n : IsFinite N) {f : M ⟶ N} (near : IsNear 𝔸 b f η) :
    |t (o.round M) - t (o.round N)| ≤ C * (η + o.irr M + o.irr N) := by
  obtain ⟨K, x, l⟩ := (o.near m n near).2
  simpa [h.additive x] using (h.bound K).trans l

theorem hasRanks (h : IsTest t) : HasRanks IsFinite o.irr (fun M => t (o.round M)) C :=
  ⟨zero_le_one.trans o.one_le, IsFinite.ext_iff, fun z => ⟨.zero z, o.irr_zero z⟩, fun m n => o.sum m n (.refl _), fun _ => o.ext,
    (o.rank h).imp fun _ k => ⟨k.1, k.2.1⟩, (o.rank h.neg).imp fun _ k => ⟨k.1, k.2.1⟩⟩

theorem irr_le (h : Layers M l) (m : IsFinite M) : IsFinite (total l) ∧ o.irr M ≤ o.irr (total l) :=
  (o.hasRanks (t := 0) ⟨fun _ _ _ _ => by simp, by simp⟩).irr_le h m

theorem test_common (m : IsFinite M) (n : IsFinite N) (q : IsFinite L) {f : M ⟶ L} {g : N ⟶ L} (a : IsNear 𝔸 b f η) (c : IsNear 𝔸 b g η) :
    o.irr M ≤ o.irr N + 2 * C * η ∧ ∀ t, IsTest t → |t (o.round M) - t (o.round N)| ≤ 4 * C * o.irr N + 6 * C ^ 2 * η := by
  have x := abs_le.1 (o.near m q a).1
  have y := abs_le.1 (o.near n q c).1
  refine ⟨by linarith, fun t test => ?_⟩
  have := o.one_le
  have : C * (2 * η + o.irr M + 2 * o.irr L + o.irr N) ≤ C * (4 * o.irr N + 6 * C * η) :=
    mul_le_mul_of_nonneg_left (by nlinarith [a.nonneg]) (by linarith)
  have x := abs_le.1 (o.test_near test m q a)
  have y := abs_le.1 (o.test_near test n q c)
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem test_blur (h : Layers M l) (m : IsFinite M) (n : IsFinite N) (q : IsFinite L) {f : total l ⟶ L} {g : N ⟶ L} (a : IsNear 𝔸 b f η)
    (c : IsNear 𝔸 b g η) : o.irr M ≤ o.irr N + 2 * C * η ∧ ∀ t, IsTest t → |t (o.round M) - t (o.round N)| ≤ 8 * C * o.irr N + 14 * C ^ 2 * η := by
  obtain ⟨x, y⟩ := o.test_common (o.irr_le h m).1 n q a c
  exact ⟨(o.irr_le h m).2.trans x, fun t test => (abs_sub_le _ (t (o.round (total l))) _).trans (by
    nlinarith [y t test, (o.hasRanks test).graded h m, o.one_le])⟩

end Rounding
end FormsAsCovers.Blur.Letters

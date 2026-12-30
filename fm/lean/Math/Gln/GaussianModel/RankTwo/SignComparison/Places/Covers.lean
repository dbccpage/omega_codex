import Gln.GaussianModel.RankTwo.Arithmetic.Sampling.Values.LieCovers
import Gln.GaussianModel.RankTwo.Arithmetic.Sampling.FrobeniusMeans
import Gln.GaussianModel.RankTwo.BaseField.Covers.CoverOfIntegers

namespace RankTwoForms.Same.Places
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Arithmetic Filter Topology TopologicalSpace

variable {L : Lin} [World L] {Θ : Integers.Theta L} (C : Closure Θ) {ι : Type} [Finite ι] {Z : Flow} {B : L.Sub ι} (N : Cover Θ Z)

theorem move_swap (s t : LogLeg) (b : C.field B) (z : s.2.2 = 0) : C.move t 1 (C.move s 1 B) = C.move s 1 (C.move t 1 B) := by
  rw [C.move_move _ _ _ _ b, C.move_one _ (C.move_mem _ _ b), mul_one, add_comm]; exact (C.act_act _ _ (C.gal.mem _ b) (.inr z)).symm

theorem move_comm (s : LogLeg) (g) (b : C.field B) (z : s.2.2 = 0 := by first | assumption | rfl) : C.gal g (C.move s 1 B) = C.move s 1 (C.gal g B) := by
  rw [C.move_one _ b, C.move_one _ (C.gal.mem g b), C.act_gal _ _ b z]

theorem continuous_of_act {T : Type} [TopologicalSpace T] {w : T → Z} (p : Continuous fun t => Z.pos (w t))
    (h : ∀ (ι : Type) [Finite ι] (B : L.Sub ι), N.field B → Continuous fun t => N.act (w t) B) : Continuous w :=
  continuous_iff_ultrafilter.2 fun s 𝒰 l => by
    obtain ⟨z, -, (t : Tendsto w 𝒰 _)⟩ := (Z.isCompact_preimage_pos (isCompact_closedBall _ 1)).ultrafilter_le_nhds' (𝒰.map w)
      (l (p.tendsto s (Metric.closedBall_mem_nhds _ one_pos)))
    rwa [N.eq_of_act_eq fun ι _ B b => tendsto_nhds_unique (((N.act.continuous b).tendsto z).comp t) (((h ι B b).tendsto s).mono_left l)] at t

variable [Large L]

theorem exists_cover (b : C.field B) : ∃ (Z : Flow) (N : Cover Θ Z) (π : _), C.Contains N π ∧ N.field B := by
  choose H _ _ _ _ _ π _ c _ k using fun n : ℕ => Theory.exists_lie C.G' <|
    C.image_mem_nhds (Metric.tendsto_nhds.1 ((C.gal.continuous b).tendsto 1) (1 / (n + 1)) (by positivity))
  let f := MonoidHom.pi π
  have cf : Continuous f.rangeRestrict := (continuous_pi c).subtype_mk _
  have s := f.rangeRestrict_surjective
  have := s.compactSpace cf
  have : MetrizableSpace (∀ p, H p) := UniformSpace.metrizableSpace
  have : MetrizableSpace f.range := IsEmbedding.subtypeVal.metrizableSpace
  obtain ⟨Z, N, i, -, sub, mem⟩ := C.exists_quotient _ cf s fun g e => Set.image_subset_range _ _ (k 0 g (congrArg (·.1 0) e))
  refine ⟨Z, N, _, sub, mem b fun g e => eq_of_forall_dist_le fun ε p => ?_⟩
  obtain ⟨n, l⟩ := exists_nat_one_div_lt p
  have : dist (C.gal g B) _ < _ := C.inc_injective.mem_set_image.1 (k n (C.inc g) congr($e.1 n))
  simpa [C.gal.one_apply b] using (this.trans l).le

theorem cover_le : N.field ≤ C.field := C.isClosure.le N.galExt.isGaloisExt

theorem exists_res : ∃ (M : Cover Θ Z) (π : C.G →* N.ker), Continuous π ∧ (∀ t, N.posn (M.leg t) = posn (t.1, t.2.1, 0)) ∧
    ∀ {ι : Type} [Finite ι] (t : LogLeg) (g), t.2.2 = 0 → ∀ {X : L.Sub ι}, N.field X → N.act (π g * M.leg t) X = C.move t g X := by
  have le := cover_le C N
  obtain ⟨π, c, onto, gal⟩ := N.galExt.exists_onto C.gal ((SitedFieldEmbedding.id L).toPartialFieldEmb _) (fun _ _ _ _ => .rfl) fun _ _ _ ⟨_, m, e⟩ => e ▸ le m
  replace gal {ι : Type} [Finite ι] g {X : L.Sub ι} (m : N.field X) : N.act (π g) X = C.gal g X := (gal g m).symm
  have (t : LogLeg) : ∃ u, N.posn u = posn (t.1, t.2.1, 0) ∧ ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, N.field X → N.act u X = C.act (t.1, t.2.1, 0) X := by
    obtain ⟨g, e⟩ := N.galExt.conjugate (N.act (N.leg t)) ((C.act (t.1, t.2.1, 0)).restrict le) fun _ _ _ m => by
      rw [N.apply_eq_tr _ m, N.position_leg]; exact C.act_base _ m
    exact ⟨g * N.leg t, by simp [N.mem_ker.1 g.2], fun m => (N.act.mul_apply _ _ m).trans (e m).symm⟩
  choose l p e using this
  have both {ι : Type} [Finite ι] t g {X : L.Sub ι} (m : N.field X) : N.act (π g * l t) X = C.move (t.1, t.2.1, 0) g X := by
    rw [N.act.mul_apply _ _ m, e _ (N.act.mem _ m), gal _ m]; rfl
  refine ⟨⟨N.toAbove, N.faithful, N.fixed, l, fun s t => N.eq_of_act_eq fun _ _ _ m => ?_, fun t z => ?_, p,
    continuous_of_act N (continuous_fst.congr fun t => by rw [← N.toLogPosition_fst, p]; rfl) fun _ _ _ m => ((C.continuous_act (le m)).comp
      (LogLeg.continuous_ofMain.comp LogLeg.continuous_main)).congr fun t => (e t m).symm, N.position_surjective⟩, π, c, p, fun t g z _ m => (both t g m).trans (by rw [← z])⟩
  · rw [N.act.mul_apply _ _ m, e _ (N.act.mem _ m), e _ m, e _ m, C.act_act _ _ (le m) (.inl rfl)]; rfl
  obtain ⟨k, cls, -⟩ := C.exists_lift (N.posn z).2.2.lift
  obtain ⟨g, h⟩ := N.galExt.conjugate ((C.gal' k).restrict le) (N.act (Sampling.still N z)) fun _ _ _ m => by
    rw [N.apply_eq_tr _ m, Sampling.position_still_eq_zero_zero, PartialFieldEmb.restrict_apply, C.gal_base _ m, cls, rayClass_lift]
  obtain ⟨g, rfl⟩ := onto g
  have : Commute (l t) (Sampling.still N z) := N.eq_of_act_eq fun _ _ _ m => by
    rw [N.act.mul_apply _ _ m, N.act.mul_apply _ _ m, h (N.act.mem _ m), e _ (N.act.mem _ m), h m]
    simp only [PartialFieldEmb.restrict_apply, N.galExt_apply]
    rw [gal _ (N.act.mem _ m), gal _ m, e _ m, C.act_gal' _ _ (C.gal.mem _ (le m)) rfl, C.act_gal _ _ (le m) rfl]
  simpa [Sampling.still] using (this.mul_right (N.leg_comm (N.posn z).lift _).symm).eq

end RankTwoForms.Same.Places

import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.JointVariety.RankOneSurface
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.RankOneUnits.Defs

noncomputable section
namespace FormsAsCovers.Graph.JointVariety
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Finset Grand Grand.Count Grand.Lower FarHeightComposite
open scoped Classical
variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n]

variable (n) in
def two : (Fld n)ˣ := Units.map (algebraMap ℚ (Fld n)).toMonoidHom (.mk0 2 two_ne_zero)

theorem val_two : (anomalyExponent (two n)).val = Chain.shrink 2 (Chain.origin n) - Chain.origin n := by
  refine congrArg (· - Chain.origin n) (Test.ext fun x => ?_)
  rw [Chain.shrink_apply two_ne_zero, two, multGL_rat]
  refine congrArg (Chain.origin n) ?_
  rw [inv_inv]; ext1; simp [Algebra.smul_def]

theorem even_two : (anomalyExponent (two n)).exponentFieldMirror.exponentFieldMirror = anomalyExponent (two n) := Exponent.ext (by simp [val_two, fmirror_shrink])

theorem size_two (H : FarHeight (matrices L) n) : (H.rho 0 (anomalyExponent (two n))).Size 0 0 ∧
    (Tendsto H.excess H.𝒰 atTop → (H.rho 0 (anomalyExponent (two n)).exponentFieldMirror).Size 0 0) ∧
    ∀ c, (∀ k, H.excess k = c) → Steep (second H) (anomalyExponent (two n)).exponentFieldMirror := by
  have dilate (φ : Test (Fin n) ℝ) (x) : Chain.shrink 2 φ x = φ (((2 : ℤ) : ℚ) • x) := by simp [Chain.shrink_apply]
  obtain ⟨φ, one, eq⟩ : ∃ φ : Test (Fin n) ℝ, ∫ x, φ x = 1 ∧ (anomalyExponent (two n)).exponentFieldMirror.val = φ - Chain.shrink 2 φ :=
    ⟨(Chain.shrink 2 (Chain.origin n)).realPartFourierTransform, by simp [dilate], by ext; simp [val_two, fmirror_shrink, Chain.shrink_apply]⟩
  refine ⟨?_, fun t => InvertibleMatrixClass.size_iff_tilt.2 fun Λ l => ?_, fun c e => ⟨Real.log 2 / c, div_pos (by positivity) (e 0 ▸ H.excess_pos 0), fun j Λ l => ?_⟩⟩
  · rw [val_two, ← H.origin.rhoHt_le_iff, H.rhoHt_dilate two_ne_zero (dilate (Chain.origin n)) (Chain.integral_origin (NeZero.ne n))]
  · rw [eq, H.tilt_dilate_line two_ne_zero (dilate φ) t l]; simp
  rw [eq, smul_sub, ← map_nsmul]
  exact (H.tilt_dilate two_ne_zero (dilate _) e l).trans (by simp [← Nat.cast_smul_eq_nsmul ℝ, MeasureTheory.integral_const_mul, one, mul_div_assoc])

variable (L n) in
theorem exists_low : ∃ S : Finset (FarHeightComposite L n), Low S (2 * frank n) (insert (anomalyExponent (two n)) (insert (anomalyExponent (two n)).exponentFieldMirror ∅)) := by
  obtain ⟨μ⟩ : Nonempty (Mirror (matrices L) n) := inferInstance
  obtain ⟨A, c, e, -⟩ := exists_small (matrices L) n
  have h := size_two (L := L) (n := n)
  have even := even_two (n := n)
  generalize anomalyExponent (two n) = ζ at *
  have back : Test.realPartFourierTransform ζ.exponentFieldMirror.val = ζ := congrArg Exponent.val even
  obtain ⟨m, rank⟩ := Nat.exists_eq_add_one.2 (fieldRank_pos n)
  obtain ⟨S, M, low, legs, flat⟩ : ∃ S M, Low S (m + m) ∅ ∧ Legs S ![second A, first μ A] M ∧ ∀ s ∈ S, (s.ρ ζ).Size 0 0 ∧ (s.ρ ζ.exponentFieldMirror).Size 0 0 := by
    obtain _ | m := m
    · exact ⟨∅, (exists_legs μ e).imp fun _ l => ⟨low_empty L n, l, by simp⟩⟩
    obtain ⟨F⟩ := FarCycle.nonempty_farData (m := m + 1) L n rank
    exact ⟨_, (F.exists_legs μ e).imp fun _ l => ⟨F.low rank μ (Sht.tameData L n) l, l, F.forall_lines μ (fun i => ⟨(h _).1, (h _).2.1 (F.excess ..)⟩)
      fun i => ⟨(h _).2.1 (F.excess ..), by simpa only [Scalars.comp_apply, Operator.fmirror_apply, back] using! (h _).1⟩⟩⟩
  have one := low.succ (s := second A) (legs.leg 0) (legs.finite 0) (legs.zero 0) ((h A).2.2 c e) (by rw [even]) fun s m => (flat s m).2
  refine ⟨_, (by omega : m + m + 1 + 1 = 2 * frank n) ▸ one.succ (s := first μ A) (legs.leg 1) (legs.finite 1) ?_ ?_ even
    ((forall_mem_insert ..).2 ⟨(h A).1, fun s m => (flat s m).1⟩)⟩
  · exact (size_of_forall (legs.finite 1).over (forall_heights.2 ((forall_mem_insert ..).2 ⟨legs.apart 0 1 (by simp), fun s m =>
      (legs.zero 1).subset (singleton_subset_iff.2 (mem_heights m))⟩))).mono (by simp)
  exact ((h A).2.2 c e).imp fun D h => ⟨h.1, fun j => by simpa only [Scalars.comp_apply, map_nsmul, Operator.fmirror_apply, Exponent.val_exponentFieldMirror] using h.2 j⟩

theorem exists_cube (𝓖 : Setting L n) : ∃ e : Fin (2 * frank n) → Exponent n,
    anomalyExponent (two n) ∈ Set.range e ∧ (anomalyExponent (two n)).exponentFieldMirror ∈ Set.range e ∧ 0 < Volume.vol 𝓖.numbers (cube e) := by
  obtain ⟨S, ⟨e, sub, even, gains⟩, -⟩ := exists_low L n
  have large (S) := (Graph.exists_setting (L := L) (n := n) S Set.countable_empty).imp fun _ => And.left
  obtain ⟨𝓗, le⟩ := large S
  have r := Sht.rich_shtuka_constants (matrices L) n
  have rough : Rough _ _ _ (2 * frank n) _ := ⟨r, scales_heights, ⟨_, 𝓗.upLow⟩, bounded_cube 𝓗.isUnits e, .of_forall fun i => (size_cubeSys r _ i).trans_eq (by simp),
    (gains _ fun j s m t p => (𝓗.tracks _ s (le m) t p).mono_left Nat.hyperfilter_le_atTop).imp fun N h =>
      (eventually_gt_atTop 0).mono fun a p => (h a p).mono fun _ g => g.mono (heights_mono le) le_rfl⟩
  obtain ⟨𝓢, one⟩ := exists_stable_vol 𝓗.isUnits e rough
  obtain ⟨j, h⟩ := Set.mem_range.1 (sub (Set.mem_insert ..))
  obtain ⟨c, p, eq⟩ := proportional 𝓖 ⟨_, _, 𝓗.tracks, 𝓗.upLow, 𝓢, e, even, ⟨j, _, Chain.integral_origin (NeZero.ne n), by rw [h, val_two]⟩,
    rough, 𝓗.isUnits, one⟩ large
  exact ⟨e, sub (.inl rfl), sub (.inr (.inl rfl)), vol_of_num eq _ ▸ mul_pos p (one_pos.trans_eq one.symm)⟩

theorem exists_square (𝓖 : Setting L n) (rank : frank n = 1) : ∃ e : Fin (2 * frank n) → Exponent n,
    (∀ j, e j = anomalyExponent (two n) ∨ e j = (anomalyExponent (two n)).exponentFieldMirror) ∧ 0 < Volume.vol 𝓖.numbers (cube e) := by
  obtain ⟨e, ⟨i, a⟩, ⟨k, b⟩, pos⟩ := exists_cube 𝓖
  have : i ≠ k := fun same => by
    obtain ⟨H, c, x, -⟩ := exists_small (matrices L) n
    obtain ⟨D, p, h⟩ := (size_two H).2.2 c x
    rw [← b, ← same, a] at h
    have := h 1 D p.le
    rw [one_smul] at this
    exact p.not_ge (by simpa using this.ge.trans (InvertibleMatrixClass.size_iff_tilt.1 (size_two H).1 D p.le))
  exact ⟨e, fun j => (by omega : j = i ∨ j = k).imp (fun h => by rw [h, a]) fun h => by rw [h, b], pos⟩

end FormsAsCovers.Graph.JointVariety

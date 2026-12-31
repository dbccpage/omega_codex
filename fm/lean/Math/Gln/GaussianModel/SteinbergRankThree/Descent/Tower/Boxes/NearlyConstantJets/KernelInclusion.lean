import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Axioms
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Boxes.NearlyConstantJets.CellClasses
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Boxes.NearlyConstantJets.ControllingMember
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Boxes.NearlyConstantJets.PointExchange
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Boxes.TameQuotient.Main

noncomputable section
namespace SteinbergRankThree.Descent.Tower.Steady
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Divisor Filter Topology
open RankTwoForms (Fun SubsystemClass subsystemClassMk)

variable {G : HaarGroup} {B : Base G} (R : B.Ruling) {L : RankTwoForms.Ground} (f : R.ground.Hom L) (n : ℕ) {N A : B.Ω.Sub Unit} {T : Frame B.Ω G B.P}
  {α φ : Profile G}

def scaled : PartialFieldEmb B.v.field (Fun L.k) := (Fun.map f.emb).compPartialFieldEmb (R.emb.comp (R.flow.fn (Real.log n)).emb fun _ _ _ => (R.flow.fn _).field)

def flowed : Frozen (L.upow (hyperfilter ℕ)).S.V.const (L.upow (hyperfilter ℕ)).S.V.field B.v :=
  letI z := frozen R (L.centre.restrict f); letI φ := R.flow.fn (Real.log n)
  ⟨z.lift.comp φ.emb fun _ _ _ => φ.field, z.value.comp φ.emb fun _ _ _ => φ.field, fun c => z.agree (φ.const c), fun x => z.const (φ.field x),
    fun x => z.field (φ.field x)⟩

theorem flowed_lift : (flowed R f n).lift A = Fun.map L.centre.emb (scaled R f n A) := congr($(RankTwoForms.Balls.map_comp L.centre.emb f.emb) _)

theorem flowed_value : (flowed R f n).value A = Fun.const _ (L.centre.value (scaled R f n A)) := rfl

theorem field_scaled (a : B.v.field A) : L.S.V.field (scaled R f n A) := RankTwoForms.Jets.field_map f (R.field_emb ((R.flow.fn _).field a))

theorem const_scaled (a : B.v.const A) : L.S.V.const (scaled R f n A) := RankTwoForms.Jets.const_map f (R.const_emb ((R.flow.fn _).const a))

theorem lift_sys (x : B.v.field N) (y : B.v.field A) (u) : R.lift f u (sys N A) = fun n => sys (scaled R f (u n) N) (scaled R f (u n) A) := funext fun n => by
  let φ := R.flow.fn (Real.log (u n))
  change (Fun.map f.emb).sysMap (((sys N A).map φ.emb.toPPoint).map R.emb.toPPoint) = _
  rw [Sys.map_sys _ x y, Sys.map_sys _ (by exact φ.field x) (by exact φ.field y), SitedFieldEmbedding.sysMap_sys]; rfl

theorem exists_cell (p : 0 < n) (m : T ∈ B.v.frames) (fit : B.S.Fits T φ) (α) : ∃ T' ∈ B.v.frames, B.S.Fits T' ((n : ℝ) • φ) ∧
    (frozen R (L.centre.restrict f)).cell T' ((n : ℝ) • φ) ((n : ℝ) • α) = (flowed R f n).cell T φ α := by
  obtain ⟨T', m', w, h⟩ := (R.flow.fn (Real.log n)).frame m
  simp only [Scaling.exp_app, Scaling.exp_scale, Real.exp_log (Nat.cast_pos.2 p)] at w h
  refine ⟨T', m', ⟨B.v.subset m', (tsupport_smul_subset ..).trans fit.small, by simpa [w, mul_left_comm B.S.bound, p] using fit.wide⟩, ?_⟩
  have zero := h 0
  rw [show (n : ℝ) • (0 : Profile G) = 0 by ext; simp, T.K_zero, T'.K_zero] at zero
  rw [Frozen.cell, ← h, ← h, ← zero]; rfl

theorem tendsto_stray {s} (ample : B.v.Ample s) (m : T ∈ B.v.frames) (fit : B.S.Fits T φ) (inside : α.Inside φ) :
    ∃ Y ∈ s, ∀ (L : RankTwoForms.Ground) (f : R.ground.Hom L) u, Tendsto u (hyperfilter ℕ) atTop → ∀ ξ I, Closes L u (Fun.map f.emb (R.emb Y)) ξ I →
      Tendsto (fun n => stray ((L.upow _).S.exact ξ (I n)) ((flowed R f (u n)).lift (T.K B.v.pt φ)) ((flowed R f (u n)).value (T.K B.v.pt α)))
        (hyperfilter ℕ) (𝓝 0) := by
  obtain ⟨T', m', fit', -, d⟩ := B.v.exists_fits_off T.countable fit.small 0
  obtain ⟨δ, ⟨room, fd⟩, d0⟩ := exists_thin ((thin_room inside).and (B.S.thin_fits fit'.mem))
  obtain ⟨γ, gd, g1⟩ := exists_inside d0
  obtain ⟨ζ, ⟨room', zd, small⟩, z0⟩ := exists_thin <| (thin_room gd).and <| (thin_le d0).and <|
    Level.thin_bot (G := G) ▸ Level.thin_support ⊥ (V := interior B.S.nhd) (isOpen_interior.mem_nhdsSet.2 (subset_interior_iff_mem_nhdsSet.2 (Surface.Var.nhd_mem_bot B.S)))
  obtain ⟨ζ', i, p⟩ := exists_inside z0
  obtain ⟨Y, mem, y, controls⟩ := exists_member ample m' (fd.mono zd) p
  have fg := fd.mono gd.le
  have g0 : γ ≠ 0 := by rintro rfl; simp at g1
  obtain ⟨Δ, c, o, box, le⟩ := (room.mono le_rfl le_rfl gd.le le_rfl).exists_relations (A := 0) m' m d fit' fit (by simpa)
  rw [T'.K_zero, zero_add] at le
  refine ⟨Y, mem, fun L f u top ξ I h => ?_⟩
  have thick : Tendsto (fun n => ((L.upow _).S.exact ξ (I n)).share ((flowed R f (u n)).cell T' δ γ)) (hyperfilter ℕ) (𝓝 0) := by
    refine tendsto_order.2 ⟨fun _ l => .of_forall fun _ => l.trans_le (RankTwoForms.Spot.share_nonneg ..), fun ε e => ?_⟩
    obtain ⟨c, c0, mass⟩ := h.mass
    have vanishing := h.vanishing
    rw [L.centre.vanishing_sys (Class.top _) (RankTwoForms.Jets.field_map f (R.field_emb y)), top_inf_eq, (Fun.map _).map_top,
      ← show (frozen R (L.centre.restrict f)).lift Y = Fun.map L.centre.emb (Fun.map f.emb (R.emb Y)) from congr($(RankTwoForms.Balls.map_comp L.centre.emb f.emb) _)] at vanishing
    filter_upwards [top.eventually_gt_atTop 0, (frozen R (L.centre.restrict f)).eventually_share_lt
      (fun _ l => exists_linear R _ ((tsupport_subset l).trans small))
      h.nef h.ideal c0 ((top.eventually_gt_atTop 0).and mass) m' (fd.mono zd) i p
      (fun _ a b => (controls _ _ a b).mono fun _ l => squeeze_zero (fun _ => RankTwoForms.Spot.share_nonneg ..) (fun _ => l ..) vanishing) room' z0 g0 gd.le zd e] with n u0 l
    obtain ⟨T', m, fit, e⟩ := exists_cell R f _ u0 m' fd γ
    exact e ▸ l T' m fit
  have space := B.v.const_le (B.v.const_space m')
  have r := R.rational_lift (X := sys T'.space (T'.K B.v.pt γ)) (Surface.Var.Stage.Fits.finite ⟨m', fg, Level.bot_fixes, g0⟩) f top
  rw [lift_sys R f space (B.v.field_K m' _)] at r
  have generic := h.generic (X := fun n => subsystemClassMk (scaled R f (u n) Δ) (scaled R f (u n) T'.space) (scaled R f (u n) (T'.K B.v.pt γ)))
    (r.over.mono fun n x => RankTwoForms.SubsystemClass.over_subsystemClassMk.2 ⟨const_scaled R f _ c,
      (scaled R f _).mono (B.v.const_le c) space (box.trans (sup_le (inf_le_of_left_le (T'.K_le ..)) inf_le_left)), Sys.over_sys.1 x⟩)
    (by simpa only [SubsystemClass.whole_subsystemClassMk] using r)
  refine squeeze_zero (fun n => stray_nonneg _ (Frozen.field _ (B.v.field_K m _)) (Frozen.const _ (B.v.field_K m _)))
    (fun n => Frozen.stray_le _ _ m m' d fg g0 c o box le) ?_
  simpa only [flowed_lift, ← SitedFieldEmbedding.subsystemMap_subsys, SitedFieldEmbedding.share_subsystemMap, add_zero] using generic.add thick

end SteinbergRankThree.Descent.Tower.Steady

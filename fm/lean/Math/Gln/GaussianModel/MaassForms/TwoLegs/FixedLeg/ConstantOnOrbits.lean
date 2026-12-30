import Gln.GaussianModel.MaassForms.TwoLegs.FixedLeg.Defs
import Gln.GaussianModel.MaassForms.TwoLegs.FixedLeg.RootValues
import Gln.GaussianModel.MaassForms.Reduction.Primes.PointExtension
import Gln.GaussianModel.MaassForms.RichFields.SubfieldConstants
import Gln.GaussianModel.MaassForms.RichFields.Subfield
import Gln.GaussianModel.Foundations.Moduli.Integers.Smooth
import Gln.GaussianModel.Foundations.Moduli.Integers.CurvesMeet
import Gln.GaussianModel.Foundations.Motives.Crossings.Main
import Gln.GaussianModel.Foundations.Motives.GaloisCurves.ArithmeticCurve
import Gln.GaussianModel.Foundations.Nullstellensatz.Imaginaries.SeparablyClosed

noncomputable section
namespace Maass.Legs
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Lin.Sub Filter Topology Set Rules
open GaussianFoundations.Crossings (intervalSlab)

variable {L L' Ω Ω' : Lin} [World L] [World L'] [Sheaves L'] [Places L'] [Tensor Ω] [Tensor Ω'] {Θ : Integers.Theta L} {Z : GaussianFoundations.Flow} {N : Cover Θ Z}
  {ι : Type} [Finite ι] {X : L.Sub ι} {ℓ : ℝ} (x : CoverPoint N Ω)

namespace CoverPoint

def constEmb : PartialFieldEmb (constants L) Ω := ⟨x.const, fun g _ n => x.map_perm g (x.le n)⟩

theorem extend_periods [HasCopies L] (R : Realisation N L') : R.curve.periods (R.extend x) = x.periods := Subgroup.ext fun _ => R.mem_periods_extend x

theorem exists_push {F : SubField Ω} (σ : PartialFieldEmb F Ω') (m : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, N.field X → F (x X)) :
    ∃ y : CoverPoint N Ω', y.periods = x.periods ∧ ∀ {ι : Type} [Finite ι] (X : L.Sub ι), y X = σ (x X) :=
  ⟨(GaussianFoundations.PPoint.ofPEmb σ.toPartialRankEmbedding le_rfl σ.map_perm).comp x (fun _ _ _ n => m (x.le n)) m,
    Subgroup.ext fun u => forall₄_congr fun _ _ _ h => σ.eq_iff (m (N.act.mem u h)) (m h), fun _ => rfl⟩

def base : CoverPoint Θ.cover Ω := x.restrict Θ.constants_le le_rfl N.le

theorem mem_periods_base {u} : u ∈ x.base.periods ↔ ∃ z ∈ x.periods, Z.pos z = Flow.line.pos u := by
  refine ⟨fun h => ?_, fun ⟨z, m, e⟩ ι _ X a => (congrArg (x ·) (N.apply_eq Θ.cover.toAbove e a)).symm.trans (m ι X (N.le a))⟩
  have m {ι : Type} [Finite ι] (X : N.field.lin.Sub ι) := N.field.incl_mem X
  let p : Galois.Point N.field.lin Ω := ⟨⟨⟨fun X => x (N.field.incl X), by simp, by simp, fun l => x.le_comap (m _) (m _) (N.field.incl.le_comap l)⟩,
    fun X => by simp [x.rk_eq (m X)]⟩, fun g X => by simp [x.map_perm g (m X)]⟩
  obtain ⟨g, e⟩ := N.galExt.conjugate_point N.field.toLin (N.field.toLin.comp (N.act (Z.ofLine u)) fun _ _ _ => N.act.mem _) p p fun ι _ X a => by
    simpa [p, N.le a, N.act.mem, base, ← N.apply_eq Θ.cover.toAbove (Z.pos_real _) a] using! h ι X a
  refine ⟨g.1⁻¹ * Z.ofLine u, fun ι _ X a => ?_, by simpa using Z.mem_ker.1 g.2⟩
  simpa [p, a, N.act.mem, N.act.one_apply] using e (N.act.mem g.1⁻¹ a)

theorem hasLength_base (l : Z.HasLength x.periods ℓ) : Flow.line.HasLength x.base.periods ℓ :=
  ⟨l.pos, ⟨Flow.line.real ℓ, x.mem_periods_base.2 l.mem, rfl⟩, fun _ m => (x.mem_periods_base.1 m).elim fun z h => h.2 ▸ l.dvd z h.1⟩

end CoverPoint

namespace Frozen
variable [Integers.Large L] {O : Set Z} {z : Z}

theorem closed_constants [Complete Ω] (σ : PartialFieldEmb (constants L) Ω) : IsClosure σ.range σ.range := by
  have r := (Integers.rich (le_refl (constants L))).isRich_lin.out
  have h : IsClosure (⊤ : SubField (constants L).lin) ⊤ :=
    .of_image (j := SubField.incl _) (by rw [← SitedFieldEmbedding.range, SubField.range_incl]; exact isClosure_constants L) r
  suffices e : σ.toSitedFieldEmbedding.range = σ.range from
    e ▸ Nullstellensatz.Imaginaries.isClosure_range r (fun M g _ _ _ => M.j.range_apply.1 (h.2 _ M.j ⊤ g.top trivial)) _
  ext ι _ Y
  exact ⟨fun ⟨X, _, e⟩ => ⟨_, SubField.incl_mem _ X, e⟩, fun ⟨X, m, e⟩ => (SubField.exists_incl _ m).imp fun _ h => by simpa [h]⟩

theorem act_mem_constEmb_range_of_periods [Complete Ω] (R : Realisation N L') (o : IsOpen O) (bdd : Bornology.IsBounded O) (mem : z ∈ O)
    (h : ∀ h > 0, ∀ k : ℕ, mass (O.indicator fun _ => h) < k → x.constEmb.range.upow R.net (R.lift x (R.curve.K k (O.indicator fun _ => h))))
    (m : N.field X) (apart : ∀ s ∈ O, ∀ t ∈ O, s⁻¹ * t ∈ x.periods → N.act s X = N.act t X) : x.constEmb.range (x (N.act z X)) := by
  have rich := (Integers.rich le_rfl).range x.constEmb
  have one {X : L.Sub Unit} (m : N.field X) (apart : ∀ s ∈ O, ∀ t ∈ O, s⁻¹ * t ∈ x.periods → N.act s X = N.act t X) : x.constEmb.range (x (N.act z X)) := by
    wlog off : On R.curve.σ.sitesᶜ X generalizing X
    · obtain ⟨g, o, -⟩ := exists_off R.curve.σ.countable X X
      simpa only [PartialFieldEmb.map_perm _ g m, x.map_perm g (N.act.mem z m), SubField.perm_iff] using
        this (N.field.perm_mem g m) (by simpa [PartialFieldEmb.map_perm _ g m] using apart) o
    obtain ⟨I, 𝒰, roots⟩ := exists_roots (R.extend x) (rich.upow R.net)
      (fun c => R.lift_mem x (F := x.constEmb.range) (fun X n => ⟨X, n, rfl⟩) (R.curve.C.neutral c)) o bdd ⟨z, mem⟩ (R.alg m) (R.ext.toFieldEmbedding.on off)
      (by simpa [x.extend_periods, R.tr_ext m] using apart) h
    have (Y : closure ((R.curve.tr · (R.ext X)) '' O)) : ∃ A, R.extend x Y.1 = udiag R.net Ω A := by
      obtain ⟨A, a, e⟩ := closure_minimal (t := {Y | N.field.image R.ext.toFieldEmbedding Y}) (image_subset_iff.2 fun u _ => ⟨_, N.act.mem u m, (R.tr_ext m u).symm⟩)
        ((N.field.image R.ext.toFieldEmbedding).closed _) Y.2
      exact ⟨_, e ▸ R.lift_ext x a⟩
    choose A eq using this
    simp only [eq] at roots
    have gal := isGaloisExt_of_roots ((udiag 𝒰 _).comp (udiag R.net Ω)) ((rich.upow _).upow _).packings (fun _ : Unit => A) fun _ => roots
    rw [show ((x.constEmb.range.upow R.net).upow 𝒰).preimage ((udiag 𝒰 _).comp (udiag R.net Ω)) = x.constEmb.range by ext; simp] at gal
    have e : x.constEmb.range.image (.id Ω) = x.constEmb.range := by ext; simp
    refine e.le ((closed_constants x.constEmb).2 _ (.id Ω) _ ((congrArg (IsGaloisExt · _) e).mpr gal)
      (SubField.sup_right (SubField.mem_iSup () (SubField.mem_iSup (I := closure ((R.curve.tr · (R.ext X)) '' O)) ⟨_, subset_closure ⟨z, mem, rfl⟩⟩ ?_))))
    convert SubField.single_self _ using 1
    rw [← (udiag R.net Ω).eq_iff, ← eq, ← R.lift_ext x (N.act.mem z m), ← R.tr_ext m]; rfl
  cases isEmpty_or_nonempty ι
  · rw [show x (N.act z X) = ⊥ from rk_eq_zero.1 (le_antisymm ((rk_le_card _).trans (by simp)) (rk_nonneg _))]; exact Class.bot _
  obtain ⟨S, s, o⟩ := exists_on X
  obtain ⟨Φ, p, n, off⟩ := (ample (le_refl (constants L))).exists_packing ι s
  have i := On.indep_compl (N.act.on z m o) off; have q := x.isPacking n p; have φ := x.le n
  have e u : N.act u (pack Φ X) = pack Φ (N.act u X) := by simp (disch := in_class) [pack, N.act.const u n]
  have := Class.unpack x.constEmb.range.toClass (Ψ := x Φ) ⟨Φ, n, rfl⟩ (one (Class.pack _ φ m) fun s a t b p => by rw [e, e, apart s a t b p])
  rw [e, x.map_pack n p (N.act.mem z m) i, q.packs.unpack_pack] at this
  exact x.constEmb.range.copious.of_inf_pow (x.indep (N.act.mem z m) φ i).base q.base_ne_bot this

theorem isBounded_pos_preimage_Ioo (a b : ℝ) : Bornology.IsBounded (Z.pos ⁻¹' Ioo a b) :=
  (Z.isProperMap_pos.isCompact_preimage isCompact_Icc).isBounded.subset (preimage_mono Ioo_subset_Icc_self)

instance instRiemann_gaussianModel : Zeros.Riemann := Zeros.riemann Main.riemann

theorem exists_place {c : Curve L' Z} (a : c.Arithmetic) (p : Nat.Primes) : ∃ v, Z.HasLength (c.stab v) (Real.log p) ∧
    ∀ h > 0, ∀ k : ℕ, mass (intervalSlab Z h 0 (Real.log p)) < k → ∀ ε > 0, ∃ C, c.C C ∧ dist (c.place v (c.K k (intervalSlab Z h 0 (Real.log p)))) (c.place v C) ≤ ε := by
  have := Crossings.arith a
  have : ∃ᵐ v, c.ord p v ≠ 0 := MeasureTheory.frequently_ae_ne_zero_of_integral_ne_zero (by simp [c.integral_ord])
  obtain ⟨v, n, l, kills⟩ := (this.and_eventually ((c.ord_pos_iff p).and (Crossings.ae_kills c p))).exists
  replace n := (c.ord_nonneg p v).lt_of_ne' n
  refine ⟨v, l.1 n, fun h pos k wide ε e => ⟨c.σ.van k ((h * Real.log p + ε) • c.ord p), c.σ.vanLaws.const .., ?_⟩⟩
  have log := log_prime_pos p
  have := (Graphs.excess_val_le_excessAt ..).trans (Crossings.excTo_eq_zero.1 (kills n (h * Real.log p + ε) h 0 _ pos.le (by simpa) (zero_add _).ge k wide) 0
    (by simp [e, n])).le
  rw [dist_comm, dist_eq_two_mul_excess, c.place_apply, c.place_apply, Spec.rk_eq, Spec.rk_eq, c.rk_K (Crossings.isProfile_band pos.le), ← mass,
    max_eq_left (sub_nonneg.2 wide.le), Crossings.mass_intervalSlab log.le, c.σ.vanLaws.rk_eq (c.regular_ord p (by positivity))]
  grw [this, ← le_max_left]
  simp [MeasureTheory.integral_const_mul, c.integral_ord]; linarith

theorem const_base [Complete Ω] (x : CoverPoint Θ.cover Ω) (l : Flow.line.HasLength x.periods ℓ) (m : Θ.field X) : x.constEmb.range (x X) := by
  obtain ⟨L', _, _, _, ⟨R⟩⟩ := Moduli.exists_specZ Θ
  have l' := x.extend_periods R.1 ▸ l
  obtain ⟨p, prime, rfl⟩ := R.zeros.prime _ l'
  obtain ⟨v, len, near⟩ := exists_place (Motives.GaloisCurveConstruction.arithmetic R.1) ⟨p, prime⟩
  obtain ⟨E, y, -, same, const⟩ := Moduli.SpecZ.exists_values (c := R.smooth)
    ⟨(R.extend x).const, fun g _ n => (R.extend x).map_perm g (R.curve.alg_of_const n)⟩ v
  obtain ⟨s, t, meet⟩ := R.zeros.meet y (R.smooth.extend E.j (R.extend x)) const (by rw [same.periods]; exact len)
    (by rw [(R.smooth.sameType_extend ..).periods]; exact l')
  set a := Flow.line.pos (s⁻¹ * t)
  obtain ⟨z, mem⟩ : (Flow.line.pos ⁻¹' Ioo a (a + Real.log p)).Nonempty := ⟨Flow.line.real (a + Real.log p / 2), by simp [l.pos]⟩
  rw [← Θ.cover.act.one_apply m, ← inv_mul_cancel z, Θ.cover.act.mul_apply _ _ m]
  refine act_mem_constEmb_range_of_periods x R.1 (isOpen_Ioo.preimage (Flow.continuous_pos _)) (isBounded_pos_preimage_Ioo ..) mem (fun h pos k wide => ?_) (Θ.cover.act.mem _ m)
    fun u b v c p => by rw [inv_mul_eq_one.1 (x.unramified_line _ p (l.short _ p (by simp [abs_lt] at b c ⊢; constructor <;> linarith)))]
  have shift : ((Flow.line.pos ⁻¹' Ioo a (a + Real.log p)).indicator fun _ => h) = Flow.line.shift (s⁻¹ * t) (intervalSlab _ h 0 (Real.log p)) := by
    ext; simp only [intervalSlab, Motives.constIndicatorProfile, Flow.shift, indicator]; congr 1; simp [a]; constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith
  rw [shift, mass_shift] at wide
  rw [shift, R.curve.K_shift (Crossings.isProfile_band pos.le)]
  refine ((x.constEmb.range.upow R.net).closed _).closure_subset (Metric.mem_closure_iff.2 fun ε e => ?_)
  obtain ⟨C, c, d⟩ := near h pos k wide _ (half_pos e)
  refine ⟨_, R.lift_mem x (fun X n => ⟨X, n, rfl⟩) (R.curve.C.neutral c), (d.trans_lt (half_lt_self e)).trans_eq' ?_⟩
  specialize meet _ (R.curve.alg_tr s⁻¹ (R.curve.alg_K k (intervalSlab _ h 0 (Real.log p))))
  rw [R.curve.tr_tr, R.curve.tr_tr, inv_mul_cancel, R.curve.tr_one] at meet
  exact (same.dist_eq (R.curve.alg_K _ _) (R.curve.alg_of_const c)).symm.trans (congr(dist $meet $(const c)).trans (E.j.dist_eq ..))

theorem const_of_stable [Complete Ω] (l : Z.HasLength x.periods ℓ) {U : Subgroup Z} (o : IsOpen (U : Set Z))
    (h : ∀ (ι : Type) [Finite ι] (Y : L.Sub ι), N.field Y → (∀ g ∈ U, Z.pos g = 0 → N.act g Y = Y) → x.constEmb.range (x Y)) (m : N.field X)
    (inv : ∀ s ∈ U, ∀ g ∈ x.periods, Z.pos g = 0 → N.act (s * g * s⁻¹) X = X) : x.constEmb.range (x X) := by
  obtain ⟨L', _, _, _, ⟨R⟩⟩ := CoversAreCurves.out N
  replace o := ((isOpen_Ioo (a := -(ℓ / 2)) (b := ℓ / 2)).preimage Z.continuous_pos).inter o
  have b := (isBounded_pos_preimage_Ioo (-(ℓ / 2)) (ℓ / 2)).subset (inter_subset_left (t := (U : Set Z)))
  rw [← N.act.one_apply m]
  refine act_mem_constEmb_range_of_periods x R o b (by simp [l.pos]) (fun r pos k _ => SubField.uprod_ultralimit ?_) m fun s ⟨a, u⟩ t ⟨b, _⟩ p => ?_
  · refine ((R.net_forall_tr (R.curve.alg_K k _)).and (R.terms_eq x (R.algebraic_le_copiedConstants (R.curve.alg_K k _)))).mono fun i ⟨⟨m, tr⟩, _, _, e⟩ =>
      (congrArg _ e).mpr (h _ _ m fun g u z => ((tr g).2.symm.trans (congrArg _ (R.curve.K_shift (isProfile_indicator o.measurableSet b pos) k g).symm)).trans ?_)
    congr 2; exact funext fun _ => indicator_const_eq_indicator_const (by simp [z, U.mul_mem_cancel_right (U.inv_mem u)])
  · nth_rw 1 [← inv s u _ p (l.short _ p (by simp [abs_lt] at a b ⊢; constructor <;> linarith))]; simp [m]

theorem const_of_invariant [Complete Ω] (l : Z.HasLength x.periods ℓ) {U : Subgroup Z} (o : IsOpen (U : Set Z)) (n : U.Normal)
    (le : ∀ g ∈ x.periods, Z.pos g = 0 → g ∈ U) (m : N.field X) (inv : ∀ s ∈ U, ∀ g ∈ x.periods, Z.pos g = 0 → N.act (s * g * s⁻¹) X = X) :
    x.constEmb.range (x X) := by
  refine const_of_stable x l o (fun _ _ Y y h => ?_) m inv
  refine const_of_stable x l (U := ⊤) isOpen_univ (fun _ _ Y y h => ?_) y fun s _ g p z => h _ (n.conj_mem g (le g p z) s) (by simpa)
  exact const_base x.base (x.hasLength_base l) (N.fixed y fun g => h g trivial)

theorem exists_const (l : Z.HasLength x.periods ℓ) (free : x.Unramified) (m : N.field X) : ∃ C, Neutral C ∧ x X = x C := by
  obtain ⟨y, per, e⟩ := x.exists_push ((udiag (hyperfilter ℕ) Ω).toPartialFieldEmb ⊤) (by simp)
  rw [CoverPoint.Unramified, ← per] at free
  exact (const_of_invariant y (per ▸ l) (U := ⊤) isOpen_univ inferInstance (by simp) m fun _ _ g p z => by simp [free g p z, N.act.one_apply m]).imp
    fun C h => ⟨h.1, by simpa [e] using show y X = y C from h.2.symm⟩

instance : ConstantOrbits where
  prime {L Ω _ _ _ Θ Z N} x ℓ l := by
    obtain ⟨L', _, _, _, ⟨R⟩⟩ := CoversAreCurves.out N
    exact (Motives.GaloisCurveConstruction.arithmetic R).zeros.prime _ (x.extend_periods R ▸ l)
  const x := exists_const x
  meet {L Ω Ω' _ _ _ _ Θ Z N} x x' ℓ l free l' := by
    obtain ⟨L', _, _, _, ⟨R⟩⟩ := CoversAreCurves.out N
    obtain ⟨y, per, e⟩ := x.exists_push (x'.constEmb.comp x.constEmb.symm fun _ _ _ => x.const.symm_mem)
      fun _ _ _ m => (exists_const x l free m).elim fun C h => ⟨C, h.1, h.2.symm⟩
    have const ⦃ι : Type⦄ [Finite ι] (C : L.Sub ι) (n : Neutral C) : y C = x' C := (e C).trans (congrArg (x' ·) (x.const.symm_apply_apply n))
    obtain ⟨s, t, h⟩ := (Motives.GaloisCurveConstruction.arithmetic R).zeros.meet (R.extend y) (R.extend x')
      (fun _ _ _ c => R.lift_const y x' (const ·) (R.curve.C.neutral c)) (by rwa [y.extend_periods, per]) (x'.extend_periods R ▸ l')
    refine ⟨t⁻¹ * s, fun ι _ X m => (exists_const x l free (N.act.mem (t⁻¹ * s) m)).imp fun C ⟨n, k⟩ => ⟨n, k, ?_⟩⟩
    rw [← const C n, e, ← k, ← e]
    simpa [m, N.act.one_apply] using ((R.meet_extend y x').1 h ι _ (N.act.mem t⁻¹ m)).symm

end Frozen
end Maass.Legs

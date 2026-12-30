import Gln.GaussianModel.MaassForms.TwoLegs.Ideles.AdeleDecomposition
import Gln.GaussianModel.MaassForms.TwoLegs.Covers.Defs
import Gln.GaussianModel.MaassForms.Line.Sites.Modulus
import Gln.GaussianModel.Foundations.Ideles.SiteEquidistribution

noncomputable section
namespace Maass.Legs.AutomorphicFormDictionary
open GaussianFoundations Line Adelic NumberField NumberField.mixedEmbedding Matrix Filter Topology
open GaussianFoundations.Ideles (Place Idele Adele arch withArch pnorm inorm)
variable {ℓ : ℕ} [Fact ℓ.Prime] {E : Type} [NormedField E] {Q : Quadratic ℓ E} {F : Type} [Field F] [NumberField F] (D : AutomorphicFormDictionary Q F)
open MeasureTheory
open scoped Classical Pointwise
variable {v : Place F} {s t : Q.ideles} {u : Plane ℓ} {m : ℤ} {a : Fin 2 → ℚ}
attribute [-simp] Matrix.GeneralLinearGroup.fin_two_smul

def mat : Adele F →+* Matrix (Fin 2) (Fin 2) (𝔸 ℓ) :=
  .mk' ⟨⟨fun x => times Q (D.proj x), by rw [proj_one, times_one]⟩, fun x y => by simp only [proj_mul, times_mul]⟩ fun x y =>
    (congrArg _ (map_add ..)).trans (times_add ..)

def toGL : Idele F →* Q.ideles := (Units.map D.mat.toMonoidHom).codRestrict _ fun _ => commute_times Q _

theorem coe_toGL (x) : (D.toGL x).1.1 = times Q (D.proj x.1) := rfl

@[fun_prop] theorem continuous_toGL : Continuous D.toGL :=
  (Units.continuous_map (f := D.mat.toMonoidHom) ((continuous_times Q).comp D.continuous_proj)).subtype_mk _

theorem proj_smul (x : Idele F) (y) : D.proj (x.1 * y) = (D.toGL x).1 • D.proj y := D.proj_mul ..

theorem toGL_eq_iff {x} : D.toGL x = t ↔ D.proj x.1 = t.1.1 *ᵥ ![1, 0] :=
  ⟨fun h => h ▸ (times_first ..).symm, fun h => Subtype.ext (Units.ext (by rw [coe_toGL, h, eq_times Q t.2]))⟩

theorem toGL_eq_toGL {x y} : D.toGL x = D.toGL y ↔ arch x.1 = arch y.1 ∧ ∀ v ≠ D.place, Ideles.ev v x.1 = Ideles.ev v y.1 := by
  rw [toGL_eq_iff, coe_toGL, times_first, proj_eq_iff]

theorem idele_ext {x y} (h : D.toGL x = D.toGL y) (k : Ideles.ev D.place x.1 = Ideles.ev D.place y.1) : x = y :=
  Units.ext (D.adele_ext (D.proj_eq_iff.2 (D.toGL_eq_toGL.1 h)) k)

@[simp] theorem proj_away : D.proj D.away = D.proj 1 := by simpa using D.proj_away_mul 1

def idele : Q.ideles →* Idele F := MonoidHom.toHomUnits
  { toFun t := D.lift (t.1.1 *ᵥ ![1, 0]) + (1 - D.away)
    map_one' := D.adele_ext (by simp only [OneMemClass.coe_one, Units.val_one, one_mulVec]; simp [proj_one]) (by simp)
    map_mul' s t := D.adele_ext (by
      simp only [proj_mul, map_add, map_sub, proj_away, sub_self, add_zero, proj_lift]
      rw [eq_times Q s.2, mulVec_mulVec]; rfl) (by simp) }

theorem coe_idele (t) : (D.idele t).1 = D.lift (t.1.1 *ᵥ ![1, 0]) + (1 - D.away) := rfl
@[simp] theorem ev_idele (t) : Ideles.ev D.place (D.idele t).1 = 1 := by simp [coe_idele]
@[simp] theorem toGL_idele (t) : D.toGL (D.idele t) = t := by simp only [toGL_eq_iff, coe_idele, map_add, map_sub, proj_away, sub_self, add_zero, proj_lift]

@[fun_prop] theorem continuous_idele : Continuous D.idele := by
  have : Continuous fun t => (D.idele t).1 := by simp only [coe_idele]; fun_prop
  exact Units.continuous_iff.2 ⟨this, this.comp continuous_inv⟩

theorem lift_smul (t : Q.ideles) (u) : D.lift (t.1 • u) = (D.idele t).1 * D.lift u := D.adele_ext (by simp [proj_smul]) (by simp)

theorem real_arch_mul (t y) : D.real (arch (D.idele t).1 * y) = t.1.1.map Prod.fst *ᵥ D.real y := by
  conv_rhs => rw [← D.toGL_idele t, coe_toGL]
  rw [real_mul]; congr 1
  exact ((map_times Q (RingHom.fst ℝ (Af ℓ)) _).trans (congrArg _ (funext (D.proj_fst _)))).symm

@[simp] theorem inorm_idele (t) : inorm (D.idele t) = modulus t.1 := by
  let B : Set (Adele F) := Ideles.ev D.place ⁻¹' D.place.adicCompletionIntegers F
  have o : IsOpen B := (Valued.isOpen_valuationSubring _).preimage (Ideles.continuous_ev _)
  let μ := (volume.restrict B).map D.proj
  have e {S} (h : MeasurableSet S) : μ S = volume (D.proj ⁻¹' S ∩ B) := by
    rw [Measure.map_apply D.continuous_proj.measurable h, Measure.restrict_apply' o.measurableSet]
  have : μ.IsAddLeftInvariant := (forall_measure_preimage_add_iff μ).1 fun u S h => by
    rw [e h, e (h.preimage (measurable_const_add u)), ← measure_preimage_add volume (D.lift u) (D.proj ⁻¹' S ∩ B)]
    congr 1; ext; simp [B]
  obtain ⟨K, c, n⟩ := exists_compact_mem_nhds (0 : Plane ℓ)
  have z : μ K ≠ 0 := e c.measurableSet ▸ (Measure.measure_pos_of_mem_nhds _
    (inter_mem (D.continuous_proj.tendsto' 0 0 (map_zero _) n) (o.mem_nhds (by simp [B])))).ne'
  have f : μ K ≠ ⊤ := e c.measurableSet ▸ measure_ne_top_of_subset (fun x ⟨h, k⟩ => by
    obtain ⟨a, b⟩ := D.proj_eq_iff.1 (D.proj_lift (D.proj x))
    refine ⟨_, ⟨_, h, rfl⟩, x - D.lift (D.proj x), ⟨by simp [a], fun v => ?_⟩, add_sub_cancel ..⟩
    obtain rfl | n := eq_or_ne v D.place
    · simpa using Ideles.mem_integers.1 k
    · simp [b v n]) ((c.image D.continuous_lift).add (Ideles.isCompact_cube (r := 0))).measure_ne_top
  have := Measure.isAddHaarMeasure_of_isCompact_nonempty_interior μ K c ⟨0, mem_interior_iff_mem_nhds.2 n⟩ z f
  have : μ.Regular := .of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ
  have := distribHaarChar_eq_of_measure_smul_eq_mul (g := t.1) z f (r := (inorm (D.idele t)).toNNReal) <| by
    rw [e c.measurableSet, e (c.smul t.1).measurableSet, ← ENNReal.ofReal, ← Ideles.volume_smul]
    congr 1; ext x
    rw [Ideles.mem_smul, ← map_inv]
    simp only [B, Set.mem_inter_iff, Set.mem_preimage, proj_smul, map_mul, ev_idele, one_mul, toGL_idele, Set.mem_smul_set_iff_inv_smul_mem]; rfl
  exact (Real.coe_toNNReal _ (Ideles.inorm_pos _).le).symm.trans (congrArg NNReal.toReal this.symm)

@[simp] theorem pos_idele (t) : Ideles.pos (D.idele t : Cl F) = -Real.log (modulus t.1) := by rw [Ideles.pos_mk, inorm_idele]

def π : Idele F := Ideles.atFin D.place (.mk0 ℓ (NeZero.ne _))

@[simp] theorem ev_π : Ideles.ev D.place D.π.1 = ℓ := by rw [← Ideles.fin_eq_ev, π, Ideles.fin_self]; rfl
theorem ev_π_ne (h : v ≠ D.place) : Ideles.ev v D.π.1 = 1 := by rw [← Ideles.fin_eq_ev, π, Ideles.fin_ne h]; rfl
@[simp] theorem arch_π : arch D.π.1 = 1 := Ideles.arch_eq_one_iff.2 fun _ => Ideles.inf_atFin _

theorem toGL_eq_one {x} : D.toGL x = 1 ↔ arch x.1 = 1 ∧ ∀ v ≠ D.place, Ideles.ev v x.1 = 1 := by simpa using D.toGL_eq_toGL (y := 1)

@[simp] theorem toGL_π : D.toGL D.π = 1 := D.toGL_eq_one.2 ⟨D.arch_π, fun _ => D.ev_π_ne⟩

theorem inorm_eq (x) : inorm x = modulus (D.toGL x).1 * ‖Ideles.ev D.place x.1‖ := by
  obtain ⟨a, b⟩ := (D.toGL_eq_one (x := (D.idele (D.toGL x))⁻¹ * x)).1 (by simp)
  conv_lhs => rw [← mul_inv_cancel_left (D.idele (D.toGL x)) x, map_mul, inorm_idele]
  rw [Ideles.inorm_eq, a, finprod_eq_single _ D.place fun v h => by rw [b v h, norm_one]]; simp

@[simp] theorem inorm_π : inorm D.π = ((ℓ : ℝ) ^ 2)⁻¹ := by simp [D.inorm_eq, norm_ell]
@[simp] theorem pos_π : Ideles.pos (D.π : Cl F) = 2 * Real.log ℓ := by simp [Ideles.pos_mk]

theorem mem_unitsAt {c} : c ∈ unitsAt F ℓ ↔ ∃ x : Idele F, (D.toGL x = 1 ∧ ‖Ideles.ev D.place x.1‖ = 1) ∧ ↑x = c := by
  refine exists_congr fun x => and_congr_left' ?_
  simp only [toGL_eq_one]
  simp only [Set.mem_ofPred_eq, Ideles.mem_level, D.mem_place, Units.ext_iff, Ideles.fin_eq_ev, Units.val_one]
  refine ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨⟨a, c⟩, (b _).1⟩, fun ⟨⟨a, b⟩, c⟩ => ⟨⟨a, fun v => ?_⟩, b⟩⟩
  obtain rfl | n := eq_or_ne v D.place
  · exact ⟨c, (Ideles.norm_sub_le_max ..).trans (by simp [c])⟩
  · simp [b v n]

theorem exists_norm_eq (x : Idele F) : ∃ m : ℤ, ‖Ideles.ev D.place x.1‖ = ‖(ℓ : D.place.adicCompletion F)‖ ^ m := by
  obtain ⟨a, -, h⟩ := Ideles.exists_near {D.place} x (Ideles.norm_ev_pos D.place x)
  have h := h _ (Finset.mem_singleton_self _)
  rw [Ideles.fin_eq_ev, dist_comm, dist_eq_norm] at h
  have e := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne
  rw [sub_add_cancel, max_eq_right h.le] at e
  obtain ⟨m, k⟩ := D.exists_order (x := a) (by rintro rfl; simp at h)
  exact ⟨m, e ▸ k _ D.place_mem⟩

theorem class_eq {x : Idele F} (h : ‖Ideles.ev D.place x.1‖ = ‖(ℓ : D.place.adicCompletion F)‖ ^ m) :
    ∃ c ∈ unitsAt F ℓ, (x : Cl F) = D.idele (D.toGL x) * (D.π : Cl F) ^ m * c :=
  ⟨_, D.mem_unitsAt.2 ⟨(D.idele (D.toGL x) * D.π ^ m)⁻¹ * x, ⟨by simp, by
    rw [Units.val_mul, map_mul, Ideles.ev_inv, Units.val_mul, map_mul, Ideles.ev_zpow]; simp [← h, (Ideles.norm_ev_pos _ x).ne']⟩, rfl⟩,
    congrArg QuotientGroup.mk (mul_inv_cancel_left _ x).symm⟩

theorem toGL_diag {f : Fˣ} (h : D.num a = f) : (D.toGL (Ideles.diag f)).1.1 = (times Q a).map (algebraMap ℚ _) := by
  rw [coe_toGL, Ideles.diag_val, ← h, proj_num, map_times]; rfl

@[simp] theorem class_diag (f : Fˣ) : (Ideles.diag f : Cl F) = 1 := (QuotientGroup.eq_one_iff _).2 ⟨f, rfl⟩

theorem class_ell (h : t.1.1 = ℓ) : (D.idele t : Cl F) = (D.π : Cl F)⁻¹ := by
  have : D.idele t * D.π = Ideles.diag (.mk0 (ℓ : F) (NeZero.ne _)) := D.idele_ext (by
    rw [map_mul, toGL_π, mul_one, toGL_idele]
    exact Subtype.ext (Units.ext (h.trans (map_natCast (D.mat.comp (algebraMap F _)) ℓ).symm))) (by simp)
  rw [eq_inv_iff_mul_eq_one, ← QuotientGroup.mk_mul, this, class_diag]

theorem rational_iff : (∃ γ, t.1 = rationalAdelicGL γ) ↔ ∃ f, t = D.toGL (Ideles.diag f) := by
  constructor
  · rintro ⟨γ, h⟩
    refine ⟨.mk0 (D.num (γ.1 *ᵥ ![1, 0])) fun e => ?_, (D.toGL_eq_iff.2 ((D.proj_num _).trans ?_)).symm⟩
    · simpa using eq_zero_of_mulVec_eq_zero γ.det_ne_zero (D.num.map_eq_zero_iff.1 e)
    · ext1 i; fin_cases i <;> simp [h, mulVec, vecHead, vecTail]
  · rintro ⟨f, rfl⟩
    exact ⟨.mkOfDetNeZero _ (det_pos D.imaginary (a := D.num.symm f) (by simp)).ne', Units.ext (D.toGL_diag (by simp))⟩

theorem exists_idele (c : Cl F) : ∃ t, ∃ u ∈ unitsAt F ℓ, c = D.idele t * u := by
  induction c using QuotientGroup.induction_on with | H x
  obtain ⟨m, h⟩ := D.exists_norm_eq x
  obtain ⟨u, a, b⟩ := D.class_eq (x := x * Ideles.diag (.mk0 (ℓ : F) (NeZero.ne _)) ^ (-m)) (m := 0) (by
    rw [Units.val_mul, map_mul, Ideles.ev_zpow]; simp [← h, (Ideles.norm_ev_pos _ x).ne'])
  rw [QuotientGroup.mk_mul, QuotientGroup.mk_zpow, class_diag, _root_.one_zpow, mul_one, zpow_zero, mul_one] at b
  exact ⟨_, u, a, b⟩

theorem class_eq_iff : (∃ m : ℤ, ∃ u ∈ unitsAt F ℓ, (D.idele t : Cl F) = (D.π : Cl F) ^ m * u) ↔ ∃ γ, t.1 = rationalAdelicGL γ := by
  rw [D.rational_iff]; constructor
  · rintro ⟨m, _, h, e⟩
    obtain ⟨x, ⟨k, -⟩, rfl⟩ := D.mem_unitsAt.1 h
    obtain ⟨f, e⟩ := QuotientGroup.eq.1 (show ((D.π ^ m * x : Idele F) : Cl F) = D.idele t from e.symm)
    exact ⟨f, by rw [show Ideles.diag f = _ from e]; simp [k]⟩
  · rintro ⟨f, rfl⟩
    obtain ⟨m, h⟩ := D.exists_norm_eq (D.idele (D.toGL (Ideles.diag f)) * (Ideles.diag f)⁻¹)
    exact ⟨m, by simpa using D.class_eq h⟩

def integral : AddSubgroup (Plane ℓ) := (Ideles.integral F).toAddSubgroup.comap D.lift

theorem mem_integral : u ∈ D.integral ↔ D.lift u ∈ Ideles.integral F := .rfl
theorem isOpen_integral : IsOpen (D.integral : Set (Plane ℓ)) := Ideles.isOpen_integral.preimage D.continuous_lift
theorem realAddr_mem (a) : realAddr ℓ a ∈ D.integral := fun v => by simp

theorem mem_integral_iff {x} : x ∈ Ideles.integral F ↔ ‖Ideles.ev D.place x‖ ≤ 1 ∧ D.proj x ∈ D.integral := by
  have e := (D.proj_eq_iff.1 (D.proj_lift (D.proj x))).2
  refine ⟨fun h => ⟨h _, fun v => ?_⟩, fun h v => ?_⟩ <;> obtain rfl | n := eq_or_ne v D.place
  exacts [by simp, e v n ▸ h v, h.1, e v n ▸ h.2 v]

theorem isCompact_integral {C : Set (Fin 2 → ℝ)} (h : IsCompact C) : IsCompact {u | (fun i => (u i).1) ∈ C ∧ u ∈ D.integral} := by
  simpa [mem_integral] using D.isClosedEmbedding_lift.isCompact_preimage (Ideles.isCompact_cylinder (D.real.toHomeomorph.isCompact_preimage.2 h))

theorem integral_le : Line.integral ℓ ≤ D.integral := fun u h v => by
  obtain rfl | n := eq_or_ne v D.place
  · simp
  obtain ⟨p, m⟩ := D.exists_away n
  simpa using D.norm_ev_le (x := D.lift u) m one_ne_zero fun i => by rw [proj_lift]; exact (h i trivial).2 p

theorem integral_eq (g : Generates Q) : D.integral = Line.integral ℓ := le_antisymm (fun u h i _ => ⟨trivial, fun p => by
  simpa using (D.clears_one g).norm_proj_le (x := D.lift u) p one_ne_zero i fun v _ => by simpa using h v⟩) D.integral_le

variable (t u m a)

theorem proj_site : D.proj (Ideles.site (D.idele t * D.π ^ m) (D.lift u) (D.num a)) = u + t.1 • addr ℓ a := by
  rw [Ideles.site, map_add, proj_smul]; simp

theorem arch_site : arch (Ideles.site (D.idele t * D.π ^ m) (D.lift u) (D.num a)) = arch (D.lift (u + t.1 • addr ℓ a)) :=
  (D.proj_eq_iff.1 (by rw [proj_site, proj_lift])).1

theorem ev_site (h : v ≠ D.place) : Ideles.ev v (Ideles.site (D.idele t * D.π ^ m) (D.lift u) (D.num a)) = Ideles.ev v (D.lift (u + t.1 • addr ℓ a)) :=
  (D.proj_eq_iff.1 (by rw [proj_site, proj_lift])).2 v h

theorem norm_site_le : ‖Ideles.ev D.place (Ideles.site (D.idele t * D.π ^ m) (D.lift u) (D.num a))‖ ≤ 1 ↔ a ∈ disc ℓ m := by
  have : (0 : ℝ) < ℓ := mod_cast (Fact.out : ℓ.Prime).pos
  simp only [Ideles.site, map_add, ev_lift, zero_add, Units.val_mul, map_mul, ev_idele, one_mul, Ideles.ev_zpow, ev_π, norm_mul, norm_zpow, norm_ell,
    Ideles.ev_algebraMap, norm_place]
  rw [_root_.inv_zpow, inv_mul_le_one₀ (by positivity), ← zpow_natCast (ℓ : ℝ), zpow_comm, zpow_natCast, sq_le_sq₀ (by positivity) (by positivity),
    max_le_iff, mem_disc, Fin.forall_fin_two]

theorem site_mem_integral :
    Ideles.site (D.idele t * D.π ^ m) (D.lift u) (D.num a) ∈ Ideles.integral F ↔ a ∈ disc ℓ m ∧ u + t.1 • addr ℓ a ∈ D.integral := by
  rw [D.mem_integral_iff, norm_site_le, proj_site]

end Maass.Legs.AutomorphicFormDictionary

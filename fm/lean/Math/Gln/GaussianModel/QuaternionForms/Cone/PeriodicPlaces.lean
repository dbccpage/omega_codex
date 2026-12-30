import Gln.GaussianModel.QuaternionForms.Cone.ZetaOrbits
import Gln.GaussianModel.QuaternionForms.Completion.Theorems
import Gln.GaussianModel.QuaternionForms.Position.Main
import Gln.GaussianModel.QuaternionForms.Tree.Results
import Gln.GaussianModel.QuaternionForms.Disc.GreenMeasure.Theorems

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent MeasureTheory Set Filter Cone Translations
open GaussianFoundations (Flow)
open scoped ENNReal
variable {L : Type} [CField L] {Z : Flow} {α : Translations L Z} {κ : Measure Z} {o o' : α.Place} {v w : Spot}

def Translations.Place.IsOver (o : α.Place) (v : Spot) : Prop := range (pos : o.D → ℝ) = v.periods

namespace Translations.Place.IsOver
variable (h : o.IsOver v)
include h

theorem unique (k : o.IsOver w) : v = w := Spot.periods_injective (h.symm.trans k)

theorem smul (σ : Z) : (σ • o).IsOver v := Eq.trans (b := range (pos : o.D → ℝ)) (subset_antisymm
  (range_subset_iff.2 fun τ : (σ • o).D => mem_range.2 ⟨(⟨_, o.mem_D_smul.1 τ.2⟩ : o.D), by simp [← Cocompact.pos_coe]⟩)
  (range_subset_iff.2 fun τ : o.D => ⟨⟨σ * τ * σ⁻¹, o.mem_D_smul.2 (by simp [mul_assoc])⟩, by simp [← Cocompact.pos_coe]⟩)) h

theorem covolume : covolume o.D = v.vol := by cases v; exacts [(Spot.line h).covolume_eq, (Spot.cyclic h).covolume_eq]

end Translations.Place.IsOver

def Translations.Place.Completion.measure (C : o.Completion) (v : Spot) : Measure Z := ENNReal.ofReal v.vol • C.disc.crossing.map (↑)

theorem PreDisc.Obeys.crossing_pos {F D : Type} [VField F] [VComplete F] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] {S : Scaling F D}
    {Δ : Disc S} {Y} (h : Δ.Obeys Y) : Δ.crossing.restrict (pos ⁻¹' Ioi 0) = (Y.measure 1 1).restrict (pos ⁻¹' Ioi 0) :=
  Measure.restrict_congr_mono (fun _ m => m.out.ne') h.crossing

theorem Translations.Place.Completion.local (C : o.Completion) (h : o.IsOver v) {Y} (y : C.disc.Obeys Y) : Local v (C.measure v) Y (Cocompact.incl o.D) :=
  ⟨h, by rw [measure, Measure.restrict_smul, Measure.restrict_map measurable_subtype_coe (Z.measurable_pos measurableSet_Ioi), ← y.crossing_pos]; rfl⟩

variable (α κ) in
structure Cone.Arithmetic : Prop where
  closed : AlgClosed (Const L)
  curve : Nonempty (GlobalCurve α κ)
  crossing : ∃ S, IsCrossing κ S

namespace Cone.Arithmetic
variable (A : Arithmetic α κ)
include A

theorem full : GaussianFoundations.Zeros.Full κ := A.crossing.choose_spec.full

theorem sum {I : Type} {o : I → α.Place} (t : Place.Transversal o) (C : ∀ i, (o i).Completion) {Y : ∀ i, Shape (o i).D} (y : ∀ i, (C i).disc.Obeys (Y i))
    {s} (p : s ⊆ Ioi 0) (m : MeasurableSet s) : GaussianFoundations.Zeros.primeMeasure s = ∑' i, .ofReal (covolume (o i).D) * (Y i).measure 1 1 (pos ⁻¹' s) := by
  have := A.closed
  rw [← A.full, Measure.restrict_eq_self _ p, Measure.map_apply Z.measurable_pos m, ← lintegral_indicator_one (Z.measurable_pos m),
    A.curve.some.lintegral_class t C (measurable_one.indicator (Z.measurable_pos m)) (by classical simp [indicator_apply, Z.pos_mul])]
  refine tsum_congr fun i => congrArg _ ((lintegral_indicator_one (measurable_pos m)).trans ?_)
  rw [← Measure.restrict_eq_self _ (preimage_mono p), (y i).crossing_pos, Measure.restrict_eq_self _ (preimage_mono p)]

theorem exists_transversal : ∃ o : Spot → α.Place, (∀ v, (o v).IsOver v) ∧ ∀ o', ∃ (v : Spot) (σ : Z), σ • o v = o' := by
  obtain ⟨_, ⟨G⟩, -⟩ := id A
  obtain ⟨I, _, o, t⟩ := G.exists_transversal
  have C (i) := (G.nonempty_completion (o i)).some
  choose Y y using fun i => (C i).disc.exists_obeys.imp fun _ => And.left
  obtain ⟨e, per⟩ := exists_equiv Y (vol := fun i => covolume (o i).D) (fun _ => (·.covolume_eq)) (fun _ _ => (·.covolume_eq)) fun _ => A.sum t C y
  exact ⟨o ∘ e.symm, fun v => (per _).trans (by simp), fun o' => let ⟨i, k, _⟩ := t o'; ⟨e i, by simpa⟩⟩

theorem exists_place (v : Spot) : ∃ o : α.Place, o.IsOver v := let ⟨_, h, _⟩ := A.exists_transversal; ⟨_, h v⟩

theorem exists_spot (o : α.Place) : ∃ v, o.IsOver v := by
  obtain ⟨_, h, k⟩ := A.exists_transversal
  obtain ⟨v, σ, rfl⟩ := k o
  exact ⟨v, (h v).smul σ⟩

theorem conjugate (a : o.IsOver v) (b : o'.IsOver v) : ∃ σ : Z, σ • o = o' := by
  obtain ⟨_, h, k⟩ := A.exists_transversal
  obtain ⟨w, σ, rfl⟩ := k o; obtain rfl := a.unique ((h w).smul σ)
  obtain ⟨w, τ, rfl⟩ := k o'; obtain rfl := b.unique ((h w).smul τ)
  exact ⟨τ * σ⁻¹, by simp [mul_smul]⟩

theorem nonempty_completion (o : α.Place) : Nonempty o.Completion := have := A.closed; A.curve.some.nonempty_completion o

theorem transversal {o : Spot → α.Place} (h : ∀ v, (o v).IsOver v) : Place.Transversal o := fun o' =>
  let ⟨v, k⟩ := A.exists_spot o'; ⟨v, A.conjugate (h v) k, fun w ⟨σ, e⟩ => ((h w).smul σ).unique (e ▸ k)⟩

theorem ne_top {o : Spot → α.Place} (h : ∀ v, (o v).IsOver v) (C : ∀ v, (o v).Completion) {Y : ∀ v, Shape (o v).D} (y : ∀ v, (C v).disc.Obeys (Y v)) :
    (Y none).image (inertia _) ≠ ⊤ := fun top => by
  obtain ⟨s, sub, m, one, -⟩ := Spot.exists_window none
  have p : s ⊆ Ioi 0 := fun _ k => (sub k).1.1
  have sum := A.sum (A.transversal h) C y p m
  obtain ⟨ρ, -, e, map⟩ := exists_base (Y none)
  rw [tsum_eq_single none, (h none).covolume, ← Measure.map_apply measurable_pos m, map, Spot.map_haar (h none), ← Measure.restrict_eq_self _ sub, Spot.primeMeasure_restrict_own,
    Measure.smul_apply, smul_eq_mul, ENNReal.mul_right_inj (by simp [Spot.vol]) (by simp), withDensity_apply _ m, withDensity_apply _ m,
    Measure.restrict_restrict_of_subset p, setLIntegral_congr_fun (f := ρ) (g := fun _ => 1) m] at sum
  · refine (setLIntegral_strict_mono m (by simp [one]) (by simp only [Spot.density, Option.elim]; fun_prop) (by simp [one]) (.of_forall fun ξ k => ?_)).ne' sum
    exact ENNReal.one_lt_ofReal.2 ((one_lt_inv₀ (sub_pos.2 (pow_lt_one₀ (by positivity) (radius_lt (p k)) (by simp)))).2 (sub_lt_self _ (by positivity)))
  · refine (Spot.line (h none)).forall.2 fun σ k => ?_
    rw [e, baseDensity, top, newton_top_one (by simpa using (radius_lt (p k)).le)]
  rintro (_ | q) n
  · cases n rfl
  exact mul_eq_zero_of_right _ (measure_eq_zero_iff_ae_notMem.2 (.of_forall fun σ k => (sub k).2 (mem_iUnion₂.2 ⟨q, nofun, (h q).le ⟨σ, rfl⟩⟩)))

theorem splits {o : Spot → α.Place} (h : ∀ v, (o v).IsOver v) (C : ∀ v, (o v).Completion) : Splits κ (fun v => (o v).D) fun v => (C v).measure v := by
  obtain ⟨_, ⟨G⟩, S, ⟨𝓔, cr, -⟩, -⟩ := id A
  choose Y y using fun v => (C v).disc.exists_obeys.imp fun _ => And.left
  have emb (v) : Topology.IsClosedEmbedding ((↑) : (o v).D → Z) := (Cocompact.closed (D := (o v).D)).isClosedEmbedding_subtypeVal
  have fin (v) {K} (c : IsCompact K) (n : 1 ∉ K) : (C v).measure v K < ⊤ := by
    rw [Place.Completion.measure, Measure.smul_apply, (emb v).measurableEmbedding.map_apply]
    refine ENNReal.mul_lt_top (by simp) ((Measure.restrict_le_self _).trans_lt ((C v).disc.green_lt_top ((emb v).isCompact_preimage c) fun σ m e => n ?_))
    obtain rfl := (C v).S.move_injective (x := .id _) (by simp [Point.depth]) (((C v).S.move_one _).trans e)
    exact m
  have mem (v) : ∀ᵐ z ∂(C v).measure v, z ∈ (o v).D ∧ z ≠ 1 := Measure.ae_smul_measure ((emb v).measurableEmbedding.ae_map_iff.2 <|
    ae_restrict_of_forall_mem (.compl (.singleton _)) fun σ n => ⟨σ.2, by simpa using n⟩) _
  have sum : κ = .sum fun v => conjMean ((C v).measure v) := Measure.ext_of_lintegral _ fun f m => by
    have _ (v : Spot) : SigmaFinite ((C v).measure v) := sigmaFinite_of ((mem v).mono fun _ => And.right) (fin v)
    let F (z : Z) := ∫⁻ g, f (g * z * (g : Z)⁻¹) ∂GaussianFoundations.Zeros.haar Z
    have mF : Measurable F := Measurable.lintegral_prod_right' (f := fun x : Z × Z.ker => f (x.2 * x.1 * (x.2 : Z)⁻¹)) (by fun_prop)
    have := sigmaFinite_of (measure_eq_zero_iff_ae_notMem.1 cr.one) cr.finite
    refine .trans ?_ ((G.lintegral_class (A.transversal h) C mF fun σ τ => ?_).trans ?_)
    · rw [lintegral_lintegral_swap (by fun_prop)]
      simp [fun g : Z => (MeasurePreserving.mk (by fun_prop) (cr.conj g)).lintegral_comp m]
    · refine .trans ?_ (lintegral_mul_right_eq_self _ ⟨Z.phase σ, Z.pos_phase σ⟩)
      rw [show σ * τ * σ⁻¹ = Z.phase σ * τ * (Z.phase σ)⁻¹ by rw [Z.phase_apply, Z.real_comm]; simp [mul_assoc, Z.real_comm _ τ, ← mul_assoc (Z.real _) τ]]
      simp [F, mul_assoc]
    rw [lintegral_sum_measure]; congr 1; ext v
    rw [conjMean, lintegral_map m (by fun_prop), lintegral_prod_symm _ (by fun_prop), Place.Completion.measure, lintegral_smul_measure,
      (emb v).measurableEmbedding.lintegral_map, (h v).covolume]; rfl
  have line := (y none).crossing_eq (Spot.line (h none)) (A.ne_top h C y)
  refine ⟨fun _ => Cocompact.closed, fun v => (image_eq_range ..).trans (h v), mem, fin, fun {v z} m n => ?_, sum, fun t => ?_⟩
  · have le : ((Y v).measure 1 1).restrict {1}ᶜ ≤ (C v).disc.crossing := by
      obtain _ | p := v
      · exact Measure.restrict_le_self.trans line.ge
      rw [← (C p).disc.crossing.restrict_add_restrict_compl (s := inertia (o p).D) isCompact_inertia.measurableSet,
        ← ((Y p).measure 1 1).restrict_add_restrict_compl (s := inertia (o p).D) isCompact_inertia.measurableSet, Measure.restrict_add]
      refine add_le_add ?_ (Measure.restrict_le_self.trans (y p).crossing.ge)
      have := (Spot.cyclic (h p)).discrete
      rw [(y p).crossing_inertia]; exact Measure.restrict_mono le_rfl (Measure.le_add_right le_rfl)
    refine (Measure.mem_support_iff_forall _).2 fun U u => ?_
    rw [Place.Completion.measure, Measure.smul_apply, (emb v).measurableEmbedding.map_apply]
    refine ENNReal.mul_pos (by simp [v.vol_pos]) fun e => ?_
    replace e := le.absolutelyContinuous e
    rw [Measure.restrict_apply' (.compl (.singleton _))] at e
    exact (Measure.measure_pos_of_mem_nhds (haar (o v).D) (x := ⟨z, m⟩) (inter_mem ((emb v).continuous.continuousAt u) (compl_singleton_mem_nhds (by simpa)))).ne'
      (withDensity_absolutelyContinuous' (Continuous.aemeasurable (by fun_prop)) (.of_forall fun σ => ((Y v).density_pos 1 1 σ).ne') e)
  rw [Place.Completion.measure, Measure.smul_apply, (emb _).measurableEmbedding.map_apply, line]
  exact mul_eq_zero_of_right _ (withDensity_absolutelyContinuous _ _ ((Spot.line (h none)).haar_fibre t))

theorem exists_splits (h : o.IsOver v) (C : o.Completion) : ∃ D μ, Splits κ D μ ∧ D v = o.D ∧ μ v = C.measure v := by
  have pick (w : Spot) : ∃ (o' : α.Place) (C' : o'.Completion), o'.IsOver w ∧ (w = v → o'.D = o.D ∧ C'.measure w = C.measure v) := by
    obtain rfl | n := eq_or_ne w v
    exacts [⟨o, C, h, by simp⟩, let ⟨o, h⟩ := A.exists_place w; ⟨o, (A.nonempty_completion o).some, h, by simp [n]⟩]
  choose o' C' k e using pick
  exact ⟨_, _, A.splits k C', e v rfl⟩

end Cone.Arithmetic
end QuaternionForms

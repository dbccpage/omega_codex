import Gln.GaussianModel.QuaternionForms.Galois.DirectIntegral

noncomputable section
namespace GaussianFoundations.Laurent
open Set Function MeasureTheory Filter Topology

variable {F L : Type} [OpField F] [OpField L]

namespace Label.Integrand
open Lin.Sub Op
variable {T : Type*} [MeasurableSpace T]

theorem hasIntegral {M : Lin} [Tensor M] [Complete M] [Products M] {u : Label (Op M) T} {b : T → Op M} (h : u.Integrand b) :
    u.events.HasIntegral (fun t => (b t).graph) (u.directIntegral₂ b).graph := by
  obtain ⟨s, a, -⟩ := h.exists_approx
  have i {y : Op M} (a : y ⫫ u) V : Indep y.graph (u.events V) := by
    obtain ⟨S, p, q⟩ := Op.apart_iff.1 (apply_apart (B := V) a.symm).symm
    exact ⟨S, p, (On Sᶜ).map q⟩
  have k : u.events.HasIntegral (fun t => (b t).graph) _ := ⟨⟨continuous_graph.comp_stronglyMeasurable h.1, fun t => i (h.2.apply t)⟩, rfl⟩
  refine ⟨k.1, tendsto_nhds_unique (k.tendsto_sum (C := fun n => (s n).map Op.graph) (fun n t => i (a.1 n t)) fun t => (continuous_graph.tendsto _).comp (a.2 t))
    (((continuous_graph.tendsto _).comp (h.tendsto a)).congr fun n => .symm ?_)⟩
  refine eq_of_le_of_rk_le (Finset.sup_le (SimpleFunc.forall_mem_range.2 fun t v ⟨p, q⟩ => ?_)) ?_
  · obtain ⟨x, y, rfl⟩ : ∃ x y, Sum.elim x y = v := ⟨_, _, Sum.elim_comp_inl_inr v⟩
    set V := (s n).map Op.graph ⁻¹' {(s n).map Op.graph t}
    have e : Riemann.sum u (s n) * u V = s n t * u V := by
      rw [← (Riemann.commute (a.1 n) V).eq, Riemann.mul_sum (y := s n t) (SimpleFunc.measurableSet_fiber ..) (by simp [V]), (apply_apart (a.1 n t).symm).commute.eq]
    have w : u V (x ()) = x () := (mem_range_idem (u.idem V)).1 (mem_pow.1 q (.inl ()))
    have := DFunLike.congr_fun e (x ())
    rw [Op.mul_apply, Op.mul_apply, w] at this
    exact rel_graph.2 (this.trans (rel_graph.1 p))
  · rw [(Galois.Label.hasIntegral_sum (C := (s n).map Op.graph) fun t => i (a.1 n t)).rk_eq]; simp

theorem events_mem {u : Label L T} {b : T → L} (h : u.Integrand b) {φ : F →ₒ L} (m : u.directIntegral₂ b ∈ Set.range φ) {B : Set ℝ} (k : MeasurableSet B) :
    u {t | ‖b t‖ ∈ B} ∈ Set.range φ := by
  have i := (h.image (toOp L)).hasIntegral
  rw [← h.map_directIntegral] at i
  obtain ⟨S, c, p, q⟩ := (h.image (toOp L)).2.exists_countable
  have o : (u.image (toOp L)).events.In (On S) := fun V => (On S).map (Op.lies_iff.1 (q.of fun g e => by rw [← smul_apply, e]))
  have a t := Op.lies_iff.1 (p.apply t)
  have pack := ((hasProducts_range φ.toLin).2 inferInstance).packings
  have x := φ.range_toLin.2 m
  have gt s := (i.map .snd).event_mem pack (φ.toLin.range.map x) c o (fun t => (On Sᶜ).map (a t)) s
  have lt s := (i.comap .inl).event_mem pack (φ.toLin.range.comap x) c o (fun t => (On Sᶜ).comap (a t)) (1 - s)
  simp only [← Op.range.eq_1, ← Op.ker.eq_1, rk_range, rk_ker, OpHom.rank_map, sub_lt_sub_iff_left] at gt lt
  have r := h.1.norm.measurable
  have : ((u.image (toOp L)).map _ r).events.In φ.toLin.range.toClass := by
    refine Galois.Label.in_of_generators _ (borel_eq_generateFrom_Ioi ℝ) φ.toLin.range.closed (forall_mem_range.2 fun s => ?_)
    simp only [events_apply, compl_Ioi, map_apply _ measurableSet_Ioi, map_apply _ measurableSet_Iic]
    refine ⟨gt s, ?_⟩
    have := (u.image (toOp L)).tendsto (B := fun n => {t | ‖b t‖ < s + 1 / (n + 1)}) (fun n => r measurableSet_Iio) (r (measurableSet_Iic (a := s)))
      (.of_forall fun t => by
        obtain l | l := le_or_gt ‖b t‖ s
        · exact .of_forall fun n => iff_of_true (lt_add_of_le_of_pos l Nat.one_div_pos_of_nat) l
        · filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const (sub_pos.2 l)] with n e
          exact iff_of_false (fun (h : _ < _) => by linarith) l.not_ge)
    exact (φ.toLin.range.closed Unit).mem_of_tendsto (((show Continuous fun x : Op (lin L) => x.graph.map Mat.snd by fun_prop).tendsto _).comp this)
      (.of_forall fun n => lt _)
  have := events_in.1 this B
  rw [map_apply _ k] at this
  exact φ.range_toLin.1 this

end Label.Integrand

namespace OpAction
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [CGroup G] {ρ : OpAction G L} {u : Label L G} {a : L} {φ : F →ₒ L}

theorem Over.exists_isNormal (o : ρ.Over φ) (f : ρ.Faithful) {γ : Type*} [MulAction Sym γ] [Nominal γ] (z : γ) : ∃ u, ρ.IsNormal u ∧ u ⫫ z :=
  let ⟨u, m⟩ := o.exists_label f (.id G); let ⟨a, p⟩ := Frame.exists_fresh z; ⟨u a, fun g => m g a, p.hom u⟩

theorem IsNormal.law (n : ρ.IsNormal u) : u.law = haarLaw G := by
  have : u.law.IsMulRightInvariant := ⟨fun g => (congrArg Label.law (n g)).symm⟩
  have : IsProbabilityMeasure u.law.inv := ⟨by simp⟩
  rw [← u.law.inv_inv, eq_haarLaw_of_left u.law.inv, Measure.inv_eq_self]

theorem integrand_conj (ρ : OpAction G L) (h : a ⫫ u) : u.Integrand fun g => ρ g⁻¹ a :=
  ⟨((ρ.continuous a).comp continuous_inv).stronglyMeasurable, h.of (by simp +contextual [funext_iff, ← map_smul])⟩

theorem IsNormal.directIntegral_mem_range (n : ρ.IsNormal u) (o : ρ.Over φ) (h : a ⫫ u) : (u.directIntegral₂ fun g => ρ g⁻¹ a) ∈ range φ := o.mem_range.2 fun d => by
  have i := ρ.integrand_conj h
  rw [i.map_directIntegral, n d, Label.Integrand.directIntegral_map (i.image _).1 ((Label.image_apart_iff _).1 (i.image (ρ d)).2.symm).symm]
  simp [ρ.mul_apply]

end GaussianFoundations.Laurent.OpAction

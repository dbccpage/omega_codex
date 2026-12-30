import Gln.GaussianModel.SteinbergForms.Legs.Places.TwistedPlaces

noncomputable section
namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Motives Filter Topology MeasureTheory SteinbergForms.Legs
open GaussianFoundations.Ideles (Place pnorm primeClass flow toFlow)
open Maass.Legs (Cl Factors Selects eventually_primesAbove eventually_le_covers eventually_fieldOf_le)
open Maass.Legs.Square
open SteinbergRankThree (Origin)

namespace Legs
variable {K : Type} [Field K] [NumberField K] {L : Lin} [World L] {D : PrimeDivisors L Nat.Primes} {div : Place K → L.Div} {A : Cl K → L.Sub Unit}

variable (div A) in
structure IsClassCode : Prop where
  uniformContinuous : UniformContinuous fun z => A ((toFlow K).symm z)
  cheap : ∀ ε > 0, ∃ C, ∀ c, ∃ X, Bdl X ∧ dist X (A c) ≤ ε ∧ ht X ≤ C * Real.exp (Ideles.pos c)
  congruent : ∀ ε > 0, ∃ h > 0, ∀ᶠ 𝔭 in cofinite, (pnorm 𝔭).Prime → ∀ c,
    distAt ((h * Real.exp (Ideles.pos c) * Real.log (pnorm 𝔭)) • div 𝔭) (A (c * primeClass 𝔭)) (A c) ≤ ε

theorem IsClassCode.continuous (a : IsClassCode div A) : Continuous A := by
  simpa [Function.comp_def] using a.uniformContinuous.continuous.comp (map_continuous (toFlow K))

theorem IsClassCode.of_theta (a : IsThetaCode div A) : IsClassCode div A :=
  ⟨a.uniformContinuous, a.cheap, fun ε e => (a.congruent ε e).imp fun _ => .imp_right (·.mono fun _ h _ c => by simpa using h c 1)⟩

theorem exists_classes [Sheaves L] [Places L] (h : Factors D div) : ∃ θ : Classes D (flow K), (∀ 𝔭, selecting D div 𝔭 ⊆ θ.given) ∧
    ∀ {A}, IsClassCode div A → θ.IsCode fun z => A ((toFlow K).symm z) := by
  obtain ⟨θ, eq, -⟩ := Maass.Legs.Square.exists_classes h
  have n : (0 : ℝ) < Module.finrank ℚ K := mod_cast Module.finrank_pos
  refine ⟨{ SteinbergRankThree.Line.Flowing.classes (flow K) h with cls := θ.cls, measurable := θ.measurable, pos_cls := θ.pos_cls }, Set.subset_iUnion _,
    fun {A} a => ⟨a.uniformContinuous, fun ε e => (a.cheap ε e).imp fun C k z => k _, fun ε e => ?_⟩⟩
  obtain ⟨η, pos, lt⟩ := exists_pos_mul_lt e (Real.log 4 * Real.exp (2 * 1))
  obtain ⟨t, pt, k⟩ := a.congruent (η / Module.finrank ℚ K * ε) (by positivity)
  refine ⟨t, pt, (toFlow K).surjective.forall.2 fun z => (eventually_primesIn ((eventually_union h).and (eventually_primesAbove.2 k)) (2 * 1)).mono fun P k => ?_⟩
  refine (window_le (ℓ := 2 * 1) (c := .ofReal η) fun p m => ?_).trans (by rw [← ENNReal.ofReal_mul' pos.le]; exact ENNReal.ofReal_le_ofReal lt.le)
  refine (measure_mono ?_).trans ((k p m).1 (fun 𝔭 => {v | pnorm 𝔭 = p ∧ Selects D div p v 𝔭 ∧
    ε ≤ thickDist D (p, v) (t * Real.exp (Ideles.pos z)) (A z) (A (z * (primeClass 𝔭)⁻¹))}) η fun 𝔭 above => ?_)
  · rintro v ⟨g, d⟩
    obtain ⟨𝔭, o⟩ := Set.mem_iUnion.1 g
    simp only [(eq 𝔭 _ o).2] at d
    exact Set.mem_biUnion o.2.mem ⟨o.1, o.2, d.le⟩
  by_cases deg : pnorm 𝔭 = p
  swap; · simp [deg]
  refine (measure_mono fun v => And.right).trans ((h.markov_thickDist _ _ (by positivity) e p 𝔭).trans (ENNReal.ofReal_le_ofReal ((div_le_iff₀ e).2 ?_)))
  simpa [deg, Real.exp_add, Real.exp_neg, Real.exp_log (prime_pos p), div_eq_mul_inv, mul_assoc] using (k p m).2 𝔭 above (deg ▸ p.2) (z * (primeClass 𝔭)⁻¹)
end Legs

variable {O : Origin} [Sheaves O.L] [Places O.L] (C : TrueCover O) {K : Type} [Field K] [NumberField K] {i : K →+* Qbar}

class TrueCover.Large : Prop extends C.Usual where
  codes {K : Type} [Field K] [NumberField K] (i : K →+* Qbar) : SteinbergRankThree.Weil.HasCodes (RayClassTheory.primeDiv O.W i) C.N

theorem eventually_large : ∀ᶠ C in trueCovers O, C.Large := by
  filter_upwards [eventually_usual, eventually_trueCovers (eventually_countable_forall.2 fun n =>
    SteinbergRankThree.Weil.eventually_hasCodes (algebraMap (Fields.layer n) Qbar) O.codes)] with C _ h
  exact ⟨fun i => let ⟨n, f, e⟩ := exists_factor i; e ▸ (h n).comp f⟩

theorem TrueCover.real_mem_group (i : K →+* Qbar) (t) : C.Z.real t ∈ (C.W.artin i).group := C.W.mem_group.2 (by simp)

variable [C.Large]

theorem TrueCover.mem_of_fixed {C' : TrueCover O} (l : C.N.field ≤ C'.N.field) {X : O.L.Sub Unit} (m : C'.N.field X)
    (h : ∀ g, C'.Z.pos g = 0 → (∀ {K : Type} [Field K] [NumberField K] (i : K →+* Qbar), (g, 1) ∈ (C'.W.artin i).rel) → C'.N.act g X = X) : C.N.field X := by
  obtain ⟨q, r⟩ := Maass.Legs.exists_restricts C'.N C.N l
  refine C'.N.facts.intermediate C.N.le l m fun ⟨g, z⟩ fix => h g z fun {K} _ _ i => ?_
  have le : (C'.W.artin i).group ≤ (C.W.artin i).group.comap q.1 := by
    refine group_le (C'.isTrue i) ((Subgroup.isClosed_of_isOpen _ (C.W.artin i).isOpen_group).preimage (map_continuous q))
      (fun t => C.W.mem_group.2 fun a => congr($(Legs.gal_real (C.W.gal.comp q).1 t) (i a))) (most_le_likely ?_)
    filter_upwards [(C.isTrue i).frobenius one_ne_zero] with x h 𝔭 s u a b
    obtain ⟨_, -, k⟩ := h 𝔭 s.2 _ (r.periods a) (by rw [r.pos_eq, b, s.1])
    exact (SteinbergRankThree.Artin.mem_group _).2 ⟨_, k⟩
  have e := Subgroup.relIndex_mul_index le
  rw [Subgroup.index_comap_of_surjective _ (f := q.1) r.surjective, (C.isTrue i).index, (C'.isTrue i).index, mul_eq_right₀ Module.finrank_pos.ne'] at e
  have one : q g = 1 := C.N.faithful _ ((r.pos_eq g).trans z) fun _ _ Y y => (r.act_eq g y).trans (fix _ Y y)
  obtain ⟨c, k⟩ := (SteinbergRankThree.Artin.mem_group _).1 (Subgroup.relIndex_eq_one.1 e (show q g ∈ (C.W.artin i).group from one ▸ one_mem _))
  rwa [SteinbergRankThree.Weil.eq_one_of_levels (c := c) fun M n => (Large.codes (C := C) i M n).elim fun I m => I.faithful _ fun d =>
    ((C'.isTrue i).theta I.isThetaCode (fun d => l (m d)) k d).symm.trans (fix _ _ (m d))] at k

variable {A : Cl K → O.L.Sub Unit} (a : IsClassCode (RayClassTheory.primeDiv O.W i) A)
include a

theorem Legs.IsClassCode.act_of_mem (m : ∀ d, C.N.field (A d)) {z c} (r : (z, c) ∈ (C.W.artin i).rel) (d) : C.N.act z (A d) = A (d * c) :=
  eq_of_forall_dist_le fun ε e => by
    obtain ⟨θ, given, code⟩ := exists_classes (O.codes.factors i)
    obtain ⟨M, n, near⟩ := Ideles.exists_U_subset (Metric.tendsto_nhds.1 ((a.continuous.comp (continuous_const_mul (d * c))).tendsto 1) ε e)
    obtain ⟨I, k⟩ := TrueCover.Large.codes (C := C) i M n
    obtain ⟨w, -, h⟩ := (C.isTrue i).code ((code a).sum (code (.of_theta I.isThetaCode))) (fun _ => C.N.field.prod (m _) (k _)) (.of_forall given) z
      ((SteinbergRankThree.Artin.mem_group _).2 ⟨c, r⟩)
    obtain ⟨w, rfl⟩ := (toFlow K).surjective w
    replace h d : C.N.act z (A d) = A (d * w) ∧ C.N.act z (I.A d) = I.A (d * w) := by
      have := h (toFlow K d)
      rw [(C.N.act z).map_prod (m _) (k _)] at this
      exact ⟨Lin.Sub.ext fun x => by simpa using congr(Sum.elim x (fun _ : Unit => 0) ∈ $this), Lin.Sub.ext fun x => by simpa using congr(Sum.elim (fun _ : Unit => 0) x ∈ $this)⟩
    simpa [(h d).1] using le_of_lt (near (SteinbergRankThree.Weil.div_mem_level I fun d => (h d).2.symm.trans ((C.isTrue i).theta I.isThetaCode k r d))).out

theorem Legs.IsClassCode.mem (d) : C.N.field (A d) := by
  obtain ⟨θ, -, code⟩ := exists_classes (O.codes.factors i)
  obtain ⟨C', _, l, m⟩ := (eventually_large.and (eventually_trueCovers ((eventually_le_covers C.N).and (eventually_fieldOf_le (code a))))).exists
  replace m d : C'.N.field (A d) := (fieldOf_le.1 m).2 (toFlow K d)
  exact C.mem_of_fixed l (m d) fun g _ h => by rw [a.act_of_mem C' m (h i), mul_one]

end SteinbergForms

import Gln.GaussianModel.Foundations.SlidingFunctions.Packets.Defs
import Gln.GaussianModel.Foundations.SlidingFunctions.Systems.CharacterOperations
import Gln.GaussianModel.Foundations.SlidingFunctions.ConditionalMeans.TestFunctions
import Gln.GaussianModel.Foundations.Galois.CompactGroups.PeterWeyl
import Gln.GaussianModel.Foundations.Zeros.HarmonicAnalysis.Haar

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Packets
open GaussianFoundations.Motives Systems Filter Topology MeasureTheory Set
open Integers (PrimePlace placesOver window)
open scoped Pointwise
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (T : Tower D Z) {p : Nat.Primes} {z y : Z}
  {H : Subgroup GalQ}

scoped instance : (T.inertia p).Normal := T.normal p

@[simp] theorem galois_real (t : ℝ) : T.galois (Z.real t) = 1 := by
  simpa using TotallyDisconnectedSpace.eq_of_continuous _ (T.galois.continuous.comp Z.continuous_real) t 0

@[simp] theorem galois_phase (z : Z) : T.galois (Z.phase z) = T.galois z := by simp [Z.phase_apply]

theorem phase_conj (g z : Z) : Z.phase g * z * (Z.phase g)⁻¹ = g * z * g⁻¹ := by
  rw [Z.phase_apply, Z.real_comm, mul_assoc g, Z.real_comm]; group

def pre (H : Subgroup GalQ) : Subgroup Z := H.comap T.galois.toMonoidHom

@[simp] theorem mem_pre : z ∈ pre T H ↔ T.galois z ∈ H := .rfl

theorem real_mem_pre (t : ℝ) : Z.real t ∈ pre T H := by simp

theorem isOpen_pre (o : IsOpen (H : Set GalQ)) : IsOpen (pre T H : Set Z) := o.preimage T.galois.continuous

@[simp] theorem index_pre : (pre T H).index = H.index := H.index_comap_of_surjective T.surjective

instance [H.FiniteIndex] : (pre T H).FiniteIndex := ⟨by simpa using Subgroup.FiniteIndex.index_ne_zero⟩

instance [H.Normal] : (pre T H).Normal := Subgroup.normal_comap _

def orbit (p : Nat.Primes) (H : Subgroup GalQ) (z : Z) : Set Z := {y | ∃ g ∈ pre T H, (g * z * g⁻¹)⁻¹ * y ∈ T.inertia p}

theorem isClosed_orbit (o : IsOpen (H : Set GalQ)) : IsClosed (orbit T p H z) := by
  convert (T.isClosed_inertia p).mul_left_of_isCompact
    ((Z.isCompact_ker.inter_right ((pre T H).isClosed_of_isOpen (isOpen_pre T o))).image (f := fun g => g * z * g⁻¹) (by fun_prop))
  refine ext fun y => ⟨fun ⟨g, m, e⟩ => ⟨_, ⟨Z.phase g, by simpa using m, phase_conj ..⟩, _, e, mul_inv_cancel_left ..⟩, ?_⟩
  rintro ⟨_, ⟨g, m, rfl⟩, u, h, rfl⟩
  exact ⟨g, m.2, by rwa [inv_mul_cancel_left]⟩

theorem law_orbit (o : IsOpen (H : Set GalQ)) :
    placesOver D p {v | T.θ (p, v) ∈ orbit T p H z} = volume {g ∈ unitBand Z 0 | g * T.cls p * g⁻¹ ∈ orbit T p H z} :=
  T.law p (isClosed_orbit T o).measurableSet fun _ ⟨g, m, e⟩ _ h => ⟨g, m, by rw [← mul_assoc]; exact mul_mem e h⟩

theorem ae_inClass (p) : ∀ᵐ v ∂placesOver D p, T.InClass p (T.θ (p, v)) := by
  have m := (isClosed_orbit T (p := p) (z := T.cls p) (H := ⊤) isOpen_univ).measurableSet.preimage (T.measurable_θ.comp (measurable_prodMk_left (x := p)))
  refine mem_of_superset ((mem_ae_iff_prob_eq_one m).2 ((law_orbit T (H := ⊤) isOpen_univ).trans ?_)) fun v ⟨g, _, e⟩ => ⟨g, e⟩
  rw [sep_eq_self_iff_mem_true.2 fun g _ => ⟨g, trivial, by rw [inv_mul_cancel]; exact one_mem _⟩]
  simp [unitBand, Z.volume_preimage_pos]

theorem inClass_iff : T.InClass p z ↔ ∃ g : Z, (g * T.cls p * (g : Z ⧸ T.inertia p)⁻¹ : Z ⧸ T.inertia p) = z :=
  exists_congr fun _ => QuotientGroup.eq.symm

variable {T}

theorem pos_of_inClass (h : T.InClass p z) : Z.pos z = Real.log p := by
  obtain ⟨g, e⟩ := h
  have := T.pos_inertia p _ e
  simp [T.pos_cls] at this; linarith

theorem inClass_conj (h : T.InClass p z) (g : Z) : T.InClass p (g * z * g⁻¹) := by
  obtain ⟨a, e⟩ := (inClass_iff T).1 h
  exact (inClass_iff T).2 ⟨g * a, by simp [← e, mul_assoc]⟩

theorem exists_conj (h : T.InClass p z) (k : T.InClass p y) : ∃ g, (g * z * g⁻¹)⁻¹ * y ∈ T.inertia p := by
  obtain ⟨⟨a, e⟩, b, f⟩ := And.intro ((inClass_iff T).1 h) ((inClass_iff T).1 k)
  exact ⟨b * a⁻¹, QuotientGroup.eq.1 (by simp [← e, ← f, mul_assoc])⟩

theorem frequently_orbit (h : T.InClass p z) (o : IsOpen (H : Set GalQ)) : ∃ᵐ v ∂placesOver D p, T.θ (p, v) ∈ orbit T p H z := by
  obtain ⟨a, e⟩ := (inClass_iff T).1 h
  rw [frequently_ae_iff, law_orbit T o]
  refine fun null => ((isOpen_Ioo (a := 0) (b := 1)).preimage Z.continuous_pos |>.inter ((isOpen_pre T o).preimage (continuous_mul_const a⁻¹))).measure_ne_zero
    volume ⟨Z.real (1 / 2) * Z.phase a, by norm_num⟩ (measure_mono_null (fun g m => ?_) null)
  exact ⟨⟨m.1.1.le, by simpa using m.1.2⟩, g * a⁻¹, m.2, QuotientGroup.eq.1 (by simp [← e, mul_assoc])⟩

theorem isFrobMod_of_inClass (h : T.InClass p z) : IsFrobMod p (T.galois z) := by
  obtain ⟨v, k, f⟩ := ((ae_inClass T p).and (T.isFrobenius p)).exists
  obtain ⟨g, e⟩ := exists_conj k h
  simpa [mul_assoc] using (IsFrobMod.conj f (T.galois g)).mul (T.galois_inertia p _ e)

variable (T)

theorem integral_conj {f : Z → ℂ} (m : Measurable f) (u : T.inertia p ≤ kernel f) (a : Z) :
    ∫ v, f (a * T.θ (p, v) * a⁻¹) ∂placesOver D p = ∫ v, f (T.θ (p, v)) ∂placesOver D p := by
  have law {f : Z → ℂ} (m : Measurable f) (u : T.inertia p ≤ kernel f) :
      ∫ v, f (T.θ (p, v)) ∂placesOver D p = ∫ g in unitBand Z 0, f (g * T.cls p * g⁻¹) := by
    have θ := T.measurable_θ
    refine ProbabilityTheory.IdentDistrib.integral_eq ⟨by fun_prop, by fun_prop, Measure.ext fun s h => ?_⟩
    rw [Measure.map_apply (by fun_prop) h, Measure.map_apply (by fun_prop) h, Measure.restrict_apply (h.preimage (by fun_prop)), inter_comm]
    exact T.law p (m h) fun z k g i => by rwa [mem_preimage, u i]
  rw [law m u, law (f := fun z => f (a * z * a⁻¹)) (by fun_prop) fun g i z => by simpa [mul_assoc] using u ((T.normal p).conj_mem g i a) (a * z * a⁻¹)]
  refine .trans ?_ ((measurePreserving_mul_left volume (Z.phase a)).setIntegral_preimage_emb (measurableEmbedding_mulLeft _) _ _)
  simp only [← phase_conj a]
  simp [unitBand, preimage_preimage, mul_assoc]

theorem inertia_small {V : Set Z} (h : V ∈ 𝓝 1) : ∀ᶠ p in cofinite, ↑(T.inertia p) ⊆ V := by
  obtain ⟨n, ρ, c, -, k⟩ := Galois.exists_rep (G := Z.ker) ((continuous_subtype_val.tendsto 1) h)
  filter_upwards [T.eventually_good ⟨ρ.comp (Zeros.toKer Z), c.comp (Zeros.continuous_toKer Z)⟩] with p h u m
  simpa [Zeros.coe_toKer, Z.phase_apply, T.pos_inertia p u m] using k _ (h u m)

def cofiniteFrobeniusFilter : Filter Z := cofinite.bind fun p => 𝓟 {z | T.InClass p z}

variable {T} {Q : Z → Prop}

theorem eventually_frobs : (∀ᶠ z in cofiniteFrobeniusFilter T, Q z) ↔ ∀ᶠ p in cofinite, ∀ z, T.InClass p z → Q z := eventually_bind

theorem frobs_conj (h : ∀ᶠ z in cofiniteFrobeniusFilter T, Q z) (g : Z) : ∀ᶠ z in cofiniteFrobeniusFilter T, Q (g⁻¹ * z * g) :=
  eventually_frobs.2 ((eventually_frobs.1 h).mono fun _ h z k => h _ (by simpa using inClass_conj k g⁻¹))

theorem eventually_ae_of_eventually_frobs (h : ∀ᶠ z in cofiniteFrobeniusFilter T, Q z) (a : ℝ) : ∀ᶠ ξ in atTop, ∀ᵐ ω ∂weights D, ξ + a ≤ Real.log ω.1 → Q (T.θ ω) := by
  obtain ⟨B, le⟩ := ((eventually_cofinite.1 (eventually_frobs.1 h)).image fun p : Nat.Primes => Real.log p).bddAbove
  filter_upwards [eventually_gt_atTop (B - a)] with ξ l
  refine Measure.ae_sum_iff.2 fun p => Measure.ae_smul_measure ((measurableEmbedding_prodMk_left p).ae_map_iff.2 ?_) _
  filter_upwards [ae_inClass T p] with v k (m : _ ≤ Real.log p)
  by_contra no
  linarith [le ⟨p, fun h => no (h _ k), rfl⟩]

theorem ae_window (h : ∀ᶠ z in cofiniteFrobeniusFilter T, Q z) (a l : ℝ) : ∀ᶠ ξ in atTop, ∀ᵐ ω ∂window D l (ξ + a), Q (T.θ ω) ∧ Z.pos (T.θ ω * (Z.real ξ)⁻¹) ∈ Icc a (a + l) := by
  filter_upwards [eventually_ae_of_eventually_frobs h a] with ξ h
  rw [Means.window_eq, ae_restrict_iff' (by exact Means.measurable_log measurableSet_Ico)]
  exact h.mono fun ω h ⟨a, b⟩ => ⟨h a, by rw [Means.pos_div, Z.pos_real]; constructor <;> linarith⟩

end GaussianFoundations.SlidingFunctions.Packets

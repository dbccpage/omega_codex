import Gln.GaussianModel.Foundations.SlidingFunctions.Packets.AlmostPeriodic
import Gln.GaussianModel.Foundations.SlidingFunctions.ConditionalMeans.Defs
import Gln.GaussianModel.Foundations.SlidingFunctions.FunctionSpace.Defs
import Gln.GaussianModel.Foundations.SlidingFunctions.Purity.Basic
import Gln.GaussianModel.Foundations.SlidingFunctions.Purity.ConjugationClosed

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Packets
open GaussianFoundations.Motives Systems Filter Topology MeasureTheory Module Set Matrix
variable {Z : Flow} {w : ℤ} {z : Z} {φ : Z → ℂ}

def size (w : ℤ) (z : Z) : ℝ := Real.exp (w * Z.pos z / 2)

theorem size_pos (w) (z : Z) : 0 < size w z := Real.exp_pos _
@[simp] theorem size_ne : size w z ≠ 0 := (size_pos w z).ne'
@[simp] theorem abs_size : |size w z| = size w z := Real.abs_exp _
theorem size_mul (y : Z) : size w (z * y) = size w z * size w y := by simp [size, ← Real.exp_add, mul_add, add_div]
theorem size_pow (j : ℕ) : size w (z ^ j) = size w z ^ j := by rw [size, size, ← Real.exp_nat_mul, Z.pos_pow]; ring_nf
@[fun_prop] theorem continuous_size : Continuous (size w : Z → ℝ) := by unfold size; fun_prop

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} (T : Tower D Z) {ℓ : ℕ} [Fact ℓ.Prime] {R : Digits L ℓ}
  (c : Lead R) (M : Coefs ℓ) [Space T c M]

def slides : Submodule ℂ (M.TypeIndex → Z → ℂ) where
  carrier := {Φ | (∀ i, Continuous (Φ i)) ∧ ∀ r : ℂ →ₗ[ℝ] ℝ, T.Slide c M fun i ζ => r (Φ i ζ)}
  zero_mem' := ⟨fun _ => continuous_const, fun _ => by simpa using! Space.zero⟩
  add_mem' h k := ⟨fun i => (h.1 i).add (k.1 i), fun r => by simpa using! Space.add (h.2 r) (k.2 r)⟩
  smul_mem' a _ h := ⟨fun i => (h.1 i).const_smul a, fun r => h.2 (r ∘ₗ .mulLeft ℝ a)⟩

def slidingSubmodule (w : ℤ) (a : M.TypeIndex → ℂ) : Submodule ℂ (Z → ℂ) := (slides T c M).comap (.pi fun i => .mulLeft ℂ fun ζ => a i * size w ζ)

variable {T c M}

theorem mem_slidingSubmodule {a} : φ ∈ slidingSubmodule T c M w a ↔ (fun i ζ => a i * size w ζ * φ ζ) ∈ slides T c M := .rfl

theorem mem_slides {ψ : M.TypeIndex → C(Z, ℝ)} (h : T.Slide c M fun i => ψ i) : (fun i ζ => (ψ i ζ : ℂ)) ∈ slides T c M :=
  ⟨by fun_prop, fun r => by convert Space.smul (r 1) h using 3 with i ζ; simpa [mul_comm] using r.map_smul (ψ i ζ) 1⟩

theorem slides_translate {Φ} (h : Φ ∈ slides T c M) (z) : (fun i ζ => Φ i (ζ * z)) ∈ slides T c M :=
  ⟨fun i => (h.1 i).comp (by fun_prop), fun r => Space.translate z (h.2 r)⟩

theorem translates_le_slidingSubmodule {a} (h : φ ∈ slidingSubmodule T c M w a) : translates ⊤ φ ≤ slidingSubmodule T c M w a := translates_le.2 fun z _ =>
  mem_slidingSubmodule.2 <| (Submodule.smul_mem_iff _ (s := (size w z : ℂ)) (by simp)).1 <| by
    convert slides_translate (mem_slidingSubmodule.1 h) z using 3; simp [size_mul]; ring

theorem finrank_slides_le {𝒮 : Submodule ℝ (M.TypeIndex → C(Z, ℝ))} [FiniteDimensional ℝ 𝒮] (h : ∀ ψ, ψ ∈ 𝒮 ↔ T.Slide c M fun i => ψ i) :
    FiniteDimensional ℂ (slides T c M) ∧ finrank ℂ (slides T c M) ≤ finrank ℝ 𝒮 := by
  have := Module.Free.of_divisionRing ℝ 𝒮
  let f : 𝒮 →ₗ[ℝ] M.TypeIndex → Z → ℂ := ⟨⟨fun ψ i ζ => ψ.1 i ζ, fun _ _ => by ext; simp⟩, fun _ _ => by ext; simp⟩
  let V := Submodule.span ℂ (range (f ∘ finBasis ℝ 𝒮))
  have mem (ψ) : f ψ ∈ V := (Submodule.span_le (p := (V.restrictScalars ℝ).comap f)).2
    (range_subset_iff.2 fun i => Submodule.subset_span ⟨i, rfl⟩) ((finBasis ℝ 𝒮).mem_span ψ)
  have le : slides T c M ≤ V := fun Φ m => by
    have part (r : ℂ →L[ℝ] ℝ) := mem ⟨fun i => ⟨_, r.continuous.comp (m.1 i)⟩, (h _).2 (m.2 r)⟩
    convert add_mem (part Complex.reCLM) (V.smul_mem .I (part Complex.imCLM))
    ext; simp [f, mul_comm Complex.I]
  have := FiniteDimensional.span_of_finite ℂ (finite_range (f ∘ finBasis ℝ 𝒮))
  exact ⟨Submodule.finiteDimensional_of_le le, (Submodule.finrank_mono le).trans ((finrank_range_le_card _).trans (by simp))⟩

variable (T c M) in
theorem finrank_slides : FiniteDimensional ℂ (slides T c M) ∧ finrank ℂ (slides T c M) ≤ M.s :=
  have ⟨_, _, le, h⟩ := Space.finrank_le (T := T) (c := c) (M := M)
  (finrank_slides_le h).imp_right le.trans'

variable {k : IntermediateField ℚ Qbar} [NumberField k] {S : System k ℓ} {ι : ℚ_[ℓ] →+* ℂ} {H : Subgroup GalQ} {u : GalQ → ℂ}

theorem size_eq {p : ℕ} (h : Z.pos z = Real.log p) (hp : p.Prime) : size w z = radius p w := by
  rw [size, h, radius, Real.rpow_def_of_pos (mod_cast hp.pos)]; ring_nf

variable (T)

theorem eventually_eigen (h : IsChar H u) (wt : OfWeight u w) : ∀ᶠ z in cofiniteFrobeniusFilter T, T.galois z ∈ H → ∀ a ∈ eigen u (T.galois z), ‖a‖ = size w z :=
  eventually_frobs.2 <| (h.ofWeight_iff.1 wt).mono fun p h z m => by simpa [size_eq (pos_of_inClass m) p.2] using h _ 1 (isFrobMod_of_inClass m)

theorem eventually_norm (h : IsChar H u) (wt : OfWeight u w) : ∀ᶠ z in cofiniteFrobeniusFilter T, ‖u (T.galois z) / size w z‖ ≤ dim u :=
  (eventually_eigen T h wt).mono fun z e => by
    by_cases m : T.galois z ∈ H
    · simpa [div_le_iff₀ (size_pos w z)] using h.norm_le m fun a i => (e m a i).le
    · simp [h.eq_zero m]

open Classical in
def normalised (u : GalQ → ℂ) (w : ℤ) (z : Z) : ℂ := (if IsAlgebraic ℚ (u (T.galois z)) then u (T.galois z) else 0) / size w z

theorem measurable_normalised (h : u ∈ adic ι) : Measurable (normalised T u w) := by
  have m (s : Set ℂ) : MeasurableSet {z | u (T.galois z) ∈ {a | IsAlgebraic ℚ a} ∩ s} := by
    convert MeasurableSet.biUnion ((Algebraic.countable ℚ ℂ).mono (inter_subset_left (t := s))) fun a _ =>
      ((isClosed_eq_of_adic h ((adic ι).algebraMap_mem a)).preimage (map_continuous T.galois)).measurableSet
    ext; simp
  refine Measurable.div (fun s _ => ?_) (by fun_prop)
  convert (m s).union ((MeasurableSet.const (0 ∈ s)).diff (m univ))
  ext z; by_cases a : IsAlgebraic ℚ (u (T.galois z)) <;> simp [a]

omit [Space T c M] in
theorem measurable_int (x i) : Measurable fun z => (M.int x i (T.galois z) : ℝ) := by
  borelize ℤ_[ℓ]
  classical
  have m : Measurable fun y : ℤ_[ℓ] => ((if h : ∃ a : ℤ, y = a then h.choose else 0 : ℤ) : ℝ) :=
    (measurable_const (a := (0 : ℝ))).measurable_of_countable_ne <| (countable_range (Int.cast : ℤ → ℤ_[ℓ])).mono fun y h =>
      by_contra fun n => h (by rw [dite_eq_right fun ⟨a, e⟩ => n ⟨a, e.symm⟩, Int.cast_zero])
  exact m.comp (f := fun z => M.form i (T.galois z) ⬝ᵥ x) (Continuous.measurable (by unfold Coefs.form; fun_prop))

variable {T} in
theorem most_of_cofiniteFrobeniusFilter {Q : Z → Prop} (h : ∀ᶠ z in cofiniteFrobeniusFilter T, Q z) : ∀ᶠ ω in Integers.most D, Q (T.θ ω) := Integers.most_iff.1 fun len =>
  tendsto_nhds_of_eventually_eq ((ae_window h 0 len).mono fun ξ h => ae_iff.1 (add_zero ξ ▸ h.mono fun _ h => h.1))

variable [Calculus]

theorem eventually_frobPow (S : System k ℓ) : ∀ᶠ z in cofiniteFrobeniusFilter T, S.FrobPow (T.galois z) :=
  eventually_frobs.2 ((Rankin.eventually_good S).mono fun _ g _ m => g.frobPow (isFrobMod_of_inClass m))

variable [Relations] (m : u ∈ pieces k.fixingSubgroup (S.char ι)) (wt : OfWeight u w)
include m

theorem normalised_eq : ∀ᶠ z in cofiniteFrobeniusFilter T, normalised T u w z = u (T.galois z) / size w z := by
  obtain ⟨E, _, h⟩ := (S.relations ι).field
  filter_upwards [eventually_frobPow T S] with z f
  have : IsAlgebraic ℚ (u (T.galois z)) := (Algebra.IsAlgebraic.isAlgebraic (⟨_, h u m _ f⟩ : E)).algHom E.subtype.toRatAlgHom
  simp [normalised, this]

include wt

theorem bdd_normalised : Bdd T (normalised T u w) := ⟨measurable_normalised T (IsMotive.mem_adic ⟨_, S.isSystem ι, m⟩), dim u, by
  filter_upwards [normalised_eq T m (w := w), eventually_norm T (isIrr_of_mem m).isChar wt] with z e h; rwa [e]⟩

variable [Weights] [MeansSlide T c M] (c) {𝔠 : M.TypeIndex → (GalQ → ℂ) → ℂ} (spans : S.Spans ι M 𝔠 u) (one : 𝔠 0 u = 1)
include spans one

theorem exists_mean {ξ : ℕ → ℝ} (top : Tendsto ξ atTop atTop) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧ ∃ ψ ∈ slidingSubmodule T c M w (𝔠 · u), Mean T (map (ξ ∘ k) atTop) (normalised T u w) ψ := by
  obtain ⟨n, x, a, sum, h⟩ := spans
  choose cls b conj eq using h
  let y (j i) (z : Z) : ℝ := M.int (x j) i (T.galois z) / size w z
  have int (j i) : ∀ᶠ z in cofiniteFrobeniusFilter T, y j i z = ι (M.form i (T.galois z) ⬝ᵥ x j : ℤ_[ℓ]) / size w z :=
    (eventually_frobPow T S).mono fun z f => by rw [(cls j).int i f]; simp [y]
  have bdd (j i) : Bdd T (y j i ·) := by
    refine ⟨((measurable_int T (x j) i).div continuous_size.measurable).complex_ofReal, ∑ v ∈ parts k.fixingSubgroup (S.char ι), ‖b j v * 𝔠 i v‖ * dim v, ?_⟩
    have le (v) (_ : v ∈ parts k.fixingSubgroup (S.char ι)) : ∀ᶠ z in cofiniteFrobeniusFilter T, ‖b j v * 𝔠 i v * (v (T.galois z) / size w z)‖ ≤ ‖b j v * 𝔠 i v‖ * dim v := by
      by_cases z : b j v = 0
      · simp [z]
      obtain ⟨τ, h⟩ := conj j v z
      exact (eventually_norm T (isIrr_of_mem h.mem).isChar (((PureSystem.conjugates m h).2 w).1 wt)).mono fun _ => norm_mul_le_of_le le_rfl
    filter_upwards [int j i, (Finset.eventually_all _).2 le] with z e le
    simpa only [e, eq, Finset.sum_div, mul_div_assoc] using norm_sum_le_of_le _ le
  obtain ⟨s, mono, means⟩ := T.exists_hasMeans (J := Fin n × M.TypeIndex) (ψ := fun j _ => y j.1 j.2) top (fun j _ => (bdd j.1 j.2).1.re) fun j B =>
    (bdd j.1 j.2).2.imp fun C h => (top.eventually (eventually_ae_of_eventually_frobs h (-B))).mono fun _ h => h.mono fun ω h l => by simpa using h (by grind)
  have this (j) : ∃ ψ : M.TypeIndex → Z → ℂ, (fun i ζ => size w ζ * ψ i ζ) ∈ slides T c M ∧ ∀ i, Mean T (map (ξ ∘ s) atTop) (y j i ·) (ψ i) := by
    choose φ h using fun i => means (j, i)
    have slide : T.Slide c M fun i ζ => φ i ζ * size w ζ := MeansSlide.out (a := fun n => size w (Z.real (ξ (s n)))⁻¹) (cls j).integral fun i => by
      convert (h i).mul_continuous (continuous_size (w := w)) using 3; simp [y, size_mul, ← mul_assoc]; ring
    obtain ⟨Φ, e⟩ := Space.exists_continuous slide
    have cont (i) : Continuous fun ζ => Φ i ζ / size w ζ := (Φ i).2.div continuous_size (by simp)
    refine ⟨fun i ζ => (Φ i ζ / size w ζ : ℝ), ?_, fun i => .of_real ((h i).congr_mean (cont i).measurable (Means.locallyBounded (cont i))
      ((e i).mono fun ζ e => eq_div_of_mul_eq size_ne e)) (bdd j i) (cont i)⟩
    simpa [mul_div_cancel₀] using mem_slides (Space.congr slide fun i => ⟨(Φ i).2.measurable, Means.locallyBounded (Φ i).2, e i⟩)
  choose ψ slide mean using this
  have total (i) := Mean.sum .univ (top.comp mono.tendsto_atTop) fun j => (mean j i).smul (a j)
  have same (i) : ∑ j, a j • (fun z => (y j i z : ℂ)) =ᶠ[cofiniteFrobeniusFilter T] 𝔠 i u • normalised T u w := by
    filter_upwards [normalised_eq T m (w := w), eventually_all.2 (int · i)] with z e int
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, e, int, ← mul_div_assoc, sum, Finset.sum_div]
  have main := (total 0).congr (bdd_normalised T m wt) (by simpa only [one, one_smul] using same 0)
  refine ⟨s, mono.tendsto_atTop, _, mem_slidingSubmodule.2 ?_, main⟩
  convert Submodule.sum_smul_mem _ (t := .univ) a fun j _ => slide j with i ζ
  rw [mul_right_comm, ← smul_eq_mul (𝔠 i u), ← Pi.smul_apply, ← (total i).unique (main.smul _) (same i)]
  simp [Finset.sum_mul, mul_assoc, mul_comm (size w ζ : ℂ)]

omit m wt spans one [Weights] [MeansSlide T c M] [Calculus] [Relations] in
theorem periodic_of_slides {a : M.TypeIndex → ℂ} (one : a 0 = 1) (h : φ ∈ slidingSubmodule T c M w a) (b : φ ∈ bounded Z) : φ ∈ periodic Z :=
  have := (finrank_slides T c M).1
  ⟨b, Submodule.finiteDimensional_of_le (S₂ := (slides T c M).map (.mulLeft ℂ (fun ζ => (size w ζ : ℂ)⁻¹) ∘ₗ .proj 0)) fun ψ m =>
    ⟨_, mem_slidingSubmodule.1 (translates_le_slidingSubmodule h m), by ext; simp [one]⟩⟩

theorem slides_of_tendsToZeroInMeanSquare (p : φ ∈ periodic Z) (h : TendsToZeroInMeanSquare T atTop (normalised T u w - φ)) : φ ∈ slidingSubmodule T c M w (𝔠 · u) := by
  obtain ⟨s, -, ψ, slide, mean⟩ := exists_mean T c m wt spans one tendsto_natCast_atTop_atTop
  have q := periodic_of_slides T c one slide mean.mem_bounded
  have mean := mean.mono (Ultrafilter.of_le _)
  exact translates_le_slidingSubmodule slide ((TendsToZeroInMeanSquare.lim (fun B b => (h B b).mono_left mean.le) mean p q).symm.mem q (V := ⊤) fun _ => trivial).1

end GaussianFoundations.SlidingFunctions.Packets

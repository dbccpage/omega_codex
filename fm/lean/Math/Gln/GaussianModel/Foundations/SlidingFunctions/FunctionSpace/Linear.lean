import Gln.GaussianModel.Foundations.SlidingFunctions.FunctionSpace.Constructions

noncomputable section
namespace GaussianFoundations.SlidingFunctions
open GaussianFoundations.Motives Filter Topology MeasureTheory Set
variable {Z : Flow}

namespace IsLocallyBounded
variable {E : Type*} [NormedAddCommGroup E] {φ ψ : Z → E}

theorem of_continuous (h : Continuous φ) : IsLocallyBounded φ := fun B =>
  ((Z.isCompact_setOf_pos_mem_Icc (-B) B).exists_bound_of_continuousOn h.continuousOn).imp fun _ k ζ l => k ζ (abs_le.1 l)

theorem add (h : IsLocallyBounded φ) (k : IsLocallyBounded ψ) : IsLocallyBounded (φ + ψ) := fun B =>
  let ⟨_, h⟩ := h B; let ⟨_, k⟩ := k B; ⟨_, fun ζ l => norm_add_le_of_le (h ζ l) (k ζ l)⟩

theorem smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E] (h : IsLocallyBounded φ) (a : 𝕜) : IsLocallyBounded (a • φ) := fun B =>
  let ⟨C, h⟩ := h B; ⟨‖a‖ * C, fun ζ l => by grw [Pi.smul_apply, norm_smul, h ζ l]⟩

theorem translate (h : IsLocallyBounded φ) (z : Z) : IsLocallyBounded fun ζ => φ (ζ * z) := fun B =>
  (h (B + |Z.pos z|)).imp fun _ h ζ l => h _ (by grw [Z.pos_mul, abs_add_le, l])

theorem locallyIntegrable (h : IsLocallyBounded φ) (m : AEStronglyMeasurable φ) : LocallyIntegrable φ := by
  refine locallyIntegrable_iff.2 fun K c => ?_
  obtain ⟨B, b⟩ := c.exists_bound_of_continuousOn Z.continuous_pos.continuousOn
  obtain ⟨C, h⟩ := h B
  exact Measure.integrableOn_of_bounded c.measure_ne_top m (ae_restrict_of_forall_mem c.measurableSet fun ζ k => h ζ (b ζ k))

end IsLocallyBounded

variable {L : Lin} [World L] {ℓ : ℕ} [Fact ℓ.Prime] {R : Digits L ℓ} [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes}
  {T : Tower D Z} {c : Lead R} {M : Coefs ℓ} {φ ψ : M.TypeIndex → Z → ℝ} {N : ℕ} {A A' : Style M Z}

namespace Tower

variable (T c M N) in
structure Keeps (δ : M.TypeIndex → Z → Controls ℓ → ℝ) : Prop where
  shift (i) : RealShift (δ i)
  coh_eq {A A' : Style M Z} : A.Shifted A' δ → T.coh c N A' = T.coh c N A

theorem Keeps.zero : T.Keeps c M N 0 := ⟨fun _ => .zero, fun h => by rw [h.unique (.refl _)]⟩

theorem Keeps.add {δ δ'} (h : T.Keeps c M N δ) (k : T.Keeps c M N δ') : T.Keeps c M N (δ + δ') :=
  ⟨fun i => (h.1 i).add (k.1 i), fun {A _} s => have a := A.shifted_addShift h.1; (k.2 (by simpa using a.symm.trans s)).trans (h.2 a)⟩

theorem Slide.keeps (h : T.Slide c M φ) (p : 0 < N) {u} (f : Finitary u) : T.Keeps c M N fun i ζ x => u x * φ i ζ :=
  ⟨fun i => .mul f (h.1 i), h.3 p f⟩

variable (T c M) in
def sliding : Submodule ℝ (M.TypeIndex → Z → ℝ) where
  carrier := {φ | T.Slide c M φ}
  zero_mem' := ⟨fun _ => measurable_const, fun _ => .of_continuous continuous_const, fun _ _ s => Keeps.zero.2 (s.congr (by simp))⟩
  add_mem' h k := ⟨fun i => (h.1 i).add (k.1 i), fun i => (h.2 i).add (k.2 i),
    fun p f s => ((h.keeps p f).add (k.keeps p f)).2 (s.congr (by simp [mul_add]))⟩
  smul_mem' a _ h := ⟨fun i => (h.1 i).const_mul a, fun i => (h.2 i).smul a,
    fun p f s => h.3 p (f.map (· * a)) (s.congr (by simp [mul_assoc]))⟩

@[simp] theorem mem_sliding : φ ∈ T.sliding c M ↔ T.Slide c M φ := Iff.rfl

theorem coh_shifted {δ} (p : 0 < N) (f : ∃ K : Finset ℕ, ∀ i ζ, DependsOn (δ i ζ) K) (h : ∀ x, T.Slide c M (δ · · x)) (s : A.Shifted A' δ) :
    T.coh c N A' = T.coh c N A := by
  classical
  have f : Finitary fun x => (δ · · x) := f.imp fun _ h _ _ e => funext₂ (h · · e)
  refine (f.finite_range.toFinset.sum_induction (fun φ i ζ x => (if (δ · · x) = φ then 1 else 0) * φ i ζ) (T.Keeps c M N)
    (fun _ _ => .add) .zero fun φ m => ?_).2 (s.congr fun ζ x => by simp)
  obtain ⟨x, rfl⟩ := f.finite_range.mem_toFinset.1 m
  exact (h x).keeps p (f.map fun φ => if φ = _ then 1 else 0)

theorem slide_iff_slides (h : M.t = 0) : T.Slide c M φ ↔ T.Slides c (fun ζ => M.form 0 (T.galois ζ)) (φ 0) := by
  have e (i : M.TypeIndex) : i = 0 := Fin.ext (by have := i.2; simp only [Fin.val_zero]; omega)
  refine ⟨fun s => ⟨s.1 0, s.2 0, fun {N κ δ u} p n f => ?_⟩, fun s => ⟨fun i => e i ▸ s.1, fun i => e i ▸ s.2, fun {N A A' u} p f a => ?_⟩⟩
  · have := s.3 p f (Style.shifted_addShift ⟨κ, fun _ => 0, δ, n, measurable_const⟩ (s.keeps p f).1)
    simpa only [coh, Style.addShift] using this
  · simpa only [coh, a.1, funext₂ a.3, e (A.type _), e (A'.type _)] using s.3 p A.narrow f

end GaussianFoundations.SlidingFunctions.Tower

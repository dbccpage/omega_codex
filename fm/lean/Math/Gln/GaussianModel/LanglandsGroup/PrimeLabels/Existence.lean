import Gln.GaussianModel.LanglandsGroup.PrimeLabels.Transfer
import Gln.GaussianModel.SteinbergRankThree.Shimura.WeilGroup.ArtinMap
import Gln.GaussianModel.SteinbergRankThree.Shimura.DecompositionGroups.InducedFunctions

namespace LanglandsGroupTheory
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Filter MulAction
open GaussianFoundations.Ideles (Place pnorm primeClass)
open GaussianFoundations.Motives (GalQ TrueFrobenius)
open Maass.Legs (primesAbove Factors Selects)
open Automorphic.Tower (Values cycles_le_card_primesAbove bijective_cycles)

variable {L : Lin} [World L] [Integers.Large L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z} {E : Type} [Field E]
  [NumberField E] {div : Place E → L.Div} {M : Cover Θ (.prod GalQ)} {S : Subgroup Z} {A : SteinbergRankThree.Artin Z E}

theorem eventually_hasCycles (f : Factors Θ.primes div) (true : TrueFrobenius M) (le : M.field ≤ N.field) (o : IsOpen (S : Set Z))
    (index : S.index = Module.finrank ℚ E) (a : S →ₜ* IdeleClasses E) (val : Values div N a fun 𝔭 => primeClass 𝔭) :
    ∀ᶠ p in cofinite, ∀ θ, IsFrobenius N p θ → HasCycles a p θ := by
  obtain ⟨Y, π, lie, t, -⟩ := exists_through o a a lie_ideleClasses lie_ideleClasses
  have := RayClassTheory.finiteIndex o
  have some : ∀ᶠ p in cofinite, ∀ θ, IsFrobenius N p θ → ∀ 𝔭 : primesAbove E p, ∃ g, Takes a (g⁻¹ * θ ^ primeDegree 𝔭.1 * g) (primeClass 𝔭.1) := by
    filter_upwards [f.exists_selects (val.pow.and (likely_isFrobenius N)), eventually_conj N π lie] with p h conj θ k 𝔭
    obtain ⟨v, -, s, val, ⟨u, per, pos⟩, frob⟩ := h 𝔭 𝔭.2 ∅ (by simp)
    obtain ⟨g, e⟩ := conj θ u k (frob u per pos)
    refine ⟨g⁻¹, (takes_iff.2 (val 𝔭 s u per pos)).through t ?_⟩
    rw [inv_inv, ← conj_pow, map_pow, map_pow]; exact congrArg (· ^ _) e
  have few := cycles_le_card_primesAbove (F := E) o true le <| by
    filter_upwards [likely_isFrobenius N, tendsto_fst_likely.eventually some] with x frob some u per pos
    refine (RayClassTheory.card_le_fixed (toClassFlow.comp a) (c := fun 𝔭 : RayClassTheory.Ones E x.1 => toClassFlow (primeClass 𝔭.1.1 : IdeleClasses E))
      (fun 𝔭 𝔮 e => Subtype.ext <| Subtype.ext (eq_of_pow_eq one_pos (congrArg (· ^ 1) (injective_toClassFlow e))).1) fun 𝔭 => ?_).1
    obtain ⟨g, w, e, c⟩ := some u (frob.2 u per pos) ⟨_, Maass.Legs.mem_primesAbove_of_eq 𝔭.2⟩
    exact ⟨w, isConj_iff.2 ⟨g⁻¹, by simp [e, primeDegree, 𝔭.1.2]⟩, congrArg toClassFlow c⟩
  filter_upwards [exists_of_likely (Eventually.and few (likely_isFrobenius N)), some, eventually_conj N π lie, f.sum_logb]
    with p ⟨v, few, ⟨u, per, pos⟩, frob⟩ some conj sum θ k
  obtain ⟨x, e⟩ := conj u θ (frob u per pos) k
  refine HasCycles.comap (f := .id Z) (π := (π : Z →* Y)) (φ := a) ?_ Function.surjective_id (fun e => ⟨(·.through t e), (·.through t e.symm)⟩) e
  choose g takes using some u (frob u per pos)
  have fix {z x y : Z} : toPermHom Z (Z ⧸ S) z x = y ↔ y⁻¹ * z * x ∈ S := by rw [eq_comm, mul_assoc]; exact QuotientGroup.eq
  have := bijective_cycles (τ := toPermHom Z (Z ⧸ S) u) (c := fun 𝔭 => g 𝔭) (f := (primeDegree ·.1)) (fun _ => primeDegree_pos _)
    (fun 𝔭 => by rw [← map_pow, fix]; exact (takes 𝔭).mem) (fun 𝔭 𝔮 ⟨j, e⟩ => ?_) (few u per pos) ?_
  · simp only [← map_pow] at this; exact ⟨g, this, takes⟩
  · rw [← map_zpow, fix] at e
    refine Subtype.ext (eq_of_pow_eq (primeDegree_pos 𝔮.1) (n := primeDegree 𝔭.1) <| (((takes 𝔭).conj e).pow _).unique ?_).1
    convert (takes 𝔮).pow (primeDegree 𝔭.1) using 1
    have pow (m n : ℕ) : ((g 𝔮)⁻¹ * u ^ m * g 𝔮) ^ n = (g 𝔮)⁻¹ * (u ^ m) ^ n * g 𝔮 := by simpa using conj_pow (a := (g 𝔮)⁻¹) (b := u ^ m) (i := n)
    rw [pow, pow_right_comm, ← pow]; congr 1; group
  rw [← Subgroup.index, index, ← Nat.cast_inj (R := ℝ), ← sum, Finset.sum_coe_sort, Nat.cast_sum]
  exact Finset.sum_congr rfl fun 𝔭 m => by simp [pnorm_eq_pow m, Real.logb, p.2.log_pos.ne']

variable (A) in
noncomputable def artinClass : A.group →ₜ* IdeleClasses E :=
  .comp ⟨QuotientGroup.mk' _, continuous_quot_mk⟩ (SteinbergRankThree.Decomposition.hom A)

omit [Integers.Large L] in
theorem values_of_isTrue (h : A.IsTrue N div) {X : Type} {n : ℕ} (ne : n ≠ 0) {χ : Ideles.Class E → X} (level : ∀ c, ∀ u ∈ Ideles.U E n, χ (c * u) = χ c) :
    Values div N (χ ∘ SteinbergRankThree.Decomposition.hom A) fun 𝔭 => χ (primeClass 𝔭) := (h.frobenius ne).mono fun _ h 𝔭 s z per pos =>
  have ⟨u, m, r⟩ := h 𝔭 s z per pos
  ⟨A.mem_group.2 ⟨_, r⟩, (congrArg χ (SteinbergRankThree.Decomposition.hom_eq A r _)).trans (level _ u m)⟩

omit [Integers.Large L] in
theorem values_artinClass (h : A.IsTrue N div) : Values div N (artinClass A) fun 𝔭 => primeClass 𝔭 :=
  values_of_isTrue h one_ne_zero (χ := QuotientGroup.mk) fun c _ => QuotientGroup.mk_mul_of_mem c

noncomputable def Labels.ofArtin (h : A.IsTrue N div) (true : TrueFrobenius M) (le : M.field ≤ N.field) : Labels N E :=
  ⟨A.group, A.isOpen_group, h.index, artinClass A, eventually_hasCycles h.factors true le A.isOpen_group h.index _ (values_artinClass h)⟩

end LanglandsGroupTheory

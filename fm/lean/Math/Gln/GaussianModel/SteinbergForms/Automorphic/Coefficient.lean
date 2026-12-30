import Gln.GaussianModel.LanglandsGroup.PrimeLabels.Main
import Gln.GaussianModel.LanglandsGroup.Models.Copies
import Gln.GaussianModel.LanglandsGroup.Models.Defs

namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Integers Filter ComplexConjugate LanglandsGroupTheory
open GaussianFoundations.Ideles (Place pnorm)
open Maass.Legs (Selects)

structure IsCoefficient {G : Type} [Group G] [TopologicalSpace G] (φ : G → ℂ) : Prop where
  continuous : Continuous φ
  finite : ∃ (d : ℕ) (a b : Fin d → G → ℂ), ∀ g h, φ (g * h) = ∑ i, a i g * b i h

def translating {G : Type} [Group G] [TopologicalSpace G] (V : Submodule ℂ (G → ℂ)) : Submodule ℂ C(G, ℂ) where
  carrier := {f | ∀ g, (f <| g * ·) ∈ V}
  zero_mem' _ := V.zero_mem
  add_mem' a b g := V.add_mem (a g) (b g)
  smul_mem' c _ a g := V.smul_mem c (a g)

instance {G : Type} [Group G] [TopologicalSpace G] (V : Submodule ℂ (G → ℂ)) [FiniteDimensional ℂ V] : FiniteDimensional ℂ (translating V) :=
  .of_injective (V₂ := V) ⟨⟨fun f => ⟨_, f.2 1⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩ fun _ _ e => by ext g; simpa using congr(($e).1 g)

namespace IsCoefficient
variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H] {φ : G → ℂ} (h : IsCoefficient φ)
include h

theorem comp (q : H →ₜ* G) : IsCoefficient (φ ∘ q) :=
  have ⟨d, a, b, e⟩ := h.finite
  ⟨h.continuous.comp q.continuous, ⟨d, (a · ∘ q), (b · ∘ q), by simp [e]⟩⟩

theorem star : IsCoefficient fun g => conj (φ g) :=
  have ⟨d, a, b, e⟩ := h.finite
  ⟨Complex.continuous_conj.comp h.continuous, ⟨d, fun i g => conj (a i g), fun i g => conj (b i g), by simp [e]⟩⟩

theorem inv [ContinuousInv G] : IsCoefficient fun g => φ g⁻¹ :=
  have ⟨d, a, b, e⟩ := h.finite
  ⟨h.continuous.comp continuous_inv, d, fun i g => b i g⁻¹, fun i g => a i g⁻¹, by simp [e, mul_comm]⟩

theorem twist (χ : G →ₜ* Circle) : IsCoefficient fun g => χ g * φ g :=
  have ⟨d, a, b, e⟩ := h.finite
  ⟨(continuous_subtype_val.comp χ.continuous).mul h.continuous, ⟨d, fun i g => χ g * a i g, fun i g => χ g * b i g, by simp [e, Finset.mul_sum, mul_mul_mul_comm]⟩⟩

theorem exists_basis [ContinuousMul G] : ∃ (d : ℕ) (b : Fin d → C(G, ℂ)) (a : Fin d → G → ℂ) (c : Fin d → Fin d → G → ℂ),
    (∀ g h, φ (g * h) = ∑ i, a i g * b i h) ∧ ∀ i g h, b i (g * h) = ∑ j, c i j g * b j h := by
  obtain ⟨d, a, b, e⟩ := h.finite
  have := FiniteDimensional.span_of_finite ℂ (Set.finite_range b)
  have := Module.Free.of_divisionRing ℂ (translating (.span ℂ (.range b)))
  have B := Module.finBasis ℂ (translating (.span ℂ (.range b)))
  have (f : translating (.span ℂ (.range b))) (g) : ∃ a : _ → ℂ, ∀ h, f.1 (g * h) = ∑ i, a i * (B i).1 h :=
    ⟨_, fun h => by simpa only [Submodule.coe_sum, ContinuousMap.sum_apply] using! congr(($(B.sum_repr ⟨f.1.comp (.mulLeft g), fun k => by simpa [mul_assoc] using f.2 (g * k)⟩)).1 h).symm⟩
  choose c k using this
  exact ⟨_, (B ·), _, _, k ⟨⟨φ, h.continuous⟩, fun g => (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨(a · g), by ext; simp [e]⟩⟩, fun i => k (B i)⟩

theorem exists_finset [ContinuousMul G] : ∃ T : Finset G, ∀ u c, (∀ g ∈ T, φ (g * u * g⁻¹) = c) → ∀ g, φ (g * u * g⁻¹) = c := by
  obtain ⟨d, b, a, c, e, k⟩ := h.exists_basis
  let v (g : G) : (Fin d → Fin d → ℂ) × ℂ := (fun i j => a i g * b j g⁻¹, 1)
  obtain ⟨κ, t, -, span, i⟩ := exists_linearIndependent' ℂ v
  have := i.finite
  refine ⟨(Set.finite_range t).toFinset, fun u z m g => ?_⟩
  let l : (Fin d → Fin d → ℂ) × ℂ →ₗ[ℂ] ℂ := ∑ i, ∑ j, c i j u • ⟨⟨(·.1 i j), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have val (g) : l (v g) = φ (g * u * g⁻¹) := by rw [mul_assoc, e]; simp [l, v, k, Finset.mul_sum, mul_left_comm]
  refine (val g).symm.trans ((LinearMap.eqOn_span (g := z • .snd ..) ?_ (span.ge (Submodule.subset_span ⟨g, rfl⟩))).trans (mul_one z))
  rintro _ ⟨i, rfl⟩
  exact (val _).trans ((m _ (by simp)).trans (mul_one z).symm)

end IsCoefficient

variable {F : Type} [Field F] [NumberField F] {L : Lin} [World L] {Θ : Integers.Theta L} {a : Place F → ℂ}

variable (Θ a) in
def CoefficientIn : Prop := ∃ (Z : Flow) (N : Cover Θ Z) (Λ : Labels N F) (φ : Λ.group → ℂ), IsCoefficient φ ∧
  ∀ᶠ 𝔭 in cofinite, (pnorm 𝔭).Prime → ∃ u, Λ.IsFrob 𝔭 u ∧ ∀ g, φ (g * u * g⁻¹) = a 𝔭

variable (a) in
def Coefficient : Prop := ∀ (L : Lin) [World L] [Integers.Large L], Equipped L → Reaches L fun _ _ Θ => CoefficientIn Θ a

theorem CoefficientIn.of_likely [Sheaves L] [Places L] [Integers.Large L] {Z : Flow} {N : Cover Θ Z} {Λ : Labels N F} {div : Place F → L.Div} {φ : Λ.group → ℂ}
    (h : Λ.IsTrue div) (f : Maass.Legs.Factors Θ.primes div) (c : IsCoefficient φ)
    (val : ∀ᶠ x in likely Θ.primes, ∀ 𝔭, Selects Θ.primes div x.1 x.2 𝔭 → (pnorm 𝔭).Prime →
      ∀ u : Λ.group, u.1 ∈ N.act.periods x.2 → Z.pos u = Real.log x.1 → ∀ g, φ (g * u * g⁻¹) = a 𝔭) : CoefficientIn Θ a := by
  refine ⟨Z, N, Λ, φ, c, Maass.Legs.eventually_primesAbove.1 ((f.exists_selects ((Eventually.and h val).and (likely_isFrobenius N))).mono fun p k 𝔭 m one => ?_)⟩
  obtain ⟨v, -, s, ⟨h, val⟩, ⟨θ, per, pos⟩, -⟩ := k 𝔭 m ∅ (by simp)
  obtain ⟨u, e, frob⟩ := h 𝔭 s θ per pos
  rw [primeDegree, ArithmeticFunction.cardFactors_apply_prime one, pow_one] at e
  exact ⟨u, frob, val 𝔭 s one u (e ▸ per) (e ▸ pos)⟩

theorem CoefficientIn.of_open [Sheaves L] [Places L] [Integers.Large L] {Z : Flow} {N : Cover Θ Z} {S : Subgroup Z} {div : Place F → L.Div} {φ : S → ℂ}
    (h : HasClassFields Θ div) (o : IsOpen (S : Set Z)) (c : IsCoefficient φ)
    (val : ∀ g, ∀ᶠ x in likely Θ.primes, ∀ 𝔭, Selects Θ.primes div x.1 x.2 𝔭 → (pnorm 𝔭).Prime →
      ∀ u ∈ N.act.periods x.2, Z.pos u = Real.log x.1 → ∃ m : u ∈ S, φ (g * ⟨u, m⟩ * g⁻¹) = a 𝔭) : CoefficientIn Θ a := by
  obtain ⟨⟨Z', N'⟩, ⟨H, M, true, le⟩, above⟩ := (h.eventually_codes.and (Maass.Legs.eventually_le_covers N)).exists
  obtain ⟨f, r⟩ := Maass.Legs.exists_restricts N' N above
  have sub : (H.artin h.factors h.fields).group ≤ S.comap f.1 := by
    obtain ⟨Y, q, A, C, m, -⟩ := H.exists_lie one_ne_zero
    rw [H.group_eq h.factors h.fields C m]
    exact SteinbergRankThree.Weil.group_le C h.factors h.fields m (o.preimage f.continuous) <| ((val 1).filter_mono most_le_likely).mono fun x val 𝔭 s u per pos =>
      (val 𝔭 s.2 (s.1 ▸ x.1.2) _ (r.periods per) ((r.pos_eq u).trans pos)).1
  obtain ⟨T, span⟩ := c.exists_finset
  refine .of_likely (Labels.isTrue_ofArtin (H.isTrue h.factors h.fields) true le) h.factors
    (c.comp ((Automorphic.Tower.restrict f S).comp ⟨Subgroup.inclusion sub, continuous_inclusion sub⟩)) ?_
  filter_upwards [T.eventually_all.2 fun g _ => val g] with x val 𝔭 s one u per pos g
  erw [Function.comp_apply, map_mul, map_mul, map_inv]
  exact span _ _ (fun g m => (val g m 𝔭 s one _ (r.periods per) ((r.pos_eq u).trans pos)).2) _

end SteinbergForms

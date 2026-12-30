import Gln.Results.AllFields.FiniteOrderAutomorphisms.ActionLaws
import Gln.Results.AllFields.Constituents.Defs
import Gln.Results.AllFields.Constituents.Companions
import Gln.Results.Clauses.Motives.Projectors.EquivariantImage

set_option autoImplicit false

open NumberField IsDedekindDomain AlgebraicGeometry CategoryTheory Filter Matrix TensorProduct

namespace MainClauses.ArithmeticGeometry.FiniteType

open Mixed (OperatorSpace IsSeparatedOfFiniteType)
open Projector.Image (exists_image trace_pow trace_sum)
open Parts (Agree)

namespace Isotypic

theorem sum_mul {F K E V I : Type} [Field F] [Field K] [Algebra F K] [Field E] [AddCommGroup V] [Module F V] [Monoid I] (u : I → Module.End F V) (j : E →+* K)
    (p q : MonoidAlgebra E I) (anti : ∀ c ∈ p.coeff.support, ∀ c' ∈ q.coeff.support, u (c * c') = u c' * u c) :
    ((p * q).coeff.sum fun c x => j x • (u c).baseChange K : Module.End K (K ⊗[F] V)) =
      (q.coeff.sum fun c x => j x • (u c).baseChange K) * p.coeff.sum fun c x => j x • (u c).baseChange K := by
  have zero (c) : j 0 • (u c).baseChange K = 0 := by rw [map_zero, zero_smul]
  have add (c x y) : j (x + y) • (u c).baseChange K = j x • (u c).baseChange K + j y • (u c).baseChange K := by rw [map_add, add_smul]
  rw [MonoidAlgebra.mul_def, MonoidAlgebra.coeff_finsuppSum, Finsupp.sum_sum_index zero add, Finsupp.mul_sum]
  refine Finsupp.sum_congr fun c m => ?_
  rw [MonoidAlgebra.coeff_finsuppSum, Finsupp.sum_sum_index zero add, Finsupp.sum_mul]
  refine Finsupp.sum_congr fun c' m' => ?_
  rw [MonoidAlgebra.coeff_single, Finsupp.sum_single_index (zero _), anti c m c' m', LinearMap.baseChange_mul, smul_mul_smul_comm, map_mul, mul_comm (j _)]

theorem exists_le {G K W : Type} [Group G] [Field K] [AddCommGroup W] [Module K W] (H : Characters G K) {c r : ℕ} {n : Fin c → ℕ} {τ : ∀ a, G →* GL (Fin (n a)) K}
    (dis : AreDistinct τ) {ν : Fin c → ℕ} {B : Module.Basis (Fin r) K W} {ρ : G →* GL (Fin r) K} {γ : G → Module.End K W} {u : Module.End K W}
    (h : ∀ g, (ρ g).val = LinearMap.toMatrix B B (γ g)) (tr : ∀ g, (ρ g).val.trace = ∑ a, (ν a : K) * (τ a g).val.trace) (comm : ∀ g, Commute u (γ g))
    (idem : IsIdempotentElem u) : ∃ μ ≤ ν, ∀ g, LinearMap.trace K W (u * γ g ^ 1) = ∑ a, (μ a : K) * (τ a g).val.trace := by
  have := Module.Finite.of_basis B
  obtain ⟨_, T, _, inj, range, eq⟩ := exists_image h comm idem
  obtain ⟨s, T', _, inj', range', eq'⟩ := exists_image h (fun g => (Commute.one_left _).sub_left (comm g)) idem.one_sub
  have x (g) := trace_pow idem inj range (eq g) 1
  have y (g) := trace_pow idem.one_sub inj' range' (eq' g) 1
  simp only [pow_one] at x y ⊢
  simp only [← x]
  exact H.le τ ν T dis ⟨s, T', fun g => by rw [y, sub_mul, one_mul, map_sub, ← x, LinearMap.trace_eq_matrix_trace K B, ← h, tr]⟩

theorem matrix {G : Type} [Group G] {ℓ r : ℕ} [Fact ℓ.Prime] {A : OperatorSpace G ℚ_[ℓ]} {ρ : G →* GL (Fin r) (PadicAlgCl ℓ)} (h : A.HasMatrix ρ) : Module.Finite ℚ_[ℓ] A.V ∧
    ∃ B : Module.Basis (Fin r) (PadicAlgCl ℓ) (PadicAlgCl ℓ ⊗[ℚ_[ℓ]] A.V), ∀ g, (ρ g).val = LinearMap.toMatrix B B ((A.act g).baseChange (PadicAlgCl ℓ)) :=
  have ⟨b, hb⟩ := h
  ⟨.of_basis b, Algebra.TensorProduct.basis _ b, fun g => (hb g).trans (LinearMap.toMatrix_baseChange _ _ b b).symm⟩

variable {F : Type} [Field F] [NumberField F]

theorem away (ℓ : ℕ) [h : Fact ℓ.Prime] : ∀ᶠ v : HeightOneSpectrum (𝓞 F) in cofinite, (ℓ : 𝓞 F) ∉ v.asIdeal :=
  (Ideal.finite_factors (I := Ideal.span {(ℓ : 𝓞 F)}) (by simpa using h.out.ne_zero)).subset fun _ m => Ideal.dvd_span_singleton.2 (not_not.1 m)

theorem intSum {ℓ ℓ₁ c : ℕ} [Fact ℓ.Prime] [Fact ℓ₁.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ} {ι₁ : PadicAlgCl ℓ₁ ≃+* ℂ} {φ : Fin c → Gal(AlgebraicClosure F/F) → PadicAlgCl ℓ}
    {φ₁ : Fin c → Gal(AlgebraicClosure F/F) → PadicAlgCl ℓ₁} (h : ∀ a, Agree ι ι₁ (φ a) (φ₁ a)) (z : Fin c → ℤ) :
    Agree ι ι₁ (fun g => ∑ a, z a * φ a g) fun g => ∑ a, z a * φ₁ a g :=
  (eventually_all.2 h).mono fun _ h 𝔓 p q g f => by simp only [map_sum, map_mul, map_intCast, fun a => h a 𝔓 p q g f]

end Isotypic

open Isotypic

theorem isotypicParts (hC : St_Characters) (F : Type) [Field F] [NumberField F] (a ε rec) (L : LocalCorrespondence.IsLocalLanglandsData a ε rec) (con : Constituents ε rec F) (tra : Traces F)
    (hM : ∀ (X : Scheme.{0}) (f : X ⟶ Spec (.of F)) (U : X.Opens), IsSeparatedOfFiniteType f → ∀ (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ),
      ∃ (r : ℕ) (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)), (cohomology f U ℓ i).HasMatrix ρ) :
    IsotypicParts ε rec F := by
  intro X f U d proper hd E _ _ p keeps idem
  have sep : IsSeparatedOfFiniteType f := ⟨inferInstance, inferInstance, inferInstance⟩
  obtain ⟨c, n, Z, _, mot, h⟩ := (con X f U sep).2 d hd
  choose τ ν irr poly range _ using h
  have dis (ℓ : ℕ) [Fact ℓ.Prime] (ι) : AreDistinct (τ ℓ ι) := fun a => ⟨(irr ℓ ι a).1, (irr ℓ ι a).2.2⟩
  have H (ℓ : ℕ) [Fact ℓ.Prime] := hC Gal(AlgebraicClosure F/F) (PadicAlgCl ℓ)
  have key (ℓ : ℕ) [Fact ℓ.Prime] (ι) (j : E →+* PadicAlgCl ℓ) (i : ℕ) : ∃ μ ≤ ν ℓ ι i, (IsIdempotentElem (combination U i p j) ∧
      (∃ (r : ℕ) (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)), IsImage (combination U i p j) ρ) ∧
      ∀ (r : ℕ) (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)), IsImage (combination U i p j) ρ →
        ∀ g, (ρ g).val.charpoly = ∏ a, (τ ℓ ι a g).val.charpoly ^ μ a) ∧
      ∀ g, ∑ a, (μ a : PadicAlgCl ℓ) * (τ ℓ ι a g).val.trace = ∑ e ∈ p.coeff.support, j (p.coeff e) *
        algebraMap ℚ_[ℓ] _ (LinearMap.trace ℚ_[ℓ] _ (pullBack U ℓ i e * (cohomology f U ℓ i).act g ^ 1)) := by
    obtain ⟨r, ρ, hρ⟩ := hM X f U sep ℓ i
    obtain ⟨_, B, hB⟩ := matrix hρ
    have proj : IsIdempotentElem (combination U i p j) := by
      rw [IsIdempotentElem, combination, ← sum_mul _ j p p fun e m e' m' => pullBack_mul ℓ i (keeps e m).2.le (keeps e' m').2.le, idem.eq]
    have comm (g) : Commute (combination U i p j) (((cohomology f U ℓ i).act g).baseChange (PadicAlgCl ℓ)) :=
      Commute.sum_left _ _ _ fun e m => ((((tra X f U d proper hd e (keeps e m)).1 ℓ i).2 g).map (Module.End.baseChangeHom _ (PadicAlgCl ℓ) _)).smul_left _
    obtain ⟨μ, le, eq⟩ := exists_le (H ℓ) (dis ℓ ι) hB (((H ℓ).trace _ _ _).1 (poly ℓ ι i r ρ hρ)) comm proj
    refine ⟨μ, le, ⟨proj, exists_image hB comm proj, fun s T ⟨b, inj, im, equiv⟩ => ((H ℓ).trace _ _ _).2 fun g => ?_⟩,
      fun g => (eq g).symm.trans (trace_sum (pullBack U ℓ i) j p.coeff _ 1)⟩
    rw [← eq, ← trace_pow proj inj im (equiv g), pow_one]
  choose μ le image tr using key
  obtain ⟨z, hz⟩ : ∃ z : ∀ (ℓ : ℕ) [Fact ℓ.Prime], (PadicAlgCl ℓ ≃+* ℂ) → (E →+* PadicAlgCl ℓ) → Fin c → ℤ, ∀ (ℓ : ℕ) [Fact ℓ.Prime] (ι j a),
      ∑ i ∈ Finset.range (2 * d + 1), (-1) ^ i * (μ ℓ ι j i a : ℤ) = z ℓ ι j a := ⟨_, fun _ _ _ _ _ => rfl⟩
  have euler (ℓ : ℕ) [Fact ℓ.Prime] (ι j g) : ∑ a, (z ℓ ι j a : PadicAlgCl ℓ) * (τ ℓ ι a g).val.trace = ∑ e ∈ p.coeff.support, j (p.coeff e) *
      algebraMap ℚ_[ℓ] _ (∑ i ∈ Finset.range (2 * d + 1), (-1) ^ i * LinearMap.trace ℚ_[ℓ] _ (pullBack U ℓ i e * (cohomology f U ℓ i).act g ^ 1)) := by
    simp only [← hz, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast, Finset.sum_mul, mul_assoc, map_sum, map_mul, map_pow,
      map_neg, map_one, Finset.mul_sum, mul_left_comm (j _)]
    rw [Finset.sum_comm, Finset.sum_comm (s := p.coeff.support)]
    exact Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum, ← Finset.mul_sum, tr]
  have same (ℓ ℓ₁ : ℕ) [Fact ℓ.Prime] [Fact ℓ₁.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ) (j) (ι₁ : PadicAlgCl ℓ₁ ≃+* ℂ) (j₁) (s : ι.toRingHom.comp j = ι₁.toRingHom.comp j₁) :
      z ℓ ι j = z ℓ₁ ι₁ j₁ := by
    have x := intSum (fun a => Parts.agree (Parts.companion L (irr ℓ ι a).2.1.side (irr ℓ₁ ι₁ a).2.1.side)) (z ℓ ι j)
    have y : Agree ι ι₁ (fun g => ∑ a, (z ℓ ι j a : PadicAlgCl ℓ) * (τ ℓ ι a g).val.trace) fun g => ∑ a, (z ℓ₁ ι₁ j₁ a : PadicAlgCl ℓ₁) * (τ ℓ₁ ι₁ a g).val.trace := by
      filter_upwards [(eventually_all_finset _).2 fun e m => (tra X f U d proper hd e (keeps e m)).2, away ℓ, away ℓ₁] with v h o o₁ 𝔓 max lies g acts
      rw [euler, euler, map_sum, map_sum]
      refine Finset.sum_congr rfl fun e m => ?_
      obtain ⟨t, ht⟩ := h e m 𝔓 max lies g acts 1
      rw [ht ℓ o, ht ℓ₁ o₁, map_mul, map_mul, map_ratCast, map_ratCast, map_ratCast, map_ratCast]
      exact congrArg (· * _) (DFunLike.congr_fun s _)
    have cont (w : Fin c → ℤ) : Continuous fun g => ∑ a, (w a : PadicAlgCl ℓ₁) * (τ ℓ₁ ι₁ a g).val.trace :=
      continuous_finsetSum _ fun a _ => continuous_const.mul (Parts.continuous_trace (irr ℓ₁ ι₁ a).2.1.side.geometric.1)
    refine sub_eq_zero.1 ((H ℓ₁).independent _ _ (dis ℓ₁ ι₁) fun g => ?_)
    simp only [Pi.sub_apply, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
    exact sub_eq_zero.2 (x.unique y (cont _) (cont _) g)
  have one (s : E →+* ℂ) : ∃ e, ∀ (ℓ : ℕ) [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ) (j), ι.toRingHom.comp j = s → z ℓ ι j = e := by
    by_cases h : ∃ (ℓ : ℕ) (_ : Fact ℓ.Prime) (ι : PadicAlgCl ℓ ≃+* ℂ) (j : E →+* PadicAlgCl ℓ), ι.toRingHom.comp j = s
    · obtain ⟨ℓ₁, _, ι₁, j₁, rfl⟩ := h
      exact ⟨_, fun ℓ _ ι j => same ℓ ℓ₁ ι j ι₁ j₁⟩
    · exact ⟨0, fun ℓ prime ι j q => (h ⟨ℓ, prime, ι, j, q⟩).elim⟩
  choose e he using one
  exact ⟨c, n, Z, e, mot, fun ℓ _ ι j => ⟨τ ℓ ι, μ ℓ ι j, irr ℓ ι, image ℓ ι j,
    fun i a ne => range ℓ ι i a fun o => ne (Nat.le_zero.1 ((le ℓ ι j i a).trans o.le)), fun a => (hz ℓ ι j a).trans (congrFun (he _ ℓ ι j rfl) a)⟩⟩

end MainClauses.ArithmeticGeometry.FiniteType

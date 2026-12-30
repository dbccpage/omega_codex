import Gln.GaussianModel.SteinbergForms.Legs.Models.Defs
import Gln.GaussianModel.Foundations.Motives.Arithmetic.FrobeniusInertia
import Gln.GaussianModel.MaassForms.TwoLegs.Covers.PlacesOverPrimes

noncomputable section
namespace SteinbergForms.Legs
open GaussianFoundations GaussianFoundations.Motives NumberField Filter Topology
open GaussianFoundations.Ideles (pnorm)
open NumberField.RingOfIntegers (mapRingHom)

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]

abbrev turn (γ : GalQ) (i : F →+* Qbar) : F →+* Qbar := (γ : Qbar →+* Qbar).comp i

omit [NumberField F] in
theorem map_turn (γ : GalQ) (i : F →+* Qbar) (x) : mapRingHom (turn γ i) x = γ • mapRingHom i x := rfl

theorem eventually_fixes (i : F →+* Qbar) : ∀ᶠ u : GalQ in 𝓝 1, ∀ a, u (i a) = i a :=
  have : FiniteDimensional ℚ i.toRatAlgHom.fieldRange := i.toRatAlgHom.toLinearMap.finiteDimensional_range
  mem_of_superset (i.toRatAlgHom.fieldRange.fixingSubgroup_isOpen.mem_nhds (one_mem _)) fun _ h a => h ⟨i a, a, rfl⟩

namespace Prime
variable (P : Prime) {σ γ : GalQ} (i : F →+* Qbar)

def large : Filter Prime := comap p cofinite

theorem tendsto_large : Tendsto (fun P : Prime => (P.p : ℝ)) large atTop :=
  (tendsto_natCast_atTop_atTop.comp (Nat.cofinite_eq_atTop ▸ Nat.Primes.coe_nat_injective.tendsto_cofinite)).comp tendsto_comap

@[simp] theorem mem_under {x} : x ∈ (P.under i).asIdeal ↔ mapRingHom i x ∈ P.ideal := .rfl

theorem under_mem : P.under i ∈ Maass.Legs.primesAbove F P.p := by simpa using P.mem

@[simp] theorem smul_under (γ : GalQ) : (γ • P).under (turn γ i) = P.under i := by
  ext x; rw [mem_under, mem_under, mem_smul, map_turn, inv_smul_smul]

theorem tendsto_under : Tendsto (under · i) large cofinite := fun _ h =>
  ((Maass.Legs.eventually_primesAbove.2 h).comap p).mono fun P k => k _ (P.under_mem i)

theorem exists_isFrob : ∃ σ, P.IsFrob σ := Arithmetic.exists_frobenius_at P.p.2 P.mem

variable {P} in
theorem IsFrob.conj (h : P.IsFrob σ) (γ : GalQ) : (γ • P).IsFrob (γ * σ * γ⁻¹) := fun x => by
  rw [mem_smul, smul_sub, smul_pow', mul_smul, mul_smul, inv_smul_smul]; exact h _

theorem eventually_notMem {x : 𝓞 Qbar} (n : x ≠ 0) : ∀ᶠ P in large, x ∉ P.ideal := by
  obtain ⟨k, m, z⟩ := (Submodule.ne_bot_iff _).1 (Ideal.under_ne_bot_of_integral_mem (R := ℤ) n (Ideal.mem_span_singleton_self x) (Algebra.IsIntegral.isIntegral x))
  filter_upwards [tendsto_large.eventually_gt_atTop k.natAbs] with P l h
  have : k ∈ P.ideal.under ℤ := (Ideal.span_singleton_le_iff_mem _).2 h m
  rw [← (Arithmetic.liesOver P.p.2 P.mem).over, Ideal.mem_span_singleton, Int.natCast_dvd] at this
  exact (Nat.le_of_dvd (Int.natAbs_pos.2 z) this).not_gt (mod_cast l)

variable (F) in
theorem eventually_eq : ∀ᶠ P in large, ∀ i j : F →+* Qbar, (∀ x, mapRingHom i x - mapRingHom j x ∈ P.ideal) → i = j := by
  refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
  by_cases h : ∀ x, mapRingHom i x = mapRingHom j x
  · exact .of_forall fun _ _ => IsFractionRing.ringHom_ext (A := 𝓞 F) fun x => congr(($(h x) : Qbar))
  · obtain ⟨x, n⟩ := not_forall.1 h
    exact (eventually_notMem (sub_ne_zero.2 n)).mono fun _ a b => (a (b x)).elim

theorem pnorm_eq_iff : pnorm (P.under i) = P.p ↔ ∀ x, x ^ P.p.1 - x ∈ (P.under i).asIdeal := by
  classical
  let I := (P.under i).asIdeal
  let _ := Ideal.Quotient.field I
  have : Finite (𝓞 F ⧸ I) := I.finiteQuotientOfFreeOfNeBot (P.under i).ne_bot
  let _ := Fintype.ofFinite (𝓞 F ⧸ I)
  have e : pnorm (P.under i) = Fintype.card (𝓞 F ⧸ I) := Nat.card_eq_fintype_card (α := 𝓞 F ⧸ I)
  refine ⟨fun h x => Ideal.Quotient.eq.1 (by rw [map_pow, ← h, e, FiniteField.pow_card]), fun h => (e.trans_le ?_).antisymm (Maass.Legs.le_pnorm (P.under_mem i))⟩
  rw [← FiniteField.X_pow_card_sub_X_natDegree_eq (𝓞 F ⧸ I) P.p.2.one_lt]
  refine Polynomial.card_le_degree_of_subset_roots fun x _ => (Polynomial.mem_roots (FiniteField.X_pow_card_sub_X_ne_zero _ P.p.2.one_lt)).2 ?_
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  simpa using Ideal.Quotient.eq_zero_iff_mem.2 (h x)

variable {P} in
theorem IsFrob.pnorm_eq (h : P.IsFrob σ) (k : ∀ a, σ (i a) = i a) : pnorm (P.under i) = P.p := (P.pnorm_eq_iff i).2 fun x => by
  have := neg_mem (h (mapRingHom i x))
  rwa [show σ • mapRingHom i x = mapRingHom i x from RingOfIntegers.ext (k x), neg_sub, ← map_pow, ← map_sub] at this

theorem eventually_frob_fixes : ∀ᶠ P in large, pnorm (P.under i) = P.p → ∀ σ, P.IsFrob σ → ∀ a, σ (i a) = i a :=
  (eventually_eq F).mono fun P h e σ f => RingHom.congr_fun <| h (turn σ i) i fun x => by
    have := add_mem (f (mapRingHom i x)) ((P.mem_under i).1 ((P.pnorm_eq_iff i).1 e x))
    rwa [map_sub, map_pow, sub_add_sub_cancel] at this
end Prime

theorem eq_of_stabilisers {Z : Type} [Group Z] {f g : Z →* GalQ} (onto : Function.Surjective g) (h : ∀ z x, g z x = x ↔ f z x = x) : f = g := by
  ext z x
  let e : Qbar →+* ℂ := (@IsAlgClosed.lift ℂ _ _ ℚ _ _ Qbar _ _ (AlgebraicClosure.instAlgebra ℚ) _ _ _ (AlgebraicClosure.isAlgebraic ℚ)).toRingHom
  obtain ⟨c, hc⟩ : ∃ c : GalQ, ∀ x, e (c x) = star (e x) :=
    let ⟨c, k⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ) e (ComplexEmbedding.conjugate e) (Subsingleton.elim ..)
    ⟨c.symm, RingHom.congr_fun k⟩
  have real x : c x = x ↔ (e x).im = 0 := by rw [← e.injective.eq_iff, hc]; exact Complex.conj_eq_iff_im
  obtain ⟨u, hu⟩ : ∃ u, f z = u * g z := ⟨f z / g z, by simp⟩
  suffices ∀ x, u x = x by rw [hu]; exact this _
  have keep x (r : (e x).im = 0) : (e (u x)).im = 0 := by
    obtain ⟨w, rfl⟩ := onto c
    obtain ⟨x, rfl⟩ := (g z).surjective x
    have := h (z⁻¹ * w * z) x
    simp only [map_mul, map_inv, AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq] at this
    rw [← real, h]; rw [← real, this, hu] at r; exact r
  have le x (r : (e x).im = 0) : (e x).re ≤ (e (u x)).re := le_of_forall_rat_lt_imp_le fun q l => by
    obtain ⟨y, k⟩ := IsAlgClosed.exists_eq_mul_self (x - q)
    have a := congr((e $k).re); have b := congr((e $k).im); have d := congr((e (u $k)).re)
    simp only [map_sub, map_ratCast, map_mul, Complex.sub_re, Complex.sub_im, Complex.ratCast_re, Complex.ratCast_im, Complex.mul_re, Complex.mul_im, r] at a b d
    rw [keep y ((mul_eq_zero.1 (by linarith : (e y).re * (e y).im = 0)).resolve_left fun z => by nlinarith [mul_self_nonneg (e y).im])] at d
    nlinarith [mul_self_nonneg (e (u y)).re]
  have fix x (r : c x = x) : u x = x := by
    rw [real] at r
    exact e.injective (Complex.ext (le_antisymm (by simpa using le (-x) (by simpa)) (le x r)) ((keep x r).trans r.symm))
  obtain ⟨i, sq⟩ := IsAlgClosed.exists_eq_mul_self (-1 : Qbar)
  have sign (σ : GalQ) : σ i = i ∨ σ i = -i := mul_self_eq_mul_self_iff.1 (by rw [← map_mul, ← sq]; simp)
  have ci : c i = -i := (sign c).resolve_left fun r => by
    have := congr((e $sq).re); simp [(real i).1 r] at this; nlinarith [mul_self_nonneg (e i).re]
  have ui : u i = i := by
    have : f z i = g z i := by have := h z i; have := sign (f z); have := sign (g z); grind
    rw [hu, AlgEquiv.mul_apply] at this
    obtain k | k := sign (g z) <;> simpa [k] using this
  intro x
  have cc : c (c x) = x := e.injective (by simp [hc])
  have a := fix (x + c x) (by rw [map_add, cc, add_comm])
  have b := fix (i * (x - c x)) (by rw [map_mul, map_sub, cc, ci]; ring)
  rw [map_add] at a; rw [map_mul, map_sub, ui] at b
  linear_combination a / 2 - i * b / 2 - (u x - u (c x) - x + c x) / 2 * sq

end SteinbergForms.Legs

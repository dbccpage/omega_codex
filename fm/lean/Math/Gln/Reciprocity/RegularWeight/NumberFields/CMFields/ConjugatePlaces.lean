import Gln.Functoriality.SmallRank.Statements.VanishingBelowMiddleDegree.Statement
import Gln.Reciprocity.RegularWeight.Adeles.UnitaryGroup.FixedPoints
import Gln.Functoriality.SmallRank.Schemes.Correspondences.Compactification
import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.SubspaceProjections
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.Topology
section
open NumberField IsDedekindDomain
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicCohomology
namespace SplitPlacesConjugationFree
variable {E : Type} [Field E] [NumberField E] {ℓ : ℕ}

theorem intValuation_prime_eq_exp_neg_one (w : HeightOneSpectrum (𝓞 E))
    (hv : Valued.v ((ℓ : ℕ) : w.adicCompletion E) = WithZero.exp (-1 : ℤ)) :
    w.intValuation (ℓ : 𝓞 E) = WithZero.exp (-1 : ℤ) := by
  rw [← hv, ← w.valuation_of_algebraMap (K := E), ← w.valuedAdicCompletion_eq_valuation]
  simp

theorem not_mem_of_coprime (hℓ : ℓ.Prime) (w : HeightOneSpectrum (𝓞 E)) (hw : (ℓ : 𝓞 E) ∈ w.asIdeal)
    {u : ℕ} (hu : ¬ ℓ ∣ u) : (u : 𝓞 E) ∉ w.asIdeal := by
  intro h
  have hc : IsCoprime (u : ℤ) (ℓ : ℤ) :=
    Nat.isCoprime_iff_coprime.2 (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hℓ).2 hu))
  obtain ⟨a, b, hab⟩ := hc
  have e := congrArg (Int.cast : ℤ → 𝓞 E) hab
  push_cast at e
  have h1 : (1 : 𝓞 E) ∈ w.asIdeal := e ▸ w.asIdeal.add_mem (w.asIdeal.mul_mem_left _ h) (w.asIdeal.mul_mem_left _ hw)
  exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)

theorem nat_mem_pow_iff (hℓ : ℓ.Prime) (w : HeightOneSpectrum (𝓞 E)) (hw : (ℓ : 𝓞 E) ∈ w.asIdeal)
    (hv : w.intValuation (ℓ : 𝓞 E) = WithZero.exp (-1 : ℤ)) (k n : ℕ) :
    (n : 𝓞 E) ∈ w.asIdeal ^ k ↔ ℓ ^ k ∣ n := by
  constructor
  · intro h
    rcases eq_or_ne n 0 with rfl | hn
    · exact dvd_zero _
    obtain ⟨a, u, hu, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn ℓ hℓ.one_lt.ne'
    have h1 : w.intValuation (u : 𝓞 E) = 1 := HeightOneSpectrum.intValuation_eq_one_iff.2 (not_mem_of_coprime hℓ w hw hu)
    rw [← w.intValuation_le_pow_iff_mem] at h
    push_cast at h
    rw [map_mul, map_pow, hv, h1, mul_one, ← WithZero.exp_nsmul, WithZero.exp_le_exp] at h
    have hk : k ≤ a := by simp at h; omega
    exact Dvd.dvd.mul_right (pow_dvd_pow ℓ hk) _
  · rintro ⟨m, rfl⟩
    push_cast
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hw k)

theorem exists_nat (hℓ : ℓ.Prime) (w : HeightOneSpectrum (𝓞 E)) (hw : (ℓ : 𝓞 E) ∈ w.asIdeal)
    (hc : Nat.card (𝓞 E ⧸ w.asIdeal) = ℓ)
    (hv : w.intValuation (ℓ : 𝓞 E) = WithZero.exp (-1 : ℤ)) (k : ℕ) (x : 𝓞 E) :
    ∃ n : ℕ, x - n ∈ w.asIdeal ^ k := by
  have hcard : Nat.card (𝓞 E ⧸ w.asIdeal ^ k) = ℓ ^ k := by
    rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, map_pow, Ideal.absNorm_apply,
      Submodule.cardQuot_apply, hc]
  have : Finite (𝓞 E ⧸ w.asIdeal ^ k) := Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero _ hℓ.ne_zero)
  have : NeZero (ℓ ^ k) := ⟨pow_ne_zero _ hℓ.ne_zero⟩
  have : CharP (𝓞 E ⧸ w.asIdeal ^ k) (ℓ ^ k) := ⟨fun n => by
    rw [← map_natCast (Ideal.Quotient.mk (w.asIdeal ^ k)), Ideal.Quotient.eq_zero_iff_mem,
      nat_mem_pow_iff hℓ w hw hv]⟩
  have hb := (ZMod.castHom_injective (n := ℓ ^ k) (𝓞 E ⧸ w.asIdeal ^ k)).bijective_of_nat_card_le
    (by rw [hcard, Nat.card_zmod])
  obtain ⟨z, hz⟩ := hb.2 (Ideal.Quotient.mk _ x)
  refine ⟨z.val, ?_⟩
  rw [← Ideal.Quotient.eq, ← hz, map_natCast]
  simp [ZMod.natCast_val]

theorem fix_all [IsCMField E] (hℓ : ℓ.Prime) (w : HeightOneSpectrum (𝓞 E)) (hw : (ℓ : 𝓞 E) ∈ w.asIdeal)
    (hc : Nat.card (𝓞 E ⧸ w.asIdeal) = ℓ)
    (hv : w.intValuation (ℓ : 𝓞 E) = WithZero.exp (-1 : ℤ)) (e : AutomorphyLiftingStatement.conjPlace E w = w) (x : 𝓞 E) :
    IsCMField.ringOfIntegersComplexConj E x = x := by
  set c := IsCMField.ringOfIntegersComplexConj E
  have hP : w.asIdeal.comap c.toRingEquiv.toRingHom = w.asIdeal := congrArg HeightOneSpectrum.asIdeal e
  have hk : ∀ k : ℕ, x - c x ∈ w.asIdeal ^ k := fun k => by
    obtain ⟨n, hn⟩ := exists_nat hℓ w hw hc hv k x
    have h2 : c.toRingEquiv.toRingHom (x - n) ∈ w.asIdeal ^ k := by
      have := Ideal.le_comap_pow (f := c.toRingEquiv.toRingHom) (K := w.asIdeal) k
      rw [hP] at this
      exact this hn
    have h3 : c.toRingEquiv.toRingHom (x - n) = c x - n := by simp
    rw [h3] at h2
    have := (w.asIdeal ^ k).sub_mem hn h2
    simpa using this
  have h0 : x - c x ∈ (⊥ : Ideal (𝓞 E)) := by
    rw [← Ideal.iInf_pow_eq_bot_of_isDomain (I := w.asIdeal) w.isPrime.ne_top]
    exact Ideal.mem_iInf.2 hk
  exact (sub_eq_zero.1 ((Ideal.mem_bot).1 h0)).symm

theorem conj_ne [IsCMField E] (hℓ : ℓ.Prime) (w : HeightOneSpectrum (𝓞 E)) (hw : (ℓ : 𝓞 E) ∈ w.asIdeal)
    (hc : Nat.card (𝓞 E ⧸ w.asIdeal) = ℓ)
    (hv : w.intValuation (ℓ : 𝓞 E) = WithZero.exp (-1 : ℤ)) : AutomorphyLiftingStatement.conjPlace E w ≠ w := by
  intro e
  apply IsCMField.complexConj_ne_one (K := E)
  have key : ∀ a : 𝓞 E, IsCMField.complexConj E (algebraMap (𝓞 E) E a) = algebraMap (𝓞 E) E a := fun a => by
    have := congrArg (fun y : 𝓞 E => (y : E)) (fix_all hℓ w hw hc hv e a)
    simpa using this
  ext z
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 E) z
  rw [map_div₀, key, key, AlgEquiv.one_apply]

end SplitPlacesConjugationFree
end AutomorphicCohomology
end
end
section
open NumberField IsDedekindDomain
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicCohomology
namespace ConjugatePlacePairs
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

def pairSetoid (ℓ : ℕ) : Setoid {w : AdelicSymplecticBasics.Pl E // (ℓ : 𝓞 E) ∈ w.asIdeal} where
  r u v := u.1 = v.1 ∨ u.1 = UnitaryLift.cP v.1
  iseqv := ⟨fun _ => .inl rfl, fun {u v} h => h.elim (fun e => .inl e.symm) (fun e => .inr (by rw [e]; exact (AutomorphyLiftingStatement.cPl_cPl _).symm)),
    fun {u v x} h g => by
      rcases h with h | h <;> rcases g with g | g
      · exact .inl (h.trans g)
      · exact .inr (h.trans g)
      · exact .inr (by rw [h, g])
      · exact .inl (by rw [h, g]; exact AutomorphyLiftingStatement.cPl_cPl _)⟩

theorem finite_over {ℓ : ℕ} (hℓ : ℓ.Prime) : Finite {w : AdelicSymplecticBasics.Pl E // (ℓ : 𝓞 E) ∈ w.asIdeal} := by
  have hI : Ideal.span {(ℓ : 𝓞 E)} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact_mod_cast hℓ.ne_zero
  refine ((Ideal.finite_factors hI).subset fun u hu => ?_).to_subtype
  exact Ideal.dvd_span_singleton.2 hu

end ConjugatePlacePairs

theorem splitC_ne (E : Type) [Field E] [NumberField E] [IsCMField E] (ℓ : ℕ) (hℓ : ℓ.Prime) (h : MiddleDegreeVanishing.SplitsCompletelyIn E ℓ)
    (w : AdelicSymplecticBasics.Pl E) (hw : (ℓ : 𝓞 E) ∈ w.asIdeal) : UnitaryLift.cP w ≠ w :=
  SplitPlacesConjugationFree.conj_ne hℓ w hw (h w hw).1 (SplitPlacesConjugationFree.intValuation_prime_eq_exp_neg_one w (h w hw).2)

theorem reps_ex (E : Type) [Field E] [NumberField E] [IsCMField E] (ℓ : ℕ) (hℓ : ℓ.Prime) (h : MiddleDegreeVanishing.SplitsCompletelyIn E ℓ) :
    ∃ (ι : Type) (_ : Fintype ι) (w : ι → AdelicSymplecticBasics.Pl E), MiddleDegreeVanishing.Reps ℓ w := by
  have hf := ConjugatePlacePairs.finite_over (E := E) hℓ
  let s := ConjugatePlacePairs.pairSetoid (E := E) ℓ
  have := Fintype.ofFinite (Quotient s)
  refine ⟨Quotient s, inferInstance, fun v => (Quotient.out v).1,
    fun v => ⟨(Quotient.out v).2, splitC_ne E ℓ hℓ h _ (Quotient.out v).2⟩, fun u hu => ?_⟩
  have key : ∀ v : Quotient s, (u = (Quotient.out v).1 ∨ u = UnitaryLift.cP (Quotient.out v).1) ↔ Quotient.mk s ⟨u, hu⟩ = v :=
    fun v => by
      constructor
      · intro h
        rw [← Quotient.out_eq v]
        exact Quotient.sound h
      · rintro rfl
        exact s.symm (Quotient.mk_out (s := s) (⟨u, hu⟩ : {w : AdelicSymplecticBasics.Pl E // (ℓ : 𝓞 E) ∈ w.asIdeal}))
  exact ⟨Quotient.mk s ⟨u, hu⟩, (key _).2 rfl, fun v h => ((key v).1 h).symm⟩

end AutomorphicCohomology
end
end
section
open scoped NumberField Classical
open NumberField
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace ConjugatePairRepresentatives
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem reps_of (ℓ : ℕ) (hℓ : ℓ.Prime) (h : ∀ w : AdelicSymplecticBasics.Pl E, (ℓ : 𝓞 E) ∈ w.asIdeal → UnitaryLift.cP w ≠ w) :
    ∃ (ι : Type) (_ : Fintype ι) (w : ι → AdelicSymplecticBasics.Pl E), MiddleDegreeVanishing.Reps ℓ w := by
  have hf := ConjugatePlacePairs.finite_over (E := E) hℓ
  let s := ConjugatePlacePairs.pairSetoid (E := E) ℓ
  have := Fintype.ofFinite (Quotient s)
  refine ⟨Quotient s, inferInstance, fun v => (Quotient.out v).1,
    fun v => ⟨(Quotient.out v).2, h _ (Quotient.out v).2⟩, fun u hu => ?_⟩
  have key : ∀ v : Quotient s, (u = (Quotient.out v).1 ∨ u = UnitaryLift.cP (Quotient.out v).1) ↔ Quotient.mk s ⟨u, hu⟩ = v :=
    fun v => by
      constructor
      · intro h
        rw [← Quotient.out_eq v]
        exact Quotient.sound h
      · rintro rfl
        exact s.symm (Quotient.mk_out (s := s) (⟨u, hu⟩ : {w : AdelicSymplecticBasics.Pl E // (ℓ : 𝓞 E) ∈ w.asIdeal}))
  exact ⟨Quotient.mk s ⟨u, hu⟩, (key _).2 rfl, fun v h => ((key v).1 h).symm⟩

theorem prod_mul {ℓ : ℕ} (hℓ : ℓ.Prime) {ι : Type} [Fintype ι] {w : ι → AdelicSymplecticBasics.Pl E} (hw : MiddleDegreeVanishing.Reps ℓ w)
    (T : Type) [CommRing T] (f : AdelicSymplecticBasics.Pl E → T) :
    ∃ c : T, ∏ᶠ u ∈ {u : AdelicSymplecticBasics.Pl E | (ℓ : 𝓞 E) ∈ u.asIdeal}, f u = (∏ v, f (w v)) * c := by
  have hS : Set.Finite {u : AdelicSymplecticBasics.Pl E | (ℓ : 𝓞 E) ∈ u.asIdeal} :=
    Set.finite_coe_iff.1 (ConjugatePlacePairs.finite_over (E := E) hℓ)
  have hinj : Set.InjOn w (Finset.univ : Finset ι) := fun a _ b _ e =>
    (hw.2 (w a) (hw.1 a).1).unique (Or.inl rfl) (Or.inl e)
  have hsub : Finset.univ.image w ⊆ hS.toFinset := fun u hu => by
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hu
    exact hS.mem_toFinset.2 (hw.1 v).1
  refine ⟨∏ x ∈ hS.toFinset \ Finset.univ.image w, f x, ?_⟩
  rw [finprod_mem_eq_finite_toFinset_prod _ hS, ← Finset.prod_sdiff hsub, Finset.prod_image hinj, mul_comm]
end ConjugatePairRepresentatives
end AutomorphicCohomology
end
end
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa unitaryLocalComponent unitaryProductLevel₂ ix4 IsLocalUnitaryEmbedding)
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicCohomology
namespace ComponentCommutation
variable [Rank] {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem mat_inv {A : Type} [CommRing A] [StarRing A] (a : UnitaryLift.EvenUnitaryGroup Rank.r A) (i j : UnitaryLift.EvenUnitaryIndex Rank.r) :
    UnitaryLift.mat a⁻¹ i j = star (UnitaryLift.mat a j.swap i.swap) := by
  have h : UnitaryLift.mat a * UnitaryLift.EvenFormMatrix Rank.r A * (UnitaryLift.mat a)ᴴ = UnitaryLift.EvenFormMatrix Rank.r A := a.2
  have e : UnitaryLift.mat a⁻¹ = UnitaryLift.EvenFormMatrix Rank.r A * (UnitaryLift.mat a)ᴴ * UnitaryLift.EvenFormMatrix Rank.r A := by
    refine (Units.inv_eq_of_mul_eq_one_right ?_)
    show UnitaryLift.mat a * _ = 1
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h, UnitaryLift.evenFormMatrix_mul_self]
  rw [e]
  rcases i with i | i <;> rcases j with j | j <;>
    simp [UnitaryLift.EvenFormMatrix, mul_apply, Fintype.sum_sum_type, one_apply]

theorem cmp_apply (u : Pl E) (g : UUa E) (a b : Fin (2 * Rank.r)) :
    (unitaryLocalComponent u g).val a b = AutomorphicRepresentationsGL.ev u (UnitaryLift.mat g (ix4.symm a) (ix4.symm b)) := rfl

def tau (a : Fin (2 * Rank.r)) : Fin (2 * Rank.r) := ix4 (ix4.symm a).swap

theorem tau_inj : Function.Injective (tau : Fin (2 * Rank.r) → Fin (2 * Rank.r)) := fun a b h => by
  have := congrArg Sum.swap (ix4.injective h)
  simpa using this

theorem cmp_conj {w u : Pl E} (h : UnitaryLift.cP w = u) (g : UUa E) (a b : Fin (2 * Rank.r)) :
    (unitaryLocalComponent u g).val a b = UnitaryLift.cL h ((unitaryLocalComponent w g⁻¹).val (tau b) (tau a)) := by
  have e := mat_inv g⁻¹ (ix4.symm a) (ix4.symm b)
  rw [inv_inv] at e
  rw [cmp_apply, cmp_apply, e]
  simp only [tau, Equiv.symm_apply_apply]
  exact DefiniteUnitaryGroup.c_apply (UnitaryLift.cA E) h _

theorem comp_one {w : Pl E} {g : UUa E} (h : unitaryLocalComponent w g = 1) : unitaryLocalComponent (UnitaryLift.cP w) g = 1 := by
  refine Units.ext (Matrix.ext fun a b => ?_)
  rw [cmp_conj rfl, map_inv, h, inv_one]
  by_cases e : a = b
  · subst e; simp
  · have : tau b ≠ tau a := fun x => e (tau_inj x).symm
    simp [one_apply, this, e]

theorem comp_int {w : Pl E} {g : UUa E} (h : unitaryLocalComponent w g ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) :
    unitaryLocalComponent (UnitaryLift.cP w) g ∈ SymplecticTransfer.IntegralGLSubgroup (UnitaryLift.cP w) (Fin (2 * Rank.r)) := by
  rw [SymplecticTransfer.mem_integralGLSubgroup] at *
  refine ⟨fun a b => ?_, fun a b => ?_⟩
  · rw [cmp_conj rfl, UnitaryLift.norm_cL, map_inv]; exact h.2 _ _
  · rw [← map_inv, cmp_conj rfl, UnitaryLift.norm_cL, inv_inv]; exact h.1 _ _

theorem inv_diag {K : Type} [Field K] {n : ℕ} (g : GL (Fin n) K) (h : ∀ a b, a ≠ b → g.val a b = 0) :
    ∀ a b, a ≠ b → (g⁻¹).val a b = 0 := fun a b hab => by
  have h1 : ((g⁻¹).val * g.val) a b = 0 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_apply_ne hab]
  have h2 : (g.val * (g⁻¹).val) b b = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one, one_apply_eq]
  rw [mul_apply, Finset.sum_eq_single b (fun k _ hk => by rw [h k b hk, mul_zero]) (by simp)] at h1
  rw [mul_apply, Finset.sum_eq_single b (fun k _ hk => by rw [h b k (Ne.symm hk), zero_mul]) (by simp)] at h2
  have : g.val b b ≠ 0 := left_ne_zero_of_mul_eq_one h2
  exact (mul_eq_zero.1 h1).resolve_right this

theorem comp_diag {w : Pl E} {g : UUa E} (h : ∀ a b, a ≠ b → (unitaryLocalComponent w g).val a b = 0) :
    ∀ a b, a ≠ b → (unitaryLocalComponent (UnitaryLift.cP w) g).val a b = 0 := fun a b hab => by
  rw [cmp_conj rfl, map_inv, inv_diag _ h _ _ (fun x => hab (tau_inj x).symm), map_zero]

theorem cmp_ext {x y : UUa E} (h : ∀ u, unitaryLocalComponent u x = unitaryLocalComponent u y) : x = y :=
  Subtype.ext (Units.ext (Matrix.ext fun i j => AutomorphicRepresentationsGL.ext_ev fun u => by
    have := congrArg (fun g : GL (Fin (2 * Rank.r)) (Fv E u) => g.val (ix4 i) (ix4 j)) (h u)
    simpa [cmp_apply] using this))

theorem comm_of {x y : UUa E} (h : ∀ u, Commute (unitaryLocalComponent u x) (unitaryLocalComponent u y)) : Commute x y :=
  cmp_ext fun u => by rw [map_mul, map_mul]; exact h u

end ComponentCommutation
end AutomorphicCohomology
end
end
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa unitaryLocalComponent unitaryProductLevel₂ ix4 IsLocalUnitaryEmbedding)
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicCohomology
namespace SplitPlaceConjugateComponent
open ComponentCommutation
variable [Rank] {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem cc (w : Pl E) : UnitaryLift.cP (UnitaryLift.cP w) = w := AutomorphyLiftingStatement.cPl_cPl w

theorem comp_int' {w u : Pl E} (h : UnitaryLift.cP w = u) {g : UUa E} (hg : unitaryLocalComponent w g ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) :
    unitaryLocalComponent u g ∈ SymplecticTransfer.IntegralGLSubgroup u (Fin (2 * Rank.r)) := by
  subst h; exact comp_int hg

theorem comp_diag' {w u : Pl E} (h : UnitaryLift.cP w = u) {g : UUa E} (hg : ∀ a b, a ≠ b → (unitaryLocalComponent w g).val a b = 0) :
    ∀ a b, a ≠ b → (unitaryLocalComponent u g).val a b = 0 := by
  subst h; exact comp_diag hg

theorem same_c (w : Pl E) {x y : UUa E} (h : unitaryLocalComponent w x = unitaryLocalComponent w y) : unitaryLocalComponent (UnitaryLift.cP w) x = unitaryLocalComponent (UnitaryLift.cP w) y := by
  have h1 : unitaryLocalComponent w (x * y⁻¹) = 1 := by rw [map_mul, map_inv, h, mul_inv_cancel]
  have := comp_one h1
  rw [map_mul, map_inv, mul_inv_eq_one] at this
  exact this

theorem mem_prod {J : ∀ w : Pl E, Subgroup (GL (Fin (2 * Rank.r)) (Fv E w))} {g : UUa E} :
    g ∈ unitaryProductLevel₂ J ↔ ∀ u, unitaryLocalComponent u g ∈ J u := by
  simp [unitaryProductLevel₂, Subgroup.mem_iInf]

theorem loc_cc {w : Pl E} {j : GL (Fin (2 * Rank.r)) (Fv E w) →* UUa E} (hj : IsLocalUnitaryEmbedding w j) :
    ∀ g u, u ≠ w → u ≠ UnitaryLift.cP w → unitaryLocalComponent u (j g) = 1 := hj.other

theorem comm_far (w w' : Pl E) (j : GL (Fin (2 * Rank.r)) (Fv E w) →* UUa E)
    (j' : GL (Fin (2 * Rank.r)) (Fv E w') →* UUa E)
    (hj : IsLocalUnitaryEmbedding w j) (hj' : IsLocalUnitaryEmbedding w' j') (h1 : w' ≠ w) (h2 : w' ≠ UnitaryLift.cP w) (a b) :
    Commute (j a) (j' b) := comm_of fun u => by
  by_cases e : u ≠ w ∧ u ≠ UnitaryLift.cP w
  · rw [hj.other a u e.1 e.2]; exact Commute.one_left _
  by_cases e' : u ≠ w' ∧ u ≠ UnitaryLift.cP w'
  · rw [hj'.other b u e'.1 e'.2]; exact Commute.one_right _
  exfalso
  have e1 : u = w ∨ u = UnitaryLift.cP w := by tauto
  have e2 : u = w' ∨ u = UnitaryLift.cP w' := by tauto
  rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2
  · exact h1 (e2.symm.trans e1)
  · exact h2 (by rw [← e1, e2, cc])
  · exact h2 (e2.symm.trans e1)
  · have := congrArg UnitaryLift.cP (e2.symm.trans e1)
    rw [cc, cc] at this
    exact h1 this

theorem prod_at (J : ∀ w : Pl E, Subgroup (GL (Fin (2 * Rank.r)) (Fv E w))) (w : Pl E)
    (j : GL (Fin (2 * Rank.r)) (Fv E w) →* UUa E)
    (h1 : J w = SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) (h2 : J (UnitaryLift.cP w) = SymplecticTransfer.IntegralGLSubgroup _ (Fin (2 * Rank.r))) (hj : IsLocalUnitaryEmbedding w j) :
    (∀ h, j h ∈ unitaryProductLevel₂ J ↔ h ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) ∧
    ∀ x ∈ unitaryProductLevel₂ J, ∃ k, j k ∈ unitaryProductLevel₂ J ∧ ∀ h, Commute (x * (j k)⁻¹) (j h) := by
  refine ⟨fun h => ⟨fun hm => ?_, fun hm => ?_⟩, fun x hx => ?_⟩
  · have := mem_prod.1 hm w
    rwa [hj.self, h1] at this
  · refine mem_prod.2 fun u => ?_
    by_cases e : u = w
    · rw [e, hj.self, h1]; exact hm
    by_cases e' : u = UnitaryLift.cP w
    · rw [e', h2]; exact comp_int (by rwa [hj.self])
    · rw [hj.other h u e e']; exact one_mem _
  · have hw : unitaryLocalComponent w x ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)) := by
      have := mem_prod.1 hx w
      rwa [h1] at this
    have y1 : unitaryLocalComponent w (x * (j (unitaryLocalComponent w x))⁻¹) = 1 := by simp [hj.self]
    refine ⟨unitaryLocalComponent w x, ?_, fun h => comm_of fun u => ?_⟩
    · refine mem_prod.2 fun u => ?_
      by_cases e : u = w
      · rw [e, hj.self, h1]; exact hw
      by_cases e' : u = UnitaryLift.cP w
      · have := comp_one y1
        rw [map_mul, map_inv, mul_inv_eq_one] at this
        rw [e', ← this]; exact mem_prod.1 hx _
      · rw [hj.other _ u e e']; exact one_mem _
    by_cases e : u = w
    · rw [e, y1]; exact Commute.one_left _
    by_cases e' : u = UnitaryLift.cP w
    · rw [e', comp_one y1]; exact Commute.one_left _
    · rw [hj.other h u e e']; exact Commute.one_right _

def phi (w : Pl E) (j' : GL (Fin (2 * Rank.r)) (Fv E (UnitaryLift.cP w)) →* UUa E) :
    GL (Fin (2 * Rank.r)) (Fv E (UnitaryLift.cP w)) →* GL (Fin (2 * Rank.r)) (Fv E w) := (unitaryLocalComponent w).comp j'

theorem phi_eq (w : Pl E) {j : GL (Fin (2 * Rank.r)) (Fv E w) →* UUa E}
    {j' : GL (Fin (2 * Rank.r)) (Fv E (UnitaryLift.cP w)) →* UUa E} (hj : IsLocalUnitaryEmbedding w j)
    (hj' : IsLocalUnitaryEmbedding (UnitaryLift.cP w) j') : j' = j.comp (phi w j') :=
  MonoidHom.ext fun g => cmp_ext fun u => by
    show _ = unitaryLocalComponent u (j (unitaryLocalComponent w (j' g)))
    by_cases h1 : u = w
    · subst h1; rw [hj.self]
    by_cases h2 : u = UnitaryLift.cP w
    · subst h2; exact (same_c w (by rw [hj.self])).symm
    · have h3 : u ≠ UnitaryLift.cP (UnitaryLift.cP w) := by rw [cc]; exact h1
      rw [hj.other _ u h1 h2, hj'.other g u h2 h3]

theorem phi_surj (w : Pl E) {j : GL (Fin (2 * Rank.r)) (Fv E w) →* UUa E}
    {j' : GL (Fin (2 * Rank.r)) (Fv E (UnitaryLift.cP w)) →* UUa E} (hj : IsLocalUnitaryEmbedding w j)
    (hj' : IsLocalUnitaryEmbedding (UnitaryLift.cP w) j') : Function.Surjective (phi w j') := fun g => by
  refine ⟨unitaryLocalComponent (UnitaryLift.cP w) (j g), ?_⟩
  have e : j' (unitaryLocalComponent (UnitaryLift.cP w) (j g)) = j g := cmp_ext fun u => by
    by_cases h1 : u = UnitaryLift.cP w
    · rw [h1, hj'.self]
    by_cases h2 : u = w
    · rw [h2]
      have := same_c (UnitaryLift.cP w) (x := j' (unitaryLocalComponent (UnitaryLift.cP w) (j g))) (y := j g) (by rw [hj'.self])
      rwa [cc] at this
    · rw [hj.other _ u h2 h1, hj'.other _ u h1 (by rw [cc]; exact h2)]
  show unitaryLocalComponent w (j' _) = g
  rw [e, hj.self]

theorem conjPlaceTransfer_mem_integralGL_iff (w : Pl E) {j' : GL (Fin (2 * Rank.r)) (Fv E (UnitaryLift.cP w)) →* UUa E}
    (hj' : IsLocalUnitaryEmbedding (UnitaryLift.cP w) j') (h : GL (Fin (2 * Rank.r)) (Fv E (UnitaryLift.cP w))) :
    phi w j' h ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)) ↔ h ∈ SymplecticTransfer.IntegralGLSubgroup (UnitaryLift.cP w) (Fin (2 * Rank.r)) := by
  constructor
  · intro hm
    have := comp_int' (w := w) rfl hm
    rwa [hj'.self] at this
  · intro hm
    exact comp_int' (cc w) (by rwa [hj'.self])

theorem phi_diag (w : Pl E) {j' : GL (Fin (2 * Rank.r)) (Fv E (UnitaryLift.cP w)) →* UUa E}
    (hj' : IsLocalUnitaryEmbedding (UnitaryLift.cP w) j') {h : GL (Fin (2 * Rank.r)) (Fv E (UnitaryLift.cP w))} (hd : ∀ a b, a ≠ b → h.val a b = 0) :
    ∀ a b, a ≠ b → (phi w j' h).val a b = 0 :=
  comp_diag' (cc w) (by rwa [hj'.self])

theorem orb_fin (w : Pl E) (δ : GL (Fin (2 * Rank.r)) (Fv E w)) :
    (MulAction.orbit (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) (δ : GL (Fin (2 * Rank.r)) (Fv E w) ⧸ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)))).Finite := by
  have ho : IsOpen (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)) : Set (GL (Fin (2 * Rank.r)) (Fv E w))) := SymplecticTransfer.integralGLSubgroup_open
  have hc : IsCompact (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)) : Set (GL (Fin (2 * Rank.r)) (Fv E w))) := SymplecticTransfer.integralGLSubgroup_compact
  have : DiscreteTopology (GL (Fin (2 * Rank.r)) (Fv E w) ⧸ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) := QuotientGroup.discreteTopology ho
  have : CompactSpace (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) := isCompact_iff_compactSpace.1 hc
  have hk : IsCompact (MulAction.orbit (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)))
      (δ : GL (Fin (2 * Rank.r)) (Fv E w) ⧸ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)))) := by
    refine isCompact_range ?_
    show Continuous fun k : SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)) =>
      ((k.1 * δ : GL (Fin (2 * Rank.r)) (Fv E w)) : GL (Fin (2 * Rank.r)) (Fv E w) ⧸ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)))
    exact continuous_quotient_mk'.comp (continuous_subtype_val.mul continuous_const)
  exact hk.finite_of_discrete

end SplitPlaceConjugateComponent
end AutomorphicCohomology
end
end

import Gln.GaussianModel.Foundations.Motives.NumberFields.Defs
import Gln.GaussianModel.Foundations.Theta.TestFunctions
import Gln.GaussianModel.Foundations.Hecke.Defs

noncomputable section
namespace GaussianFoundations.Motives.Fields.Faithful
open NumberField IsDedekindDomain HeightOneSpectrum Filter GaussianFoundations.Theta
open Ideles (Place pnorm)
variable {K : Type} [Field K] [NumberField K] (g : K ≃ₐ[ℚ] K)

abbrev onIntegers : 𝓞 K ≃+* 𝓞 K := RingOfIntegers.mapRingEquiv g.toRingEquiv

def conjPrime : Place K ≃ Place K := equivOfRingEquiv (onIntegers g)

theorem conjPrime_asIdeal (v : Place K) : (conjPrime g v).asIdeal = v.asIdeal.map (onIntegers g) := Ideal.comap_symm ..

@[simp] theorem pnorm_conjPrime (v : Place K) : pnorm (conjPrime g v) = pnorm v := by
  simp only [pnorm, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  exact (Nat.card_congr (Ideal.quotientEquiv _ _ (onIntegers g) (conjPrime_asIdeal g v)).toEquiv).symm

theorem valuation_conjPrime (v : Place K) (x : K) : (conjPrime g v).valuation K (g x) = v.valuation K x := by
  have le (e : 𝓞 K ≃+* 𝓞 K) (v w : Place K) (h : w.asIdeal = v.asIdeal.map e) r : w.intValuation (e r) ≤ v.intValuation r := by
    obtain rfl | n := eq_or_ne r 0; simp
    have k := v.intValuation_if_neg n
    rw [k, intValuation_le_pow_iff_mem, h, ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ ((v.intValuation_le_pow_iff_mem ..).1 k.le)
  have eq (r : 𝓞 K) : (conjPrime g v).valuation K (g r) = v.valuation K r := by
    refine (valuation_of_algebraMap _ (onIntegers g r)).trans (.trans ((le _ _ _ (conjPrime_asIdeal g v) r).antisymm ?_) (valuation_of_algebraMap ..).symm)
    simpa only [RingEquiv.symm_apply_apply] using le (onIntegers g).symm (conjPrime g v) v
      (by rw [conjPrime_asIdeal]; exact (Ideal.map_of_equiv _).symm) (onIntegers g r)
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) x
  simp only [map_div₀, eq]

theorem abs_conjPrime (v : Spot K) (x : K) : Spot.abs ((conjPrime g).optionCongr v) (g x) = v.abs x := by
  cases v with
  | none =>
    have le (g : K ≃ₐ[ℚ] K) x : house (g x) ≤ house x :=
      (pi_norm_le_iff_of_nonneg (house_nonneg x)).2 fun σ => norm_embedding_le_house x (σ.comp g.toRingHom)
    simp [Spot.abs, (le g x).antisymm (by simpa using le g.symm (g x))]
  | some v =>
    simp only [Equiv.optionCongr_apply, Option.map_some, Spot.abs, NumberField.HeightOneSpectrum.adicAbv_def, valuation_conjPrime]
    congr 3; exact congrArg _ (pnorm_conjPrime g v)

variable {g} in
theorem frequently_conjPrime_ne [PrimeFacts K] (ne : g ≠ 1) : ∃ᶠ v in cofinite, conjPrime g v ≠ v := by
  obtain ⟨a, n⟩ : ∃ a, onIntegers g a - a ≠ 0 := by
    contrapose! ne; ext x
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) x
    have e (a : 𝓞 K) : g a = a := congrArg Subtype.val (sub_eq_zero.1 (ne a))
    simp [e]
  have few : ∀ᶠ v : Place K in cofinite, onIntegers g a - a ∉ v.asIdeal := by
    simpa [eventually_cofinite] using Ideal.finite_factors (I := .span {onIntegers g a - a}) (by simpa using n)
  intro h
  obtain ⟨B, b⟩ := ((eventually_cofinite.1 (few.and h)).image fun v => (pnorm v : ℝ)).bddAbove
  obtain ⟨x, ⟨⟨v, p⟩, l, -⟩, big⟩ := ((PrimeFacts.exists_prime (K := K) 2 one_lt_two).and (eventually_ge_atTop B)).exists
  refine (big.trans_lt l).not_ge (b ⟨v, fun ⟨out, e⟩ => out ?_, rfl⟩)
  rw [pnorm, Ideal.absNorm_apply, Submodule.cardQuot_apply] at p
  have := Fact.mk p
  obtain ⟨k, h⟩ := mem_zmultiples_of_prime_card (g := (1 : 𝓞 K ⧸ v.asIdeal)) (g' := Ideal.Quotient.mk _ a) rfl one_ne_zero
  have m : a - k ∈ v.asIdeal := Ideal.Quotient.eq.1 (by simpa using h.symm)
  have := Ideal.mem_map_of_mem (onIntegers g) m
  rw [← conjPrime_asIdeal, not_not.1 e] at this
  simpa using sub_mem this m

theorem admissible_map {ι κ : ℕ → Type} {a : ∀ n, Matrix (ι n) (κ n) K} (h : Admissible a) : Admissible fun n => (a n).map g :=
  let ⟨D, h⟩ := h
  ⟨D.equivMapDomain (conjPrime g).optionCongr, (conjPrime g).optionCongr.surjective.forall.2 fun v n i j => by
    simpa only [Matrix.map_apply, abs_conjPrime, Finsupp.equivMapDomain_apply, Equiv.symm_apply_apply] using h v n i j⟩

def conjLarge : GaussianFoundations.Large K →+* GaussianFoundations.Large K where
  toFun a := ⟨_, admissible_map g a.2⟩
  map_one' := Subtype.ext (funext fun _ => g.toRingHom.mapMatrix.map_one)
  map_zero' := Subtype.ext (funext fun _ => g.toRingHom.mapMatrix.map_zero)
  map_mul' _ _ := Subtype.ext (funext fun _ => g.toRingHom.mapMatrix.map_mul ..)
  map_add' _ _ := Subtype.ext (funext fun _ => g.toRingHom.mapMatrix.map_add ..)

variable {L : Lin} [World L] {𝓜 : LargeMatrices K L}

variable (𝓜) in
def twist : LargeMatrices K L where
  div v := 𝓜.div ((conjPrime g).optionCongr v)
  div_nonneg _ := 𝓜.div_nonneg _
  divisorDegree_div _ := 𝓜.divisorDegree_div _
  div_inf n := 𝓜.div_inf ((Equiv.injective _).ne n)
  site := 𝓜.site
  act := 𝓜.act.comp (conjLarge g)
  graph a := 𝓜.graph (conjLarge g a)
  mem_graph _ := 𝓜.mem_graph _
  on_graph _ := 𝓜.on_graph _
  bdl_graph _ := 𝓜.bdl_graph _
  act_congr h := 𝓜.act_congr (h.mono fun _ => congrArg (Matrix.map · g))
  deg_graph {a D} h := by
    have := 𝓜.deg_graph (a := conjLarge g a) (D := D.equivMapDomain (conjPrime g).optionCongr) <|
      (conjPrime g).optionCongr.surjective.forall.2 fun v c l =>
        (h v c (by simpa only [Finsupp.equivMapDomain_apply, Equiv.symm_apply_apply] using l)).mono fun n h i j => (abs_conjPrime ..).trans_le (h i j)
    rwa [Finsupp.linearCombination_equivMapDomain] at this

theorem op_twist {ι κ : Type} [Fintype ι] (a : Big K κ ι) : op (twist g 𝓜) a = op 𝓜 fun n => (a n).map g := by
  have e k i : conjLarge g (block a k i) = block (fun n => (a n).map g) k i := by
    unfold block; split_ifs with h n n
    · rfl
    · exact (n (admissible_map g h)).elim
    · refine (h ?_).elim; convert! admissible_map g.symm n using 0; exact iff_of_eq (congrArg Admissible (by ext; simp))
    · exact map_zero _
  exact AddMonoidHom.ext fun x => funext fun k => Finset.sum_congr rfl fun i _ => congr(𝓜.act $(e k i) (x i))

def twistLine (X : Line 𝓜) : Line (twist g 𝓜) := ⟨X.pts, X.mark, X.off, X.neutral, X.mark_eq_top⟩
def twistTest (T : Test 𝓜) : Test (twist g 𝓜) := ⟨T.N, T.y, T.isTest, T.off, T.neutral, T.eq_top⟩

theorem twistTest_line (T : Test 𝓜) (x z) : (twistTest g T).line x z = twistLine g (T.line x z) := rfl

theorem value_twistLine (X : Line 𝓜) (m) : (twistLine g X).value m 0 = (conjLine g X).value m 0 := by
  have e b m D : op (twist g 𝓜) (Theta.taylor b m D) = op 𝓜 (Theta.taylor (g b) m D) := by rw [op_twist]; congr; ext; simp [Theta.taylor]
  have s D : (twistLine g X).sections m D = (conjLine g X).sections m D := by
    simp only [Line.sections, conjLine_pts, Finset.inf_map]
    exact Finset.inf_congr rfl fun b _ => by ext; simp [e, twistLine]
  have t D : (twistLine g X).step m 0 D = (conjLine g X).step m 0 D := by unfold Line.step; congr 1; ext; simp [e, s]
  funext i; simp only [Line.value, t]; simp [twistLine]

end GaussianFoundations.Motives.Fields.Faithful

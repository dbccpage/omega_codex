import Mathlib
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriHecke.RelationsAndIntertwiners
import Gln.Functoriality.SmallRank.PadicGroups.Iwahori.Decomposition
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
section

noncomputable section
namespace Classicality
namespace InvariantProductOneAdd

theorem prod_one_add {R G ι : Type} [CommRing R] [Group G] [MulSemiringAction G R] [Fintype ι] (w : R)
    (hw : ∀ g : G, g • w = w) (x : ι → R) (σ : G → ι ≃ ι) (hx : ∀ (g : G) z, g • x z = x (σ g z)) :
    ∃ Y : R, (∀ g : G, g • Y = Y) ∧ ∏ z, (1 + w * x z) = 1 + w * Y := by
  classical
  let pU : MvPolynomial (Option ι) ℤ := ∏ z, (1 + MvPolynomial.X none * MvPolynomial.X (some z))
  have hmem : pU - 1 ∈ Ideal.span {(MvPolynomial.X none : MvPolynomial (Option ι) ℤ)} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, map_prod]
    have h0 : Ideal.Quotient.mk (Ideal.span {(MvPolynomial.X none : MvPolynomial (Option ι) ℤ)})
        (MvPolynomial.X none) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
    simp [h0]
  obtain ⟨Q, hQ⟩ := Ideal.mem_span_singleton'.1 hmem
  let v : Option ι → R := fun o => Option.elim o w x
  refine ⟨MvPolynomial.eval₂ (Int.castRingHom R) v Q, fun g => ?_, ?_⟩
  · have hren : MvPolynomial.rename (Option.map (σ g)) Q = Q := by
      have h1 : MvPolynomial.rename (Option.map (σ g)) pU = pU := by
        simp only [pU, map_prod, map_add, map_one, map_mul, MvPolynomial.rename_X, Option.map_none, Option.map_some]
        exact Fintype.prod_equiv (σ g) _ _ (fun z => rfl)
      have h2 := congrArg (MvPolynomial.rename (Option.map (σ g))) hQ
      rw [map_sub, map_one, h1, map_mul, MvPolynomial.rename_X, Option.map_none, ← hQ] at h2
      exact mul_right_cancel₀ (MvPolynomial.X_ne_zero _) h2
    have hk := MvPolynomial.eval₂_comp_left (MulSemiringAction.toRingHom G R g) (Int.castRingHom R) v Q
    have hc : (MulSemiringAction.toRingHom G R g).comp (Int.castRingHom R) = Int.castRingHom R := RingHom.ext_int _ _
    have hv : (MulSemiringAction.toRingHom G R g) ∘ v = v ∘ Option.map (σ g) := by
      funext o
      cases o with
      | none => exact hw g
      | some z => exact hx g z
    show (MulSemiringAction.toRingHom G R g) _ = _
    rw [hk, hc, hv, ← MvPolynomial.eval₂_rename, hren]
  · have h3 := congrArg (MvPolynomial.eval₂ (Int.castRingHom R) v) hQ
    rw [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_one, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X] at h3
    have h4 : MvPolynomial.eval₂ (Int.castRingHom R) v pU = ∏ z, (1 + w * x z) := by
      simp [pU, MvPolynomial.eval₂_prod, v]
    rw [← h4]
    have h5 : v none = w := rfl
    rw [h5] at h3
    linear_combination -h3

theorem prod_zpow {R G ι : Type} [CommRing R] [Group G] [MulSemiringAction G R] [Fintype ι] (w : R)
    (hw : ∀ g : G, g • w = w) (x : ι → R) (σ : G → ι ≃ ι) (hx : ∀ (g : G) z, g • x z = x (σ g z))
    (v : ι → Rˣ) (hv : ∀ z, (v z : R) = 1 + w * x z) (e : ι → ℤ) (he : ∀ (g : G) z, e (σ g z) = e z) :
    ∃ Y : R, (∀ g : G, g • Y = Y) ∧ ((∏ z, v z ^ e z : Rˣ) : R) = 1 + w * Y := by
  classical
  have hvs : ∀ (g : G) z, g • (v z : R) = v (σ g z) := by
    intro g z
    rw [hv, hv, smul_add, smul_one, smul_mul', hw, hx]
  have hvi : ∀ (g : G) z, g • (((v z)⁻¹ : Rˣ) : R) = (((v (σ g z))⁻¹ : Rˣ) : R) := by
    intro g z
    have h1 : Units.map (MulSemiringAction.toRingHom G R g).toMonoidHom (v z) = v (σ g z) := Units.ext (hvs g z)
    have h2 := congrArg (fun u : Rˣ => ((u⁻¹ : Rˣ) : R)) h1
    simpa using h2
  let y : ι → R := fun z => if 0 ≤ e z then x z else -(x z * (((v z)⁻¹ : Rˣ) : R))
  let a : ι → Rˣ := fun z => if 0 ≤ e z then v z else (v z)⁻¹
  have ha : ∀ z, (a z : R) = 1 + w * y z := by
    intro z
    by_cases h : 0 ≤ e z
    · simp only [a, y, if_pos h, hv]
    · simp only [a, y, if_neg h]
      have h1 := Units.inv_mul (v z)
      rw [hv] at h1
      linear_combination h1
  have hpow : ∀ z, v z ^ e z = a z ^ (e z).natAbs := by
    intro z
    by_cases h : 0 ≤ e z
    · simp only [a, if_pos h]
      conv_lhs => rw [← Int.natAbs_of_nonneg h]
      exact zpow_natCast _ _
    · simp only [a, if_neg h]
      have h2 : e z = -((e z).natAbs : ℤ) := by omega
      conv_lhs => rw [h2]
      rw [zpow_neg, zpow_natCast, inv_pow]
  have hys : ∀ (g : G) z, g • y z = y (σ g z) := by
    intro g z
    simp only [y, he]
    split_ifs
    · exact hx g z
    · rw [smul_neg, smul_mul', hx, hvi]
  let x₂ : ι → R := fun z => y z * ∑ k ∈ Finset.range (e z).natAbs, (1 + w * y z) ^ k
  have hx₂ : ∀ (g : G) z, g • x₂ z = x₂ (σ g z) := by
    intro g z
    simp only [x₂, smul_mul', Finset.smul_sum, smul_pow', smul_add, smul_one, hw, hys, he]
  obtain ⟨Y, hY, hprod⟩ := prod_one_add w hw x₂ σ hx₂
  refine ⟨Y, hY, ?_⟩
  rw [← hprod, Units.coe_prod]
  refine Finset.prod_congr rfl fun z _ => ?_
  rw [hpow, Units.val_pow_eq_pow_val, ha]
  have h3 := geom_sum_mul (1 + w * y z) (e z).natAbs
  simp only [x₂]
  linear_combination (-1 : R) * h3

end InvariantProductOneAdd
end Classicality
end
end
section

noncomputable section
namespace Classicality
namespace UniformizerNormBound

theorem norm_prime_lt (l : ℕ) [Fact l.Prime] : ‖(l : PadicAlgCl l)‖ < 1 := by
  rw [← PadicAlgCl.valuation_coe, PadicAlgCl.valuation_p]
  have h1 : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  push_cast
  rw [div_lt_one (by linarith)]
  exact h1

theorem norm_unif_lt {O S : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CommRing S] (w : O)
    (hw : Irreducible w) (l : ℕ) [Fact l.Prime] (hl0 : (l : O) ≠ 0) (φ : O →+* S) (z' : S →+* PadicAlgCl l)
    (hI : ∀ s, ‖z' s‖ ≤ 1) : ‖z' (φ w)‖ < 1 := by
  obtain ⟨k, hk⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible
    (s := Ideal.span {(l : O)}) (by rw [Ne, Ideal.span_singleton_eq_bot]; exact hl0) hw
  have hm : w ^ k ∈ Ideal.span {(l : O)} := hk ▸ Ideal.mem_span_singleton_self _
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.1 hm
  have h1 : ‖z' (φ w)‖ ^ k ≤ ‖(l : PadicAlgCl l)‖ := by
    rw [← norm_pow, ← map_pow, ← map_pow, ← hu, map_mul, map_mul, map_natCast, map_natCast, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hI _)
  have h2 := lt_of_le_of_lt h1 (norm_prime_lt l)
  rcases Nat.eq_zero_or_pos k with h0 | h0
  · subst h0
    simp at h2
  · exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) h0.ne').1 h2

end UniformizerNormBound
end Classicality
end
end
section

open NumberField
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace LocalDataIwahori
variable {F : Type} [Field F] [NumberField F] (v : Pl F)

def localIntegerSubring : Subring (Fv F v) where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' {a b} ha hb := by
    show ‖a * b‖ ≤ 1
    rw [norm_mul]
    exact mul_le_one₀ ha (norm_nonneg _) hb
  one_mem' := by simp
  add_mem' {a b} ha hb := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha

theorem mem_localIntegerSubring {x : Fv F v} : x ∈ localIntegerSubring v ↔ ‖x‖ ≤ 1 := Iff.rfl

variable {v}
theorem lt_one_iff {x : Fv F v} : ‖x‖ < 1 ↔ ‖x‖ ≤ (SymplecticTransfer.qv v)⁻¹ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp only [norm_zero, zero_lt_one, true_iff]; exact inv_nonneg.2 (SymplecticTransfer.residueCard_pos₃ v).le
  obtain ⟨k, hk⟩ := SymplecticTransfer.exists_norm_zpow hx
  have q1 := SymplecticTransfer.one_lt_residueCard₇ v
  rw [hk, ← zpow_neg_one, zpow_lt_one_iff_right₀ q1, zpow_le_zpow_iff_right₀ q1]
  omega

theorem norm_unif_inv : ‖((SymplecticTransfer.unif v)⁻¹ : (Fv F v)ˣ).val‖ = SymplecticTransfer.qv v := by
  rw [Units.val_inv_eq_inv_val, norm_inv, SymplecticTransfer.norm_unif, inv_inv]

theorem mem_div {x : Fv F v} : x * ((SymplecticTransfer.unif v)⁻¹ : (Fv F v)ˣ).val ∈ localIntegerSubring v ↔ ‖x‖ < 1 := by
  rw [mem_localIntegerSubring, norm_mul, norm_unif_inv, lt_one_iff, ← le_div_iff₀ (SymplecticTransfer.residueCard_pos₃ v), one_div]

variable (v)
def ld : EichlerShimuraIwahori.IwahoriHeckeStatements.DiscretelyValuedFieldData (Fv F v) where
  O := localIntegerSubring v
  ϖ := SymplecticTransfer.unif v
  q := Ideal.absNorm v.asIdeal
  rep := Classical.choose (SymplecticTransfer.exists_reps v)
  ϖ_mem := by rw [mem_localIntegerSubring, SymplecticTransfer.norm_unif]; exact inv_le_one_of_one_le₀ (SymplecticTransfer.one_lt_residueCard₇ v).le
  ϖ_inv := by rw [mem_localIntegerSubring, norm_unif_inv, not_le]; exact SymplecticTransfer.one_lt_residueCard₇ v
  val x hx := by
    obtain ⟨k, u, hu, e⟩ := SymplecticTransfer.exists_unif_zpow (Units.mk0 x hx)
    refine ⟨k, u, by rw [mem_localIntegerSubring, hu], by rw [mem_localIntegerSubring, Units.val_inv_eq_inv_val, norm_inv, hu, inv_one], ?_⟩
    have := congrArg Units.val e
    simpa using this
  rep_sub r hr := (Classical.choose_spec (SymplecticTransfer.exists_reps v)).2.1 r hr
  rep_card := by
    have := (Classical.choose_spec (SymplecticTransfer.exists_reps v)).1
    have e2 : ((Classical.choose (SymplecticTransfer.exists_reps v)).card : ℝ) = ((Ideal.absNorm v.asIdeal : ℕ) : ℝ) := this
    exact_mod_cast e2
  rep_uniq x hx := by
    obtain ⟨-, -, hu, hex⟩ := Classical.choose_spec (SymplecticTransfer.exists_reps v)
    obtain ⟨r, hr, hxr⟩ := hex x hx
    refine ⟨r, ⟨hr, mem_div.2 hxr⟩, fun r' ⟨hr', h'⟩ => ?_⟩
    refine hu r' hr' r hr ?_
    have := SymplecticTransfer.norm_add_lt_of_lt_local (mem_div.1 h') (norm_sub_rev x r ▸ hxr)
    rw [sub_add_sub_cancel'] at this
    rwa [norm_sub_rev] at this

theorem kmax_eq_integralGL (N : ℕ) : EichlerShimuraIwahori.IwahoriHeckeStatements.integralGL₂ (ld v) N = SymplecticTransfer.IntegralGLSubgroup v (Fin N) := by
  ext g
  rw [SymplecticTransfer.mem_integralGLSubgroup]
  rfl

theorem lowP_iff_norm_lt_one {N : ℕ} {g : Matrix (Fin N) (Fin N) (Fv F v)} :
    EichlerShimuraIwahori.IwahoriHeckeStatements.hasLowerEntriesInMaximalIdeal (ld v) N g ↔ ∀ a b, b < a → ‖g a b‖ < 1 :=
  forall₂_congr fun a b => imp_congr_right fun _ => mem_div

theorem iwahoriSubgroup_eq (N : ℕ) : EichlerShimuraIwahori.IwahoriHeckeStatements.iwahoriSubgroup (ld v) N = AutomorphicRepresentationsGL.Iw v N := by
  ext g
  constructor
  · rintro ⟨hk, hl, -⟩
    exact SimpleTraceFormula.Iw.mem_I.2 ⟨(kmax_eq_integralGL v N) ▸ hk, (lowP_iff_norm_lt_one v).1 hl⟩
  · intro h
    have h1 := SimpleTraceFormula.Iw.mem_I.1 h
    have h2 := SimpleTraceFormula.Iw.mem_I.1 ((AutomorphicRepresentationsGL.Iw v N).inv_mem h)
    exact ⟨(kmax_eq_integralGL v N).symm ▸ h1.1, (lowP_iff_norm_lt_one v).2 h1.2, (lowP_iff_norm_lt_one v).2 h2.2⟩

theorem q_eq : (((ld v).q : ℕ) : ℚ) = (Ideal.absNorm v.asIdeal : ℚ) := rfl

end LocalDataIwahori
end Classicality
end
end

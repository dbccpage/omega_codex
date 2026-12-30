import Mathlib.Algebra.BigOperators.Finprod
import Gln.Reciprocity.RegularWeight.Adeles.UnitaryGroup.Rank
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.Defs
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.ShimuraDatum
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.ModelsOverTrait
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.GenericFibre
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open scoped Classical
noncomputable section
namespace IwahoriModel
namespace DoubleCosetHeckeSum
variable {G : Type} [Group G] (H : Subgroup G) {α : Type} [AddCommMonoid α]
def jSub (g : G) : Subgroup G := H ⊓ H.map (MulAut.conj g).toMonoidHom
def memDoubleCoset (g x : G) : Prop := ∃ a ∈ H, ∃ a' ∈ H, x = a * g * a'

theorem mem_jSub {g a : G} : a ∈ jSub H g ↔ a ∈ H ∧ g⁻¹ * a * g ∈ H := by
  unfold jSub
  rw [Subgroup.mem_inf, Subgroup.mem_map]
  refine and_congr Iff.rfl ⟨?_, fun h => ⟨g⁻¹ * a * g, h, ?_⟩⟩
  · rintro ⟨x, hx, rfl⟩
    simpa [MulAut.conj_apply, mul_assoc] using hx
  · simp [MulAut.conj_apply, mul_assoc]

def doubleCosetQuotientMap (g : G) : H ⧸ (jSub H g).subgroupOf H → G ⧸ H :=
  Quotient.map' (fun a : H => (a : G) * g) (by
    intro a b hab
    rw [QuotientGroup.leftRel_apply] at hab ⊢
    have h2 := ((mem_jSub H).1 (Subgroup.mem_subgroupOf.1 hab)).2
    simpa [mul_assoc] using h2)

theorem doubleCosetQuotientMap_mk (g : G) (a : H) : doubleCosetQuotientMap H g (QuotientGroup.mk a) = QuotientGroup.mk ((a : G) * g) := rfl

theorem doubleCosetQuotientMap_inj (g : G) : Function.Injective (doubleCosetQuotientMap H g) := by
  intro x y hxy
  induction x using QuotientGroup.induction_on with | H a => ?_
  induction y using QuotientGroup.induction_on with | H b => ?_
  rw [doubleCosetQuotientMap_mk, doubleCosetQuotientMap_mk, QuotientGroup.eq] at hxy
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf, mem_jSub]
  refine ⟨H.mul_mem (H.inv_mem a.2) b.2, ?_⟩
  simpa [mul_assoc] using hxy

theorem doubleCosetQuotientMap_range (g : G) (δ : G ⧸ H) : δ ∈ Set.range (doubleCosetQuotientMap H g) ↔ memDoubleCoset H g δ.out := by
  constructor
  · rintro ⟨x, rfl⟩
    induction x using QuotientGroup.induction_on with | H a => ?_
    rw [doubleCosetQuotientMap_mk]
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul H ((a : G) * g)
    exact ⟨a, a.2, h, h.2, hh⟩
  · rintro ⟨a, ha, a', ha', he⟩
    refine ⟨QuotientGroup.mk ⟨a, ha⟩, ?_⟩
    rw [doubleCosetQuotientMap_mk, ← QuotientGroup.out_eq' δ, he, QuotientGroup.eq]
    simpa [mul_assoc] using H.inv_mem ha'

theorem finsum_doubleCoset_eq_finsum_quotient (g : G) (F : G → α) (hF : ∀ x, ∀ h ∈ H, F (x * h) = F x) :
    ∑ᶠ δ : G ⧸ H, (if memDoubleCoset H g δ.out then F δ.out else 0) =
      ∑ᶠ a : H ⧸ (jSub H g).subgroupOf H, F ((Quotient.out a : H) * g) := by
  have e1 : (fun δ : G ⧸ H => if memDoubleCoset H g δ.out then F δ.out else 0) =
      fun δ => ∑ᶠ (_ : δ ∈ Set.range (doubleCosetQuotientMap H g)), F δ.out := by
    funext δ
    rw [finsum_eq_if, doubleCosetQuotientMap_range]
  rw [e1, finsum_mem_range (doubleCosetQuotientMap_inj H g)]
  refine finsum_congr fun a => ?_
  have : doubleCosetQuotientMap H g a = QuotientGroup.mk (((Quotient.out a : H) : G) * g) := by
    conv_lhs => rw [← QuotientGroup.out_eq' a]
    rfl
  rw [this]
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul H (((Quotient.out a : H) : G) * g)
  rw [hh, hF _ _ h.2]


end DoubleCosetHeckeSum
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace IwahoriModel
namespace DoubleCosetHeckeSum
open UnitarySimilitudeShimura IwahoriLevelModel₂
section iw
variable {E : Fld} [NumberField E] {w : Pl E} {N : ℕ}

theorem lt_one_mul {x y : WithZero (Multiplicative ℤ)} (hx : x < 1) (hy : y ≤ 1) : x * y < 1 :=
  lt_of_le_of_lt (mul_le_of_le_one_right' hy) hx

theorem integralMatrix_mul₃ {A B : Matrix (Fin N) (Fin N) (Ew E w)} (hA : IsIntegralLocalMatrix₂ A) (hB : IsIntegralLocalMatrix₂ B) : IsIntegralLocalMatrix₂ (A * B) := by
  intro i j
  rw [Matrix.mul_apply]
  refine Valuation.map_sum_le _ fun l _ => ?_
  rw [map_mul]
  exact mul_le_one' (hA i l) (hB l j)

theorem mul_mem_iwahoriSet {A B : GL (Fin N) (Ew E w)} (hA : A ∈ EichlerShimuraIwahori.V.IwahoriSet w N) (hB : B ∈ EichlerShimuraIwahori.V.IwahoriSet w N) :
    A * B ∈ EichlerShimuraIwahori.V.IwahoriSet w N := by
  refine ⟨⟨?_, ?_⟩, fun i j hji => ?_⟩
  · rw [Units.val_mul]; exact integralMatrix_mul₃ hA.1.1 hB.1.1
  · rw [_root_.mul_inv_rev, Units.val_mul]; exact integralMatrix_mul₃ hB.1.2 hA.1.2
  · rw [Units.val_mul, Matrix.mul_apply]
    refine Valuation.map_sum_lt _ one_ne_zero fun l _ => ?_
    rw [map_mul]
    by_cases hl : l < i
    · exact lt_one_mul (hA.2 i l hl) (hB.1.1 l j)
    · rw [mul_comm]
      exact lt_one_mul (hB.2 l j (lt_of_lt_of_le hji (not_lt.1 hl))) (hA.1.1 i l)

theorem mul_mul_mem_iwahoriDoubleCoset {j : ℕ} {A g A' : GL (Fin N) (Ew E w)} (hA : A ∈ EichlerShimuraIwahori.V.IwahoriSet w N) (hg : g ∈ EichlerShimuraIwahori.V.IwahoriDoubleCoset₂ w N j)
    (hA' : A' ∈ EichlerShimuraIwahori.V.IwahoriSet w N) : A * g * A' ∈ EichlerShimuraIwahori.V.IwahoriDoubleCoset₂ w N j := by
  obtain ⟨a, ha, b, hb, ϖ, hϖ, e⟩ := hg
  refine ⟨A * a, mul_mem_iwahoriSet hA ha, b * A', mul_mem_iwahoriSet hb hA', ϖ, hϖ, ?_⟩
  simp only [Units.val_mul, e, Matrix.mul_assoc]
end iw

variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I} {K KI : Subgroup (UnitarySimilitudeGroupType B C)}
  {w : Pl k} {ψ : Spl B N w}

theorem heckeFunction_eq_zero_or_one (c : UnitarySimilitudeGroupType B C) (j : ℕ) (bb : Bool) (δ : UnitarySimilitudeGroupType B C) :
    EichlerShimuraIwahori.V.IwahoriHeckeFunction KI ψ c j bb δ = if EichlerShimuraIwahori.V.IwahoriHeckeFunction KI ψ c j bb δ ≠ 0 then 1 else 0 := by
  unfold EichlerShimuraIwahori.V.IwahoriHeckeFunction upW
  split_ifs with h1 h2 h2 <;> simp_all [Set.indicator_apply]

theorem localComponentGL_mem_iwahoriSet (hG : GoodAt E₀ K ψ) (hI : IsIwahoriSubgroup K KI ψ) {a : UnitarySimilitudeGroupType B C} (ha : a ∈ KI) : cwG ψ a ∈ EichlerShimuraIwahori.V.IwahoriSet w N := by
  have h1 := (hI a).1 ha
  have h2 := (hI a⁻¹).1 (KI.inv_mem ha)
  refine ⟨⟨hG.1 a h1.1, ?_⟩, h1.2⟩
  rw [← map_inv]
  exact hG.1 a⁻¹ h2.1

theorem heckeFunction_mul_mul_ne_zero {c : UnitarySimilitudeGroupType B C} (hs : IwahoriLevelModel₂.IsStandardIwahoriCentralSetup E₀ T K KI ψ c) (j : ℕ) (bb : Bool) {a a' x : UnitarySimilitudeGroupType B C} (ha : a ∈ KI)
    (ha' : a' ∈ KI) (hx : EichlerShimuraIwahori.V.IwahoriHeckeFunction KI ψ c j bb x ≠ 0) : EichlerShimuraIwahori.V.IwahoriHeckeFunction KI ψ c j bb (a * x * a') ≠ 0 := by
  obtain ⟨⟨-, hG, hI, -, -⟩, hc⟩ := hs
  have hca : Commute c a' := by
    obtain ⟨zz, hzz, -⟩ := hc
    have key : ∀ x, (c.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val * x = x * (c.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val := by
      rw [hzz]
      intro x
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp [Algebra.TensorProduct.tmul_mul_tmul, mul_comm]
      | add x y hx hy => rw [mul_add, add_mul, hx, hy]
    exact Subtype.ext (Units.ext (key (a'.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val))
  have hz : Commute (c ^ (if bb then 1 else 0))⁻¹ a' := (hca.pow_left _).inv_left
  unfold EichlerShimuraIwahori.V.IwahoriHeckeFunction upW at hx ⊢
  generalize (c ^ (if bb then 1 else 0))⁻¹ = z at hz hx ⊢
  have e : a * x * a' * z = a * (x * z) * a' := by
    rw [mul_assoc (a * x) a', ← hz.eq, ← mul_assoc, mul_assoc a x]
  rw [e]
  by_cases h1 : ∃ t, AtW w t ∧ t⁻¹ * (x * z) ∈ KI
  swap
  · rw [if_neg h1] at hx; exact absurd rfl hx
  rw [if_pos h1] at hx
  obtain ⟨t, ht, htK⟩ := h1
  rw [if_pos ⟨a * t * a⁻¹, by simpa using UnitaryShimuraModels.Tw.atPlace_conj₂ a⁻¹ t ht, by
    have : (a * t * a⁻¹)⁻¹ * (a * (x * z) * a') = a * (t⁻¹ * (x * z)) * a' := by group
    rw [this]
    exact KI.mul_mem (KI.mul_mem ha htK) ha'⟩]
  have hm := Set.mem_of_indicator_ne_zero hx
  rw [map_mul, map_mul, Set.indicator_of_mem (mul_mul_mem_iwahoriDoubleCoset (localComponentGL_mem_iwahoriSet hG hI ha) hm (localComponentGL_mem_iwahoriSet hG hI ha'))]
  exact one_ne_zero

end DoubleCosetHeckeSum
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace IwahoriModel
namespace DoubleCosetHeckeSum
open UnitarySimilitudeShimura IwahoriLevelModel₂
section iw
variable {E : Fld} [NumberField E] {w : Pl E} {N : ℕ}

theorem exists_unif' (w : Pl E) : ∃ ϖ : Ew E w, Valued.v ϖ = WithZero.exp (-1 : ℤ) := by
  obtain ⟨p, hp⟩ := w.valuation_exists_uniformizer E
  exact ⟨(p : Ew E w), by rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation', hp]⟩

def diagGL (d : Fin N → Ew E w) (hd : ∀ i, d i ≠ 0) : GL (Fin N) (Ew E w) :=
  ⟨Matrix.diagonal d, Matrix.diagonal fun i => (d i)⁻¹, by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; funext i; exact mul_inv_cancel₀ (hd i), by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; funext i; exact inv_mul_cancel₀ (hd i)⟩

theorem integralMatrix_diagonal₄ {d : Fin N → Ew E w} (hd : ∀ i, Valued.v (d i) ≤ 1) : IsIntegralLocalMatrix₂ (Matrix.diagonal d) := by
  intro i j
  by_cases h : i = j
  · subst h; rw [Matrix.diagonal_apply_eq]; exact hd i
  · rw [Matrix.diagonal_apply_ne _ h, map_zero]; exact zero_le'

theorem diagGL_mem_iwahoriSet (d : Fin N → Ew E w) (hd : ∀ i, d i ≠ 0) (h1 : ∀ i, Valued.v (d i) = 1) :
    diagGL d hd ∈ EichlerShimuraIwahori.V.IwahoriSet w N := by
  refine ⟨⟨integralMatrix_diagonal₄ fun i => (h1 i).le, integralMatrix_diagonal₄ fun i => by rw [map_inv₀, h1 i, inv_one]⟩, fun i j hji => ?_⟩
  show Valued.v (Matrix.diagonal d i j) < 1
  rw [Matrix.diagonal_apply_ne _ (ne_of_gt hji), map_zero]
  exact zero_lt_one

theorem one_mem_iwahoriSet₂ : (1 : GL (Fin N) (Ew E w)) ∈ EichlerShimuraIwahori.V.IwahoriSet w N := by
  have := diagGL_mem_iwahoriSet (w := w) (fun _ : Fin N => (1 : Ew E w)) (fun _ => one_ne_zero) (fun _ => map_one _)
  convert this using 1
  ext i j
  simp [diagGL, Matrix.one_apply]

theorem exists_eq_mul_diagGL_mul_of_mem_doubleCoset {j : ℕ} {ϖ : Ew E w} (hϖ : Valued.v ϖ = WithZero.exp (-1 : ℤ)) (hd : ∀ i : Fin N,
    (if i.val < j then 1 else ϖ⁻¹) ≠ 0) {g : GL (Fin N) (Ew E w)} (hg : g ∈ EichlerShimuraIwahori.V.IwahoriDoubleCoset₂ w N j) :
    ∃ u ∈ EichlerShimuraIwahori.V.IwahoriSet w N, ∃ u' ∈ EichlerShimuraIwahori.V.IwahoriSet w N, g = u * diagGL _ hd * u' := by
  obtain ⟨a, ha, b, hb, ϖ', hϖ', e⟩ := hg
  have h0 : ∀ {x : Ew E w}, Valued.v x = WithZero.exp (-1 : ℤ) → x ≠ 0 := fun {x} hx h => by
    rw [h, map_zero] at hx; exact WithZero.exp_ne_zero hx.symm
  have hq : Valued.v (ϖ * ϖ'⁻¹) = 1 := by rw [map_mul, map_inv₀, hϖ, hϖ', mul_inv_cancel₀ (WithZero.exp_ne_zero)]
  have he : ∀ i : Fin N, (if i.val < j then (1 : Ew E w) else ϖ * ϖ'⁻¹) ≠ 0 := fun i => by
    split_ifs
    · exact one_ne_zero
    · exact mul_ne_zero (h0 hϖ) (inv_ne_zero (h0 hϖ'))
  refine ⟨a, ha, diagGL _ he * b, mul_mem_iwahoriSet (diagGL_mem_iwahoriSet _ he fun i => by split_ifs; exact map_one _; exact hq) hb, ?_⟩
  ext1
  simp only [e, Units.val_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (diagGL _ hd).val]
  congr 2
  show _ = Matrix.diagonal _ * Matrix.diagonal _
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  split_ifs
  · exact (mul_one 1).symm
  · rw [← mul_assoc, inv_mul_cancel₀ (h0 hϖ), one_mul]
end iw

variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I} {K KI : Subgroup (UnitarySimilitudeGroupType B C)}
  {w : Pl k} {ψ : Spl B N w}

theorem commute_of_isCentralScalar₂ {a : ℚ} {c : UnitarySimilitudeGroupType B C} (hc : IsOppositeCentral E₀ w a c) (h : UnitarySimilitudeGroupType B C) : Commute c h := by
  obtain ⟨zz, hzz, -⟩ := hc
  have key : ∀ x, (c.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val * x = x * (c.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val := by
    rw [hzz]
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [Algebra.TensorProduct.tmul_mul_tmul, mul_comm]
    | add x y hx hy => rw [mul_add, add_mul, hx, hy]
  exact Subtype.ext (Units.ext (key (h.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val))

theorem concentratedAt_mul {a b : UnitarySimilitudeGroupType B C} (ha : AtW w a) (hb : AtW w b) : AtW w (a * b) := by
  obtain ⟨g, hg, e⟩ := ha
  obtain ⟨g', hg', e'⟩ := hb
  exact ⟨g * g', mul_mem hg hg', by simp [e, e']⟩

theorem concentratedAt_inv {a : UnitarySimilitudeGroupType B C} (ha : AtW w a) : AtW w a⁻¹ := by
  obtain ⟨g, hg, e⟩ := ha
  exact ⟨g⁻¹, inv_mem hg, by simp [e]⟩

theorem exists_concentratedAt_mem_iwahori_lift (hG : GoodAt E₀ K ψ) (hI : IsIwahoriSubgroup K KI ψ) (hCw : LocalComponentSurjective C ψ) {u : GL (Fin N) (Ew k w)}
    (hu : u ∈ EichlerShimuraIwahori.V.IwahoriSet w N) : ∃ t, AtW w t ∧ t ∈ KI ∧ cwG ψ t = u := by
  obtain ⟨t, ht, e⟩ := hCw u
  have e' : cwG ψ t = u := Units.ext e
  have hinv : cw ψ t⁻¹ = (u⁻¹).val := by
    show (cwG ψ t⁻¹).val = _
    rw [map_inv, e']
  refine ⟨t, ht, (hI t).2 ⟨hG.2.1 t ht (by rw [e]; exact hu.1.1) (by rw [hinv]; exact hu.1.2),
    fun i j h => by rw [e]; exact hu.2 i j h⟩, e'⟩

theorem exists_uf_ne_zero_iff_memDoubleCoset {c : UnitarySimilitudeGroupType B C} (hs : IwahoriLevelModel₂.IsStandardIwahoriCentralSetup E₀ T K KI ψ c) (j : ℕ) (bb : Bool) :
    ∃ g : UnitarySimilitudeGroupType B C, ∀ δ, EichlerShimuraIwahori.V.IwahoriHeckeFunction KI ψ c j bb δ ≠ 0 ↔ memDoubleCoset KI g δ := by
  obtain ⟨⟨-, hG, hI, -, hCw⟩, hc⟩ := id hs
  obtain ⟨ϖ, hϖ⟩ := exists_unif' w
  have hd : ∀ i : Fin N, (if i.val < j then (1 : Ew k w) else ϖ⁻¹) ≠ 0 := fun i => by
    split_ifs
    · exact one_ne_zero
    · exact inv_ne_zero fun h => by rw [h, map_zero] at hϖ; exact WithZero.exp_ne_zero hϖ.symm
  obtain ⟨l, hl, hlY⟩ := hCw (diagGL _ hd)
  have hcl : cwG ψ l = diagGL _ hd := Units.ext hlY
  have hPc : ∀ x, Commute (c ^ (if bb then 1 else 0)) x := fun x => (commute_of_isCentralScalar₂ hc x).pow_left _
  refine ⟨l * c ^ (if bb then 1 else 0), fun δ => ⟨fun hδ => ?_, fun hδ => ?_⟩⟩
  · unfold EichlerShimuraIwahori.V.IwahoriHeckeFunction upW at hδ
    generalize c ^ (if bb then 1 else 0) = P at hδ hPc ⊢
    by_cases h1 : ∃ t, AtW w t ∧ t⁻¹ * (δ * P⁻¹) ∈ KI
    swap
    · rw [if_neg h1] at hδ; exact absurd rfl hδ
    rw [if_pos h1] at hδ
    obtain ⟨t, ht, hk⟩ := h1
    obtain ⟨u, hu, u', hu', e⟩ := exists_eq_mul_diagGL_mul_of_mem_doubleCoset hϖ hd (Set.mem_of_indicator_ne_zero hδ)
    generalize hkk : t⁻¹ * (δ * P⁻¹) = kk at hk
    have hu'' : u' * cwG ψ kk⁻¹ ∈ EichlerShimuraIwahori.V.IwahoriSet w N := mul_mem_iwahoriSet hu' (localComponentGL_mem_iwahoriSet hG hI (KI.inv_mem hk))
    obtain ⟨t1, ht1, hk1, e1⟩ := exists_concentratedAt_mem_iwahori_lift hG hI hCw hu
    obtain ⟨t2, ht2, hk2, e2⟩ := exists_concentratedAt_mem_iwahori_lift hG hI hCw hu''
    have hAm : AtW w ((t1 * l * t2)⁻¹ * t) := concentratedAt_mul (concentratedAt_inv (concentratedAt_mul (concentratedAt_mul ht1 hl) ht2)) ht
    have hct : cwG ψ t = u * diagGL _ hd * (u' * cwG ψ kk⁻¹) := by
      have h3 : t = (δ * P⁻¹) * kk⁻¹ := by rw [← hkk]; group
      rw [h3, map_mul, e, mul_assoc]
    have hcm : cwG ψ ((t1 * l * t2)⁻¹ * t) = 1 := by
      rw [map_mul, map_inv, map_mul, map_mul, e1, e2, hcl, hct]; group
    have hcwm : cw ψ ((t1 * l * t2)⁻¹ * t) = (1 : GL (Fin N) (Ew k w)).val := congrArg Units.val hcm
    have hcwm' : cw ψ ((t1 * l * t2)⁻¹ * t)⁻¹ = ((1 : GL (Fin N) (Ew k w))⁻¹).val := by
      have := congrArg (fun x => (x⁻¹ : GL (Fin N) (Ew k w)).val) hcm
      rw [← map_inv] at this
      exact this
    have hmK : (t1 * l * t2)⁻¹ * t ∈ KI := (hI _).2 ⟨hG.2.1 _ hAm (by rw [hcwm]; exact one_mem_iwahoriSet₂.1.1)
      (by rw [hcwm']; exact one_mem_iwahoriSet₂.1.2), fun i j h => by rw [hcwm]; exact one_mem_iwahoriSet₂.2 i j h⟩
    refine ⟨t1, hk1, t2 * ((t1 * l * t2)⁻¹ * t) * kk, KI.mul_mem (KI.mul_mem hk2 hmK) hk, ?_⟩
    have key : δ * P⁻¹ = t1 * l * (t2 * ((t1 * l * t2)⁻¹ * t) * kk) := by rw [← hkk]; group
    have hX : ∀ X, t1 * (l * P) * X = t1 * l * X * P := fun X => by
      rw [← mul_assoc, mul_assoc (t1 * l) P X, (hPc X).eq, ← mul_assoc]
    rw [hX, ← key]
    group
  · obtain ⟨a, ha, a', ha', rfl⟩ := hδ
    refine heckeFunction_mul_mul_ne_zero hs j bb ha ha' ?_
    unfold EichlerShimuraIwahori.V.IwahoriHeckeFunction upW
    rw [mul_inv_cancel_right, if_pos ⟨l, hl, by rw [inv_mul_cancel]; exact KI.one_mem⟩,
      Set.indicator_of_mem (by rw [hcl]; exact ⟨1, one_mem_iwahoriSet₂, 1, one_mem_iwahoriSet₂, ϖ, hϖ, by simp [diagGL]⟩)]
    exact one_ne_zero

end DoubleCosetHeckeSum
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace IwahoriModel
namespace DoubleCosetHeckeSum
open UnitarySimilitudeShimura IwahoriLevelModel₂
attribute [local instance] EtaleCohomologyTheory.algebra_localization_algClosure
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I} {K : Subgroup (UnitarySimilitudeGroupType B C)}
  {w : Pl k} {ψ : Spl B N w} {M : Model T E₀ K ψ}
variable [∀ v : Over k w, EtaleCohomologyTheory.Trait (ClosureValuationRing v.P) Qb]
variable {Z : ITower M} {KI : Subgroup (UnitarySimilitudeGroupType B C)} {v : Over k w} (b : IwahoriBase Z KI v)

def baseChangeModelIso : b.X.M ≅ UnitarySimilitudeShimura.bc (Z.f KI) v.toO := b.e_isPullback.isoPullback

theorem sqGen : IsPullback (EtaleCohomologyTheory.Van.gη v (Z.f KI) ≫ (baseChangeModelIso b).inv) (EtaleCohomologyTheory.Van.fg (Z.f KI)) b.X.f
    (EtaleCohomologyTheory.specMapOfRingHom₂ (algebraMap (ClosureValuationRing v.P) Qb)) :=
  IsPullback.of_iso (EtaleCohomologyTheory.Van.sqη' v (Z.f KI)) (Iso.refl _) (baseChangeModelIso b).symm (Iso.refl _) (Iso.refl _)
    (by simp) (by simp) (by rw [Iso.symm_hom, baseChangeModelIso, IsPullback.isoPullback_inv_snd, Iso.refl_hom, Category.comp_id]; rfl)
    (by simp)

def isoG : UnitarySimilitudeShimura.bc (Z.f KI) (LocalizedIntegers.toQ w) ≅ b.X.G := IsPullback.isoIsPullback _ _ (sqGen b) b.X.sq

theorem genMap_fst {J : Subgroup (UnitarySimilitudeGroupType B C)} :
    TraitModelGenericFibre.genMap Z (KI := J) ≫ pullback.fst _ _ = pullback.fst _ _ := pullback.lift_fst _ _ _
theorem genMap_snd {J : Subgroup (UnitarySimilitudeGroupType B C)} :
    TraitModelGenericFibre.genMap Z (KI := J) ≫ pullback.snd _ _ = pullback.snd _ _ ≫ UnitarySimilitudeShimura.spectrumMap₂ (algebraMap k Qb) :=
  pullback.lift_snd _ _ _

theorem genSq {J : Subgroup (UnitarySimilitudeGroupType B C)} (τ : Z.Z J ⟶ Z.Z KI) (h : τ ≫ Z.f KI = Z.f J) :
    IsPullback (TraitModelGenericFibre.genMap Z (KI := J)) (UnitarySimilitudeShimura.bcMap (LocalizedIntegers.toQ w) τ h) (UnitarySimilitudeShimura.bcMap (LocalizedIntegers.toK w) τ h)
      (TraitModelGenericFibre.genMap Z (KI := KI)) := by
  refine IsPullback.of_bot ?_ ?_ (TraitModelGenericFibre.genMap_sq Z)
  · rw [EtaleCohomologyTheory.Van.bcMap_snd, EtaleCohomologyTheory.Van.bcMap_snd]; exact TraitModelGenericFibre.genMap_sq Z
  · apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, EtaleCohomologyTheory.Van.bcMap_fst, genMap_fst, ← Category.assoc, genMap_fst,
        EtaleCohomologyTheory.Van.bcMap_fst]
    · rw [Category.assoc, Category.assoc, EtaleCohomologyTheory.Van.bcMap_snd, genMap_snd, genMap_snd, ← Category.assoc,
        EtaleCohomologyTheory.Van.bcMap_snd]

section
variable {J : Subgroup (UnitarySimilitudeGroupType B C)} (hJ : IsOpenCompactConjugateInto K J) (hKI : IsOpenCompactConjugateInto K KI) (g : UnitarySimilitudeGroupType B C) (hc : ∀ a ∈ J, g⁻¹ * a * g ∈ KI)

def translationMapIntegral : UnitarySimilitudeShimura.bc (Z.f J) v.toO ⟶ b.X.M :=
  UnitarySimilitudeShimura.bcMap v.toO (Z.τ g J KI hJ hKI hc) (Z.τ_over g J KI hJ hKI hc) ≫ (baseChangeModelIso b).inv

def translationMapGeneric : UnitarySimilitudeShimura.bc (Z.f J) (LocalizedIntegers.toQ w) ⟶ b.X.G :=
  UnitarySimilitudeShimura.bcMap (LocalizedIntegers.toQ w) (Z.τ g J KI hJ hKI hc) (Z.τ_over g J KI hJ hKI hc) ≫ (isoG b).hom

theorem translationMapIntegral_f : translationMapIntegral b hJ hKI g hc ≫ b.X.f = EtaleCohomologyTheory.Van.integralModelStructureMap v (Z.f J) := by
  rw [translationMapIntegral, Category.assoc, baseChangeModelIso, IsPullback.isoPullback_inv_snd, EtaleCohomologyTheory.Van.bcMap_snd]; rfl

theorem translationMapGeneric_w : translationMapGeneric b hJ hKI g hc ≫ b.X.g = EtaleCohomologyTheory.Van.gη v (Z.f J) ≫ translationMapIntegral b hJ hKI g hc := by
  rw [translationMapGeneric, translationMapIntegral, Category.assoc, isoG, IsPullback.isoIsPullback_hom_fst, ← Category.assoc,
    ← (EtaleCohomologyTheory.Van.gη_sq v _ _).w, Category.assoc]

theorem translationMapIntegral_fin : IsFinite (translationMapIntegral b hJ hKI g hc) := by
  have := Z.τ_fin g J KI hJ hKI hc
  have := EtaleCohomologyTheory.Van.bcMap_fin v.toO (Z.τ g J KI hJ hKI hc) (Z.τ_over g J KI hJ hKI hc)
  unfold translationMapIntegral; infer_instance

theorem translationMapGeneric_fin : IsFinite (translationMapGeneric b hJ hKI g hc) := by
  have := MorphismProperty.of_isPullback (P := @IsFinite) (genSq (Z := Z) _ (Z.τ_over g J KI hJ hKI hc))
    (Z.transition_finiteEtale g J KI hJ hKI hc).1
  unfold translationMapGeneric; infer_instance

theorem translationMapGeneric_et : Etale (translationMapGeneric b hJ hKI g hc) := by
  have := MorphismProperty.of_isPullback (P := @Etale) (genSq (Z := Z) _ (Z.τ_over g J KI hJ hKI hc))
    (Z.transition_finiteEtale g J KI hJ hKI hc).2
  unfold translationMapGeneric; infer_instance
end
end DoubleCosetHeckeSum
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace IwahoriModel
namespace DoubleCosetHeckeSum
open UnitarySimilitudeShimura IwahoriLevelModel₂
attribute [local instance] EtaleCohomologyTheory.algebra_localization_algClosure
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I} {K : Subgroup (UnitarySimilitudeGroupType B C)}
  {w : Pl k} {ψ : Spl B N w} {M : Model T E₀ K ψ}
variable [∀ v : Over k w, EtaleCohomologyTheory.Trait (ClosureValuationRing v.P) Qb]


attribute [local instance] translationMapIntegral_fin translationMapGeneric_fin translationMapGeneric_et

section
variable {Z : ITower M} {KI : Subgroup (UnitarySimilitudeGroupType B C)} {v : Over k w} (b : IwahoriBase Z KI v)
  {J : Subgroup (UnitarySimilitudeGroupType B C)} (hJ : IsOpenCompactConjugateInto K J)

def levelIntegralPoint (p : T.Pt) : (TraitModelGenericFibre.levelBaseChangeModel Z v hJ).Pt := ⟨EtaleCohomologyTheory.Van.ptO v (Z.pt J v p), EtaleCohomologyTheory.Van.ptO_snd v _⟩

theorem levelIntegralPoint_surj (z : (TraitModelGenericFibre.levelBaseChangeModel Z v hJ).Pt) : ∃ p, z = levelIntegralPoint (Z := Z) (v := v) hJ p := by
  obtain ⟨x, hx⟩ := EtaleCohomologyTheory.Van.exists_ptO_eq_of_section v z.1 z.2
  obtain ⟨p, rfl⟩ := Z.pt_surj J v hJ x
  exact ⟨p, Subtype.ext hx.symm⟩

theorem levelIntegralPoint_eq {p p' : T.Pt} : levelIntegralPoint (Z := Z) (v := v) hJ p = levelIntegralPoint (Z := Z) (v := v) hJ p' ↔ ∃ a ∈ J, p' = T.act p a := by
  rw [← Z.pt_eq J v p p' hJ]
  exact ⟨fun h => EtaleCohomologyTheory.Van.ptO_inj v (congrArg Subtype.val h), fun h => Subtype.ext (congrArg (EtaleCohomologyTheory.Van.ptO v) h)⟩

theorem integralPoint_comp_baseChangeModelIso (p : T.Pt) : (b.ptI p).1 ≫ (baseChangeModelIso b).hom = EtaleCohomologyTheory.Van.ptO v (Z.pt KI v p) := by
  apply pullback.hom_ext
  · rw [Category.assoc, baseChangeModelIso, IsPullback.isoPullback_hom_fst, b.ptI_e, EtaleCohomologyTheory.Van.ptO_fst]
  · rw [Category.assoc, baseChangeModelIso, IsPullback.isoPullback_hom_snd, (b.ptI p).2, EtaleCohomologyTheory.Van.ptO_snd]

variable (hKI : IsOpenCompactConjugateInto K KI) (g : UnitarySimilitudeGroupType B C) (hc : ∀ a ∈ J, g⁻¹ * a * g ∈ KI)

theorem map_levelIntegralPoint (p : T.Pt) : (levelIntegralPoint (Z := Z) (v := v) hJ p).map (translationMapIntegral b hJ hKI g hc) (translationMapIntegral_f b hJ hKI g hc) = b.ptI (T.act p g) := by
  apply Subtype.ext
  change EtaleCohomologyTheory.Van.ptO v (Z.pt J v p) ≫ translationMapIntegral b hJ hKI g hc = _
  rw [translationMapIntegral, ← Category.assoc, EtaleCohomologyTheory.Van.ptO_map, Iso.comp_inv_eq, integralPoint_comp_baseChangeModelIso]
  congr 1
  exact Subtype.ext (Z.pt_τ g J KI hJ hKI hc v p)
end

def levelCorrespondence {Z : ITower M} {KI : Subgroup (UnitarySimilitudeGroupType B C)} {v : Over k w} (b : IwahoriBase Z KI v) {J : Subgroup (UnitarySimilitudeGroupType B C)}
    (hJ : IsOpenCompactConjugateInto K J) (hKI : IsOpenCompactConjugateInto K KI) (y : UnitarySimilitudeGroupType B C) (h1 : ∀ a ∈ J, (1 : UnitarySimilitudeGroupType B C)⁻¹ * a * 1 ∈ KI)
    (hy : ∀ a ∈ J, y⁻¹ * a * y ∈ KI) : NearbyCycles.ModelCorrespondence b.X b.X :=
  { C := TraitModelGenericFibre.levelBaseChangeModel Z v hJ
    c₁ := translationMapIntegral b hJ hKI y hy
    c₂ := translationMapIntegral b hJ hKI 1 h1
    o₁ := translationMapIntegral_f b hJ hKI y hy
    o₂ := translationMapIntegral_f b hJ hKI 1 h1
    fin := by
      have := b.proj.isProper
      have := translationMapIntegral_fin b hJ hKI y hy
      have : IsFinite (pullback.lift (translationMapIntegral b hJ hKI y hy) (translationMapIntegral b hJ hKI 1 h1)
          ((translationMapIntegral_f b hJ hKI y hy).trans (translationMapIntegral_f b hJ hKI 1 h1).symm) ≫ pullback.fst _ _) := by
        rw [pullback.lift_fst]; infer_instance
      exact @IsFinite.of_comp _ _ _ _ (pullback.fst b.X.f b.X.f) this inferInstance
    d₁ := translationMapGeneric b hJ hKI y hy
    d₂ := translationMapGeneric b hJ hKI 1 h1
    w₁ := translationMapGeneric_w b hJ hKI y hy
    w₂ := translationMapGeneric_w b hJ hKI 1 h1
    pr₁ := (IsFinite.iff_isProper_and_isAffineHom.mp (translationMapIntegral_fin b hJ hKI y hy)).1
    pr₂ := (IsFinite.iff_isProper_and_isAffineHom.mp (translationMapIntegral_fin b hJ hKI 1 h1)).1
    fin₁ := translationMapGeneric_fin b hJ hKI y hy
    fin₂ := translationMapGeneric_fin b hJ hKI 1 h1
    et₁ := translationMapGeneric_et b hJ hKI y hy
    et₂ := translationMapGeneric_et b hJ hKI 1 h1 }

theorem exists_doubleCoset_correspondence {Z : ITower M} {KI : Subgroup (UnitarySimilitudeGroupType B C)} {v : Over k w} (hs : IsStandardIwahoriSetup E₀ T K KI ψ) (b : IwahoriBase Z KI v)
    (y : UnitarySimilitudeGroupType B C) : ∃ γ : NearbyCycles.ModelCorrespondence b.X b.X,
    (∀ p, γ.hk (Finsupp.single (b.ptI p) 1) = ∑ᶠ a : KI ⧸ (jSub KI y).subgroupOf KI,
      Finsupp.single (b.ptI (T.act p ((Quotient.out a : KI) * y))) 1) ∧
    ∀ y' y₀, γ.Rel y' y₀ → ∃ p, ∃ a ∈ KI, b.ptI p = y₀ ∧ b.ptI (T.act p (a * y)) = y' := by
  have hsm := hs.1
  have hKI : IsOpenCompactConjugateInto K KI := hs.2.2.2.1.1
  have hJ : IsOpenCompactConjugateInto K (jSub KI y) := hs.2.2.2.1.2 y
  have hle : ∀ a ∈ KI, a ∈ K := fun a ha => ((hs.2.2.1 a).1 ha).1
  have h1 : ∀ a ∈ jSub KI y, (1 : UnitarySimilitudeGroupType B C)⁻¹ * a * 1 ∈ KI := fun a ha => by
    rw [inv_one, one_mul, mul_one]; exact ((mem_jSub KI).1 ha).1
  have hy : ∀ a ∈ jSub KI y, y⁻¹ * a * y ∈ KI := fun a ha => ((mem_jSub KI).1 ha).2
  refine ⟨levelCorrespondence b hJ hKI y h1 hy, fun p => ?_, fun y' y₀ hr => ?_⟩
  · rw [NearbyCycles.ModelCorrespondence.hk, Finsupp.linearCombination_single, one_smul]
    have hmem : ∀ a : KI ⧸ (jSub KI y).subgroupOf KI,
        (levelIntegralPoint (Z := Z) (v := v) hJ (T.act p (Quotient.out a : KI))).map (translationMapIntegral b hJ hKI 1 h1) (translationMapIntegral_f b hJ hKI 1 h1) = b.ptI p := by
      intro a
      rw [map_levelIntegralPoint, T.act_one]
      exact ((b.ptI_eq p _).2 ⟨_, (Quotient.out a).2, rfl⟩).symm
    symm
    refine finsum_eq_of_bijective (fun a => (⟨levelIntegralPoint (Z := Z) (v := v) hJ (T.act p (Quotient.out a : KI)), hmem a⟩ :
      {z : (levelCorrespondence b hJ hKI y h1 hy).C.Pt // z.map (levelCorrespondence b hJ hKI y h1 hy).c₂ (levelCorrespondence b hJ hKI y h1 hy).o₂ = b.ptI p}))
      ⟨fun a a' h => ?_, fun z => ?_⟩ fun a => ?_
    · obtain ⟨j, hj, e⟩ := (levelIntegralPoint_eq (Z := Z) (v := v) hJ).1 (congrArg Subtype.val h)
      rw [← T.act_mul] at e
      have hK : ((Quotient.out a' : KI) : UnitarySimilitudeGroupType B C)⁻¹ * ((Quotient.out a : KI) * j) ∈ K :=
        hle _ (KI.mul_mem (KI.inv_mem (Quotient.out a').2) (KI.mul_mem (Quotient.out a).2 ((mem_jSub KI).1 hj).1))
      have hf := T.pt_free K (T.act p (Quotient.out a' : KI)) _ hsm hK
        (by rw [← T.act_mul, ← mul_assoc, mul_inv_cancel, one_mul, e])
      have hj' : ((Quotient.out a : KI) : UnitarySimilitudeGroupType B C)⁻¹ * (Quotient.out a' : KI) = j := by
        rw [inv_mul_eq_iff_eq_mul]; exact inv_mul_eq_one.1 hf
      refine (Quotient.out_eq a).symm.trans (Eq.trans ?_ (Quotient.out_eq a'))
      refine Quotient.sound (QuotientGroup.leftRel_apply.2 ?_)
      rw [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv, hj']
      exact hj
    · obtain ⟨z, hz⟩ := z
      obtain ⟨q, rfl⟩ := levelIntegralPoint_surj (Z := Z) (v := v) hJ z
      have hz' : b.ptI q = b.ptI p := by
        have := hz; change (levelIntegralPoint (Z := Z) (v := v) hJ q).map (translationMapIntegral b hJ hKI 1 h1) (translationMapIntegral_f b hJ hKI 1 h1) = _ at this
        rwa [map_levelIntegralPoint, T.act_one] at this
      obtain ⟨a, ha, rfl⟩ := (b.ptI_eq p q).1 hz'.symm
      refine ⟨QuotientGroup.mk ⟨a, ha⟩, Subtype.ext ((levelIntegralPoint_eq (Z := Z) (v := v) hJ).2 ?_)⟩
      have hm := QuotientGroup.leftRel_apply.1 (Quotient.mk_out (s := QuotientGroup.leftRel ((jSub KI y).subgroupOf KI))
        (⟨a, ha⟩ : KI))
      refine ⟨((Quotient.out (QuotientGroup.mk ⟨a, ha⟩ : KI ⧸ (jSub KI y).subgroupOf KI) : KI) : UnitarySimilitudeGroupType B C)⁻¹ * a,
        ?_, ?_⟩
      · rw [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv] at hm; exact hm
      · rw [← T.act_mul, mul_inv_cancel_left]
    · change _ = Finsupp.single ((levelIntegralPoint (Z := Z) (v := v) hJ (T.act p (Quotient.out a : KI))).map (translationMapIntegral b hJ hKI y hy)
        (translationMapIntegral_f b hJ hKI y hy)) 1
      rw [map_levelIntegralPoint, T.act_mul]
  · obtain ⟨z, hz1, hz2⟩ := hr
    obtain ⟨q, rfl⟩ := levelIntegralPoint_surj (Z := Z) (v := v) hJ z
    change (levelIntegralPoint (Z := Z) (v := v) hJ q).map (translationMapIntegral b hJ hKI y hy) (translationMapIntegral_f b hJ hKI y hy) = _ at hz1
    change (levelIntegralPoint (Z := Z) (v := v) hJ q).map (translationMapIntegral b hJ hKI 1 h1) (translationMapIntegral_f b hJ hKI 1 h1) = _ at hz2
    rw [map_levelIntegralPoint] at hz1 hz2
    refine ⟨q, 1, KI.one_mem, ?_, ?_⟩
    · rw [← hz2, T.act_one]
    · rw [← hz1, one_mul]
end DoubleCosetHeckeSum
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂
open UnitarySimilitudeShimura DoubleCosetHeckeSum
attribute [local instance] EtaleCohomologyTheory.algebra_localization_algClosure
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I} {K : Subgroup (UnitarySimilitudeGroupType B C)}
  {w : Pl k} {ψ : Spl B N w} {M : Model T E₀ K ψ}
variable [∀ v : Over k w, EtaleCohomologyTheory.Trait (ClosureValuationRing v.P) Qb]

theorem opEx_holds (Z : ITower M) (KI : Subgroup (UnitarySimilitudeGroupType B C)) (v : Over k w) (c : UnitarySimilitudeGroupType B C) : OpEx Z KI v c := by
  intro hs b
  have key : ∀ g : Fin (N + 1) × Bool, ∃ γ : NearbyCycles.ModelCorrespondence b.X b.X,
      (∀ p, γ.hk (Finsupp.single (b.ptI p) 1) = ∑ᶠ δ : UnitarySimilitudeGroupType B C ⧸ KI,
        EichlerShimuraIwahori.V.IwahoriHeckeFunction KI ψ c g.1 g.2 δ.out • Finsupp.single (b.ptI (T.act p δ.out)) 1) ∧
      ∀ y' y, γ.Rel y' y → ∃ p δ, b.ptI p = y ∧ b.ptI (T.act p δ) = y' ∧ EichlerShimuraIwahori.V.IwahoriHeckeFunction KI ψ c g.1 g.2 δ ≠ 0 := by
    intro g
    obtain ⟨y, hy⟩ := exists_uf_ne_zero_iff_memDoubleCoset hs g.1 g.2
    obtain ⟨γ, h1, h2⟩ := exists_doubleCoset_correspondence hs.1 b y
    refine ⟨γ, fun p => ?_, fun y' y₀ hr => ?_⟩
    · have hF : ∀ x, ∀ h ∈ KI, Finsupp.single (b.ptI (T.act p (x * h))) (1 : ℤ) =
          Finsupp.single (b.ptI (T.act p x)) 1 := by
        intro x h hh
        rw [T.act_mul, ← (b.ptI_eq (T.act p x) _).2 ⟨h, hh, rfl⟩]
      have := finsum_doubleCoset_eq_finsum_quotient KI y (fun x => Finsupp.single (b.ptI (T.act p x)) (1 : ℤ)) hF
      beta_reduce at this
      rw [h1 p, ← this]
      refine finsum_congr fun δ => ?_
      rw [heckeFunction_eq_zero_or_one c g.1 g.2 δ.out]
      by_cases h : memDoubleCoset KI y δ.out
      · rw [if_pos ((hy _).2 h), if_pos h, one_smul]
      · rw [if_neg (fun h' => h ((hy _).1 h')), if_neg h, zero_smul]
    · obtain ⟨p, a, ha, e1, e2⟩ := h2 _ _ hr
      exact ⟨p, a * y, e1, e2, (hy _).2 ⟨a, ha, 1, KI.one_mem, by rw [mul_one]⟩⟩
  choose U hU using key
  refine ⟨U, ?_⟩
  unfold ActsByHeckeFunctions
  exact ⟨fun g p => (hU g).1 p, fun g y' y h => (hU g).2 y' y h⟩
end IwahoriModel.IwahoriLevelModel₂
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry EtaleCohomologyTheory NearbyCycles
noncomputable section
variable [Rank]
namespace IwahoriModel.DegreeCellExistence
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]

theorem top_of_red (A : IntegralModel₂ O K) (y : A.Pt) (W : A.M.Opens) (hy : y.red.pt ∈ W) : ⊤ ≤ y.1 ⁻¹ᵁ W := by
  have h1 : y.red.pt = y.1 (IsLocalRing.closedPoint O) := by
    change y.1 ((specMapOfRingHom₂ (IsLocalRing.residue O)) _) = _
    congr 1
    exact IsLocalRing.comap_closedPoint (IsLocalRing.residue O)
  have h2 : IsLocalRing.closedPoint O ∈ y.1 ⁻¹ᵁ W := by
    change y.1 (IsLocalRing.closedPoint O) ∈ W
    rw [← h1]; exact hy
  exact ((IsLocalRing.closedPoint_mem_iff _).mp h2).ge

theorem ev_res (A : IntegralModel₂ O K) (y : A.Pt) {W W' : A.M.Opens} (hle : W' ≤ W) (h : ⊤ ≤ y.1 ⁻¹ᵁ W)
    (h' : ⊤ ≤ y.1 ⁻¹ᵁ W') (s : Γ(A.M, W)) : y.ev h' (rsF hle s) = y.ev h s := by
  simp only [IntegralModel₂.Pt.ev, rsF]
  rw [← CommRingCat.comp_apply (A.M.presheaf.map (homOfLE hle).op), Scheme.Hom.map_appLE]

theorem ev_mul (A : IntegralModel₂ O K) (y : A.Pt) {W : A.M.Opens} (h : ⊤ ≤ y.1 ⁻¹ᵁ W) (s s' : Γ(A.M, W)) :
    y.ev h (s * s') = y.ev h s * y.ev h s' := by
  simp only [IntegralModel₂.Pt.ev, map_mul]

theorem ev_one (A : IntegralModel₂ O K) (y : A.Pt) {W : A.M.Opens} (h : ⊤ ≤ y.1 ⁻¹ᵁ W) : y.ev h 1 = 1 := by
  simp only [IntegralModel₂.Pt.ev, map_one]

theorem ev_cst (A : IntegralModel₂ O K) (y : A.Pt) {W : A.M.Opens} (h : ⊤ ≤ y.1 ⁻¹ᵁ W) (t : O) : y.ev h (A.cst W t) = t := by
  have key : ∀ (φ : Sp O ⟶ Sp O) (hφ : y.1 ≫ A.f = φ) (e : (⊤ : (Sp O).Opens) ≤ (y.1 ≫ A.f) ⁻¹ᵁ ⊤),
      (y.1 ≫ A.f).appLE ⊤ ⊤ e = φ.appLE ⊤ ⊤ (hφ ▸ e) := by
    intro φ hφ e; subst hφ; rfl
  have e1 : A.f.appLE ⊤ W le_top ≫ y.1.appLE W ⊤ h = (y.1 ≫ A.f).appLE ⊤ ⊤ le_top :=
    Scheme.Hom.appLE_comp_appLE _ _ _ _ _ _ _
  have e2 := congrArg (fun φ => (Scheme.ΓSpecIso (.of O)).hom (φ.hom ((Scheme.ΓSpecIso (.of O)).inv t)))
    (e1.trans (key _ y.2 le_top))
  simp only [CommRingCat.comp_apply] at e2
  refine e2.trans ?_
  have hid : ∀ e, Scheme.Hom.appLE (𝟙 (Sp O)) ⊤ ⊤ e = 𝟙 _ := fun e => by
    simp only [Scheme.Hom.appLE]
    change _ ≫ (Sp O).presheaf.map (𝟙 (Opposite.op ⊤)) = 𝟙 _
    rw [CategoryTheory.Functor.map_id]
    exact Category.comp_id _
  rw [hid]
  simp

theorem traitValuation_eq_zero_of_isUnit [Nontrivial O] (ν : TraitValuation O) (u : O) (hu : IsUnit u) : ν.v u = 0 := by
  have h0 : ν.v 1 = 0 := by
    have := ν.mul 1 1 one_ne_zero one_ne_zero
    rw [mul_one] at this
    linarith
  have hne : u ≠ 0 := hu.ne_zero
  have a1 := (ν.dvd u 1 hne one_ne_zero).mp (isUnit_iff_dvd_one.mp hu)
  have a2 := (ν.dvd 1 u one_ne_zero hne).mp (one_dvd u)
  linarith

theorem deg_eq_of_associated_const (A : IntegralModel₂ O K) {ν : TraitValuation O} {J : Type} (Δ : DegreeFunctions ν A J) (d : J → ℕ) (V : A.M.Opens)
    (assV : ∀ a j (t : O), t ≠ 0 → ν.v t = d j →
      Associated (rsF (inf_le_left : Δ.U a ⊓ V ≤ _) (Δ.δ a j)) (A.cst _ t))
    (y : A.Pt) (hy : y.red.pt ∈ V) (j : J) : Δ.deg j y = d j := by
  have := Trait.dom (O := O) (K := K)
  obtain ⟨a, ha⟩ := Δ.cov y.red.pt
  have hW : ⊤ ≤ y.1 ⁻¹ᵁ (Δ.U a ⊓ V) := top_of_red A y _ ⟨ha, hy⟩
  have hU : ⊤ ≤ y.1 ⁻¹ᵁ Δ.U a := top_of_red A y _ ha
  obtain ⟨t, ht0, htv⟩ := ν.sur (d j) (Nat.cast_nonneg _)
  obtain ⟨u, hu⟩ := assV a j t ht0 (by rw [htv]; push_cast; rfl)
  rw [Δ.deg_eq a j y hU, ← ev_res A y inf_le_left hU hW]
  have e := congrArg (y.ev hW) hu
  rw [ev_mul, ev_cst] at e
  have huu : IsUnit (y.ev hW (u : Γ(A.M, Δ.U a ⊓ V))) := by
    have h1 : y.ev hW (u : Γ(A.M, Δ.U a ⊓ V)) * y.ev hW ((u⁻¹ : (Γ(A.M, Δ.U a ⊓ V))ˣ) : Γ(A.M, Δ.U a ⊓ V)) = 1 := by
      rw [← ev_mul, Units.mul_inv, ev_one]
    exact ⟨⟨_, _, h1, by rw [mul_comm]; exact h1⟩, rfl⟩
  have hne : y.ev hW (rsF (inf_le_left : Δ.U a ⊓ V ≤ _) (Δ.δ a j)) ≠ 0 := by
    intro h0; apply ht0; rw [← e, h0, zero_mul]
  have hm := ν.mul _ _ hne huu.ne_zero
  rw [e, traitValuation_eq_zero_of_isUnit ν _ huu, add_zero, htv] at hm
  rw [← hm]; push_cast; rfl
end IwahoriModel.DegreeCellExistence
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry EtaleCohomologyTheory NearbyCycles
noncomputable section
variable [Rank]
namespace IwahoriModel.DegreeCellExistence
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]

theorem smoothOfRelativeDimension_of_le {X S : SmallScheme₂} (f : X ⟶ S) (n : ℕ) {V W : X.Opens} (hW : W ≤ V)
    (hV : SmoothOfRelativeDimension n (V.ι ≫ f)) : SmoothOfRelativeDimension n (W.ι ≫ f) := by
  have hr : Set.range ((V.ι ⁻¹ᵁ W).ι ≫ V.ι) = Set.range W.ι := by
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, Scheme.Opens.range_ι, Scheme.Opens.range_ι]
    exact Set.image_preimage_eq_of_subset (by rw [Scheme.Opens.range_ι]; exact hW)
  rw [← IsOpenImmersion.isoOfRangeEq_hom_fac W.ι _ hr.symm, Category.assoc, Category.assoc]
  have h2 : SmoothOfRelativeDimension (0 + (0 + n))
      ((IsOpenImmersion.isoOfRangeEq W.ι _ hr.symm).hom ≫ (V.ι ⁻¹ᵁ W).ι ≫ V.ι ≫ f) := inferInstance
  simpa using h2

theorem glue_fam {X : SmallScheme₂} {W : X.Opens} {ι : Type} (F : ι → X.Opens) (hF : ∀ i, F i ≤ W) (hcov : W ≤ iSup F)
    (s : ∀ i, Γ(X, F i))
    (hs : ∀ i j, restrictionHom (inf_le_left : F i ⊓ F j ≤ F i) (s i) = restrictionHom (inf_le_right : F i ⊓ F j ≤ F j) (s j)) :
    ∃ g : Γ(X, W), ∀ i, restrictionHom (hF i) g = s i := by
  obtain ⟨g, hg, -⟩ := TopCat.Sheaf.existsUnique_gluing' X.sheaf F W (fun i => homOfLE (hF i)) hcov s hs
  exact ⟨g, hg⟩

theorem eq_fam {X : SmallScheme₂} {W : X.Opens} {ι : Type} (F : ι → X.Opens) (hF : ∀ i, F i ≤ W) (hcov : W ≤ iSup F)
    (a b : Γ(X, W)) (h : ∀ i, restrictionHom (hF i) a = restrictionHom (hF i) b) : a = b :=
  TopCat.Sheaf.eq_of_locally_eq' X.sheaf F W (fun i => homOfLE (hF i)) hcov a b h

theorem uniq_of_reg {R : Type*} [CommRing R] (δ c a b a' : R) (ha : a * a' = 1) (h1 : δ * a = c) (h2 : δ * b = c)
    (reg : ∀ z, c * z = 0 → z = 0) : a = b := by
  have e : c * (a' * (a - b)) = 0 := by
    linear_combination (-(a' * (a - b)) + 1) * h1 - h2 + δ * (a - b) * ha
  have e2 := reg _ e
  linear_combination a * e2 - (a - b) * ha

theorem assoc_loc {X : SmallScheme₂} {U W : X.Opens} (hW : W ≤ U) (δ : Γ(X, U)) (c : ∀ W' : X.Opens, Γ(X, W'))
    (hc : ∀ (W₁ W₂ : X.Opens) (h : W₂ ≤ W₁), restrictionHom h (c W₁) = c W₂)
    (reg : ∀ W' : X.Opens, W' ≤ W → ∀ s : Γ(X, W'), c W' * s = 0 → s = 0)
    (loc : ∀ x ∈ W, ∃ W' : X.Opens, ∃ h : W' ≤ W, x ∈ W' ∧ Associated (restrictionHom (h.trans hW) δ) (c W')) :
    Associated (restrictionHom hW δ) (c W) := by
  have loc' : ∀ x : W, ∃ W' : X.Opens, ∃ h : W' ≤ W, x.1 ∈ W' ∧
      ∃ u : (Γ(X, W'))ˣ, restrictionHom (h.trans hW) δ * u = c W' := fun x => by
    obtain ⟨W', h, hx, u, hu⟩ := loc x.1 x.2
    exact ⟨W', h, hx, u, hu⟩
  choose F hF hx u hu using loc'
  have hcov : W ≤ iSup F := fun y hy => TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨y, hy⟩, hx ⟨y, hy⟩⟩
  have rδ : ∀ i j, restrictionHom (inf_le_left : F i ⊓ F j ≤ F i) (restrictionHom ((hF i).trans hW) δ) =
      restrictionHom (((inf_le_left : F i ⊓ F j ≤ F i).trans (hF i)).trans hW) δ := fun i j => restrictionHom_restrictionHom _ _ _
  have rδ' : ∀ i j, restrictionHom (inf_le_right : F i ⊓ F j ≤ F j) (restrictionHom ((hF j).trans hW) δ) =
      restrictionHom (((inf_le_left : F i ⊓ F j ≤ F i).trans (hF i)).trans hW) δ := fun i j => restrictionHom_restrictionHom _ _ _
  have key : ∀ i j, restrictionHom (inf_le_left : F i ⊓ F j ≤ F i) (u i : Γ(X, F i)) =
      restrictionHom (inf_le_right : F i ⊓ F j ≤ F j) (u j : Γ(X, F j)) := by
    intro i j
    have hI : F i ⊓ F j ≤ W := (inf_le_left : F i ⊓ F j ≤ F i).trans (hF i)
    apply uniq_of_reg (restrictionHom (hI.trans hW) δ) (c (F i ⊓ F j)) _ _
      (restrictionHom (inf_le_left : F i ⊓ F j ≤ F i) ((u i)⁻¹ : (Γ(X, F i))ˣ))
    · rw [← map_mul, Units.mul_inv, map_one]
    · rw [← rδ i j, ← map_mul, hu i, hc]
    · rw [← rδ' i j, ← map_mul, hu j, hc]
    · exact reg _ hI
  have keyi : ∀ i j, restrictionHom (inf_le_left : F i ⊓ F j ≤ F i) (((u i)⁻¹ : (Γ(X, F i))ˣ) : Γ(X, F i)) =
      restrictionHom (inf_le_right : F i ⊓ F j ≤ F j) (((u j)⁻¹ : (Γ(X, F j))ˣ) : Γ(X, F j)) := by
    intro i j
    have a3 : Units.map (restrictionHom (inf_le_left : F i ⊓ F j ≤ F i)).toMonoidHom (u i) =
        Units.map (restrictionHom (inf_le_right : F i ⊓ F j ≤ F j)).toMonoidHom (u j) := Units.ext (key i j)
    have := congrArg (fun v => ((v⁻¹ : (Γ(X, F i ⊓ F j))ˣ) : Γ(X, F i ⊓ F j))) a3
    exact this
  obtain ⟨g, hg⟩ := glue_fam F hF hcov (fun i => (u i : Γ(X, F i))) key
  obtain ⟨g', hg'⟩ := glue_fam F hF hcov (fun i => (((u i)⁻¹ : (Γ(X, F i))ˣ) : Γ(X, F i))) keyi
  have one : g * g' = 1 := by
    apply eq_fam F hF hcov
    intro i
    rw [map_mul, map_one, hg i, hg' i, Units.mul_inv]
  refine ⟨⟨g, g', one, by rw [mul_comm, one]⟩, ?_⟩
  show restrictionHom hW δ * g = c W
  apply eq_fam F hF hcov
  intro i
  rw [map_mul, hg i, restrictionHom_restrictionHom, hu i, hc]
end IwahoriModel.DegreeCellExistence
end
end

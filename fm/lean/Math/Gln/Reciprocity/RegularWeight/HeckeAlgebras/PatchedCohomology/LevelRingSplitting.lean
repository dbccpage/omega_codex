import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.FunctionSpaces
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.LevelCochains.FunctionSpaces
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.LevelIdeal
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.TranslationRepresentation
section

open MvPolynomial
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.CoefficientMapDecomposition
open NormFunctor.DiamondLaurentRing
section free
variable {T ι W : Type} [CommRing T] {M : ℕ} [Group W] [MulAction W ι]

def mapLaurentCoefficients (D : T → T) (hD : D 0 = 0) (r : DiamondLaurentAlgebra T ι M) : DiamondLaurentAlgebra T ι M := AddMonoidAlgebra.ofCoeff (Finsupp.mapRange D hD r.coeff)

theorem coeff_mapLaurentCoefficients (D : T → T) (hD : D 0 = 0) (r : DiamondLaurentAlgebra T ι M) (p) : (mapLaurentCoefficients D hD r).coeff p = D (r.coeff p) :=
  Finsupp.mapRange_apply (hf := hD)

theorem split (D₀ D₁ : T → T) (h₀ : D₀ 0 = 0) (h₁ : D₁ 0 = 0) (yb : T) (hD : ∀ c, c = D₀ c + yb * D₁ c)
    (r : DiamondLaurentAlgebra T ι M) : r = mapLaurentCoefficients D₀ h₀ r + algebraMap T _ yb * mapLaurentCoefficients D₁ h₁ r := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun p => ?_)
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_mapLaurentCoefficients, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
    AddMonoidAlgebra.coeff_smul_apply, coeff_mapLaurentCoefficients, smul_eq_mul]
  exact hD _

theorem smul_apply (w : W) (r : DiamondLaurentAlgebra T ι M) (p) : (letI := rAct (T := T) (ι := ι) (M := M) W; w • r).coeff p =
    r.coeff ((exponentPermEquiv (M := M) W w).symm p) := by
  show (AddMonoidAlgebra.domCongr T T (exponentPermEquiv W w) r).coeff p = _
  exact AddMonoidAlgebra.coeff_domCongr _ _ _

theorem inv (D : T → T) (hD : D 0 = 0) (w : W) (r : DiamondLaurentAlgebra T ι M)
    (hr : (letI := rAct (T := T) (ι := ι) (M := M) W; w • r) = r) :
    (letI := rAct (T := T) (ι := ι) (M := M) W; w • mapLaurentCoefficients D hD r) = mapLaurentCoefficients D hD r := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun p => ?_)
  rw [smul_apply, coeff_mapLaurentCoefficients, coeff_mapLaurentCoefficients, ← smul_apply, hr]

theorem sum_single (x : DiamondLaurentAlgebra T ι M) : x = ∑ p ∈ x.coeff.support, AddMonoidAlgebra.single p (x.coeff p) := by
  conv_lhs => rw [← AddMonoidAlgebra.ofCoeff_coeff x, ← Finsupp.sum_single x.coeff]
  rw [Finsupp.sum, AddMonoidAlgebra.ofCoeff_sum]
  rfl

theorem mem (Cl : Subring (DiamondLaurentAlgebra T ι M)) (P : T → Prop) (hC : ∀ c, P c → algebraMap T _ c ∈ Cl)
    (hp : ∀ p, AddMonoidAlgebra.single p (1 : T) ∈ Cl) (D : T → T) (hD : D 0 = 0) (hPD : ∀ c, P (D c))
    (r : DiamondLaurentAlgebra T ι M) : mapLaurentCoefficients D hD r ∈ Cl := by
  rw [sum_single (mapLaurentCoefficients D hD r)]
  refine Subring.sum_mem _ fun p _ => ?_
  have : AddMonoidAlgebra.single p ((mapLaurentCoefficients D hD r).coeff p) =
      algebraMap T (DiamondLaurentAlgebra T ι M) ((mapLaurentCoefficients D hD r).coeff p) * AddMonoidAlgebra.single p 1 := by
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, AddMonoidAlgebra.smul_single', mul_one]
  exact this ▸ Subring.mul_mem _ (hC _ (by rw [coeff_mapLaurentCoefficients]; exact hPD _)) (hp p)
end free
end IntegralDuality.CoefficientMapDecomposition


open MvPolynomial
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace IntegralDuality.CoefficientMapDecomposition
open NormFunctor.DiamondLaurentRing Classicality IntegralDuality.CoefficientMapDecomposition
section quo
variable {A : Type} [CommRing A] (K : Ideal A) (A₀ : Subring A) (y : A) (hy : ∀ x : A, ∃ x₀ ∈ A₀, ∃ x₁, x = x₀ + y * x₁)
include hy
theorem quo_ex (a : A ⧸ K) : ∃ a₀ ∈ A₀, ∃ a₁ : A ⧸ K, a = Ideal.Quotient.mk K a₀ + Ideal.Quotient.mk K y * a₁ := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨x₀, h₀, x₁, rfl⟩ := hy x
  exact ⟨x₀, h₀, Ideal.Quotient.mk K x₁, by rw [map_add, map_mul]⟩
def g₀ (a : A ⧸ K) : A := if a = 0 then 0 else Classical.choose (quo_ex K A₀ y hy a)
def g₁ (a : A ⧸ K) : A ⧸ K := if a = 0 then 0 else Classical.choose (Classical.choose_spec (quo_ex K A₀ y hy a)).2
theorem g₀_mem (a : A ⧸ K) : g₀ K A₀ y hy a ∈ A₀ := by
  unfold g₀; split_ifs
  · exact A₀.zero_mem
  · exact (Classical.choose_spec (quo_ex K A₀ y hy a)).1
theorem g_spec (a : A ⧸ K) : a = Ideal.Quotient.mk K (g₀ K A₀ y hy a) + Ideal.Quotient.mk K y * g₁ K A₀ y hy a := by
  unfold g₀ g₁; split_ifs with h
  · rw [h]; simp
  · exact Classical.choose_spec (Classical.choose_spec (quo_ex K A₀ y hy a)).2
variable {ι : Type}
def D₀ (c : MvPolynomial ι (A ⧸ K)) : MvPolynomial ι (A ⧸ K) :=
  ∑ d ∈ c.support, monomial d (Ideal.Quotient.mk K (g₀ K A₀ y hy (coeff d c)))
def D₁ (c : MvPolynomial ι (A ⧸ K)) : MvPolynomial ι (A ⧸ K) := ∑ d ∈ c.support, monomial d (g₁ K A₀ y hy (coeff d c))
theorem D₀_zero : D₀ K A₀ y hy (0 : MvPolynomial ι (A ⧸ K)) = 0 := by simp [D₀]
theorem D₁_zero : D₁ K A₀ y hy (0 : MvPolynomial ι (A ⧸ K)) = 0 := by simp [D₁]
theorem D_spec (c : MvPolynomial ι (A ⧸ K)) : c = D₀ K A₀ y hy c + C (Ideal.Quotient.mk K y) * D₁ K A₀ y hy c := by
  conv_lhs => rw [c.as_sum]
  rw [D₀, D₁, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [C_mul_monomial, ← (monomial d).map_add]
  exact congrArg _ (g_spec K A₀ y hy _)
theorem D₀_coeff (c : MvPolynomial ι (A ⧸ K)) (d) : ∃ a ∈ A₀, coeff d (D₀ K A₀ y hy c) = Ideal.Quotient.mk K a := by
  rw [D₀, CompatibilityTheory.MvPolynomial.coeff_sum]
  simp only [CompatibilityTheory.MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs
  · exact ⟨_, g₀_mem K A₀ y hy _, rfl⟩
  · exact ⟨0, A₀.zero_mem, (map_zero _).symm⟩
end quo
end IntegralDuality.CoefficientMapDecomposition
end
end
section

open MvPolynomial
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.EquivariantRingSplitting
open NormFunctor.DiamondLaurentRing Classicality IntegralDuality.CoefficientMapDecomposition IntegralDuality.CoefficientMapDecomposition
variable {F : Type} [Field F] [NumberField F] {l q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {m : ℕ}
  {ℋ : Type} [Group ℋ] (𝒬 : GlobalLevelData Λ m ℋ) {A : Type} [CommRing A] (J : Ideal A) (A₀ : Subring A) (n : ℕ)
def OperatorGeneratedSubring : Subring (𝒬.R J n) := Subring.closure (𝒬.o J n '' A₀ ∪ Set.range (𝒬.op J n) ∪
  Set.range (fun z => (𝒬.δ J n z : 𝒬.R J n)) ∪ Set.range (fun z => (𝒬.t J n z : 𝒬.R J n)) ∪
  Set.range fun z => ((𝒬.t J n z)⁻¹ : (𝒬.R J n)ˣ).val)
theorem sub_eq : 𝒬.sub J A₀ n = (OperatorGeneratedSubring 𝒬 J A₀ n).comap (InvariantRing.val _ _) := rfl
theorem o_mem {a : A} (ha : a ∈ A₀) : 𝒬.o J n a ∈ OperatorGeneratedSubring 𝒬 J A₀ n :=
  Subring.subset_closure (Or.inl (Or.inl (Or.inl (Or.inl ⟨a, ha, rfl⟩))))
theorem op_mem (i) : 𝒬.op J n i ∈ OperatorGeneratedSubring 𝒬 J A₀ n := Subring.subset_closure (Or.inl (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩))))
theorem del_mem (z) : (𝒬.δ J n z : 𝒬.R J n) ∈ OperatorGeneratedSubring 𝒬 J A₀ n := Subring.subset_closure (Or.inl (Or.inl (Or.inr ⟨z, rfl⟩)))
theorem t_mem (z) : (𝒬.t J n z : 𝒬.R J n) ∈ OperatorGeneratedSubring 𝒬 J A₀ n := Subring.subset_closure (Or.inl (Or.inr ⟨z, rfl⟩))
theorem t_inv_mem_Cl (z) : ((𝒬.t J n z)⁻¹ : (𝒬.R J n)ˣ).val ∈ OperatorGeneratedSubring 𝒬 J A₀ n := Subring.subset_closure (Or.inr ⟨z, rfl⟩)
theorem alg_mem (c : 𝒬.T J n) (hc : ∀ d, ∃ a ∈ A₀, coeff d c = Ideal.Quotient.mk _ a) :
    algebraMap (𝒬.T J n) (𝒬.R J n) c ∈ OperatorGeneratedSubring 𝒬 J A₀ n := by
  rw [c.as_sum, map_sum]
  refine Subring.sum_mem _ fun d _ => ?_
  obtain ⟨a, ha, e⟩ := hc d
  unfold MvPolynomial.coeff at e
  rw [e, monomial_eq, map_mul, Finsupp.prod, map_prod]
  exact Subring.mul_mem _ (o_mem 𝒬 J A₀ n ha) (Subring.prod_mem _ fun i _ => by
    rw [map_pow]; exact Subring.pow_mem _ (op_mem 𝒬 J A₀ n i) _)
omit [Group ℋ] in
theorem pow_ne (Λ : AuxiliaryLocalData F l q U) (i : Fin q) : l ^ n ≠ 0 := by
  intro h
  have hd := (Λ.tw n i).dvd
  rw [h, zero_dvd_iff] at hd
  have h1 : Ideal.absNorm (Λ.w n i).asIdeal ≠ 1 := fun e => (Λ.w n i).isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 e)
  have h0 : Ideal.absNorm (Λ.w n i).asIdeal ≠ 0 := fun e => (Λ.w n i).ne_bot (Ideal.absNorm_eq_zero_iff.1 e)
  omega
def sg (p : DiamondLaurentExponent (PlaceRankIndex q m) (l ^ n)) : 𝒬.R J n := AddMonoidAlgebra.single p (1 : 𝒬.T J n)
theorem exponentElement_add (a b : DiamondLaurentExponent (PlaceRankIndex q m) (l ^ n)) : sg 𝒬 J n (a + b) = sg 𝒬 J n a * sg 𝒬 J n b := by
  have h : (AddMonoidAlgebra.single a (1 : 𝒬.T J n) : DiamondLaurentAlgebra (𝒬.T J n) (PlaceRankIndex q m) (l ^ n)) * AddMonoidAlgebra.single b 1 =
      AddMonoidAlgebra.single (a + b) (1 : 𝒬.T J n) := by rw [AddMonoidAlgebra.single_mul_single, mul_one]
  exact h.symm
theorem exponentElement_zero : sg 𝒬 J n 0 = 1 := rfl
theorem delta_eq_sg_single (z) : (𝒬.δ J n z : 𝒬.R J n) = sg 𝒬 J n (Pi.single z 1, 0) := by
  show AddMonoidAlgebra.single _ _ = AddMonoidAlgebra.single _ _
  congr
  funext a b; exact Subsingleton.elim _ _
theorem t_eq_sg_single (z) : (𝒬.t J n z : 𝒬.R J n) = sg 𝒬 J n (0, Pi.single z 1) := by
  show AddMonoidAlgebra.single _ _ = AddMonoidAlgebra.single _ _
  congr
  funext a b; exact Subsingleton.elim _ _
theorem t_inv_eq_sg_neg_single (z) : ((𝒬.t J n z)⁻¹ : (𝒬.R J n)ˣ).val = sg 𝒬 J n (0, -Pi.single z 1) := by
  show AddMonoidAlgebra.single _ _ = AddMonoidAlgebra.single _ _
  congr
  funext a b; exact Subsingleton.elim _ _
theorem single_mem (p : DiamondLaurentExponent (PlaceRankIndex q m) (l ^ n)) : sg 𝒬 J n p ∈ OperatorGeneratedSubring 𝒬 J A₀ n := by
  let S : AddSubmonoid (DiamondLaurentExponent (PlaceRankIndex q m) (l ^ n)) :=
    { carrier := {p | sg 𝒬 J n p ∈ OperatorGeneratedSubring 𝒬 J A₀ n}
      add_mem' := fun {a b} ha hb => by
        show sg 𝒬 J n (a + b) ∈ OperatorGeneratedSubring 𝒬 J A₀ n
        rw [exponentElement_add]; exact Subring.mul_mem _ ha hb
      zero_mem' := by
        show sg 𝒬 J n 0 ∈ OperatorGeneratedSubring 𝒬 J A₀ n
        rw [exponentElement_zero]; exact Subring.one_mem _ }
  have hδ : ∀ z (k : ZMod (l ^ n)), ((Pi.single z k, 0) : DiamondLaurentExponent (PlaceRankIndex q m) (l ^ n)) ∈ S := fun z k => by
    have : NeZero (l ^ n) := ⟨pow_ne n Λ z.1⟩
    have e : ((Pi.single z k, 0) : DiamondLaurentExponent (PlaceRankIndex q m) (l ^ n)) = k.val • (Pi.single (M := fun _ : PlaceRankIndex q m => ZMod (l ^ n)) z 1, (0 : PlaceRankIndex q m → ℤ)) := by
      ext y
      · show Pi.single (M := fun _ : PlaceRankIndex q m => ZMod (l ^ n)) z k y = (k.val • Pi.single (M := fun _ : PlaceRankIndex q m => ZMod (l ^ n)) z 1) y
        rw [Pi.smul_apply, Pi.single_apply, Pi.single_apply]
        split_ifs
        · rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
        · rw [smul_zero]
      · show (0 : PlaceRankIndex q m → ℤ) y = (k.val • (0 : PlaceRankIndex q m → ℤ)) y
        simp
    rw [e]; exact AddSubmonoid.nsmul_mem _ (show sg 𝒬 J n (Pi.single z 1, 0) ∈ OperatorGeneratedSubring 𝒬 J A₀ n from delta_eq_sg_single 𝒬 J n z ▸ del_mem 𝒬 J A₀ n z) _
  have ht : ∀ z (k : ℤ), ((0, Pi.single z k) : DiamondLaurentExponent (PlaceRankIndex q m) (l ^ n)) ∈ S := fun z k => by
    induction k using Int.induction_on with
    | zero =>
      have e : ((0, Pi.single z (0 : ℤ)) : DiamondLaurentExponent (PlaceRankIndex q m) (l ^ n)) = 0 := by rw [Pi.single_zero]; rfl
      rw [e]; exact S.zero_mem
    | succ i ih =>
      have e : ((0, Pi.single z ((i : ℤ) + 1)) : DiamondLaurentExponent (PlaceRankIndex q m) (l ^ n)) = (0, Pi.single z i) + (0, Pi.single z 1) := by
        rw [Prod.mk_add_mk, add_zero, Pi.single_add]
      rw [e]; exact S.add_mem ih (show sg 𝒬 J n (0, Pi.single z 1) ∈ OperatorGeneratedSubring 𝒬 J A₀ n from t_eq_sg_single 𝒬 J n z ▸ t_mem 𝒬 J A₀ n z)
    | pred i ih =>
      have e : ((0, Pi.single z (-(i : ℤ) - 1)) : DiamondLaurentExponent (PlaceRankIndex q m) (l ^ n)) = (0, Pi.single z (-(i : ℤ))) + (0, -Pi.single z 1) := by
        rw [Prod.mk_add_mk, add_zero, ← Pi.single_neg, ← Pi.single_add, sub_eq_add_neg]
      rw [e]; exact S.add_mem ih (show sg 𝒬 J n (0, -Pi.single z 1) ∈ OperatorGeneratedSubring 𝒬 J A₀ n from t_inv_eq_sg_neg_single 𝒬 J n z ▸ t_inv_mem_Cl 𝒬 J A₀ n z)
  have e : p = (∑ z, ((Pi.single z (p.1 z), 0) : DiamondLaurentExponent (PlaceRankIndex q m) (l ^ n))) + ∑ z, ((0, Pi.single z (p.2 z)) : DiamondLaurentExponent (PlaceRankIndex q m) (l ^ n)) := by
    ext1 <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.univ_sum_single]
  show p ∈ S
  rw [e]
  exact S.add_mem (AddSubmonoid.sum_mem _ fun z _ => hδ z _) (AddSubmonoid.sum_mem _ fun z _ => ht z _)
end IntegralDuality.EquivariantRingSplitting


open MvPolynomial
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace IntegralDuality.EquivariantRingSplitting
open NormFunctor.DiamondLaurentRing Classicality IntegralDuality.CoefficientMapDecomposition IntegralDuality.CoefficientMapDecomposition IntegralDuality.EquivariantRingSplitting
variable {F : Type} [Field F] [NumberField F] {l q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {m : ℕ}
  {ℋ : Type} [Group ℋ] (𝒬 : GlobalLevelData Λ m ℋ) {A : Type} [CommRing A] (J : Ideal A) (A₀ : Subring A) (y : A)
  (hy : ∀ x : A, ∃ x₀ ∈ A₀, ∃ x₁, x = x₀ + y * x₁)
include hy
theorem rw_split (n : ℕ) (r : 𝒬.WeylInvariantLevelRing J n) : ∃ r₀ r₁ : 𝒬.WeylInvariantLevelRing J n, r₀ ∈ 𝒬.sub J A₀ n ∧
    InvariantRing.val _ _ r = InvariantRing.val _ _ r₀ + 𝒬.o J n y * InvariantRing.val _ _ r₁ := by
  have hr : ∀ w : NormFunctor.WQ q m, w • r.1 = r.1 := r.2
  refine ⟨⟨mapLaurentCoefficients (D₀ (J ^ Λ.κ n) A₀ y hy (ι := 𝒬.I n)) (D₀_zero _ _ _ _) r.1, fun w => inv _ _ w r.1 (hr w)⟩,
    ⟨mapLaurentCoefficients (D₁ (J ^ Λ.κ n) A₀ y hy (ι := 𝒬.I n)) (D₁_zero _ _ _ _) r.1, fun w => inv _ _ w r.1 (hr w)⟩, ?_, ?_⟩
  · show mapLaurentCoefficients _ _ r.1 ∈ OperatorGeneratedSubring 𝒬 J A₀ n
    exact mem (OperatorGeneratedSubring 𝒬 J A₀ n) (fun c => ∀ d, ∃ a ∈ A₀, coeff d c = Ideal.Quotient.mk _ a) (alg_mem 𝒬 J A₀ n)
      (single_mem 𝒬 J A₀ n) _ _ (D₀_coeff _ _ _ _) r.1
  · exact split _ _ _ _ _ (D_spec (J ^ Λ.κ n) A₀ y hy) r.1

theorem spl (s : ∀ n, A →+* 𝒬.WeylInvariantLevelRing J n) (hs : ∀ n a, InvariantRing.val _ _ (s n a) = 𝒬.o J n a) (σ : Type) :
    Spl (subringCoeffPolynomials σ (𝒬.sub J A₀)) (fun n => C (s n y)) := by
  intro b
  have H : ∀ n (r : 𝒬.WeylInvariantLevelRing J n), ∃ r₀ ∈ 𝒬.sub J A₀ n, ∃ r₁, r = r₀ + s n y * r₁ := fun n r => by
    obtain ⟨r₀, r₁, h₀, e⟩ := rw_split 𝒬 J A₀ y hy n r
    refine ⟨r₀, h₀, r₁, Subtype.val_injective ?_⟩
    have := hs n y
    change InvariantRing.val _ _ r = InvariantRing.val _ _ (r₀ + s n y * r₁)
    rw [map_add, map_mul, this]; exact e
  choose G₀ hG₀ G₁ hG using H
  refine ⟨fun n => ∑ d ∈ (b n).support, monomial d (G₀ n (coeff d (b n))),
    fun n => ∑ d ∈ (b n).support, monomial d (G₁ n (coeff d (b n))), fun n => ?_, ?_⟩
  · refine ⟨∑ d ∈ (b n).support, monomial d ⟨G₀ n (coeff d (b n)), hG₀ n _⟩, ?_⟩
    rw [map_sum]
    exact Finset.sum_congr rfl fun d _ => by rw [map_monomial]; rfl
  · funext n
    rw [Pi.add_apply, Pi.mul_apply]
    conv_lhs => rw [(b n).as_sum]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [C_mul_monomial, ← (monomial d).map_add]
    exact congrArg _ (hG n _)
end IntegralDuality.EquivariantRingSplitting
end
end
section

open CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.QuotientInducedMap
open Classicality
variable {F : Type} [Field F] [NumberField F] {l q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {m : ℕ}
  {ℋ : Type} [Group ℋ] {𝒬 : GlobalLevelData Λ m ℋ} {A : Type} [CommRing A] {J : Ideal A} {Γ Z : Type} [Group Γ] [MulAction ℋ Z]
  [MulAction Γ Z] {𝒞 : PrimeToPFunctor A Γ U (𝒬.R J)} {e : ∀ n (X : ModuleCat.{0} A), ((𝒞.F n).obj X).V →+ (Z → CoefficientReduction Λ J n X)}
  (hC : IsC 𝒬 J Γ Z 𝒞 e) (A₀ : Subring A) (n : ℕ)

def fb {X Y : ModuleCat.{0} A} (hX : (J ^ Λ.κ n • ⊤ : Submodule A X) = ⊥) (f : X →ₗ[A₀] Y) : CoefficientReduction Λ J n X →+ CoefficientReduction Λ J n Y :=
  ((J ^ Λ.κ n • ⊤ : Submodule A Y).mkQ.toAddMonoidHom.comp f.toAddMonoidHom).comp
    (Submodule.quotEquivOfEqBot _ hX).toLinearMap.toAddMonoidHom

theorem inducedQuotientMap_mk {X Y : ModuleCat.{0} A} (hX : (J ^ Λ.κ n • ⊤ : Submodule A X) = ⊥) (f : X →ₗ[A₀] Y) (w : X) :
    fb A₀ n hX f (Submodule.Quotient.mk w) = Submodule.Quotient.mk (f w) := rfl

theorem quotient_mk_surjective_Xb {X : ModuleCat.{0} A} (v : CoefficientReduction Λ J n X) : ∃ w : X, (Submodule.Quotient.mk w : CoefficientReduction Λ J n X) = v :=
  Submodule.Quotient.mk_surjective _ v

section tc
include hC
variable {A₀ n} in
theorem lev_fun {X Y : ModuleCat.{0} A} (g : CoefficientReduction Λ J n X →+ CoefficientReduction Λ J n Y) (x : ((𝒞.F n).obj X).V) :
    (fun z => g (e n X x z)) ∈ Set.range (e n Y) :=
  (hC.rng n Y _).2 fun k hk z => by rw [((hC.rng n X (e n X x)).1 ⟨x, rfl⟩ k hk z)]

def LevelCohomologyMap {X Y : ModuleCat.{0} A} (g : CoefficientReduction Λ J n X →+ CoefficientReduction Λ J n Y) (x : ((𝒞.F n).obj X).V) : ((𝒞.F n).obj Y).V :=
  Classical.choose (lev_fun hC g x)

variable {A₀ n}
theorem levelCohomologyMap_spec {X Y : ModuleCat.{0} A} (g : CoefficientReduction Λ J n X →+ CoefficientReduction Λ J n Y) (x) (z : Z) :
    e n Y (LevelCohomologyMap hC n g x) z = g (e n X x z) := congrFun (Classical.choose_spec (lev_fun hC g x)) z

theorem levelCohomologyMap_eq_of_forall {X Y : ModuleCat.{0} A} (g : CoefficientReduction Λ J n X →+ CoefficientReduction Λ J n Y) (x) (v : ((𝒞.F n).obj Y).V)
    (h : ∀ z, e n Y v z = g (e n X x z)) : LevelCohomologyMap hC n g x = v :=
  hC.inj n Y (funext fun z => (levelCohomologyMap_spec hC g x z).trans (h z).symm)

theorem levelCohomologyMap_add {X Y : ModuleCat.{0} A} (g : CoefficientReduction Λ J n X →+ CoefficientReduction Λ J n Y) (x x') :
    LevelCohomologyMap hC n g (x + x') = LevelCohomologyMap hC n g x + LevelCohomologyMap hC n g x' :=
  levelCohomologyMap_eq_of_forall hC g _ _ fun z => by
    rw [map_add, Pi.add_apply, levelCohomologyMap_spec, levelCohomologyMap_spec, map_add, Pi.add_apply, map_add]

theorem levelCohomologyMap_zero {X Y : ModuleCat.{0} A} (g : CoefficientReduction Λ J n X →+ CoefficientReduction Λ J n Y) : LevelCohomologyMap hC n g 0 = 0 :=
  levelCohomologyMap_eq_of_forall hC g _ _ fun z => by rw [map_zero, map_zero]; exact (map_zero g).symm

def TcH {X Y : ModuleCat.{0} A} (g : CoefficientReduction Λ J n X →+ CoefficientReduction Λ J n Y) : ((𝒞.F n).obj X).V →+ ((𝒞.F n).obj Y).V where
  toFun := LevelCohomologyMap hC n g
  map_zero' := levelCohomologyMap_zero hC g
  map_add' := levelCohomologyMap_add hC g

theorem Tc_add_hom {X Y : ModuleCat.{0} A} (g g' : CoefficientReduction Λ J n X →+ CoefficientReduction Λ J n Y) (x) :
    LevelCohomologyMap hC n (g + g') x = LevelCohomologyMap hC n g x + LevelCohomologyMap hC n g' x :=
  levelCohomologyMap_eq_of_forall hC _ _ _ fun z => by rw [map_add, Pi.add_apply, levelCohomologyMap_spec, levelCohomologyMap_spec]; rfl

theorem Tc_comp_apply {X Y W : ModuleCat.{0} A} (g : CoefficientReduction Λ J n X →+ CoefficientReduction Λ J n Y) (g' : CoefficientReduction Λ J n Y →+ CoefficientReduction Λ J n W) (x) :
    LevelCohomologyMap hC n (g'.comp g) x = LevelCohomologyMap hC n g' (LevelCohomologyMap hC n g x) :=
  (levelCohomologyMap_eq_of_forall hC _ _ _ fun z => by rw [levelCohomologyMap_spec, levelCohomologyMap_spec]; rfl).symm

theorem levelCohomologyMap_equivariant {X Y : ModuleCat.{0} A} (g : CoefficientReduction Λ J n X →+ CoefficientReduction Λ J n Y) (γ : Γ) (x) :
    LevelCohomologyMap hC n g (((𝒞.F n).obj X).ρ γ x) = ((𝒞.F n).obj Y).ρ γ (LevelCohomologyMap hC n g x) :=
  levelCohomologyMap_eq_of_forall hC _ _ _ fun z => by rw [hC.act, hC.act, levelCohomologyMap_spec]

theorem Tc_redF_map {X Y : ModuleCat.{0} A} (f : X ⟶ Y) (x) :
    LevelCohomologyMap hC n ((moduleReductionFunctor (J ^ Λ.κ n)).map f).hom.toAddMonoidHom x = ((𝒞.F n).map f).hom x :=
  levelCohomologyMap_eq_of_forall hC _ _ _ fun z => by rw [hC.nat]; rfl

end tc
variable {A₀ n}
theorem fb_restrictScalars_eq_map {X Y : ModuleCat.{0} A} (hX : (J ^ Λ.κ n • ⊤ : Submodule A X) = ⊥) (f : X ⟶ Y) :
    fb A₀ n hX (f.hom.restrictScalars A₀) = ((moduleReductionFunctor (J ^ Λ.κ n)).map f).hom.toAddMonoidHom := by
  ext v
  obtain ⟨w, rfl⟩ := quotient_mk_surjective_Xb (n := n) v
  rfl

theorem fb_map_add {X Y : ModuleCat.{0} A} (hX : (J ^ Λ.κ n • ⊤ : Submodule A X) = ⊥) (f f' : X →ₗ[A₀] Y) :
    fb A₀ n hX (f + f') = fb A₀ n hX f + fb A₀ n hX f' := by
  ext v
  obtain ⟨w, rfl⟩ := quotient_mk_surjective_Xb (n := n) v
  show Submodule.Quotient.mk (f w + f' w) = _
  rw [Submodule.Quotient.mk_add]; rfl

theorem fb_map_comp {X Y W : ModuleCat.{0} A} (hX : (J ^ Λ.κ n • ⊤ : Submodule A X) = ⊥)
    (hY : (J ^ Λ.κ n • ⊤ : Submodule A Y) = ⊥) (f : X →ₗ[A₀] Y) (f' : Y →ₗ[A₀] W) :
    fb A₀ n hX (f' ∘ₗ f) = (fb A₀ n hY f').comp (fb A₀ n hX f) := by
  ext v
  obtain ⟨w, rfl⟩ := quotient_mk_surjective_Xb (n := n) v
  rfl
end IntegralDuality.QuotientInducedMap
end
end
section

open CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.CommutingScalarAction
open Classicality IntegralDuality.QuotientInducedMap IntegralDuality.EquivariantRingSplitting
variable {F : Type} [Field F] [NumberField F] {l q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {m : ℕ}
  {ℋ : Type} [Group ℋ] {𝒬 : GlobalLevelData Λ m ℋ} {A : Type} [CommRing A] {J : Ideal A} {Γ Z : Type} [Group Γ] [MulAction ℋ Z]
  [MulAction Γ Z] {𝒞 : PrimeToPFunctor A Γ U (𝒬.R J)} {e : ∀ n (X : ModuleCat.{0} A), ((𝒞.F n).obj X).V →+ (Z → CoefficientReduction Λ J n X)}
  (hC : IsC 𝒬 J Γ Z 𝒞 e) {n : ℕ} {X Y : ModuleCat.{0} A}
include hC

def CommutingScalarSubring₂ (g : CoefficientReduction Λ J n X →+ CoefficientReduction Λ J n Y) : Subring (𝒬.R J n) where
  carrier := {r | ∀ x, LevelCohomologyMap hC n g (r • x) = r • LevelCohomologyMap hC n g x}
  one_mem' := fun x => by rw [one_smul, one_smul]
  mul_mem' := fun {r s} hr hs x => by rw [mul_smul, hr, hs, mul_smul]
  zero_mem' := fun x => by rw [zero_smul, zero_smul, levelCohomologyMap_zero]
  add_mem' := fun {r s} hr hs x => by rw [add_smul, levelCohomologyMap_add, hr, hs, add_smul]
  neg_mem' := fun {r} hr x => by rw [neg_smul, neg_smul, ← hr]; exact map_neg (TcH hC g) _

theorem mem_Sf_of_multiset_sum (g : CoefficientReduction Λ J n X →+ CoefficientReduction Λ J n Y) (r : 𝒬.R J n) (Ym : Multiset ℋ)
    (h : ∀ (X : ModuleCat.{0} A) x z, e n X (r • x) z = (Ym.map fun k => e n X x (k⁻¹ • z)).sum) : r ∈ CommutingScalarSubring₂ hC g := fun x =>
  levelCohomologyMap_eq_of_forall hC g _ _ fun z => by
    rw [h, h, map_multiset_sum, Multiset.map_map]
    exact congrArg Multiset.sum (Multiset.map_congr rfl fun k _ => levelCohomologyMap_spec hC g x _)

theorem unit_in (g : CoefficientReduction Λ J n X →+ CoefficientReduction Λ J n Y) (u : (𝒬.R J n)ˣ) (h : (u : 𝒬.R J n) ∈ CommutingScalarSubring₂ hC g) :
    ((u⁻¹ : (𝒬.R J n)ˣ) : 𝒬.R J n) ∈ CommutingScalarSubring₂ hC g := fun x => by
  have := h (((u⁻¹ : (𝒬.R J n)ˣ) : 𝒬.R J n) • x)
  rw [smul_smul, Units.mul_inv, one_smul] at this
  rw [this, smul_smul, Units.inv_mul, one_smul]

theorem op_in (g : CoefficientReduction Λ J n X →+ CoefficientReduction Λ J n Y) (i) : 𝒬.op J n i ∈ CommutingScalarSubring₂ hC g :=
  mem_Sf_of_multiset_sum hC g _ (𝒬.X n i) fun X x z => hC.operatorDatum n X i x z

theorem del_in (g : CoefficientReduction Λ J n X →+ CoefficientReduction Λ J n Y) (y) : (𝒬.δ J n y : 𝒬.R J n) ∈ CommutingScalarSubring₂ hC g :=
  mem_Sf_of_multiset_sum hC g _ {(𝒬.D n).j (NormFunctor.diamondElementPi (Λ.u n) y)} fun X x z => by
    rw [hC.dia, Multiset.map_singleton, Multiset.sum_singleton]

theorem prod_in (g : CoefficientReduction Λ J n X →+ CoefficientReduction Λ J n Y) (y : PlaceRankIndex q m) :
    (∏ i ∈ TameTaylorWilesSystems.firstS m (y.2.val + 1), (𝒬.t J n (y.1, i) : 𝒬.R J n)) ∈ CommutingScalarSubring₂ hC g := by
  obtain ⟨Ym, hY⟩ := NormFunctor.SphericalDoubleCosets₂.exists_doubleCoset_reps_of_finite (𝒬.D n) (NormFunctor.IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)) (NormFunctor.piQ (Λ.π n) y.1 (TameTaylorWilesSystems.firstS m (y.2.val + 1)))
    (NormFunctor.AntitoneHeckeRelation.finite_heckeQuotient_iwahoriPowerSubgroupPi _)
  exact mem_Sf_of_multiset_sum hC g _ Ym fun X x z => hC.upOperator n X y x z Ym hY
omit hC in
theorem first_one (h : 0 < m) : TameTaylorWilesSystems.firstS m 1 = {⟨0, h⟩} := by
  ext i; simp [TameTaylorWilesSystems.firstS, Fin.ext_iff]
omit hC in
theorem first_succ (k : ℕ) (h : k + 1 < m) : TameTaylorWilesSystems.firstS m (k + 2) = insert ⟨k + 1, h⟩ (TameTaylorWilesSystems.firstS m (k + 1)) := by
  ext i; simp only [TameTaylorWilesSystems.firstS, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
omit hC in
theorem not_first (k : ℕ) (h : k + 1 < m) : (⟨k + 1, h⟩ : Fin m) ∉ TameTaylorWilesSystems.firstS m (k + 1) := by
  simp [TameTaylorWilesSystems.firstS]

theorem t_in (g : CoefficientReduction Λ J n X →+ CoefficientReduction Λ J n Y) (z : PlaceRankIndex q m) : (𝒬.t J n z : 𝒬.R J n) ∈ CommutingScalarSubring₂ hC g := by
  obtain ⟨j, ⟨k, hk⟩⟩ := z
  cases k with
  | zero =>
    have := prod_in hC g (j, ⟨0, hk⟩)
    simp only at this
    rwa [first_one hk, Finset.prod_singleton] at this
  | succ k =>
    have P1 := prod_in hC g (j, ⟨k + 1, hk⟩)
    simp only at P1
    rw [first_succ k hk, Finset.prod_insert (not_first k hk)] at P1
    have P0 := prod_in hC g (j, ⟨k, by omega⟩)
    simp only at P0
    let u : (𝒬.R J n)ˣ := ∏ i ∈ TameTaylorWilesSystems.firstS m (k + 1), 𝒬.t J n (j, i)
    have hu : (u : 𝒬.R J n) = ∏ i ∈ TameTaylorWilesSystems.firstS m (k + 1), (𝒬.t J n (j, i) : 𝒬.R J n) := Units.coe_prod _ _
    have e1 : (𝒬.t J n (j, ⟨k + 1, hk⟩) : 𝒬.R J n) =
        ((𝒬.t J n (j, ⟨k + 1, hk⟩) : 𝒬.R J n) * u) * ((u⁻¹ : (𝒬.R J n)ˣ) : 𝒬.R J n) := by
      rw [mul_assoc, Units.mul_inv, mul_one]
    rw [e1]
    refine Subring.mul_mem _ (hu ▸ P1) (unit_in hC g u (hu ▸ P0))

theorem t_inv_mem_Sf (g : CoefficientReduction Λ J n X →+ CoefficientReduction Λ J n Y) (z : PlaceRankIndex q m) : (((𝒬.t J n z)⁻¹ : (𝒬.R J n)ˣ) : 𝒬.R J n) ∈ CommutingScalarSubring₂ hC g :=
  unit_in hC g _ (t_in hC g z)

abbrev toQ (v : CoefficientReduction Λ J n X) : X ⧸ (J ^ Λ.κ n • ⊤ : Submodule A X) := v

theorem e_o (a : A) (x : ((𝒞.F n).obj X).V) (z : Z) :
    toQ (e n X (𝒬.o J n a • x) z) = a • toQ (e n X x z) := by
  have h1 : 𝒬.o J n a • x = ((𝒞.F n).map (ModuleCat.ofHom (a • LinearMap.id : X →ₗ[A] X))).hom x := by
    rw [← hC.s n]; exact (𝒞.smul n X a x).symm
  rw [h1, hC.nat]
  show toQ (((moduleReductionFunctor (J ^ Λ.κ n)).map (ModuleCat.ofHom (a • LinearMap.id : X →ₗ[A] X))).hom (e n X x z)) = a • toQ (e n X x z)
  generalize e n X x z = v
  obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective _ (toQ v)
  change _ = v at hw
  subst hw
  rfl

theorem o_in (A₀ : Subring A) (hX : (J ^ Λ.κ n • ⊤ : Submodule A X) = ⊥) (f : X →ₗ[A₀] Y) {a : A} (ha : a ∈ A₀) :
    𝒬.o J n a ∈ CommutingScalarSubring₂ hC (fb A₀ n hX f) := fun x => levelCohomologyMap_eq_of_forall hC _ _ _ fun z => by
  show toQ (e n Y (𝒬.o J n a • LevelCohomologyMap hC n (fb A₀ n hX f) x) z) = toQ (fb A₀ n hX f (e n X (𝒬.o J n a • x) z))
  rw [e_o hC, levelCohomologyMap_spec]
  have h2 : e n X (𝒬.o J n a • x) z = (show CoefficientReduction Λ J n X from a • toQ (e n X x z)) := e_o hC a x z
  rw [h2]
  generalize e n X x z = v
  obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective _ (toQ v)
  change _ = v at hw
  subst hw
  show a • (Submodule.Quotient.mk (f w) : Y ⧸ (J ^ Λ.κ n • ⊤ : Submodule A Y)) = Submodule.Quotient.mk (f (a • w))
  rw [← Submodule.Quotient.mk_smul]
  exact congrArg _ (f.map_smul ⟨a, ha⟩ w).symm

theorem cl_le (A₀ : Subring A) (hX : (J ^ Λ.κ n • ⊤ : Submodule A X) = ⊥) (f : X →ₗ[A₀] Y) :
    OperatorGeneratedSubring 𝒬 J A₀ n ≤ CommutingScalarSubring₂ hC (fb A₀ n hX f) := Subring.closure_le.2 (by
  rintro _ ((((⟨a, ha, rfl⟩ | ⟨i, rfl⟩) | ⟨z, rfl⟩) | ⟨z, rfl⟩) | ⟨z, rfl⟩)
  · exact o_in hC A₀ hX f ha
  · exact op_in hC _ i
  · exact del_in hC _ z
  · exact t_in hC _ z
  · exact t_inv_mem_Sf hC _ z)

theorem levelCohomologyMap_smul_of_mem_closure (A₀ : Subring A) (hX : (J ^ Λ.κ n • ⊤ : Submodule A X) = ⊥) (f : X →ₗ[A₀] Y) {r : 𝒬.R J n}
    (hr : r ∈ OperatorGeneratedSubring 𝒬 J A₀ n) (x) : LevelCohomologyMap hC n (fb A₀ n hX f) (r • x) = r • LevelCohomologyMap hC n (fb A₀ n hX f) x :=
  cl_le hC A₀ hX f hr x
end IntegralDuality.CommutingScalarAction
end
end
section

open CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.HeckeCompatibleInducedMap
open Classicality IntegralDuality.QuotientInducedMap IntegralDuality.EquivariantRingSplitting IntegralDuality.CommutingScalarAction
variable {F : Type} [Field F] [NumberField F] {l q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {m : ℕ}
  {ℋ : Type} [Group ℋ] {𝒬 : GlobalLevelData Λ m ℋ} {A : Type} [CommRing A] {J : Ideal A} {Γ Z : Type} [Group Γ] [MulAction ℋ Z]
  [MulAction Γ Z] {𝒞 : PrimeToPFunctor A Γ U (𝒬.R J)} {e : ∀ n (X : ModuleCat.{0} A), ((𝒞.F n).obj X).V →+ (Z → CoefficientReduction Λ J n X)}
  (hC : IsC 𝒬 J Γ Z 𝒞 e) {n : ℕ}
include hC

theorem hecke_ex (X : ModuleCat.{0} A) (g : NormFunctor.GQ (Λ.w n) m) (Ym : Multiset ℋ)
    (hY : (𝒬.D n).IsDoubleCosetList (NormFunctor.IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)) g Ym) (x : ((𝒞.F n).obj X).V) :
    ∃ x', ∀ z, e n X x' z = (Ym.map fun h => e n X x (h⁻¹ • z)).sum := by
  have := NormFunctor.AntitoneHeckeRelation.finite_heckeQuotient_iwahoriPowerSubgroupPi (w := Λ.w n) (M := l ^ n) g
  have hf := WeylValueOnFunctions.functionOfElement_mem_iwahoriPowerFixed hC n X x
  obtain ⟨x', hx'⟩ := WeylValueOnFunctions.exists_functionOfElement_eq hC n X _
    (NormFunctor.HeckeFixedSubmoduleBasics.heckeOperator_mem_fixedVectors (HeckeValueSums.levelTranslationRep 𝒬 J Z n X) (U := NormFunctor.IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)) (g := g) hf)
  refine ⟨x', fun z => ?_⟩
  have := HeckeValueSums.hecke_translationRep_val_eq_sum (𝒬.D n) (HeckeValueSums.aS 𝒬 J n) (HeckeValueSums.hsS 𝒬 J n) (𝒬.away n) _ g Ym hY
    (NormFunctor.AntitoneHeckeRelation.finite_heckeQuotient_iwahoriPowerSubgroupPi g) (WeylValueOnFunctions.functionOfElement hC n X x) hf z
  rw [show e n X x' z = (WeylValueOnFunctions.functionOfElement hC n X x').val z from rfl, hx']
  exact this

variable {X Y : ModuleCat.{0} A}
theorem Tc_comm_hecke_sum (g : CoefficientReduction Λ J n X →+ CoefficientReduction Λ J n Y) (Ym : Multiset ℋ) (x x' : ((𝒞.F n).obj X).V)
    (y' : ((𝒞.F n).obj Y).V) (hx : ∀ z, e n X x' z = (Ym.map fun h => e n X x (h⁻¹ • z)).sum)
    (hy : ∀ z, e n Y y' z = (Ym.map fun h => e n Y (LevelCohomologyMap hC n g x) (h⁻¹ • z)).sum) : LevelCohomologyMap hC n g x' = y' :=
  levelCohomologyMap_eq_of_forall hC g _ _ fun z => by
    rw [hy, hx, map_multiset_sum, Multiset.map_map]
    exact congrArg Multiset.sum (Multiset.map_congr rfl fun k _ => levelCohomologyMap_spec hC g x _)

theorem Tc_mem_span_smul_top (g : CoefficientReduction Λ J n X →+ CoefficientReduction Λ J n Y) (S : Set (𝒬.R J n)) (hS : S ⊆ CommutingScalarSubring₂ hC g) (v : ((𝒞.F n).obj X).V)
    (hv : v ∈ (Ideal.span S • ⊤ : Submodule (𝒬.R J n) ((𝒞.F n).obj X).V)) :
    LevelCohomologyMap hC n g v ∈ (Ideal.span S • ⊤ : Submodule (𝒬.R J n) ((𝒞.F n).obj Y).V) := by
  have key : ∀ a ∈ Ideal.span S, ∀ w, LevelCohomologyMap hC n g (a • w) ∈ (Ideal.span S • ⊤ : Submodule (𝒬.R J n) ((𝒞.F n).obj Y).V) := by
    intro a ha
    induction ha using Submodule.span_induction with
    | mem x hx => intro w; rw [hS hx w]; exact Submodule.smul_mem_smul (Ideal.subset_span hx) trivial
    | zero => intro w; rw [zero_smul, levelCohomologyMap_zero]; exact zero_mem _
    | add x y _ _ hx hy => intro w; rw [add_smul, levelCohomologyMap_add]; exact add_mem (hx w) (hy w)
    | smul r x _ hx => intro w; rw [smul_eq_mul, mul_comm, mul_smul]; exact hx (r • w)
  exact Submodule.smul_induction_on (p := fun v => LevelCohomologyMap hC n g v ∈ (Ideal.span S • ⊤ : Submodule (𝒬.R J n) ((𝒞.F n).obj Y).V))
    hv (fun a ha w _ => key a ha w) (fun v v' h h' => by rw [levelCohomologyMap_add]; exact add_mem h h')

def IdealQuotientMap (g : CoefficientReduction Λ J n X →+ CoefficientReduction Λ J n Y) (S : Set (𝒬.R J n)) (hS : S ⊆ CommutingScalarSubring₂ hC g) :
    ((𝒞.F n).obj X).V ⧸ (Ideal.span S • ⊤ : Submodule (𝒬.R J n) ((𝒞.F n).obj X).V) →+
      ((𝒞.F n).obj Y).V ⧸ (Ideal.span S • ⊤ : Submodule (𝒬.R J n) ((𝒞.F n).obj Y).V) :=
  QuotientAddGroup.map _ _ (TcH hC g) fun v hv => Tc_mem_span_smul_top hC g S hS v hv

theorem TQ_apply_mk (g : CoefficientReduction Λ J n X →+ CoefficientReduction Λ J n Y) (S : Set (𝒬.R J n)) (hS : S ⊆ CommutingScalarSubring₂ hC g) (x) :
    IdealQuotientMap hC g S hS (Submodule.Quotient.mk x) = Submodule.Quotient.mk (LevelCohomologyMap hC n g x) := rfl
end IntegralDuality.HeckeCompatibleInducedMap


open CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace IntegralDuality.HeckeCompatibleInducedMap
open Classicality IntegralDuality.QuotientInducedMap IntegralDuality.EquivariantRingSplitting IntegralDuality.CommutingScalarAction IntegralDuality.HeckeCompatibleInducedMap
open NormFunctor (diamondEliminationIdeal)
variable {F : Type} [Field F] [NumberField F] {l q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {m : ℕ}
  {ℋ : Type} [Group ℋ] {𝒬 : GlobalLevelData Λ m ℋ} {A : Type} [CommRing A] {J : Ideal A} {Γ Z : Type} [Group Γ] [MulAction ℋ Z]
  [MulAction Γ Z] {𝒞 : PrimeToPFunctor A Γ U (𝒬.R J)} {e : ∀ n (X : ModuleCat.{0} A), ((𝒞.F n).obj X).V →+ (Z → CoefficientReduction Λ J n X)}
  (hC : IsC 𝒬 J Γ Z 𝒞 e) (A₀ : Subring A) {n : ℕ} {P : PlaceRankIndex q m → 𝒬.R J n} (hP : ∀ z, P z ∈ OperatorGeneratedSubring 𝒬 J A₀ n)

abbrev EliminationQuotientFunctor (𝒞 : PrimeToPFunctor A Γ U (𝒬.R J)) (n : ℕ) (P : PlaceRankIndex q m → 𝒬.R J n) : ModuleCat.{0} A ⥤ Rep.{0} (𝒬.R J n) Γ :=
  𝒞.F n ⋙ idealQuotientRepFunctor (diamondEliminationIdeal (𝒬.δ J n) P)

structure Hyp (Df : ModuleCat.{0} A ⥤ Rep.{0} (𝒬.WeylInvariantLevelRing J n) Γ) (s : NormFunctor.WQ q m → ∀ X, ((EliminationQuotientFunctor 𝒞 n P).obj X).V →+ ((EliminationQuotientFunctor 𝒞 n P).obj X).V)
    (i : ∀ X, (Df.obj X).V →+ ((EliminationQuotientFunctor 𝒞 n P).obj X).V) : Prop where
  inj : ∀ X, Function.Injective (i X)
  rng : ∀ X v, v ∈ Set.range (i X) ↔ ∃ x, ∑ w, s w X x = v
  nat : ∀ {X Y} (f : X ⟶ Y) v, i Y ((Df.map f).hom v) = ((EliminationQuotientFunctor 𝒞 n P).map f).hom (i X v)
  rho : ∀ X γ v, i X ((Df.obj X).ρ γ v) = ((EliminationQuotientFunctor 𝒞 n P).obj X).ρ γ (i X v)
  lin : ∀ X (r : 𝒬.WeylInvariantLevelRing J n) v, i X (r • v) = InvariantRing.val _ _ r • i X v
  weylOperator₃ : ∀ σ X (x x' : ((𝒞.F n).obj X).V) (Ym : Multiset ℋ), (𝒬.D n).IsDoubleCosetList (NormFunctor.IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)) (NormFunctor.permElementPi σ) Ym →
    (∀ z, e n X x' z = (Ym.map fun h => e n X x (h⁻¹ • z)).sum) →
    s σ X (Submodule.Quotient.mk x) = Submodule.Quotient.mk x'

variable {X Y W : ModuleCat.{0} A}
include hC hP
theorem gens_sub (hX : (J ^ Λ.κ n • ⊤ : Submodule A X) = ⊥) (f : X →ₗ[A₀] Y) :
    Set.range (fun z => (𝒬.δ J n z : 𝒬.R J n) - 1 - P z) ⊆ CommutingScalarSubring₂ hC (fb A₀ n hX f) := by
  rintro _ ⟨z, rfl⟩
  exact cl_le hC A₀ hX f (Subring.sub_mem _ (Subring.sub_mem _ (del_mem 𝒬 J A₀ n z) (Subring.one_mem _)) (hP z))

def EliminationQuotientMap (hX : (J ^ Λ.κ n • ⊤ : Submodule A X) = ⊥) (f : X →ₗ[A₀] Y) : ((EliminationQuotientFunctor 𝒞 n P).obj X).V →+ ((EliminationQuotientFunctor 𝒞 n P).obj Y).V :=
  IdealQuotientMap hC (fb A₀ n hX f) _ (gens_sub hC A₀ hP hX f)

theorem TE_apply_mk (hX : (J ^ Λ.κ n • ⊤ : Submodule A X) = ⊥) (f : X →ₗ[A₀] Y) (x : ((𝒞.F n).obj X).V) :
    EliminationQuotientMap hC A₀ hP hX f (show ((EliminationQuotientFunctor 𝒞 n P).obj X).V from Submodule.Quotient.mk x) =
      (show ((EliminationQuotientFunctor 𝒞 n P).obj Y).V from Submodule.Quotient.mk (LevelCohomologyMap hC n (fb A₀ n hX f) x)) := rfl

omit hC hP in
theorem eliminationQuotient_exists_mk_eq (v : ((EliminationQuotientFunctor 𝒞 n P).obj X).V) : ∃ x : ((𝒞.F n).obj X).V, (show ((EliminationQuotientFunctor 𝒞 n P).obj X).V from Submodule.Quotient.mk x) = v :=
  Submodule.Quotient.mk_surjective _ v

theorem TE_compatible_s {Df : ModuleCat.{0} A ⥤ Rep.{0} (𝒬.WeylInvariantLevelRing J n) Γ} {s : NormFunctor.WQ q m → ∀ X, ((EliminationQuotientFunctor 𝒞 n P).obj X).V →+ ((EliminationQuotientFunctor 𝒞 n P).obj X).V}
    {i : ∀ X, (Df.obj X).V →+ ((EliminationQuotientFunctor 𝒞 n P).obj X).V} (H : Hyp (e := e) Df s i) (hX : (J ^ Λ.κ n • ⊤ : Submodule A X) = ⊥)
    (f : X →ₗ[A₀] Y) (σ : NormFunctor.WQ q m) (v) : EliminationQuotientMap hC A₀ hP hX f (s σ X v) = s σ Y (EliminationQuotientMap hC A₀ hP hX f v) := by
  obtain ⟨x, rfl⟩ := eliminationQuotient_exists_mk_eq v
  obtain ⟨Ym, hY⟩ := NormFunctor.SphericalDoubleCosets₂.exists_doubleCoset_reps_of_finite (𝒬.D n) (NormFunctor.IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)) (NormFunctor.permElementPi σ) (NormFunctor.AntitoneHeckeRelation.finite_heckeQuotient_iwahoriPowerSubgroupPi _)
  obtain ⟨x₁, h₁⟩ := hecke_ex hC X _ Ym hY x
  obtain ⟨y₁, h₂⟩ := hecke_ex hC Y _ Ym hY (LevelCohomologyMap hC n (fb A₀ n hX f) x)
  rw [H.weylOperator₃ σ X x x₁ Ym hY h₁, TE_apply_mk, TE_apply_mk, H.weylOperator₃ σ Y _ y₁ Ym hY h₂]
  exact congrArg _ (Tc_comm_hecke_sum hC _ Ym x x₁ y₁ h₁ h₂)
end IntegralDuality.HeckeCompatibleInducedMap
end
end
section

open CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.PatchedInducedMapAdditivity
open Classicality IntegralDuality.QuotientInducedMap IntegralDuality.EquivariantRingSplitting IntegralDuality.CommutingScalarAction IntegralDuality.HeckeCompatibleInducedMap IntegralDuality.HeckeCompatibleInducedMap
open NormFunctor (diamondEliminationIdeal)
variable {F : Type} [Field F] [NumberField F] {l q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {m : ℕ}
  {ℋ : Type} [Group ℋ] {𝒬 : GlobalLevelData Λ m ℋ} {A : Type} [CommRing A] {J : Ideal A} {Γ Z : Type} [Group Γ] [MulAction ℋ Z]
  [MulAction Γ Z] {𝒞 : PrimeToPFunctor A Γ U (𝒬.R J)} {e : ∀ n (X : ModuleCat.{0} A), ((𝒞.F n).obj X).V →+ (Z → CoefficientReduction Λ J n X)}
  (hC : IsC 𝒬 J Γ Z 𝒞 e) (A₀ : Subring A) {n : ℕ} {P : PlaceRankIndex q m → 𝒬.R J n} (hP : ∀ z, P z ∈ OperatorGeneratedSubring 𝒬 J A₀ n)
  {X Y W : ModuleCat.{0} A}
include hC hP

theorem TE_restrictScalars (hX : (J ^ Λ.κ n • ⊤ : Submodule A X) = ⊥) (f : X ⟶ Y) (v) :
    EliminationQuotientMap hC A₀ hP hX (f.hom.restrictScalars A₀) v = ((EliminationQuotientFunctor 𝒞 n P).map f).hom v := by
  obtain ⟨x, rfl⟩ := eliminationQuotient_exists_mk_eq v
  rw [TE_apply_mk]
  show (Submodule.Quotient.mk (LevelCohomologyMap hC n (fb A₀ n hX (f.hom.restrictScalars A₀)) x) : ((EliminationQuotientFunctor 𝒞 n P).obj Y).V) =
    Submodule.Quotient.mk (((𝒞.F n).map f).hom x)
  rw [fb_restrictScalars_eq_map, Tc_redF_map]

theorem inducedMap_add₂ (hX : (J ^ Λ.κ n • ⊤ : Submodule A X) = ⊥) (f f' : X →ₗ[A₀] Y) (v) :
    EliminationQuotientMap hC A₀ hP hX (f + f') v = EliminationQuotientMap hC A₀ hP hX f v + EliminationQuotientMap hC A₀ hP hX f' v := by
  obtain ⟨x, rfl⟩ := eliminationQuotient_exists_mk_eq v
  rw [TE_apply_mk, TE_apply_mk, TE_apply_mk]
  show (Submodule.Quotient.mk (LevelCohomologyMap hC n (fb A₀ n hX (f + f')) x) : ((EliminationQuotientFunctor 𝒞 n P).obj Y).V) =
    Submodule.Quotient.mk (LevelCohomologyMap hC n (fb A₀ n hX f) x) + Submodule.Quotient.mk (LevelCohomologyMap hC n (fb A₀ n hX f') x)
  rw [fb_map_add, Tc_add_hom, Submodule.Quotient.mk_add]
  rfl

theorem TE_comp_apply (hX : (J ^ Λ.κ n • ⊤ : Submodule A X) = ⊥) (hY : (J ^ Λ.κ n • ⊤ : Submodule A Y) = ⊥)
    (f : X →ₗ[A₀] Y) (g : Y →ₗ[A₀] W) (v) :
    EliminationQuotientMap hC A₀ hP hX (g ∘ₗ f) v = EliminationQuotientMap hC A₀ hP hY g (EliminationQuotientMap hC A₀ hP hX f v) := by
  obtain ⟨x, rfl⟩ := eliminationQuotient_exists_mk_eq v
  rw [TE_apply_mk, TE_apply_mk, TE_apply_mk]
  show (Submodule.Quotient.mk (LevelCohomologyMap hC n (fb A₀ n hX (g ∘ₗ f)) x) : ((EliminationQuotientFunctor 𝒞 n P).obj W).V) =
    Submodule.Quotient.mk (LevelCohomologyMap hC n (fb A₀ n hY g) (LevelCohomologyMap hC n (fb A₀ n hX f) x))
  rw [fb_map_comp hX hY, Tc_comp_apply]

theorem TE_equivariant (hX : (J ^ Λ.κ n • ⊤ : Submodule A X) = ⊥) (f : X →ₗ[A₀] Y) (γ : Γ) (v) :
    EliminationQuotientMap hC A₀ hP hX f (((EliminationQuotientFunctor 𝒞 n P).obj X).ρ γ v) = ((EliminationQuotientFunctor 𝒞 n P).obj Y).ρ γ (EliminationQuotientMap hC A₀ hP hX f v) := by
  obtain ⟨x, rfl⟩ := eliminationQuotient_exists_mk_eq v
  show EliminationQuotientMap hC A₀ hP hX f (Submodule.Quotient.mk (((𝒞.F n).obj X).ρ γ x)) = _
  rw [TE_apply_mk, TE_apply_mk]
  show (Submodule.Quotient.mk (LevelCohomologyMap hC n (fb A₀ n hX f) (((𝒞.F n).obj X).ρ γ x)) : ((EliminationQuotientFunctor 𝒞 n P).obj Y).V) =
    Submodule.Quotient.mk (((𝒞.F n).obj Y).ρ γ (LevelCohomologyMap hC n (fb A₀ n hX f) x))
  rw [levelCohomologyMap_equivariant]

theorem inducedMap_smul (hX : (J ^ Λ.κ n • ⊤ : Submodule A X) = ⊥) (f : X →ₗ[A₀] Y) {r : 𝒬.R J n} (hr : r ∈ OperatorGeneratedSubring 𝒬 J A₀ n) (v) :
    EliminationQuotientMap hC A₀ hP hX f (r • v) = r • EliminationQuotientMap hC A₀ hP hX f v := by
  obtain ⟨x, rfl⟩ := eliminationQuotient_exists_mk_eq v
  show EliminationQuotientMap hC A₀ hP hX f (Submodule.Quotient.mk (r • x)) = _
  rw [TE_apply_mk, TE_apply_mk]
  show (Submodule.Quotient.mk (LevelCohomologyMap hC n (fb A₀ n hX f) (r • x)) : ((EliminationQuotientFunctor 𝒞 n P).obj Y).V) =
    r • Submodule.Quotient.mk (LevelCohomologyMap hC n (fb A₀ n hX f) x)
  rw [levelCohomologyMap_smul_of_mem_closure hC A₀ hX f hr, Submodule.Quotient.mk_smul]
  rfl
end IntegralDuality.PatchedInducedMapAdditivity


open CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace IntegralDuality.PatchedInducedMapAdditivity
open Classicality IntegralDuality.QuotientInducedMap IntegralDuality.EquivariantRingSplitting IntegralDuality.CommutingScalarAction IntegralDuality.HeckeCompatibleInducedMap IntegralDuality.HeckeCompatibleInducedMap IntegralDuality.PatchedInducedMapAdditivity
open NormFunctor (diamondEliminationIdeal)
variable {F : Type} [Field F] [NumberField F] {l q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {m : ℕ}
  {ℋ : Type} [Group ℋ] {𝒬 : GlobalLevelData Λ m ℋ} {A : Type} [CommRing A] {J : Ideal A} {Γ Z : Type} [Group Γ] [MulAction ℋ Z]
  [MulAction Γ Z] {𝒞 : PrimeToPFunctor A Γ U (𝒬.R J)} {e : ∀ n (X : ModuleCat.{0} A), ((𝒞.F n).obj X).V →+ (Z → CoefficientReduction Λ J n X)}
  (hC : IsC 𝒬 J Γ Z 𝒞 e) (A₀ : Subring A) {n : ℕ} {P : PlaceRankIndex q m → 𝒬.R J n} (hP : ∀ z, P z ∈ OperatorGeneratedSubring 𝒬 J A₀ n)
  {Df : ModuleCat.{0} A ⥤ Rep.{0} (𝒬.WeylInvariantLevelRing J n) Γ} {s : NormFunctor.WQ q m → ∀ X, ((EliminationQuotientFunctor 𝒞 n P).obj X).V →+ ((EliminationQuotientFunctor 𝒞 n P).obj X).V}
  {i : ∀ X, (Df.obj X).V →+ ((EliminationQuotientFunctor 𝒞 n P).obj X).V} (H : Hyp (e := e) Df s i)
  {X Y W : ModuleCat.{0} A}
include hC hP H

theorem TE_mem_range (hX : (J ^ Λ.κ n • ⊤ : Submodule A X) = ⊥) (f : X →ₗ[A₀] Y) (v : (Df.obj X).V) :
    EliminationQuotientMap hC A₀ hP hX f (i X v) ∈ Set.range (i Y) := by
  obtain ⟨x, hx⟩ := (H.rng X (i X v)).1 ⟨v, rfl⟩
  rw [← hx, map_sum]
  exact (H.rng Y _).2 ⟨EliminationQuotientMap hC A₀ hP hX f x, Finset.sum_congr rfl fun σ _ => (TE_compatible_s hC A₀ hP H hX f σ x).symm⟩

def DescendedMap (hX : (J ^ Λ.κ n • ⊤ : Submodule A X) = ⊥) (f : X →ₗ[A₀] Y) (v : (Df.obj X).V) : (Df.obj Y).V :=
  Classical.choose (TE_mem_range hC A₀ hP H hX f v)

theorem i_Dm_eq_TE (hX : (J ^ Λ.κ n • ⊤ : Submodule A X) = ⊥) (f : X →ₗ[A₀] Y) (v : (Df.obj X).V) :
    i Y (DescendedMap hC A₀ hP H hX f v) = EliminationQuotientMap hC A₀ hP hX f (i X v) := Classical.choose_spec (TE_mem_range hC A₀ hP H hX f v)

theorem descendedMap_eq (hX : (J ^ Λ.κ n • ⊤ : Submodule A X) = ⊥) (f : X →ₗ[A₀] Y) (v : (Df.obj X).V) (w : (Df.obj Y).V)
    (h : i Y w = EliminationQuotientMap hC A₀ hP hX f (i X v)) : DescendedMap hC A₀ hP H hX f v = w :=
  H.inj Y ((i_Dm_eq_TE hC A₀ hP H hX f v).trans h.symm)

def PatchedAdditiveMap (hX : (J ^ Λ.κ n • ⊤ : Submodule A X) = ⊥) (f : X →ₗ[A₀] Y) : (Df.obj X).V →+ (Df.obj Y).V where
  toFun := DescendedMap hC A₀ hP H hX f
  map_zero' := descendedMap_eq hC A₀ hP H hX f _ _ (by rw [map_zero, map_zero, map_zero])
  map_add' v v' := descendedMap_eq hC A₀ hP H hX f _ _ (by rw [map_add, map_add, map_add, i_Dm_eq_TE, i_Dm_eq_TE])

theorem patchedAdditiveMap_apply (hX : (J ^ Λ.κ n • ⊤ : Submodule A X) = ⊥) (f : X →ₗ[A₀] Y) (v) :
    PatchedAdditiveMap hC A₀ hP H hX f v = DescendedMap hC A₀ hP H hX f v := rfl

theorem level : ∃ φ : ∀ (X Y : ModuleCat.{0} A), (X →ₗ[A₀] Y) → ((Df.obj X).V →+ (Df.obj Y).V),
    ∀ (X Y W : ModuleCat.{0} A), (J ^ Λ.κ n • ⊤ : Submodule A X) = ⊥ → (J ^ Λ.κ n • ⊤ : Submodule A Y) = ⊥ →
    (J ^ Λ.κ n • ⊤ : Submodule A W) = ⊥ → (∀ (f : X ⟶ Y) v, φ X Y (f.hom.restrictScalars A₀) v = (Df.map f).hom v) ∧
    (∀ f g v, φ X Y (f + g) v = φ X Y f v + φ X Y g v) ∧ (∀ f g v, φ X W (g ∘ₗ f) v = φ Y W g (φ X Y f v)) ∧
    (∀ f γ v, φ X Y f ((Df.obj X).ρ γ v) = (Df.obj Y).ρ γ (φ X Y f v)) ∧
    ∀ f, ∀ r ∈ 𝒬.sub J A₀ n, ∀ v, φ X Y f (r • v) = r • φ X Y f v := by
  refine ⟨fun X Y f => if hX : (J ^ Λ.κ n • ⊤ : Submodule A X) = ⊥ then PatchedAdditiveMap hC A₀ hP H hX f else 0,
    fun X Y W hX hY hW => ?_⟩
  simp only [dif_pos hX, dif_pos hY]
  refine ⟨fun f v => ?_, fun f g v => ?_, fun f g v => ?_, fun f γ v => ?_, fun f r hr v => ?_⟩
  · exact descendedMap_eq hC A₀ hP H hX _ v _ (by rw [H.nat, TE_restrictScalars])
  · exact descendedMap_eq hC A₀ hP H hX _ v _ (by rw [map_add, patchedAdditiveMap_apply, patchedAdditiveMap_apply, i_Dm_eq_TE, i_Dm_eq_TE, inducedMap_add₂])
  · exact descendedMap_eq hC A₀ hP H hX _ v _ (by rw [patchedAdditiveMap_apply, patchedAdditiveMap_apply, i_Dm_eq_TE, i_Dm_eq_TE, TE_comp_apply hC A₀ hP hX hY])
  · exact descendedMap_eq hC A₀ hP H hX _ _ _ (by rw [H.rho, patchedAdditiveMap_apply, i_Dm_eq_TE, H.rho, TE_equivariant])
  · have hr' : InvariantRing.val _ _ r ∈ OperatorGeneratedSubring 𝒬 J A₀ n := hr
    exact descendedMap_eq hC A₀ hP H hX _ _ _ (by
      show i Y (r • DescendedMap hC A₀ hP H hX f v) = EliminationQuotientMap hC A₀ hP hX f (i X (r • v))
      rw [H.lin, H.lin, i_Dm_eq_TE, inducedMap_smul hC A₀ hP hX f hr'])
end IntegralDuality.PatchedInducedMapAdditivity
end
end
section

open CategoryTheory MvPolynomial
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.QuotientFunctorTransport
open Classicality IntegralDuality.QuotientInducedMap IntegralDuality.EquivariantRingSplitting IntegralDuality.CommutingScalarAction IntegralDuality.HeckeCompatibleInducedMap IntegralDuality.HeckeCompatibleInducedMap IntegralDuality.PatchedInducedMapAdditivity IntegralDuality.PatchedInducedMapAdditivity
open NormFunctor (diamondEliminationIdeal)
section fam
variable {F : Type} [Field F] [NumberField F] {l q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {m : ℕ}
  {ℋ : Type} [Group ℋ] (𝒬 : GlobalLevelData Λ m ℋ) {A O : Type} [CommRing A] [CommRing O] [Algebra O A] (J : Ideal A)
  (A₀ : Subring A) (n : ℕ)
theorem zpow_mem (u : (𝒬.R J n)ˣ) (h : (u : 𝒬.R J n) ∈ OperatorGeneratedSubring 𝒬 J A₀ n) (h' : ((u⁻¹ : (𝒬.R J n)ˣ) : 𝒬.R J n) ∈ OperatorGeneratedSubring 𝒬 J A₀ n)
    (k : ℤ) : ((u ^ k : (𝒬.R J n)ˣ) : 𝒬.R J n) ∈ OperatorGeneratedSubring 𝒬 J A₀ n := by
  induction k using Int.induction_on with
  | zero => rw [zpow_zero, Units.val_one]; exact Subring.one_mem _
  | succ i ih => rw [zpow_add_one, Units.val_mul]; exact Subring.mul_mem _ ih h
  | pred i ih => rw [zpow_sub_one, Units.val_mul]; exact Subring.mul_mem _ ih h'

theorem laurent_image_mem_closure (hO : ∀ o, algebraMap O A o ∈ A₀) (x : LaurentRingAtQ O q m) : 𝒬.laurentToHecke J n x ∈ OperatorGeneratedSubring 𝒬 J A₀ n := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => rw [map_zero]; exact Subring.zero_mem _
  | add x y hx hy => rw [map_add]; exact Subring.add_mem _ hx hy
  | single e o =>
    have : 𝒬.laurentToHecke J n (AddMonoidAlgebra.single e o) =
        𝒬.o J n (algebraMap O A o) * ((∏ z, 𝒬.t J n z ^ e z : (𝒬.R J n)ˣ) : 𝒬.R J n) :=
      AddMonoidAlgebra.liftNC_single _ _ _ _
    rw [this, Units.coe_prod]
    exact Subring.mul_mem _ (o_mem 𝒬 J A₀ n (hO o)) (Subring.prod_mem _ fun z _ =>
      zpow_mem 𝒬 J A₀ n _ (t_mem 𝒬 J A₀ n z) (t_inv_mem_Cl 𝒬 J A₀ n z) _)

theorem fam_mem {h : ℕ} (η : Fin h → A) (c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m) (hη : ∀ a, η a ∈ A₀)
    (hO : ∀ o, algebraMap O A o ∈ A₀) (z : PlaceRankIndex q m) : 𝒬.P J η c n z ∈ OperatorGeneratedSubring 𝒬 J A₀ n :=
  Subring.sum_mem _ fun a _ => Subring.mul_mem _ (o_mem 𝒬 J A₀ n (hη a)) (laurent_image_mem_closure 𝒬 J A₀ n hO _)
end fam

section wrap
variable {F : Type} [Field F] [NumberField F] {l q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {m : ℕ}
  {ℋ : Type} [Group ℋ] {𝒬 : GlobalLevelData Λ m ℋ} {A : Type} [CommRing A] {J : Ideal A} {Γ Z : Type} [Group Γ] [MulAction ℋ Z]
  [MulAction Γ Z] {𝒞 : PrimeToPFunctor A Γ U (𝒬.R J)} {e : ∀ n (X : ModuleCat.{0} A), ((𝒞.F n).obj X).V →+ (Z → CoefficientReduction Λ J n X)}
  (hC : IsC 𝒬 J Γ Z 𝒞 e) (A₀ : Subring A) {n : ℕ} {P : PlaceRankIndex q m → 𝒬.R J n} (hP : ∀ z, P z ∈ OperatorGeneratedSubring 𝒬 J A₀ n)
include hC hP
theorem wrap (Ef : ModuleCat.{0} A ⥤ Rep.{0} (𝒬.R J n) Γ) (hF : Ef = 𝒞.F n ⋙ idealQuotientRepFunctor (diamondEliminationIdeal (𝒬.δ J n) P))
    (Df : ModuleCat.{0} A ⥤ Rep.{0} (𝒬.WeylInvariantLevelRing J n) Γ) (s : NormFunctor.WQ q m → ∀ X, (Ef.obj X).V →+ (Ef.obj X).V)
    (i : ∀ X, (Df.obj X).V →+ (Ef.obj X).V) (inj : ∀ X, Function.Injective (i X))
    (rng : ∀ X v, v ∈ Set.range (i X) ↔ ∃ x, ∑ w, s w X x = v)
    (nat : ∀ {X Y} (f : X ⟶ Y) v, i Y ((Df.map f).hom v) = (Ef.map f).hom (i X v))
    (rho : ∀ X γ v, i X ((Df.obj X).ρ γ v) = (Ef.obj X).ρ γ (i X v))
    (lin : ∀ X (r : 𝒬.WeylInvariantLevelRing J n) v, i X (r • v) = InvariantRing.val _ _ r • i X v)
    (hEq : ∀ X, (((𝒞.F n).obj X).V ⧸ (diamondEliminationIdeal (𝒬.δ J n) P • ⊤ : Submodule (𝒬.R J n) ((𝒞.F n).obj X).V)) = (Ef.obj X).V)
    (weylOperator₃ : ∀ σ X (x x' : ((𝒞.F n).obj X).V) (Ym : Multiset ℋ),
      (𝒬.D n).IsDoubleCosetList (NormFunctor.IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)) (NormFunctor.permElementPi σ) Ym → (∀ z, e n X x' z = (Ym.map fun h => e n X x (h⁻¹ • z)).sum) →
      s σ X (cast (hEq X) (Submodule.Quotient.mk x)) = cast (hEq X) (Submodule.Quotient.mk x')) :
    ∃ φ : ∀ (X Y : ModuleCat.{0} A), (X →ₗ[A₀] Y) → ((Df.obj X).V →+ (Df.obj Y).V),
    ∀ (X Y W : ModuleCat.{0} A), (J ^ Λ.κ n • ⊤ : Submodule A X) = ⊥ → (J ^ Λ.κ n • ⊤ : Submodule A Y) = ⊥ →
    (J ^ Λ.κ n • ⊤ : Submodule A W) = ⊥ → (∀ (f : X ⟶ Y) v, φ X Y (f.hom.restrictScalars A₀) v = (Df.map f).hom v) ∧
    (∀ f g v, φ X Y (f + g) v = φ X Y f v + φ X Y g v) ∧ (∀ f g v, φ X W (g ∘ₗ f) v = φ Y W g (φ X Y f v)) ∧
    (∀ f γ v, φ X Y f ((Df.obj X).ρ γ v) = (Df.obj Y).ρ γ (φ X Y f v)) ∧
    ∀ f, ∀ r ∈ 𝒬.sub J A₀ n, ∀ v, φ X Y f (r • v) = r • φ X Y f v := by
  subst hF
  refine level hC A₀ hP (s := s) (i := i) ⟨inj, rng, nat, rho, lin, fun σ X x x' Ym hY h => ?_⟩
  have := weylOperator₃ σ X x x' Ym hY h
  exact this
end wrap
end IntegralDuality.QuotientFunctorTransport


open CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace IntegralDuality.QuotientFunctorTransport
open Classicality IntegralDuality.EquivariantRingSplitting IntegralDuality.EquivariantRingSplitting IntegralDuality.QuotientFunctorTransport

theorem main : Classicality.T.NormsNatural := by
  intro O A Γ F ℋ Z _ _ _ _ _ _ _ _ _ l q m h U Λ 𝒬 J η c Pk A₀ hη hO
  have hs : ∀ n a, InvariantRing.val _ _ (Pk.𝒟.s n a) = 𝒬.o J n a := fun n a => by
    rw [Pk.hD.hs, Pk.hE.s, Pk.hC.s]
  refine ⟨?_, fun σ y hy => spl 𝒬 J A₀ y hy (fun n => Pk.𝒟.s n) hs σ⟩
  have key := fun n => wrap Pk.hC A₀ (fam_mem 𝒬 J A₀ n η c hη hO) (Pk.ℰ.F n) (Pk.hE.F n) (Pk.𝒟.F n) (Pk.s n) (Pk.i n)
    (Pk.hD.inj n) (Pk.hD.rng n) (Pk.hD.nat n) (Pk.hD.rho n) (Pk.hD.lin n) (fun X => by rw [Pk.hE.F n]; rfl)
    (fun σ X x x' Ym hY hx => Pk.weylOperator₃ n σ X x x' Ym hY hx)
  choose φ hφ using key
  have hI : ∀ n, Pk.𝒟.I ^ Pk.𝒟.κ n = J ^ Λ.κ n := fun n => by
    rw [Pk.hD.I, Pk.hE.I, Pk.hC.I, Pk.hD.κ, Pk.hE.κ, Pk.hC.κ]
  refine ⟨φ, ⟨fun n a ha => ?_, fun n X Y W hX hY hW => ?_⟩⟩
  · show InvariantRing.val _ _ (Pk.𝒟.s n a) ∈ OperatorGeneratedSubring 𝒬 J A₀ n
    rw [hs]; exact o_mem 𝒬 J A₀ n ha
  · rw [hI n] at hX hY hW
    exact hφ n X Y W hX hY hW
end IntegralDuality.QuotientFunctorTransport
end
end
section

namespace IntegralDuality

theorem natQ : Classicality.T.NormsNatural := QuotientFunctorTransport.main

end IntegralDuality

end

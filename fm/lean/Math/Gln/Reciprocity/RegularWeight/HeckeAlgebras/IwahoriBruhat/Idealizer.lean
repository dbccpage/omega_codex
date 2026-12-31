import Gln.Reciprocity.RegularWeight.AutomorphicForms.CohomologyVanishing.AboveDimension
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriBruhat.MonomialMatrices
section

open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace DoubleCosetIndicator
open EichlerShimuraIwahori.IwahoriHeckeStatements CentralSphericalIdealizer DoubleCosetElementConvolution OrbitElementInduction
variable {G : Type} [Group G] {I : Subgroup G} {S : Subalgebra ℚ (MonoidAlgebra ℚ G)}

theorem ind_apply (s w : G) : doubleCosetIndicator₃ (A := ℚ) I s w = if ∃ a ∈ I, ∃ b ∈ I, w = a * s * b then 1 else 0 := rfl

theorem ind_self (s : G) {a b : G} (ha : a ∈ I) (hb : b ∈ I) : doubleCosetIndicator₃ (A := ℚ) I s (a * s * b) = 1 := by
  rw [ind_apply]; exact if_pos ⟨a, ha, b, hb, rfl⟩

theorem doubleCosetSum_eq_cosetSumElement (g : G) : RationalDoubleCosetSum I g = cosetSumElement I (doubleCosetIndicator₃ (A := ℚ) I g) := (cosetSumElement_indicator g).symm

theorem gd_cosetSumElement (hI : HasFiniteDoubleCosets I) (hD : ∀ g, Gd I S (RationalDoubleCosetSum I g)) (T : Finset G) : ∀ f : G → ℚ,
    (∀ a ∈ I, ∀ b ∈ I, ∀ x, f (a * x * b) = f x) →
    (∀ x, f x ≠ 0 → ∃ s ∈ T, ∃ a ∈ I, ∃ b ∈ I, x = a * s * b) → Gd I S (cosetSumElement I f) := by
  induction T using Finset.induction_on with
  | empty =>
    intro f _ hs
    have : f = 0 := funext fun x => by
      by_contra h
      obtain ⟨s, hs, _⟩ := hs x h
      simp at hs
    rw [this]
    have e : cosetSumElement I (0 : G → ℚ) = 0 := by simp [cosetSumElement]
    rw [e]; exact memModIdeal_zero
  | insert s T hsT ih =>
    intro f hb hsup
    have hind : GoodK I (doubleCosetIndicator₃ (A := ℚ) I s) := good_ind s
    set f' : G → ℚ := f - f s • doubleCosetIndicator₃ (A := ℚ) I s with hf'
    have hbi : ∀ a ∈ I, ∀ b ∈ I, ∀ x, f' (a * x * b) = f' x := by
      intro a ha b hb' x
      simp only [f', Pi.sub_apply, Pi.smul_apply, hb a ha b hb' x, hind.1 a ha b hb' x]
    have hsup' : ∀ x, f' x ≠ 0 → ∃ t ∈ T, ∃ a ∈ I, ∃ b ∈ I, x = a * t * b := by
      intro x hx
      by_cases hxs : ∃ a ∈ I, ∃ b ∈ I, x = a * s * b
      · exfalso; apply hx
        obtain ⟨a, ha, b, hb', rfl⟩ := hxs
        simp only [f', Pi.sub_apply, Pi.smul_apply, hb a ha b hb' s, ind_self s ha hb', smul_eq_mul, mul_one, sub_self]
      · have hfx : f x ≠ 0 := by
          intro h0; apply hx
          simp only [f', Pi.sub_apply, Pi.smul_apply, h0, ind_apply, if_neg hxs, smul_zero, sub_zero]
        obtain ⟨t, ht, rest⟩ := hsup x hfx
        rcases Finset.mem_insert.1 ht with rfl | ht
        · exact absurd rest hxs
        · exact ⟨t, ht, rest⟩
    have hg' : GoodK I f' := ⟨hbi, T, hsup'⟩
    have e : cosetSumElement I f = cosetSumElement I f' + f s • RationalDoubleCosetSum I s := by
      rw [doubleCosetSum_eq_cosetSumElement, ← cosetSumElement_smul, ← cosetSumElement_add hI hg' (good_smul _ hind)]
      congr 1; funext x; simp [f']
    rw [e]; exact memModIdeal_add (ih f' hbi hsup') (memModIdeal_smul _ (hD s))

theorem memModIdeal_of_mem_hecke (hI : HasFiniteDoubleCosets I) (hD : ∀ g, Gd I S (RationalDoubleCosetSum I g)) {y : MonoidAlgebra ℚ G}
    (hy : y ∈ (ArithmeticGroupCohomology.Level.triv ℚ I).hecke) : Gd I S y := by
  obtain ⟨h1, T, hT⟩ := good_fOf hy
  exact memModIdeal_congr (gd_cosetSumElement hI hD T _ h1 hT) (sub_cosetSumElement_mem_ideal y)

theorem ind_nonneg (s w : G) : 0 ≤ doubleCosetIndicator₃ (A := ℚ) I s w := by
  rw [ind_apply]; split_ifs <;> norm_num

theorem gl (hI : HasFiniteDoubleCosets I) (hc : ∀ f g : G → ℚ, GoodK I f → GoodK I g → GoodK I (cosetKernelConvolution₂ I f g)) {x y z : G}
    (h : ∀ a ∈ I, ∃ b ∈ I, ∃ b' ∈ I, x * a * y = b * z * b') :
    ∃ c : ℚ, c ≠ 0 ∧ RationalDoubleCosetSum I x * RationalDoubleCosetSum I y - c • RationalDoubleCosetSum I z ∈ (ArithmeticGroupCohomology.Level.triv ℚ I).ideal := by
  set F := cosetKernelConvolution₂ I (doubleCosetIndicator₃ (A := ℚ) I x) (doubleCosetIndicator₃ (A := ℚ) I y) with hFdef
  have hF : GoodK I F := hc _ _ (good_ind x) (good_ind y)
  have hFe : F = F z • doubleCosetIndicator₃ (A := ℚ) I z := by
    funext w
    by_cases hw : ∃ a ∈ I, ∃ b ∈ I, w = a * z * b
    · obtain ⟨a, ha, b, hb, rfl⟩ := hw
      rw [Pi.smul_apply, hF.1 a ha b hb z, ind_self z ha hb, smul_eq_mul, mul_one]
    · rw [Pi.smul_apply, ind_apply, if_neg hw, smul_zero]
      refine finsum_eq_zero_of_forall_eq_zero fun u => ?_
      by_contra hne
      have h1 := left_ne_zero_of_mul hne
      have h2 := right_ne_zero_of_mul hne
      rw [ind_apply] at h1 h2
      obtain ⟨a, ha, b, hb, e1⟩ : ∃ a ∈ I, ∃ b ∈ I, Quotient.out u = a * x * b := by
        by_contra hh; exact h1 (if_neg hh)
      obtain ⟨a', ha', b', hb', e2⟩ : ∃ a ∈ I, ∃ b ∈ I, (Quotient.out u)⁻¹ * w = a * y * b := by
        by_contra hh; exact h2 (if_neg hh)
      obtain ⟨d, hd, d', hd', e3⟩ := h (b * a') (I.mul_mem hb ha')
      apply hw
      refine ⟨a * d, I.mul_mem ha hd, d' * b', I.mul_mem hd' hb', ?_⟩
      have : w = Quotient.out u * ((Quotient.out u)⁻¹ * w) := by group
      rw [this, e2, e1]
      calc a * x * b * (a' * y * b') = a * (x * (b * a') * y) * b' := by group
        _ = a * (d * z * d') * b' := by rw [e3]
        _ = a * d * z * (d' * b') := by group
  have hxy : F (x * y) = F z := by
    obtain ⟨d, hd, d', hd', e3⟩ := h 1 I.one_mem
    rw [mul_one] at e3
    rw [e3, hF.1 d hd d' hd' z]
  have hpos : 1 ≤ F (x * y) := by
    rw [hFdef, cosetKernelConvolution₂]
    have hfin : (Function.support fun u : G ⧸ I =>
        doubleCosetIndicator₃ (A := ℚ) I x (Quotient.out u) * doubleCosetIndicator₃ (A := ℚ) I y ((Quotient.out u)⁻¹ * (x * y))).Finite :=
      (supp_fin hI (good_ind (I := I) x)).subset fun u hu => left_ne_zero_of_mul hu
    refine le_trans ?_ (single_le_finsum ((x : G) : G ⧸ I) hfin fun u =>
      mul_nonneg (ind_nonneg _ _) (ind_nonneg _ _))
    obtain ⟨hh, ehh⟩ := QuotientGroup.mk_out_eq_mul I x
    have e4 : (x * hh)⁻¹ * (x * y) = (hh : G)⁻¹ * y * 1 := by group
    have e5 : x * (hh : G) = 1 * x * hh := by group
    rw [ehh, e4, e5, ind_self x I.one_mem hh.2, ind_self y (I.inv_mem hh.2) I.one_mem, mul_one]
  refine ⟨F z, by rw [← hxy]; linarith, ?_⟩
  have h1 := cosetSumElement_convolution_sub_mul_mem hI (good_ind (I := I) x) (good_ind (I := I) y)
  rw [← hFdef, ← doubleCosetSum_eq_cosetSumElement, ← doubleCosetSum_eq_cosetSumElement] at h1
  have h2 : cosetSumElement I F = F z • RationalDoubleCosetSum I z := by
    conv_lhs => rw [hFe]
    rw [cosetSumElement_smul, doubleCosetSum_eq_cosetSumElement]
  rw [h2] at h1
  have := Submodule.neg_mem _ h1
  rwa [neg_sub] at this

end DoubleCosetIndicator
end Classicality

open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace DoubleCosetConvolution
open EichlerShimuraIwahori.IwahoriHeckeStatements CentralSphericalIdealizer DoubleCosetElementConvolution OrbitElementInduction DoubleCosetIndicator
variable {G : Type} [Group G] {I : Subgroup G} {S : Subalgebra ℚ (MonoidAlgebra ℚ G)}

theorem doubleCosetSum_mem_hecke (hI : HasFiniteDoubleCosets I) (g : G) : RationalDoubleCosetSum I g ∈ (ArithmeticGroupCohomology.Level.triv ℚ I).hecke := by
  rw [doubleCosetSum_eq_cosetSumElement]; exact cosetSumElement_mem_hecke hI (good_ind g)

theorem doubleCosetSum_mul_right (x : G) {a : G} (ha : a ∈ I) : RationalDoubleCosetSum I (x * a) = RationalDoubleCosetSum I x := by
  show ArithmeticGroupCohomology.dbl ℚ (MonoidHom.id G) I (x * a) = ArithmeticGroupCohomology.dbl ℚ (MonoidHom.id G) I x
  unfold ArithmeticGroupCohomology.dbl
  rw [show ((x * a : G) : G ⧸ I) = (x : G ⧸ I) from QuotientGroup.eq.2 (by simpa using ha)]

theorem doubleCosetSum_mul_left (x : G) {a : G} (ha : a ∈ I) : RationalDoubleCosetSum I (a * x) = RationalDoubleCosetSum I x := by
  show ArithmeticGroupCohomology.dbl ℚ (MonoidHom.id G) I (a * x) = ArithmeticGroupCohomology.dbl ℚ (MonoidHom.id G) I x
  unfold ArithmeticGroupCohomology.dbl
  rw [show ((a * x : G) : G ⧸ I) = (⟨a, ha⟩ : I) • (x : G ⧸ I) from rfl, MulAction.orbit_smul]

theorem memModIdeal_doubleCosetSum_of_mul_congr (hI : HasFiniteDoubleCosets I) {x y z : G} {c : ℚ} (hc : c ≠ 0)
    (e : RationalDoubleCosetSum I x * RationalDoubleCosetSum I y - c • RationalDoubleCosetSum I z ∈ (ArithmeticGroupCohomology.Level.triv ℚ I).ideal) (hx : Gd I S (RationalDoubleCosetSum I x)) (hy : Gd I S (RationalDoubleCosetSum I y)) :
    Gd I S (RationalDoubleCosetSum I z) := by
  refine memModIdeal_congr (memModIdeal_smul c⁻¹ (memModIdeal_mul hx hy (doubleCosetSum_mem_hecke hI y))) ?_
  have e2 : RationalDoubleCosetSum I z - c⁻¹ • (RationalDoubleCosetSum I x * RationalDoubleCosetSum I y) = (-c⁻¹) • (RationalDoubleCosetSum I x * RationalDoubleCosetSum I y - c • RationalDoubleCosetSum I z) := by
    rw [smul_sub, smul_smul, neg_mul, inv_mul_cancel₀ hc, neg_smul, neg_smul, one_smul, sub_neg_eq_add]; abel
  rw [e2]; exact smul_mem_id _ e

variable (hI : HasFiniteDoubleCosets I) (hc : ∀ f g : G → ℚ, GoodK I f → GoodK I g → GoodK I (cosetKernelConvolution₂ I f g))
include hI hc

theorem st_rho {x ρ : G} (hρ : ∀ a ∈ I, ρ⁻¹ * a * ρ ∈ I) (hx : Gd I S (RationalDoubleCosetSum I x)) (hr : Gd I S (RationalDoubleCosetSum I ρ)) :
    Gd I S (RationalDoubleCosetSum I (x * ρ)) := by
  obtain ⟨c, hc0, e⟩ := gl hI hc (x := x) (y := ρ) (z := x * ρ) fun a ha =>
    ⟨1, I.one_mem, ρ⁻¹ * a * ρ, hρ a ha, by group⟩
  exact memModIdeal_doubleCosetSum_of_mul_congr hI hc0 e hx hr

theorem st_inv {k ρ : G} (hρ : ∀ a ∈ I, ρ * a * ρ⁻¹ ∈ I) (hk : Gd I S (RationalDoubleCosetSum I k)) {E : MonoidAlgebra ℚ G}
    (hE : Gd I S E) (hEm : E ∈ (ArithmeticGroupCohomology.Level.triv ℚ I).hecke) (hEh : E * RationalDoubleCosetSum I (k * ρ) - 1 ∈ (ArithmeticGroupCohomology.Level.triv ℚ I).ideal) :
    Gd I S (RationalDoubleCosetSum I ρ⁻¹) := by
  obtain ⟨c, hc0, e⟩ := gl hI hc (x := k * ρ) (y := ρ⁻¹) (z := k) fun a ha =>
    ⟨1, I.one_mem, ρ * a * ρ⁻¹, hρ a ha, by group⟩
  refine memModIdeal_congr (memModIdeal_smul c (memModIdeal_mul hE hk (doubleCosetSum_mem_hecke hI k))) ?_
  have h1 := doubleCosetSum_mem_hecke hI ρ⁻¹ _ hEh
  have h2 := Ideal.mul_mem_left _ E e
  rw [show RationalDoubleCosetSum I ρ⁻¹ - c • (E * RationalDoubleCosetSum I k) = -((E * RationalDoubleCosetSum I (k * ρ) - 1) * RationalDoubleCosetSum I ρ⁻¹) + E * (RationalDoubleCosetSum I (k * ρ) * RationalDoubleCosetSum I ρ⁻¹ - c • RationalDoubleCosetSum I k) by
    rw [mul_sub, mul_smul_comm, sub_mul, one_mul]; noncomm_ring]
  exact add_mem (Submodule.neg_mem _ h1) h2

theorem st_s {x s : G} (hss : s * s = 1) {U : Set G} (hU : ∀ a ∈ I, ∃ u ∈ U, ∃ h ∈ I, a * s = u * s * h)
    {E : MonoidAlgebra ℚ G} (hE : Gd I S E) (hEm : E ∈ (ArithmeticGroupCohomology.Level.triv ℚ I).hecke)
    (hEs : RationalDoubleCosetSum I s * E - 1 ∈ (ArithmeticGroupCohomology.Level.triv ℚ I).ideal) (hs : Gd I S (RationalDoubleCosetSum I s))
    (hd : (∀ u ∈ U, x * u * x⁻¹ ∈ I) ∨ ∀ u ∈ U, (x * s) * u * (x * s)⁻¹ ∈ I) (hx : Gd I S (RationalDoubleCosetSum I x)) :
    Gd I S (RationalDoubleCosetSum I (x * s)) := by
  rcases hd with hA | hB
  · obtain ⟨c, hc0, e⟩ := gl hI hc (x := x) (y := s) (z := x * s) fun a ha => by
      obtain ⟨u, hu, h, hh, e⟩ := hU a ha
      exact ⟨x * u * x⁻¹, hA u hu, h, hh, by rw [mul_assoc x a s, e]; group⟩
    exact memModIdeal_doubleCosetSum_of_mul_congr hI hc0 e hx hs
  · obtain ⟨c, hc0, e⟩ := gl hI hc (x := x * s) (y := s) (z := x) fun a ha => by
      obtain ⟨u, hu, h, hh, e⟩ := hU a ha
      refine ⟨(x * s) * u * (x * s)⁻¹, hB u hu, h, hh, ?_⟩
      calc x * s * a * s = x * s * (a * s) := by group
        _ = x * s * (u * s * h) := by rw [e]
        _ = (x * s) * u * (x * s)⁻¹ * x * (s * s) * h := by group
        _ = _ := by rw [hss, mul_one]
    refine memModIdeal_congr (memModIdeal_smul c (memModIdeal_mul hx hE hEm)) ?_
    have h1 := Ideal.mul_mem_left _ (RationalDoubleCosetSum I (x * s)) hEs
    have h2 := hEm _ e
    rw [show RationalDoubleCosetSum I (x * s) - c • (RationalDoubleCosetSum I x * E) = -(RationalDoubleCosetSum I (x * s) * (RationalDoubleCosetSum I s * E - 1)) + (RationalDoubleCosetSum I (x * s) * RationalDoubleCosetSum I s - c • RationalDoubleCosetSum I x) * E by
      rw [mul_sub, mul_one, sub_mul, smul_mul_assoc]; noncomm_ring]
    exact add_mem (Submodule.neg_mem _ h1) h2

end DoubleCosetConvolution
end Classicality
end
end
end
section

open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace IwahoriHeckeGeneratorSums
open EichlerShimuraIwahori.IwahoriHeckeStatements EichlerShimuraIwahori.KernelConvolutionRepresentatives EichlerShimuraIwahori.IwahoriSubgroupMembership EichlerShimuraIwahori.ResidueClassRepresentatives EichlerShimuraIwahori.DiagonalConjugationEntries EichlerShimuraIwahori.ElementaryUnipotentIwahori EichlerShimuraIwahori.SimpleReflectionDoubleCoset DoubleCosetElementConvolution OrbitElementInduction DoubleCosetIndicator DoubleCosetConvolution
  MonomialMatrixDichotomy MonomialConjugationNormalizer
variable {K : Type} [Field K] {L : DiscretelyValuedFieldData K} {n : ℕ}

theorem cen {m : ℕ} (c : Kˣ) (g : GL (Fin m) K) : diagonalUnitGL m (fun _ => c) * g = g * diagonalUnitGL m (fun _ => c) := by
  refine Units.ext (Matrix.ext fun a b => ?_)
  simp only [Units.val_mul, diagonalUnitGL_val]
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]

theorem lam_top : uniformizerCocharacter L (n + 1) (n + 1) = diagonalUnitGL (n + 1) (fun _ => L.ϖ) := by
  unfold uniformizerCocharacter; congr 1; funext a; rw [if_pos a.isLt]

theorem lam_one : uniformizerCocharacter L (n + 1) 1 = permutationElementGL (n + 1) (rho n)⁻¹ * tau L n := by
  rw [tau, diagG_mul_permMatrix, ← mul_assoc, permMatrixGL_mul₂, inv_mul_cancel, permMatrixGL_one₂, one_mul, uniformizerCocharacter]
  congr 1; funext a
  simp only [lastCoordinateExponent, rho_val]
  have := a.isLt
  split_ifs <;> first | omega | simp

theorem lam_n : uniformizerCocharacter L (n + 1) n = permutationElementGL (n + 1) (rho n) * (uniformizerCocharacter L (n + 1) (n + 1) * (tau L n)⁻¹) := by
  have e : permutationElementGL (n + 1) (rho n) * (uniformizerCocharacter L (n + 1) (n + 1) * (tau L n)⁻¹) =
      uniformizerCocharacter L (n + 1) (n + 1) * diagonalUnitGL (n + 1) (fun a => (L.ϖ ^ lastCoordinateExponent n a)⁻¹) := by
    rw [tau, mul_inv_rev, permMatrixGL_inv, diagonalUnitGL_inv, lam_top, ← mul_assoc, ← cen, mul_assoc, ← mul_assoc (permutationElementGL _ _),
      permMatrixGL_mul₂, mul_inv_cancel, permMatrixGL_one₂, one_mul]; rfl
  rw [e, lam_top, ← EichlerShimuraIwahori.IwahoriKernelFiniteness.diagonalUnitGL_mul, uniformizerCocharacter]
  congr 1; funext a
  simp only [lastCoordinateExponent, Pi.mul_apply]
  have := a.isLt
  split_ifs <;> first | omega | simp

variable (L n)
def IsGoodMonomial (S : Subalgebra ℚ (MonoidAlgebra ℚ (GL (Fin (n + 1)) K))) (x : GL (Fin (n + 1)) K) : Prop :=
  (∃ π d, x = permutationElementGL (n + 1) π * diagonalUnitGL (n + 1) d) ∧ Gd (iwahoriSubgroup L (n + 1)) S (RationalDoubleCosetSum (iwahoriSubgroup L (n + 1)) x)

def PreservesGoodMonomial (S : Subalgebra ℚ (MonoidAlgebra ℚ (GL (Fin (n + 1)) K))) (y : GL (Fin (n + 1)) K) : Prop :=
  ∀ x, IsGoodMonomial L n S x → IsGoodMonomial L n S (x * y)
variable {L n} {S : Subalgebra ℚ (MonoidAlgebra ℚ (GL (Fin (n + 1)) K))}

theorem preservesGoodMonomial_one : PreservesGoodMonomial L n S 1 := fun x h => by rw [mul_one]; exact h
theorem preservesGoodMonomial_mul {y z : GL (Fin (n + 1)) K} (hy : PreservesGoodMonomial L n S y) (hz : PreservesGoodMonomial L n S z) : PreservesGoodMonomial L n S (y * z) :=
  fun x h => by rw [← mul_assoc]; exact hz _ (hy x h)

theorem preservesGoodMonomial_zpow {y : GL (Fin (n + 1)) K} (hy : PreservesGoodMonomial L n S y) (hy' : PreservesGoodMonomial L n S y⁻¹) (k : ℤ) : PreservesGoodMonomial L n S (y ^ k) := by
  induction k using Int.induction_on with
  | zero => rw [zpow_zero]; exact preservesGoodMonomial_one
  | succ k ih => rw [zpow_add_one]; exact preservesGoodMonomial_mul ih hy
  | pred k ih => rw [zpow_sub_one]; exact preservesGoodMonomial_mul ih hy'

theorem monomial_mul_permMatrix (π σ : Equiv.Perm (Fin (n + 1))) (d : Fin (n + 1) → Kˣ) :
    permutationElementGL (n + 1) π * diagonalUnitGL (n + 1) d * permutationElementGL (n + 1) σ = permutationElementGL (n + 1) (π * σ) * diagonalUnitGL (n + 1) (fun a => d (σ a)) := by
  rw [mul_assoc, diagG_mul_permMatrix, ← mul_assoc, permMatrixGL_mul₂]

theorem mono_mul_diag (π : Equiv.Perm (Fin (n + 1))) (d e : Fin (n + 1) → Kˣ) :
    permutationElementGL (n + 1) π * diagonalUnitGL (n + 1) d * diagonalUnitGL (n + 1) e = permutationElementGL (n + 1) π * diagonalUnitGL (n + 1) (d * e) := by
  rw [mul_assoc, EichlerShimuraIwahori.IwahoriKernelFiniteness.diagonalUnitGL_mul]

variable (hI : HasFiniteDoubleCosets (iwahoriSubgroup L (n + 1)))
  (hc : ∀ f g : GL (Fin (n + 1)) K → ℚ, GoodK (iwahoriSubgroup L (n + 1)) f → GoodK (iwahoriSubgroup L (n + 1)) g →
    GoodK (iwahoriSubgroup L (n + 1)) (cosetKernelConvolution₂ (iwahoriSubgroup L (n + 1)) f g))
include hI hc

theorem preservesGoodMonomial_tau (ht : Gd (iwahoriSubgroup L (n + 1)) S (RationalDoubleCosetSum (iwahoriSubgroup L (n + 1)) (tau L n))) : PreservesGoodMonomial L n S (tau L n) := by
  rintro x ⟨⟨π, d, rfl⟩, hx⟩
  refine ⟨⟨π * rho n, fun a => (d * fun b => L.ϖ ^ lastCoordinateExponent n b) (rho n a), ?_⟩,
    st_rho hI hc (fun a ha => tau_nrm' L ha) hx ht⟩
  rw [tau, ← mul_assoc, mono_mul_diag, monomial_mul_permMatrix]

theorem preservesGoodMonomial_tau_inv (ht : Gd (iwahoriSubgroup L (n + 1)) S (RationalDoubleCosetSum (iwahoriSubgroup L (n + 1)) (tau L n)⁻¹)) : PreservesGoodMonomial L n S (tau L n)⁻¹ := by
  rintro x ⟨⟨π, d, rfl⟩, hx⟩
  refine ⟨⟨π * (rho n)⁻¹, fun a => (d * fun b => L.ϖ ^ kT' n b) ((rho n)⁻¹ a), ?_⟩,
    st_rho hI hc (fun a ha => by rw [inv_inv]; exact tau_nrm L ha) hx ht⟩
  rw [tau_inv, ← mul_assoc, mono_mul_diag, monomial_mul_permMatrix]

theorem qs_simpleReflectionGL {i : ℕ} (hi : i + 1 < n + 1) {E : MonoidAlgebra ℚ (GL (Fin (n + 1)) K)}
    (hE : Gd (iwahoriSubgroup L (n + 1)) S E) (hEm : E ∈ (ArithmeticGroupCohomology.Level.triv ℚ (iwahoriSubgroup L (n + 1))).hecke)
    (hEs : RationalDoubleCosetSum (iwahoriSubgroup L (n + 1)) (simpleReflectionGL (n + 1) i) * E - 1 ∈ (ArithmeticGroupCohomology.Level.triv ℚ (iwahoriSubgroup L (n + 1))).ideal)
    (hs : Gd (iwahoriSubgroup L (n + 1)) S (RationalDoubleCosetSum (iwahoriSubgroup L (n + 1)) (simpleReflectionGL (n + 1) i))) : PreservesGoodMonomial L n S (simpleReflectionGL (n + 1) i) := by
  rintro x ⟨⟨π, d, rfl⟩, hx⟩
  refine ⟨⟨π * sig hi, _, monomial_mul_simpleReflectionGL hi π d⟩, ?_⟩
  have hss : simpleReflectionGL (K := K) (n + 1) i * simpleReflectionGL (n + 1) i = 1 := by
    nth_rw 1 [← s_inv hi]; exact inv_mul_cancel _
  refine st_s hI hc hss (U := Set.range fun c : L.rep => simpleRootUnipotent i (c : K)) (fun a ha => ?_) hE hEm hEs hs ?_ hx
  · obtain ⟨c, hc'⟩ := (rsS (L := L) hi).cov a ha
    refine ⟨simpleRootUnipotent i (c : K), ⟨c, rfl⟩, _, hc', ?_⟩
    unfold rS; group
  · rcases monomial_conj_mem_iwahori_dichotomy L hi π d with h | h
    · left; rintro _ ⟨c, rfl⟩; exact h _ (L.rep_sub _ c.2)
    · right; rintro _ ⟨c, rfl⟩; exact h _ (L.rep_sub _ c.2)

end IwahoriHeckeGeneratorSums
end Classicality
end
end
section

open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace DiagonalDecomposition
open EichlerShimuraIwahori.IwahoriHeckeStatements EichlerShimuraIwahori.KernelConvolutionRepresentatives EichlerShimuraIwahori.IwahoriSubgroupMembership EichlerShimuraIwahori.ResidueClassRepresentatives EichlerShimuraIwahori.DiagonalConjugationEntries EichlerShimuraIwahori.ElementaryUnipotentIwahori EichlerShimuraIwahori.SimpleReflectionDoubleCoset DoubleCosetElementConvolution OrbitElementInduction DoubleCosetIndicator DoubleCosetConvolution
  MonomialMatrixDichotomy MonomialConjugationNormalizer IwahoriHeckeGeneratorSums
variable {K : Type} [Field K] {L : DiscretelyValuedFieldData K} {n : ℕ}

theorem diag_mem {m : ℕ} {u : Fin m → Kˣ} (hu : ∀ a, (u a : K) ∈ L.O ∧ (((u a)⁻¹ : Kˣ) : K) ∈ L.O) :
    diagonalUnitGL m u ∈ iwahoriSubgroup L m := by
  refine mem_iwahoriSubgroup_of_inv_integral _ (fun a b => ?_) (fun a b => ?_) (fun a b hab => ?_)
  · rw [diagonalUnitGL_val, Matrix.diagonal_apply]; split_ifs
    · exact (hu a).1
    · exact Subring.zero_mem _
  · rw [diagonalUnitGL_inv, diagonalUnitGL_val, Matrix.diagonal_apply]; split_ifs
    · exact (hu a).2
    · exact Subring.zero_mem _
  · show PiD L _
    rw [diagonalUnitGL_val, Matrix.diagonal_apply, if_neg (ne_of_lt hab).symm]; exact uniformizer_dvd_zero

theorem diag_dec {m : ℕ} (d : Fin m → Kˣ) : ∃ (μ : Fin m → ℤ) (u : Fin m → Kˣ),
    (∀ a, (u a : K) ∈ L.O ∧ (((u a)⁻¹ : Kˣ) : K) ∈ L.O) ∧ diagonalUnitGL m d = diagonalUnitGL m (fun a => L.ϖ ^ μ a) * diagonalUnitGL m u := by
  choose μ u hu hu' e using fun a => L.val (d a : K) (d a).ne_zero
  refine ⟨μ, u, fun a => ⟨hu a, hu' a⟩, ?_⟩
  rw [← EichlerShimuraIwahori.IwahoriKernelFiniteness.diagonalUnitGL_mul]; congr 1; funext a
  exact Units.ext (by rw [Pi.mul_apply, Units.val_mul]; exact e a)

theorem single_eq (j : Fin (n + 1)) :
    diagonalUnitGL (n + 1) (fun a => L.ϖ ^ (if a = j then (1 : ℤ) else 0)) =
      permutationElementGL (n + 1) (Equiv.swap 0 j) * uniformizerCocharacter L (n + 1) 1 * (permutationElementGL (n + 1) (Equiv.swap 0 j))⁻¹ := by
  refine eq_mul_inv_of_mul_eq ?_
  rw [diagG_mul_permMatrix, uniformizerCocharacter]
  congr 2; funext a
  by_cases h : a = 0
  · subst h; simp
  · have h1 : ¬ (a : ℕ) < 1 := fun h' => h (Fin.ext (by simp only [Fin.val_zero]; omega))
    rw [if_neg h1, if_neg]
    · simp
    · intro h2
      have := congrArg (Equiv.swap 0 j) h2
      rw [Equiv.swap_apply_self, Equiv.swap_apply_right] at this
      exact h this

def diagonalUnitsHom : (Fin (n + 1) → Kˣ) →* GL (Fin (n + 1)) K where
  toFun := diagonalUnitGL (n + 1)
  map_one' := EichlerShimuraIwahori.IwahoriKernelFiniteness.diagonalUnitGL_one (n + 1)
  map_mul' := EichlerShimuraIwahori.IwahoriKernelFiniteness.diagonalUnitGL_mul (n + 1)

variable {S : Subalgebra ℚ (MonoidAlgebra ℚ (GL (Fin (n + 1)) K))}
variable (hI : HasFiniteDoubleCosets (iwahoriSubgroup L (n + 1)))
  (hc : ∀ f g : GL (Fin (n + 1)) K → ℚ, GoodK (iwahoriSubgroup L (n + 1)) f → GoodK (iwahoriSubgroup L (n + 1)) g →
    GoodK (iwahoriSubgroup L (n + 1)) (cosetKernelConvolution₂ (iwahoriSubgroup L (n + 1)) f g))
  (hs : ∀ i (hi : i + 1 < n + 1), Gd (iwahoriSubgroup L (n + 1)) S (RationalDoubleCosetSum (iwahoriSubgroup L (n + 1)) (simpleReflectionGL (n + 1) i)) ∧
    ∃ E : MonoidAlgebra ℚ (GL (Fin (n + 1)) K), Gd (iwahoriSubgroup L (n + 1)) S E ∧ E ∈ (ArithmeticGroupCohomology.Level.triv ℚ (iwahoriSubgroup L (n + 1))).hecke ∧
      RationalDoubleCosetSum (iwahoriSubgroup L (n + 1)) (simpleReflectionGL (n + 1) i) * E - 1 ∈ (ArithmeticGroupCohomology.Level.triv ℚ (iwahoriSubgroup L (n + 1))).ideal)
  (ht : Gd (iwahoriSubgroup L (n + 1)) S (RationalDoubleCosetSum (iwahoriSubgroup L (n + 1)) (tau L n)))
  (ht' : Gd (iwahoriSubgroup L (n + 1)) S (RationalDoubleCosetSum (iwahoriSubgroup L (n + 1)) (tau L n)⁻¹))
include hI hc hs

theorem qs_permMatrix (σ : Equiv.Perm (Fin (n + 1))) : PreservesGoodMonomial L n S (permutationElementGL (n + 1) σ) := by
  have hmem : σ ∈ Submonoid.closure (Set.range fun i : Fin n => Equiv.swap i.castSucc i.succ) := by
    rw [Equiv.Perm.mclosure_swap_castSucc_succ]; trivial
  induction hmem using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    have hi : (i : ℕ) + 1 < n + 1 := by omega
    have e : permutationElementGL (K := K) (n + 1) (Equiv.swap i.castSucc i.succ) = simpleReflectionGL (n + 1) i := by
      rw [simpleReflectionGL_eq hi]; rfl
    obtain ⟨hs1, E, hE, hEm, hEs⟩ := hs i hi
    rw [e]; exact qs_simpleReflectionGL hI hc hi hE hEm hEs hs1
  | one => rw [permMatrixGL_one₂]; exact preservesGoodMonomial_one
  | mul x y _ _ hx hy => rw [← permMatrixGL_mul₂]; exact preservesGoodMonomial_mul hx hy

include ht ht'

theorem preservesGoodMonomial_lambda : PreservesGoodMonomial L n S (uniformizerCocharacter L (n + 1) 1) := by
  rw [lam_one]; exact preservesGoodMonomial_mul (qs_permMatrix hI hc hs _) (preservesGoodMonomial_tau hI hc ht)

theorem preservesGoodMonomial_lambda_inv : PreservesGoodMonomial L n S (uniformizerCocharacter L (n + 1) 1)⁻¹ := by
  rw [lam_one, mul_inv_rev, permMatrixGL_inv, inv_inv]; exact preservesGoodMonomial_mul (preservesGoodMonomial_tau_inv hI hc ht') (qs_permMatrix hI hc hs _)

theorem preservesGoodMonomial_single (j : Fin (n + 1)) : PreservesGoodMonomial L n S (diagonalUnitGL (n + 1) (fun a => L.ϖ ^ (if a = j then (1 : ℤ) else 0))) := by
  rw [single_eq, permMatrixGL_inv]
  exact preservesGoodMonomial_mul (preservesGoodMonomial_mul (qs_permMatrix hI hc hs _) (preservesGoodMonomial_lambda hI hc hs ht ht')) (qs_permMatrix hI hc hs _)

theorem preservesGoodMonomial_single_inv (j : Fin (n + 1)) :
    PreservesGoodMonomial L n S (diagonalUnitGL (n + 1) (fun a => L.ϖ ^ (if a = j then (1 : ℤ) else 0)))⁻¹ := by
  rw [single_eq, mul_inv_rev, mul_inv_rev, inv_inv, permMatrixGL_inv, ← mul_assoc]
  exact preservesGoodMonomial_mul (preservesGoodMonomial_mul (qs_permMatrix hI hc hs _) (preservesGoodMonomial_lambda_inv hI hc hs ht ht')) (qs_permMatrix hI hc hs _)

theorem preservesGoodMonomial_diagonal_zpow (μ : Fin (n + 1) → ℤ) : PreservesGoodMonomial L n S (diagonalUnitGL (n + 1) (fun a => L.ϖ ^ μ a)) := by
  suffices h : ∀ s : Finset (Fin (n + 1)), PreservesGoodMonomial L n S (diagonalUnitGL (n + 1) (fun a => L.ϖ ^ (if a ∈ s then μ a else 0))) by
    simpa using h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    have e0 : (fun a : Fin (n + 1) => L.ϖ ^ (if a ∈ (∅ : Finset (Fin (n + 1))) then μ a else 0)) = 1 := by
      funext a; simp
    rw [e0, EichlerShimuraIwahori.IwahoriKernelFiniteness.diagonalUnitGL_one]; exact preservesGoodMonomial_one
  | insert j s hj ih =>
    have e : diagonalUnitGL (n + 1) (fun a => L.ϖ ^ (if a ∈ insert j s then μ a else 0)) =
        diagonalUnitGL (n + 1) (fun a => L.ϖ ^ (if a ∈ s then μ a else 0)) *
          (diagonalUnitGL (n + 1) (fun a => L.ϖ ^ (if a = j then (1 : ℤ) else 0))) ^ μ j := by
      rw [show diagonalUnitGL (n + 1) (fun a => L.ϖ ^ (if a = j then (1 : ℤ) else 0)) =
          diagonalUnitsHom (fun a => L.ϖ ^ (if a = j then (1 : ℤ) else 0)) from rfl, ← map_zpow,
        show diagonalUnitGL (n + 1) (fun a => L.ϖ ^ (if a ∈ s then μ a else 0)) =
          diagonalUnitsHom (fun a => L.ϖ ^ (if a ∈ s then μ a else 0)) from rfl, ← map_mul]
      show diagonalUnitGL (n + 1) _ = diagonalUnitGL (n + 1) _
      congr 1; funext a
      simp only [Pi.mul_apply, Pi.pow_apply, ← zpow_mul, ← zpow_add, Finset.mem_insert]
      congr 1
      by_cases h1 : a = j
      · subst h1; simp [hj]
      · simp [h1]
    rw [e]
    exact preservesGoodMonomial_mul ih (preservesGoodMonomial_zpow (preservesGoodMonomial_single hI hc hs ht ht' j) (preservesGoodMonomial_single_inv hI hc hs ht ht' j) _)

theorem preservesGoodMonomial_diagonal_unit {u : Fin (n + 1) → Kˣ} (hu : ∀ a, (u a : K) ∈ L.O ∧ (((u a)⁻¹ : Kˣ) : K) ∈ L.O) :
    PreservesGoodMonomial L n S (diagonalUnitGL (n + 1) u) := by
  rintro x ⟨⟨π, d, rfl⟩, hx⟩
  refine ⟨⟨π, d * u, mono_mul_diag π d u⟩, ?_⟩
  rw [doubleCosetSum_mul_right _ (diag_mem hu)]; exact hx

theorem memModIdeal_doubleCosetSum_monomial (h1 : Gd (iwahoriSubgroup L (n + 1)) S (RationalDoubleCosetSum (iwahoriSubgroup L (n + 1)) 1)) (π : Equiv.Perm (Fin (n + 1)))
    (d : Fin (n + 1) → Kˣ) : Gd (iwahoriSubgroup L (n + 1)) S (RationalDoubleCosetSum (iwahoriSubgroup L (n + 1)) (permutationElementGL (n + 1) π * diagonalUnitGL (n + 1) d)) := by
  obtain ⟨μ, u, hu, e⟩ := diag_dec (L := L) d
  have h0 : IsGoodMonomial L n S 1 := ⟨⟨1, 1, by rw [permMatrixGL_one₂, EichlerShimuraIwahori.IwahoriKernelFiniteness.diagonalUnitGL_one, one_mul]⟩, h1⟩
  have := preservesGoodMonomial_diagonal_unit hI hc hs ht ht' hu _ (preservesGoodMonomial_diagonal_zpow hI hc hs ht ht' μ _ (qs_permMatrix hI hc hs π _ h0))
  rw [one_mul, mul_assoc, ← e] at this
  exact this.2

end DiagonalDecomposition
end Classicality
end
end
section

open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace QuadraticRelationInverse
open EichlerShimuraIwahori.IwahoriHeckeStatements CentralSphericalIdealizer DoubleCosetElementConvolution OrbitElementInduction DoubleCosetIndicator DoubleCosetConvolution
variable {G : Type} [Group G] {I : Subgroup G} {S : Subalgebra ℚ (MonoidAlgebra ℚ G)}

theorem memModIdeal_mvPolynomial_op {σ : Type} (a : (ArithmeticGroupCohomology.Level.triv ℚ I).Act (MvPolynomial σ ℚ)) (hX : ∀ s, a.op (MvPolynomial.X s) ∈ S)
    (P : MvPolynomial σ ℚ) : Gd I S (a.op P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    refine memModIdeal_congr (memModIdeal_of_mem (S.algebraMap_mem c)) ?_
    have := a.alg c
    rwa [MvPolynomial.algebraMap_eq] at this
  | add p q hp hq => exact memModIdeal_congr (memModIdeal_add hp hq) (a.add p q)
  | mul_X p s hp => exact memModIdeal_congr (memModIdeal_mul hp (memModIdeal_of_mem (hX s)) (a.mem _)) (a.mul p _)

theorem op_one_sub_one_mem_ideal {σ : Type} (a : (ArithmeticGroupCohomology.Level.triv ℚ I).Act (MvPolynomial σ ℚ)) :
    a.op 1 - 1 ∈ (ArithmeticGroupCohomology.Level.triv ℚ I).ideal := by
  have := a.alg 1; rwa [map_one, map_one] at this

theorem op_prod_sub_one_mem_ideal {σ ι : Type} (a : (ArithmeticGroupCohomology.Level.triv ℚ I).Act (MvPolynomial σ ℚ)) (Y : ι → MvPolynomial σ ℚ)
    (s : Finset ι) (h : ∀ b ∈ s, a.op (Y b) - 1 ∈ (ArithmeticGroupCohomology.Level.triv ℚ I).ideal) :
    a.op (∏ b ∈ s, Y b) - 1 ∈ (ArithmeticGroupCohomology.Level.triv ℚ I).ideal := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact op_one_sub_one_mem_ideal a
  | insert j s hj ih =>
    rw [Finset.prod_insert hj]
    have h1 := a.mul (Y j) (∏ b ∈ s, Y b)
    have h2 := a.mem (∏ b ∈ s, Y b) _ (h j (Finset.mem_insert_self _ _))
    have h3 := ih fun b hb => h b (Finset.mem_insert_of_mem hb)
    rw [show a.op (Y j * ∏ b ∈ s, Y b) - 1 = (a.op (Y j * ∏ b ∈ s, Y b) - a.op (Y j) * a.op (∏ b ∈ s, Y b)) +
      (a.op (Y j) - 1) * a.op (∏ b ∈ s, Y b) + (a.op (∏ b ∈ s, Y b) - 1) by noncomm_ring]
    exact add_mem (add_mem h1 h2) h3

theorem doubleCosetSum_exists_leftInverse_mod_ideal {σ : Type} (a : (ArithmeticGroupCohomology.Level.triv ℚ I).Act (MvPolynomial σ ℚ)) (hX : ∀ s, a.op (MvPolynomial.X s) ∈ S)
    {P Q : MvPolynomial σ ℚ} {c : ℚ} (hc : c ≠ 0) {h : G}
    (hP : a.op P - c • RationalDoubleCosetSum I h ∈ (ArithmeticGroupCohomology.Level.triv ℚ I).ideal) (hQ : a.op (Q * P) - 1 ∈ (ArithmeticGroupCohomology.Level.triv ℚ I).ideal) :
    Gd I S (RationalDoubleCosetSum I h) ∧ ∃ E, Gd I S E ∧ E ∈ (ArithmeticGroupCohomology.Level.triv ℚ I).hecke ∧ E * RationalDoubleCosetSum I h - 1 ∈ (ArithmeticGroupCohomology.Level.triv ℚ I).ideal := by
  have hD : RationalDoubleCosetSum I h - c⁻¹ • a.op P ∈ (ArithmeticGroupCohomology.Level.triv ℚ I).ideal := by
    have := smul_mem_id (-c⁻¹) hP
    rwa [smul_sub, smul_smul, neg_mul, inv_mul_cancel₀ hc, neg_smul, neg_smul, one_smul, sub_neg_eq_add,
      add_comm, ← sub_eq_add_neg] at this
  refine ⟨memModIdeal_congr (memModIdeal_smul _ (memModIdeal_mvPolynomial_op a hX P)) hD, c • a.op Q, memModIdeal_smul _ (memModIdeal_mvPolynomial_op a hX Q),
    Subalgebra.smul_mem _ (a.mem Q) c, ?_⟩
  have h1 := Ideal.mul_mem_left _ (c • a.op Q) hD
  have h2 := a.mul Q P
  rw [show c • a.op Q * RationalDoubleCosetSum I h - 1 = c • a.op Q * (RationalDoubleCosetSum I h - c⁻¹ • a.op P) - (a.op (Q * P) - a.op Q * a.op P) +
      (a.op (Q * P) - 1) by
    simp only [mul_sub, smul_mul_assoc, mul_smul_comm, smul_smul, inv_mul_cancel₀ hc, mul_inv_cancel₀ hc, one_smul]
    abel]
  exact add_mem (sub_mem h1 h2) hQ

theorem support_doubleCosetSum_subset (hI : HasFiniteDoubleCosets I) (k : G) {g : G} (hg : g ∈ (RationalDoubleCosetSum I k).coeff.support) :
    ∃ a ∈ I, ∃ b ∈ I, g = a * k * b := by
  rw [doubleCosetSum_eq_cosetSumElement, cosetSumElement_eq_sum hI (good_ind k) (subset_refl _)] at hg
  have e : (∑ x ∈ sup hI (good_ind (I := I) k), doubleCosetIndicator₃ (A := ℚ) I k (Quotient.out x) •
      MonoidAlgebra.single (Quotient.out x) (1 : ℚ)).coeff =
      ∑ x ∈ sup hI (good_ind (I := I) k), Finsupp.single (Quotient.out x) (doubleCosetIndicator₃ (A := ℚ) I k (Quotient.out x)) := by
    rw [← MonoidAlgebra.coeffLinearEquiv_apply (R := ℚ), map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_smul, MonoidAlgebra.coeffLinearEquiv_apply, MonoidAlgebra.coeff_single, Finsupp.smul_single, smul_eq_mul,
      mul_one]
  rw [e] at hg
  obtain ⟨x, hx, hgx⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hg)
  have hne : doubleCosetIndicator₃ (A := ℚ) I k (Quotient.out x) ≠ 0 := by
    intro h0; rw [h0, Finsupp.single_zero] at hgx; simp at hgx
  have := Finsupp.support_single_subset hgx
  rw [Finset.mem_singleton] at this
  subst this
  by_contra hn
  exact hne (by rw [ind_apply]; exact if_neg hn)

theorem supp_K (hI : HasFiniteDoubleCosets I) {K : Subgroup G} (hIK : I ≤ K) {k : G} (hk : k ∈ K) {g : G}
    (hg : g ∈ (RationalDoubleCosetSum I k).coeff.support) : g ∈ K := by
  obtain ⟨a, ha, b, hb, rfl⟩ := support_doubleCosetSum_subset hI k hg
  exact K.mul_mem (K.mul_mem (hIK ha) hk) (hIK hb)

theorem quad_inv (hI : HasFiniteDoubleCosets I) {s : G} {q : ℚ} (hq : q ≠ 0)
    (hr : cosetKernelConvolution₂ I (doubleCosetIndicator₃ (A := ℚ) I s) (doubleCosetIndicator₃ I s) = (q - 1) • doubleCosetIndicator₃ I s + q • doubleCosetIndicator₃ I 1) (hs : Gd I S (RationalDoubleCosetSum I s)) :
    ∃ E, Gd I S E ∧ E ∈ (ArithmeticGroupCohomology.Level.triv ℚ I).hecke ∧ RationalDoubleCosetSum I s * E - 1 ∈ (ArithmeticGroupCohomology.Level.triv ℚ I).ideal := by
  have h1 := cosetSumElement_convolution_sub_mul_mem hI (good_ind (I := I) s) (good_ind (I := I) s)
  rw [hr, cosetSumElement_add hI (good_smul _ (good_ind s)) (good_smul _ (good_ind 1)), cosetSumElement_smul, cosetSumElement_smul, ← doubleCosetSum_eq_cosetSumElement] at h1
  have h2 := cosetSumElement_indicator_one hI (I := I)
  have hg : Gd I S (RationalDoubleCosetSum I s - (q - 1) • 1) := by
    rw [sub_eq_add_neg, ← neg_smul]; exact memModIdeal_add hs (memModIdeal_smul _ (memModIdeal_of_mem S.one_mem))
  refine ⟨q⁻¹ • (RationalDoubleCosetSum I s - (q - 1) • 1), memModIdeal_smul _ hg, ?_, ?_⟩
  · exact Subalgebra.smul_mem _ (Subalgebra.sub_mem _ (doubleCosetSum_mem_hecke hI s) (Subalgebra.smul_mem _ (Subalgebra.one_mem _) _)) _
  · have e : RationalDoubleCosetSum I s * (q⁻¹ • (RationalDoubleCosetSum I s - (q - 1) • 1)) - 1 = (-q⁻¹) • ((q - 1) • RationalDoubleCosetSum I s + q • cosetSumElement I (doubleCosetIndicator₃ (A := ℚ) I 1) -
        RationalDoubleCosetSum I s * RationalDoubleCosetSum I s) + (cosetSumElement I (doubleCosetIndicator₃ (A := ℚ) I 1) - 1) := by
      simp only [mul_smul_comm, mul_sub, mul_one, smul_sub, smul_add, smul_smul]
      match_scalars <;> field_simp <;> ring
    rw [e]
    exact add_mem (smul_mem_id _ h1) h2

end QuadraticRelationInverse
end Classicality
end
end

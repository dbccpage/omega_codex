import Mathlib
import Gln.Functoriality.SmallRank.Statements.AutomorphyLifting.GaloisModel
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedPair.Defs
import Gln.Reciprocity.RegularWeight.LinearAlgebra.Matrices.Transvections
import Gln.Reciprocity.RegularWeight.Assembly.Reciprocity.LiftingTheorems
import Gln.Reciprocity.RegularWeight.Assembly.Reciprocity.TotallyRealCharacters
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Transfer.SymmetricPowerStatements
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Transfer.ConjugateSelfDuality
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Transfer.AttachedWeights
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedPair.SortedMultisets
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedPair.NilpotentElements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedPair.IsomorphismInvariance
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedPair.CrystallineTensorChain
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedPair.Flags
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedPair.ChangeOfBasis
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RankTwoBlocks.TraceDifference
import Gln.Reciprocity.RegularWeight.NumberFields.CMFields.BiquadraticExtension
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedPair.RegularAdjoint
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RankTwoBlocks.WeightMultisets
section

namespace DeRhamReciprocity
namespace CenterExponentGroupTheory

theorem finite_map {Γ : Type} [Group Γ] (H F S : Subgroup Γ) [S.Normal] [F.FiniteIndex] (h : H ⊓ F ≤ S) :
    Finite (H.map (QuotientGroup.mk' S)) := by
  classical
  have hl : ∀ x : H.map (QuotientGroup.mk' S), ∃ y ∈ H, QuotientGroup.mk' S y = x.1 := fun x => by
    obtain ⟨y, hy, e⟩ := x.2
    exact ⟨y, hy, e⟩
  choose l hlH hlE using hl
  refine Finite.of_injective (fun x => (QuotientGroup.mk (l x) : Γ ⧸ F)) ?_
  intro x y e
  have e' : (l x)⁻¹ * l y ∈ F := QuotientGroup.eq.1 e
  have h2 : (l x)⁻¹ * l y ∈ S := h ⟨H.mul_mem (H.inv_mem (hlH x)) (hlH y), e'⟩
  apply Subtype.ext
  rw [← hlE x, ← hlE y]
  exact QuotientGroup.eq.2 h2

theorem exponent_of_center {Γ : Type} [Group Γ] (Φ : Subgroup Γ) [Φ.Normal] [Finite Φ]
    (hc : ∀ a b : Γ, a * b * a⁻¹ * b⁻¹ ∈ Φ) (hz : ∀ z : Γ, (∀ w, z * w = w * z) → z = 1) :
    ∃ E : ℕ, 0 < E ∧ ∀ z : Γ, z ^ E = 1 := by
  classical
  have hfa : Finite (MulAut Φ) := inferInstance
  refine ⟨Nat.card (MulAut Φ) * Nat.card Φ, Nat.mul_pos Nat.card_pos Nat.card_pos, fun z => ?_⟩
  rw [pow_mul]
  set y := z ^ Nat.card (MulAut Φ) with hy
  have hcom : ∀ f ∈ Φ, y * f = f * y := by
    intro f hf
    have h1 : MulAut.conjNormal (H := Φ) y = 1 := by
      rw [hy, map_pow]
      exact pow_card_eq_one'
    have h2 : (MulAut.conjNormal (H := Φ) y ⟨f, hf⟩ : Φ) = ⟨f, hf⟩ := by rw [h1]; rfl
    have h3 : y * f * y⁻¹ = f := by simpa [MulAut.conjNormal_apply] using congrArg Subtype.val h2
    calc y * f = y * f * y⁻¹ * y := by group
      _ = f * y := by rw [h3]
  apply hz
  intro w
  set f := y * w * y⁻¹ * w⁻¹ with hf
  have hfm : f ∈ Φ := hc y w
  have hyw : y * w = f * w * y := by rw [hf]; group
  have hind : ∀ j : ℕ, y ^ j * w = f ^ j * w * y ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hcj : y * f ^ j = f ^ j * y := (Commute.pow_right (show Commute y f from hcom f hfm) j).eq
      calc y ^ (j + 1) * w = y * (y ^ j * w) := by rw [pow_succ', mul_assoc]
        _ = y * f ^ j * w * y ^ j := by rw [ih]; simp only [mul_assoc]
        _ = f ^ j * (y * w) * y ^ j := by rw [hcj]; simp only [mul_assoc]
        _ = f ^ j * (f * w * y) * y ^ j := by rw [hyw]
        _ = f ^ (j + 1) * w * y ^ (j + 1) := by rw [pow_succ, pow_succ']; simp only [mul_assoc]
  have hk : f ^ Nat.card Φ = 1 := by
    have := pow_card_eq_one' (x := (⟨f, hfm⟩ : Φ))
    exact congrArg Subtype.val this
  have := hind (Nat.card Φ)
  rw [hk, one_mul] at this
  exact this

theorem all_mem {Γ : Type} [Group Γ] (p : ℕ) [Fact p.Prime] (S H F : Subgroup Γ) [S.Normal] [H.Normal] [F.FiniteIndex]
    (hHF : H ⊓ F ≤ S) (hc : ∀ a b : Γ, a * b * a⁻¹ * b⁻¹ ∈ H)
    (hz : ∀ z : Γ, (∀ w, z * w * z⁻¹ * w⁻¹ ∈ S) → z ∈ S)
    (h1 : ∀ z ∈ F, ∀ E : ℕ, 0 < E → z ^ E ∈ S → z ∈ S)
    (h3 : ∀ z : Γ, ∀ E : ℕ, 0 < E → z ^ E ∈ S → ∃ a : ℕ, z ^ p ^ a ∈ S) : ∀ z, z ∈ S := by
  have hzq : ∀ z : Γ ⧸ S, (∀ w, z * w = w * z) → z = 1 := by
    intro z hw
    obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective z
    rw [QuotientGroup.eq_one_iff]
    apply hz
    intro w
    have := hw (w : Γ ⧸ S)
    rw [← QuotientGroup.eq_one_iff]
    simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
    rw [this]
    group
  have : Finite (H.map (QuotientGroup.mk' S)) := finite_map H F S hHF
  have : (H.map (QuotientGroup.mk' S)).Normal := Subgroup.Normal.map inferInstance _ (QuotientGroup.mk'_surjective S)
  obtain ⟨E, hE, hEz⟩ := exponent_of_center (H.map (QuotientGroup.mk' S)) (by
    intro a b
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
    exact ⟨_, hc a b, by simp⟩) hzq
  have hES : ∀ z : Γ, z ^ E ∈ S := fun z => by
    have := hEz (z : Γ ⧸ S)
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at this
    exact this
  have hFS : F ≤ S := fun z hz' => h1 z hz' E hE (hES z)
  have : S.FiniteIndex := Subgroup.finiteIndex_of_le hFS
  have : Finite (Γ ⧸ S) := inferInstance
  have hp : IsPGroup p (Γ ⧸ S) := by
    intro z
    obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective z
    obtain ⟨a, ha⟩ := h3 z E hE (hES z)
    refine ⟨a, ?_⟩
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact ha
  have hsub : Subsingleton (Γ ⧸ S) := by
    by_contra hn
    have : Nontrivial (Γ ⧸ S) := not_subsingleton_iff_nontrivial.1 hn
    obtain ⟨x, hx, hx1⟩ := (Subgroup.nontrivial_iff_exists_ne_one _).1 hp.center_nontrivial
    exact hx1 (hzq x fun w => (Subgroup.mem_center_iff.1 hx w).symm)
  intro z
  rw [← QuotientGroup.eq_one_iff]
  exact Subsingleton.elim _ _

end CenterExponentGroupTheory
end DeRhamReciprocity
end
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity
namespace BoundedMatrixTorsion
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]

def Bd (r : ℝ) (X : Matrix ι ι (PadicAlgCl p)) : Prop := ∀ i j, ‖X i j‖ ≤ r

omit [DecidableEq ι] in
theorem bd_mul {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) {X Y : Matrix ι ι (PadicAlgCl p)} (hX : Bd r X) (hY : Bd s Y) :
    Bd (r * s) (X * Y) := by
  intro i j
  rw [Matrix.mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hr hs) fun k _ => ?_
  rw [norm_mul]
  exact mul_le_mul (hX _ _) (hY _ _) (norm_nonneg _) hr

theorem bd_pow {r : ℝ} (hr : 0 ≤ r) {X : Matrix ι ι (PadicAlgCl p)} (hX : Bd r X) (i : ℕ) :
    Bd (r ^ (i + 1)) (X ^ (i + 1)) := by
  induction i with
  | zero => simpa using hX
  | succ i ih =>
    rw [pow_succ r, pow_succ X]
    exact bd_mul (pow_nonneg hr _) hr ih hX

variable (p) in
def qn : ℝ := ‖(p : PadicAlgCl p)‖

theorem normPrime_eq_inv : qn p = (p : ℝ)⁻¹ := by
  have h := PadicAlgCl.norm_extends (p := p) (p : ℚ_[p])
  rw [Padic.norm_p] at h
  have e : ((p : ℚ_[p]) : PadicAlgCl p) = (p : PadicAlgCl p) := map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)) p
  rw [e] at h
  exact h

theorem normPrime_pos : 0 < qn p := by
  rw [normPrime_eq_inv]
  exact inv_pos.2 (by exact_mod_cast (Fact.out : p.Prime).pos)

theorem normPrime_lt_one : qn p < 1 := by
  rw [normPrime_eq_inv]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)

theorem norm_nat_le (n : ℕ) : ‖(n : PadicAlgCl p)‖ ≤ 1 := by
  have h := PadicAlgCl.norm_extends (p := p) (n : ℚ_[p])
  have e : ((n : ℚ_[p]) : PadicAlgCl p) = (n : PadicAlgCl p) := map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)) n
  rw [e] at h
  rw [h]
  exact Padic.norm_int_le_one (n : ℤ) |> fun h' => by simpa using h'

theorem norm_coprime {b : ℕ} (hb : ¬ p ∣ b) : ‖(b : PadicAlgCl p)‖ = 1 := by
  have h := PadicAlgCl.norm_extends (p := p) (b : ℚ_[p])
  have e : ((b : ℚ_[p]) : PadicAlgCl p) = (b : PadicAlgCl p) := map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)) b
  rw [e] at h
  rw [h]
  exact Padic.norm_natCast_eq_one_iff.2 ((Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).2 hb)

theorem key_le {i : ℕ} (hi : 2 ≤ i) : qn p ^ (2 * (i - 1)) ≤ qn p * ‖(i : PadicAlgCl p)‖ := by
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  obtain ⟨v, b, hb, hib⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := i) (by omega) p (by omega)
  have hb0 : 0 < b := Nat.pos_of_ne_zero fun h => hb (h ▸ dvd_zero p)
  have hv : v < p ^ v := Nat.lt_pow_self hp1
  have hvi : p ^ v ≤ i := by rw [hib]; exact Nat.le_mul_of_pos_right _ hb0
  have hn : ‖(i : PadicAlgCl p)‖ = qn p ^ v := by
    rw [hib]
    push_cast
    rw [norm_mul, norm_pow, norm_coprime hb, mul_one]
    rfl
  rw [hn, ← pow_succ']
  exact pow_le_pow_of_le_one normPrime_pos.le normPrime_lt_one.le (by omega)

theorem tors {X : Matrix ι ι (PadicAlgCl p)} (hX : Bd (qn p ^ 2) X) {n : ℕ} (hn : 0 < n) (h : (1 + X) ^ n = 1) :
    X = 0 := by
  by_contra hne
  have hex : ∃ a b, X a b ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hne (Matrix.ext hc)
  obtain ⟨a₀, b₀, hab⟩ := hex
  have : Nonempty (ι × ι) := ⟨(a₀, b₀)⟩
  obtain ⟨⟨a, b⟩, hmax⟩ := Finite.exists_max (fun q : ι × ι => ‖X q.1 q.2‖)
  set r := ‖X a b‖ with hrdef
  have hrpos : 0 < r := lt_of_lt_of_le (norm_pos_iff.2 hab) (hmax (a₀, b₀))
  have hB : Bd r X := fun i j => hmax (i, j)
  have hrq : r ≤ qn p ^ 2 := hX a b
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [add_comm] at h
  have hexp := (Commute.one_right X).add_pow (k + 1)
  rw [h, Finset.sum_range_succ', Finset.sum_range_succ'] at hexp
  have hent := congrFun (congrFun hexp a) b
  have hterm : ∀ i ∈ Finset.range k, ‖(X ^ (i + 1 + 1) * 1 ^ (k + 1 - (i + 1 + 1)) *
      (((k + 1).choose (i + 1 + 1) : ℕ) : Matrix ι ι (PadicAlgCl p))) a b‖ ≤
      ‖((k + 1 : ℕ) : PadicAlgCl p)‖ * r * qn p := by
    intro i _
    rw [one_pow, mul_one, ← nsmul_eq_mul', Matrix.smul_apply, nsmul_eq_mul, norm_mul]
    have h1 : ‖(X ^ (i + 1 + 1)) a b‖ ≤ r ^ (i + 1 + 1) := bd_pow hrpos.le hB (i + 1) a b
    have h2 : r ^ (i + 1 + 1) ≤ r * (qn p * ‖((i + 2 : ℕ) : PadicAlgCl p)‖) := by
      rw [pow_succ']
      refine mul_le_mul_of_nonneg_left ?_ hrpos.le
      refine le_trans ?_ (key_le (i := i + 2) (by omega))
      have : 2 * (i + 2 - 1) = 2 * (i + 1) := by omega
      rw [this, pow_mul]
      exact pow_le_pow_left₀ hrpos.le hrq _
    have h3 : ‖(((k + 1).choose (i + 1 + 1) : ℕ) : PadicAlgCl p)‖ * ‖((i + 2 : ℕ) : PadicAlgCl p)‖ ≤
        ‖((k + 1 : ℕ) : PadicAlgCl p)‖ := by
      have e := Nat.add_one_mul_choose_eq k (i + 1)
      have e' : ((k + 1 : ℕ) : PadicAlgCl p) * ((k.choose (i + 1) : ℕ) : PadicAlgCl p) =
          (((k + 1).choose (i + 1 + 1) : ℕ) : PadicAlgCl p) * ((i + 2 : ℕ) : PadicAlgCl p) := by
        exact_mod_cast e
      rw [← norm_mul, ← e', norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (norm_nat_le _)
    calc _ ≤ ‖(((k + 1).choose (i + 1 + 1) : ℕ) : PadicAlgCl p)‖ * (r * (qn p * ‖((i + 2 : ℕ) : PadicAlgCl p)‖)) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) (norm_nonneg _)
      _ = (‖(((k + 1).choose (i + 1 + 1) : ℕ) : PadicAlgCl p)‖ * ‖((i + 2 : ℕ) : PadicAlgCl p)‖) * r * qn p := by ring
      _ ≤ _ := by
        gcongr
        exact normPrime_pos.le
  have hsum : ‖(∑ i ∈ Finset.range k, X ^ (i + 1 + 1) * 1 ^ (k + 1 - (i + 1 + 1)) *
      (((k + 1).choose (i + 1 + 1) : ℕ) : Matrix ι ι (PadicAlgCl p))) a b‖ ≤
      ‖((k + 1 : ℕ) : PadicAlgCl p)‖ * r * qn p := by
    rw [Matrix.sum_apply]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (mul_nonneg (mul_nonneg (norm_nonneg _) hrpos.le) normPrime_pos.le) hterm
  have hnpos : 0 < ‖((k + 1 : ℕ) : PadicAlgCl p)‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 (by omega))
  have hlin : ((k + 1 : ℕ) : PadicAlgCl p) * X a b = - (∑ i ∈ Finset.range k, X ^ (i + 1 + 1) * 1 ^ (k + 1 - (i + 1 + 1)) *
      (((k + 1).choose (i + 1 + 1) : ℕ) : Matrix ι ι (PadicAlgCl p))) a b := by
    simp only [Matrix.add_apply] at hent
    have e1 : (X ^ (0 + 1) * (1 : Matrix ι ι (PadicAlgCl p)) ^ (k + 1 - (0 + 1)) * (((k + 1).choose (0 + 1) : ℕ) : Matrix ι ι (PadicAlgCl p))) a b =
        ((k + 1 : ℕ) : PadicAlgCl p) * X a b := by
      rw [one_pow, mul_one, ← nsmul_eq_mul', Matrix.smul_apply, nsmul_eq_mul]
      simp
    have e0 : (X ^ 0 * (1 : Matrix ι ι (PadicAlgCl p)) ^ (k + 1 - 0) * (((k + 1).choose 0 : ℕ) : Matrix ι ι (PadicAlgCl p))) a b = (1 : Matrix ι ι (PadicAlgCl p)) a b := by
      simp
    rw [e1, e0] at hent
    linear_combination -hent
  have hfin : ‖((k + 1 : ℕ) : PadicAlgCl p)‖ * r ≤ ‖((k + 1 : ℕ) : PadicAlgCl p)‖ * r * qn p := by
    have := hsum
    rw [← norm_neg, ← hlin, norm_mul] at this
    exact this
  have hpos : 0 < ‖((k + 1 : ℕ) : PadicAlgCl p)‖ * r := mul_pos hnpos hrpos
  nlinarith [normPrime_lt_one (p := p)]

end BoundedMatrixTorsion
end DeRhamReciprocity
end
end
section

open scoped Matrix
open Polynomial

noncomputable section
namespace DeRhamReciprocity
namespace EigenvalueNearScalar
open BoundedMatrixTorsion
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem padicAlgCl_norm_sub_le_max₄ (x y : PadicAlgCl p) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa [sub_eq_add_neg, norm_neg] using IsUltrametricDist.norm_add_le_max x (-y)

theorem exists_eig [Nonempty ι] (M : Matrix ι ι (PadicAlgCl p)) :
    ∃ α ∈ spectrum (PadicAlgCl p) M, ∃ v : ι → PadicAlgCl p, v ≠ 0 ∧ M *ᵥ v = α • v := by
  obtain ⟨α, hα⟩ := spectrum.nonempty_of_isAlgClosed_of_finiteDimensional (PadicAlgCl p) M
  refine ⟨α, hα, ?_⟩
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hα
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hα
  refine ⟨v, hv, ?_⟩
  rw [Matrix.sub_mulVec, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hMv
  exact hMv.symm

theorem pow_eig {M : Matrix ι ι (PadicAlgCl p)} {v : ι → PadicAlgCl p} {α : PadicAlgCl p} (h : M *ᵥ v = α • v)
    (j : ℕ) : (M ^ j) *ᵥ v = α ^ j • v := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, ih, smul_smul, pow_succ, mul_comm]

theorem eig_pow {M : Matrix ι ι (PadicAlgCl p)} {v : ι → PadicAlgCl p} {α : PadicAlgCl p} (hv : v ≠ 0)
    (h : M *ᵥ v = α • v) {k : ℕ} {c : PadicAlgCl p} (hk : M ^ k = c • 1) : α ^ k = c := by
  have e := pow_eig h k
  rw [hk, Matrix.smul_mulVec, Matrix.one_mulVec] at e
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hv (funext hc)
  have := congrFun e i
  simp only [Pi.smul_apply, smul_eq_mul] at this
  exact (mul_right_cancel₀ hi this).symm

theorem scalar_of_near [Nonempty ι] {M : Matrix ι ι (PadicAlgCl p)} (hM : Bd (qn p ^ 2) (M - 1)) {k : ℕ} (hk : 0 < k)
    {c : PadicAlgCl p} (h : M ^ k = c • 1) : ∃ d : PadicAlgCl p, M = d • 1 := by
  obtain ⟨α, -, v, hv, hMv⟩ := exists_eig M
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max (fun i => ‖v i‖)
  have hv0 : v i₀ ≠ 0 := by
    intro h0
    apply hv
    funext i
    have := hi₀ i
    rw [h0, norm_zero] at this
    simpa using norm_le_zero_iff.1 this
  have hq2 : 0 ≤ qn p ^ 2 := pow_nonneg normPrime_pos.le 2
  have hα1 : ‖α - 1‖ ≤ qn p ^ 2 := by
    have e : ((M - 1) *ᵥ v) i₀ = (α - 1) * v i₀ := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, hMv]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hb : ‖((M - 1) *ᵥ v) i₀‖ ≤ qn p ^ 2 * ‖v i₀‖ := by
      simp only [Matrix.mulVec, dotProduct]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hq2 (norm_nonneg _)) fun j _ => ?_
      rw [norm_mul]
      exact mul_le_mul (hM i₀ j) (hi₀ j) (norm_nonneg _) hq2
    rw [e, norm_mul] at hb
    exact le_of_mul_le_mul_right hb (norm_pos_iff.2 hv0)
  have hqlt : qn p ^ 2 < 1 := pow_lt_one₀ normPrime_pos.le normPrime_lt_one (by norm_num)
  have hαn : ‖α‖ = 1 := by
    apply le_antisymm
    · have := IsUltrametricDist.norm_add_le_max (α - 1) 1
      rw [sub_add_cancel, norm_one] at this
      exact this.trans (max_le (hα1.trans hqlt.le) le_rfl)
    · have := padicAlgCl_norm_sub_le_max₄ α (α - 1)
      rw [sub_sub_cancel, norm_one] at this
      rcases le_max_iff.1 this with h' | h'
      · exact h'
      · exact absurd (h'.trans hα1) (not_le.2 hqlt)
  have hα0 : α ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hαn
    exact zero_ne_one hαn
  have hαk : α ^ k = c := eig_pow hv hMv h
  have hX : Bd (qn p ^ 2) (α⁻¹ • M - 1) := by
    intro i j
    have e : (α⁻¹ • M - 1) i j = α⁻¹ * ((M - 1) i j - (α - 1) * (1 : Matrix ι ι (PadicAlgCl p)) i j) := by
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      field_simp
      ring
    rw [e, norm_mul, norm_inv, hαn, inv_one, one_mul]
    refine (padicAlgCl_norm_sub_le_max₄ _ _).trans (max_le (hM i j) ?_)
    rw [norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans hα1
    rw [Matrix.one_apply]
    split_ifs <;> simp
  have h1 : (1 + (α⁻¹ • M - 1)) ^ k = 1 := by
    rw [add_sub_cancel, _root_.smul_pow, h, smul_smul, inv_pow, hαk, inv_mul_cancel₀ (by rw [← hαk]; exact pow_ne_zero _ hα0),
      one_smul]
  have h0 := tors hX hk h1
  refine ⟨α, ?_⟩
  rw [sub_eq_zero] at h0
  rw [← h0, smul_smul, mul_inv_cancel₀ hα0, one_smul]

end EigenvalueNearScalar
end DeRhamReciprocity
end
end
section

open scoped Matrix
open Polynomial

noncomputable section
namespace DeRhamReciprocity
namespace TameImageScalar
open BoundedMatrixTorsion EigenvalueNearScalar
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem eig_int [Nonempty ι] (A : Matrix ι ι (AutomorphyLiftingStatement.Ol p)) (γ : AutomorphyLiftingStatement.kl p)
    (hc : (A.map (IsLocalRing.residue (AutomorphyLiftingStatement.Ol p))).charpoly = (X - C γ) ^ (Fintype.card ι))
    (β : PadicAlgCl p) (hβ : β ∈ spectrum (PadicAlgCl p) (A.map (algebraMap (AutomorphyLiftingStatement.Ol p) (PadicAlgCl p)))) :
    ∃ β₀ : AutomorphyLiftingStatement.Ol p, algebraMap (AutomorphyLiftingStatement.Ol p) (PadicAlgCl p) β₀ = β ∧ IsLocalRing.residue (AutomorphyLiftingStatement.Ol p) β₀ = γ := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map] at hβ
  have hI : IsIntegral (AutomorphyLiftingStatement.Ol p) β := ⟨A.charpoly, Matrix.charpoly_monic _, by
    rw [← Polynomial.eval_map]; exact hβ⟩
  obtain ⟨β₀, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hI
  refine ⟨β₀, rfl, ?_⟩
  have h0 : A.charpoly.eval β₀ = 0 := by
    have := hβ.eq_zero
    rw [Polynomial.eval_map, Polynomial.eval₂_at_apply] at this
    exact (map_eq_zero_iff _ (IsFractionRing.injective (AutomorphyLiftingStatement.Ol p) (PadicAlgCl p))).1 this
  have h1 := congrArg (IsLocalRing.residue (AutomorphyLiftingStatement.Ol p)) h0
  rw [map_zero, ← Polynomial.eval₂_at_apply, ← Polynomial.eval_map, ← Matrix.charpoly_map, hc] at h1
  simp only [eval_pow, eval_sub, eval_X, eval_C] at h1
  exact sub_eq_zero.1 ((pow_eq_zero_iff (n := Fintype.card ι) Fintype.card_ne_zero).1 h1)

theorem unit_nat {b : ℕ} (hpb : ¬ p ∣ b) : IsUnit (b : AutomorphyLiftingStatement.Ol p) := by
  have hb : ‖(b : PadicAlgCl p)‖ = 1 := norm_coprime hpb
  have hm : (b : PadicAlgCl p)⁻¹ ∈ AutomorphyLiftingStatement.Ol p := by
    show Valued.v ((b : PadicAlgCl p)⁻¹) ≤ 1
    rw [PadicAlgCl.valuation_def, ← NNReal.coe_le_coe]
    simp [hb]
  have hb0 : (b : PadicAlgCl p) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hb
    exact zero_ne_one hb
  have hmul : (b : AutomorphyLiftingStatement.Ol p) * ⟨_, hm⟩ = 1 := Subtype.ext (by simp [hb0])
  exact isUnit_iff_exists_inv.2 ⟨_, hmul⟩

theorem scalar_of_tame [Nonempty ι] (A : GL ι (AutomorphyLiftingStatement.Ol p)) (γ : AutomorphyLiftingStatement.kl p)
    (hc : (A.val.map (IsLocalRing.residue (AutomorphyLiftingStatement.Ol p))).charpoly = (X - C γ) ^ (Fintype.card ι))
    {b : ℕ} (hb : 0 < b) (hpb : ¬ p ∣ b) {c : PadicAlgCl p}
    (h : (A.val.map (algebraMap (AutomorphyLiftingStatement.Ol p) (PadicAlgCl p))) ^ b = c • 1) :
    ∃ d : PadicAlgCl p, A.val.map (algebraMap (AutomorphyLiftingStatement.Ol p) (PadicAlgCl p)) = d • 1 := by
  set M := A.val.map (algebraMap (AutomorphyLiftingStatement.Ol p) (PadicAlgCl p)) with hMdef
  have hγ : γ ≠ 0 := by
    intro h0
    have hd := Matrix.det_eq_sign_charpoly_coeff (A.val.map (IsLocalRing.residue (AutomorphyLiftingStatement.Ol p)))
    rw [hc, h0, Polynomial.C_0, sub_zero, Polynomial.coeff_X_pow, if_neg (Ne.symm Fintype.card_ne_zero), mul_zero] at hd
    have hu : IsUnit A.val.det := (Matrix.isUnit_iff_isUnit_det _).1 A.isUnit
    have := (IsLocalRing.residue_ne_zero_iff_isUnit _).2 hu
    rw [RingHom.map_det] at this
    exact this hd
  obtain ⟨α, hα, v, hv, hMv⟩ := exists_eig M
  have hαb : α ^ b = c := eig_pow hv hMv h
  obtain ⟨α₀, hα₀, hrα⟩ := eig_int A.val γ hc α hα
  set Q : Polynomial (PadicAlgCl p) := ∑ i ∈ Finset.range b, X ^ i * C (α ^ (b - 1 - i)) with hQ
  have hQM : (M - α • 1) * Polynomial.aeval M Q = 0 := by
    have e : Polynomial.aeval M Q = ∑ i ∈ Finset.range b, M ^ i * (α • (1 : Matrix ι ι (PadicAlgCl p))) ^ (b - 1 - i) := by
      rw [hQ, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, Polynomial.aeval_X_pow, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, _root_.smul_pow, one_pow]
    rw [e, (Commute.smul_right (Commute.one_right M) α).mul_geom_sum₂, h, _root_.smul_pow, one_pow, hαb, sub_self]
  have hQu : IsUnit (Polynomial.aeval M Q) := by
    by_contra hn
    have h0 : (0 : PadicAlgCl p) ∈ spectrum (PadicAlgCl p) (Polynomial.aeval M Q) := (spectrum.zero_mem_iff (PadicAlgCl p)).2 hn
    rw [spectrum.map_polynomial_aeval_of_nonempty M Q ⟨α, hα⟩] at h0
    obtain ⟨β, hβ, hβ0⟩ := h0
    obtain ⟨β₀, rfl, hrβ⟩ := eig_int A.val γ hc β hβ
    have e : Q.eval (algebraMap (AutomorphyLiftingStatement.Ol p) (PadicAlgCl p) β₀) =
        algebraMap (AutomorphyLiftingStatement.Ol p) (PadicAlgCl p) (∑ i ∈ Finset.range b, β₀ ^ i * α₀ ^ (b - 1 - i)) := by
      rw [hQ, ← hα₀]
      simp [Polynomial.eval_finsetSum]
    simp only at hβ0
    rw [hβ0] at e
    have e2 := (map_eq_zero_iff _ (IsFractionRing.injective (AutomorphyLiftingStatement.Ol p) (PadicAlgCl p))).1 e.symm
    have e3 := congrArg (IsLocalRing.residue (AutomorphyLiftingStatement.Ol p)) e2
    rw [map_sum, map_zero] at e3
    have e4 : ∑ i ∈ Finset.range b, IsLocalRing.residue (AutomorphyLiftingStatement.Ol p) (β₀ ^ i * α₀ ^ (b - 1 - i)) =
        (b : AutomorphyLiftingStatement.kl p) * γ ^ (b - 1) := by
      rw [Finset.sum_congr rfl (g := fun _ => γ ^ (b - 1))]
      · simp
      · intro i hi
        rw [map_mul, map_pow, map_pow, hrβ, hrα, ← pow_add]
        congr 1
        have := Finset.mem_range.1 hi
        omega
    rw [e4] at e3
    have hbu : (b : AutomorphyLiftingStatement.kl p) ≠ 0 := by
      have := (IsLocalRing.residue_ne_zero_iff_isUnit _).2 (unit_nat (p := p) hpb)
      simpa using this
    exact mul_ne_zero hbu (pow_ne_zero _ hγ) e3
  refine ⟨α, ?_⟩
  exact sub_eq_zero.1 ((hQu.mul_left_eq_zero).1 hQM)

end TameImageScalar
end DeRhamReciprocity
end
end
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity
namespace AdjointIrreducibleSchur
variable {F : Type} [Field F] [IsAlgClosed F] [CharZero F] {m : ℕ}

def AdI (P : Set (GL (Fin m) F)) : Prop := ∀ W : Submodule F (Matrix (Fin m) (Fin m) F),
  (∀ X ∈ W, X.trace = 0) → (∀ g ∈ P, ∀ X ∈ W, g.val * X * g⁻¹.val ∈ W) → W = ⊥ ∨ ∀ X, X.trace = 0 → X ∈ W

omit [IsAlgClosed F] [CharZero F] in
theorem trace_conj (z : GL (Fin m) F) (X : Matrix (Fin m) (Fin m) F) : (z.val * X * z⁻¹.val).trace = X.trace := by
  rw [Matrix.trace_mul_comm, ← mul_assoc, Units.inv_mul, one_mul]

theorem schur (hm : 2 ≤ m) (P : Set (GL (Fin m) F)) (hP : AdI P) (z : GL (Fin m) F)
    (hz : ∀ g ∈ P, ∃ c : F, z.val * g.val = c • (g.val * z.val)) : ∃ d : F, z.val = d • 1 := by
  classical
  set T := LinearMap.ker (Matrix.traceLinearMap (Fin m) F F) with hT
  have memT : ∀ X, X ∈ T ↔ X.trace = 0 := fun X => by simp [hT]
  let cz : Matrix (Fin m) (Fin m) F →ₗ[F] Matrix (Fin m) (Fin m) F :=
    (LinearMap.mulLeft F z.val).comp (LinearMap.mulRight F z⁻¹.val)
  have hcz : ∀ X, cz X = z.val * X * z⁻¹.val := fun X => by simp [cz, mul_assoc]
  let f : T →ₗ[F] T := cz.restrict (p := T) (q := T) fun X hX => by
    rw [memT, hcz, trace_conj]; exact (memT X).1 hX
  have i0 : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have hE : Matrix.single (⟨0, by omega⟩ : Fin m) ⟨1, by omega⟩ (1 : F) ∈ T := by
    rw [memT, Matrix.trace_single_eq_of_ne _ _ _ i0]
  have : Nontrivial T := ⟨⟨⟨_, hE⟩, 0, by
    intro h
    have := congrArg (fun Y : T => (Y : Matrix (Fin m) (Fin m) F) ⟨0, by omega⟩ ⟨1, by omega⟩) h
    simp at this⟩⟩
  obtain ⟨lam, hlam⟩ := Module.End.exists_eigenvalue f
  obtain ⟨Y, hY⟩ := hlam.exists_hasEigenvector
  have hYf := hY.apply_eq_smul
  have hY0 : (Y : Matrix (Fin m) (Fin m) F) ≠ 0 := fun h => hY.2 (Subtype.ext h)
  let W : Submodule F (Matrix (Fin m) (Fin m) F) :=
    { carrier := {X | X.trace = 0 ∧ z.val * X = lam • (X * z.val)}
      add_mem' := by
        rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
        refine ⟨by rw [Matrix.trace_add, ha, hb, add_zero], ?_⟩
        rw [mul_add, ha', hb', add_mul, smul_add]
      zero_mem' := by simp
      smul_mem' := by
        rintro c a ⟨ha, ha'⟩
        refine ⟨by rw [Matrix.trace_smul, ha, smul_zero], ?_⟩
        rw [Matrix.mul_smul, ha', Matrix.smul_mul, smul_comm] }
  have hzY : z.val * (Y : Matrix (Fin m) (Fin m) F) = lam • ((Y : Matrix (Fin m) (Fin m) F) * z.val) := by
    have e := congrArg Subtype.val hYf
    simp only [f, LinearMap.coe_restrict_apply, hcz, SetLike.val_smul] at e
    calc z.val * (Y : Matrix (Fin m) (Fin m) F) = z.val * Y * z⁻¹.val * z.val := by
          rw [mul_assoc _ z⁻¹.val, Units.inv_mul, mul_one]
      _ = lam • ((Y : Matrix (Fin m) (Fin m) F) * z.val) := by rw [e, Matrix.smul_mul]
  have hWall := hP W (fun X hX => hX.1) (by
    rintro g hg X ⟨hX, hX'⟩
    obtain ⟨c, hc⟩ := hz g hg
    refine ⟨by rw [trace_conj, hX], ?_⟩
    have hg' : g⁻¹.val * z.val = c • (z.val * g⁻¹.val) := by
      calc g⁻¹.val * z.val = g⁻¹.val * (z.val * g.val) * g⁻¹.val := by
            simp only [mul_assoc, Units.mul_inv, mul_one]
        _ = c • (z.val * g⁻¹.val) := by
            rw [hc, Matrix.mul_smul, Matrix.smul_mul, ← mul_assoc, Units.inv_mul, one_mul]
    calc z.val * (g.val * X * g⁻¹.val) = (z.val * g.val) * X * g⁻¹.val := by simp only [mul_assoc]
      _ = c • (g.val * (z.val * X) * g⁻¹.val) := by rw [hc]; simp only [Matrix.smul_mul, mul_assoc]
      _ = lam • (g.val * X * (c • (z.val * g⁻¹.val))) := by
          rw [hX']; simp only [Matrix.smul_mul, Matrix.mul_smul, mul_assoc, smul_smul, mul_comm c lam]
      _ = lam • (g.val * X * g⁻¹.val * z.val) := by rw [← hg']; simp only [mul_assoc])
  have hall : ∀ X : Matrix (Fin m) (Fin m) F, X.trace = 0 → z.val * X = lam • (X * z.val) := by
    rcases hWall with h | h
    · exfalso
      have : (Y : Matrix (Fin m) (Fin m) F) ∈ W := ⟨(memT _).1 Y.2, hzY⟩
      rw [h] at this
      exact hY0 ((Submodule.mem_bot F).1 this)
    · exact fun X hX => (h X hX).2
  set X0 := z.val - (z.val.trace / (m : F)) • (1 : Matrix (Fin m) (Fin m) F) with hX0
  have hm0 : (m : F) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hX0t : X0.trace = 0 := by
    rw [hX0, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
      div_mul_cancel₀ _ hm0, sub_self]
  have hcomm : z.val * X0 = X0 * z.val := by
    rw [hX0, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul]
  by_cases h0 : X0 = 0
  · exact ⟨z.val.trace / (m : F), sub_eq_zero.1 h0⟩
  have hl1 : lam = 1 := by
    by_contra hl
    have e := hall X0 hX0t
    rw [hcomm] at e
    have e2 : (1 - lam) • (X0 * z.val) = 0 := by rw [sub_smul, one_smul, ← e, sub_self]
    rcases smul_eq_zero.1 e2 with h | h
    · exact hl (sub_eq_zero.1 h).symm
    · apply h0
      have := congrArg (· * z⁻¹.val) h
      simpa [mul_assoc] using this
  obtain ⟨a, ha⟩ := Matrix.mem_range_scalar_of_commute_transvectionStruct (M := z.val) fun t => by
    have htr : (Matrix.single t.i t.j t.c).trace = 0 := Matrix.trace_single_eq_of_ne _ _ _ t.hij
    have e := hall _ htr
    rw [hl1, one_smul] at e
    show (Matrix.transvection t.i t.j t.c) * z.val = z.val * Matrix.transvection t.i t.j t.c
    rw [Matrix.transvection, add_mul, mul_add, one_mul, mul_one, e]
  exact ⟨a, by rw [← ha]; simp [Matrix.smul_one_eq_diagonal]⟩

theorem not_all_scalar (hm : 2 ≤ m) (P : Set (GL (Fin m) F)) (hP : AdI P) (h : ∀ g ∈ P, ∃ d : F, g.val = d • 1) :
    False := by
  classical
  have i0 : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  set E := Matrix.single (⟨0, by omega⟩ : Fin m) (⟨1, by omega⟩ : Fin m) (1 : F) with hE
  rcases hP (Submodule.span F {E}) (by
    intro X hX
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hX
    rw [Matrix.trace_smul, hE, Matrix.trace_single_eq_of_ne _ _ _ i0, smul_zero]) (by
    intro g hg X hX
    obtain ⟨d, hd⟩ := h g hg
    have : g.val * X = X * g.val := by rw [hd, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]
    rw [this, mul_assoc, Units.mul_inv, mul_one]
    exact hX) with hb | ha
  · have : E ∈ Submodule.span F {E} := Submodule.subset_span rfl
    rw [hb, Submodule.mem_bot] at this
    have := congrFun (congrFun this ⟨0, by omega⟩) ⟨1, by omega⟩
    simp [hE] at this
  · have := ha (Matrix.single (⟨1, by omega⟩ : Fin m) ⟨0, by omega⟩ (1 : F))
      (Matrix.trace_single_eq_of_ne _ _ _ i0.symm)
    obtain ⟨a, ha'⟩ := Submodule.mem_span_singleton.1 this
    have := congrFun (congrFun ha' ⟨1, by omega⟩) ⟨0, by omega⟩
    simp [hE, Fin.ext_iff] at this

end AdjointIrreducibleSchur
end DeRhamReciprocity
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial

noncomputable section
namespace DeRhamReciprocity
namespace CyclotomicCommutators
variable {p : ℕ} [Fact p.Prime]

theorem eps_mul (a b : G) : eps p (a * b) = eps p a * eps p b := by
  have : (a * b).toRingEquiv = a.toRingEquiv * b.toRingEquiv := rfl
  simp [eps, this]

theorem eps_one : eps p 1 = 1 := by
  have : (1 : G).toRingEquiv = 1 := rfl
  simp [eps, this]

variable (p) in
def cyclotomicCharacterHom : G →* Ql p := { toFun := eps p, map_one' := eps_one, map_mul' := eps_mul }

theorem gal_anti {E E' : Fld} (h : E ≤ E') : Gal E' ≤ Gal E := IntermediateField.fixingSubgroup_le h

theorem gal_nhds (E : Fld) [FiniteDimensional ℚ E] : (Gal E : Set G) ∈ nhds (1 : G) :=
  (krullTopology_mem_nhds_one_iff ℚ Qb _).2 ⟨E, inferInstance, le_rfl⟩

theorem gal_finiteIndex (E : Fld) [FiniteDimensional ℚ E] : (Gal E).FiniteIndex := by
  have ho : IsOpen (Gal E : Set G) := Subgroup.isOpen_of_mem_nhds _ (gal_nhds E)
  have : Finite (G ⧸ Gal E) := Subgroup.quotient_finite_of_isOpen _ ho
  exact Subgroup.finiteIndex_of_finite_quotient

theorem gen_mul {m : ℕ} {N : Fld} {A : Rep m (Ol p)} (hrep : IsRep (Gal N) A) {a b : G} (ha : a ∈ Gal N)
    (hb : b ∈ Gal N) : gen A (a * b) = gen A a * gen A b := by
  unfold gen
  rw [hrep.1 a ha b hb, map_mul]

theorem comm_val {m : ℕ} {u v : GL (Fin m) (Ql p)} {d : Ql p} (h : (u * v * u⁻¹ * v⁻¹).val = d • 1) :
    u.val * v.val = d • (v.val * u.val) := by
  have e : u * v = (u * v * u⁻¹ * v⁻¹) * (v * u) := by group
  have := congrArg Units.val e
  rw [Units.val_mul, Units.val_mul, h, Units.val_mul, Matrix.smul_mul, one_mul] at this
  exact this

theorem mem_center_gl_iff_scalar {m : ℕ} (g : GL (Fin m) (Ql p)) : g ∈ Subgroup.center (GL (Fin m) (Ql p)) ↔ ∃ d : Ql p, g.val = d • 1 := by
  rw [Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar]
  constructor
  · rintro ⟨d, hd⟩
    exact ⟨d, by rw [← hd]; simp [Matrix.smul_one_eq_diagonal]⟩
  · rintro ⟨d, hd⟩
    exact ⟨d, by rw [hd]; simp [Matrix.smul_one_eq_diagonal]⟩

end CyclotomicCommutators
end DeRhamReciprocity
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial

noncomputable section
namespace DeRhamReciprocity
namespace BoundedMatrixGroups
open CyclotomicCommutators BoundedMatrixTorsion

theorem cmBase_second_statement : JDb := by
  intro p m _ N N' A hm hN hN' hrep had hsc
  by_contra hno
  have hsp : ∀ g ∈ CyclotomicTowerGalois p (N ⊔ N'), ∃ k : ℕ, 0 < k ∧ ∃ c : Ql p, (gen A g).val ^ k = c • 1 := by
    intro g hg
    by_contra hc
    push Not at hc
    exact hno ⟨g, hg, fun k hk c => hc k hk c⟩
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  let a : Gal N →* GL (Fin m) (Ql p) := MonoidHom.mk' (fun g => gen A g.1) fun x y => gen_mul hrep x.2 y.2
  have ha : ∀ g : Gal N, a g = gen A g.1 := fun g => rfl
  let S : Subgroup (Gal N) := (Subgroup.center (GL (Fin m) (Ql p))).comap a
  have hS : ∀ g, g ∈ S ↔ ∃ d : Ql p, (gen A g.1).val = d • 1 := fun g => mem_center_gl_iff_scalar (a g)
  let H : Subgroup (Gal N) := ((cyclotomicCharacterHom p).comp (Gal N).subtype).ker
  have hH : ∀ g : Gal N, g ∈ H ↔ eps p g.1 = 1 := fun g => Iff.rfl
  have hcont : ContinuousAt (fun g => (gen A g).val) 1 :=
    hrep.2.continuousAt (Filter.mem_of_superset (gal_nhds N) subset_rfl)
  have hone : (gen A 1).val = 1 := by
    have h1 := gen_mul hrep (Gal N).one_mem (Gal N).one_mem
    rw [mul_one] at h1
    rw [(mul_eq_left.1 h1.symm), Units.val_one]
  have hq2 : 0 < qn p ^ 2 := pow_pos normPrime_pos 2
  have hO : IsOpen {M : Matrix (Fin m) (Fin m) (Ql p) | ∀ i j, ‖M i j - (1 : Matrix (Fin m) (Fin m) (Ql p)) i j‖ < qn p ^ 2} := by
    have : {M : Matrix (Fin m) (Fin m) (Ql p) | ∀ i j, ‖M i j - (1 : Matrix (Fin m) (Fin m) (Ql p)) i j‖ < qn p ^ 2} =
        ⋂ i, ⋂ j, {M | ‖M i j - (1 : Matrix (Fin m) (Fin m) (Ql p)) i j‖ < qn p ^ 2} := by ext; simp
    rw [this]
    refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
    exact isOpen_lt (by fun_prop) continuous_const
  have hV : (fun g => (gen A g).val) ⁻¹' {M | ∀ i j, ‖M i j - (1 : Matrix (Fin m) (Fin m) (Ql p)) i j‖ < qn p ^ 2} ∈ nhds (1 : G) :=
    hcont.preimage_mem_nhds (hO.mem_nhds (by simp [hone, hq2]))
  obtain ⟨E, hE, hEV⟩ := (krullTopology_mem_nhds_one_iff ℚ Qb _).1 hV
  set L : Fld := E ⊔ (N ⊔ N') with hL
  have : FiniteDimensional ℚ (N ⊔ N' : Fld) := IntermediateField.finiteDimensional_sup _ _
  have : FiniteDimensional ℚ L := IntermediateField.finiteDimensional_sup _ _
  have hLE : Gal L ≤ Gal E := gal_anti le_sup_left
  have hLN : Gal L ≤ Gal (N ⊔ N') := gal_anti le_sup_right
  let F : Subgroup (Gal N) := (Gal L).subgroupOf (Gal N)
  have : (Gal L).FiniteIndex := gal_finiteIndex L
  have : F.FiniteIndex := inferInstance
  have near : ∀ g : Gal N, g.1 ∈ Gal L → Bd (qn p ^ 2) ((gen A g.1).val - 1) := by
    intro g hg i j
    exact (hEV (hLE hg) i j).le
  have hHF : H ⊓ F ≤ S := by
    rintro g ⟨hgH, hgF⟩
    obtain ⟨k, hk, c, hc⟩ := hsp g.1 ⟨hLN hgF, (hH g).1 hgH⟩
    exact (hS g).2 (EigenvalueNearScalar.scalar_of_near (near g hgF) hk hc)
  have hpow : ∀ (z : Gal N) (E : ℕ), (gen A (z ^ E).1).val = (gen A z.1).val ^ E := by
    intro z E
    rw [← ha, ← ha, map_pow, Units.val_pow_eq_pow_val]
  have h1 : ∀ z ∈ F, ∀ E : ℕ, 0 < E → z ^ E ∈ S → z ∈ S := by
    intro z hz E hE hzE
    obtain ⟨d, hd⟩ := (hS _).1 hzE
    rw [hpow] at hd
    exact (hS z).2 (EigenvalueNearScalar.scalar_of_near (near z hz) hE hd)
  have hPad : AdjointIrreducibleSchur.AdI (Set.range a) := by
    intro W hW hst
    exact had W hW fun g hg X hX => hst (a ⟨g, hg⟩) ⟨_, rfl⟩ X hX
  have hz : ∀ z : Gal N, (∀ w, z * w * z⁻¹ * w⁻¹ ∈ S) → z ∈ S := by
    intro z hw
    refine (hS z).2 (AdjointIrreducibleSchur.schur hm (Set.range a) hPad (a z) ?_)
    rintro _ ⟨w, rfl⟩
    obtain ⟨d, hd⟩ := (hS _).1 (hw w)
    refine ⟨d, comm_val ?_⟩
    rw [← ha, map_mul, map_mul, map_mul, map_inv, map_inv] at hd
    exact hd
  have h3 : ∀ z : Gal N, ∀ E : ℕ, 0 < E → z ^ E ∈ S → ∃ a' : ℕ, z ^ p ^ a' ∈ S := by
    intro z E hE hzE
    obtain ⟨e, b, hpb, hEb⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := E) (by omega) p
      (Fact.out : p.Prime).one_lt.ne'
    refine ⟨e, ?_⟩
    set w := z ^ p ^ e
    obtain ⟨d, hd⟩ := (hS _).1 hzE
    rw [hEb, pow_mul, hpow] at hd
    obtain ⟨γ, hγ⟩ := hsc w.1 w.2
    have hb : 0 < b := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hEb; omega
    refine (hS w).2 (TameImageScalar.scalar_of_tame (A w.1) γ ?_ hb hpb hd)
    rw [Fintype.card_fin]
    exact hγ
  have hall := CenterExponentGroupTheory.all_mem p S H F hHF (by
    intro x y
    rw [hH]
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    have ex := (cyclotomicCharacterHom p).map_mul x.1 x.1⁻¹
    have ey := (cyclotomicCharacterHom p).map_mul y.1 y.1⁻¹
    rw [mul_inv_cancel, map_one] at ex ey
    show cyclotomicCharacterHom p _ = 1
    simp only [map_mul]
    linear_combination (cyclotomicCharacterHom p y.1 * cyclotomicCharacterHom p y.1⁻¹) * ex.symm + ey.symm) hz h1 h3
  exact AdjointIrreducibleSchur.not_all_scalar hm (Set.range a) hPad (by
    rintro _ ⟨g, rfl⟩
    exact (hS g).1 (hall g))

end BoundedMatrixGroups
end DeRhamReciprocity
end
end
section

open scoped Matrix
open Matrix

noncomputable section
namespace DeRhamReciprocity
namespace BlockDecompositionTrace
variable {F : Type} [Field F] {m n : ℕ}

def blockDiagonalUnit (x : GL (Fin m) F) (y : GL (Fin n) F) : GL (Fin m ⊕ Fin n) F :=
  ⟨fromBlocks x.val 0 0 y.val, fromBlocks x⁻¹.val 0 0 y⁻¹.val, by simp [fromBlocks_multiply],
    by simp [fromBlocks_multiply]⟩

def blk {Γ : Type} [Group Γ] (a : Γ →* GL (Fin m) F) (r : Γ →* GL (Fin n) F) : Γ →* GL (Fin m ⊕ Fin n) F :=
  MonoidHom.mk' (fun g => blockDiagonalUnit (a g) (r g)) fun x y => by
    apply Units.ext
    simp [blockDiagonalUnit, fromBlocks_multiply]

theorem blk_val {Γ : Type} [Group Γ] (a : Γ →* GL (Fin m) F) (r : Γ →* GL (Fin n) F) (g : Γ) :
    (blk a r g).val = fromBlocks (a g).val 0 0 (r g).val := rfl

theorem blk_inv_val {Γ : Type} [Group Γ] (a : Γ →* GL (Fin m) F) (r : Γ →* GL (Fin n) F) (g : Γ) :
    ((blk a r g)⁻¹).val = fromBlocks (a g)⁻¹.val 0 0 (r g)⁻¹.val := rfl

def p11 : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) F →ₗ[F] Matrix (Fin m) (Fin m) F :=
  { toFun := toBlocks₁₁, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
def p22 : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) F →ₗ[F] Matrix (Fin n) (Fin n) F :=
  { toFun := toBlocks₂₂, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
def p12 : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) F →ₗ[F] Matrix (Fin m) (Fin n) F :=
  { toFun := toBlocks₁₂, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
def p21 : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) F →ₗ[F] Matrix (Fin n) (Fin m) F :=
  { toFun := toBlocks₂₁, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

variable (m) in
def tlL : Matrix (Fin m) (Fin m) F →ₗ[F] Matrix (Fin m) (Fin m) F :=
  LinearMap.id - LinearMap.smulRight (Matrix.traceLinearMap (Fin m) F F) ((m : F)⁻¹ • (1 : Matrix (Fin m) (Fin m) F))

theorem tracelessPart_apply (X : Matrix (Fin m) (Fin m) F) : tlL m X = X - (X.trace / (m : F)) • 1 := by
  simp [tlL, smul_smul, div_eq_mul_inv]

theorem trace_tracelessPart [CharZero F] (hm : m ≠ 0) (X : Matrix (Fin m) (Fin m) F) : (tlL m X).trace = 0 := by
  have hm0 : (m : F) ≠ 0 := Nat.cast_ne_zero.2 hm
  rw [tracelessPart_apply, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
    div_mul_cancel₀ _ hm0, sub_self]

theorem tracelessPart_conj (g : GL (Fin m) F) (X : Matrix (Fin m) (Fin m) F) :
    tlL m (g.val * X * g⁻¹.val) = g.val * tlL m X * g⁻¹.val := by
  rw [tracelessPart_apply, tracelessPart_apply, AdjointIrreducibleSchur.trace_conj, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one,
    Units.mul_inv]

theorem eq_scalar_of_tracelessPart_eq_zero {X : Matrix (Fin m) (Fin m) F} (h : tlL m X = 0) : X = (X.trace / (m : F)) • 1 := by
  rw [tracelessPart_apply] at h
  exact sub_eq_zero.1 h

theorem eq_tracelessPart_add_scalar [CharZero F] (X : Matrix (Fin m) (Fin m) F) : X = tlL m X + (X.trace / (m : F)) • 1 := by
  rw [tracelessPart_apply, sub_add_cancel]

theorem tracelessPart_of_trace_eq_zero {X : Matrix (Fin m) (Fin m) F} (h : X.trace = 0) : tlL m X = X := by
  rw [tracelessPart_apply, h, zero_div, zero_smul, sub_zero]

theorem decomp {X : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) F} (h12 : p12 X = 0) (h21 : p21 X = 0) :
    X = fromBlocks (p11 X) 0 0 (p22 X) := by
  conv_lhs => rw [← fromBlocks_toBlocks X]
  rw [show X.toBlocks₁₂ = 0 from h12, show X.toBlocks₂₁ = 0 from h21]
  rfl

end BlockDecompositionTrace
end DeRhamReciprocity
end
end
section

open scoped Matrix
open Matrix

noncomputable section
namespace DeRhamReciprocity
namespace BlockConjugationDichotomy
open BlockDecompositionTrace
variable {F : Type} [Field F] [CharZero F] [IsAlgClosed F] {m n : ℕ}

omit [CharZero F] [IsAlgClosed F] in
theorem conj_blocks {Γ : Type} [Group Γ] (a : Γ →* GL (Fin m) F) (r : Γ →* GL (Fin n) F) (g : Γ)
    {X : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) F} (h12 : p12 X = 0) (h21 : p21 X = 0) :
    (blk a r g).val * X * ((blk a r g)⁻¹).val =
      fromBlocks ((a g).val * p11 X * (a g)⁻¹.val) 0 0 ((r g).val * p22 X * (r g)⁻¹.val) := by
  conv_lhs => rw [decomp h12 h21]
  rw [blk_val, blk_inv_val, fromBlocks_multiply, fromBlocks_multiply]
  simp

omit [CharZero F] [IsAlgClosed F] in
theorem upperLeft_fromBlocks (A : Matrix (Fin m) (Fin m) F) (B : Matrix (Fin m) (Fin n) F) (C : Matrix (Fin n) (Fin m) F)
    (D : Matrix (Fin n) (Fin n) F) : p11 (fromBlocks A B C D) = A := toBlocks_fromBlocks₁₁ _ _ _ _
omit [CharZero F] [IsAlgClosed F] in
theorem lowerRight_fromBlocks (A : Matrix (Fin m) (Fin m) F) (B : Matrix (Fin m) (Fin n) F) (C : Matrix (Fin n) (Fin m) F)
    (D : Matrix (Fin n) (Fin n) F) : p22 (fromBlocks A B C D) = D := toBlocks_fromBlocks₂₂ _ _ _ _

theorem lie_subalgebra_dichotomy {Γ : Type} [Group Γ] (a : Γ →* GL (Fin m) F) (r : Γ →* GL (Fin n) F) (S : Subgroup Γ)
    (L : Submodule F (Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) F)) (hbr : ∀ X ∈ L, ∀ Y ∈ L, X * Y - Y * X ∈ L)
    (hblk : ∀ X ∈ L, p12 X = 0 ∧ p21 X = 0)
    (hconj : ∀ g ∈ S, ∀ X ∈ L, (blk a r g).val * X * ((blk a r g)⁻¹).val ∈ L) (hm : 2 ≤ m)
    (hirr : AdjointIrreducibleSchur.AdI (a '' S)) (hX0 : ∃ X0 ∈ L, ∀ c : F, p11 X0 ≠ c • 1) :
    (∀ i j : Fin m, i ≠ j → ∀ c : F, fromBlocks (single i j c) 0 0 (0 : Matrix (Fin n) (Fin n) F) ∈ L) ∨
    ∃ f : L.map p22 →ₗ[F] Matrix (Fin m) (Fin m) F, (∀ X, X.trace = 0 ↔ X ∈ LinearMap.range f) ∧
      ∀ g ∈ S, ∀ X : L.map p22, ∃ h : (r g).val * X.1 * (r g)⁻¹.val ∈ L.map p22,
        f ⟨_, h⟩ = (a g).val * f X * (a g)⁻¹.val := by
  have hm0 : m ≠ 0 := by omega
  have hc11 : ∀ g ∈ S, ∀ X ∈ L, p11 ((blk a r g).val * X * ((blk a r g)⁻¹).val) = (a g).val * p11 X * (a g)⁻¹.val :=
    fun g _ X hX => by rw [conj_blocks a r g (hblk X hX).1 (hblk X hX).2, upperLeft_fromBlocks]
  have hc22 : ∀ g ∈ S, ∀ X ∈ L, p22 ((blk a r g).val * X * ((blk a r g)⁻¹).val) = (r g).val * p22 X * (r g)⁻¹.val :=
    fun g _ X hX => by rw [conj_blocks a r g (hblk X hX).1 (hblk X hX).2, lowerRight_fromBlocks]
  let T0 : Submodule F (Matrix (Fin m) (Fin m) F) :=
    { carrier := {Z | ∃ X ∈ L, p22 X = 0 ∧ Z = tlL m (p11 X)}
      add_mem' := by
        rintro _ _ ⟨X, hX, hX2, rfl⟩ ⟨Y, hY, hY2, rfl⟩
        exact ⟨X + Y, L.add_mem hX hY, by simp [hX2, hY2], by simp⟩
      zero_mem' := ⟨0, L.zero_mem, by simp, by simp⟩
      smul_mem' := by
        rintro c _ ⟨X, hX, hX2, rfl⟩
        exact ⟨c • X, L.smul_mem c hX, by simp [hX2], by simp⟩ }
  have htraceZeroOnT : ∀ Z ∈ T0, Z.trace = 0 := by
    rintro _ ⟨X, -, -, rfl⟩
    exact trace_tracelessPart hm0 _
  have hconjStableT : ∀ g ∈ a '' S, ∀ Z ∈ T0, g.val * Z * g⁻¹.val ∈ T0 := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨X, hX, hX2, rfl⟩
    refine ⟨_, hconj x hx X hX, by rw [hc22 x hx X hX, hX2]; simp, ?_⟩
    rw [hc11 x hx X hX, tracelessPart_conj]
  rcases hirr T0 htraceZeroOnT hconjStableT with h0 | hall
  · right
    have hlift : ∀ Y : L.map p22, ∃ X ∈ L, p22 X = Y.1 := fun Y => by
      obtain ⟨X, hX, e⟩ := Submodule.mem_map.1 Y.2
      exact ⟨X, hX, e⟩
    choose lf hlfL hlf2 using hlift
    have hwd : ∀ X ∈ L, ∀ X' ∈ L, p22 X = p22 X' → tlL m (p11 X) = tlL m (p11 X') := by
      intro X hX X' hX' h
      have hmem : tlL m (p11 (X - X')) ∈ T0 := ⟨X - X', L.sub_mem hX hX', by simp [h], rfl⟩
      rw [h0] at hmem
      have := (Submodule.mem_bot F).1 hmem
      rw [map_sub, map_sub, sub_eq_zero] at this
      exact this
    let f : L.map p22 →ₗ[F] Matrix (Fin m) (Fin m) F :=
      { toFun := fun Y => tlL m (p11 (lf Y))
        map_add' := fun Y Y' => by
          rw [hwd (lf (Y + Y')) (hlfL _) (lf Y + lf Y') (L.add_mem (hlfL Y) (hlfL Y'))
            (by rw [map_add, hlf2, hlf2, hlf2]; rfl), map_add, map_add]
        map_smul' := fun c Y => by
          rw [hwd (lf (c • Y)) (hlfL _) (c • lf Y) (L.smul_mem c (hlfL Y))
            (by rw [map_smul, hlf2, hlf2]; rfl), map_smul, map_smul]
          rfl }
    have hf : ∀ X ∈ L, ∀ h : p22 X ∈ L.map p22, f ⟨p22 X, h⟩ = tlL m (p11 X) := fun X hX h =>
      hwd _ (hlfL _) X hX (hlf2 _)
    refine ⟨f, fun Z => ⟨fun hZ => ?_, ?_⟩, ?_⟩
    · rcases hirr (LinearMap.range f) (by rintro _ ⟨Y, rfl⟩; exact trace_tracelessPart hm0 _) (by
        rintro _ ⟨x, hx, rfl⟩ _ ⟨Y, rfl⟩
        have hC := hconj x hx _ (hlfL Y)
        refine ⟨⟨_, Submodule.mem_map_of_mem hC⟩, ?_⟩
        rw [hf _ hC, hc11 x hx _ (hlfL Y), tracelessPart_conj]
        rfl) with hb | hall'
      · exfalso
        obtain ⟨X0, hX0L, hX0n⟩ := hX0
        have hmem : f ⟨p22 X0, Submodule.mem_map_of_mem hX0L⟩ ∈ LinearMap.range f := ⟨_, rfl⟩
        rw [hb, hf X0 hX0L] at hmem
        exact hX0n _ (eq_scalar_of_tracelessPart_eq_zero ((Submodule.mem_bot F).1 hmem))
      · exact hall' Z hZ
    · rintro ⟨Y, rfl⟩
      exact trace_tracelessPart hm0 _
    · intro g hg Y
      have hC := hconj g hg _ (hlfL Y)
      have e : (r g).val * Y.1 * (r g)⁻¹.val = p22 ((blk a r g).val * lf Y * ((blk a r g)⁻¹).val) := by
        rw [hc22 g hg _ (hlfL Y), hlf2]
      refine ⟨e ▸ Submodule.mem_map_of_mem hC, ?_⟩
      have e2 : (⟨(r g).val * Y.1 * (r g)⁻¹.val, e ▸ Submodule.mem_map_of_mem hC⟩ : L.map p22) =
          ⟨_, Submodule.mem_map_of_mem hC⟩ := Subtype.ext e
      rw [e2, hf _ hC, hc11 g hg _ (hlfL Y), tracelessPart_conj]
      rfl
  · left
    intro i j hij c
    have hD : (single i i (1 : F) - single j j 1).trace = 0 := by simp [trace_sub]
    have hU : (single i j (1 : F)).trace = 0 := trace_single_eq_of_ne _ _ _ hij
    obtain ⟨XD, hXD, hXD2, eD⟩ := hall _ hD
    obtain ⟨XU, hXU, hXU2, eU⟩ := hall _ hU
    have dD := decomp (hblk XD hXD).1 (hblk XD hXD).2
    have dU := decomp (hblk XU hXU).1 (hblk XU hXU).2
    rw [hXD2] at dD
    rw [hXU2] at dU
    obtain ⟨μ, hμ⟩ : ∃ μ : F, p11 XD = (single i i (1 : F) - single j j 1) + μ • 1 := ⟨_, by rw [eD]; exact eq_tracelessPart_add_scalar _⟩
    obtain ⟨ν, hν⟩ : ∃ ν : F, p11 XU = single i j (1 : F) + ν • 1 := ⟨_, by rw [eU]; exact eq_tracelessPart_add_scalar _⟩
    have hfirst : p11 XD * p11 XU - p11 XU * p11 XD = single i j (2 : F) := by
      rw [hμ, hν]
      have z1 : single j j (1 : F) * single i j 1 = 0 := by simp [single_mul_single_of_ne, hij, hij.symm]
      have z2 : single i j (1 : F) * single i i 1 = 0 := by simp [single_mul_single_of_ne, hij, hij.symm]
      simp only [add_mul, mul_add, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
        single_mul_single_same, z1, z2, smul_smul]
      rw [show (2 : F) = 1 + 1 by norm_num, single_add, mul_comm ν μ]
      abel
    have key : XD * XU - XU * XD = fromBlocks (single i j (2 : F)) 0 0 (0 : Matrix (Fin n) (Fin n) F) := by
      rw [← hfirst]
      conv_lhs => rw [dD, dU]
      rw [fromBlocks_multiply, fromBlocks_multiply, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
      simp [sub_eq_add_neg]
    have hY : (c / 2) • (XD * XU - XU * XD) ∈ L := L.smul_mem _ (hbr XD hXD XU hXU)
    rw [key, fromBlocks_smul, smul_zero, smul_zero, smul_zero, smul_single, smul_eq_mul,
      div_mul_cancel₀ c two_ne_zero] at hY
    exact hY

end BlockConjugationDichotomy
end DeRhamReciprocity
end
end
section

open scoped Matrix
open Matrix

noncomputable section
namespace DeRhamReciprocity
namespace ConjugationEquivariantSubspace
open BlockDecompositionTrace
variable {F : Type} [Field F] [CharZero F] [IsAlgClosed F] {m n : ℕ}

theorem core (hLA : ZariskiLieAlgebraProperties) (hLB : LogarithmInZariskiLieAlgebra) {Γ : Type} [Group Γ] (a : Γ →* GL (Fin m) F) (r : Γ →* GL (Fin n) F)
    (H S : Subgroup Γ) (hnorm : ∀ x ∈ S, ∀ h ∈ H, x * h * x⁻¹ ∈ H) (hm : 2 ≤ m)
    (hirr : AdjointIrreducibleSchur.AdI (a '' S)) (hnt : ∃ h ∈ H, NonTor (a h).val) :
    (∀ s : Matrix (Fin m) (Fin m) F, s.det = 1 →
      ∀ f ∈ VanishingPolynomials ((fun g : GL (Fin m ⊕ Fin n) F => g.val) '' (H.map (blk a r) : Set (GL (Fin m ⊕ Fin n) F))),
        MvPolynomial.eval (fun q => (fromBlocks s 0 0 (1 : Matrix (Fin n) (Fin n) F)) q.1 q.2) f = 0) ∨
    ∃ (W : Submodule F (Matrix (Fin n) (Fin n) F)) (f : W →ₗ[F] Matrix (Fin m) (Fin m) F),
      W ≤ Submodule.span F ((fun g => (r g).val) '' (H : Set Γ)) ∧ (∀ X, X.trace = 0 ↔ X ∈ LinearMap.range f) ∧
      ∀ g ∈ S, ∀ X : W, ∃ h : (r g).val * X.1 * (r g)⁻¹.val ∈ W, f ⟨_, h⟩ = (a g).val * f X * (a g)⁻¹.val := by
  set Hs := H.map (blk a r) with hHs
  set Sset : Set (Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) F) :=
    (fun g : GL (Fin m ⊕ Fin n) F => g.val) '' (Hs : Set (GL (Fin m ⊕ Fin n) F)) with hSset
  obtain ⟨⟨hL0, hLc⟩, hLn, hLsp, hLnil, hLmul⟩ := hLA F (Fin m ⊕ Fin n) Hs
  let L : Submodule F (Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) F) :=
    { carrier := ZariskiLieAlgebra Sset
      add_mem' := fun {x y} hx hy => (hLc x hx y hy 1).1
      zero_mem' := hL0
      smul_mem' := fun c x hx => (hLc x hx x hx c).2.1 }
  have hbr : ∀ X ∈ L, ∀ Y ∈ L, X * Y - Y * X ∈ L := fun X hX Y hY => (hLc X hX Y hY 1).2.2
  have hSb : ∀ x ∈ Sset, p12 x = 0 ∧ p21 x = 0 := by
    rintro _ ⟨g, hg, rfl⟩
    obtain ⟨h, -, rfl⟩ := Subgroup.mem_map.1 hg
    show p12 (blk a r h).val = 0 ∧ p21 (blk a r h).val = 0
    rw [blk_val]
    exact ⟨toBlocks_fromBlocks₁₂ _ _ _ _, toBlocks_fromBlocks₂₁ _ _ _ _⟩
  have hblk : ∀ X ∈ L, p12 X = 0 ∧ p21 X = 0 := fun X hX =>
    Submodule.span_induction (p := fun X _ => p12 X = 0 ∧ p21 X = 0) (fun x hx => hSb x hx) (by simp)
      (fun x y _ _ hx hy => ⟨by rw [map_add, hx.1, hy.1, add_zero], by rw [map_add, hx.2, hy.2, add_zero]⟩)
      (fun c x _ hx => ⟨by rw [map_smul, hx.1, smul_zero], by rw [map_smul, hx.2, smul_zero]⟩) (hLsp X hX)
  have hconj : ∀ g ∈ S, ∀ X ∈ L, (blk a r g).val * X * ((blk a r g)⁻¹).val ∈ L := by
    intro g hg X hX
    refine hLn (blk a r g) (fun h' hh' => ?_) X hX
    obtain ⟨h, hh, rfl⟩ := Subgroup.mem_map.1 hh'
    refine ⟨⟨g * h * g⁻¹, hnorm g hg h hh, by simp [map_mul, map_inv]⟩,
      ⟨g⁻¹ * h * g⁻¹⁻¹, hnorm g⁻¹ (S.inv_mem hg) h hh, by simp [map_mul, map_inv]⟩⟩
  obtain ⟨h₀, hh₀, hnt₀⟩ := hnt
  obtain ⟨X0, hX0, -, -, hX0n⟩ := hLB F m n Hs (blk a r h₀) (Subgroup.mem_map_of_mem _ hh₀)
    (by rw [blk_val]; exact toBlocks_fromBlocks₁₂ _ _ _ _) (by rw [blk_val]; exact toBlocks_fromBlocks₂₁ _ _ _ _)
    (by rw [blk_val, toBlocks_fromBlocks₁₁]; exact hnt₀)
  rcases BlockConjugationDichotomy.lie_subalgebra_dichotomy a r S L hbr hblk hconj hm hirr ⟨X0, hX0, hX0n⟩ with hT | ⟨f, hfr, hfe⟩
  · left
    intro s hs f hf
    let C : Submonoid (Matrix (Fin m) (Fin m) F) :=
      { carrier := {s | ∀ f ∈ VanishingPolynomials Sset,
          MvPolynomial.eval (fun q => (fromBlocks s 0 0 (1 : Matrix (Fin n) (Fin n) F)) q.1 q.2) f = 0}
        mul_mem' := fun {x y} hx hy => by
          intro f hf
          have e : fromBlocks (x * y) 0 0 (1 : Matrix (Fin n) (Fin n) F) =
              fromBlocks x 0 0 1 * fromBlocks y 0 0 1 := by simp [fromBlocks_multiply]
          rw [e]
          exact hLmul _ _ hx hy f hf
        one_mem' := by
          intro f hf
          have e : fromBlocks (1 : Matrix (Fin m) (Fin m) F) 0 0 (1 : Matrix (Fin n) (Fin n) F) =
              ((1 : GL (Fin m ⊕ Fin n) F)).val := by simp
          rw [e]
          exact hf _ ⟨1, Hs.one_mem, rfl⟩ }
    have hTr : ∀ i j : Fin m, i ≠ j → ∀ c : F, transvection i j c ∈ C := by
      intro i j hij c f hf
      have hY := hT i j hij c
      have hYY : fromBlocks (single i j c) 0 0 (0 : Matrix (Fin n) (Fin n) F) *
          fromBlocks (single i j c) 0 0 (0 : Matrix (Fin n) (Fin n) F) = 0 := by
        rw [fromBlocks_multiply]
        simp [single_mul_single_of_ne, hij.symm]
      have := hLnil _ hY hYY f hf
      have e : (1 : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) F) + fromBlocks (single i j c) 0 0 0 =
          fromBlocks (transvection i j c) 0 0 1 := by
        rw [← fromBlocks_one, fromBlocks_add]
        simp [transvection]
      rw [e] at this
      exact this
    exact TransvectionGeneration.sl_mem C hTr s hs f hf
  · right
    refine ⟨L.map p22, f, ?_, hfr, hfe⟩
    rintro _ ⟨X, hX, rfl⟩
    refine Submodule.span_induction (p := fun X _ => p22 X ∈ Submodule.span F ((fun g => (r g).val) '' (H : Set Γ)))
      ?_ (by simp) (fun x y _ _ hx hy => by rw [map_add]; exact Submodule.add_mem _ hx hy)
      (fun c x _ hx => by rw [map_smul]; exact Submodule.smul_mem _ c hx) (hLsp X hX)
    rintro _ ⟨g, hg, rfl⟩
    obtain ⟨h, hh, rfl⟩ := Subgroup.mem_map.1 hg
    show p22 (blk a r h).val ∈ _
    rw [blk_val, BlockConjugationDichotomy.lowerRight_fromBlocks]
    exact Submodule.subset_span ⟨h, hh, rfl⟩

end ConjugationEquivariantSubspace
end DeRhamReciprocity
end
end
section

open scoped Matrix
open Matrix CharactersWithLocalConditions

noncomputable section
namespace DeRhamReciprocity
namespace MvPolynomialBlockSubstitution

theorem galois_field (E : Fld) [FiniteDimensional ℚ E] : ∃ Y : Fld, E ≤ Y ∧ FiniteDimensional ℚ Y ∧
    ∀ x : G, ∀ h ∈ Gal Y, x * h * x⁻¹ ∈ Gal Y := by
  refine ⟨IntermediateField.normalClosure ℚ E Qb, IntermediateField.le_normalClosure E, inferInstance, ?_⟩
  intro x h hh
  have : Normal ℚ Qb := IsGalois.to_normal
  have hn : Normal ℚ (IntermediateField.normalClosure ℚ E Qb) := normalClosure.normal ℚ E Qb
  have hmap := (IntermediateField.normal_iff_forall_map_le.1 hn) (x⁻¹ : G).toAlgHom
  rw [Gal, IntermediateField.mem_fixingSubgroup_iff] at hh ⊢
  intro y hy
  have hy' : (x⁻¹ : G) y ∈ IntermediateField.normalClosure ℚ E Qb := hmap ⟨y, hy, rfl⟩
  have e := hh _ hy'
  change x (h ((x⁻¹ : G) y)) = y
  change h ((x⁻¹ : G) y) = (x⁻¹ : G) y at e
  rw [e]
  exact AlgEquiv.apply_symm_apply x y

variable {F : Type} [Field F] {m n : ℕ}

theorem eval_aeval {σ τ : Type} (x : τ → F) (g : σ → MvPolynomial τ F) (f : MvPolynomial σ F) :
    MvPolynomial.eval x (MvPolynomial.aeval g f) = MvPolynomial.eval (fun v => MvPolynomial.eval x (g v)) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p v hp => rw [map_mul, map_mul, hp, MvPolynomial.aeval_X, map_mul, MvPolynomial.eval_X]

theorem subst_eval (A0 : Matrix (Fin m) (Fin m) F) (R0 : Matrix (Fin n) (Fin n) F)
    (f : MvPolynomial ((Fin m × Fin m) ⊕ (Fin n × Fin n)) F) :
    ∃ f' : MvPolynomial ((Fin m ⊕ Fin n) × (Fin m ⊕ Fin n)) F, ∀ (M : Matrix (Fin m) (Fin m) F)
      (M' : Matrix (Fin n) (Fin n) F), MvPolynomial.eval (fun q => (fromBlocks M 0 0 M') q.1 q.2) f' =
        MvPolynomial.eval (Sum.elim (fun q => (A0 * M) q.1 q.2) fun q => (R0 * M') q.1 q.2) f := by
  let σ : (Fin m × Fin m) ⊕ (Fin n × Fin n) → MvPolynomial ((Fin m ⊕ Fin n) × (Fin m ⊕ Fin n)) F :=
    Sum.elim (fun q => ∑ k, MvPolynomial.C (A0 q.1 k) * MvPolynomial.X (Sum.inl k, Sum.inl q.2))
      fun q => ∑ k, MvPolynomial.C (R0 q.1 k) * MvPolynomial.X (Sum.inr k, Sum.inr q.2)
  refine ⟨MvPolynomial.aeval σ f, fun M M' => ?_⟩
  rw [eval_aeval]
  refine congrArg (fun x => MvPolynomial.eval x f) (funext fun v => ?_)
  rcases v with ⟨i, j⟩ | ⟨i, j⟩
  · simp [σ, Matrix.mul_apply]
  · simp [σ, Matrix.mul_apply]

end MvPolynomialBlockSubstitution
end DeRhamReciprocity
end
end
section

open scoped Matrix
open Matrix CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity
namespace CMBaseAuxiliary
open CyclotomicCommutators

theorem cmBase_third_statement : JDc := by
  intro hLA hLB hJ p m n _ K N A ρ hm hKN hN hA hρ had hsc
  by_cases hQ : AdQuo K (Gal N) A ρ
  · exact Or.inr hQ
  left
  intro N₁ hN₁ g₀ hg₀ f hf g hg s hs
  have : FiniteDimensional ℚ (N ⊔ N₁ : Fld) := IntermediateField.finiteDimensional_sup _ _
  obtain ⟨Y, hEY, hY, hYn⟩ := MvPolynomialBlockSubstitution.galois_field (N ⊔ N₁)
  have hNY : N ≤ Y := le_trans le_sup_left hEY
  have hN1Y : N₁ ≤ Y := le_trans le_sup_right hEY
  have hKY : K ≤ Y := hKN.trans hNY
  have hGNK : Gal N ≤ Gal K := gal_anti hKN
  have hGYK : Gal Y ≤ Gal K := gal_anti hKY
  let a : Gal K →* GL (Fin m) (Ql p) := MonoidHom.mk' (fun x => gen A x.1) fun x y => gen_mul hA x.2 y.2
  let r : Gal K →* GL (Fin n) (Ql p) := MonoidHom.mk' (fun x => gen ρ x.1) fun x y => gen_mul hρ x.2 y.2
  let Hg : Subgroup G := Gal Y ⊓ (cyclotomicCharacterHom p).ker
  let H : Subgroup (Gal K) := Hg.subgroupOf (Gal K)
  let S : Subgroup (Gal K) := (Gal N).subgroupOf (Gal K)
  have hnorm : ∀ x ∈ S, ∀ h ∈ H, x * h * x⁻¹ ∈ H := by
    intro x _ h hh
    rw [Subgroup.mem_subgroupOf] at hh ⊢
    have h1 : (h : G) ∈ Gal Y := hh.1
    have h2 : cyclotomicCharacterHom p (h : G) = 1 := hh.2
    refine ⟨hYn x.1 h.1 h1, ?_⟩
    show cyclotomicCharacterHom p ((x * h * x⁻¹ : Gal K) : G) = 1
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, h2, mul_one]
    rw [← map_mul, mul_inv_cancel, map_one]
  have hirr : AdjointIrreducibleSchur.AdI (a '' S) := by
    intro W hW hst
    exact had W hW fun x hx X hX => hst (a ⟨x, hGNK hx⟩) ⟨⟨x, hGNK hx⟩, (Subgroup.mem_subgroupOf).2 hx, rfl⟩ X hX
  have hAN : IsRep (Gal N) A := ⟨fun x hx y hy => hA.1 x (hGNK hx) y (hGNK hy), hA.2.mono fun x hx => hGNK hx⟩
  obtain ⟨h₀, hh₀, hnt⟩ := hJ p m N Y A hm hN hY hAN had hsc
  have hNY' : (N ⊔ Y : Fld) = Y := sup_eq_right.2 hNY
  rw [hNY'] at hh₀
  have hH0 : (⟨h₀, hGYK hh₀.1⟩ : Gal K) ∈ H := (Subgroup.mem_subgroupOf).2 ⟨hh₀.1, MonoidHom.mem_ker.2 hh₀.2⟩
  rcases ConjugationEquivariantSubspace.core hLA hLB a r H S hnorm hm hirr ⟨_, hH0, hnt⟩ with hD | ⟨W, fL, hW, hr, he⟩
  · have hg1 : g₀ * g ∈ Gal K := (Gal K).mul_mem hg₀ (gal_anti le_sup_left hg.1)
    obtain ⟨f', hf'⟩ := MvPolynomialBlockSubstitution.subst_eval (gen A (g₀ * g)).val (gen ρ (g₀ * g)).val f
    have key := hD s hs f' ?_
    · rw [hf' s 1, mul_one] at key
      exact key
    · rintro _ ⟨_, ⟨h, hh, rfl⟩, rfl⟩
      show MvPolynomial.eval (fun q => (BlockDecompositionTrace.blk a r h).val q.1 q.2) f' = 0
      rw [BlockDecompositionTrace.blk_val, hf']
      have hh' : h.1 ∈ Hg := (Subgroup.mem_subgroupOf).1 hh
      have hgh : g * h.1 ∈ CyclotomicTowerGalois p (K ⊔ N₁) := ⟨(Gal _).mul_mem hg.1 (gal_anti (sup_le hKY hN1Y) hh'.1), by
        rw [eps_mul, hg.2, one_mul]; exact MonoidHom.mem_ker.1 hh'.2⟩
      have := hf (g * h.1) hgh
      rw [← mul_assoc, gen_mul hA hg1 h.2, gen_mul hρ hg1 h.2, Units.val_mul, Units.val_mul] at this
      exact this
  · exfalso
    apply hQ
    refine ⟨W, fL, hW.trans (Submodule.span_mono ?_), hr, fun x hx X => he ⟨x, hGNK hx⟩ ((Subgroup.mem_subgroupOf).2 hx) X⟩
    rintro _ ⟨h, -, rfl⟩
    exact ⟨h.1, h.2, rfl⟩

end CMBaseAuxiliary
end DeRhamReciprocity
end
end
section

namespace DeRhamReciprocity

theorem jDb_holds : JDb := BoundedMatrixGroups.cmBase_second_statement

theorem jDc_holds : JDc := CMBaseAuxiliary.cmBase_third_statement

end DeRhamReciprocity

end
section

namespace DeRhamReciprocity

theorem wIn : F.AutomorphicTransferInputs₂ := ⟨RegularReciprocity.w0Laws, RegularReciprocity.w0Calc, RegularReciprocity.w0Red.cusp, RegularReciprocity.basic, RegularReciprocity.hodge⟩

theorem jd0 : JointDensityDichotomy := jDc_holds zariskiLieAlgebraProperties_holds logarithmInZariskiLieAlgebra_holds jDb_holds

namespace AutomorphicTransferProperties
theorem trA : BcX ∧ TensorProductProperties ∧ TwX ∧ AutPol := F.trA_holds wIn F.galoisNotionsComparison_holds F.automorphicNotionsComparison_holds
end AutomorphicTransferProperties

theorem sharedTransferHypotheses_holds : SharedTransferHypotheses :=
  ⟨wIn, F.galoisNotionsComparison_holds, F.automorphicNotionsComparison_holds, avoidFieldsAndWitnesses_holds, frattini_avoidFieldKeepsJointImage_holds, jd0, jointDensityByDimension_holds, tensorProductSpans_holds, tnL_holds, isomorphismInvariance_holds,
    upL_holds, potentiallyCrystallineLaws_holds, AutomorphicTransferProperties.trA.1, AutomorphicTransferProperties.trA.2.1, AutomorphicTransferProperties.trA.2.2.2⟩

theorem parts (ut2 : UninducingTransfer) : Parts :=
  ⟨pTOf_holds, untensoringTransfer_holds, ut2, pAg_holds, fdUp_holds, latticesWithEqualReductions_holds, RegularReciprocity.w0Red.unten, RegularReciprocity.w0Red.unind⟩

theorem bigAutomorphicHodgeTateRegular_of (h0 : FramedDeformation.T.PolarisedLiftingPotCrystalline) : BigAutomorphicHodgeTateRegular := regAd_holds sharedTransferHypotheses_holds (latticesWithEqualReductions_holds True) crBox h0
end DeRhamReciprocity
end
section

namespace DeRhamReciprocity.F.TateModuleStatements

theorem curveModularityBaseChange_of_modE (h : CurveModularityPolarisation.EllipticCurveModularWeightTwo) : CurveModularityBaseChange :=
  CurveModularityPolarisation.curveModularityBaseChange_of DeRhamReciprocity.wIn galoisNotionsComparison_holds automorphicNotionsComparison_holds h CurveModularityPolarisation.tateModuleTracePolarisation_holds CurveModularityPolarisation.trE_holds

end DeRhamReciprocity.F.TateModuleStatements

end

import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Nonpolarised.SymmetricPowerTensor
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.SymmetricPowerProducts.FreePermutationCycles
import Gln.Functoriality.SmallRank.GroupTheory.Adequacy.TruncatedExpLog
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.N
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F
namespace PureGradingSl2Type
variable {F : Type} [Field F]

def kr {m m' : ℕ} (A : Matrix (Fin m) (Fin m) F) (B : Matrix (Fin m') (Fin m') F) :
    Matrix (Fin (m * m')) (Fin (m * m')) F :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv (Matrix.kroneckerMap (· * ·) A B)
def ks {m m' : ℕ} (A : Matrix (Fin m) (Fin m) F) (B : Matrix (Fin m') (Fin m') F) :
    Matrix (Fin (m * m')) (Fin (m * m')) F := kr A 1 + kr 1 B
def Tri {m : ℕ} (N Fm H : Matrix (Fin m) (Fin m) F) : Prop :=
  H * N - N * H = (2 : F) • N ∧ H * Fm - Fm * H = -((2 : F) • Fm) ∧ N * Fm - Fm * N = H
def IsDiagonalizableWithIntEigenvalues {m : ℕ} (H : Matrix (Fin m) (Fin m) F) (x : Multiset ℤ) : Prop :=
  ∃ (P : Matrix (Fin m) (Fin m) F) (h : Fin m → ℤ), IsUnit P ∧ H * P = P * Matrix.diagonal (fun i => (h i : F)) ∧
    Multiset.map h Finset.univ.val = x
def TyR {m : ℕ} (X : Matrix (Fin m) (Fin m) F) (β : Multiset ℕ) : Prop :=
  IsNilpotent X ∧ 0 ∉ β ∧ β.sum = m ∧ ∀ i : ℕ, (X ^ i).rank = (β.map fun b => b - i).sum
def GrL {m : ℕ} (N H : Matrix (Fin m) (Fin m) F) (x : Multiset ℤ) : Prop :=
  IsDiagonalizableWithIntEigenvalues H x ∧ H * N - N * H = (2 : F) • N ∧
  ∀ j : ℕ, Set.BijOn (fun v => (N ^ j) *ᵥ v) {v | H *ᵥ v = (-(j : F)) • v} {v | H *ᵥ v = (j : F) • v}
def GrEq {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (q c : ℝ) {d : ℕ} (Φ H : Matrix (Fin d) (Fin d) (Ql p)) : Prop :=
  (∀ r, PureMonodromyGeneric.grS ι q Φ r ≠ ⊥ → ∃ j : ℤ, r = c + j) ∧
  ∀ k : ℤ, (PureMonodromyGeneric.grS ι q Φ (c + k) : Set (Fin d → Ql p)) = {v | H *ᵥ v = (k : Ql p) • v}

def CharacterDeterminesJordanType : Prop := ∀ β β' : Multiset ℕ, 0 ∉ β → 0 ∉ β' → blockWeights₃ β = blockWeights₃ β' → β = β'
def SlGr : Prop := ∀ (F : Type) [Field F] [CharZero F] (m : ℕ) (N Fm H : Matrix (Fin m) (Fin m) F) (x : Multiset ℤ),
  Tri N Fm H → IsDiagonalizableWithIntEigenvalues H x → GrL N H x
def GrRk : Prop := ∀ (F : Type) [Field F] [CharZero F] (m : ℕ) (N H : Matrix (Fin m) (Fin m) F) (x : Multiset ℤ),
  IsDiagonalizableWithIntEigenvalues H x → H * N - N * H = (2 : F) • N → (GrL N H x ↔ ∃ γ, TyR N γ ∧ blockWeights₃ γ = x)
def JacobsonMorozovForType : Prop := ∀ (F : Type) [Field F] [CharZero F] (m : ℕ) (X : Matrix (Fin m) (Fin m) F) (β : Multiset ℕ),
  TyR X β → ∃ Fm H, Tri X Fm H ∧ IsDiagonalizableWithIntEigenvalues H (blockWeights₃ β)
def KroneckerSumOfTriples : Prop := ∀ (F : Type) [Field F] (m m' : ℕ) (N Fm H : Matrix (Fin m) (Fin m) F)
  (N' Fm' H' : Matrix (Fin m') (Fin m') F) (x x' : Multiset ℤ),
  (Tri N Fm H → Tri N' Fm' H' → Tri (ks N N') (ks Fm Fm') (ks H H')) ∧
  (H * N - N * H = (2 : F) • N → H' * N' - N' * H' = (2 : F) • N' →
    ks H H' * ks N N' - ks N N' * ks H H' = (2 : F) • ks N N') ∧
  (IsDiagonalizableWithIntEigenvalues H x → IsDiagonalizableWithIntEigenvalues H' x' → IsDiagonalizableWithIntEigenvalues (ks H H') (multisetSumset x x'))
def ExpLogPreservesJordanType : Prop := ∀ (p : ℕ) [Fact p.Prime] (m m' : ℕ),
  (∀ (u : Matrix (Fin m) (Fin m) (Ql p)) (β : Multiset ℕ), TyR (u - 1) β → ∃ L, TyR L β ∧ IsNilpotent.exp L = u) ∧
  (∀ (L : Matrix (Fin m) (Fin m) (Ql p)) (L' : Matrix (Fin m') (Fin m') (Ql p)), IsNilpotent L → IsNilpotent L' →
    IsNilpotent.exp (ks L L') = kr (IsNilpotent.exp L) (IsNilpotent.exp L')) ∧
  ∀ (T : Matrix (Fin m) (Fin m) (Ql p)) (γ : Multiset ℕ), TyR T γ → TyR (IsNilpotent.exp T - 1) γ
def PureGr : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (q : ℕ) (c : ℝ) (d : ℕ)
  (Φ Nm : Matrix (Fin d) (Fin d) (Ql p)), 1 < q → IsUnit Φ → Φ * Nm = (q : Ql p) • (Nm * Φ) →
  PureMonodromyGeneric.IsMonodromyPure ι q c Φ Nm → ∃ H x, GrL Nm H x ∧ GrEq ι q c Φ H
def KroneckerProductGrades : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (q : ℕ) (c c' : ℝ) (d d' : ℕ)
  (Φ H : Matrix (Fin d) (Fin d) (Ql p)) (Φ' H' : Matrix (Fin d') (Fin d') (Ql p)) (x x' : Multiset ℤ),
  1 < q → IsUnit Φ → IsUnit Φ' → IsDiagonalizableWithIntEigenvalues H x → IsDiagonalizableWithIntEigenvalues H' x' → GrEq ι q c Φ H → GrEq ι q c' Φ' H' →
  GrEq ι q (c + c') (kr Φ Φ') (ks H H')
end PureGradingSl2Type

def TensorProductPure : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (q : ℕ) (c c' : ℝ) (d d' : ℕ)
  (Φ Nm : Matrix (Fin d) (Fin d) (Ql p)) (Φ' Nm' : Matrix (Fin d') (Fin d') (Ql p)), 1 < q → IsUnit Φ → IsUnit Φ' →
  Φ * Nm = (q : Ql p) • (Nm * Φ) → Φ' * Nm' = (q : Ql p) • (Nm' * Φ') →
  PureMonodromyGeneric.IsMonodromyPure ι q c Φ Nm → PureMonodromyGeneric.IsMonodromyPure ι q c' Φ' Nm' →
  PureMonodromyGeneric.IsMonodromyPure ι q (c + c') (PureGradingSl2Type.kr Φ Φ') (PureGradingSl2Type.ks Nm Nm')
end DeRhamReciprocity.N
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.N
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F PureGradingSl2Type
namespace ClebschGordanPurity

theorem unipotentClebschGordan_of (h1 : CharacterDeterminesJordanType) (h2 : SlGr) (h3 : GrRk) (h4 : JacobsonMorozovForType) (h5 : KroneckerSumOfTriples) (h6 : ExpLogPreservesJordanType) : UnipotentClebschGordan := by
  refine ⟨h1, ?_⟩
  intro p m m' _ u u' β β' hu hu'
  have tu : TyR (u - 1) β := ⟨hu.1, hu.2.1, hu.2.2.1, hu.2.2.2⟩
  have tu' : TyR (u' - 1) β' := ⟨hu'.1, hu'.2.1, hu'.2.2.1, hu'.2.2.2⟩
  obtain ⟨L, hL, eL⟩ := (h6 p m m').1 u β tu
  obtain ⟨L', hL', eL'⟩ := (h6 p m' m).1 u' β' tu'
  obtain ⟨Fm, H, hT, hD⟩ := h4 _ m L β hL
  obtain ⟨Fm', H', hT', hD'⟩ := h4 _ m' L' β' hL'
  have k5 := h5 _ m m' L Fm H L' Fm' H' (blockWeights₃ β) (blockWeights₃ β')
  have hT2 := k5.1 hT hT'
  have hD2 := k5.2.2 hD hD'
  obtain ⟨γ, hγ, wγ⟩ := (h3 _ (m * m') _ _ _ hD2 hT2.1).1 (h2 _ _ _ _ _ _ hT2 hD2)
  have hE := (h6 p (m * m') m).2.2 _ γ hγ
  rw [(h6 p m m').2.1 L L' hL.1 hL'.1, eL, eL'] at hE
  exact ⟨γ, ⟨hE.1, hE.2.1, hE.2.2.1, hE.2.2.2⟩, wγ⟩

theorem graded_kroneckerSum (h2 : SlGr) (h3 : GrRk) (h4 : JacobsonMorozovForType) (h5 : KroneckerSumOfTriples) {F : Type} [Field F] [CharZero F] {m m' : ℕ}
    {N H : Matrix (Fin m) (Fin m) F} {N' H' : Matrix (Fin m') (Fin m') F} {x x' : Multiset ℤ}
    (hG : GrL N H x) (hG' : GrL N' H' x') : GrL (ks N N') (ks H H') (multisetSumset x x') := by
  obtain ⟨β, hβ, wβ⟩ := (h3 F m N H x hG.1 hG.2.1).1 hG
  obtain ⟨β', hβ', wβ'⟩ := (h3 F m' N' H' x' hG'.1 hG'.2.1).1 hG'
  obtain ⟨Fm, H1, hT, hD⟩ := h4 F m N β hβ
  obtain ⟨Fm', H1', hT', hD'⟩ := h4 F m' N' β' hβ'
  have k5 := h5 F m m' N Fm H1 N' Fm' H1' (blockWeights₃ β) (blockWeights₃ β')
  have hT2 := k5.1 hT hT'
  have hD2 := k5.2.2 hD hD'
  obtain ⟨γ, hγ, wγ⟩ := (h3 F _ _ _ _ hD2 hT2.1).1 (h2 F _ _ _ _ _ hT2 hD2)
  have k6 := h5 F m m' N Fm H N' Fm' H' x x'
  refine (h3 F _ _ _ _ (k6.2.2 hG.1 hG'.1) (k6.2.1 hG.2.1 hG'.2.1)).2 ⟨γ, hγ, ?_⟩
  rw [wγ, wβ, wβ']

theorem tensorProductPure_of (h2 : SlGr) (h3 : GrRk) (h4 : JacobsonMorozovForType) (h5 : KroneckerSumOfTriples) (h7 : PureGr) (h8 : KroneckerProductGrades) : TensorProductPure := by
  intro p _ ι q c c' d d' Φ Nm Φ' Nm' hq hΦ hΦ' hr hr' hP hP'
  obtain ⟨H, x, hG, hE⟩ := h7 p ι q c d Φ Nm hq hΦ hr hP
  obtain ⟨H', x', hG', hE'⟩ := h7 p ι q c' d' Φ' Nm' hq hΦ' hr' hP'
  have hG2 := graded_kroneckerSum h2 h3 h4 h5 hG hG'
  have hE2 := h8 p ι q c c' d d' Φ H Φ' H' x x' hq hΦ hΦ' hG.1 hG'.1 hE hE'
  refine ⟨hE2.1, fun j => ?_⟩
  have a1 : c + c' - (j : ℝ) = c + c' + ((-(j : ℤ) : ℤ) : ℝ) := by push_cast; ring
  have a2 : c + c' + (j : ℝ) = c + c' + ((j : ℤ) : ℝ) := by push_cast; ring
  rw [a1, a2, hE2.2, hE2.2]
  convert hG2.2.2 j using 2 <;> ext v <;> simp

end ClebschGordanPurity
end DeRhamReciprocity.N
end
end
section

open scoped Classical

noncomputable section
namespace DeRhamReciprocity.N
namespace JordanTypeWeights

theorem blockWeights_cons₂ (b : ℕ) (β : Multiset ℕ) :
    blockWeights₃ (b ::ₘ β) = ((Multiset.range b).map fun i : ℕ => (b : ℤ) - 1 - 2 * i) + blockWeights₃ β := by
  simp [blockWeights₃, Multiset.cons_bind]

theorem card_two (n : ℕ) (t : ℤ) : ((Finset.range n).filter (fun i : ℕ => 2 * (i : ℤ) = t)).card =
    if 0 ≤ t ∧ t < 2 * n ∧ t % 2 = 0 then 1 else 0 := by
  split_ifs with h
  · rw [Finset.card_eq_one]
    obtain ⟨k, hk⟩ : ∃ k : ℕ, t = 2 * k := ⟨(t / 2).toNat, by omega⟩
    refine ⟨k, ?_⟩
    ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    omega
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i hi; simp only [Finset.mem_range] at hi; omega

theorem count_blk (b0 : ℕ) (w : ℤ) : ((Multiset.range b0).map fun i : ℕ => (b0 : ℤ) - 1 - 2 * i).count w =
    ((Finset.range b0).filter (fun i : ℕ => 2 * (i : ℤ) = b0 - 1 - w)).card := by
  rw [Multiset.count_map, Finset.card_def, Finset.filter_val, Finset.range_val]
  congr 1
  exact Multiset.filter_congr (fun i _ => by omega)

theorem diff (b : ℕ) (hb : 1 ≤ b) (β : Multiset ℕ) :
    ((blockWeights₃ β).count ((b : ℤ) - 1) : ℤ) - (blockWeights₃ β).count ((b : ℤ) + 1) = β.count b := by
  induction β using Multiset.induction_on with
  | empty => simp [blockWeights₃]
  | cons b0 β ih =>
    rw [blockWeights_cons₂, Multiset.count_add, Multiset.count_add, count_blk, count_blk, card_two, card_two,
      Multiset.count_cons]
    push_cast
    split_ifs <;> omega

end JordanTypeWeights

theorem PureGradingSl2Type.characterDeterminesJordanType_holds : PureGradingSl2Type.CharacterDeterminesJordanType := by
  intro β β' h0 h0' hw
  ext b
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · rw [Multiset.count_eq_zero.2 h0, Multiset.count_eq_zero.2 h0']
  · have e := JordanTypeWeights.diff b hb β
    rw [hw, JordanTypeWeights.diff b hb β'] at e
    exact_mod_cast e.symm

end DeRhamReciprocity.N
end
end
section

open scoped Matrix
open Module.End

namespace DeRhamReciprocity.N.Sl2TripleBijection
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [CharZero K] {n : ℕ}
variable {E F H : Matrix (Fin n) (Fin n) K}

theorem H_F (hHF : H * F - F * H = -((2 : K) • F)) {c : K} {v : Fin n → K} (hv : H *ᵥ v = c • v) :
    H *ᵥ (F *ᵥ v) = (c - 2) • (F *ᵥ v) := by
  have e : H * F = F * H - (2 : K) • F := by rw [sub_eq_add_neg, ← hHF]; abel
  rw [Matrix.mulVec_mulVec, e, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul,
    Matrix.smul_mulVec, sub_smul]

theorem H_E (hHE : H * E - E * H = (2 : K) • E) {c : K} {v : Fin n → K} (hv : H *ᵥ v = c • v) :
    H *ᵥ (E *ᵥ v) = (c + 2) • (E *ᵥ v) := by
  have e : H * E = E * H + (2 : K) • E := by rw [← hHE]; abel
  rw [Matrix.mulVec_mulVec, e, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul,
    Matrix.smul_mulVec, add_smul]

theorem H_mulVec_F_pow (hHF : H * F - F * H = -((2 : K) • F)) {c : K} {v : Fin n → K} (hv : H *ᵥ v = c • v)
    (s : ℕ) : H *ᵥ (F ^ s *ᵥ v) = (c - 2 * s) • (F ^ s *ᵥ v) := by
  induction s with
  | zero => simpa using hv
  | succ s ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, H_F hHF ih]; push_cast; congr 1; ring

theorem E_mulVec_F_pow_succ (hEF : E * F - F * E = H) (hHF : H * F - F * H = -((2 : K) • F)) {c : K}
    {v : Fin n → K} (hv : H *ᵥ v = c • v) (s : ℕ) :
    E *ᵥ (F ^ (s + 1) *ᵥ v) = F ^ (s + 1) *ᵥ (E *ᵥ v) + (((s : K) + 1) * (c - s)) • (F ^ s *ᵥ v) := by
  have e : E * F = F * E + H := by rw [← hEF]; abel
  induction s with
  | zero =>
    simp only [zero_add, pow_one, pow_zero, Matrix.one_mulVec, Nat.cast_zero, sub_zero, one_mul]
    rw [Matrix.mulVec_mulVec, e, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hv]
  | succ s ih =>
    have h1 : E *ᵥ (F ^ (s + 1 + 1) *ᵥ v) = F *ᵥ (E *ᵥ (F ^ (s + 1) *ᵥ v)) + H *ᵥ (F ^ (s + 1) *ᵥ v) := by
      have m : E * F ^ (s + 1 + 1) = F * (E * F ^ (s + 1)) + H * F ^ (s + 1) := by
        rw [pow_succ' F (s + 1), ← Matrix.mul_assoc, e, Matrix.add_mul, Matrix.mul_assoc]
      simp only [Matrix.mulVec_mulVec, m, Matrix.add_mulVec]
    rw [h1, ih, H_mulVec_F_pow hHF hv, Matrix.mulVec_add, Matrix.mulVec_smul]
    simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← pow_succ']
    rw [add_assoc, ← add_smul]
    congr 2; push_cast; ring

theorem inj_core (hEF : E * F - F * E = H) (hHE : H * E - E * H = (2 : K) • E)
    (hHF : H * F - F * H = -((2 : K) • F)) :
    ∀ m k : ℕ, ∀ v : Fin n → K, H *ᵥ v = (k : K) • v → E ^ m *ᵥ v = 0 → F ^ k *ᵥ v = 0 → v = 0 := by
  intro m
  induction m with
  | zero => intro k v _ h _; simpa using h
  | succ m ih =>
    intro k v hv hm hk
    have hk1 : F ^ (k + 1) *ᵥ v = 0 := by rw [pow_succ', ← Matrix.mulVec_mulVec, hk, Matrix.mulVec_zero]
    have hk2 : F ^ (k + 1 + 1) *ᵥ v = 0 := by rw [pow_succ', ← Matrix.mulVec_mulVec, hk1, Matrix.mulVec_zero]
    have hEv : E *ᵥ v = 0 := by
      refine ih (k + 2) (E *ᵥ v) ?_ ?_ ?_
      · rw [H_E hHE hv]; push_cast; rfl
      · rw [Matrix.mulVec_mulVec, ← pow_succ]; exact hm
      · have := E_mulVec_F_pow_succ hEF hHF hv (k + 1)
        rw [hk2, hk1, Matrix.mulVec_zero, smul_zero, add_zero] at this
        exact this.symm
    have key : ∀ t : ℕ, t ≤ k → F ^ (k - t) *ᵥ v = 0 := by
      intro t
      induction t with
      | zero => intro _; simpa using hk
      | succ t iht =>
        intro ht
        have h1 := iht (by omega)
        obtain ⟨s, hs⟩ : ∃ s, k - t = s + 1 := ⟨k - t - 1, by omega⟩
        rw [hs] at h1
        have := E_mulVec_F_pow_succ hEF hHF hv s
        rw [h1, hEv, Matrix.mulVec_zero, Matrix.mulVec_zero, zero_add] at this
        have hc : ((s : K) + 1) * ((k : K) - s) ≠ 0 := by
          refine mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero s) ?_
          rw [sub_ne_zero]; exact_mod_cast (show k ≠ s by omega)
        rw [show k - (t + 1) = s by omega]
        exact (smul_eq_zero.1 this.symm).resolve_left hc
    simpa using key k le_rfl

theorem mem_eig {c : K} {x : Fin n → K} : x ∈ eigenspace (Matrix.toLin' H) c ↔ H *ᵥ x = c • x := by
  rw [mem_eigenspace_iff, Matrix.toLin'_apply]

theorem inj_of (hEF : E * F - F * E = H) (hHE : H * E - E * H = (2 : K) • E)
    (hHF : H * F - F * H = -((2 : K) • F)) (hE : IsNilpotent E) (k : ℕ) {x : Fin n → K}
    (hx : x ∈ eigenspace (Matrix.toLin' H) (k : K)) (h0 : F ^ k *ᵥ x = 0) : x = 0 := by
  obtain ⟨m, hm⟩ := hE
  exact inj_core hEF hHE hHF m k x (mem_eig.1 hx) (by rw [hm, Matrix.zero_mulVec]) h0

theorem maps_of (hHF : H * F - F * H = -((2 : K) • F)) (k : ℕ) {x : Fin n → K}
    (hx : x ∈ eigenspace (Matrix.toLin' H) (k : K)) : F ^ k *ᵥ x ∈ eigenspace (Matrix.toLin' H) (-(k : K)) := by
  rw [mem_eig, H_mulVec_F_pow hHF (mem_eig.1 hx)]; congr 1; ring

theorem bij (hEF : E * F - F * E = H) (hHE : H * E - E * H = (2 : K) • E)
    (hHF : H * F - F * H = -((2 : K) • F)) (hE : IsNilpotent E) (hF : IsNilpotent F) (k : ℕ) :
    Set.BijOn (fun x => F ^ k *ᵥ x) (eigenspace (Matrix.toLin' H) (k : K))
      (eigenspace (Matrix.toLin' H) (-(k : K))) := by
  have hEF' : F * E - E * F = -H := by rw [← hEF]; abel
  have hHE' : -H * F - F * -H = (2 : K) • F := by
    rw [Matrix.neg_mul, Matrix.mul_neg, ← neg_sub', hHF, neg_neg]
  have hHF' : -H * E - E * -H = -((2 : K) • E) := by
    rw [Matrix.neg_mul, Matrix.mul_neg, ← neg_sub', hHE]
  have eqv : ∀ c : K, eigenspace (Matrix.toLin' (-H)) c = eigenspace (Matrix.toLin' H) (-c) := by
    intro c; ext x; rw [mem_eig, mem_eig, Matrix.neg_mulVec, neg_smul, neg_eq_iff_eq_neg]
  have mF : ∀ x ∈ eigenspace (Matrix.toLin' H) (k : K), Matrix.toLin' (F ^ k) x ∈
      eigenspace (Matrix.toLin' H) (-(k : K)) := fun x hx => by
    rw [Matrix.toLin'_apply]; exact maps_of hHF k hx
  have mE : ∀ x ∈ eigenspace (Matrix.toLin' H) (-(k : K)), Matrix.toLin' (E ^ k) x ∈
      eigenspace (Matrix.toLin' H) (k : K) := fun x hx => by
    rw [Matrix.toLin'_apply, ← neg_neg (k : K), ← eqv]; rw [← eqv] at hx; exact maps_of hHF' k hx
  let fF := ((Matrix.toLin' (F ^ k)).domRestrict (eigenspace (Matrix.toLin' H) (k : K))).codRestrict
    (eigenspace (Matrix.toLin' H) (-(k : K))) (fun x => mF x.1 x.2)
  let fE := ((Matrix.toLin' (E ^ k)).domRestrict (eigenspace (Matrix.toLin' H) (-(k : K)))).codRestrict
    (eigenspace (Matrix.toLin' H) (k : K)) (fun x => mE x.1 x.2)
  have iF : Function.Injective fF := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have h0 : F ^ k *ᵥ x.1 = 0 := by
      have := congrArg Subtype.val hx
      change Matrix.toLin' (F ^ k) x.1 = 0 at this; rwa [Matrix.toLin'_apply] at this
    exact Subtype.ext (inj_of hEF hHE hHF hE k x.2 h0)
  have iE : Function.Injective fE := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have h0 : E ^ k *ᵥ x.1 = 0 := by
      have := congrArg Subtype.val hx
      change Matrix.toLin' (E ^ k) x.1 = 0 at this; rwa [Matrix.toLin'_apply] at this
    have hx2 : x.1 ∈ eigenspace (Matrix.toLin' (-H)) (k : K) := by rw [eqv]; exact x.2
    exact Subtype.ext (inj_of hEF' hHE' hHF' hF k hx2 h0)
  have d := le_antisymm (LinearMap.finrank_le_finrank_of_injective iF)
    (LinearMap.finrank_le_finrank_of_injective iE)
  have sF : Function.Surjective fF := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank d).1 iF
  refine ⟨fun x hx => maps_of hHF k hx, fun x hx y hy hxy => ?_, fun y hy => ?_⟩
  · have := iF (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) (Subtype.ext (by change Matrix.toLin' (F ^ k) x = Matrix.toLin' (F ^ k) y; rw [Matrix.toLin'_apply, Matrix.toLin'_apply]; exact hxy))
    exact congrArg Subtype.val this
  · obtain ⟨x, hx⟩ := sF ⟨y, hy⟩
    refine ⟨x.1, x.2, ?_⟩
    have := congrArg Subtype.val hx
    change Matrix.toLin' (F ^ k) x.1 = y at this; rwa [Matrix.toLin'_apply] at this

end DeRhamReciprocity.N.Sl2TripleBijection
end
section

open scoped Matrix
open Module.End

noncomputable section
namespace DeRhamReciprocity.N
namespace NilpotentConjugation
open PureGradingSl2Type
variable {F : Type} [Field F] [CharZero F] {m : ℕ}

theorem comm_pow {A H : Matrix (Fin m) (Fin m) F} {s : F} (h : H * A - A * H = s • A) (k : ℕ) :
    H * A ^ k - A ^ k * H = ((k : F) * s) • A ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : H * A ^ (k + 1) - A ^ (k + 1) * H = (H * A ^ k - A ^ k * H) * A + A ^ k * (H * A - A * H) := by
      rw [pow_succ]; noncomm_ring
    rw [e, ih, h, smul_mul_assoc, mul_smul_comm, ← pow_succ, ← add_smul]
    congr 1; push_cast; ring

theorem conj_eq {P H A : Matrix (Fin m) (Fin m) F} (hPi' : P * P⁻¹ = 1) :
    P⁻¹ * H * P * (P⁻¹ * A * P) = P⁻¹ * (H * A) * P := by
  rw [show P⁻¹ * H * P * (P⁻¹ * A * P) = P⁻¹ * H * (P * P⁻¹) * A * P by simp only [Matrix.mul_assoc], hPi',
    Matrix.mul_one]
  simp only [Matrix.mul_assoc]

theorem nil_of {H A : Matrix (Fin m) (Fin m) F} {x : Multiset ℤ} (hD : IsDiagonalizableWithIntEigenvalues H x) {s : ℤ} (hs : s ≠ 0)
    (h : H * A - A * H = (s : F) • A) : IsNilpotent A := by
  obtain ⟨P, hh, hP, hHP, -⟩ := hD
  have hdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).1 hP
  have hPi : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hdet
  have hPi' : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hdet
  set M : ℕ := ∑ i, (hh i).natAbs
  have hM : ∀ i, (hh i).natAbs ≤ M := fun i => Finset.single_le_sum (f := fun i => (hh i).natAbs)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  set k := 2 * M + 1
  refine ⟨k, ?_⟩
  have hk := comm_pow h k
  have hDg : P⁻¹ * H * P = Matrix.diagonal (fun i => (hh i : F)) := by
    rw [Matrix.mul_assoc, hHP, ← Matrix.mul_assoc, hPi, Matrix.one_mul]
  set B := P⁻¹ * A ^ k * P
  have hB : Matrix.diagonal (fun i => (hh i : F)) * B - B * Matrix.diagonal (fun i => (hh i : F)) =
      ((k : F) * s) • B := by
    rw [← hDg, conj_eq hPi', show B * (P⁻¹ * H * P) = P⁻¹ * (A ^ k * H) * P from conj_eq hPi', ← Matrix.sub_mul,
      ← Matrix.mul_sub, hk, Matrix.mul_smul, Matrix.smul_mul]
  have hB0 : B = 0 := by
    ext i j
    have e := congrFun (congrFun hB i) j
    rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul] at e
    have e2 : (((hh i - hh j - k * s : ℤ)) : F) * B i j = 0 := by push_cast; linear_combination e
    have hne : hh i - hh j - (k : ℤ) * s ≠ 0 := by
      have a1 := hM i; have a2 := hM j
      rcases lt_or_gt_of_ne hs with hs' | hs'
      · have : (k : ℤ) * s ≤ -(k : ℤ) := by nlinarith
        omega
      · have : (k : ℤ) * s ≥ (k : ℤ) := by nlinarith
        omega
    rw [Matrix.zero_apply]
    exact (mul_eq_zero.1 e2).resolve_left (Int.cast_ne_zero.2 hne)
  have : A ^ k = P * B * P⁻¹ := by
    simp only [B, ← Matrix.mul_assoc, hPi', Matrix.one_mul]; rw [Matrix.mul_assoc, hPi', Matrix.mul_one]
  rw [this, hB0, Matrix.mul_zero, Matrix.zero_mul]

end NilpotentConjugation

theorem PureGradingSl2Type.slGr_holds : PureGradingSl2Type.SlGr := by
  intro F _ _ m N Fm H x hT hD
  have nN : IsNilpotent N := NilpotentConjugation.nil_of hD (s := 2) two_ne_zero (by simpa using hT.1)
  have nF : IsNilpotent Fm := NilpotentConjugation.nil_of hD (s := -2) (by norm_num) (by rw [hT.2.1]; push_cast; rw [neg_smul])
  have hEF : Fm * N - N * Fm = -H := by rw [← hT.2.2]; abel
  have hHE : -H * Fm - Fm * -H = (2 : F) • Fm := by
    rw [Matrix.neg_mul, Matrix.mul_neg, ← neg_sub', hT.2.1, neg_neg]
  have hHF : -H * N - N * -H = -((2 : F) • N) := by
    rw [Matrix.neg_mul, Matrix.mul_neg, ← neg_sub', hT.1]
  refine ⟨hD, hT.1, fun j => ?_⟩
  have b := Sl2TripleBijection.bij hEF hHE hHF nF nN j
  have e1 : ∀ c : F, (eigenspace (Matrix.toLin' (-H)) c : Set (Fin m → F)) = {v | H *ᵥ v = (-c) • v} := by
    intro c; ext v
    simp only [SetLike.mem_coe, Sl2TripleBijection.mem_eig, Set.mem_setOf_eq, Matrix.neg_mulVec, neg_smul]
    exact neg_eq_iff_eq_neg
  rw [e1, e1, neg_neg] at b
  exact b

end DeRhamReciprocity.N
end
end
section

open scoped Matrix Kronecker

noncomputable section
namespace DeRhamReciprocity.N
namespace KroneckerSum
open PureGradingSl2Type
variable {F : Type} [Field F] {m m' : ℕ}

theorem finKronecker_eq_reindex (A : Matrix (Fin m) (Fin m) F) (B : Matrix (Fin m') (Fin m') F) :
    kr A B = Matrix.reindex finProdFinEquiv finProdFinEquiv (A ⊗ₖ B) := rfl

theorem finKronecker_apply₂ (A : Matrix (Fin m) (Fin m) F) (B : Matrix (Fin m') (Fin m') F) (i j : Fin (m * m')) :
    kr A B i j = A (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 *
      B (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2 := rfl

theorem finKronecker_mul₂ (A C : Matrix (Fin m) (Fin m) F) (B D : Matrix (Fin m') (Fin m') F) :
    kr A B * kr C D = kr (A * C) (B * D) := by
  rw [finKronecker_eq_reindex, finKronecker_eq_reindex, finKronecker_eq_reindex, Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply,
    Matrix.submatrix_mul_equiv, Matrix.mul_kronecker_mul]

theorem finKronecker_one₂ : kr (1 : Matrix (Fin m) (Fin m) F) (1 : Matrix (Fin m') (Fin m') F) = 1 := by
  rw [finKronecker_eq_reindex, Matrix.one_kronecker_one, Matrix.reindex_apply, Matrix.submatrix_one_equiv]

theorem finKronecker_add_left (A C : Matrix (Fin m) (Fin m) F) (B : Matrix (Fin m') (Fin m') F) :
    kr (A + C) B = kr A B + kr C B := by ext i j; simp only [finKronecker_apply₂, Matrix.add_apply]; ring
theorem finKronecker_add_right (A : Matrix (Fin m) (Fin m) F) (B D : Matrix (Fin m') (Fin m') F) :
    kr A (B + D) = kr A B + kr A D := by ext i j; simp only [finKronecker_apply₂, Matrix.add_apply]; ring
theorem finKronecker_sub_left (A C : Matrix (Fin m) (Fin m) F) (B : Matrix (Fin m') (Fin m') F) :
    kr (A - C) B = kr A B - kr C B := by ext i j; simp only [finKronecker_apply₂, Matrix.sub_apply]; ring
theorem finKronecker_sub_right (A : Matrix (Fin m) (Fin m) F) (B D : Matrix (Fin m') (Fin m') F) :
    kr A (B - D) = kr A B - kr A D := by ext i j; simp only [finKronecker_apply₂, Matrix.sub_apply]; ring
theorem finKronecker_smul_left (c : F) (A : Matrix (Fin m) (Fin m) F) (B : Matrix (Fin m') (Fin m') F) :
    kr (c • A) B = c • kr A B := by ext i j; simp only [finKronecker_apply₂, Matrix.smul_apply, smul_eq_mul]; ring
theorem finKronecker_smul_right (c : F) (A : Matrix (Fin m) (Fin m) F) (B : Matrix (Fin m') (Fin m') F) :
    kr A (c • B) = c • kr A B := by ext i j; simp only [finKronecker_apply₂, Matrix.smul_apply, smul_eq_mul]; ring
theorem finKronecker_neg_left (A : Matrix (Fin m) (Fin m) F) (B : Matrix (Fin m') (Fin m') F) :
    kr (-A) B = -kr A B := by ext i j; simp only [finKronecker_apply₂, Matrix.neg_apply]; ring
theorem finKronecker_neg_right (A : Matrix (Fin m) (Fin m) F) (B : Matrix (Fin m') (Fin m') F) :
    kr A (-B) = -kr A B := by ext i j; simp only [finKronecker_apply₂, Matrix.neg_apply]; ring

theorem commutator_kroneckerSum (A B : Matrix (Fin m) (Fin m) F) (A' B' : Matrix (Fin m') (Fin m') F) :
    ks A A' * ks B B' - ks B B' * ks A A' = ks (A * B - B * A) (A' * B' - B' * A') := by
  simp only [ks, add_mul, mul_add, finKronecker_mul₂, Matrix.mul_one, Matrix.one_mul, finKronecker_sub_left, finKronecker_sub_right]
  abel

theorem kroneckerSum_smul (c : F) (A : Matrix (Fin m) (Fin m) F) (A' : Matrix (Fin m') (Fin m') F) :
    ks (c • A) (c • A') = c • ks A A' := by
  rw [ks, ks, finKronecker_smul_left, finKronecker_smul_right, smul_add]

theorem kroneckerSum_neg_neg (A : Matrix (Fin m) (Fin m) F) (A' : Matrix (Fin m') (Fin m') F) :
    ks (-A) (-A') = -ks A A' := by
  rw [ks, ks, finKronecker_neg_left, finKronecker_neg_right, neg_add]

end KroneckerSum
end DeRhamReciprocity.N
end
end
section

open scoped Matrix Kronecker

noncomputable section
namespace DeRhamReciprocity.N
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
namespace KroneckerSumCharacter
open PureGradingSl2Type KroneckerSum
variable {F : Type} [Field F] {m m' : ℕ}

theorem kroneckerSum_diagonal (h : Fin m → ℤ) (h' : Fin m' → ℤ) :
    ks (Matrix.diagonal fun i => (h i : F)) (Matrix.diagonal fun i => (h' i : F)) =
      Matrix.diagonal fun k => ((h (finProdFinEquiv.symm k).1 + h' (finProdFinEquiv.symm k).2 : ℤ) : F) := by
  ext i j
  simp only [ks, Matrix.add_apply, finKronecker_apply₂, Matrix.diagonal_apply, Matrix.one_apply]
  by_cases e : i = j
  · subst e; simp
  · have e' : finProdFinEquiv.symm i ≠ finProdFinEquiv.symm j := fun h => e (finProdFinEquiv.symm.injective h)
    rw [if_neg e]
    by_cases e1 : (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm j).1
    · have e2 : (finProdFinEquiv.symm i).2 ≠ (finProdFinEquiv.symm j).2 := fun h2 => e' (Prod.ext e1 h2)
      simp only [if_neg e2, mul_zero, add_zero]
    · simp only [if_neg e1, zero_mul, zero_add]

theorem char_eq (h : Fin m → ℤ) (h' : Fin m' → ℤ) :
    Multiset.map (fun k : Fin (m * m') => h (finProdFinEquiv.symm k).1 + h' (finProdFinEquiv.symm k).2)
      Finset.univ.val = multisetSumset (Multiset.map h Finset.univ.val) (Multiset.map h' Finset.univ.val) := by
  have e1 : Multiset.map (fun k : Fin (m * m') => h (finProdFinEquiv.symm k).1 + h' (finProdFinEquiv.symm k).2)
      Finset.univ.val = Multiset.map (fun q : Fin m × Fin m' => h q.1 + h' q.2) Finset.univ.val := by
    rw [← Multiset.map_univ_val_equiv finProdFinEquiv.symm, Multiset.map_map]; rfl
  rw [e1, ← Finset.univ_product_univ, Finset.product_val]
  show Multiset.map _ (Finset.univ.val.bind fun a => Finset.univ.val.map (Prod.mk a)) = _
  rw [Multiset.map_bind, multisetSumset, Multiset.bind_map]
  congr 1; funext a
  simp only [Multiset.map_map, Function.comp_def]

end KroneckerSumCharacter

theorem PureGradingSl2Type.kroneckerSumOfTriples_holds : PureGradingSl2Type.KroneckerSumOfTriples := by
  intro F _ m m' N Fm H N' Fm' H' x x'
  refine ⟨fun hT hT' => ⟨?_, ?_, ?_⟩, fun h1 h2 => ?_, fun hD hD' => ?_⟩
  · rw [KroneckerSum.commutator_kroneckerSum, hT.1, hT'.1, KroneckerSum.kroneckerSum_smul]
  · rw [KroneckerSum.commutator_kroneckerSum, hT.2.1, hT'.2.1, KroneckerSum.kroneckerSum_neg_neg, KroneckerSum.kroneckerSum_smul]
  · rw [KroneckerSum.commutator_kroneckerSum, hT.2.2, hT'.2.2]
  · rw [KroneckerSum.commutator_kroneckerSum, h1, h2, KroneckerSum.kroneckerSum_smul]
  obtain ⟨P, h, hP, hHP, rfl⟩ := hD
  obtain ⟨P', h', hP', hHP', rfl⟩ := hD'
  refine ⟨PureGradingSl2Type.kr P P', fun k => h (finProdFinEquiv.symm k).1 + h' (finProdFinEquiv.symm k).2, ?_, ?_,
    KroneckerSumCharacter.char_eq h h'⟩
  · have hd := (Matrix.isUnit_iff_isUnit_det P).1 hP
    have hd' := (Matrix.isUnit_iff_isUnit_det P').1 hP'
    have e : PureGradingSl2Type.kr P P' * PureGradingSl2Type.kr P⁻¹ P'⁻¹ = 1 := by
      rw [KroneckerSum.finKronecker_mul₂, Matrix.mul_nonsing_inv P hd, Matrix.mul_nonsing_inv P' hd', KroneckerSum.finKronecker_one₂]
    have e2 : (PureGradingSl2Type.kr P P').det * (PureGradingSl2Type.kr P⁻¹ P'⁻¹).det = 1 := by rw [← Matrix.det_mul, e, Matrix.det_one]
    exact (Matrix.isUnit_iff_isUnit_det _).2 ⟨⟨_, _, e2, (mul_comm _ _).trans e2⟩, rfl⟩
  · rw [← KroneckerSumCharacter.kroneckerSum_diagonal, PureGradingSl2Type.ks, PureGradingSl2Type.ks, add_mul, mul_add, KroneckerSum.finKronecker_mul₂, KroneckerSum.finKronecker_mul₂, KroneckerSum.finKronecker_mul₂,
      KroneckerSum.finKronecker_mul₂, hHP, hHP', Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]

end DeRhamReciprocity.N
end
end
section

open scoped Matrix
open AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.N
namespace ExponentialRank
open PureGradingSl2Type KroneckerSum
variable {p : ℕ} [Fact p.Prime] {m m' : ℕ}

theorem rk_le {A B h : Matrix (Fin m) (Fin m) (Ql p)} (e : A = B * h) (hc : Commute B h) (i : ℕ) :
    (A ^ i).rank ≤ (B ^ i).rank := by
  rw [e, hc.mul_pow]; exact Matrix.rank_mul_le_left _ _

theorem pow_succ_zero {T : Matrix (Fin m) (Fin m) (Ql p)} (hT : IsNilpotent T) : T ^ (m + 1) = 0 := by
  have h := AutomorphyLifting.Q.TruncatedExpLog.pow_card_zero hT
  rw [Fintype.card_fin] at h
  rw [pow_succ, h, Matrix.zero_mul]

theorem exp_sub {T : Matrix (Fin m) (Fin m) (Ql p)} (hT : IsNilpotent T) :
    ∃ h, Commute T h ∧ IsNilpotent.exp T - 1 = T * h := by
  refine ⟨∑ i ∈ Finset.range m, (((i + 1).factorial : Ql p)⁻¹) • T ^ i,
    Commute.sum_right _ _ _ fun i _ => ((Commute.refl T).pow_right i).smul_right _, ?_⟩
  rw [AutomorphyLifting.Q.TruncatedExpLog.nilpotent_exp_eq_sum_range (pow_succ_zero hT), Finset.sum_range_succ', Nat.factorial_zero, Nat.cast_one,
    inv_one, one_smul, pow_zero, add_sub_cancel_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_smul_comm, pow_succ']

theorem log_fac (u : Matrix (Fin m) (Fin m) (Ql p)) :
    ∃ h, Commute (u - 1) h ∧ AutomorphyLifting.Q.unipotentLog₃ u = (u - 1) * h := by
  refine ⟨∑ j ∈ Finset.range (Fintype.card (Fin m)), ((-1 : Ql p) ^ j / ((j : Ql p) + 1)) • (u - 1) ^ j,
    Commute.sum_right _ _ _ fun i _ => ((Commute.refl _).pow_right i).smul_right _, ?_⟩
  rw [AutomorphyLifting.Q.unipotentLog₃, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_smul_comm, pow_succ']

theorem rk_eq {T : Matrix (Fin m) (Fin m) (Ql p)} (hT : IsNilpotent T) (i : ℕ) :
    ((IsNilpotent.exp T - 1) ^ i).rank = (T ^ i).rank := by
  obtain ⟨h, hc, e⟩ := exp_sub hT
  obtain ⟨g, hg, e'⟩ := log_fac (IsNilpotent.exp T)
  have eT : T = AutomorphyLifting.Q.unipotentLog₃ (IsNilpotent.exp T) := by
    rw [← AutomorphyLifting.Q.TruncatedExpLog.truncated_exp_eq_exp hT, AutomorphyLifting.Q.TruncatedExpLog.truncated_log_truncated_exp hT]
  refine le_antisymm (rk_le e hc i) ?_
  exact rk_le (eT.trans e') hg i

theorem finKronecker_zero_left (B : Matrix (Fin m') (Fin m') (Ql p)) : kr (0 : Matrix (Fin m) (Fin m) (Ql p)) B = 0 := by
  ext i j; simp [finKronecker_apply₂]
theorem finKronecker_zero_right (A : Matrix (Fin m) (Fin m) (Ql p)) : kr A (0 : Matrix (Fin m') (Fin m') (Ql p)) = 0 := by
  ext i j; simp [finKronecker_apply₂]
theorem finKronecker_one_right_pow (A : Matrix (Fin m) (Fin m) (Ql p)) (k : ℕ) :
    (kr A (1 : Matrix (Fin m') (Fin m') (Ql p))) ^ k = kr (A ^ k) 1 := by
  induction k with
  | zero => rw [pow_zero, pow_zero, finKronecker_one₂]
  | succ k ih => rw [pow_succ, ih, finKronecker_mul₂, Matrix.mul_one, ← pow_succ]
theorem finKronecker_one_left_pow (B : Matrix (Fin m') (Fin m') (Ql p)) (k : ℕ) :
    (kr (1 : Matrix (Fin m) (Fin m) (Ql p)) B) ^ k = kr 1 (B ^ k) := by
  induction k with
  | zero => rw [pow_zero, pow_zero, finKronecker_one₂]
  | succ k ih => rw [pow_succ, ih, finKronecker_mul₂, Matrix.mul_one, ← pow_succ]
theorem finKronecker_sum_left (s : Finset ℕ) (f : ℕ → Matrix (Fin m) (Fin m) (Ql p)) (B : Matrix (Fin m') (Fin m') (Ql p)) :
    kr (∑ i ∈ s, f i) B = ∑ i ∈ s, kr (f i) B := by
  ext i j; simp [finKronecker_apply₂, Matrix.sum_apply, Finset.sum_mul]
theorem finKronecker_sum_right (s : Finset ℕ) (A : Matrix (Fin m) (Fin m) (Ql p)) (f : ℕ → Matrix (Fin m') (Fin m') (Ql p)) :
    kr A (∑ i ∈ s, f i) = ∑ i ∈ s, kr A (f i) := by
  ext i j; simp [finKronecker_apply₂, Matrix.sum_apply, Finset.mul_sum]

theorem exp_left {L : Matrix (Fin m) (Fin m) (Ql p)} (hL : IsNilpotent L) :
    IsNilpotent.exp (kr L (1 : Matrix (Fin m') (Fin m') (Ql p))) = kr (IsNilpotent.exp L) 1 := by
  have h1 : (kr L (1 : Matrix (Fin m') (Fin m') (Ql p))) ^ (m + 1) = 0 := by
    rw [finKronecker_one_right_pow, pow_succ_zero hL, finKronecker_zero_left]
  rw [AutomorphyLifting.Q.TruncatedExpLog.nilpotent_exp_eq_sum_range h1, AutomorphyLifting.Q.TruncatedExpLog.nilpotent_exp_eq_sum_range (pow_succ_zero hL), finKronecker_sum_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [finKronecker_one_right_pow, finKronecker_smul_left]

theorem exp_right {L : Matrix (Fin m') (Fin m') (Ql p)} (hL : IsNilpotent L) :
    IsNilpotent.exp (kr (1 : Matrix (Fin m) (Fin m) (Ql p)) L) = kr 1 (IsNilpotent.exp L) := by
  have h1 : (kr (1 : Matrix (Fin m) (Fin m) (Ql p)) L) ^ (m' + 1) = 0 := by
    rw [finKronecker_one_left_pow, pow_succ_zero hL, finKronecker_zero_right]
  rw [AutomorphyLifting.Q.TruncatedExpLog.nilpotent_exp_eq_sum_range h1, AutomorphyLifting.Q.TruncatedExpLog.nilpotent_exp_eq_sum_range (pow_succ_zero hL), finKronecker_sum_right]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [finKronecker_one_left_pow, finKronecker_smul_right]

end ExponentialRank

theorem PureGradingSl2Type.expLogPreservesJordanType_holds : PureGradingSl2Type.ExpLogPreservesJordanType := by
  intro p _ m m'
  refine ⟨fun u β hu => ?_, fun L L' hL hL' => ?_, fun T γ hT => ?_⟩
  · have hn : IsNilpotent (AutomorphyLifting.Q.unipotentLog₃ u) := AutomorphyLifting.Q.TruncatedExpLog.isNilpotent_truncated_log hu.1
    have ex : IsNilpotent.exp (AutomorphyLifting.Q.unipotentLog₃ u) = u := by
      rw [← AutomorphyLifting.Q.TruncatedExpLog.truncated_exp_eq_exp hn]; exact AutomorphyLifting.Q.TruncatedExpLog.truncated_exp_truncated_log hu.1
    obtain ⟨g, hg, eg⟩ := ExponentialRank.log_fac u
    refine ⟨AutomorphyLifting.Q.unipotentLog₃ u, ⟨hn, hu.2.1, hu.2.2.1, fun i => ?_⟩, ex⟩
    rw [← hu.2.2.2 i]
    refine le_antisymm (ExponentialRank.rk_le eg hg i) ?_
    obtain ⟨h, hc, e⟩ := ExponentialRank.exp_sub hn
    rw [ex] at e
    exact ExponentialRank.rk_le e hc i
  · have n1 : IsNilpotent (PureGradingSl2Type.kr L (1 : Matrix (Fin m') (Fin m') (Ql p))) := by
      obtain ⟨k, hk⟩ := hL; exact ⟨k, by rw [ExponentialRank.finKronecker_one_right_pow, hk, ExponentialRank.finKronecker_zero_left]⟩
    have n2 : IsNilpotent (PureGradingSl2Type.kr (1 : Matrix (Fin m) (Fin m) (Ql p)) L') := by
      obtain ⟨k, hk⟩ := hL'; exact ⟨k, by rw [ExponentialRank.finKronecker_one_left_pow, hk, ExponentialRank.finKronecker_zero_right]⟩
    have hc : Commute (PureGradingSl2Type.kr L (1 : Matrix (Fin m') (Fin m') (Ql p)))
        (PureGradingSl2Type.kr (1 : Matrix (Fin m) (Fin m) (Ql p)) L') := by
      unfold Commute SemiconjBy
      rw [KroneckerSum.finKronecker_mul₂, KroneckerSum.finKronecker_mul₂, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]
    rw [PureGradingSl2Type.ks, IsNilpotent.exp_add_of_commute hc n1 n2, ExponentialRank.exp_left hL, ExponentialRank.exp_right hL',
      KroneckerSum.finKronecker_mul₂, Matrix.mul_one, Matrix.one_mul]
  · refine ⟨IsNilpotent.isNilpotent_exp_sub_one hT.1, hT.2.1, hT.2.2.1, fun i => ?_⟩
    rw [ExponentialRank.rk_eq hT.1, hT.2.2.2 i]

end DeRhamReciprocity.N
end
end

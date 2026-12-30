import Mathlib
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Reduced
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
section

open scoped Matrix
open Matrix

noncomputable section
namespace DeRhamReciprocity
namespace TransvectionGeneration
variable {F : Type} [Field F] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem diag_two {i j : ι} (hij : i ≠ j) {a : F} (ha : a ≠ 0) :
    transvection i j (a - 1) * (transvection j i 1 * (transvection i j (a⁻¹ - 1) * transvection j i (-a))) =
      diagonal (Function.update (Function.update 1 j a⁻¹) i a) := by
  refine Matrix.ext fun k l => ?_
  have hji := hij.symm
  by_cases hk : k = i <;> by_cases hk' : k = j <;> by_cases hl : l = i <;> by_cases hl' : l = j <;>
    subst_vars <;> simp_all [transvection, Matrix.add_mul, Matrix.mul_add, Matrix.one_apply, Matrix.single_apply,
      diagonal_apply, Function.update_apply, eq_comm] <;> field_simp <;> ring

theorem diag_mem (C : Submonoid (Matrix ι ι F)) (hT : ∀ i j : ι, i ≠ j → ∀ c : F, transvection i j c ∈ C)
    (D : ι → F) (hD : ∏ i, D i = 1) : diagonal D ∈ C := by
  by_cases hι : IsEmpty ι
  · have : diagonal D = 1 := Subsingleton.elim _ _
    rw [this]
    exact C.one_mem
  obtain ⟨i₀⟩ := not_isEmpty_iff.1 hι
  have hD0 : ∀ i, D i ≠ 0 := fun i h0 => by
    have := Finset.prod_eq_zero (Finset.mem_univ i) h0
    rw [hD] at this
    exact one_ne_zero this
  have key : ∀ s : Finset ι, i₀ ∉ s →
      diagonal (fun k => if k ∈ s then D k else if k = i₀ then (∏ i ∈ s, D i)⁻¹ else 1) ∈ C := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      have : diagonal (fun k => if k ∈ (∅ : Finset ι) then D k else if k = i₀ then (∏ i ∈ (∅ : Finset ι), D i)⁻¹ else 1) =
          (1 : Matrix ι ι F) := by
        rw [← diagonal_one]
        congr 1
        funext k
        simp
      rw [this]
      exact C.one_mem
    | insert j s hj ih =>
      intro h0
      have hj0 : j ≠ i₀ := fun e => h0 (e ▸ Finset.mem_insert_self j s)
      have hs0 : i₀ ∉ s := fun e => h0 (Finset.mem_insert_of_mem e)
      have e := diag_two hj0 (hD0 j)
      have hm := C.mul_mem (ih hs0) (e ▸ C.mul_mem (hT _ _ hj0 _) (C.mul_mem (hT _ _ hj0.symm _)
        (C.mul_mem (hT _ _ hj0 _) (hT _ _ hj0.symm _))))
      rw [diagonal_mul_diagonal] at hm
      convert hm using 2
      funext k
      rw [Finset.prod_insert hj]
      by_cases hkj : k = j
      · subst hkj
        simp [hj, hj0]
      · by_cases hk0 : k = i₀
        · subst hk0
          simp [hkj, h0, hs0, Ne.symm hkj, mul_comm]
        · by_cases hks : k ∈ s
          · simp [hkj, hks, hk0]
          · simp [hkj, hks, hk0]
  have h := key (Finset.univ.erase i₀) (Finset.notMem_erase i₀ _)
  convert h using 2
  funext k
  by_cases hk : k = i₀
  · subst hk
    have e := Finset.mul_prod_erase Finset.univ D (Finset.mem_univ k)
    rw [hD] at e
    simp only [Finset.mem_erase, ne_eq, not_true_eq_false, false_and, if_false, if_true]
    exact eq_inv_of_mul_eq_one_left e
  · simp [hk]

theorem sl_mem (C : Submonoid (Matrix ι ι F)) (hT : ∀ i j : ι, i ≠ j → ∀ c : F, transvection i j c ∈ C)
    (s : Matrix ι ι F) (hs : s.det = 1) : s ∈ C := by
  obtain ⟨L, L', D, rfl⟩ := Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec s
  have hL : ∀ L : List (TransvectionStruct ι F), (L.map TransvectionStruct.toMatrix).prod ∈ C := by
    intro L
    refine Submonoid.list_prod_mem _ fun x hx => ?_
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 hx
    exact hT _ _ t.hij _
  refine C.mul_mem (C.mul_mem (hL L) (diag_mem C hT D ?_)) (hL L')
  rw [det_mul, det_mul, TransvectionStruct.det_toMatrix_prod, TransvectionStruct.det_toMatrix_prod, det_diagonal] at hs
  simpa using hs

end TransvectionGeneration
end DeRhamReciprocity
end
end
section
open Polynomial
noncomputable section
namespace DeRhamReciprocity
namespace PolynomialProductMultiplicities
variable {k : Type} [Field k] {J : Type} [Fintype J] {Γ : Type}

lemma nextCoeff_prod_pow_monic (P : J → Γ → k[X]) (hm : ∀ j g, (P j g).Monic) (a : J → ℕ) (g : Γ) :
    (∏ j, P j g ^ a j).nextCoeff = ∑ j, (a j : k) * (P j g).nextCoeff := by
  rw [Monic.nextCoeff_prod _ _ fun j _ => (hm j g).pow (a j)]
  exact Finset.sum_congr rfl fun j _ => by rw [(hm j g).nextCoeff_pow, nsmul_eq_mul]

lemma prod_pow_monic_ne_zero (P : J → Γ → k[X]) (hm : ∀ j g, (P j g).Monic) (a : J → ℕ) (g : Γ) :
    ∏ j, P j g ^ a j ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hm j g).ne_zero

lemma pow_inj {p : ℕ} [CharP k p] (hp : p.Prime) {x y : k[X]} (h : x ^ p = y ^ p) : x = y := by
  have : Fact p.Prime := ⟨hp⟩
  have e : (x - y) ^ p = 0 := by rw [sub_pow_char, h, sub_self]
  exact sub_eq_zero.1 (pow_eq_zero_iff hp.ne_zero |>.1 e)

lemma cast_eq (P : J → Γ → k[X]) (hm : ∀ j g, (P j g).Monic)
    (hli : LinearIndependent k fun j g => (P j g).nextCoeff) (a b : J → ℕ)
    (h : ∀ g, ∏ j, P j g ^ a j = ∏ j, P j g ^ b j) (j : J) : (a j : k) = (b j : k) := by
  rw [Fintype.linearIndependent_iff] at hli
  have := hli (fun j => (a j : k) - (b j : k)) (funext fun g => by
    have e := congrArg Polynomial.nextCoeff (h g)
    rw [nextCoeff_prod_pow_monic P hm, nextCoeff_prod_pow_monic P hm] at e
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_mul, Finset.sum_sub_distrib, e,
      sub_self]) j
  exact sub_eq_zero.1 this

theorem mult_eq (P : J → Γ → k[X]) (hm : ∀ j g, (P j g).Monic)
    (hli : LinearIndependent k fun j g => (P j g).nextCoeff) : ∀ (N : ℕ) (a b : J → ℕ),
    ∑ j, (a j + b j) ≤ N → (∀ g, ∏ j, P j g ^ a j = ∏ j, P j g ^ b j) → a = b := by
  intro N
  induction N with
  | zero =>
    intro a b hs _
    funext j
    have := Finset.sum_eq_zero_iff.1 (Nat.le_zero.1 hs) j (Finset.mem_univ j)
    omega
  | succ N ih =>
    intro a b hs h
    obtain ⟨c, hc⟩ : ∃ f : J → ℕ, ∀ j, f j = min (a j) (b j) := ⟨_, fun _ => rfl⟩
    obtain ⟨a', ha'⟩ : ∃ f : J → ℕ, ∀ j, f j = a j - c j := ⟨_, fun _ => rfl⟩
    obtain ⟨b', hb'⟩ : ∃ f : J → ℕ, ∀ j, f j = b j - c j := ⟨_, fun _ => rfl⟩
    have ha : ∀ j, a j = c j + a' j := fun j => by have := hc j; have := ha' j; omega
    have hb : ∀ j, b j = c j + b' j := fun j => by have := hc j; have := hb' j; omega
    have hp : ∀ (e : J → ℕ) (he : ∀ j, e j = c j + (e j - c j)) g,
        ∏ j, P j g ^ e j = (∏ j, P j g ^ c j) * ∏ j, P j g ^ (e j - c j) := fun e he g => by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ => by rw [← pow_add, ← he j]
    have h1 : ∀ g, ∏ j, P j g ^ a' j = ∏ j, P j g ^ b' j := fun g => by
      have e1 := hp a (fun j => by have := hc j; omega) g
      have e2 := hp b (fun j => by have := hc j; omega) g
      simp only [← ha'] at e1
      simp only [← hb'] at e2
      exact mul_left_cancel₀ (prod_pow_monic_ne_zero P hm c g) (by rw [← e1, ← e2, h])
    by_cases hz : ∀ j, a' j = 0 ∧ b' j = 0
    · funext j
      rw [ha j, hb j, (hz j).1, (hz j).2]
    push Not at hz
    obtain ⟨j0, hj0⟩ := hz
    have hcast := cast_eq P hm hli a' b' h1
    have dz : ∀ j, ringChar k ∣ a' j ∧ ringChar k ∣ b' j := fun j => by
      have hd : a' j = 0 ∨ b' j = 0 := by have := hc j; have := ha' j; have := hb' j; omega
      have := hcast j
      rcases hd with e | e
      · rw [e, Nat.cast_zero] at this
        exact ⟨e ▸ dvd_zero _, (ringChar.spec k _).1 this.symm⟩
      · rw [e, Nat.cast_zero] at this
        exact ⟨(ringChar.spec k _).1 this, e ▸ dvd_zero _⟩
    have hp0 : ringChar k ≠ 0 := by
      intro e
      have := dz j0
      rw [e, zero_dvd_iff, zero_dvd_iff] at this
      exact hj0 this.1 this.2
    have hpp : (ringChar k).Prime := (CharP.char_is_prime_or_zero k (ringChar k)).resolve_right hp0
    choose α hα using fun j => (dz j).1
    choose β hβ using fun j => (dz j).2
    have hpw : ∀ (e e' : J → ℕ) (he : ∀ j, e j = ringChar k * e' j) g,
        ∏ j, P j g ^ e j = (∏ j, P j g ^ e' j) ^ ringChar k := fun e e' he g => by
      rw [← Finset.prod_pow]
      exact Finset.prod_congr rfl fun j _ => by rw [he j, mul_comm, pow_mul]
    have h2 : ∀ g, ∏ j, P j g ^ α j = ∏ j, P j g ^ β j := fun g =>
      pow_inj hpp (by rw [← hpw a' α hα, ← hpw b' β hβ, h1])
    have two := hpp.two_le
    have hlt : ∑ j, (α j + β j) < ∑ j, (a' j + b' j) := by
      refine Finset.sum_lt_sum (fun j _ => ?_) ⟨j0, Finset.mem_univ _, ?_⟩
      · rw [hα j, hβ j]; nlinarith
      · have hpos : 0 < a' j0 + b' j0 := by
          by_contra hn
          exact hj0 (by omega) (by omega)
        rw [hα j0, hβ j0] at hpos ⊢
        have : 0 < α j0 + β j0 := by
          rcases Nat.eq_zero_or_pos (α j0 + β j0) with e | e
          · rw [Nat.add_eq_zero_iff] at e; rw [e.1, e.2] at hpos; simp at hpos
          · exact e
        nlinarith
    have hle : ∑ j, (a' j + b' j) ≤ ∑ j, (a j + b j) :=
      Finset.sum_le_sum fun j _ => by have := ha j; have := hb j; omega
    have hab := ih α β (by omega) h2
    funext j
    rw [ha j, hb j, hα j, hβ j, hab]

end PolynomialProductMultiplicities
end DeRhamReciprocity
end
end
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity
namespace SemisimpleNormalFormStatements
namespace InvariantOrthogonalComplement

variable {k : Type} [Field k] {n : ℕ} {Γ : Type} [Group Γ]

def Inv (r : Γ →* GL (Fin n) k) (V : Submodule k (Fin n → k)) : Prop :=
  ∀ g, ∀ v ∈ V, (r g).val *ᵥ v ∈ V

def orth (X : Matrix (Fin n) (Fin n) k) (S : Submodule k (Fin n → k)) : Submodule k (Fin n → k) :=
  (Matrix.toBilin' X).orthogonal S

theorem mem_orth {X : Matrix (Fin n) (Fin n) k} {S : Submodule k (Fin n → k)} {y : Fin n → k} :
    y ∈ orth X S ↔ ∀ s ∈ S, s ⬝ᵥ X *ᵥ y = 0 := by
  simp [orth, LinearMap.BilinForm.mem_orthogonal_iff, Matrix.toBilin'_apply']

theorem inv_inf {r : Γ →* GL (Fin n) k} {V W : Submodule k (Fin n → k)} (hV : Inv r V) (hW : Inv r W) :
    Inv r (V ⊓ W) :=
  fun g v hv => ⟨hV g v hv.1, hW g v hv.2⟩

theorem inv_sup {r : Γ →* GL (Fin n) k} {V W : Submodule k (Fin n → k)} (hV : Inv r V) (hW : Inv r W) :
    Inv r (V ⊔ W) := by
  intro g v hv
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
  rw [Matrix.mulVec_add]
  exact Submodule.add_mem_sup (hV g a ha) (hW g b hb)

theorem unit_inv_mul (r : Γ →* GL (Fin n) k) (h : Γ) : (r h⁻¹).val * (r h).val = 1 := by
  rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]

theorem symm_form {X : Matrix (Fin n) (Fin n) k} (hX : Xᵀ = X) (x y : Fin n → k) :
    x ⬝ᵥ X *ᵥ y = y ⬝ᵥ X *ᵥ x := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hX, dotProduct_comm]

theorem orth_inv (θ : Γ →* Γ) (χ : Γ → k) (r : Γ →* GL (Fin n) k) (X : Matrix (Fin n) (Fin n) k)
    (hθ : ∀ g, θ (θ g) = g) (hi : ∀ g, χ g • ((r g).valᵀ * X * (r (θ g)).val) = X)
    {S : Submodule k (Fin n → k)} (hS : Inv r S) : Inv r (orth X S) := by
  intro h y hy
  rw [mem_orth] at hy ⊢
  intro s hs
  have hg : θ (θ h)⁻¹ = h⁻¹ := by rw [map_inv, hθ]
  have e := hi (θ h)⁻¹
  rw [hg] at e
  have hs' : (r (θ h)⁻¹).val *ᵥ s ∈ S := hS _ s hs
  have m : ((r (θ h)⁻¹).valᵀ * X * (r h⁻¹).val) *ᵥ ((r h).val *ᵥ y)
      = (r (θ h)⁻¹).valᵀ *ᵥ (X *ᵥ y) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, unit_inv_mul, Matrix.mul_one, ← Matrix.mulVec_mulVec]
  rw [← e, Matrix.smul_mulVec, dotProduct_smul, m, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
    hy _ hs', smul_zero]

theorem orth_top (X : GL (Fin n) k) {y : Fin n → k} (hy : y ∈ orth X.val ⊤) : y = 0 := by
  rw [mem_orth] at hy
  have h0 : X.val *ᵥ y = 0 := by
    funext i
    have := hy (Pi.single i 1) Submodule.mem_top
    simpa using this
  have : y = (X⁻¹).val *ᵥ (X.val *ᵥ y) := by
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
  rw [this, h0, Matrix.mulVec_zero]

theorem finrank_orth (X : GL (Fin n) k) (S : Submodule k (Fin n → k)) :
    Module.finrank k (orth X.val S) + Module.finrank k S = n := by
  have h := LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B := Matrix.toBilin' X.val) S
  have hk : S ⊓ (Matrix.toBilin' X.val).ker = ⊥ := by
    rw [eq_bot_iff]
    intro y hy
    have h1 : ∀ x, y ⬝ᵥ X.val *ᵥ x = 0 := fun x => by
      have := LinearMap.congr_fun (LinearMap.mem_ker.1 hy.2) x
      simpa [Matrix.toBilin'_apply'] using this
    have h0 : y ᵥ* X.val = 0 := by
      funext i
      have := h1 (Pi.single i 1)
      rw [Matrix.dotProduct_mulVec] at this
      simpa using this
    have : y = (y ᵥ* X.val) ᵥ* (X⁻¹).val := by
      rw [Matrix.vecMul_vecMul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.vecMul_one]
    rw [Submodule.mem_bot, this, h0, Matrix.zero_vecMul]
  rw [hk, finrank_bot, Module.finrank_fin_fun] at h
  unfold orth
  omega

end InvariantOrthogonalComplement
end SemisimpleNormalFormStatements
end DeRhamReciprocity
end
end
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity
namespace SemisimpleNormalFormStatements
namespace SemisimpleFromPieces
open InvariantOrthogonalComplement

variable {k : Type} [Field k] {n : ℕ} {Γ : Type} [Group Γ]

def Piece (r : Γ →* GL (Fin n) k) (A : Submodule k (Fin n → k)) : Prop :=
  ∀ S, Inv r S → ¬ A ≤ S → ∃ C ≤ A, Inv r C ∧ C ≠ ⊥ ∧ C ⊓ S = ⊥

theorem step {W W' C : Submodule k (Fin n → k)} (hd : W ⊓ W' = ⊥)
    (hC : C ⊓ (W ⊔ W') = ⊥) : W ⊓ (W' ⊔ C) = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  obtain ⟨a, ha, c, hc, hac⟩ := Submodule.mem_sup.1 hx.2
  have hc0 : c = 0 := by
    have : c ∈ C ⊓ (W ⊔ W') := ⟨hc, by
      have : c = x - a := by rw [← hac]; abel
      rw [this]; exact Submodule.sub_mem _ (Submodule.mem_sup_left hx.1) (Submodule.mem_sup_right ha)⟩
    rw [hC] at this; exact (Submodule.mem_bot k).1 this
  rw [hc0, add_zero] at hac
  have : x ∈ W ⊓ W' := ⟨hx.1, hac ▸ ha⟩
  rw [hd] at this; exact this

theorem grow {W W' C : Submodule k (Fin n → k)} (hC0 : C ≠ ⊥) (hC : C ⊓ (W ⊔ W') = ⊥) :
    Module.finrank k ↥(W ⊔ W') < Module.finrank k ↥(W ⊔ (W' ⊔ C)) := by
  apply Submodule.finrank_lt_finrank_of_lt
  rw [← sup_assoc]
  refine lt_of_le_of_ne le_sup_left fun h => hC0 ?_
  have : C ≤ W ⊔ W' := by rw [h]; exact le_sup_right
  rw [← hC]; exact (inf_eq_left.2 this).symm

theorem semisimple_of_pieces (r : Γ →* GL (Fin n) k) (A B D : Submodule k (Fin n → k))
    (hA : Piece r A) (hB : Piece r B) (hD : Piece r D) (ht : A ⊔ B ⊔ D = ⊤)
    (W : Submodule k (Fin n → k)) (hW : Inv r W) : ∃ W', Inv r W' ∧ IsCompl W W' := by
  have key : ∀ d : ℕ, ∀ W', Inv r W' → W ⊓ W' = ⊥ → n - Module.finrank k ↥(W ⊔ W') ≤ d →
      ∃ W'', Inv r W'' ∧ IsCompl W W'' := by
    intro d
    induction d with
    | zero =>
      intro W' hW' hd hn
      refine ⟨W', hW', disjoint_iff.2 hd, codisjoint_iff.2 ?_⟩
      apply Submodule.eq_top_of_finrank_eq
      have := Submodule.finrank_le (W ⊔ W')
      rw [Module.finrank_fin_fun] at this ⊢
      omega
    | succ d ih =>
      intro W' hW' hd hn
      by_cases htop : W ⊔ W' = ⊤
      · exact ⟨W', hW', disjoint_iff.2 hd, codisjoint_iff.2 htop⟩
      have hS : Inv r (W ⊔ W') := inv_sup hW hW'
      have hP : ∃ P, Piece r P ∧ ¬ P ≤ W ⊔ W' := by
        by_contra hc
        simp only [not_exists, not_and, not_not] at hc
        apply htop
        rw [eq_top_iff, ← ht]
        exact sup_le (sup_le (hc A hA) (hc B hB)) (hc D hD)
      obtain ⟨P, hP, hPS⟩ := hP
      obtain ⟨C, -, hCi, hC0, hC⟩ := hP _ hS hPS
      refine ih (W' ⊔ C) (inv_sup hW' hCi) (step hd hC) ?_
      have h1 := grow hC0 hC
      have h2 := Submodule.finrank_le (W ⊔ (W' ⊔ C))
      rw [Module.finrank_fin_fun] at h2
      omega
  exact key n ⊥ (fun g v hv => by rw [(Submodule.mem_bot k).1 hv, Matrix.mulVec_zero]; exact Submodule.zero_mem _)
    (inf_bot_eq _) (Nat.sub_le _ _)

end SemisimpleFromPieces
end SemisimpleNormalFormStatements
end DeRhamReciprocity
end
end
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity
namespace SemisimpleNormalFormStatements
namespace AnisotropicPieces
open InvariantOrthogonalComplement SemisimpleFromPieces

variable {k : Type} [Field k] {n : ℕ} {Γ : Type} [Group Γ]

theorem fr_inf_orth (X : GL (Fin n) k) (A S : Submodule k (Fin n → k)) :
    Module.finrank k ↥A ≤ Module.finrank k ↥(A ⊓ orth X.val S) + Module.finrank k ↥S := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq A (orth X.val S)
  have h2 := Submodule.finrank_le (A ⊔ orth X.val S)
  have h3 := finrank_orth X S
  rw [Module.finrank_fin_fun] at h2
  omega

theorem ne_bot_of_pos {C : Submodule k (Fin n → k)} (h : 0 < Module.finrank k ↥C) : C ≠ ⊥ := by
  rintro rfl; rw [finrank_bot] at h; omega

theorem fr_lt {S A : Submodule k (Fin n → k)} (h1 : S ≤ A) (h2 : ¬ A ≤ S) :
    Module.finrank k ↥S < Module.finrank k ↥A :=
  Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge h1 h2)

theorem piece_of_invariant_complements {r : Γ →* GL (Fin n) k} {U : Submodule k (Fin n → k)} (hU : Inv r U)
    (hss : ∀ V ≤ U, Inv r V → ∃ V' ≤ U, Inv r V' ∧ V ⊓ V' = ⊥ ∧ V ⊔ V' = U) : Piece r U := by
  intro S hS hUS
  obtain ⟨V', hV'U, hV', h1, h2⟩ := hss (S ⊓ U) inf_le_right (inv_inf hS hU)
  refine ⟨V', hV'U, hV', fun h => hUS ?_, ?_⟩
  · rw [h, sup_bot_eq] at h2; rw [← h2]; exact inf_le_left
  · rw [eq_bot_iff, ← h1]
    exact le_inf (le_inf inf_le_right (inf_le_left.trans hV'U)) inf_le_left

theorem piece_aniso (θ : Γ →* Γ) (χ : Γ → k) {r : Γ →* GL (Fin n) k} (X : GL (Fin n) k)
    (hθ : ∀ g, θ (θ g) = g) (hi : ∀ g, χ g • ((r g).valᵀ * X.val * (r (θ g)).val) = X.val)
    {Z : Submodule k (Fin n → k)} (hZ : Inv r Z)
    (han : ∀ V ≤ Z, Inv r V → (∀ x ∈ V, ∀ y ∈ V, x ⬝ᵥ X.val *ᵥ y = 0) → V = ⊥) : Piece r Z := by
  intro S hS hZS
  have hS0 : Inv r (S ⊓ Z) := inv_inf hS hZ
  have hC : Inv r (Z ⊓ orth X.val (S ⊓ Z)) := inv_inf hZ (orth_inv θ χ r X.val hθ hi hS0)
  refine ⟨Z ⊓ orth X.val (S ⊓ Z), inf_le_left, hC, ne_bot_of_pos ?_, ?_⟩
  · have h1 := fr_inf_orth X Z (S ⊓ Z)
    have h2 := fr_lt (inf_le_right : S ⊓ Z ≤ Z) (fun h => hZS (h.trans inf_le_left))
    omega
  · apply han _ (inf_le_left.trans inf_le_left) (inv_inf hC hS)
    intro x hx y hy
    exact (mem_orth.1 hy.1.2) x ⟨hx.2, hx.1.1⟩

end AnisotropicPieces
end SemisimpleNormalFormStatements
end DeRhamReciprocity
end
end
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity
namespace SemisimpleNormalFormStatements
namespace DualPairPiece
open InvariantOrthogonalComplement SemisimpleFromPieces AnisotropicPieces

variable {k : Type} [Field k] {n : ℕ} {Γ : Type} [Group Γ]

theorem piece_dual (θ : Γ →* Γ) (χ : Γ → k) {r : Γ →* GL (Fin n) k} (X : GL (Fin n) k)
    (hθ : ∀ g, θ (θ g) = g) (hi : ∀ g, χ g • ((r g).valᵀ * X.val * (r (θ g)).val) = X.val)
    (hX : X.valᵀ = X.val) {U U' Z : Submodule k (Fin n → k)} (hU : Inv r U) (hU' : Inv r U')
    (ht : U ⊔ U' ⊔ Z = ⊤) (hiso : ∀ x ∈ U', ∀ y ∈ U' ⊔ Z, x ⬝ᵥ X.val *ᵥ y = 0)
    (hss : ∀ V ≤ U, Inv r V → ∃ V' ≤ U, Inv r V' ∧ V ⊓ V' = ⊥ ∧ V ⊔ V' = U) : Piece r U' := by
  intro S hS hUS
  have hS0 : Inv r (S ⊓ U') := inv_inf hS hU'
  have hT : Inv r (U ⊓ orth X.val (S ⊓ U')) := inv_inf hU (orth_inv θ χ r X.val hθ hi hS0)
  obtain ⟨T', -, hT', h1, h2⟩ := hss _ inf_le_left hT
  have hC : Inv r (U' ⊓ orth X.val T') := inv_inf hU' (orth_inv θ χ r X.val hθ hi hT')
  refine ⟨_, inf_le_left, hC, ne_bot_of_pos ?_, ?_⟩
  · have a1 := fr_inf_orth X U (S ⊓ U')
    have a2 := Submodule.finrank_sup_add_finrank_inf_eq (U ⊓ orth X.val (S ⊓ U')) T'
    rw [h1, h2, finrank_bot] at a2
    have a3 := fr_inf_orth X U' T'
    have a4 := fr_lt (inf_le_right : S ⊓ U' ≤ U') (fun h => hUS (h.trans inf_le_left))
    omega
  · rw [eq_bot_iff]
    rintro x ⟨⟨hxU', hxo⟩, hxS⟩
    rw [Submodule.mem_bot]
    apply orth_top X
    rw [mem_orth]
    intro v _
    have hv : v ∈ U ⊔ U' ⊔ Z := ht ▸ Submodule.mem_top
    obtain ⟨ab, hab, c, hc, rfl⟩ := Submodule.mem_sup.1 hv
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hab
    rw [← h2] at ha
    obtain ⟨t, htT, t', ht', rfl⟩ := Submodule.mem_sup.1 ha
    have e1 : t ⬝ᵥ X.val *ᵥ x = 0 := by
      rw [symm_form hX]; exact (mem_orth.1 htT.2) x ⟨hxS, hxU'⟩
    have e2 : t' ⬝ᵥ X.val *ᵥ x = 0 := (mem_orth.1 hxo) t' ht'
    have e3 : b ⬝ᵥ X.val *ᵥ x = 0 := hiso b hb x (Submodule.mem_sup_left hxU')
    have e4 : c ⬝ᵥ X.val *ᵥ x = 0 := by
      rw [symm_form hX]; exact hiso x hxU' c (Submodule.mem_sup_right hc)
    simp only [add_dotProduct, e1, e2, e3, e4, add_zero]

end DualPairPiece
end SemisimpleNormalFormStatements
end DeRhamReciprocity
end
end
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity
namespace TracePairingLinearExtension

variable {F : Type} [Field F] {n : ℕ}

theorem all_of {S : Type} {σ : S → Matrix (Fin n) (Fin n) F} (hs : Submodule.span F (Set.range σ) = ⊤)
    (P : Matrix (Fin n) (Fin n) F → Prop) (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x + y))
    (hsm : ∀ (a : F) x, P x → P (a • x)) (h : ∀ s, P (σ s)) (B : Matrix (Fin n) (Fin n) F) : P B := by
  have hB : B ∈ Submodule.span F (Set.range σ) := hs ▸ Submodule.mem_top
  induction hB using Submodule.span_induction with
  | mem x hx => obtain ⟨s, rfl⟩ := hx; exact h s
  | zero => exact h0
  | add x y _ _ hx hy => exact hadd x y hx hy
  | smul a x _ hx => exact hsm a x hx

theorem tr_nondeg {S : Type} {σ : S → Matrix (Fin n) (Fin n) F} (hs : Submodule.span F (Set.range σ) = ⊤)
    {D : Matrix (Fin n) (Fin n) F} (h : ∀ s, (D * σ s).trace = 0) : D = 0 := by
  have hall : ∀ B, (D * B).trace = 0 := all_of hs _ (by simp)
    (fun x y hx hy => by rw [Matrix.mul_add, Matrix.trace_add, hx, hy, add_zero])
    (fun a x hx => by rw [Matrix.mul_smul, Matrix.trace_smul, hx, smul_zero]) h
  ext i j
  have := hall (Matrix.single j i 1)
  simpa [Matrix.trace, Matrix.mul_apply, Matrix.single_apply, ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq'] using this

theorem scal {S : Type} {σ : S → Matrix (Fin n) (Fin n) F} (hs : Submodule.span F (Set.range σ) = ⊤)
    {Z : Matrix (Fin n) (Fin n) F} (h : ∀ s, Z * σ s = σ s * Z) : ∃ a : F, Z = Matrix.scalar (Fin n) a := by
  have hall : ∀ B, Z * B = B * Z := all_of hs _ (by simp)
    (fun x y hx hy => by rw [Matrix.mul_add, Matrix.add_mul, hx, hy])
    (fun a x hx => by rw [Matrix.mul_smul, Matrix.smul_mul, hx]) h
  obtain ⟨a, ha⟩ := Matrix.mem_range_scalar_of_commute_single (M := Z) fun i j _ => (hall _).symm
  exact ⟨a, ha.symm⟩

theorem ext_lin {S : Type} {σ τ : S → Matrix (Fin n) (Fin n) F} (hs : Submodule.span F (Set.range σ) = ⊤)
    (ht : Submodule.span F (Set.range τ) = ⊤)
    (hk : ∀ f : S →₀ F, Finsupp.linearCombination F σ f = 0 → ∀ t, (Finsupp.linearCombination F τ f * τ t).trace = 0) :
    ∃ φ : Matrix (Fin n) (Fin n) F →ₗ[F] Matrix (Fin n) (Fin n) F, ∀ s, φ (σ s) = τ s := by
  have hsur : LinearMap.range (Finsupp.linearCombination F σ) = ⊤ := by
    rw [Finsupp.range_linearCombination]; exact hs
  obtain ⟨g, hg⟩ := (Finsupp.linearCombination F σ).exists_rightInverse_of_surjective hsur
  refine ⟨Finsupp.linearCombination F τ ∘ₗ g, fun s => ?_⟩
  have e1 : Finsupp.linearCombination F σ (g (σ s) - Finsupp.single s 1) = 0 := by
    rw [map_sub, ← LinearMap.comp_apply, hg]; simp
  have e2 := tr_nondeg ht (hk _ e1)
  rw [map_sub, sub_eq_zero] at e2
  simpa using e2

end TracePairingLinearExtension
end DeRhamReciprocity
end
end
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity
namespace EqualTraceSpanningFamilies
open TracePairingLinearExtension

variable {F : Type} [Field F] {n : ℕ}

structure Dat (S : Type) (σ τ : S → Matrix (Fin n) (Fin n) F) : Prop where
  mul : ∀ s t, ∃ u, σ u = σ s * σ t ∧ τ u = τ s * τ t
  one : ∃ u, σ u = 1 ∧ τ u = 1
  tr : ∀ s, (σ s).trace = (τ s).trace
  sps : Submodule.span F (Set.range σ) = ⊤
  spt : Submodule.span F (Set.range τ) = ⊤

theorem phi {S : Type} {σ τ : S → Matrix (Fin n) (Fin n) F} (d : Dat S σ τ) :
    ∃ φ : Matrix (Fin n) (Fin n) F →ₗ[F] Matrix (Fin n) (Fin n) F, (∀ s, φ (σ s) = τ s) ∧
      (∀ A B, φ (A * B) = φ A * φ B) ∧ φ 1 = 1 := by
  have key : ∀ (f : S →₀ F) t, (Finsupp.linearCombination F τ f * τ t).trace =
      (Finsupp.linearCombination F σ f * σ t).trace := by
    intro f t
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_mul, Matrix.trace_sum, Matrix.smul_mul,
      Matrix.trace_smul]
    refine Finset.sum_congr rfl fun s _ => ?_
    obtain ⟨u, hu1, hu2⟩ := d.mul s t
    rw [← hu1, ← hu2, d.tr]
  obtain ⟨φ, hφ⟩ := ext_lin d.sps d.spt fun f h0 t => by rw [key, h0, Matrix.zero_mul, Matrix.trace_zero]
  have hm1 : ∀ s B, φ (σ s * B) = τ s * φ B := fun s => all_of d.sps _ (by simp)
    (fun x y hx hy => by rw [Matrix.mul_add, map_add, hx, hy, map_add, Matrix.mul_add])
    (fun a x hx => by rw [Matrix.mul_smul, map_smul, hx, map_smul, Matrix.mul_smul])
    (fun t => by obtain ⟨u, hu1, hu2⟩ := d.mul s t; rw [← hu1, hφ, hφ, hu2])
  have hm : ∀ A B, φ (A * B) = φ A * φ B := fun A => all_of d.sps (fun A => ∀ B, φ (A * B) = φ A * φ B)
    (fun B => by simp) (fun x y hx hy B => by rw [Matrix.add_mul, map_add, hx, hy, map_add, Matrix.add_mul])
    (fun a x hx B => by rw [Matrix.smul_mul, map_smul, hx, map_smul, Matrix.smul_mul])
    (fun s B => by rw [hm1, hφ]) A
  obtain ⟨u, hu1, hu2⟩ := d.one
  exact ⟨φ, hφ, hm, by have := hφ u; rwa [hu1, hu2] at this⟩

end EqualTraceSpanningFamilies
end DeRhamReciprocity
end
end
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity
namespace InnerAutomorphismMatrix

variable {F : Type} [Field F] {n : ℕ}

theorem one_sum (o : Fin n) : ∑ k : Fin n, Matrix.single k o (1 : F) * Matrix.single o o 1 *
    Matrix.single o k 1 = 1 := by
  ext i j
  simp [Matrix.sum_apply, Matrix.single_apply, Matrix.one_apply, Matrix.mul_apply, ite_and]

theorem col_e (o : Fin n) (A : Matrix (Fin n) (Fin n) F) (k : Fin n) :
    A * Matrix.single k o 1 = ∑ j, A j k • Matrix.single j o (1 : F) := by
  ext i l
  simp [Matrix.sum_apply, Matrix.single_apply, Matrix.mul_apply, ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq']

theorem inner (φ : Matrix (Fin n) (Fin n) F →ₗ[F] Matrix (Fin n) (Fin n) F) (hm : ∀ A B, φ (A * B) = φ A * φ B)
    (h1 : φ 1 = 1) : ∃ X : Matrix (Fin n) (Fin n) F, X.det ≠ 0 ∧ ∀ A, X * A = φ A * X := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; exact ⟨1, by simp, fun A => by ext i; exact i.elim0⟩
  obtain ⟨o⟩ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set E : Fin n → Matrix (Fin n) (Fin n) F := fun k => Matrix.single k o 1
  have hE0 : φ (E o) ≠ 0 := by
    intro h0
    have := congrArg φ (one_sum (F := F) o)
    rw [map_sum, h1] at this
    simp only [hm, show φ (Matrix.single o o 1) = 0 from h0, Matrix.mul_zero, Matrix.zero_mul,
      Finset.sum_const_zero] at this
    have h2 := congrFun (congrFun this o) o
    simp at h2
  obtain ⟨i0, j0, hij⟩ : ∃ i j, φ (E o) i j ≠ 0 := by
    by_contra hc; exact hE0 (Matrix.ext fun i j => by_contra fun h => hc ⟨i, j, h⟩)
  set w := φ (E o) *ᵥ Pi.single j0 1
  have hw : w ≠ 0 := fun h => hij (by simpa [w, Matrix.mulVec_single_one] using congrFun h i0)
  have hww : φ (E o) *ᵥ w = w := by
    rw [Matrix.mulVec_mulVec, ← hm]; congr 2; simp [E]
  set X : Matrix (Fin n) (Fin n) F := Matrix.of fun i k => (φ (E k) *ᵥ w) i
  have hX : ∀ A, X * A = φ A * X := by
    intro A; ext i k
    have e1 : (φ A * X) i k = (φ (A * E k) *ᵥ w) i := by
      rw [hm, ← Matrix.mulVec_mulVec]; simp [X, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [e1, col_e o, map_sum]
    simp only [map_smul, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_mul, X, Matrix.mul_apply, Matrix.of_apply, E]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
  refine ⟨X, fun hd => ?_, hX⟩
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hd
  apply hv0; funext j
  have h3 : X *ᵥ (Matrix.single o j 1 *ᵥ v) = 0 := by
    rw [Matrix.mulVec_mulVec, hX, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
  have h4 : Matrix.single o j (1 : F) *ᵥ v = Pi.single o (v j) := by
    funext i
    by_cases h : i = o
    · subst h; simp [Matrix.mulVec, dotProduct, Matrix.single_apply]
    · simp [Matrix.mulVec, dotProduct, Matrix.single_apply, h, Ne.symm h]
  have h5 : X *ᵥ Pi.single o (v j) = v j • w := by
    funext i
    rw [Matrix.mulVec_single]
    change (φ (E o) *ᵥ w) i * v j = (v j • w) i
    rw [hww, Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [h4, h5, smul_eq_zero] at h3
  exact h3.resolve_right hw

end InnerAutomorphismMatrix
end DeRhamReciprocity
end
end
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity
namespace PairingSign
open TracePairingLinearExtension

variable {F : Type} [Field F] {n : ℕ}

theorem sign {S : Type} {σ τ : S → Matrix (Fin n) (Fin n) F} (hs : Submodule.span F (Set.range σ) = ⊤)
    {X : Matrix (Fin n) (Fin n) F} (hd : X.det ≠ 0) (hX : ∀ s, X * σ s = τ s * X)
    (hXt : ∀ s, Xᵀ * σ s = τ s * Xᵀ) : Xᵀ = X ∨ Xᵀ = -X := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; left; ext i; exact i.elim0
  have hu : IsUnit X.det := isUnit_iff_ne_zero.2 hd
  have hl : X⁻¹ * X = 1 := Matrix.nonsing_inv_mul X hu
  have hr : X * X⁻¹ = 1 := Matrix.mul_nonsing_inv X hu
  have hc : ∀ s, X⁻¹ * τ s = σ s * X⁻¹ := fun s => by
    calc X⁻¹ * τ s = X⁻¹ * (τ s * X) * X⁻¹ := by simp only [Matrix.mul_assoc, hr, Matrix.mul_one]
      _ = σ s * X⁻¹ := by rw [← hX, ← Matrix.mul_assoc, hl, Matrix.one_mul]
  obtain ⟨a, ha⟩ := scal hs (Z := X⁻¹ * Xᵀ) fun s => by
    rw [Matrix.mul_assoc, hXt, ← Matrix.mul_assoc, hc, Matrix.mul_assoc]
  have h1 : Xᵀ = a • X := by
    calc Xᵀ = X * (X⁻¹ * Xᵀ) := by rw [← Matrix.mul_assoc, hr, Matrix.one_mul]
      _ = a • X := by rw [ha]; ext i j; simp [Matrix.scalar_apply, Matrix.mul_diagonal, mul_comm]
  have h2 : (a * a - 1) • X = 0 := by
    have : X = a • Xᵀ := by
      have := congrArg Matrix.transpose h1
      rwa [Matrix.transpose_transpose, Matrix.transpose_smul] at this
    rw [sub_smul, one_smul, mul_smul, ← h1, ← this, sub_self]
  have hX0 : X ≠ 0 := fun h => hd (by rw [h]; haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩; exact Matrix.det_zero)
  have h3 : a * a = 1 := by
    rcases smul_eq_zero.1 h2 with h | h
    · exact sub_eq_zero.1 h
    · exact absurd h hX0
  rcases mul_self_eq_one_iff.1 h3 with h | h
  · left; rw [h1, h, one_smul]
  · right; rw [h1, h, neg_one_smul]

end PairingSign
end DeRhamReciprocity
end
end
section

namespace DeRhamReciprocity
namespace LeftRightMultiplicationTrace
variable {F : Type} [Field F] {n : ℕ}

theorem repr_std (A : Matrix (Fin n) (Fin n) F) (i j : Fin n) :
    (Matrix.stdBasis F (Fin n) (Fin n)).repr A (i, j) = A i j := by
  simp [Matrix.stdBasis]

theorem trace_lr (A B : Matrix (Fin n) (Fin n) F) :
    LinearMap.trace F _ (LinearMap.mulLeft F A ∘ₗ LinearMap.mulRight F B) = A.trace * B.trace := by
  rw [LinearMap.trace_eq_matrix_trace F (Matrix.stdBasis F (Fin n) (Fin n))]
  simp only [Matrix.trace, LinearMap.toMatrix_apply, Matrix.diag, repr_std]
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [Matrix.stdBasis_eq_single, repr_std, Matrix.mul_apply, Matrix.single_apply, ite_and]

end LeftRightMultiplicationTrace
end DeRhamReciprocity
end
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity
namespace TracelessProjection₂
open LeftRightMultiplicationTrace

variable {F : Type} [Field F] [CharZero F] {n : ℕ}

def T0 (F : Type) [Field F] (n : ℕ) : Submodule F (Matrix (Fin n) (Fin n) F) :=
  LinearMap.ker (Matrix.traceLinearMap (Fin n) F F)

theorem mem_T0 {X : Matrix (Fin n) (Fin n) F} : X ∈ T0 F n ↔ X.trace = 0 := by
  simp [T0]

def cj (g : GL (Fin n) F) : Module.End F (Matrix (Fin n) (Fin n) F) :=
  LinearMap.mulLeft F g.val ∘ₗ LinearMap.mulRight F g⁻¹.val

theorem matrixConj_apply (g : GL (Fin n) F) (X : Matrix (Fin n) (Fin n) F) : cj g X = g.val * X * g⁻¹.val := by
  simp [cj, Matrix.mul_assoc]

theorem trace_matrixConj_apply (g : GL (Fin n) F) (X : Matrix (Fin n) (Fin n) F) : (cj g X).trace = X.trace := by
  rw [matrixConj_apply, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    Matrix.one_mul]

theorem trace_matrixConj_eq_mul (g : GL (Fin n) F) : LinearMap.trace F _ (cj g) = g.val.trace * g⁻¹.val.trace := trace_lr _ _

def cjV (g : GL (Fin n) F) : Module.End F (T0 F n) :=
  (cj g).restrict fun X hX => by rw [mem_T0] at hX ⊢; rw [trace_matrixConj_apply, hX]

theorem traceZeroConj_apply (g : GL (Fin n) F) (X : T0 F n) : (cjV g X : Matrix (Fin n) (Fin n) F) = cj g X := rfl

theorem traceZeroConj_one : cjV (1 : GL (Fin n) F) = LinearMap.id := by
  ext X : 1; apply Subtype.ext; simp [traceZeroConj_apply, matrixConj_apply]

theorem traceZeroConj_mul (g h : GL (Fin n) F) : cjV (g * h) = cjV g ∘ₗ cjV h := by
  ext X : 1; apply Subtype.ext
  simp only [traceZeroConj_apply, matrixConj_apply, LinearMap.comp_apply, mul_inv_rev, Units.val_mul, Matrix.mul_assoc]

variable (F) in
theorem fr (hn : 0 < n) : Module.finrank F (T0 F n) = n * n - 1 := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (Matrix.traceLinearMap (Fin n) F F)
  have h2 : LinearMap.range (Matrix.traceLinearMap (Fin n) F F) = ⊤ := by
    refine LinearMap.range_eq_top.2 fun c => ⟨Matrix.single ⟨0, hn⟩ ⟨0, hn⟩ c, ?_⟩
    simp [Matrix.trace_single_eq_same]
  rw [h2, finrank_top, Module.finrank_self, Module.finrank_matrix, Fintype.card_fin, Module.finrank_self] at h1
  rw [mul_one] at h1
  exact Nat.eq_sub_of_add_eq' h1

def pr (n : ℕ) : Matrix (Fin n) (Fin n) F →ₗ[F] T0 F n :=
  LinearMap.codRestrict (T0 F n)
    (LinearMap.id - (n : F)⁻¹ • LinearMap.smulRight (Matrix.traceLinearMap (Fin n) F F) 1) fun X => by
      rw [mem_T0]
      by_cases hn : n = 0
      · subst hn; simp [Matrix.trace]
      have : (n : F) ≠ 0 := Nat.cast_ne_zero.2 hn
      simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply, LinearMap.smulRight_apply,
        Matrix.traceLinearMap_apply, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
      rw [mul_comm X.trace, ← mul_assoc, inv_mul_cancel₀ this, one_mul, sub_self]

theorem traceZeroProj_apply (X : Matrix (Fin n) (Fin n) F) :
    (pr n X : Matrix (Fin n) (Fin n) F) = X - ((n : F)⁻¹ * X.trace) • 1 := by
  simp [pr, smul_smul]

theorem traceZeroProj_of_trace_eq_zero {X : Matrix (Fin n) (Fin n) F} (h : X.trace = 0) : (pr n X : Matrix (Fin n) (Fin n) F) = X := by
  rw [traceZeroProj_apply, h]; simp

end TracelessProjection₂
end DeRhamReciprocity
end
end
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity
namespace AdjointMatrixExistence

def AdMat : Prop := ∀ (F : Type) [Field F] [CharZero F] (n : ℕ), 0 < n →
  ∃ (ad : GL (Fin n) F →* Matrix (Fin (n * n - 1)) (Fin (n * n - 1)) F)
    (ψ : Matrix (Fin n) (Fin n) F →ₗ[F] (Fin (n * n - 1) → F)),
    (∀ X, X.trace = 0 → ψ X = 0 → X = 0) ∧ (∀ v, ∃ X, X.trace = 0 ∧ ψ X = v) ∧
    (∀ g : GL (Fin n) F, ∀ X, X.trace = 0 → ψ (g.val * X * g⁻¹.val) = ad g *ᵥ ψ X) ∧
    ∀ g : GL (Fin n) F, (ad g).trace = g.val.trace * g⁻¹.val.trace - 1

end AdjointMatrixExistence
end DeRhamReciprocity
end
end
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity
namespace TracelessIndexing
open LeftRightMultiplicationTrace TracelessProjection₂

variable {F : Type} [Field F] [CharZero F] {n : ℕ}

theorem trV (v : T0 F n) (a : F) : ((v : Matrix (Fin n) (Fin n) F) + a • 1).trace = a * n := by
  rw [Matrix.trace_add, mem_T0.1 v.2, Matrix.trace_smul, Matrix.trace_one]; simp

def jE (hn : 0 < n) : (T0 F n × F) ≃ₗ[F] Matrix (Fin n) (Fin n) F :=
  LinearEquiv.ofLinear ((T0 F n).subtype.coprod (LinearMap.toSpanSingleton F _ 1))
    ((pr n).prod ((n : F)⁻¹ • Matrix.traceLinearMap (Fin n) F F))
    (by ext X : 1; simp [traceZeroProj_apply])
    (by
      have h0 : (n : F) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
      refine LinearMap.ext fun x => ?_
      obtain ⟨v, a⟩ := x
      have e1 : (n : F)⁻¹ * (a * n) = a := by rw [mul_comm a, ← mul_assoc, inv_mul_cancel₀ h0, one_mul]
      refine Prod.ext (Subtype.ext ?_) ?_
      · show ((pr n ((v : Matrix (Fin n) (Fin n) F) + a • 1)) : Matrix (Fin n) (Fin n) F) = v
        rw [traceZeroProj_apply, trV, e1, add_sub_cancel_right]
      · show (n : F)⁻¹ • ((v : Matrix (Fin n) (Fin n) F) + a • 1).trace = a
        rw [trV, smul_eq_mul, e1])

theorem tV (hn : 0 < n) (g : GL (Fin n) F) :
    LinearMap.trace F _ (cjV g) = g.val.trace * g⁻¹.val.trace - 1 := by
  have key : ∀ y, cj g (jE hn y) = jE hn (LinearMap.prodMap (cjV g) LinearMap.id y) := by
    rintro ⟨v, a⟩
    simp only [jE, LinearEquiv.ofLinear_apply, LinearMap.coprod_apply, Submodule.coe_subtype,
      LinearMap.toSpanSingleton_apply, LinearMap.prodMap_apply, LinearMap.id_apply, traceZeroConj_apply, map_add,
      map_smul]
    rw [matrixConj_apply g 1, Matrix.mul_one, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hc : (jE hn).conj (LinearMap.prodMap (cjV g) LinearMap.id) = cj g := by
    ext X : 1
    rw [LinearEquiv.conj_apply_apply, ← key, LinearEquiv.apply_symm_apply]
  have h := trace_matrixConj_eq_mul g
  rw [← hc, LinearMap.trace_conj', LinearMap.trace_prodMap', LinearMap.trace_id, Module.finrank_self] at h
  rw [← h]; push_cast; ring

end TracelessIndexing
end DeRhamReciprocity
end
end
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity
namespace AdjointMatrixConstruction
open LeftRightMultiplicationTrace TracelessProjection₂ TracelessIndexing

variable {F : Type} [Field F] [CharZero F] {n : ℕ}

def eV (hn : 0 < n) : T0 F n ≃ₗ[F] (Fin (n * n - 1) → F) :=
  LinearEquiv.ofFinrankEq _ _ (by rw [fr F hn, Module.finrank_fin_fun])

def adM (hn : 0 < n) : GL (Fin n) F →* Matrix (Fin (n * n - 1)) (Fin (n * n - 1)) F where
  toFun g := LinearMap.toMatrix' ((eV hn).conj (cjV g))
  map_one' := by rw [traceZeroConj_one, LinearEquiv.conj_id, LinearMap.toMatrix'_id]
  map_mul' g h := by rw [traceZeroConj_mul, LinearEquiv.conj_comp, LinearMap.toMatrix'_comp]

theorem adMat : AdjointMatrixExistence.AdMat := by
  intro F _ _ n hn
  refine ⟨adM hn, (eV hn).toLinearMap ∘ₗ pr n, ?_, ?_, ?_, ?_⟩
  · intro X hX h0
    have h1 : pr n X = 0 := (eV hn).injective (by simpa using h0)
    have := congrArg Subtype.val h1
    rwa [traceZeroProj_of_trace_eq_zero hX] at this
  · intro v
    refine ⟨((eV hn).symm v : Matrix (Fin n) (Fin n) F), mem_T0.1 ((eV hn).symm v).2, ?_⟩
    have : pr n ((eV hn).symm v : Matrix (Fin n) (Fin n) F) = (eV hn).symm v :=
      Subtype.ext (traceZeroProj_of_trace_eq_zero (mem_T0.1 ((eV hn).symm v).2))
    simp [this]
  · intro g X hX
    have hX' : (g.val * X * g⁻¹.val).trace = 0 := by rw [← matrixConj_apply, trace_matrixConj_apply, hX]
    show eV hn (pr n (g.val * X * g⁻¹.val)) = LinearMap.toMatrix' ((eV hn).conj (cjV g)) *ᵥ eV hn (pr n X)
    rw [LinearMap.toMatrix'_mulVec, LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
    congr 1
    apply Subtype.ext
    rw [traceZeroConj_apply, traceZeroProj_of_trace_eq_zero hX', traceZeroProj_of_trace_eq_zero hX, matrixConj_apply]
  · intro g
    show (LinearMap.toMatrix' ((eV hn).conj (cjV g))).trace = _
    rw [← LinearMap.toMatrix_eq_toMatrix', ← LinearMap.trace_eq_matrix_trace, LinearMap.trace_conj', tV hn]

end AdjointMatrixConstruction
end DeRhamReciprocity

end
end

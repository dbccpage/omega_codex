import Mathlib

noncomputable section
namespace Weights.Rep
open Module Polynomial

variable {k G V U : Type} [Field k] [Group G] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [AddCommGroup U] [Module k U] [FiniteDimensional k U]

def eigs (f : End k V) : Multiset k := f.charpoly.roots

def extPow (ρ : Representation k G V) (n : ℕ) : Representation k G (⋀[k]^n V) where
  toFun g := exteriorPower.map n (ρ g)
  map_one' := by rw [map_one]; exact exteriorPower.map_id
  map_mul' g h := by rw [map_mul]; exact exteriorPower.map_comp _ _

def twist (ρ : Representation k G V) (φ : G →* k) : Representation k G V where
  toFun g := φ g • ρ g
  map_one' := by simp
  map_mul' g h := by simp [smul_smul, mul_comm]

omit [FiniteDimensional k V] in
theorem toMatrix_extPow {d : ℕ} (b : Basis (Fin d) k V) (ρ : Representation k G V) (n : ℕ) (g : G) (s t) :
    LinearMap.toMatrix (b.exteriorPower n) (b.exteriorPower n) (extPow ρ n g) s t =
      ((LinearMap.toMatrix b b (ρ g)).submatrix (Set.powersetCard.ofFinEmbEquiv.symm s)
        (Set.powersetCard.ofFinEmbEquiv.symm t)).det := by
  rw [LinearMap.toMatrix_apply, exteriorPower.basis_repr_apply, exteriorPower.basis_apply, exteriorPower.ιMulti_family,
    show extPow ρ n g = exteriorPower.map n (ρ g) from rfl, exteriorPower.map_apply_ιMulti,
    exteriorPower.ιMultiDual_apply_ιMulti, ← Matrix.det_transpose]
  congr 1
  ext i j
  simp [LinearMap.toMatrix_apply]

theorem coeff_extPow_mem {ρ : Representation k G V} {A : Subalgebra k (G → k)}
    (h : ∀ (l : Dual k V) v, (fun g => l (ρ g v)) ∈ A) (n : ℕ) (l : Dual k (⋀[k]^n V)) (v) :
    (fun g => l (extPow ρ n g v)) ∈ A := by
  let b := finBasis k V
  let B := b.exteriorPower n
  have m (s t) : (fun g => LinearMap.toMatrix B B (extPow ρ n g) s t) ∈ A := by
    simp only [B, toMatrix_extPow]
    simp only [Matrix.det_apply', Matrix.submatrix_apply, LinearMap.toMatrix_apply]
    rw [← Finset.sum_fn]
    refine sum_mem fun π _ => A.smul_mem (x := fun _ => _) ?_ (_ : k)
    rw [← Finset.prod_fn]
    exact prod_mem fun i _ => h (b.coord _) _
  convert sum_mem fun s (_ : s ∈ Finset.univ) => sum_mem fun t (_ : t ∈ Finset.univ) =>
    A.smul_mem (m s t) (B.repr v t * l (B s)) using 1
  ext g
  rw [← B.sum_repr (extPow ρ n g v), map_sum, ← LinearMap.toMatrix_mulVec_repr B B]
  simp only [map_smul, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

variable [IsAlgClosed k]

theorem card_eigs (f : End k V) : (eigs f).card = finrank k V := by
  rw [eigs, ← (IsAlgClosed.splits _).natDegree_eq_card_roots, LinearMap.charpoly_natDegree]

theorem charpoly_eq_prod (f : End k V) : f.charpoly = ((eigs f).map fun a => X - C a).prod :=
  (IsAlgClosed.splits _).eq_prod_roots_of_monic f.charpoly_monic

theorem det_sub (f : End k V) (x : k) : (algebraMap k _ x - f).det = ((eigs f).map (x - ·)).prod := by
  rw [← LinearMap.eval_charpoly, charpoly_eq_prod]
  simp [eval_multiset_prod]

theorem eigs_of_det {f : End k V} {s : Multiset k} (h : ∀ x, (algebraMap k _ x - f).det = (s.map (x - ·)).prod) :
    eigs f = s := by
  rw [← roots_multiset_prod_X_sub_C s, eigs]
  congr 1
  exact Polynomial.funext fun x => by rw [LinearMap.eval_charpoly, h]; simp [eval_multiset_prod]

theorem det_aeval (f : End k V) (p : k[X]) : (aeval f p).det = ((eigs f).map p.eval).prod := by
  have c (a : k) : (algebraMap k (End k V) a).det = a ^ finrank k V := by
    rw [Algebra.algebraMap_eq_smul_one, LinearMap.det_smul, map_one, mul_one]
  rw [(IsAlgClosed.splits p).eq_prod_roots]
  generalize p.leadingCoeff = a
  induction p.roots using Multiset.induction_on generalizing a with
  | empty => simp [c, card_eigs]
  | cons x s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons,
      show ∀ q : k[X], C a * ((X - C x) * q) = (C x - X) * (C (-a) * q) from fun q => by rw [C_neg]; ring,
      map_mul, map_mul, ih, map_sub, aeval_C, aeval_X, det_sub, ← Multiset.prod_map_mul]
    simp only [eval_mul, eval_sub, eval_C, eval_X]

theorem eigs_aeval (f : End k V) (p : k[X]) : eigs (aeval f p) = (eigs f).map p.eval :=
  eigs_of_det fun x => by simpa using det_aeval f (C x - p)

theorem det_eq_prod (f : End k V) : f.det = (eigs f).prod := by simpa using det_aeval f X

theorem ne_zero_of_mem_eigs {ρ : Representation k G V} {g : G} {a : k} (h : a ∈ eigs (ρ g)) : a ≠ 0 := by
  rintro rfl
  exact ((Group.isUnit g).map (LinearMap.det.comp ρ)).ne_zero ((det_eq_prod _).trans (Multiset.prod_eq_zero h))

theorem eigs_inv (ρ : Representation k G V) (g : G) : eigs (ρ g⁻¹) = (eigs (ρ g)).map (·⁻¹) :=
  eigs_of_det fun x => by
    refine mul_right_cancel₀ (b := (ρ g).det) ((Group.isUnit g).map (LinearMap.det.comp ρ)).ne_zero ?_
    have := det_aeval (ρ g) (C x * X - 1)
    simp only [map_sub, map_mul, aeval_C, aeval_X, map_one] at this
    rw [← map_mul, sub_mul, ← map_mul ρ, inv_mul_cancel, map_one, this, det_eq_prod, Multiset.map_map]
    conv_rhs => arg 2; rw [← Multiset.map_id (eigs (ρ g))]
    rw [← Multiset.prod_map_mul]
    exact congrArg _ (Multiset.map_congr rfl fun a h => by simp [sub_mul, ne_zero_of_mem_eigs h])

theorem eigs_pow (f : End k V) (j : ℕ) : eigs (f ^ j) = (eigs f).map (· ^ j) := by
  simpa using eigs_aeval f (X ^ j)

theorem trace_eq_sum (f : End k V) : LinearMap.trace k V f = (eigs f).sum :=
  End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits _)

theorem eigs_zpow (ρ : Representation k G V) (g : G) (j : ℤ) : eigs (ρ (g ^ j)) = (eigs (ρ g)).map (· ^ j) := by
  cases j with
  | ofNat j => simpa using eigs_pow (ρ g) j
  | negSucc j => simp only [zpow_negSucc, eigs_inv, map_pow, eigs_pow, Multiset.map_map, Function.comp_def]

theorem character_pow (ρ : Representation k G V) (g : G) (j : ℕ) :
    ρ.character (g ^ j) = ((eigs (ρ g)).map (· ^ j)).sum := by
  rw [Representation.character, trace_eq_sum, map_pow, eigs_pow]

theorem character_zpow (ρ : Representation k G V) (g : G) (j : ℤ) :
    ρ.character (g ^ j) = ((eigs (ρ g)).map (· ^ j)).sum := by
  rw [Representation.character, trace_eq_sum, eigs_zpow]

theorem eigs_smul (c : k) (f : End k V) : eigs (c • f) = (eigs f).map (c * ·) := by
  have := eigs_aeval f (c • X)
  rw [map_smul, aeval_X] at this
  simp [this]

theorem coeff_charpoly (f : End k V) {n : ℕ} (h : n ≤ finrank k V) :
    f.charpoly.coeff (finrank k V - n) = (-1) ^ n * (eigs f).esymm n := by
  rw [charpoly_eq_prod, Multiset.prod_X_sub_C_coeff _ (by rw [card_eigs]; omega), card_eigs, Nat.sub_sub_self h]

theorem character_extPow (ρ : Representation k G V) (n : ℕ) (g : G) :
    (extPow ρ n).character g = (eigs (ρ g)).esymm n := by
  classical
  let b := finBasis k V
  have t : (extPow ρ n).character g = ∑ s ∈ Finset.univ.powersetCard n,
      ((LinearMap.toMatrix b b (ρ g)).submatrix (Subtype.val : s → _) (Subtype.val : s → _)).det := by
    rw [Representation.character, LinearMap.trace_eq_matrix_trace k (b.exteriorPower n), Matrix.trace,
      Finset.sum_subtype (p := (· ∈ Set.powersetCard _ n)) (F := inferInstance) (Finset.powersetCard n _) (by simp)]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Matrix.diag, toMatrix_extPow, ← Matrix.det_submatrix_equiv_self (s.1.orderIsoOfFin s.2).toEquiv]
    rfl
  by_cases! h : finrank k V < n
  · rw [t, Finset.powersetCard_eq_empty.2 (by simpa), Multiset.esymm, Multiset.powersetCard_eq_empty _ (by rwa [card_eigs])]
    simp
  have := Matrix.charpoly_coeff_eq_sum_minors (LinearMap.toMatrix b b (ρ g)) n (by simpa)
  rw [← t, LinearMap.charpoly_toMatrix, Fintype.card_fin, coeff_charpoly _ h] at this
  exact (mul_left_cancel₀ (by simp) this).symm

theorem character_extPow_eq_coeff (ρ : Representation k G V) {n : ℕ} (h : n ≤ finrank k V) (g : G) :
    (extPow ρ n).character g = (-1) ^ n * (ρ g).charpoly.coeff (finrank k V - n) := by
  rw [coeff_charpoly _ h, character_extPow, ← mul_assoc, ← mul_pow]
  simp

variable [CharZero k]

omit [IsAlgClosed k] in
theorem multiset_eq_of_sum_pow {s t : Multiset k} (h : ∀ j : ℕ, (s.map (· ^ j)).sum = (t.map (· ^ j)).sum) : s = t := by
  classical
  have e (p : k[X]) : (s.map p.eval).sum = (t.map p.eval).sum := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp [Multiset.sum_map_add, hp, hq]
    | monomial n a => simp [Multiset.sum_map_mul_left, h]
  ext a
  let p := Lagrange.interpolate (s + t).toFinset id fun x : k => if x = a then 1 else 0
  have c (u : Multiset k) (hu : u ⊆ s + t) : (u.map p.eval).sum = u.count a := by
    have (x) (hx : x ∈ u) : p.eval x = if x = a then 1 else 0 :=
      Lagrange.eval_interpolate_at_node (v := id) (i := x) (fun x : k => if x = a then 1 else 0) (Set.injOn_id _)
        (Multiset.mem_toFinset.2 (hu hx))
    rw [Multiset.map_congr (g := fun x : k => if x = a then (1 : k) else 0) rfl this,
      Multiset.sum_map_eq_nsmul_single a fun x h _ => ite_eq_right h]
    simp
  have := e p
  rwa [c s Multiset.subset_add_left, c t Multiset.subset_add_right, Nat.cast_inj] at this

theorem eigs_eq {ρ : Representation k G V} {g : G} {s : Multiset k}
    (h : ∀ j : ℕ, ρ.character (g ^ j) = (s.map (· ^ j)).sum) : eigs (ρ g) = s :=
  multiset_eq_of_sum_pow fun j => by rw [← h, character_pow]

theorem charpoly_congr {ρ : Representation k G V} {τ : Representation k G U}
    (h : ∀ g, τ.character g = ρ.character g) (g : G) : (τ g).charpoly = (ρ g).charpoly := by
  rw [charpoly_eq_prod, charpoly_eq_prod, eigs_eq (s := eigs (ρ g)) fun j => by rw [h, character_pow]]

theorem eigs_tprod (ρ : Representation k G V) (τ : Representation k G U) (g : G) :
    eigs (ρ.tprod τ g) = (eigs (ρ g) ×ˢ eigs (τ g)).map fun a => a.1 * a.2 :=
  eigs_eq fun j => by
    rw [Representation.char_tensor, Pi.mul_apply, character_pow, character_pow]
    induction eigs (ρ g) using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp [add_mul, ih, mul_pow, Multiset.sum_map_mul_left]

theorem eigs_dual (ρ : Representation k G V) (g : G) : eigs (ρ.dual g) = (eigs (ρ g)).map (·⁻¹) :=
  eigs_eq fun j => by rw [Representation.char_dual, ← inv_pow, character_pow, eigs_inv]

theorem eigs_extPow (ρ : Representation k G V) (n : ℕ) (g : G) :
    eigs (extPow ρ n g) = ((eigs (ρ g)).powersetCard n).map Multiset.prod :=
  eigs_eq fun j => by
    rw [character_extPow, map_pow, eigs_pow, Multiset.esymm, Multiset.powersetCard_map]
    simp [Multiset.prod_map_pow]

end Weights.Rep

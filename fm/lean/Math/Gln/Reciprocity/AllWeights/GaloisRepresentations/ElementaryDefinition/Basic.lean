import Gln.Reciprocity.AllWeights.GaloisRepresentations.ElementaryDefinition.Defs
import Gln.AutomorphicForms.GeneralLinear.BridgeTransfers.ComplexNumbers

noncomputable section
open NumberField IsDedekindDomain Polynomial Matrix Filter Topology
namespace ReciprocityAllWeights.RankinSelbergTransfers
open GeneralLinearForms.RamanujanBridge GeneralLinearForms.AdelicTransferComparison

section
variable {R S : Type} [CommRing R] [CommRing S]

def poly : List R → R[X] := List.rec 1 fun c _ y => C c + X * y

theorem poly_monic (l : List R) : (poly l).Monic := by
  induction l with
  | nil => exact monic_one
  | cons c l h =>
    nontriviality R
    refine ((monic_X.mul h).add_of_right (degree_C_le.trans_lt ?_))
    rw [h.degree_mul, degree_X, degree_eq_natDegree h.ne_zero]
    exact_mod_cast Nat.add_pos_left one_pos _

theorem eval₂_poly (f : R →+* S) (x : S) (l : List R) : (poly l).eval₂ f x = monic x (l.map f) := by
  induction l with
  | nil => exact eval₂_one ..
  | cons c l h =>
    show (C c + X * poly l).eval₂ f x = f c + x * monic x (l.map f)
    rw [eval₂_add, eval₂_C, eval₂_mul, eval₂_X, h]

theorem exists_poly {p : R[X]} (h : p.Monic) : ∃ l, poly l = p ∧ ∀ c ∈ l, ∃ n, c = p.coeff n := by
  induction hn : p.natDegree generalizing p with
  | zero => exact ⟨[], (h.natDegree_eq_zero.1 hn).symm, by simp⟩
  | succ n ih =>
    have d : p.divX.natDegree = n := by rw [natDegree_divX_eq_natDegree_tsub_one, hn]; rfl
    obtain ⟨l, e, k⟩ := ih (p := p.divX) (by rw [Monic, leadingCoeff, d, coeff_divX, ← hn]; exact h) d
    refine ⟨p.coeff 0 :: l, ?_, List.forall_mem_cons.2 ⟨⟨0, rfl⟩, fun c m => (k c m).elim fun i hi => ⟨i + 1, hi.trans coeff_divX⟩⟩⟩
    show C _ + X * poly l = p
    rw [e, add_comm, X_mul_divX_add]

theorem exists_map (f : R → S) {l : List S} (h : ∀ c, List.Mem c l → ∃ a, c = f a) : ∃ l' : List R, l = l'.map f := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons c l ih =>
    obtain ⟨a, rfl⟩ := h c (.head _)
    obtain ⟨l', rfl⟩ := ih fun c m => h c (.tail _ m)
    exact ⟨a :: l', rfl⟩

theorem integral_iff (f : R →+* S) (x : S) : Integral (fun c => ∃ a, c = f a) x ↔ f.IsIntegralElem x := by
  constructor
  · rintro ⟨l, h, e⟩
    obtain ⟨l, rfl⟩ := exists_map f h
    exact ⟨poly l, poly_monic l, (eval₂_poly f x l).trans e⟩
  · rintro ⟨p, m, e⟩
    obtain ⟨l, rfl, -⟩ := exists_poly m
    exact ⟨l.map f, fun c h => (List.mem_map.1 h).imp fun _ k => k.2.symm, (eval₂_poly f x l).symm.trans e⟩

theorem whole_eq : (Whole : S → Prop) = fun c => ∃ a, c = algebraMap ℤ S a := by
  funext c; simp [Whole]

theorem integral_whole (x : S) : Integral Whole x ↔ IsIntegral ℤ x := whole_eq (S := S) ▸ integral_iff _ x

theorem Integral.mono {A B : S → Prop} {x : S} (h : Integral A x) (le : ∀ c, A c → B c) : Integral B x :=
  h.imp fun _ k => ⟨fun c m => le c (k.1 c m), k.2⟩

theorem skip_eq {n : ℕ} (j : Fin (n + 1)) (i : Fin n) : skip j i = j.succAbove i := rfl

theorem det_eq (n : ℕ) (g : Matrix (Fin n) (Fin n) R) : det n g = g.det := by
  induction n with
  | zero => exact det_fin_zero.symm
  | succ n ih =>
    rw [Matrix.det_succ_row_zero]
    refine (sum_ofFn _).trans (Finset.sum_congr rfl fun j _ => ?_)
    rw [pow_eq, ← ih]
    rfl

theorem det_charpoly {n : ℕ} (g : Matrix (Fin n) (Fin n) R) (x : R) : det n (fun a b => diagonalMatrix (fun _ => x) a b + -g a b) = g.charpoly.eval x := by
  rw [Matrix.eval_charpoly, ← det_eq]
  congr 1
  ext a b
  exact (sub_eq_add_neg _ _).symm

theorem isRing (K : Type) [Field K] [CharZero K] : IsRing K :=
  ⟨add_assoc, zero_add, neg_add_cancel, mul_assoc, mul_comm, one_mul, mul_add, fun m => ⟨_, by rw [nat_eq]; exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 m.succ_ne_zero)⟩⟩
end

theorem norm_eq_one_iff (u : ℂ) : (¬ GeneralLinearForms.RamanujanBridge.Small u ∧ ∀ v, u * v = 1 → ¬ GeneralLinearForms.RamanujanBridge.Small v) ↔ ‖u‖ = 1 := by
  simp only [GeneralLinearForms.RamanujanBridge.small_iff, tendsto_pow_atTop_nhds_zero_iff_norm_lt_one, not_lt]
  constructor
  · rintro ⟨a, b⟩
    have ne : u ≠ 0 := norm_pos_iff.1 (one_pos.trans_le a)
    have := b _ (mul_inv_cancel₀ ne)
    rw [norm_inv, one_le_inv₀ (one_pos.trans_le a)] at this
    exact this.antisymm a
  · refine fun h => ⟨h.ge, fun v e => ?_⟩
    have := congrArg norm e
    rw [norm_mul, h, one_mul, norm_one] at this
    exact this.ge

end ReciprocityAllWeights.RankinSelbergTransfers

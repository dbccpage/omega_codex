import Gln.GaussianModel.SteinbergForms.Sheets.Lines.PolynomialSlice

noncomputable section
namespace SteinbergForms.Sheets.Lines
open Polynomial Finset Matrix
open scoped Kronecker

variable {R : Type} [CommRing R] {x : ℕ → R} {d n s : ℕ} {a b : ℕ × ℕ} {f : R[X][X]}

variable (R d) in
def torsion : Ideal R[X][X] := .span {C (X ^ d - 1)} ⊔ .span {X ^ d - 1}

theorem inner_mem : C (X ^ d - 1) ∈ torsion R d := Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
theorem outer_mem : X ^ d - 1 ∈ torsion R d := Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)

theorem shear_mem {w : R[X]} (h : X ^ d - 1 ∣ w ^ d - 1) (m : f ∈ torsion R d ^ n) : shear w f ∈ torsion R d ^ n := by
  refine Ideal.le_comap_pow (shear w) n (Ideal.pow_right_mono (sup_le ?_ ?_) n m) <;> rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, shear_apply]
  · rw [C_comp]; exact inner_mem
  · convert add_mem (Ideal.mul_mem_left _ (C w ^ d) outer_mem) (Ideal.mem_of_dvd _ (_root_.map_dvd C h) inner_mem) using 1; simp; ring

theorem homogeneous_mem {E : Type} [CommRing E] [Algebra R E] [Nontrivial R] {m : Ideal E} {A B B' : E} {c : R} {δ : ℕ} {g : R[X]} (ha : A ∈ m) (hb : B ∈ m)
    (hb' : B' ∈ m) (t : B' - c • A - B ∈ m ^ 2) (h : (X - C c) ^ (s + δ) ∣ g) (l : g.natDegree ≤ n) :
    ∑ b ∈ range (n + 1), g.coeff b • (B' ^ b * A ^ (n - b)) ∈ Ideal.span {B ^ s} ⊔ m ^ (n + δ) := by
  let H : R[X] →ₗ[R] E := lsum fun b => LinearMap.toSpanSingleton R E (B' ^ b * A ^ (n - b))
  have k (e) : ∀ i k, i + e + k = n → H ((X - C c) ^ e * X ^ i) = (B' - c • A) ^ e * (B' ^ i * A ^ k) := by
    induction e with
    | zero => rintro i k rfl; simp [H, X_pow_eq_monomial]
    | succ e h =>
      intro i k _
      rw [show (X - C c) ^ (e + 1) * X ^ i = (X - C c) ^ e * X ^ (i + 1) - c • ((X - C c) ^ e * X ^ i) by rw [← C_mul']; ring, map_sub, map_smul,
        h _ k (by omega), h _ (k + 1) (by omega)]
      simp only [Algebra.smul_def]; ring
  suffices H g ∈ Ideal.span {B ^ s} ⊔ m ^ (n + δ) by rwa [lsum_apply, sum_over_range' _ (by simp) _ (Nat.lt_succ_of_le l)] at this
  obtain ⟨q, rfl⟩ := h
  rw [q.as_sum_support_C_mul_X_pow, Finset.mul_sum, map_sum]
  refine sum_mem fun i z => ?_
  rw [((monic_X_sub_C c).pow _).natDegree_mul' (by rintro rfl; simp at z), (monic_X_sub_C c).natDegree_pow, natDegree_X_sub_C] at l
  have := le_natDegree_of_mem_supp _ z
  rw [C_mul', mul_smul_comm, map_smul, k _ i (n - i - (s + δ)) (by omega), ← add_sub_cancel B (B' - c • A), add_pow, Finset.sum_mul]
  refine Submodule.smul_of_tower_mem _ _ (sum_mem fun j _ => ?_)
  obtain l | l := le_or_gt s j
  · exact Ideal.mem_sup_left (Ideal.mem_span_singleton.2 ((((pow_dvd_pow B l).mul_right _).mul_right _).mul_right _))
  have := Ideal.mul_mem_mul (Ideal.mul_mem_right ((s + δ).choose j : E) _ (Ideal.mul_mem_mul (Ideal.pow_mem_pow hb j) (Ideal.pow_mem_pow t (s + δ - j))))
    (Ideal.mul_mem_mul (Ideal.pow_mem_pow hb' i) (Ideal.pow_mem_pow ha (n - i - (s + δ))))
  rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add] at this
  exact Ideal.mem_sup_right (Ideal.pow_le_pow_right (by omega) this)

variable (R) in
def cutMat (w n c : ℕ) : Matrix (Fin w) (Fin w) R := .of fun u v => (X ^ v.1 %ₘ (X - C (c : R)) ^ n).coeff u

theorem map_cutMat {R' : Type} [CommRing R'] (φ : R →+* R') (w n c) : (cutMat R w n c).map φ = cutMat R' w n c := by
  ext; simp only [cutMat, map_apply, of_apply, ← coeff_map, map_modByMonic φ ((monic_X_sub_C _).pow _)]; simp

theorem cutMat_eq_zero {w c} {u : Fin w} (l : n ≤ u) (v) : cutMat R w n c u v = 0 := by
  nontriviality R
  refine coeff_eq_zero_of_degree_lt ((degree_modByMonic_lt _ ((monic_X_sub_C _).pow _)).trans_le (degree_le_of_natDegree_le ?_))
  rwa [(monic_X_sub_C _).natDegree_pow, natDegree_X_sub_C, mul_one]

structure IsCyclic (x : ℕ → R) (d : ℕ) : Prop where
  pos : 0 < d
  periodic : x.Periodic d
  newton_eq₂ : newtonBasisPolynomial₂ x d = X ^ d - 1

namespace IsCyclic
variable (h : IsCyclic x d)
include h

theorem base_eq (i j r t) : base x (d * i + r, d * j + t) = base x (r, t) * ((X ^ d - 1) ^ j * C (X ^ d - 1) ^ i) := by
  simp [base, newtonBasis_mul_add_of_periodic h.periodic, h.newton_eq₂]; ring

theorem coord_sup (m : f ∈ Ideal.span {(X ^ d - 1) ^ s} ⊔ torsion R d ^ n) (k : a.2 < d * s) (l : a.1 + a.2 + 2 * d ≤ d * n) : coord x a f = 0 := by
  have e (q) : newtonBasisPolynomial₂ x (d * q) = (X ^ d - 1) ^ q := by simpa [h.newton_eq₂] using newtonBasis_mul_add_of_periodic h.periodic q 0
  refine coord_of_mem x (Nat.lt_mul_div_succ _ h.pos) (Nat.lt_mul_div_succ _ h.pos) (SetLike.le_def.1 (sup_le (le_sup_of_le_right ?_) ?_) m)
  · simpa [e, Ideal.mem_span_singleton] using pow_dvd_pow _ (Nat.div_lt_of_lt_mul k)
  · refine (Ideal.pow_le_pow_right (m := a.1 / d + 1 + (a.2 / d + 1)) ?_).trans (Ideal.sup_pow_add_le_pow_sup_pow.trans_eq ?_)
    · exact Nat.le_of_mul_le_mul_left (by linarith [Nat.mul_div_le a.1 d, Nat.mul_div_le a.2 d]) h.pos
    · simp [e, Ideal.span_singleton_pow]

theorem coord_eq_zero (m : f ∈ torsion R d ^ n) (l : a.1 + a.2 + 2 * d ≤ d * n) : coord x a f = 0 :=
  h.coord_sup (Ideal.mem_sup_right m) (Nat.lt_mul_div_succ _ h.pos) l

theorem coord_shear {w : R[X]} (k : X ^ d - 1 ∣ w ^ d - 1) (l : a.1 + a.2 + 4 * d ≤ b.1 + b.2) : coord x a (shear w (base x b)) = 0 := by
  refine h.coord_eq_zero (n := b.2 / d + b.1 / d) (shear_mem k ?_) (by linarith [Nat.lt_mul_div_succ b.1 h.pos, Nat.lt_mul_div_succ b.2 h.pos])
  have := h.base_eq (b.1 / d) (b.2 / d) (b.1 % d) (b.2 % d)
  rw [Nat.div_add_mod, Nat.div_add_mod] at this
  rw [this, Ideal.IsTwoSided.pow_add]
  exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul (Ideal.pow_mem_pow outer_mem _) (Ideal.pow_mem_pow inner_mem _))

theorem exists_inverse (W L c : ℕ) : ∃ M, Thin (8 * d * W + (L + 4 * d) * (L + 8 * d)) (1 - mat x x W L (shear (X ^ c)).toLinearMap * M) := by
  have cop : IsCoprime (X ^ d) (X ^ d - 1 : R[X]) := ⟨1, -1, by ring⟩
  obtain ⟨w, t, e⟩ := ((IsCoprime.pow_left_iff h.pos).1 cop).pow (m := c) (n := W + L + 2)
  have big : (X ^ d - 1) ^ (W + L + 2) ∣ w * X ^ c - 1 := ⟨-t, by linear_combination e⟩
  have hc : X ^ d - 1 ∣ (X ^ c : R[X]) ^ d - 1 := pow_right_comm (X : R[X]) d c ▸ sub_one_dvd_pow_sub_one ..
  have hw : X ^ d - 1 ∣ w ^ d - 1 := by
    convert (((dvd_pow_self _ (by simp)).trans big).trans (sub_one_dvd_pow_sub_one _ d)).sub (hc.mul_left (w ^ d)) using 1; ring
  let Δ := (range (W + L + 4 * d) ×ˢ range (L + 8 * d)).image fun p => (W + L + 4 * d - 1 - p.1 - p.2, p.1)
  have mem {b : ℕ × ℕ} (l : W < b.1 + b.2 + 4 * d) (k : b.1 + b.2 < W + L + 4 * d) : b ∈ Δ :=
    mem_image.2 ⟨(b.2, W + L + 4 * d - 1 - b.1 - b.2), by simp; omega, by ext <;> simp; omega⟩
  have sub : region W L W ⊆ Δ := fun b m => by have := h.pos; rw [mem_region] at m; exact mem (by omega) (by omega)
  have one : mat x x W L ((shear (X ^ c)).toLinearMap * proj x Δ * (shear w).toLinearMap) = 1 := by
    rw [← mat_one x]
    ext u v
    refine (apply_proj x (coord x _ ∘ₗ (shear (X ^ c)).toLinearMap) fun b n => Or.imp (h.coord_shear hw) (h.coord_shear hc) ?_).trans ?_
    · contrapose! n; simp only [slice_apply] at n; exact mem (by omega) (by omega)
    change coord x _ (shear _ (shear w _)) = coord x _ (base x _)
    rw [← sub_eq_zero, ← map_sub]
    refine h.coord_eq_zero (Ideal.mem_of_dvd _ ((C_pow.symm.dvd.trans (_root_.map_dvd C big)).trans ?_) (Ideal.pow_mem_pow inner_mem _)) ?_
    · have := sub_dvd_eval_sub (C w * (C (X ^ c) * X)) X ((base x (slice W L v)).map C)
      rw [eval_map, eval_map, eval₂_C_X] at this
      rw [shear_apply, shear_apply, comp_assoc, mul_comp, C_comp, X_comp]
      exact .trans ⟨X, by simp; ring⟩ this
    · have : (slice W L u).1 + (slice W L u).2 ≤ W + L := by simp [slice_apply]; omega
      nlinarith [h.pos]
  refine ⟨mat x x W L (shear w).toLinearMap, _, _, _, _, ?_, .trans ?_ (mat_proj x x x W L (shear (X ^ c)).toLinearMap (shear w).toLinearMap (Δ \ region W L W))⟩
  · rw [Fintype.card_coe, card_sdiff_of_subset sub]; unfold Δ; grw [card_image_le]; simp [region]; linarith
  · rw [← one, mat_mul, sub_eq_iff_eq_add, ← mat_add, ← add_mul, ← mul_add, proj, proj, proj, sum_sdiff sub]

theorem thin_cut [Nontrivial R] {W L w δ : ℕ} (e : Fin w × Fin d × Fin L ≃ Fin W × Fin L) (hW : W = d * w) (hL : L + 3 * d ≤ d * δ)
    (he : ∀ p, (e p).1.1 = d * p.1 + p.2.1 ∧ (e p).2 = p.2.2) (n c : ℕ) :
    Thin (d * δ * L) (window R W L (d * n) * (mat x x W L (shear (X ^ c)).toLinearMap * (1 - reindex e e (cutMat R w n c ⊗ₖ 1)))) := by
  refine (Thin.of_rows ((univ.filter (·.1 ∈ Ico (d * (n - δ)) (d * n))) ×ˢ univ) fun u m => e.surjective.forall.2 fun ⟨v, k⟩ => ?_).mono ?_
  swap
  · rw [card_product, card_univ, Fintype.card_fin]
    gcongr
    refine (card_le_card_of_injOn Fin.val (fun _ m => (mem_filter.1 m).2) Fin.val_injective.injOn).trans ?_
    rw [Nat.card_Ico, Nat.mul_sub]; omega
  rw [window, diagonal_mul]
  split_ifs with l
  swap; · simp
  replace l : u.1 < d * (n - δ) := by simpa [l] using m
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' (show δ ≤ n by by_contra! k; simp [k.le] at l)
  obtain ⟨w, rfl⟩ := Nat.exists_eq_add_one.2 v.pos
  rw [Nat.add_sub_cancel] at l
  have mon := (monic_X_sub_C (c : R)).pow (s + δ)
  have tangent : shear (X ^ c) (X ^ d - 1) - (c : R) • C (X ^ d - 1) - (X ^ d - 1) ∈ torsion R d ^ 2 := by
    have a := sq (torsion R d) ▸ Ideal.mul_mem_mul inner_mem outer_mem
    have b := Ideal.mem_of_dvd _ (sq_dvd_add_pow_sub_sub _ 1 c) (Ideal.pow_mem_pow (inner_mem (R := R) (d := d)) 2)
    convert add_mem (Ideal.mul_mem_left _ (c : R[X][X]) a) (Ideal.mul_mem_left _ (X ^ d) b) using 1
    simp [shear, Algebra.smul_def]; ring
  have := homogeneous_mem (s := s) (δ := δ) (n := w) (g := X ^ v.1 - X ^ v.1 %ₘ (X - C (c : R)) ^ (s + δ)) inner_mem outer_mem
    (by simpa only [Submodule.pow_one] using shear_mem (n := 1) (pow_right_comm (X : R[X]) d c ▸ sub_one_dvd_pow_sub_one ..) ((pow_one (torsion R d)).ge outer_mem))
    tangent (dvd_sub_comm.1 (dvd_modByMonic_sub ..)) (by grw [natDegree_sub_le, natDegree_modByMonic_le_left]; simpa using v.is_le)
  rw [one_mul, ← h.coord_sup (a := slice W L u) (Ideal.mul_mem_left _ (shear (X ^ c) (base x (d + k.2 - k.1, k.1))) this) l (by
    simp only [slice_apply, mul_add] at hW ⊢; omega), Matrix.mul_apply, ← e.sum_comp, Fintype.sum_prod_type, sum_range, Finset.mul_sum, map_sum]
  refine sum_congr rfl fun b _ => ?_
  have pos : slice W L (e (b, k)) = (d * (w - b) + (d + k.2 - k.1), d * b + k.1) := by
    have := Nat.mul_le_mul_left d b.is_le
    simp only [slice_apply, he, Nat.mul_sub, Prod.mk.injEq, and_true, mul_add] at hW ⊢; omega
  rw [Fintype.sum_eq_single k fun _ n => by simp [Matrix.one_apply, n], mul_smul_comm, map_smul, smul_eq_mul, mul_comm]
  congr 1
  · simp [Matrix.one_apply, cutMat, Fin.ext_iff]
  · simp only [mat, of_apply, pos, h.base_eq, AlgHom.toLinearMap_apply, map_mul, map_pow, shear_apply _ (C _), C_comp]

end IsCyclic
end SteinbergForms.Sheets.Lines

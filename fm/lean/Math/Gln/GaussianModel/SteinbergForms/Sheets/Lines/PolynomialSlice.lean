import Gln.GaussianModel.SteinbergForms.Sheets.Lines.NewtonBasis

noncomputable section
namespace SteinbergForms.Sheets.Lines
open Polynomial Finset Matrix

variable {R R' ι : Type} [CommRing R] [CommRing R'] [Fintype ι] (x y z : ℕ → R) (φ : R →+* R') {W L : ℕ} {a : ℕ × ℕ}

def Thin (r : ℕ) (A : Matrix ι ι R) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (V : Matrix ι κ R) (V' : Matrix κ ι R), Fintype.card κ ≤ r ∧ A = V * V'

namespace Thin
variable {r s : ℕ} {A B : Matrix ι ι R}

omit [Fintype ι] in theorem mono : Thin r A → r ≤ s → Thin s A | ⟨κ, _, V, V', l, e⟩, k => ⟨κ, _, V, V', l.trans k, e⟩
omit [Fintype ι] in theorem zero : Thin 0 (0 : Matrix ι ι R) := ⟨Empty, inferInstance, 0, 0, le_rfl, by simp⟩
omit [Fintype ι] in theorem add : Thin r A → Thin s B → Thin (r + s) (A + B)
  | ⟨_, _, U, U', l, e⟩, ⟨_, _, V, V', k, f⟩ => ⟨_, inferInstance, fromCols U V, fromRows U' V', by simp; omega, by rw [fromCols_mul_fromRows, e, f]⟩
omit [Fintype ι] in theorem map : Thin r A → Thin r (A.map φ) | ⟨κ, _, _, _, l, e⟩ => ⟨κ, _, _, _, l, e ▸ Matrix.map_mul⟩
theorem mul : Thin r A → ∀ B, Thin r (A * B) | ⟨κ, _, _, _, l, e⟩, _ => ⟨κ, _, _, _, l, e ▸ Matrix.mul_assoc ..⟩
theorem mul_left : Thin r A → ∀ B, Thin r (B * A) | ⟨κ, _, _, _, l, e⟩, _ => ⟨κ, _, _, _, l, e ▸ (Matrix.mul_assoc ..).symm⟩
theorem rank_le [Nontrivial R] : Thin r A → A.rank ≤ r | ⟨_, _, _, _, l, e⟩ => e ▸ ((rank_mul_le_left ..).trans (rank_le_card_width _)).trans l

omit [Fintype ι] in
theorem of_rows (E : Finset ι) (h : ∀ u ∉ E, ∀ v, A u v = 0) : Thin #E A := by
  classical
  refine ⟨E, inferInstance, .of fun u k => if u = k then 1 else 0, .of fun k => A k, by simp, Matrix.ext fun u v => ?_⟩
  rw [mul_apply]; simp only [of_apply]
  rw [sum_coe_sort E fun k => (if u = k then 1 else 0) * A k v]
  by_cases m : u ∈ E <;> simp [m, h u]

end Thin

variable (W L)

def slice : Fin W × Fin L ↪ ℕ × ℕ := ⟨fun u => (W + u.2 - u.1, u.1), fun u v h => by simp only [Prod.mk.injEq] at h; ext <;> omega⟩

theorem slice_apply (u) : slice W L u = (W + u.2 - u.1, u.1.1) := rfl

def region (s : ℕ) : Finset (ℕ × ℕ) := (univ.filter (·.1.1 < s)).map (slice W L)

theorem mem_region {s} : a ∈ region W L s ↔ W ≤ a.1 + a.2 ∧ a.1 + a.2 < W + L ∧ a.2 < W ∧ a.2 < s := by
  simp only [region, mem_map, mem_filter, mem_univ, true_and, slice_apply, Prod.ext_iff]
  exact ⟨fun ⟨u, h⟩ => by omega, fun h => ⟨(⟨a.2, by omega⟩, ⟨a.1 + a.2 - W, by omega⟩), by simp; omega⟩⟩

def mat (g : Module.End R R[X][X]) : Matrix (Fin W × Fin L) (Fin W × Fin L) R := .of fun u v => coord x (slice W L u) (g (base y (slice W L v)))

variable (R) in
def window (s : ℕ) : Matrix (Fin W × Fin L) (Fin W × Fin L) R := diagonal fun u => if u.1 < s then 1 else 0

theorem mat_window (s g h) : mat x y W L g * window R W L s * mat y z W L h = mat x z W L (g * proj y (region W L s) * h) := by
  ext u v
  rw [Matrix.mul_apply]
  simp [mat, window, proj_apply, region, sum_filter, apply_ite g, apply_ite (coord x _), mul_comm]

theorem mat_mul (g h) : mat x y W L g * mat y z W L h = mat x z W L (g * proj y (region W L W) * h) := by simp [← mat_window, window]
theorem mat_one : mat x x W L 1 = 1 := by ext u v; simp [mat, Matrix.one_apply]
theorem mat_add (g h) : mat x y W L (g + h) = mat x y W L g + mat x y W L h := by ext; simp [mat]

theorem window_mat (s) : window R W L s * (mat x y W L 1 * window R W L s) = mat x y W L 1 * window R W L s := by
  ext u v
  simp only [window, diagonal_mul, mul_diagonal]
  split_ifs <;> simp
  exact (coord_of_not_le x y fun l => by have := l.2; simp only [slice_apply] at this; omega).symm

theorem mat_inverse : mat x y W L 1 * mat y x W L 1 = 1 := by
  rw [mat_mul, ← mat_one x]
  ext u v
  refine apply_proj y (coord x _) fun b n => (not_and_or.1 fun h => n ?_).imp (coord_of_not_le y x) (coord_of_not_le x y)
  simp only [mem_region, slice_apply, Prod.le_def] at h ⊢; omega

theorem mat_proj (g h E) : mat x z W L (g * proj y E * h) =
    (of fun u (a : E) => coord x (slice W L u) (g (base y a))) * of fun (a : E) v => coord y a (h (base z (slice W L v))) := by
  ext u v
  simp only [mat, Matrix.mul_apply, of_apply, Module.End.mul_apply, proj_apply, map_sum, map_smul, smul_eq_mul]
  rw [← sum_coe_sort]; simp only [mul_comm]

def shear (w : R[X]) : R[X][X] →ₐ[R] R[X][X] := (aeval (C w * X)).restrictScalars R

theorem shear_apply (w : R[X]) (f) : shear w f = f.comp (C w * X) := rfl
theorem shear_one : (shear (X ^ 0 : R[X])).toLinearMap = 1 := by ext1; simp [shear]

def model (s c : ℕ) := mat 0 x W L 1 * window R W L s * mat x x W L (shear (X ^ c)).toLinearMap * mat x 0 W L 1

theorem model_eq (s c) : model x W L s c = mat 0 0 W L (proj x (region W L s) * (shear (X ^ c)).toLinearMap * proj x (region W L W)) := by
  simp [model, mat_window, mat_mul]

theorem map_window (s) : (window R W L s).map φ = window R' W L s := by simp [window]

theorem map_model (s c) : (model x W L s c).map φ = model (φ ∘ x) W L s c := by
  have h (x y : ℕ → R) (c : ℕ) : (mat x y W L (shear (X ^ c)).toLinearMap).map φ = mat (φ ∘ x) (φ ∘ y) W L (shear (X ^ c)).toLinearMap := by
    ext; simp [mat, map_coord, shear_apply, Polynomial.map_comp, map_base]
  simp only [model, ← shear_one, Matrix.map_mul, h, map_window, map_comp_zero]

theorem exists_edge (s H : ℕ) : ∃ E : Finset (ℕ × ℕ), #E ≤ 8 * H * (W + L) ∧ ∀ t, t = s ∨ t = W →
    ∀ a b : ℕ × ℕ, a ≤ b → b.1 < a.1 + H → b.2 < a.2 + H → a ∉ E → (a ∈ region W L t ↔ b ∈ region W L t) := by
  let B := range (2 * H) ×ˢ range (W + L)
  let f (c : ℕ) := B.image fun p => (c - 1 - p.1 - p.2, p.2)
  let g (c : ℕ) := B.image fun p => (p.2, c - 1 - p.1)
  refine ⟨f W ∪ f (W + L) ∪ g W ∪ g s, ?_, fun t e a b l l₁ l₂ n => ?_⟩
  · grw [card_union_le, card_union_le, card_union_le]; unfold f g
    grw [card_image_le, card_image_le, card_image_le, card_image_le]; simp [B]; linarith
  have hf {c} (n : a ∉ f c) : ¬(a.2 < W + L ∧ a.1 + a.2 < c ∧ c ≤ a.1 + a.2 + 2 * H) := fun h =>
    n (mem_image.2 ⟨(c - 1 - a.1 - a.2, a.2), by simp [B]; omega, by ext <;> simp; omega⟩)
  have hg {c} (n : a ∉ g c) : ¬(a.1 < W + L ∧ a.2 < c ∧ c ≤ a.2 + H) := fun h =>
    n (mem_image.2 ⟨(c - 1 - a.2, a.1), by simp [B]; omega, by ext <;> simp; omega⟩)
  simp only [mem_union, not_or] at n
  have := hf n.1.1.1; have := hf n.1.1.2; have := hg n.1.2; have := hg n.2; have := l.1; have := l.2
  simp only [mem_region]; omega

theorem exists_columns (s c h : ℕ) {d : ℕ} {y : ℕ → R} (p : y.Periodic d) (d0 : 0 < d) :
    ∃ (κ : Type) (_ : Fintype κ) (B : Matrix (Fin W × Fin L) κ R), Fintype.card κ ≤ 16 * (d * (h + 1)) * (W + L) ∧
      ∀ π : Matrix (Fin W × Fin L) (Fin W × Fin L) R, π * B = 0 → ∀ {R' : Type} [CommRing R'] (φ : R →+* R') (x : ℕ → R') (I : Ideal R'),
        (∀ r, newtonBasisPolynomial₂ (fun b => x (d * r + b)) d - newtonBasisPolynomial₂ (φ ∘ y) d ∈ I.map C) →
          ∀ u v, (π.map φ * (model x W L s c - model (φ ∘ y) W L s c)) u v ∈ I ^ h := by
  obtain ⟨E, l, e⟩ := exists_edge W L s (d * (h + 1))
  let col (g : Module.End R R[X][X]) := of fun u (a : E) => coord 0 (slice W L u) (g (base y a))
  refine ⟨_, inferInstance, fromCols (col 1) (col (proj y (region W L s) * (shear (X ^ c)).toLinearMap)), by simp; linarith, fun π z R' _ φ x I k u v => ?_⟩
  rw [mul_fromCols, ← fromCols_zero, fromCols_ext_iff] at z
  set q := Ideal.Quotient.mk (I ^ h)
  suffices (π.map φ * (model x W L s c - model (φ ∘ y) W L s c)).map q = 0 from Ideal.Quotient.eq_zero_iff_mem.1 congr($this u v)
  set ψ := q.comp φ
  have key (t m) := proj_mul_sub (x := q ∘ x) (y := ψ ∘ y) (fun _ _ => banded (I := I.map q) (p.comp ψ) d0 (by simp [← Ideal.map_pow, q]) fun r => by
    have := Ideal.mem_map_of_mem (mapRingHom q) (k r)
    rw [Ideal.map_map, mapRingHom_comp_C, ← Ideal.map_map, map_sub, coe_mapRingHom, map_newtonBasis, map_newtonBasis] at this
    exact this) (e t m)
  have kill {g g'} (z : π * col g = 0) (n : ∀ f, (g f).map (mapRingHom ψ) = g' (f.map (mapRingHom ψ))) (f) :
      π.map ψ * mat 0 0 W L (g' * proj (ψ ∘ y) E * f) = 0 := by
    have := congr(($z).map ψ)
    rw [Matrix.map_mul, Matrix.map_zero _ (map_zero _)] at this
    rw [mat_proj, ← Matrix.mul_assoc]
    convert Matrix.zero_mul _ using 2
    rw [← this]; congr 1; ext; simp [col, map_coord, n, map_base]
  have split {A : Type} [Ring A] (a a' b b' g : A) : a * g * b = a' * g * b' + ((a - a') * g * b + a' * g * (b - b')) := by noncomm_ring
  rw [Matrix.map_mul, Matrix.map_sub _ (map_sub q), map_model, map_model, model_eq, model_eq]
  change π.map ψ * (_ - mat 0 0 W L (proj (ψ ∘ y) _ * _ * proj (ψ ∘ y) _)) = 0
  rw [split (proj (q ∘ x) _) (proj (ψ ∘ y) (region W L s)) _ (proj (ψ ∘ y) (region W L W)), mat_add, add_sub_cancel_left, mat_add, mul_add,
    ← key s (.inl rfl), ← key W (.inr rfl), ← mul_assoc _ (proj _ E), kill z.2, add_zero, mul_assoc, mul_assoc, ← one_mul (proj _ E), kill z.1]
  · simp
  · have e (r : R) (f : R[X][X]) : (r • f).map (mapRingHom ψ) = ψ r • f.map (mapRingHom ψ) := by simp [Algebra.smul_def]
    simp [proj_apply, Polynomial.map_sum, e, map_coord, map_base, shear_apply, Polynomial.map_comp]

theorem natDegree_mat {x y : ℕ → R[X]} {w : ℕ} (hx : ∀ b, (x b).natDegree ≤ w) (hy : ∀ b, (y b).natDegree ≤ w) (c : ℕ) (u v) :
    (mat x y W L (shear (X ^ c)).toLinearMap u v).natDegree ≤ (c + 1) * w * (W + L) := by
  let V (n : ℕ) := AddSubgroup.closure {f | ∃ (r : R[X]) (a : _), r.natDegree ≤ n ∧ r • base x a = f}
  have mem {n r} (a) (l : natDegree r ≤ n) : r • base x a ∈ V n := AddSubgroup.subset_closure ⟨r, a, l, rfl⟩
  let P (m : ℕ) (g : R[X][X][X]) := ∀ n, ∀ f ∈ V n, g * f ∈ V (n + m)
  have make {m g} (h : ∀ n (r : R[X]) a, r.natDegree ≤ n → r • (g * base x a) ∈ V (n + m)) : P m g := fun n _ v =>
    (AddSubgroup.closure_le ((V (n + m)).comap (.mulLeft g))).2 (by rintro _ ⟨r, a, l, rfl⟩; simpa using h n r a l) v
  have var {g} (h : ∀ a, ∃ b k, g * base x a = base x b + x k • base x a) : P w g := make fun n r a l => by
    obtain ⟨b, k, e⟩ := h a
    rw [e, smul_add, smul_smul]; exact add_mem (mem _ (by omega)) (mem _ (natDegree_mul_le_of_le l (hx k)))
  have mul {m m' g g'} (h : P m g) (k : P m' g') : P (m + m') (g * g') := fun n f v => by convert k _ _ (h n f v) using 1 <;> ring_nf
  have prod {m} {g : ℕ → _} (h : ∀ b, P m (g b)) (k) : P (k * m) (∏ b ∈ range k, g b) := by
    induction k with
    | zero => simp [P]
    | succ k i => rw [Nat.succ_mul, prod_range_succ]; exact mul i (h k)
  have sub {m g} (h : P m g) (l : w ≤ m) (b) : P m (g - C (C (y b))) := make fun n r a k => by
    convert sub_mem (h _ _ (mem a k)) (mem a (natDegree_mul_le_of_le k ((hy b).trans l))) using 1; simp [Algebra.smul_def]; ring
  have inner := var fun a => ⟨_, _, inner_mul_base x a⟩
  have := mul (prod (sub inner le_rfl) (slice W L v).1)
    (prod (sub (mul (prod (fun _ => inner) c) (var fun a => ⟨_, _, outer_mul_base x a⟩)) (by omega)) (slice W L v).2) 0 _ (mem (r := 1) 0 (by simp))
  have out {n f} (h : f ∈ V n) : (coord x (slice W L u) f).natDegree ≤ n := by
    induction h using AddSubgroup.closure_induction with
    | mem _ h => obtain ⟨r, a, l, rfl⟩ := h; rw [map_smul, coord_base]; split <;> simp [l]
    | zero => simp
    | add _ _ _ _ a b => rw [map_add]; exact natDegree_add_le_of_degree_le a b
    | neg _ _ a => simpa
  refine le_trans (le_of_eq ?_) ((out this).trans ?_)
  · simp [mat, base, newtonBasisPolynomial₂, shear, Polynomial.map_prod]
  · have : (slice W L v).1 + (slice W L v).2 ≤ W + L := by simp [slice_apply]; omega
    grw [← this]; nlinarith [Nat.zero_le ((slice W L v).1 * c * w)]

theorem natDegree_model {x : ℕ → R[X]} {w : ℕ} (h : ∀ b, (x b).natDegree ≤ w) (s c u v) : (model x W L s c u v).natDegree ≤ (c + 3) * w * (W + L) := by
  have mul {A B : Matrix (Fin W × Fin L) (Fin W × Fin L) R[X]} {m n} (a : ∀ u v, (A u v).natDegree ≤ m) (b : ∀ u v, (B u v).natDegree ≤ n) (u v) :
      ((A * B) u v).natDegree ≤ m + n := natDegree_sum_le_of_forall_le _ _ fun _ _ => natDegree_mul_le_of_le (a ..) (b ..)
  have z (b) : ((0 : ℕ → R[X]) b).natDegree ≤ w := by simp
  rw [model, ← shear_one]
  refine (mul (mul (mul (n := 0) (natDegree_mat W L z h 0) fun u v => ?_) (natDegree_mat W L h h c)) (natDegree_mat W L h z 0) u v).trans (by linarith)
  rw [window, diagonal_apply]; split_ifs <;> simp

end SteinbergForms.Sheets.Lines

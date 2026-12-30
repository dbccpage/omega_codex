import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Realisation.CopiesAlongMaps
import Mathlib.LinearAlgebra.Matrix.SchurComplement
noncomputable section
namespace SteinbergRankThree.Isogeny.World
open GaussianFoundations GaussianFoundations.Laurent Function Matrix
variable {R : Type} [Ring R] {ι ι' κ γ δ : Type} {m n : ℕ}

@[simps] def pushPencil (e : ι ↪ κ) (p : Pencil ι) : Pencil κ := ⟨p.flavour, e p.a, e p.b, p.n, e.injective.ne p.ne, p.even⟩

def pushPoly (e : ι ↪ κ) : Poly R ι →+* Poly R κ := AddMonoidAlgebra.mapDomainRingHom R (Finsupp.mapDomain.addMonoidHom e)

@[simp] theorem pushPoly_single (e : ι ↪ κ) (x) (a : R) : pushPoly e (.single x a) = .single (x.mapDomain e) a := by simp [pushPoly]

theorem pencils_push (e : ι ↪ κ) (i : R) (u) (p : Fin m → Pencil ι) (r c) :
    pencils i u (fun j => pushPencil e (p j)) r c = pushPoly e (pencils i (fun j => u (e j)) p r c) := by
  have (u : Coeffs R) j b : (u.generic j b).map (pushPoly e) = u.generic (e j) b := map_generic (f := id) _ (by simp) (by simp) u b
  simp only [pencils, map_list_prod, List.map_ofFn, comp_def, map_segre, this, pushPoly_single, Finsupp.mapDomain_zero, pushPencil]

theorem pencils_append (i : R) (u) (p : Fin m → Pencil ι) (q : Fin n → Pencil ι) (r c r' c') :
    pencils i u (Fin.append p q) (Fin.append r r') (Fin.append c c') = pencils i u p r c * pencils i u q r' c' := by
  simp only [pencils, List.ofFn_add, List.prod_append, Fin.append_right, Fin.append_left']

theorem coeff_push {e : ι ↪ κ} {e' : ι' ↪ κ} (d : ∀ a b, e a ≠ e' b) (f : Poly R ι) (g : Poly R ι') (x : ι →₀ ℕ) (y : ι' →₀ ℕ) :
    (pushPoly e f * pushPoly e' g).coeff (x.mapDomain e + y.mapDomain e') = f.coeff x * g.coeff y := by
  classical
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ h k => simp [add_mul, h, k]
  | single x' a =>
    induction g using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ h k => simp only [map_add, mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h, k]
    | single y' b =>
      have : x'.mapDomain e + y'.mapDomain e' = x.mapDomain e + y.mapDomain e' ↔ x' = x ∧ y' = y := by
        refine ⟨fun h => ?_, by simp +contextual⟩
        obtain rfl : x' = x := by
          ext j
          have (y : ι' →₀ ℕ) := Finsupp.mapDomain_of_notMem_range (f := e') y (e j) fun ⟨_, h⟩ => d _ _ h.symm
          simpa [this, Finsupp.mapDomain_apply_of_injective e.injective] using congr($h (e j))
        exact ⟨rfl, Finsupp.mapDomain_injective e'.injective (add_left_cancel h)⟩
      simp only [pushPoly_single, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, this, ite_zero_mul_ite_zero]

variable [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype κ] [DecidableEq κ]

def gram (p : Fin m → Pencil ι) (a : ι →₀ ℕ) : Matrix ι ι ℂ := diagonal (fun j => (a j : ℂ)) + ∑ j, (p j).form

theorem hilbert_eq (p : Fin m → Pencil ι) (a) : hilbert p a = (1 + gram p a).det := by
  have : diagonal (fun j => (a j + 1 : ℂ)) + ∑ j, (p j).form = 1 + gram p a := by rw [gram, ← diagonal_add, diagonal_one]; abel
  rw [hilbert, this, ← Complex.conj_eq_iff_re, starRingEnd_apply, ← det_conjTranspose]
  simp [gram, conjTranspose_sum, Pencil.form, Pi.star_def]

def inclusion (e : ι → κ) : Matrix κ ι ℂ := .of fun k j => if k = e j then 1 else 0

omit [Fintype κ] in
theorem gram_push (e : ι ↪ κ) (p : Fin m → Pencil ι) (a : ι →₀ ℕ) :
    gram (fun j => pushPencil e (p j)) (a.mapDomain e) = inclusion e * gram p a * (inclusion e)ᵀ := by
  simp only [gram, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum, Matrix.sum_mul]; congr 1
  · ext x y
    rw [mul_apply]; simp only [mul_diagonal, diagonal_apply, Finsupp.mapDomain_fintype, inclusion, transpose_apply, of_apply, Finsupp.finsetSum_apply, Nat.cast_sum]
    split; exacts [Finset.sum_congr rfl (by simp +contextual [*, Finsupp.single_apply, eq_comm]), (Finset.sum_eq_zero (by grind)).symm]
  · have (j : ι) z : inclusion e *ᵥ Pi.single j z = Pi.single (e j) z := by ext; simp [inclusion, Pi.single_apply]
    simp only [Pencil.form, mul_vecMulVec, vecMulVec_mul, vecMul_transpose, star_sub, ← Pi.single_star, mulVec_sub, this, pushPencil]

def Fits (i : R) (u : ι → Coeffs R) (M : Matrix γ γ R) (b : ℝ) : Prop :=
  ∃ (m : ℕ) (p : Fin m → Pencil ι) (a r c : _), (∀ y, (c y).2 ≤ a) ∧ minor (pencils i u p) r c = M ∧ hilbert p a = b

variable {i : R} {u : κ → Coeffs R} {M : Matrix γ γ R} {b b' : ℝ}

theorem Fits.submatrix (h : Fits i u M b) (f : δ → γ) : Fits i u (M.submatrix f f) b := by
  obtain ⟨m, p, a, r, c, l, rfl, rfl⟩ := h; exact ⟨m, p, a, r ∘ f, c ∘ f, fun _ => l _, rfl, rfl⟩

theorem Fits.one : Fits i u (.of fun _ _ : γ => 1) 1 :=
  ⟨0, ![], 0, fun _ => (![], 0), fun _ => (![], 0), by simp, by ext; simp [minor, pencils], by simp [hilbert]⟩

theorem Fits.mul {e : ι ↪ κ} {e' : ι' ↪ κ} (d : ∀ a b, e a ≠ e' b) {N : Matrix δ δ R} (h : Fits i (fun j => u (e j)) M b) (k : Fits i (fun j => u (e' j)) N b') :
    Fits i u (.of fun x y : γ × δ => M x.1 y.1 * N x.2 y.2) (b * b') := by
  obtain ⟨m, p, a, r, c, l, rfl, rfl⟩ := h
  obtain ⟨n, q, a', r', c', l', rfl, rfl⟩ := k
  let J (x : (Fin m → Fin 2) × (ι →₀ ℕ)) (y : (Fin n → Fin 2) × (ι' →₀ ℕ)) := (Fin.append x.1 y.1, x.2.mapDomain e + y.2.mapDomain e')
  refine ⟨m + n, Fin.append (fun j => pushPencil e (p j)) fun j => pushPencil e' (q j), a.mapDomain e + a'.mapDomain e', fun x => J (r x.1) (r' x.2),
    fun x => J (c x.1) (c' x.2), fun y => add_le_add (Finsupp.mapDomain_mono (l _)) (Finsupp.mapDomain_mono (l' _)), ?_, Complex.ofReal_injective ?_⟩
  · ext x y
    simp only [minor, of_apply, J, pencils_append, pencils_push, ← coeff_push d, map_mul, pushPoly_single]
    rw [Commute.mul_mul_mul_comm (AddMonoidAlgebra.single_commute (fun _ => .all ..) (fun _ => .one_left _) _), AddMonoidAlgebra.single_mul_single, mul_one]
  have self {ι : Type} [Fintype ι] [DecidableEq ι] (e : ι ↪ κ) (G : Matrix ι ι ℂ) : (1 + G).det = (1 + inclusion e * G * (inclusion e)ᵀ).det := by
    rw [det_one_add_mul_comm, ← Matrix.mul_assoc, show (inclusion e)ᵀ * inclusion e = 1 by ext; simp [inclusion, mul_apply, one_apply, eq_comm], Matrix.one_mul]
  have zero : (inclusion e)ᵀ * inclusion e' = 0 := by ext; simp [inclusion, mul_apply, (d _ _).symm]
  have : gram (fun j => pushPencil e (p j)) (a.mapDomain e) * gram (fun j => pushPencil e' (q j)) (a'.mapDomain e') = 0 := by
    simp only [gram_push, Matrix.mul_assoc]; rw [← Matrix.mul_assoc _ (inclusion e'), zero]; simp
  rw [Complex.ofReal_mul, hilbert_eq, hilbert_eq, hilbert_eq, self e, self e', ← det_mul, ← gram_push, ← gram_push]
  simp only [add_mul, mul_add, this, one_mul, mul_one]; congr 1
  simp only [gram, Fin.sum_univ_add, Fin.append_left, Fin.append_right, Finsupp.add_apply, Nat.cast_add, ← diagonal_add]; abel

theorem Fits.push (e : ι ↪ κ) (h : Fits i (fun j => u (e j)) M b) : Fits i u M b := by
  simpa using! (h.mul (e' := .ofIsEmpty (α := Empty)) (fun _ => Empty.rec _) (.one (γ := Unit))).submatrix (·, ())

theorem Fits.kron (e : Fin n × ι ↪ κ) {M : Fin n → Matrix γ γ R} (h : ∀ k, Fits i (fun j => u (e (k, j))) (M k) b) : Fits i u (kron M) (b ^ n) := by
  induction n generalizing κ with
  | zero => exact .one
  | succ n ih =>
    let f := ((Fin.succEmb n).prodMap (.refl ι)).trans e
    convert (Fits.mul (u := u) (e := (Embedding.sectR 0 ι).trans e) (e' := f) (fun _ _ => e.injective.ne (by simp [Prod.ext_iff, (Fin.succ_ne_zero _).symm]))
      (h 0) (ih (u := fun j => u (f j)) (.refl _) (h ·.succ))).submatrix fun r : Fin (n + 1) → γ => (r 0, Fin.tail r) using 1
    exacts [Matrix.ext (kron_succ M), pow_succ' ..]

variable {L : Lin} [Ranked L] {t i : Op L} {u : κ → Coeffs (Op L)}

theorem Fits.matrixRank_le_of_fits_of_areCopies [Fintype γ] {M : Matrix γ γ (Op L)} (h : Fits i u M b) (k : AreCopies t i u) : marking₂ M ≤ b := by
  obtain ⟨m, p, a, r, c, l, rfl, rfl⟩ := h; exact (matrixRank_minor_le_polyRank _ _ l).trans (k.rank_le ..)

theorem _root_.SteinbergRankThree.Isogeny.AreCopies.subfamily (h : AreCopies t i u) (e : ι ↪ κ) : AreCopies t i fun j => u (e j) :=
  ⟨fun _ => h.1 _, h.2.comp_of_injective e.injective, h.3, fun _ => h.4 _, fun p a => polyRank_le fun _ r c l =>
    (Fits.push e ⟨_, p, a, r, c, l, rfl, rfl⟩).matrixRank_le_of_fits_of_areCopies h⟩

end SteinbergRankThree.Isogeny.World

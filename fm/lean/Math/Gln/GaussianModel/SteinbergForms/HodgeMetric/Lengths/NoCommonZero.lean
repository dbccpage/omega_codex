import Gln.GaussianModel.SteinbergForms.HodgeMetric.Flags.Defs

noncomputable section

namespace SteinbergForms.Cover.Lengths
open Filling Matrix
open SteinbergRankThree.Datum (ℓ)
open Filling.Divisor (deg)
open scoped MatrixGroups

variable [SteinbergRankThree.Datum] {n : ℕ} {l l' : Wall n} {i j : Fin n}

def Parallel (l' l : Wall n) : Prop := l'.side = l.side ∧ ∃ c : ℚ_[ℓ], l'.form = c • l.form

theorem Parallel.smul (h : Parallel l' l) (b : SL(n, ℚ_[ℓ])) : Parallel (b • l') (b • l) :=
  ⟨h.1, h.2.imp fun c e => by simp [Wall.form_smul, e, h.1, mulVec_smul]⟩

theorem exists_mats (a b : Matrix (Fin n) (Fin n) ℚ_[ℓ]) (d : a.det = 1) (e : bᵀ * a = 1) : ∃ c, Wall.mat 0 c = a ∧ Wall.mat 1 c = b :=
  ⟨⟨a, d⟩, rfl, show (adjugate a)ᵀ = b by simpa [Matrix.inv_def, d] using congr($(inv_eq_left_inv e)ᵀ)⟩

theorem exists_permuting [NeZero n] (σ : Equiv.Perm (Fin n)) : ∃ b : SL(n, ℚ_[ℓ]), ∀ k i, Parallel (b • .coord k i) (.coord k (σ i)) := by
  let d (i : Fin n) : ℚ_[ℓ] := if i = 0 then σ.sign else 1
  have s : (σ.sign * σ.sign : ℚ_[ℓ]) = 1 := by norm_cast; simp
  obtain ⟨b, e⟩ := exists_mats ((diagonal d).submatrix σ.symm id) ((diagonal d).submatrix σ.symm id) (by simp [det_permute, d, s]) (by
    simp only [transpose_submatrix, submatrix_mul_equiv, diagonal_transpose, diagonal_mul_diagonal, submatrix_id_id, ← diagonal_one]
    congr; ext i; by_cases h : i = 0 <;> simp [d, h, s])
  refine ⟨b, fun k i => ⟨rfl, d i, funext fun j => ?_⟩⟩
  rw [Wall.form_smul, (Fin.forall_fin_two (p := (Wall.mat · b = _))).2 e _]
  by_cases h : j = σ i <;> simp [h, diagonal_apply, Equiv.symm_apply_eq, Wall.coord]

theorem exists_shear (h : i ≠ j) (c : ℚ_[ℓ]) : ∃ b, Wall.mat 0 b = transvection i j c ∧ Wall.mat 1 b = transvection j i (-c) :=
  exists_mats _ _ (det_transvection_of_ne _ _ h _) (by
    rw [show (transvection j i (-c))ᵀ = transvection i j (-c) by simp [transvection], transvection_mul_transvection_same _ _ h]; simp)

variable [n.AtLeastTwo]

def IsFlag (l l' : Wall n) : Prop := ∃ b : SL(n, ℚ_[ℓ]), Parallel (b • .pole n 0) l ∧ Parallel (b • .pole n 1) l'

theorem isFlag_coord (h : i ≠ j) (c : SL(n, ℚ_[ℓ])) : IsFlag (c • .coord 0 i) (c • .coord 1 j) := by
  have z : (0 : Fin n) ≠ ⊤ := by have := ‹n.AtLeastTwo›.one_lt; simp; omega
  obtain ⟨σ, rfl, rfl⟩ : ∃ σ : Equiv.Perm (Fin n), σ 0 = i ∧ σ ⊤ = j := ⟨.swap (Equiv.swap 0 i ⊤) j * .swap 0 i, by simp; grind, by simp⟩
  obtain ⟨b, e⟩ := exists_permuting σ
  exact ⟨c * b, by simp only [mul_smul]; exact ⟨(e ..).smul c, (e ..).smul c⟩⟩

theorem of_flags {Ψ : Fin 2 → ℝ} {F : Filling.Divisor n} {p : Filling.Divisor n → Prop} (pos : 0 ≤ Ψ) (wide : ∀ k, 2 * (n * Ψ k) ≤ deg F k) (anti : Antitone p)
    (split : ∀ {D} (b : SL(n, ℚ_[ℓ])) k, n * Ψ k ≤ deg D k → (∀ i, p (D - .single (b • .coord k i) (Ψ k))) → p D)
    (flag : ∀ {l l'}, IsFlag l l' → p (F - (.single l (Ψ 0) + .single l' (Ψ 1)))) : p F := by
  have two := ‹n.AtLeastTwo›.one_lt
  have w k : n * Ψ k ≤ deg F k ∧ n * Ψ k ≤ deg F k - Ψ k := by
    have a : 0 ≤ Ψ k := pos k; have : (1 : ℝ) < n := mod_cast two
    constructor <;> nlinarith [wide k]
  refine split 1 0 (w 0).1 fun i => split 1 1 (by simp [w]) fun j => ?_
  obtain h | rfl := ne_or_eq i j
  · rw [sub_sub]; exact flag (isFlag_coord h 1)
  obtain ⟨k, h⟩ := Fintype.exists_ne_of_one_lt_card (by simpa) i
  obtain ⟨b, e⟩ := exists_shear h 1
  obtain ⟨c, e'⟩ := exists_shear h.symm (-1)
  refine split b 0 (by simp [w]) fun r => split (b * c) 1 (by simp [w]) fun s => ?_
  have : IsFlag (b • .coord 0 r) ((1 : SL(n, ℚ_[ℓ])) • .coord 1 i) ∨ IsFlag (b • .coord 0 r) ((b * c) • .coord 1 s) ∨
      IsFlag ((1 : SL(n, ℚ_[ℓ])) • .coord 0 i) ((b * c) • .coord 1 s) := by
    have t (i j : Fin n) (c : ℚ_[ℓ]) (x) : transvection i j c *ᵥ x = x + Pi.single i (c * x j) := by simp [transvection, add_mulVec, single_mulVec, Pi.single]
    have fix {b : SL(n, ℚ_[ℓ])} {k i j c r} (e : Wall.mat k b = transvection i j c) (h : r ≠ j) : b • Wall.coord k r = .coord k r :=
      Wall.ext rfl (by simp [Wall.form_smul, e, t, h, -mulVec_single])
    obtain q | rfl := ne_or_eq r i
    · left; simpa [fix e.1 q] using isFlag_coord q 1
    obtain rfl | q := eq_or_ne s k
    · right; left; rw [mul_smul, fix e'.2 h]; exact isFlag_coord h.symm b
    right; right
    obtain u | rfl := ne_or_eq s r
    · simpa [mul_smul, fix e'.2 u, fix e.2 q] using isFlag_coord u.symm 1
    convert isFlag_coord q 1 using 1
    exact Wall.ext rfl (by simp [mul_smul, Wall.form_smul, e, e', t, q, -mulVec_single, Pi.single_neg, Wall.coord])
  have z (l l' : Wall n) k : 0 ≤ Finsupp.single l (Ψ k) l' := (Finsupp.single_nonneg.2 (pos k)) l'
  rcases this with f | f | f <;> refine anti (fun l => ?_) (flag f) <;> simp only [Finsupp.sub_apply, Finsupp.add_apply, one_smul] <;>
    linarith [z (.coord 0 i) l 0, z (.coord 1 i) l 1, z (b • .coord 0 r) l 0, z ((b * c) • .coord 1 s) l 1]

end SteinbergForms.Cover.Lengths

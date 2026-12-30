import Gln.GaussianModel.RationalPoints.Construction.Fourier.FourierMukai
import Gln.GaussianModel.RationalPoints.Construction.Fourier.AmpleSections

noncomputable section
namespace GaussianFoundations.Points.Construction.Fourier
open LineBundle Module Herm
open Pic (Mor quad pair form)
variable {k : Type} [Field k] [Ground k] {ι X : Type} [Variety k X] {ξ : LineBundle (Fin 2 → M k)} {n K m m' : ℕ} {Q Q' : Herm (Fin 2)} {ε : ℤ}

theorem form_single (i) (φ : Mor X) (N : Herm (Fin 2)) : form (Pi.single i φ) N = (N i i).re • quad φ :=
  DFunLike.congr_fun (hom_ext (g := .mk' (fun N : Herm (Fin 2) => (N i i).re • quad φ) (by simp [add_smul])) fun a => by
    rw [Pic.form_square, Fintype.sum_eq_single i (by simp +contextual), Pic.quad_smul]; simp [Zsqrtd.norm_def]) N

theorem pull_apply_quad (i : Fin 2) (m) : Pic.pull (· i) m (quad Mor.id) = Pic.L k (square (Pi.single i 1)) := by
  rw [Pic.pull_quad, Pic.L_square]; exact (Pic.cls_ofMap _ (by simp)).symm

structure Tame (ξ : LineBundle (Fin 2 → M k)) (n : ℕ) (Q : Herm (Fin 2)) : Prop where
  matrix : ξ.HasMatrix Q
  eq : n • ξ.cls = n • Pic.L k Q

theorem Tame.line (t : Tame ξ n Q) {φ : M k → Fin 2 → M k} (m : Morphism φ) (i) (c : Fin 2 → M k) (z : ∀ j, n • c j = 0)
    (e : ∀ s j, φ s j = (Pi.single (M := fun _ => Mor (M k)) i Mor.id j).1 s + c j) : n • (pull φ m ξ).cls = n • (Q i i).re • quad Mor.id := by
  rw [cls_pull, ← map_nsmul, t.eq, map_nsmul, Pic.pull_L_eq m (Pi.single i Mor.id + fun j => Mor.const (c j)) e, Pic.form_add, form_single, Pic.form_const,
    add_zero, smul_add, add_eq_left, Finset.smul_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← map_nsmul, Finset.smul_sum, Finset.sum_eq_zero fun l _ => by rw [smul_comm, ← map_nsmul, z, map_zero, smul_zero], map_zero]

theorem hasMatrix_twisted (h : ξ.HasMatrix Q) (n K ε p) : (twisted ξ n K ε p).HasMatrix Q := (h.mul (hasMatrix_box (d := 0) (by simp) (by simp))).cast (by simp)

theorem rows_twisted (p) : rows (grid k n) (grid k n) (twisted ξ n K ε p) = byRows fun b : torsion k n => composed (↑) (row b.1 ξ * twist n (K • p 0) ^ ε).sec := by
  simp only [rows, twisted, map_mul, row_box]; rfl

theorem columns_twisted (p) :
    columns (grid k n) (grid k n) (twisted ξ n K ε p) = familySum₂ fun a : torsion k n => composed (↑) (column a.1 ξ * twist n (K • p 1) ^ ε).sec := by
  simp only [columns, twisted, map_mul, column_box]; rfl

theorem P₁_eq : P₁ ξ n K = fun p => rows (grid k n) (grid k n) (twisted ξ n K 1 p) := by simp only [rows_twisted, zpow_one]; rfl
theorem P₂_eq : P₂ ξ n K = fun p => columns (grid k n) (grid k n) (twisted ξ n K 1 p) := by simp only [columns_twisted, zpow_one]; rfl

def Small (E : (Fin 2 → M k) → Submodule k (ι → k)) (m : ℕ) : Prop := ∃ r N, Splits E r (Pic.L k N) ∧ Effective N ∧ Effective (m • 1 - N)

variable {E : (Fin 2 → M k) → Submodule k (ι → k)}

theorem Small.mono (h : Small E m) (l : m ≤ m') : Small E m' := by
  obtain ⟨r, N, s, a, b⟩ := h; obtain ⟨d, rfl⟩ := exists_add_of_le l
  exact ⟨r, N, s, a, by convert b.add (Effective.one.nsmul d) using 1; module⟩

theorem Splits.small {r N} (h : Splits E r (Pic.L k N)) (e : Effective N) (l : trace N ≤ m) : Small E m := by
  obtain ⟨t, q⟩ := Int.eq_ofNat_of_zero_le (add_nonneg (diag_nonneg e 0) (diag_nonneg e 1) : 0 ≤ trace N)
  rw [← trace] at q
  exact Small.mono (m := t) ⟨r, N, h, e, by simpa [adj_eq, q] using effective_adj e⟩ (by omega)

variable [CharZero k] [NeZero n] (s : Fits k (n ^ 2) (n ^ 2) Q Q') (t : Tame ξ n Q)

theorem splits_values {ξ : LineBundle (M k)} {q : ℤ} {c : ℕ} (t : n • ξ.cls = n • q • quad Mor.id) (d : ξ.deg = 2 * q) (v : K = q * c) (pos : 0 < q)
    (l : 2 * q < n ^ 2) (e : ε ^ 2 = 1) (i : Fin 2) : Splits (fun p : Fin 2 → M k => composed ((↑) : torsion k n → M k) (ξ * twist n (K • p i) ^ ε).sec)
      (2 * q.toNat) (Pic.L k ((q.toNat * (n * c) ^ 2) • square (Pi.single i 1))) := by
  have r := ξ.isSystem.finrank_eq (by omega)
  have s := Splits.mk (spanned_values t d v ε) fun p => Int.ofNat_inj.1 (by rw [finrank_torsion (by simpa [d]) (by simpa [d]), r]; simp)
  rw [show 2 * q.toNat = finrank k ξ.sec by omega]
  convert s.comp fun p : Fin 2 → M k => p i using 1
  rw [map_zsmul, pull_apply_quad, map_nsmul, ← natCast_zsmul]; simp [mul_pow, e, pos.le, -natCast_zsmul]

include s

theorem Fits.card [Fintype (torsion k n)] : Fits k (Fintype.card (torsion k n)) (Fintype.card (torsion k n)) Q Q' := by
  rwa [Fintype.card_eq_nat_card, card_torsion]

include t

theorem Tame.dual [Fintype (torsion k n)] : Tame (dual (grid k n) (grid k n) ξ) n Q' := by
  refine ⟨s.card.hasMatrix _ _ t.matrix, ?_⟩
  have (q : ℤ) (e : Fintype.card (torsion k n) = 2 * q) (i : Fin 2) :
      n • Pic.pull (· i) (.apply i) (ofGrid (grid k n)).cls = n • q • Pic.L k (square (Pi.single i 1)) := by
    rw [← pull_apply_quad i (.apply i), ← map_zsmul, ← map_nsmul, ← map_nsmul]; congr 1
    rw [quad_id, show (ofGrid _).cls = divCls _ from rfl, ← sub_eq_zero, ← smul_sub, ← map_zsmul, ← map_sub, ← map_nsmul]
    refine cls_eq_zero.2 (sec_ofDiv (k := k) _ ▸ exists_unit_sec ?_ ?_) <;> rw [map_nsmul, map_sub, map_zsmul]
    · simp [e, mul_comm]
    · simpa [Finset.smul_sum, grid] using Finset.sum_eq_zero fun (x : torsion k n) _ => mem_torsion.1 x.2
  have e := congrArg (Pic.L k) s.card.add_eq
  simp only [diag_eq, Fin.sum_univ_two, map_add, map_zsmul] at e
  simp only [Fourier.dual, box, cls_div, cls_mul, cls_pull]
  linear_combination (norm := module) this _ s.card.fst 0 + this _ s.card.snd 1 - t.eq + n • e

theorem splits_rows (v : (Q 0 0).re.toNat ∣ K) (e : ε ^ 2 = 1) : ∃ r m : ℕ, r = n ^ 2 * (2 * (Q 0 0).re) ∧ m * (Q 0 0).re = (n * K) ^ 2 ∧
    Splits (fun p => rows (grid k n) (grid k n) (twisted ξ n K ε p)) r (Pic.L k (m • square (Pi.single 0 1))) := by
  obtain ⟨c, v⟩ := v
  have pos := s.big.pos 0
  have h := Splits.splits_familySum fun b : torsion k n => splits_values (K := K) (c := c) (ξ := row b.1 ξ) (t.line _ 0 ![0, b] (by simpa using mem_torsion.1 b.2) (by simp))
    (deg_row t.1 _) (by simp [v, pos.le]) pos (by have := s.fst; have := s.big'.pos 0; push_cast at *; omega) e 0
  refine ⟨_, _, ?_, ?_, (h.map _ (LinearMap.funLeft_injective_of_surjective k k _ Prod.swap_surjective)).congr fun p => by rw [rows_twisted, byRows_eq]; rfl⟩
  exacts [by rw [card_torsion]; simp [pos.le], by simp [v, pos.le]; ring]

theorem splits_columns (v : (Q 1 1).re.toNat ∣ K) (e : ε ^ 2 = 1) : ∃ r m : ℕ, r = n ^ 2 * (2 * (Q 1 1).re) ∧ m * (Q 1 1).re = (n * K) ^ 2 ∧
    Splits (fun p => columns (grid k n) (grid k n) (twisted ξ n K ε p)) r (Pic.L k (m • square (Pi.single 1 1))) := by
  obtain ⟨c, v⟩ := v
  have pos := s.big.pos 1
  have h := Splits.splits_familySum fun a : torsion k n => splits_values (K := K) (c := c) (ξ := column a.1 ξ) (t.line _ 1 ![a, 0] (by simpa using mem_torsion.1 a.2) (by simp))
    (deg_column t.1 _) (by simp [v, pos.le]) pos (by have := s.snd; have := s.big'.pos 1; push_cast at *; omega) e 1
  refine ⟨_, _, ?_, ?_, h.congr columns_twisted⟩
  exacts [by rw [card_torsion]; simp [pos.le], by simp [v, pos.le]; ring]

theorem splits_inf (pos : 0 < det Q) (v : (det Q).toNat ∣ K) (e : ε ^ 2 = 1) : ∃ r m : ℕ, r = 4 * det Q ∧ m * det Q = (n * K) ^ 2 ∧
    Splits (fun p => rows (grid k n) (grid k n) (twisted ξ n K ε p) ⊓ columns (grid k n) (grid k n) (twisted ξ n K ε p)) r (Pic.L k (m • adj Q)) := by
  obtain ⟨c, v⟩ := v
  have := Fintype.ofFinite (torsion k n)
  have r := finrank_sec t.1 s.big pos.ne'
  have : FiniteDimensional k ξ.sec := .of_finrank_pos (by omega)
  have h := hasMatrix_twisted t.1 n K ε
  refine ⟨_, (det Q).toNat * (n * c) ^ 2, r, by simp [v, pos.le]; ring,
    Splits.congr ⟨spanned_twisted (K := K) (c := c) t.1 t.2 (by simp [v, pos.le]) ε, fun p => ?_⟩ (fun p => s.card.inf_eq _ _ (h p)) ?_⟩
  · exact (finrank_composed (eq_zero_of_grid (grid k n) (grid k n) (h p) s.card.lt s.card.lt')).trans (by have := finrank_sec (h p) s.big pos.ne'; omega)
  · rw [← natCast_zsmul]; simp [mul_pow, e, pos.le, -natCast_zsmul]

theorem exists_small (pos : 0 < det Q) (eff : Effective Q) (v : (Q 0 0).re.toNat * (Q 1 1).re.toNat * (det Q).toNat ∣ K) (e : ε ^ 2 = 1) :
    ∃ m : ℕ, m * det Q = (n * K) ^ 2 * trace Q ∧
      Small (fun p => rows (grid k n) (grid k n) (twisted ξ n K ε p)) m ∧ Small (fun p => columns (grid k n) (grid k n) (twisted ξ n K ε p)) m ∧
      Small (fun p => rows (grid k n) (grid k n) (twisted ξ n K ε p) ⊓ columns (grid k n) (grid k n) (twisted ξ n K ε p)) m := by
  obtain ⟨_, a, -, a₁, a₂⟩ := splits_rows s t (dvd_of_mul_right_dvd (dvd_of_mul_right_dvd v)) e
  obtain ⟨_, b, -, b₁, b₂⟩ := splits_columns s t (dvd_of_mul_left_dvd (dvd_of_mul_right_dvd v)) e
  obtain ⟨_, c, -, c₁, c₂⟩ := splits_inf s t pos (dvd_of_mul_left_dvd v) e
  obtain ⟨T, q⟩ := Int.eq_ofNat_of_zero_le (add_nonneg (diag_nonneg eff 0) (diag_nonneg eff 1))
  have l {a : ℕ} {i} (h : a * (Q i i).re = (n * K) ^ 2) : trace (a • square (Pi.single i 1)) ≤ (c * T : ℕ) := by
    have := (Q 0 1).norm_nonneg
    rw [show trace _ = a by fin_cases i <;> simp [trace], ← mul_le_mul_iff_left₀ (s.big.pos i), h, ← c₁, Nat.cast_mul, mul_assoc, ← q, det]
    gcongr; fin_cases i <;> dsimp <;> nlinarith [mul_self_nonneg (Q 0 0).re, mul_self_nonneg (Q 1 1).re]
  exact ⟨c * T, by simp [trace, q, ← c₁]; ring, a₂.small (.nsmul (.square _) _) (l a₁), b₂.small (.nsmul (.square _) _) (l b₁),
    c₂.small ((effective_adj eff).nsmul _) (le_of_eq (by simp [trace, adj_eq, ← q]; ring))⟩

end GaussianFoundations.Points.Construction.Fourier

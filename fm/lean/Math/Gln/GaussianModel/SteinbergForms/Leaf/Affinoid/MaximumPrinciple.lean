import Gln.GaussianModel.SteinbergForms.Leaf.Affinoid.Basic
import Gln.GaussianModel.SteinbergForms.Leaf.Affinoid.AlgebraicModels
import Gln.GaussianModel.SteinbergForms.Leaf.Affinoid.Reductions
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Finiteness.NoetherReesTheorem

noncomputable section

namespace SteinbergForms.Leaf.Rigid.Model

open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl Coef)
open Filter
open scoped NNReal Topology

attribute [local irreducible] spectralNorm

variable [SteinbergRankThree.Datum] {S : Type} {𝕜 : Coef} {Y : Set S} {A : Subalgebra 𝕜.int (S → Cl)} {f : S → Cl} {l : Filter S} (h : Model Y A)

def res (m : Y ∈ l) : A →+* Res l := (red l).comp (A.val.toRingHom.codRestrict _ fun a => mem_of_superset m (h.le a.2))

def small : Ideal A := RingHom.ker (h.res (mem_principal_self Y))

theorem mem_small {a} : a ∈ h.small ↔ ∀ z ∈ Y, ‖a.1 z‖₊ < 1 := red_eq_zero

theorem ell_mem : (ℓ : A) ∈ h.small := h.mem_small.2 fun _ _ => SteinbergRankThree.Half.nnnorm_ell.trans_lt inv_ell_lt

theorem null_le : null Y A ≤ h.small := fun a m => h.mem_small.2 fun z k => by simp [mem_null.1 m z k]

theorem small_le : h.small ≤ (null Y A ⊔ .span {(ℓ : A)}).radical := fun a m => by
  have := h.finiteType
  obtain ⟨D, g, e⟩ := (Local.Residue.eventually_nilpotent 𝕜 (null Y A : Set A) a fun φ b o =>
    let ⟨z, i, e⟩ := h.point φ b o; e a ▸ h.mem_small.1 m z i).exists
  exact ⟨D + 1, Submodule.mem_sup.2 ⟨a ^ (D + 1) - ℓ * g, by simpa using e, _, Ideal.mem_span_singleton.2 ⟨g, rfl⟩, sub_add_cancel ..⟩⟩

theorem exists_point {J : Ideal A} (l : h.small ≤ J) (p : J ≠ ⊤) : ∃ z ∈ Y, ∀ a ∈ J, ‖a.1 z‖₊ < 1 := by_contra fun k => by
  have := h.finiteType
  obtain ⟨u, m, _, e⟩ := SteinbergRankThree.Half.nullstellensatz 𝕜 (null Y A) J (l h.ell_mem) (h := 1) fun φ b j o =>
    let ⟨z, m, e⟩ := h.point φ b o; (k ⟨z, m, fun a m => e a ▸ j a m⟩).elim
  exact p (J.eq_top_iff_one.2 ((J.sub_mem_iff_left m).1 (l (h.null_le (by simpa using e)))))

include h

theorem exists_normal : ∃ B, Model Y B ∧ A ≤ B ∧ B ≤ frac A ∧ ∀ f ∈ hull Y A, f ∈ integralFunctions₃ 𝕜 Y → f ∈ near Y B := by
  obtain ⟨c, p, U⟩ := h.uniform
  obtain ⟨N, o⟩ := NNReal.exists_pow_lt_of_lt_one p inv_ell_lt
  choose a m e using fun f : ↥(frac A ⊓ integralFunctions₃ 𝕜 Y) => U _ (mul_mem (ell_pow_mem N) f.2.1) fun z m _ => by simpa using mul_le_mul' o.le (f.2.2 z m)
  obtain ⟨t, H⟩ := SteinbergRankThree.Half.Rees.exists_finset h.noetherian fun f (_ : Unit) => ⟨a f, m f⟩
  refine ⟨_, h.adjoin (t.finite_toSet.image (↑)) (Set.forall_mem_image.2 fun f _ => f.2), le_join, join_le le_frac (Set.forall_mem_image.2 fun f _ => f.2.1),
    fun f u v => ⟨u.1, fun ε p => ?_⟩⟩
  obtain ⟨g, i, b⟩ := u.2 _ (lt_min p one_pos)
  simp only [le_min_iff] at b
  obtain ⟨c, E⟩ := H ⟨g, i, fun z m => (le_iff (b z m).2).1 (v z m)⟩
  refine ⟨∑ b ∈ t, (c b).1 * b.1, sum_mem fun b m => mul_mem (le_join (c b).2) (mem_join ⟨b, m, rfl⟩), fun z m => ?_⟩
  convert (b z m).1 using 3
  simpa [← e _ z m, mul_left_comm _ ((ℓ : Cl) ^ N), ← Finset.mul_sum] using congr(($(E ())).1 z).symm

theorem gap : ∃ q < 1, ∀ f ∈ hull Y A, (∀ z ∈ Y, ‖f z‖₊ < 1) → ∀ z ∈ Y, ‖f z‖₊ ≤ q := by
  obtain ⟨B, h, -, -, d⟩ := h.exists_normal
  have := h.noetherian
  obtain ⟨k, l⟩ := Ideal.exists_pow_le_of_le_radical_of_fg h.small_le (IsNoetherian.noetherian _)
  obtain ⟨r, o, R⟩ := exists_radius k
  refine ⟨_, max_lt o inv_ell_lt, fun f i s z m => ?_⟩
  obtain ⟨g, i, b⟩ := (d f i fun z m => (s z m).le).2 _ inv_ell_pos
  obtain ⟨u, x, v, y, e⟩ := Submodule.mem_sup.1 (l (Ideal.pow_mem_pow ((h.mem_small (a := ⟨g, i⟩)).2 fun z m => (lt_iff ((b z m).trans_lt inv_ell_lt)).1 (s z m)) k))
  obtain ⟨v, rfl⟩ := Ideal.mem_span_singleton.1 y
  have e : ℓ * v.1 z = g z ^ k := by simpa [mem_null.1 x z m] using congr(($e).1 z)
  exact (le_iff (le_max_of_le_right (b z m))).2 (le_max_of_le_left (R _ (by grw [← nnnorm_pow, ← e, nnnorm_mul, h.le v.2 z m]; simp)))

theorem exists_unit (i : f ∈ hull Y A) {y} (m : y ∈ Y) (p : f y ≠ 0) : ∃ e ≠ 0, ∃ c ∈ 𝕜, (∀ z ∈ Y, ‖c * f z ^ e‖₊ ≤ 1) ∧ ∃ z ∈ Y, ‖c * f z ^ e‖₊ = 1 := by
  by_contra! H
  obtain ⟨q, o, Q⟩ := h.gap
  let G := {x | ∃ e ≠ 0, ∃ c ∈ 𝕜, (∀ z ∈ Y, ‖c * f z ^ e‖₊ ≤ 1) ∧ ∃ z ∈ Y, ‖c * f z ^ e‖₊ = x}
  have U : q ∈ upperBounds G := fun x ⟨e, p, c, k, l, z, m, E⟩ =>
    E ▸ Q _ (mul_mem (const_hull k) (pow_mem i e)) (fun z m => (l z m).lt_of_ne (H e p c k l z m)) z m
  have o := (csSup_le' U).trans_lt o
  have p : 0 < sSup G := by
    obtain ⟨C, -, b⟩ := i.1
    obtain ⟨N, l⟩ := (eventually_pow_lt inv_ell_lt C one_pos).exists
    exact lt_csSup_of_lt ⟨q, U⟩ ⟨1, one_ne_zero, ℓ ^ N, pow_mem (natCast_mem ..) N, fun z m => by grw [← l, ← b z m]; simp, y, m, rfl⟩ (nnnorm_pos.2 (by simpa))
  obtain ⟨N, y, x⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists (p := (sSup G ^ · ≤ (ℓ : ℝ≥0)⁻¹)) inv_ell_lt.not_ge
    ((NNReal.exists_pow_lt_of_lt_one inv_ell_pos o).imp fun _ => le_of_lt)
  refine (mul_lt_mul_of_pos_right (not_le.1 y) p).not_ge ?_
  rw [← pow_succ, ← NNReal.rpow_natCast, ← NNReal.le_rpow_inv_iff (by positivity)]
  refine csSup_le' fun _ ⟨e, p, c, k, l, z, m, E⟩ => ?_
  have V (z) : ‖c ^ (N + 1) / ℓ * f z ^ (e * (N + 1))‖₊ = ‖c * f z ^ e‖₊ ^ (N + 1) / (ℓ : ℝ≥0)⁻¹ := by simp; ring
  rw [← E, NNReal.le_rpow_inv_iff (by positivity), NNReal.rpow_natCast, ← div_le_iff₀' inv_ell_pos]
  refine le_csSup ⟨q, U⟩ ⟨_, by simpa, _, div_mem (pow_mem k _) (natCast_mem ..), fun z m => ?_, z, m, V z⟩
  grw [V, div_le_one inv_ell_pos, le_csSup ⟨q, U⟩ ⟨e, p, c, k, l, z, m, rfl⟩, x]

theorem exists_peak (i : f ∈ hull Y A) (p : Y.Nonempty) :
    ∃ g ∈ hull Y A, (∀ z ∈ Y, ‖g z‖₊ ≤ 1) ∧ (∃ z ∈ Y, 1 ≤ ‖g z‖₊) ∧ ∀ y ∈ Y, 1 ≤ ‖g y‖₊ → ∀ z ∈ Y, ‖f z‖₊ ≤ ‖f y‖₊ := by
  by_cases! e : ∀ z ∈ Y, f z = 0; · exact ⟨1, one_mem _, by simpa +contextual [e]⟩
  obtain ⟨y, m, p⟩ := e
  obtain ⟨e, p, c, k, l, y, m, o⟩ := h.exists_unit i m p
  have : 0 < ‖c‖₊ := nnnorm_pos.2 (by rintro rfl; simp at o)
  exact ⟨_, mul_mem (const_hull k) (pow_mem i e), l, ⟨y, m, o.ge⟩, fun y _ o z m => by simpa [this, pow_le_pow_iff_left₀, p] using (l z m).trans o⟩

theorem exists_max (i : f ∈ hull Y A) (p : Y.Nonempty) : ∃ y ∈ Y, ∀ z ∈ Y, ‖f z‖₊ ≤ ‖f y‖₊ := let ⟨_, _, _, ⟨y, m, o⟩, k⟩ := h.exists_peak i p; ⟨y, m, k y m o⟩

end SteinbergForms.Leaf.Rigid.Model

import Gln.GaussianModel.RankTwo.SecondReduction.Jensen.LargePrime.BlockSplitting
import Gln.GaussianModel.RankTwo.SecondReduction.Jensen.Diagonal
import Gln.GaussianModel.RankTwo.SecondReduction.Frobenius.TensorFactors

noncomputable section
namespace RankTwoForms.Integers.Jensen.Far
open GaussianFoundations GaussianFoundations.Galois Maass Planes Frobenius Legs.Exact Polynomial
open GaussianFoundations.Motives (Qbar)
open scoped Kronecker

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {Q Q' : Width τ} {m : ℕ} {α β : τ → Type}

def index (e : ∀ i, Q' i = Nat.card (Fin m) * Q i) (i) : Fin (Q' i) ≃ Fin m × Fin (Q i) :=
  Fin.revPerm.trans ((finCongr (e i)).trans (finProdFinEquiv.symm.trans ((Finite.equivFin _).symm.prodCongr (.refl _))))

theorem val_index (e : ∀ i, Q' i = Nat.card (Fin m) * Q i) (i k u) : ((index e i).symm (k, u)).rev.1 = u + Q i * Finite.equivFin _ k := by simp [index]

structure Wide (Φ : Frame W Q) (m : ℕ) (C : Frame W Q') where
  width (i) : Q' i = Nat.card (Fin m) * Q i
  digits : Chart fun _ : τ => Fin m
  full : act W digits (fun _ => 1) = 1
  disjoint : Disjoint digits.sites Φ.chart.sites
  chart : C.chart = (digits.tens Φ.chart disjoint).comap fun i => (index width i).toEmbedding

theorem exists_wide (Φ : Frame W Q) (m : ℕ+) {S : Set Site} (c : S.Countable) : ∃ (C : Frame W (Q.times m)) (w : Wide Φ m C), Disjoint S w.digits.sites := by
  obtain ⟨D, d, full⟩ := exists_chart (W.wide datum.emb).toMatrices (ι := fun _ => Fin m) (.const _) (.of_forall fun _ => inferInstance) (c.union Φ.finite.countable)
  have e (i) : Q.times m i = Nat.card (Fin m) * Q i := by simp
  have d' := Finset.disjoint_coe.1 (d.mono_left Set.subset_union_right).symm
  obtain ⟨C, eq⟩ := Frame.exists_of_chart W ((D.tens Φ.chart d').comap fun i => (index e i).toEmbedding) <| (W.extends_rat datum.emb (Rat.castHom _) _ .one).symm.trans <| by
    have := (act_submatrix (W := W) (R := D.tens Φ.chart d') (S := (D.tens Φ.chart d').comap fun i => (index e i).toEmbedding) (index e ·)
      (index e · |>.surjective) rfl (fun _ _ _ _ _ => .rfl) _).trans (((W.wide datum.emb).act_tens D Φ.chart d' .one .one).trans (congrArg₂ _ full (Factor.of Φ).full))
    simpa [act, op] using this
  exact ⟨C, ⟨e, D, full, d', eq⟩, d.mono_left Set.subset_union_left⟩

theorem on_chart (R : Chart α) {a} (h : Adic.Admissible a) : (On R.sites).HasMap (act W R a) := (W.wide datum.emb).on_act R h

theorem act_sum {γ : Type} (R : Chart α) (s : Finset γ) {a : γ → ∀ i, Matrix (α i) (α i) Fld} (h : ∀ k, Adic.Admissible (a k)) :
    (Adic.Admissible fun i => ∑ k ∈ s, a k i) ∧ (act W R fun i => ∑ k ∈ s, a k i) = ∑ k ∈ s, act W R (a k) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons k s _ ih => simp only [Finset.sum_cons, ← ih.2]; exact ⟨(h k).add ih.1, op_add _ _ (h k) ih.1⟩

namespace Wide
variable {Φ : Frame W Q} {C : Frame W Q'} (w : Wide Φ m C)

theorem sites_eq : C.sites = ↑w.digits.sites ∪ Φ.sites := by simp [Planes.Frame.sites, w.chart]

def unit (k l : Fin m) : L.Map Unit Unit := act W w.digits fun _ => .single k l 1

theorem admissible (k l : Fin m) : Adic.Admissible fun _ : τ => Matrix.single k l (1 : Fld) := .of_zero_one fun _ _ _ => (ite_eq_or_eq ..).symm

theorem units : Units w.digits.sites w.unit where
  lies k l := on_chart _ (admissible k l)
  mul k l k' l' := by rw [unit, unit, ← op_mul _ _ (admissible ..) (admissible ..)]; split <;> simp [*, unit]
  sum := (act_sum _ _ fun k => admissible k k).2.symm.trans (by simpa only [Matrix.sum_single_one] using w.full)

theorem unit_mul [∀ i, DecidableEq (α i)] {R : Chart α} {S : Chart β} (d : Disjoint w.digits.sites R.sites) (e : ∀ i, β i ≃ Fin m × α i)
    (sites : S.sites = (w.digits.tens R d).sites) (joins : ∀ i u v x y, Joins S u v x y ↔ Joins (w.digits.tens R d) (e i u) (e i v) x y)
    {b} (h : Adic.Admissible b) (o k) :
    w.unit o k * act W S b = ∑ l, (act W R fun i => (b i).submatrix (fun u => (e i).symm (k, u)) fun u => (e i).symm (l, u)) * w.unit o l := by
  have block (k l) := h.submatrix (fun i u => (e i).symm (k, u)) fun i u => (e i).symm (l, u)
  have sum := act_sum (W := W) (w.digits.tens R d) .univ fun k : Fin m × Fin m => (admissible k.1 k.2).kronecker (block k.1 k.2)
  have := (act_submatrix (W := W) (e ·) (e · |>.surjective) sites joins _).trans
    sum.2
  rw [show act W S b = _ from .trans (congrArg _ (by ext; simp [Matrix.sum_apply, Matrix.single_apply, Fintype.sum_prod_type, ite_and])) this]
  simp only [fun k l => show act W (w.digits.tens R d) _ = w.unit k l * act W R _ from (W.wide datum.emb).act_tens _ R d (admissible k l) (block k l),
    Finset.mul_sum, ← mul_assoc, w.units.mul, Fintype.sum_prod_type_right, ite_mul, zero_mul, Fintype.sum_ite_eq]
  exact Finset.sum_congr rfl fun l _ => commute_of_on (w.units.lies o l) (on_chart R (block k l)) (Finset.disjoint_coe.2 d)

theorem unit_mul_tens [∀ i, DecidableEq (α i)] {R : Chart α} (d : Disjoint C.chart.sites R.sites) (d') {b} (h : Adic.Admissible b) (o k) :
    w.unit o k * act W (C.chart.tens R d) b = ∑ l, (act W (Φ.chart.tens R d') fun i =>
      (b i).submatrix (fun u => ((index w.width i).symm (k, u.1), u.2)) fun u => ((index w.width i).symm (l, u.1), u.2)) * w.unit o l :=
  w.unit_mul (by simp [w.chart] at d; simp [d.1, w.disjoint]) (fun i => ((index w.width i).prodCongr (.refl _)).trans (.prodAssoc ..)) (by simp [w.chart])
    (fun i u v x y => by simp only [joins_tens, w.chart, ← and_assoc]; exact and_congr_left' (joins_tens (d := w.disjoint))) h o k

theorem exists_act (k l) : ∃ a, (∀ i u v, a i u v = 0 ∨ a i u v = 1) ∧ w.unit k l = C.act a := by
  refine ⟨_, ?_, .trans ?_ (frame_act C (((admissible k l).kronecker .one).submatrix (index w.width ·) (index w.width ·))).symm⟩
  · intro i u v; simp only [Matrix.map_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.single_apply, Matrix.one_apply]; split_ifs <;> simp
  rw [act_submatrix (R := w.digits.tens _ w.disjoint) (index w.width ·) (index _ · |>.surjective) (by rw [w.chart]; rfl) (by rw [w.chart]; intros; rfl)]
  exact (((W.wide datum.emb).act_tens _ _ _ (admissible k l) .one).trans ((congrArg _ (Factor.of Φ).full).trans (mul_one _))).symm

variable [NeZero m]

def split : L.Map Unit (Fin m) := column (w.unit 0)

theorem split_act {T : τ → Qbar[X] → Qbar[X]} {d : τ → ℕ → Fld} (e : ∀ i n, T i (X ^ n) = Polynomial.C (datum.emb (d i n)) * X ^ n)
    (h : Adic.Admissible fun i => Matrix.diagonal fun u : Fin (Q' i) => d i u.rev) (y) :
    w.split (act W C.chart (fun i => .diagonal fun u => d i u.rev) y) = Φ.oper (Fin m) (Fin m) T (w.split y) := by
  ext k
  have := congr($(w.unit_mul (S := C.chart) w.disjoint (index w.width) (by rw [w.chart]; rfl) (by rw [w.chart]; intros; rfl) h 0 k) y ())
  simp only [← frame_act Φ (h.submatrix _ _), Lin.Map.mul_apply, Lin.Map.sum_apply, Finset.sum_apply] at this
  simp only [split, column_apply, this, Acts.oper_eq_blocks, Acts.blocks, Lin.Map.comp_apply, Lin.Map.matrix_apply, Lin.Map.ofMat_apply, Mat.pull_app]
  congr! 4 with l _ i; ext u v
  simp only [Matrix.map_apply, Matrix.submatrix_apply, Matrix.diagonal_apply, Matrix.of_apply, e, coeff_C_mul_X_pow, ← Fin.rev_inj (i := (index _ _).symm _), Fin.ext_iff]
  have val (u) : ((index w.width i).symm u).rev.1 = u.2 + Q i * Finite.equivFin _ u.1 := by simp [index]
  simp only [val]; split <;> simp [*]

theorem polys_le [Q.Linear] [Q'.Linear] {s : ℝ} (h : s ∈ Set.Icc 0 1) : C.polys Unit (1 - s) ≤ w.split.preimage (Φ.cut (Fin m) (m * s)).ker := by
  have r : Q.Ratio (fun i => m * Q.len s i) (m * s) := Q.ratio_mul m (Q.ratio_len h.1)
  have le (i) : m * Q.len s i ≤ Q' i := by simpa [w.width] using Nat.mul_le_mul_left m (Frobenius.len_le h.2 i)
  have r' : Q'.Ratio (fun i => Q' i - m * Q.len s i) (1 - s) := ((Q.ratio_len h.1).const_sub 1).congr fun i => by
    have := Q.pos i; have := NeZero.pos m; rw [Nat.cast_sub (le i)]; simp [w.width]; field
  have adm : Adic.Admissible fun i => Matrix.diagonal fun u : Fin (Q' i) => if u.rev.1 < m * Q.len s i then (1 : Fld) else 0 :=
    .of_zero_one fun _ _ _ => by rw [Matrix.diagonal_apply]; split_ifs <;> simp
  have cut (k n : ℕ) : (X ^ n : Qbar[X]) %ₘ X ^ k = Polynomial.C (datum.emb (if n < k then 1 else 0)) * X ^ n := by
    ext j; rw [coeff_modByMonic_X_pow]; by_cases n < k <;> simp [*] <;> omega
  intro y mem
  rw [Lin.Map.mem_preimage, Lin.Map.mem_preimage, ← Φ.rem_X_pow r, Acts.rem, ← w.split_act (fun _ => cut _) adm, ← frame_act C adm]
  have : C.oper Unit Unit (fun i f => f - f %ₘ X ^ (Q' i - m * Q.len s i)) y = 0 := by
    rw [C.oper_sub .id (.cut _), ← Acts.rem, C.rem_X_pow r']; simp [C.mem_polys.1 mem]
  rw [Lin.Sub.mem_bot, ← map_zero w.split, ← this, Jensen.oper_unit]
  congr! 4 with i; ext u v
  have iff : v.rev.1 < m * Q.len s i ↔ ¬v.1 < Q' i - m * Q.len s i := by rw [Fin.val_rev]; omega
  simp only [Matrix.map_apply, Matrix.diagonal_apply, operMatrix, Matrix.of_apply, coeff_sub, coeff_modByMonic_X_pow, coeff_X_pow, Fin.val_inj]
  obtain rfl | n := eq_or_ne u v
  · simp only [iff]; split_ifs <;> simp
  · simp [n]

end Wide
end RankTwoForms.Integers.Jensen.Far

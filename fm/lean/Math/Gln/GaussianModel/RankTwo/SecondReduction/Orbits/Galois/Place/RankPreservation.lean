import Gln.GaussianModel.RankTwo.SecondReduction.Jensen.HermiteInterpolation
import Gln.GaussianModel.RankTwo.Planes.Matrices.Rank
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.Operators

namespace RankTwoForms.Integers.Orbits.Galois
open GaussianFoundations Maass Planes Filter ValuedField Matrix Jensen
open GaussianFoundations.Motives (Qbar)

theorem exists_inverse_mod {p : ℕ} (q : p.Prime) (n d : ℕ) (z : d ≠ 0) :
    ∃ k u : ℕ, p ^ k ≤ d ∧ u ≤ p ^ n ∧ ∃ y : ℤ, (d * (u * (p : Qbar)⁻¹ ^ k) - 1 : Qbar) = p ^ n * y := by
  obtain ⟨k, e, c, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd z p q.ne_one
  obtain ⟨u, s, h⟩ := Nat.exists_mul_mod_eq_of_coprime 1 ((q.coprime_iff_not_dvd.2 c).pow_left n).symm (pow_ne_zero _ q.ne_zero)
  obtain ⟨y, h⟩ := Nat.ModEq.dvd h.symm
  refine ⟨k, u, Nat.le_of_dvd (Nat.pos_of_ne_zero z) (dvd_mul_right ..), s.le, y, .trans ?_ (by simpa using congr(($h : Qbar)))⟩
  have := q.ne_zero
  push_cast; rw [inv_pow]; field_simp

variable {τ : Scale} {Q : Width τ} {K : Lin} [Tensor K] [ValuedField K] {𝒜 : Acts Q Adm K} {p : ℕ} {abs : AbsoluteValue Qbar ℝ} {S : Set Site}
  {κ κ' : Type} [Finite κ] [Finite κ'] {ι ι' : τ → Type} [∀ i, Fintype (ι i)] [∀ i, Fintype (ι' i)] {a : ∀ i, Matrix (ι' i) (ι i) Qbar}
  (h : IsAdic 𝒜 p abs S) (q : p.Prime) (A : Space Q ι κ) (B : Space Q ι' κ')

theorem exists_add_eq {f : K.Map κ κ} (l : f.act (ball 0) ≤ ball 1) (x) : ∃ w, w + f w = x := by
  have e := congrArg (span ·) (act_eq_of_sub_one (a := 1 + f) (M := ball 0) (t := 1) (by simpa) one_pos)
  simp only [span_act, span_ball] at e
  exact (Lin.Map.surjective_iff (1 + f)).2 e x

include h

theorem op_ball {t : ℝ} (k : Entries Adm a) (b : ∀ᶠ i in τ.𝒰, ∀ u v, abs (a i u v) ≤ (p : ℝ) ^ (-(t * τ.N i))) : (𝒜.op A B a).act (ball 0) ≤ ball t := by
  have := Fintype.ofFinite κ
  refine Lin.Map.image_le_iff.2 fun x m => Lin.Map.mem_preimage.2 (mem_ball_iff.2 fun j => ?_)
  rw [← Acts.map_op, Acts.op_apply]
  change (fun u : Unit => ∑ l, (_ : Unit → _) u) ∈ _
  rw [← Finset.sum_fn]
  refine sum_mem fun l _ => h.integral (k.part A B j l) (b.mono fun i b u v => ?_) ?_
  · have sum {α} (s : Finset α) (f) :=
      s.sum_induction f (abs · ≤ (p : ℝ) ^ (-(t * τ.N i))) (fun _ _ a b => (h.ultra ..).trans (max_le a b)) (by simp; positivity)
    simp only [Space.part, Matrix.of_apply]
    refine sum _ _ fun _ _ => sum _ _ fun _ _ => ?_
    split; exacts [b .., by simp; positivity]
  · rw [Hom.map_graph]; exact Lin.Map.mem_image.2 ⟨_, mem_ball_iff.1 m l, rfl⟩

include q

theorem le_range_diagonal [∀ i, DecidableEq (ι i)] {d : ∀ i, ι i → ℕ} {C : ℝ} (l : ∀ᶠ i in τ.𝒰, ∀ j, d i j ≠ 0 ∧ d i j ≤ Real.exp (C * τ.N i)) :
    𝒜.sub A ≤ (𝒜.op A A fun i => diagonal fun j => (d i j : Qbar)).range := by
  choose! k u s t y e using fun i => exists_inverse_mod q (τ.N i)
  have z : (1 : ℝ) < p := mod_cast q.one_lt
  have key f := Entries.diagonal_of (P := Adm) f (fun i (n : ℕ) => n ≠ 0 ∧ n ≤ Real.exp (C * τ.N i)) l
  have a := key (fun _ n => n) fun n l => by simpa using Adm.int (n := (n ·)) (C := C) (l.mono fun _ l => by simpa using l.2)
  have b := key (fun i n => u i n * (p : Qbar)⁻¹ ^ k i n) fun n l => by
    refine Adm.mul ?_ (.pow _ ⟨⌈C / Real.log p⌉₊, l.mono fun i l => (Nat.cast_le (α := ℝ)).1 ?_⟩)
    · simpa using Adm.int (n := fun i => u i (n i)) (C := Real.log p) (l.mono fun i l => by
        rw [← Real.rpow_def_of_pos (by linarith), Real.rpow_natCast, Int.cast_natCast, Nat.abs_cast]; exact_mod_cast t i _ l.1)
    · grw [Nat.cast_mul, ← Nat.le_ceil, div_mul_eq_mul_div, le_div_iff₀ (Real.log_pos z), ← Real.log_pow, Real.log_le_iff_le_exp (by positivity), ← l.2]
      exact_mod_cast s i _ l.1
  have c := (a.mul b A.poly).sub .one
  have small := op_ball h A A (t := 1) c (l.mono fun i l j j' => by
    rw [diagonal_mul_diagonal, ← diagonal_one, diagonal_sub, diagonal_apply]; split
    · grw [e i _ (l j).1, map_mul, h.ultra.apply_intCast_le_one (by simp) (by simp) (by simp)]; simp [h.abs_p]
    · simp)
  intro x m
  obtain ⟨w, rfl⟩ := exists_add_eq small x
  have n := (𝒜.mem_sub A).1 ((add_mem_cancel_right (𝒜.op_mem A A c w)).1 m)
  rw [𝒜.op_sub A A (a.mul b A.poly) .one, Lin.Map.sub_apply, n, add_sub_cancel, ← 𝒜.op_op A A A a b]
  exact Lin.Map.mem_image.2 ⟨_, trivial, rfl⟩

theorem rk_sub_le_range (k : Entries Adm a) (inj : ∀ i x, a i *ᵥ x = 0 → x = 0) : rk (𝒜.sub A) ≤ rk (𝒜.op A B a).range := by
  classical
  refine not_lt.1 fun l => ?_
  obtain ⟨m, l⟩ := exists_lt_nsmul (sub_pos.2 l) (rk (𝒜.op A B a).range)
  suffices m * rk (𝒜.sub A) ≤ (m + 1) * rk (𝒜.op A B a).range by rw [nsmul_eq_mul] at l; linarith
  obtain ⟨P, b, d, C, hb, e⟩ := Siegel.exists_diagonal (ι' := fun _ => Empty) .zero k A.poly (fun i x _ => inj i x) m
  let E := B.comap (fun i => ((↑) : P i → _)) (.of_forall fun _ => Subtype.val_injective)
  refine (Q.le_of_nearly m (𝒜.ratio_sub A) (𝒜.ratio_sub E) (e.mono fun _ h => by simpa using h.1)).trans ?_
  gcongr ?_ * ?_
  have hp : Entries Adm fun i => (1 : Matrix (ι' i) (ι' i) Qbar).submatrix ((↑) : P i → _) id := Entries.one.submatrix ..
  refine (rk_mono (le_range_diagonal h q E (e.mono fun _ h => h.2.1))).trans ?_
  rw [← 𝒜.op_congr E E ((hp.mul k B.poly).mul hb A.poly) (e.mono fun i h => by rw [← h.2.2.2]; congr 1; ext; simp [mul_apply, one_apply]),
    ← 𝒜.op_comp E A E (hp.mul k B.poly) hb, ← 𝒜.op_comp A B E hp k]
  simp only [Lin.Map.image_comp]
  exact (Lin.Map.rk_image_le ..).trans (rk_mono (Lin.Map.image_mono _ le_top))

theorem le_rk_range {t} (k : Entries Adm a) (r : Q.Ratio (fun i => (a i).rank) t) : t ≤ rk (𝒜.op A B a).range := by
  classical
  choose f li _ using fun i => Siegel.exists_rows (a i)ᵀ
  let D := A.comap f (.of_forall fun i => .of_comp (f := (a i)ᵀ) (li i).injective)
  refine (𝒜.rk_sub D (by simpa using r)).ge.trans
    ((rk_sub_le_range h q D B (k.submatrix (fun _ => id) f) fun i x z => mulVec_injective_iff.2 (li i) (z.trans (mulVec_zero _).symm)).trans ?_)
  rw [show (fun i => (a i).submatrix id (f i)) = fun i => a i * (1 : Matrix (ι i) (ι i) Qbar).submatrix id (f i) by ext; simp [mul_apply, one_apply],
    ← Acts.op_comp _ D A B k (Entries.one.submatrix ..), Lin.Map.range, Lin.Map.image_comp]
  exact rk_mono (Lin.Map.image_mono _ le_top)

end RankTwoForms.Integers.Orbits.Galois

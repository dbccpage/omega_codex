import Gln.GaussianModel.SteinbergForms.FilledFibre.Forms.Operators
import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.OreCondition
import Gln.GaussianModel.SteinbergForms.FilledFibre.FractionOperators.OperatorProducts
import Gln.GaussianModel.RankTwo.Foundations.TensorProducts.LawOfLargeNumbers

noncomputable section
namespace SteinbergForms.Filling.Ergodic
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Finset Limit
open SteinbergRankThree (Bop)
variable [SteinbergRankThree.Datum] {n : ℕ} {K : Lin} [Tensor K] [ValuedField K] (Y : Forms n K)

def Spans (I : Y.Pt → K.Mod Unit) : Prop :=
  ∃ (α : Type) (_ : Fintype α) (_ : Nonempty α) (a : α → Y.Pt → Bop K), (∀ j, a j ∈ Y.ring) ∧ ∀ y, I y = univ.sup fun j => (a j y).lattice

def Centre (l : Filter Y.Pt) (m : Y.Pt → ℝ) (v : ℝ) : Prop := ∃ I, Spans Y I ∧ ∀ᶠ y in l, Concentrated (ball 0) (I y) (m y) v

variable {Y} {I J : Y.Pt → K.Mod Unit} {a : Y.Pt → Bop K} {l : Filter Y.Pt} {m m' : Y.Pt → ℝ} {s t v v' : ℝ}

omit [SteinbergRankThree.Datum] in
private theorem ball_le_ball_of (h : s ≤ t) : (ball t : K.Mod Unit) ≤ ball s := by gcongr

theorem Spans.form (h : a ∈ Y.ring) : Spans Y fun y => (a y).lattice := ⟨Unit, inferInstance, inferInstance, fun _ => a, fun _ => h, by simp⟩

theorem Spans.sup : Spans Y I → Spans Y J → Spans Y fun y => I y ⊔ J y
  | ⟨α, _, _, a, h, e⟩, ⟨β, _, _, b, k, f⟩ =>
    ⟨α ⊕ β, inferInstance, inferInstance, Sum.elim a b, Sum.rec h k, fun y => eq_of_forall_ge_iff (by simp [e, f])⟩

theorem Centre.form (h : a ∈ Y.ring) (d : ∀ᶠ y in l, (a y).lattice ≤ ball s) (p : s ≤ t) (c) : Centre Y l (fun y => c - lenIn s t (a y)) ((t - s) ^ 2 / 4) := by
  refine ⟨_, .sup (.form (mul_mem ⟨_, Y.const_mem (Bop.power K (c - t))⟩ h)) (.form ⟨_, Y.const_mem (Bop.power K c)⟩), d.mono fun y d => ?_⟩
  have b : twist (c - t) (a y).lattice ≤ ball (c - t + s) := by simpa using (twist (c - t)).toLax.mono d
  have w := (a y).lattice_within
  have k : twist (c - t) (a y).lattice ⊔ ball c ≋ ball c := by within
  convert concentrated_of_le (M := ball 0) (Y := twist (c - t) (a y).lattice ⊔ ball c) (a := c - t + s) (b := c)
    (by simpa only [twist_ball, add_zero] using sup_le b (by gcongr; linarith)) (by simp) using 1
  · simp [Bop.lattice.eq_1 (Bop.power K c).1]
  · beta_reduce
    rw [expMean, ← vol_add_vol (ball 0) (ball c) _ (by within) k.symm, ValuedField.vol.eq_1 (ball c), len_of_le le_sup_right, len_sup,
      len_twist_left _ (a y).lattice (ball c), FilledFibreForms.lenIn_eq d]
    obtain p | p := le_total 0 c <;> simp [ValuedField.vol, len_ball_ball p, len_of_le ((ball_le_ball_of p)), sub_eq_add_neg]
  · ring

theorem Centre.add : Centre Y l m v → Centre Y l m' v' → Centre Y l (fun y => m y + m' y) (v + v') := by
  rintro ⟨I, ⟨α, _, _, a, h, e⟩, x⟩ ⟨J, ⟨β, _, _, b, k, f⟩, z⟩
  obtain ⟨S, c, o⟩ := Y.exists_sites h
  obtain ⟨g, p⟩ := Y.exists_off_family c k
  have oI (y) : Lies S (I y) := e y ▸ Class.finsetSup _ fun j _ => (o j y).lattice
  replace f (y) : move g (J y) = univ.sup fun j => (g • b j y).lattice := by simp [f]
  have oJ (y) : Lies Sᶜ (move g (J y)) := f y ▸ Class.finsetSup _ fun j _ => (p j y).lattice
  refine ⟨fun y => I y * move g (J y), ⟨α × β, inferInstance, inferInstance, fun j => a j.1 * g • b j.2,
    fun j => mul_mem (h _) ((k _).imp fun _ => Y.perm_mem g), fun y => ?_⟩, (x.and z).mono fun y ⟨x, z⟩ => ?_⟩ <;> beta_reduce <;> have i := oI y <;> have j := oJ y
  · rw [e, finsetSup_mul fun u _ => by have := (o u y).lattice; sites, ← univ_product_univ, sup_product_left]
    refine sup_congr rfl fun u _ => ?_
    rw [f, mul_finsetSup fun w _ => by have := (o u y).lattice; have : Lies Sᶜ (g • b w y).lattice := (p w y).lattice; sites]
    exact sup_congr rfl fun w _ => ((o u y).lattice_mul (p w y) disjoint_compl_right).symm
  · replace z := z.move g
    generalize move g (J y) = M at j z
    simpa using Concentrated.mul_target (N := ball 0) (N' := ball 0) (I := I y) (J := M) (A := ⊥) (A' := ⊥) (by simpa using x) (by simpa using z)

theorem Centre.sum {k} {m : Fin (k + 1) → Y.Pt → ℝ} (h : ∀ j, Centre Y l (m j) v) : Centre Y l (fun y => ∑ j, m j y) ((k + 1) * v) := by
  induction k with
  | zero => simpa using h 0
  | succ k i => convert (h 0).add (i fun j => h j.succ) using 1; exacts [funext fun _ => Fin.sum_univ_succ _, by push_cast; ring]

omit [SteinbergRankThree.Datum] in
theorem abs_len_sup_le {I J : K.Mod Unit} {m m' : ℝ} (x : Concentrated (ball 0) I m v) (y : Concentrated (ball 0) J m' v) (h : min m m' ∈ Set.Icc s t) :
    |len ((I ⊔ J) ⊓ ball s) (ball t) - (t - min m m')| ≤ 2 * √v := by
  wlog l : m ≤ m' generalizing I J m m'; · rw [sup_comm, min_comm] at *; exact this y x h (le_of_not_ge l)
  rw [min_eq_left l] at *
  have a := x.len_twist_le; have b := x.twist_len_le; have c := y.len_twist_le
  obtain ⟨_, _⟩ := x.comm; obtain ⟨_, _⟩ := y.comm
  simp only [twist_ball, add_zero, freeRk_ball, Nat.card_unique, Nat.cast_one, one_mul] at a b c
  have e : len (ball m ⊓ ball s : K.Mod Unit) (ball t) = t - m := by simp [h.1, len_ball_ball h.2]
  refine abs_le.2 ⟨?_, ?_⟩
  · linarith [len_triangle (ball m ⊓ ball s) ((I ⊔ J) ⊓ ball s) (ball t), len_inf_right (ball m) (I ⊔ J) (ball s),
      len_mono_right (ball m) (le_sup_left : I ≤ I ⊔ J), Real.sqrt_nonneg v]
  · linarith [len_triangle ((I ⊔ J) ⊓ ball s) (ball m ⊓ ball s) (ball t), len_inf_right (I ⊔ J) (ball m) (ball s), len_sup_le I J (ball m),
      len_mono_right J (ball_le_ball_of l)]

variable {w w' : Weight Y.Pt} (same : ∀ a ∈ Y.ring, ∀ s t, (w fun y => lenIn s t (a y)) = w' fun y => lenIn s t (a y))
include same

theorem Spans.mean_eq (h : Spans Y I) (s t) : (w fun y => len (I y ⊓ ball s) (ball t)) = w' fun y => len (I y ⊓ ball s) (ball t) := by
  obtain ⟨α, _, _, a, h, e⟩ := h
  obtain ⟨S, c, o⟩ := Y.exists_sites h
  obtain ⟨U, oU, u, r⟩ := Bop.exists_proj_rank (K := K) c (by positivity) (Nat.cast_inv_le_one (Fintype.card α))
  obtain ⟨C, oC⟩ := Bop.Copies.exists_off (k := Fintype.card α) u .one (by simp [r]) c oU .one
  let b (j) := a ((Fintype.equivFin α).symm j)
  have k (y) : lenIn s t (∑ j, b j y * C.w j) = U.rank * len (I y ⊓ ball s) (ball t) := by
    obtain ⟨T, l, cT, oT⟩ := oU.exists_countable
    obtain ⟨x, ox, q⟩ := Bop.exists_lattice_off (M := I y) cT (e y ▸ Class.finsetSup _ fun j _ => ((o j y).mono (Set.subset_compl_comm.1 l)).lattice)
      (by simp [e, Bop.lattice_within])
    have : (∑ j, b j y * C.w j).lattice = (U * x).lattice := by
      have m (j) : U.lattice * (a j y).lattice = (a j y * U).lattice := (mul_comm ..).trans ((o j y).lattice_mul oU disjoint_compl_right).symm
      rw [oT.lattice_mul ox disjoint_compl_right, q, e, mul_finsetSup fun j _ => by have := (o j y).lattice; have := oU.lattice; sites]
      simp only [m]
      refine le_antisymm ((Bop.lattice_sum_le ..).trans (Finset.sup_le fun j _ => le_sup_of_le (mem_univ ((Fintype.equivFin α).symm j)) ?_))
        (Finset.sup_le fun j _ => ?_)
      · rw [← C.mul_w, ← mul_assoc]; exact Bop.lattice_mul_le _ (Bop.deep_zero_iff.1 (C.deep_w j))
      · simpa [sum_mul, mul_assoc, C.w_mul_v, b] using Bop.lattice_mul_le (∑ j, b j y * C.w j) (Bop.deep_zero_iff.1 (C.deep_v (Fintype.equivFin α j)))
    rw [lenIn, this, ← q, ← lenIn, ← lenIn, lenIn_eq_max, lenIn_eq_max, mul_max_of_nonneg _ _ U.rank_nonneg]
    simp only [u.len_mul oT ox disjoint_compl_right, mul_sub, mul_zero]
  have := same _ (sum_mem (t := univ) fun j _ => mul_mem (h _ : b j ∈ _) ⟨_, Y.const_mem (C.w j)⟩) s t
  simp only [b] at k
  simpa [k, r] using this

theorem Centre.mean_le [w.IsMean] [w'.IsMean] (h : Centre Y (w.ae ⊔ w'.ae) m v) (k : Centre Y (w.ae ⊔ w'.ae) m' v') (b : Bdd fun y => min (m y) (m' y)) :
    (w fun y => min (m y) (m' y)) ≤ w' fun y => min (m y) (m' y) := by
  obtain ⟨B, hB⟩ := id b
  have T := ((Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)).const_div_atTop (4 * √(max v v'))).const_add
    (w' fun y => min (m y) (m' y))
  rw [add_zero] at T
  refine ge_of_tendsto' T fun N => ?_
  obtain ⟨I, i, x⟩ := Centre.sum (k := N) fun _ => h
  obtain ⟨J, j, z⟩ := Centre.sum (k := N) fun _ => k
  have p : (0 : ℝ) < N + 1 := by positivity
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add_one, Function.comp] at x z ⊢; generalize (N + 1 : ℝ) = c at *
  have e := (x.and z).mono fun y ⟨x, z⟩ => abs_le.1 <| abs_len_sup_le (s := c * -B) (t := c * B) (v := c * max v v')
    (x.mono (by gcongr; simp)) (z.mono (by gcongr; simp)) (by
      obtain ⟨_, _⟩ := abs_le.1 (hB y); rw [← mul_min_of_nonneg _ _ p.le]; constructor <;> gcongr)
  simp only [← mul_min_of_nonneg _ _ p.le, Real.sqrt_mul p.le, eventually_sup] at e
  have x := w.mono_ae (f := fun y => c * min (m y) (m' y) + len ((I y ⊔ J y) ⊓ ball (c * -B)) (ball (c * B))) (g := fun _ => c * B + 2 * (√c * √(max v v')))
    (e.1.mono fun _ h => by linarith [h.2]) (((Bdd.const c).mul b).add (by fun_prop))
  have y := w'.mono_ae (g := fun y => c * min (m y) (m' y) + len ((I y ⊔ J y) ⊓ ball (c * -B)) (ball (c * B))) (f := fun _ => c * B - 2 * (√c * √(max v v')))
    (e.2.mono fun _ h => by linarith [h.1]) (by fun_prop) (((Bdd.const c).mul b).add (by fun_prop))
  have := (i.sup j).mean_eq same (c * -B) (c * B)
  simp at x y this
  refine le_of_mul_le_mul_left ?_ p
  rw [mul_add, mul_div_left_comm, Real.div_sqrt]; linarith

end SteinbergForms.Filling.Ergodic

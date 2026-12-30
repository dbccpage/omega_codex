import Gln.GaussianModel.SteinbergForms.FilledFibre.FractionOperators.SmallInMeasure
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.HallLemma.Main

noncomputable section
namespace SteinbergRankThree.Bop
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Lin.Sub
variable [SteinbergRankThree.Datum] {K : Lin} [Tensor K] [ValuedField K] {a b c e f : Bop K} {θ ε δ r s t : ℝ} {S T : Set Site} {α : Type*}

theorem On.lattice_mul (h : a.On S) (k : b.On T) (d : Disjoint S T) : (a * b).lattice = a.lattice * b.lattice := by
  have x := h.lattice; have y := k.lattice; have z : GaussianFoundations.On S (val a).graph := h
  have := smul_relImage (I := b.lattice) (Y := (ball 0 : K.Mod Unit)) (R := (val a).graph)
  rw [← act_eq_relImage, ← act_eq_relImage, ← mul_eq_smul, ← mul_eq_smul, mul_ball_eq, twist_zero, ← Bop.lattice_mul] at this
  refine (inf_eq_left.2 ?_).symm.trans (this.symm.trans (mul_comm ..))
  have l : (a * b).lattice ≤ ValuedField.sub (span b.lattice) := by
    rw [← span_le_iff, span_lattice, span_lattice, (h.commute k d).eq, range_mul]; exact Lin.Map.image_mono _ le_top
  exact fun x m => mem_pow.2 fun _ => l m

theorem IsProj.count_mul (p : IsProj e) (h : e.On S) (k : a.On T) (d : Disjoint S T) (t) : (e * a).count t = e.rank * a.count t := by
  have y := k.lattice
  have z : GaussianFoundations.On S (val e).range := by simpa using Lies.span h.lattice
  rw [Bop.count, h.lattice_mul k d, p.lattice, mul_eq_smul, lead_lat_smul, rank, ← red.rk_eq (val e).range, mul_comm]
  exact rk_inf_pow (X := lead t a.lattice) (Q := red (val e).range) (by sites)

theorem IsProj.len_mul (p : IsProj e) (h : e.On S) (k : a.On T) (d : Disjoint S T) (θ) : (e * a).len θ = e.rank * a.len θ := by
  obtain ⟨s, l⟩ := a.exists_deep
  replace l := l.mono (inf_le_left (b := θ))
  rw [Bop.len, Bop.len, len_ball_eq_integral (deep_iff.1 l) inf_le_right,
    len_ball_eq_integral (deep_iff.1 (p.deep.mul l (zero_add _).ge)) inf_le_right, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun t _ => p.count_mul h k d t

def colen (θ : ℝ) (a : Bop K) : ℝ := len (ball 0) (a.lattice ⊔ ball θ)

theorem Deep.colen (h : Deep 0 a) (p : 0 ≤ θ) : a.colen θ = θ - a.len θ := by
  have := len_eq_of_le_left (deep_iff.1 h) (ball θ)
  rw [len_ball_ball p] at this
  simp only [Nat.card_unique, Nat.cast_one, mul_one] at this; rw [Bop.colen, Bop.len]; linarith

theorem Deep.len_le_mul (h : Deep 0 a) (θ) (b : Bop K) : a.len θ ≤ (a * b).len θ + b.colen θ := by
  have := a.lattice_within; have := (a * b).lattice_within
  have l : (val a).act (b.lattice ⊔ ball θ) ≤ (a * b).lattice ⊔ ball θ := by
    rw [act_sup, lattice_mul]; exact sup_le_sup_left (by simpa using (norm_le_iff.1 h).act_le θ) _
  have w : (ball 0 : K.Mod Unit) ≲ b.lattice ⊔ ball θ := by within
  have := (len_mono_right _ l (w.act _)).trans (len_act_le (val a) _ _ w)
  have k := len_triangle a.lattice ((a * b).lattice ⊔ ball θ) (ball θ)
  rw [len_sup] at k
  exact k.trans ((add_le_add_left this _).trans (add_comm ..).le)

theorem exists_proj_rank (c : S.Countable) (l : 0 ≤ r) (u : r ≤ 1) : ∃ e : Bop K, e.On Sᶜ ∧ IsProj e ∧ e.rank = r := by
  obtain ⟨G, -, o, k, -⟩ := exists_hall_matrix_len (K := K) (r := r) Unit c (by simpa) one_pos l
  obtain ⟨e, p, n, i, rfl⟩ := exists_proj_off c o
  exact ⟨e, p, ⟨by simpa, i⟩, k⟩

theorem IsProj.exists_equiv (p : IsProj e) (q : IsProj f) (r : e.rank = f.rank) :
    ∃ v w, Deep 0 v ∧ Deep 0 w ∧ v * w = e ∧ w * v = f ∧ v * f = v ∧ f * w = w := by
  obtain ⟨a, b, h⟩ := exists_act_lat (M := e.lattice) (A := (val f).range) (core_eq_bot e.lattice_within) (by rw [span_lattice]; exact r.symm)
  have l : (a * val f).act (ball 0) = e.lattice := by rw [act_mul, ← h, ← q.lattice]; rfl
  let v : Bop K := .mk (a * val f) ⟨0, l.trans_le (deep_iff.1 p.deep)⟩
  replace l : v.lattice = e.lattice := l
  have i : v * f = v := ext ((mul_assoc ..).trans (congrArg (a * val ·) q.idem))
  have j : e * v = v := mul_eq_of_range_le p.idem (by rw [← span_lattice, l, span_lattice])
  obtain ⟨w, n, k⟩ := lattice_le_iff.1 l.ge
  refine ⟨v, f * w, deep_iff.2 (l ▸ deep_iff.1 p.deep), q.deep.mul (deep_zero_iff.2 n), by rw [← mul_assoc, i, k], ?_, i, by rw [← mul_assoc, q.idem]⟩
  have : v * (w * v) = v := by rw [← mul_assoc, ← k, j]
  exact ext (Lin.Map.ext fun x => b.1 congr(val $this x))

theorem exists_solution_near (i : e * e = e) (h : e * a = a) (k : e * b = b) (t : ℝ) :
    ∃ c, Deep (-t) c ∧ IsProj (a * c) ∧ (b - a * c * b).rank ≤ e.rank - a.count t := by
  obtain ⟨c, d, p, -, r, -⟩ := a.exists_right_inverse t
  refine ⟨c, d, p, ?_⟩
  have := rank_mul_add_rank_mul_le (1 - a * c) e (a * c)
  rw [← mul_assoc e, h, one_sub_mul _ (a * c), p.idem, sub_self, rank_zero, r] at this
  have l := rank_mul_le_left ((1 - a * c) * e) b
  rw [mul_assoc, k, one_sub_mul _ b] at l; linarith

structure Orth (π : α → Bop K) : Prop where
  proj (j) : IsProj (π j)
  mul : Pairwise fun i j => π i * π j = 0

namespace Orth
variable {π z : α → Bop K} (o : Orth π)
include o

protected theorem perm (g : Equiv.Perm Site) : Orth fun j => g • π j := ⟨fun j => (o.proj j).perm g, fun _ _ n => by simp [← smul_mul', o.mul n]⟩

theorem sum_len_le (h : ∀ j, π j * z j = z j) (θ) {F : Finset α} {M : K.Mod Unit} (l : ∀ j ∈ F, (z j).lattice ≤ M) (w : M ≲ ball 0) :
    ∑ j ∈ F, (z j).len θ ≤ len M (ball θ) := by
  induction F using Finset.cons_induction generalizing M with
  | empty => simpa using len_nonneg ..
  | cons j F n k =>
    rw [Finset.forall_mem_cons] at l
    rw [Finset.sum_cons, len_eq_of_le_left (inf_le_left (b := (val (π j)).submodulePreimage ⊥)) (ball θ)]
    refine add_le_add ?_ (k (fun i m => le_inf (l.2 i m) (act_le_iff.1 ?_)) (by within))
    · have v : M ≲ M ⊓ (val (π j)).submodulePreimage ⊥ ⊔ ball θ := by within
      refine (len_mono ?_ ?_ (v.act _)).trans (len_act_le (val (π j)) _ _ v)
      · rw [← h j, lattice_mul]; exact act_mono _ l.1
      · rw [act_sup]; exact sup_le ((act_le_iff.2 inf_le_right).trans bot_le) (by simpa using (norm_le_iff.1 (o.proj j).deep).act_le θ)
    · rw [← lattice_mul, ← h i, ← mul_assoc, o.mul (ne_of_mem_of_not_mem m n).symm]; simp

variable [Fintype α]

theorem mul_sum (j) (z : α → Bop K) : π j * ∑ i, π i * z i = π j * z j := by
  rw [Finset.mul_sum, Fintype.sum_eq_single j fun i n => by rw [← mul_assoc, o.mul n.symm, zero_mul], ← mul_assoc, (o.proj j).idem]

theorem sum_mul (j) (z : α → Bop K) : (∑ i, z i * π i) * π j = z j * π j := by
  rw [Finset.sum_mul, Fintype.sum_eq_single j fun i n => by rw [mul_assoc, o.mul n, mul_zero], mul_assoc, (o.proj j).idem]

theorem sum_mul_sum (x z : α → Bop K) : (∑ i, x i * π i) * ∑ i, π i * z i = ∑ i, x i * (π i * z i) := by
  simp only [Finset.sum_mul, mul_assoc, o.mul_sum]

theorem proj_sum : IsProj (∑ j, π j) := ⟨.sum fun j _ => (o.proj j).deep, by simpa using o.sum_mul_sum 1 1⟩

theorem len_sum (h : ∀ j, π j * z j = z j) (k : ∀ j, z j * π j = z j) (θ) : (∑ j, z j).len θ = ∑ j, (z j).len θ := by
  refine le_antisymm (Finset.le_sum_of_subadditive (Bop.len · θ) Deep.zero.len.le (len_add_le · · θ) ..) (o.sum_len_le h θ (fun j _ => ?_) (lattice_within _))
  have := o.sum_mul j z
  simp only [k] at this
  exact this ▸ lattice_mul_le _ (deep_zero_iff.1 (o.proj j).deep)

theorem len_mix (h : ∀ j, (π j).On S) (k : ∀ j, (z j).On Sᶜ) (θ) : (∑ j, π j * z j).len θ = ∑ j, (π j).rank * (z j).len θ := by
  rw [o.len_sum (fun j => by rw [← mul_assoc, (o.proj j).idem]) fun j => by
    rw [((h j).commute (k j) disjoint_compl_right).eq, mul_assoc, (o.proj j).idem]]
  exact Finset.sum_congr rfl fun j _ => (o.proj j).len_mul (h j) (k j) disjoint_compl_right θ

end Orth

structure Copies (k : ℕ) (U e : Bop K) where
  (v w : Fin k → Bop K)
  deep_v (j) : Deep 0 (v j)
  deep_w (j) : Deep 0 (w j)
  v_mul (j) : v j * U = v j
  mul_w (j) : U * w j = w j
  w_mul_v (i j) : w i * v j = if i = j then U else 0
  sum : ∑ j, v j * w j = e

namespace Copies
variable {k : ℕ} {U : Bop K} (C : Copies k U e)

theorem mul_v (j) : e * C.v j = C.v j := by simpa [Finset.sum_mul, mul_assoc, C.w_mul_v, C.v_mul] using congr($C.sum.symm * C.v j)
theorem w_mul (j) : C.w j * e = C.w j := by simpa [Finset.mul_sum, ← mul_assoc, C.w_mul_v, C.mul_w] using congr(C.w j * $C.sum.symm)

protected theorem nonempty (u : IsProj U) (p : IsProj e) (r : e.rank = k * U.rank) : Nonempty (Copies k U e) := by
  induction k generalizing e with
  | zero => exact ⟨![], ![], nofun, nofun, nofun, nofun, nofun, by simpa using (rank_eq_zero.1 (by simpa using r)).symm⟩
  | succ k h =>
    obtain ⟨S, s, o⟩ := e.exists_on
    obtain ⟨c, o', q, t⟩ := exists_proj_rank (K := K) (r := (k + 1)⁻¹) s (by positivity) (inv_le_one_of_one_le₀ (by simp))
    have m := o.commute o' disjoint_compl_right
    obtain ⟨v, w, x, y, vw, wv, vu, uw⟩ := (p.mul q m).exists_equiv u (by rw [o.rank_mul o' disjoint_compl_right, r, t]; push_cast; field_simp)
    obtain ⟨C⟩ := h (p.mul q.compl ((Commute.one_right _).sub_right m)) (by
      rw [o.rank_mul (On.one.sub o') disjoint_compl_right, r, rank_one_sub q.idem, t]; push_cast; field_simp; ring)
    have z : e * c * (e * (1 - c)) = 0 := by rw [m.symm.mul_mul_mul_comm, mul_one_sub, q.idem]; simp
    have z' : e * (1 - c) * (e * c) = 0 := by rw [((Commute.one_right _).sub_right m).symm.mul_mul_mul_comm, one_sub_mul, q.idem]; simp
    have z : w * (e * (1 - c)) = 0 := by rw [← uw, ← wv, mul_assoc w v w, vw, mul_assoc w, z, mul_zero]
    have z' : e * (1 - c) * v = 0 := by rw [← vu, ← wv, ← mul_assoc v w v, vw, ← mul_assoc _ (e * c), z', zero_mul]
    have a (j) : w * C.v j = 0 := by rw [← C.mul_v j, ← mul_assoc, z, zero_mul]
    have b (j) : C.w j * v = 0 := by rw [← C.w_mul j, mul_assoc, z', mul_zero]
    exact ⟨Fin.cons v C.v, Fin.cons w C.w, Fin.cases x C.deep_v, Fin.cases y C.deep_w, Fin.cases vu C.v_mul, Fin.cases uw C.mul_w,
      by simp [Fin.forall_fin_succ, wv, a, b, C.w_mul_v, (Fin.succ_ne_zero _).symm], by simp [Fin.sum_univ_succ, vw, C.sum, ← mul_add]⟩

protected def On (S : Set Site) : Prop := ∀ j, (C.v j).On S ∧ (C.w j).On S

theorem exists_off (u : IsProj U) (p : IsProj e) (r : e.rank = k * U.rank) (s : S.Countable) (o : U.On Sᶜ) (o' : e.On Sᶜ) :
    ∃ C : Copies k U e, C.On Sᶜ := by
  obtain ⟨C⟩ := Copies.nonempty u p r
  obtain ⟨g, f, h⟩ := exists_perm_off s ![U, e] (by simp [Fin.forall_fin_two, *]) (Sum.elim C.v C.w)
  have a : g • U = U := f 0
  have b : g • e = e := f 1
  exact ⟨⟨(g • C.v ·), (g • C.w ·), fun j => (C.deep_v j).perm g, fun j => (C.deep_w j).perm g, fun j => by simpa [a] using congr(g • $(C.v_mul j)),
    fun j => by simpa [a] using congr(g • $(C.mul_w j)), fun i j => by simpa [a] using congr(g • $(C.w_mul_v i j)),
    by simpa [b, Finset.smul_sum] using congr(g • $C.sum)⟩, fun j => ⟨h (.inl j), h (.inr j)⟩⟩

def blow : Bop K →+ Bop K := .mk' (fun a => ∑ j, C.v j * a * C.w j) (by simp [mul_add, add_mul, Finset.sum_add_distrib])

theorem blow_apply (a) : C.blow a = ∑ j, C.v j * a * C.w j := rfl
theorem blow_mul_v (a j) : C.blow a * C.v j = C.v j * a * U := by simp [blow_apply, Finset.sum_mul, mul_assoc, C.w_mul_v]
theorem blow_mul (a b) : C.blow a * C.blow b = C.blow (a * U * b) := by rw [C.blow_apply b]; simp only [Finset.mul_sum, ← mul_assoc, blow_mul_v]; simp [blow_apply, mul_assoc]
@[simp] theorem blow_left (a) : C.blow (U * a) = C.blow a := by simp [blow_apply, ← mul_assoc, C.v_mul]
@[simp] theorem blow_right (a) : C.blow (a * U) = C.blow a := by simp [blow_apply, mul_assoc, C.mul_w]
@[simp] theorem blow_one : C.blow 1 = e := by simp [blow_apply, C.sum]
@[simp] theorem blow_self : C.blow U = e := by simpa using C.blow_left 1
theorem deep_blow (h : Deep t a) : Deep t (C.blow a) := .sum fun j _ => ((C.deep_v j).mul (θ := t) h).mul (C.deep_w j)
theorem rank_blow_le (a) : (C.blow a).rank ≤ k * a.rank :=
  (rank_sum_le ..).trans ((Finset.sum_le_sum fun _ _ => (rank_mul_le_left ..).trans (rank_mul_le_right ..)).trans (by simp))

theorem small_blow (h : Small θ ε a) : Small θ (k * ε) (C.blow a) := by
  simpa [blow_apply] using Small.sum (F := .univ) fun j _ => ((h.mul_left (θ := θ) (C.deep_v j)).mul_right (θ := θ) (C.deep_w j))

theorem orth : Orth fun j => C.v j * C.w j :=
  have m (i j) : C.v i * C.w i * (C.v j * C.w j) = C.v i * (C.w i * C.v j) * C.w j := by simp only [mul_assoc]
  ⟨fun j => ⟨(C.deep_v j).mul (C.deep_w j), by simp [m, C.w_mul_v, C.v_mul]⟩, fun i j n => by simp [m, C.w_mul_v, n]⟩

theorem mul_len_le {M : K.Mod Unit} (l : ∀ j, (C.v j * a).lattice ≤ M) (w : M ≲ ball 0) (θ) : k * (U * a).len θ ≤ len M (ball θ) := by
  refine le_trans ?_ (C.orth.sum_len_le (F := .univ) (z := (C.v · * a)) (fun j => ?_) θ (fun j _ => l j) w)
  · simpa [← mul_assoc, C.w_mul_v] using Finset.sum_le_sum (s := .univ) fun j _ => (C.deep_w j).len_mul_left (θ := θ) (t := θ) (C.v j * a)
  · rw [← mul_assoc, mul_assoc (C.v j), C.w_mul_v, ite_eq_left rfl, C.v_mul]

theorem len_blow (a θ) : (C.blow a).len θ = k * (U * (a * U)).len θ := by
  refine le_antisymm ?_ (C.mul_len_le (fun j => ?_) (lattice_within _) θ)
  · rw [← blow_right, ← blow_left]
    exact (Finset.le_sum_of_subadditive (Bop.len · θ) Deep.zero.len.le (len_add_le · · θ) ..).trans ((Finset.sum_le_sum fun j _ =>
      ((C.deep_w j).len_mul_right (t := θ) _).trans ((C.deep_v j).len_mul_left (t := θ) _)).trans (by simp))
  · rw [← mul_assoc, ← blow_mul_v]; exact lattice_mul_le _ (deep_zero_iff.1 (C.deep_v j))

variable {C}

theorem On.blow (h : C.On S) (o : a.On S) : (C.blow a).On S := .sum fun j _ => ((h j).1.mul o).mul (h j).2

theorem On.mul_blow (h : C.On S) (o : c.On T) (d : Disjoint S T) (a) : c * C.blow a = C.blow (c * a) := by
  simp [blow_apply, Finset.mul_sum, ← mul_assoc, fun j => ((h j).1.commute o d).eq]

theorem On.blow_mul (h : C.On S) (o : c.On T) (d : Disjoint S T) (a) : C.blow a * c = C.blow (a * c) := by
  simp [blow_apply, Finset.sum_mul, mul_assoc, fun j => ((h j).2.commute o d).eq]

end Copies
end SteinbergRankThree.Bop

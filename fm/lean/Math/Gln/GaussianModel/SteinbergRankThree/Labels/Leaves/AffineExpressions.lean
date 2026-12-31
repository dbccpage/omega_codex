import Gln.GaussianModel.SteinbergRankThree.Labels.Leaves.OperatorMatrices
import Gln.GaussianModel.Foundations.Classes.NormalForm

noncomputable section

namespace SteinbergRankThree.Bop
open GaussianFoundations Maass RankTwoForms ValuedField Half Filter Topology Lin.Sub

variable {K : Lin} [Tensor K] [ValuedField K] {J α β κ κ' : Type} [Fintype J] [Fintype α] [Fintype β] [Finite κ] [Finite κ'] {S : Set Site}

def IsAffine (S : Set Site) (φ : (J → Bop K) → Bop K) : Prop :=
  ∃ c : Option J → Bop K, (∀ j, (c j).On S) ∧ ∀ x, φ x = ∑ j, c j * j.elim 1 x

namespace IsAffine
variable {φ ψ : (J → Bop K) → Bop K} {a : Bop K}

theorem const (o : a.On S) : IsAffine S fun _ : J → _ => a := ⟨(·.elim a 0), by rintro (_ | _) <;> simp [o], by simp⟩

theorem apply (j : J) : IsAffine S fun x : J → Bop K => x j := by
  classical exact ⟨fun k => if k = some j then 1 else 0, fun _ => by dsimp only; split <;> simp, by simp⟩

theorem add : IsAffine S φ → IsAffine S ψ → IsAffine S fun x => φ x + ψ x
  | ⟨_, o, e⟩, ⟨_, o', e'⟩ => ⟨_, fun j => (o j).add (o' j), by simp only [e, e', add_mul, Finset.sum_add_distrib, implies_true]⟩

theorem mul (o : a.On S) : IsAffine S φ → IsAffine S fun x => a * φ x
  | ⟨_, o', e⟩ => ⟨_, fun j => o.mul (o' j), by simp only [e, Finset.mul_sum, mul_assoc, implies_true]⟩

omit [Fintype α] in
theorem sum (s : Finset α) {φ : α → (J → Bop K) → Bop K} (h : ∀ u, IsAffine S (φ u)) : IsAffine S fun x => ∑ u ∈ s, φ u x := by
  induction s using Finset.cons_induction with
  | empty => exact const .zero
  | cons u s _ ih => simpa using (h u).add ih

end IsAffine

omit [Fintype α] [Fintype β] in
theorem len_act_le_add [Finite α] [Finite β] {g h : K.Map β α} {f : Mat β κ} (i : Mat κ α) (e : ∀ x, g x = 0 → h x = i.app (f.app x)) {c θ : ℝ}
    (b : h.act (ball 0) ≤ ball c) (l : c ≤ θ) : len (h.act (ball 0)) (ball θ) ≤ len ((lat g.ker).map f) (ball θ) + (θ - c) * rk g.range := by
  obtain ⟨C, k, s⟩ := exists_summand (ball 0) g.ker
  have r : rk C = rk g.range := by
    have := rk_sup_add_inf g.ker C
    simp only [k.inf_eq_bot, k.sup_eq_top, rk_top, rk_bot] at this; linarith [g.rk_ker_add_range]
  have x : h.act (ball 0) = ((lat g.ker).map f).map i ⊔ h.act (lat C) := by
    rw [← s, act_sup, inf_comm, inf_comm (ball 0), Lin.Sub.map_map, ← act_ofMat]
    exact congrArg (· ⊔ _) (act_congr ((span_lat _).trans_le fun x m => by simpa [sub_eq_zero] using e x (by simpa using m)))
  rw [x] at b ⊢
  refine (len_sup_le _ _ _ (within_ball b _)).trans (add_le_add ?_ ?_)
  · have w : (lat g.ker).map f ≲ ball θ := within_ball (map_le_ball f inf_le_right) _
    exact (len_mono le_rfl (map_le_ball i le_rfl) (w.map i)).trans (len_map_le i _ _ w)
  · refine (len_le_mul_rk (sub_nonneg.2 l) (by simpa using (twist (θ - c)).mono (le_sup_right.trans b))).trans ?_
    exact mul_le_mul_of_nonneg_left (by simpa [r] using h.rk_image_le C) (sub_nonneg.2 l)

variable [Datum]

structure Represents (Y : K.Sub κ) (f : Mat κ κ') (w : ℝ) (a b : Bop K) : Prop where
  rk_eq : rk (Y.map f) = w * (a.rank - b.rank)
  len_le {c θ : ℝ} : ‖a‖ ≤ (ℓ : ℝ) ^ (-c) → c ≤ θ → w * a.len θ ≤ len ((lat Y).map f) (ball θ) + (θ - c) * (w * b.rank)

theorem represents {A B : Matrix α β (Bop K)} {a b : Bop K} {w : ℝ} (p : Mat β κ) (f : Mat κ κ') (i : Mat κ' α) (ha : ∀ θ, matLen A θ = w * a.len θ)
    (hb : ∀ θ, matLen B θ = w * b.len θ) (k : ∀ x, toMap A x = 0 ↔ toMap B x = 0 ∧ f.app (p.app x) = 0)
    (e : ∀ x, toMap B x = 0 → toMap A x = i.app (f.app (p.app x))) : Represents ((toMap B).ker.map p) f w a b where
  rk_eq := by
    have x := rk_exact (f.comp p) (toMap B).ker
    rw [show (toMap B).ker ⊓ ker (f.comp p) = (toMap A).ker by ext; simp [k], ← Lin.Sub.map_map] at x
    linarith [rk_of_matLen ha, rk_of_matLen hb, (toMap A).rk_ker_add_range, (toMap B).rk_ker_add_range]
  len_le {c θ} n l := by
    have z : matLen A c = 0 := by rw [ha, Bop.len, lattice, len_of_le (norm_le_iff.1 n), mul_zero]
    rw [← ha, ← rk_of_matLen hb]
    refine (len_act_le_add (f := f.comp p) i (by simpa using e) (le_of_len ((act_toMap_within A).trans (by simp)) z.le) l).trans (add_le_add_left ?_ _)
    rw [← Lin.Sub.map_map]
    exact len_mono_left (Lin.Sub.map_mono _ (lat_map_le ..)) _ (within_ball (map_le_ball f inf_le_right) _)

theorem exists_represents {σ : Scale} [AdicField σ K] (c : S.Countable) (e : Expr (On (L := K) Sᶜ) (fun _ : J => Unit ⊕ Unit) κ) (f : κ' → κ) :
    ∃ (T : Finset Site) (a b : (J → Bop K) → Bop K), ∃ w > 0, Disjoint S T ∧ IsAffine Sᶜ a ∧ IsAffine Sᶜ b ∧
      ∀ x : J → Bop K, (∀ j, (x j).On (↑T)ᶜ) → Represents (e.eval (.id _) fun j => (x j).val.graph) (.pull f) w (a x) (b x) := by
  classical
  have := Fintype.ofFinite e.α; have := Fintype.ofFinite κ; have := Fintype.ofFinite κ'
  let β := (Σ _ : e.α, Unit ⊕ Unit) ⊕ κ
  obtain ⟨k, o, ker⟩ := exists_ker_toMap c e.const
  obtain ⟨S', c', o'⟩ := exists_on_family fun p : β × β => k p.1 p.2
  let M (s : Bop K) (x : J → Bop K) : Matrix ((β ⊕ e.α) ⊕ κ') β (Bop K) := .of fun u v => u.elim
    (Sum.elim (k · v) fun a => (if v = .inl ⟨a, .inl ()⟩ then x (e.g a) else 0) + if v = .inl ⟨a, .inr ()⟩ then -1 else 0)
    fun u => if v = .inr (f u) then s else 0
  have app (s x y) : toMap (M s x) y = Sum.elim (Sum.elim (toMap k y) fun a => (x (e.g a)).val (fun _ => y (.inl ⟨a, .inl ()⟩)) () - y (.inl ⟨a, .inr ()⟩))
      fun u => s.val (fun _ => y (.inr (f u))) () := by
    have one (u : β) (a : Bop K) : ∑ v, val (if v = u then a else 0) (fun _ => y v) () = a.val (fun _ => y u) () := by
      rw [Fintype.sum_eq_single u] <;> simp +contextual
    ext ((u | u) | u) <;> simp only [toMap_apply, M, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, map_add, Lin.Map.add_apply, Pi.add_apply,
      Finset.sum_add_distrib, one]
    exacts [rfl, by simp [sub_eq_add_neg]]
  obtain ⟨T, E, w, p, d, oE, h⟩ := exists_squeeze K ((β ⊕ e.α) ⊕ κ') β (c.union c')
  rw [Set.disjoint_union_left] at d
  have aff {s : Bop K} (os : s.On Sᶜ) : IsAffine Sᶜ fun x => ∑ u, ∑ v, E u v * M s x u v := .sum _ fun u => .sum _ fun v =>
    .mul ((oE u v).mono d.1.subset_compl_left) <| by
      obtain (u | u) | u := u <;> simp only [M, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
      · exact .const (o u v)
      · refine .add ?_ (.const (by split; exacts [.neg .one, .zero]))
        split; exacts [.apply _, .const .zero]
      · exact .const (by split; exacts [os, .zero])
  refine ⟨T, _, _, w, p, d.1, aff .one, aff .zero, fun x ox => ?_⟩
  have off {s : Bop K} (os : s.On (↑T)ᶜ) (u v) : (M s x u v).On (↑T)ᶜ := by
    obtain (u | u) | u := u <;> simp only [M, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
    exacts [(o' (u, v)).mono d.2.subset_compl_right, .add (by split; exacts [ox _, .zero]) (by split; exacts [.neg .one, .zero]), by split; exacts [os, .zero]]
  have eq : (e.eval (.id _) fun j => (x j).val.graph) = (toMap (M 0 x)).ker.map .snd := by
    have m (y) : y ∈ e.K ↔ toMap k y = 0 := by simp [← ker]
    ext y
    refine mem_relImage.trans (.trans (exists_congr fun v => (and_congr_right' (m _)).trans ?_) mem_map_snd.symm)
    simp [app, Lin.Sub.Rel, Lin.Map.mem_graph, funext_iff, sub_eq_zero, Unique.forall_iff, and_comm]
  rw [eq]
  refine represents _ _ .inr (h _ (off .one)) (h _ (off .zero)) (fun y => by simp [app, funext_iff]) fun y z => ?_
  ext (u | u)
  · simpa [app] using congrFun z (.inl u)
  · simp [app]

end SteinbergRankThree.Bop

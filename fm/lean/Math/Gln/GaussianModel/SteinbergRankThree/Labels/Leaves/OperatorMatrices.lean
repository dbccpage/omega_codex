import Gln.GaussianModel.SteinbergRankThree.Labels.Leaves.Length
import Gln.GaussianModel.SteinbergRankThree.Adic.Lattice.BlockMatrices
import Gln.GaussianModel.SteinbergRankThree.Adic.Lattice.Sites

noncomputable section

namespace SteinbergRankThree.Bop
open GaussianFoundations Maass RankTwoForms ValuedField Half Filter Topology Lin.Sub
open Maass.Reduction.ValuationRanks.Valuations (diag diag_apply)

variable [Datum] {K : Lin} [Tensor K] [ValuedField K] {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] {S : Set Site}
  {M : Matrix α β (Bop K)}

def matLen (M : Matrix α β (Bop K)) (θ : ℝ) : ℝ := len ((toMap M).act (ball 0)) (ball θ)

theorem matLen_mul_le (u : Matrix γ α (Bop K)) (v : Matrix β δ (Bop K)) (h : ∀ x y, ‖u x y‖ ≤ 1) (k : ∀ x y, ‖v x y‖ ≤ 1) {M'}
    (e : u * M * v = M') (θ) : matLen M' θ ≤ matLen M θ := by
  have a := act_toMap_le (a := u) (t := 0) (by simpa)
  have b := act_toMap_le (a := v) (t := 0) (by simpa)
  have w := (act_toMap_within M).trans (ball_within_ball 0 θ)
  rw [← e, matLen, toMap_mul, toMap_mul, act_comp, act_comp]
  refine (len_mono (by gcongr) ?_ (w.act _)).trans (len_act_le (toMap u) _ _ w)
  rw [act_ball]; simpa using (twist θ).mono a

theorem matLen_idempotent {e : Bop K} (o : e.On S) (n : ‖e‖ ≤ 1) (i : e * e = e) (m : ∀ u v, (M u v).On Sᶜ) (θ) :
    matLen (M.map (e * ·)) θ = e.rank * matLen M θ := by
  have h : (On Sᶜ).HasMap (toMap M) := .comp (.ofMat _) (.comp (.matrix m) (.ofMat _))
  have l : Lies Sᶜ ((toMap M).act (ball 0)) := Lies.act (by sites) h
  have c : toMap (M.map (e * ·)) = (diag α e.val).comp (toMap M) := by
    ext x u
    have : (fun _ => toMap M x u) = ∑ v, (M u v).val fun _ => x v := by ext; simp [toMap_apply]
    simp only [Lin.Map.comp_apply, diag_apply, this]; simp [toMap_apply]
  rw [matLen, matLen, rank, ← len_inf_pow l (by sites) ((act_toMap_within M).trans (by simp))
    (by rw [compl_compl]; exact Class.HasMap.image o (by sites)), c, act_comp]
  congr 1
  refine le_antisymm (le_inf (by simpa using o.act_diag_le (t := 0) l (by simpa)) fun y k => ?_) fun y k => (mem_act _).2 ⟨y, k.1, funext fun u => ?_⟩
  · obtain ⟨x, -, rfl⟩ := (mem_act _).1 k
    simpa [diag_apply] using fun u => ⟨fun _ => x u, rfl⟩
  · obtain ⟨x, k⟩ : ∃ x, sub.onMap e.val x = fun _ => y u := by simpa using mem_pow.1 k.2 u
    simpa [diag_apply, k] using congr(sub.onMap (val $i) x ())

variable (K γ) in
theorem exists_units {σ : Scale} [AdicField σ K] [DecidableEq γ] [n : Nonempty γ] (c : S.Countable) : ∃ (T : Finset Site) (E : γ → γ → Bop K),
    Disjoint S T ∧ (∀ x y, (E x y).On T ∧ ‖E x y‖ ≤ 1 ∧ E x y ≠ 0) ∧ ∀ x y u v, E x y * E u v = if y = u then E x v else 0 := by
  obtain ⟨R, d, e⟩ := exists_chart_one K (ι := fun _ => γ) (.const _) (.of_forall fun _ => n) c
  let E (x y : γ) := ordOp K R fun _ => .single x y 1
  have m (x y u v) : E x y * E u v = if y = u then E x v else 0 := by
    rw [← ordOp_mul R (.const _) (.const _)]; split <;> simp [E, *]
  have s : ∑ x, E x x = 1 := by rw [← ordOp_sum R fun _ _ => .const _, ordOp_eq_one, ← e]; simp only [Matrix.sum_single_one]
  refine ⟨_, E, d, fun x y => ⟨on_ordOp .., norm_ordOp_le_one R (C := 1) (.of_forall fun _ _ _ => ?_), fun z => ?_⟩, m⟩
  · rw [Matrix.single_apply]; split <;> simp
  · have this (u) : E u u = E u x * E x y * E y u := by simp [m]
    simp only [z, mul_zero, zero_mul] at this; simp [this] at s

variable (K α β) in
theorem exists_squeeze {σ : Scale} [AdicField σ K] (c : S.Countable) : ∃ (T : Finset Site) (E : α → β → Bop K), ∃ w > (0 : ℝ), Disjoint S T ∧
    (∀ u v, (E u v).On T) ∧ ∀ M : Matrix α β (Bop K), (∀ u v, (M u v).On (↑T)ᶜ) → ∀ θ, matLen M θ = w * (∑ u, ∑ v, E u v * M u v).len θ := by
  classical
  obtain ⟨T, E, d, h, m⟩ := exists_units K (Option (α ⊕ β)) c
  choose o n z using h
  have p := (rank_nonneg _).lt_of_ne' (rank_eq_zero.not.2 (z none none))
  refine ⟨T, fun u v => E (some (.inl u)) (some (.inr v)), _, inv_pos.2 p, d, fun _ _ => o .., fun M k θ => ?_⟩
  have c (u v x y) : M u v * E x y = E x y * M u v := (k u v).commute (o x y) disjoint_compl_left
  have m' (x y u v) (a) : E x y * (E u v * a) = if y = u then E x v * a else 0 := by simp [← mul_assoc, m]
  have one (a : Bop K) : a.len θ = matLen (.of fun _ _ : Unit => a) θ := by simp [matLen, Bop.len, lattice]
  rw [eq_inv_mul_iff_mul_eq₀ p.ne', ← matLen_idempotent (o ..) (n ..) (by simp [m]) k, one]
  apply le_antisymm
  · refine matLen_mul_le (.of fun u _ => E none (some (.inl u))) (.of fun _ v => E (some (.inr v)) none) (fun _ _ => n ..) (fun _ _ => n ..) ?_ θ
    ext u v : 1; simp [Matrix.mul_apply, Finset.mul_sum, mul_assoc, c, m', Finset.sum_mul]
  · refine matLen_mul_le (.of fun _ u => E (some (.inl u)) none) (.of fun v _ => E none (some (.inr v))) (fun _ _ => n ..) (fun _ _ => n ..) ?_ θ
    ext u v : 1; rw [Finset.sum_comm]; simp [Matrix.mul_apply, Finset.sum_mul, mul_assoc, c, m']

theorem rk_of_matLen {a : Bop K} {w : ℝ} (h : ∀ θ, matLen M θ = w * a.len θ) : rk (toMap M).range = w * a.rank := by
  have t := (tendsto_len_div_atTop _ a.lattice_within).const_mul w
  simpa [rank] using tendsto_nhds_unique (tendsto_len_div_atTop _ (act_toMap_within M)) (t.congr fun θ => by rw [← mul_div_assoc]; exact congr($((h θ).symm) / θ))

theorem exists_toMap {f : K.Map β α} (h : f.act (ball 0) ≤ ball 0) : ∃ M : Matrix α β (Bop K), toMap M = f ∧ ∀ u v, ‖M u v‖ ≤ 1 := by
  classical
  choose s e using fun v : β => (⟨.of fun x w => if w = v then x () else 0, by simp⟩ : ∃ s : Mat Unit β, ∀ x : Unit → K.M, s.app x = fun w => if w = v then x () else 0)
  let g (u v) : K.Map Unit Unit := (Lin.Map.ofMat (.pull fun _ => u)).comp (f.comp (.ofMat (s v)))
  have d (u v) : Divisible 0 (g u v) := by
    simp only [Divisible, g, act_comp, act_ofMat]; exact map_le_ball _ ((act_mono f (map_le_ball _ le_rfl)).trans h)
  refine ⟨.of fun u v => mk (g u v) ⟨0, d u v⟩, ?_, fun u v => by rw [norm_le_one_iff, Matrix.of_apply, lattice, val_mk]; exact d u v⟩
  ext x u
  have : ∑ v, (fun w => if w = v then x v else 0) = x := by ext; simp
  simpa [toMap_apply, g, e] using congr(f $this u)

theorem exists_ker_toMap {X : K.Sub β} (c : S.Countable) (o : On Sᶜ X) : ∃ M : Matrix β β (Bop K), (∀ u v, (M u v).On Sᶜ) ∧ (toMap M).ker = X := by
  obtain ⟨e, m, f, a⟩ := exists_proj_act (ball 0) X
  obtain ⟨M, h, -⟩ := exists_toMap (f := 1 - e) ((act_sub_le ..).trans (by simp [a]))
  have k : (toMap M).ker = X := by ext x; simpa [h, sub_eq_zero] using ⟨fun h => h ▸ m x, fun h => (f x h).symm⟩
  obtain ⟨g, x, y⟩ := exists_perm_off_family c (fun _ : Unit => o) fun p : β × β => (M p.1 p.2).val.graph
  exact ⟨M.map (g • ·), fun u v => by simpa [Bop.On] using y (u, v), by rw [← perm_toMap, ← x (), ← k]; simp⟩

end SteinbergRankThree.Bop

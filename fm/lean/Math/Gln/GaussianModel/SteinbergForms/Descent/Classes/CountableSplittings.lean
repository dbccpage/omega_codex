import Gln.GaussianModel.SteinbergForms.Cycles.ExternalProduct
import Gln.GaussianModel.SteinbergForms.Cycles.SplittingTransport

namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology TopologicalSpace Set

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P ι : Type} [MulAction G P] [Fintype ι] {S : Variety Ω G P} {F : S.Ground}
  {Y : Sheaf Ω G P ι} {v ε : ℝ}

variable (G) in
theorem Cell.exists_countable : ∃ D : Set (Cell G), D.Countable ∧ ∀ χ ψ : Cell G, χ.Inside ψ → ∃ φ ∈ D, χ ≤ φ ∧ φ ≤ ψ := by
  let B (s : Finset (countableBasis (G × Width))) := ⋃ b ∈ s, b.1
  have key {χ ψ : Cell G} (i : χ.Inside ψ) : ∃ s, (∀ p ∈ χ, p ∈ B s) ∧ ∀ p ∈ B s, p.2.Pos → p ∈ ψ := by
    obtain ⟨δ, d, h⟩ := Cell.inside_iff.1 i
    obtain ⟨K, k, l⟩ := χ.bounded'
    let up (t : ℝ) (p : G × Width) : G × Width := (p.1, fun i => p.2 i + t)
    obtain ⟨s, a, f, b⟩ := (k.closure_of_subset l).elim_finite_subcover_image (b := {b : countableBasis (G × Width) | b.1 ⊆ up (δ / 2) ⁻¹' ψ.carrier})
      (fun b _ => isOpen_of_mem_countableBasis b.2) fun p m => by
        have z : 0 ≤ p.2 := closure_minimal (t := {p : G × Width | 0 ≤ p.2}) (fun _ m i => (χ.pos' m i).le) (isClosed_le continuous_const continuous_snd) m
        obtain ⟨b, x, y, z⟩ := (isBasis_countableBasis _).exists_subset_of_mem_open (a := p) (u := up (δ / 2) ⁻¹' ψ.carrier)
          (ψ.lower' (map_mem_closure (f := up δ) (by fun_prop) m fun _ => h _ _) (fun i => add_pos_of_nonneg_of_pos (z i) (half_pos d)) (by simp [d]))
          (ψ.isOpen'.preimage (by fun_prop))
        exact mem_iUnion₂.2 ⟨⟨b, x⟩, z, y⟩
    refine ⟨f.toFinset, fun p m => by simpa [B] using b (subset_closure m), fun p m z => ?_⟩
    obtain ⟨b, x, y⟩ := mem_iUnion₂.1 m
    exact ψ.lower' (subset_closure (a (f.mem_toFinset.1 x) y)) z (by simp [d])
  let Q (s : _ × _) (φ : Cell G) := (∀ p ∈ B s.1, p.2.Pos → p ∈ φ) ∧ ∀ p ∈ φ, p ∈ B s.2
  refine ⟨range fun s => Classical.epsilon (Q s), countable_range _, fun χ ψ i => ?_⟩
  obtain ⟨δ, d, i⟩ := i.exists_between
  obtain ⟨s, a, b⟩ := key i; obtain ⟨t, x, y⟩ := key (ψ.inside_lower d)
  have q := Classical.epsilon_spec (p := Q (s, t)) ⟨_, b, x⟩
  exact ⟨_, ⟨(s, t), rfl⟩, fun p m => q.1 p (a p m) (χ.pos' m), fun p m => y p (q.2 p m) (Cell.pos' _ m)⟩

theorem Tuple.Within.excess_larger_cell_le {M : Tuple Ω G P ι} (w : M.Within F v) {A C} (o : On M.sitesᶜ C) (l : A ≤ C ⊓ M.space) (i x) {φ ψ : Cell G} (k : φ ≤ ψ) :
    exc A ((M.frame i).K x ψ) ≤ exc A ((M.frame i).K x φ) + G.vol (fun _ => v) ^ (Fintype.card ι - 1) * (ψ.area - φ.area) * (rk C * M.unit) := by
  classical
  obtain ⟨X, u, e, -⟩ := M.exists_rest i
  have s := M.subset_sites i
  have t := (M.frame i).on_space; have a := (M.frame i).on_K x φ; have b := (M.frame i).on_K x ψ
  have r : rk X * (M.frame i).unit ≤ M.unit * G.vol (fun _ => v) ^ (Fintype.card ι - 1) := by
    have := M.rk_space
    rw [e, Indep.rk_inf (by sites), Frame.rk_space, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), ← mul_assoc, ← mul_assoc] at this
    rw [mul_right_cancel₀ (G.vol_pos (M.frame i).width_pos).ne' this]
    refine mul_le_mul_of_nonneg_left ((Finset.prod_le_prod₀ (g := fun _ => G.vol fun _ => v) (fun j _ => (G.vol_pos (M.frame j).width_pos).le)
      fun j _ => ?_).trans (by simp)) M.unit_pos.le
    exact Finset.prod_le_prod₀ (fun a _ => pow_nonneg ((M.frame j).width_pos a).le _) fun a _ => pow_le_pow_left₀ ((M.frame j).width_pos a).le (w.width j a).2 _
  have : exc (A ⊓ (M.frame i).K x φ) ((M.frame i).K x ψ) ≤ exc ((M.frame i).K x φ ⊓ (C ⊓ X)) ((M.frame i).K x ψ) := by
    gcongr exc ?_ _; rw [inf_comm]; exact inf_le_inf_left _ (l.trans (inf_le_inf_left _ (e.trans_le inf_le_left)))
  rw [Cycle.excess_inf_eq_mul_rank a b (by sites), Indep.rk_inf (by sites), excess_eq_rank_sub_rank_inf₂, inf_assoc, ← Frame.K_sup, sup_eq_right.2 k] at this
  replace := this.trans (mul_le_mul_of_nonneg_right ((M.frame i).exc_le x k) (mul_nonneg (rk_nonneg _) (rk_nonneg _)))
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; nlinarith [mul_le_mul_of_nonneg_left r (mul_nonneg (rk_nonneg C) (sub_nonneg.2 (Cell.area_mono k)))]

theorem Sheaf.split_of_dense {D : Set (Cell G)} (d : ∀ χ ψ : Cell G, χ.Inside ψ → ∃ φ ∈ D, χ ≤ φ ∧ φ ≤ ψ)
    (h : ∀ (n : ℕ) (cells : Finset D), Nonempty (Y.Splitting F v (1 / (n + 1)) (cells.map (.subtype _)))) (e : 0 < ε) (cells) :
    Nonempty (Y.Splitting F v ε cells) := by
  classical
  obtain ⟨n, small⟩ := exists_nat_one_div_lt (half_pos e)
  set B := G.vol (fun _ => v) ^ (Fintype.card ι - 1)
  have u := Y.unit_pos
  obtain ⟨δ, p, b⟩ := exists_pos_mul_lt (half_pos e) (|B| * max 1 (rk Y.space / Y.unit))
  have (ψ : Cell G) : ∃ φ : D, φ ≤ ψ ∧ B * (ψ.area - φ.1.area) ≤ |B| * δ := by
    obtain ⟨η, q, l⟩ := ψ.exists_lower_area p
    obtain ⟨φ, m, a, k⟩ := d _ _ (ψ.inside_lower q)
    exact ⟨⟨φ, m⟩, k, mul_le_mul (le_abs_self _) (by linarith [Cell.area_mono a]) (sub_nonneg.2 (Cell.area_mono k)) (abs_nonneg _)⟩
  choose φ l near using this
  obtain ⟨s⟩ := h n (cells.image φ)
  have r := mul_pos s.pos s.M'.unit_pos
  have K (i x ψ) : (s.M.frame i).K x ψ ≤ (s.M.frame i).K x (φ ψ) := inf_eq_right.1 (by rw [← Frame.K_sup, sup_eq_right.2 (l ψ)])
  have m {ψ} (m : ψ ∈ cells) := Finset.mem_map_of_mem (.subtype _) (Finset.mem_image_of_mem φ m)
  refine ⟨{ s with fixes := s.fixes.trans (by gcongr; linarith), local_φ := fun i x ψ k a a' => ?_, local_p := fun i x ψ k a a' => ?_ }⟩
  · grw [s.within.2.excess_larger_cell_le (C := s.C') (by sites [s.lies.2.2.1]) ((s.φ.image_mono inf_le_left).trans s.onto.le) i x (l ψ),
      K i x ψ, s.local_φ i x (φ ψ) (m k) (a.mono (l ψ)) (a'.mono (l ψ)), near ψ, small]
    grw [← le_max_left] at b; nlinarith
  have o := s.apart.space; have := rk_nonneg Y.space
  grw [s.within.2.excess_larger_cell_le (C := s.C' ⊓ Y.space) (by sites [s.lies.2.2.1, s.off'.space]) ((s.p.image_mono inf_le_left).trans
    (s.into.trans (by rw [inf_assoc]; exact inf_le_inf_left _ (Y.null_le ..)))) i x (l ψ), K i x ψ, s.local_p i x (φ ψ) (m k) (a.mono (l ψ)) (a'.mono (l ψ)),
    Indep.rk_inf (by sites [s.lies.2.2.1]), mul_right_comm (rk s.C'), near ψ, small]
  grw [← le_max_right] at b
  rw [mul_right_comm, ← mul_div_assoc, div_lt_iff₀ u] at b; nlinarith

end SteinbergForms

import Gln.GaussianModel.SteinbergForms.Frames.ThickPoints.Equations.SumsTranslates

namespace SteinbergForms.Functions.Family

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Cell Thick Function

variable {G : DimGroup} {Φ : Type} [Group Φ] [TopologicalSpace Φ] {E Fn : Lin} [Tensor E] [Complete E] [Tensor Fn] [Complete Fn]
  {𝓕 : Functions G Φ E Fn} (R : 𝓕.Family) {t T : Width} {ε a : ℝ}

def Holds (t : Width) (ε : ℝ) (q : Eqn Fn) : Prop := ∀ k, ∀ᶠ ψ in G.plateau ((R.τ k).scale * t), (R.ρ k).size q ψ ≤ ε * ψ.area

def Jumps (t : Width) : Prop := ∀ k i, ∀ a > ((R.τ k).scale * t) i, ∃ s ∈ Set.Ioo 0 a, ∀ c ∈ Set.Ioo (0 : ℝ) 1, ∀ δ > 0, ∃ r > 0,
  ∃ q, R.Holds (c • t) (δ * r) q ∧ ∃ᶠ ψ in G.rod i s, r * exc ⊤ q.A ≤ (R.v k).acts ψ (R.emb k q.Y) (R.emb k q.A)

theorem exists_holds (p : t.Pos) (e : 0 < ε) : ∃ c ∈ Set.Ioo (0 : ℝ) 1, ∀ q, R.Holds (c • t) (ε / 2) q → R.Holds t ε q := by
  obtain ⟨c, ⟨c0, near⟩, (c1 : c < 1)⟩ := ((((eventually_gt_nhds one_pos).and (((continuous_pow (2 * G.m)).tendsto' (1 : ℝ) 1 (one_pow _)).eventually_const_le
    (sub_lt_self _ (half_pos e)))).filter_mono nhdsWithin_le_nhds).and (eventually_mem_nhdsWithin (s := Set.Iio 1))).exists
  refine ⟨c, ⟨c0, c1⟩, fun q h j => ?_⟩
  replace h := h j
  rw [mul_smul_comm] at h
  filter_upwards [(tendsto_scale_plateau (s := fun _ => c) fun _ => c0).eventually h, (R.ρ j).S.plateau_isCell ((R.τ j).scale_pos.mul p)] with ψ x cell
  have l : (fun _ => c : Width) • ψ ≤ ψ := (scale_le_scale (t := 1) (fun _ => c1.le) ψ).trans (by simp)
  have := cell.pos
  linear_combination ((R.ρ j).size_mono q cell.1 l).2 + x + ε / 2 * area_mono l - area_scale (fun _ => c0) ψ + ψ.area * (near - G.vol_const c)

variable {R} (h : R.Jumps t) (pt : t.Pos) {k : R.I} (iso : (R.v k).Isotropic) {𝒱 : Ultrafilter (Profile G)} (flat : ↑𝒱 ≤ SteinbergRankThree.plateau G 1)
include h pt iso flat

theorem Jumps.round {i} (p : T.Pos) (lo : ((R.τ k).scale * t) i < a) (hi : a < T i) (e : 0 < ε) : ∃ q, R.Holds t ε q ∧ ∀ᶠ f in 𝒱,
    (G.vol T - G.vol (update T i a) - ε) * (cube f).area ≤ (R.ρ k).size q (T • cube f) - (R.ρ k).size q (update T i a • cube f) := by
  obtain ⟨s, ⟨s0, sa⟩, h⟩ := h k i a lo
  obtain ⟨c, c0, iso⟩ := iso p s0 sa hi
  obtain ⟨b, inside, widen⟩ := R.exists_holds pt e
  obtain ⟨x, x0, large⟩ := exists_pos_lt_mul (by positivity : 0 < c * ε / 2) (G.vol T)
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt (half_pos e) (x + 1)
  obtain ⟨r, r0, q, holds, fails⟩ := h b inside δ d
  have r1 : r ≤ 1 := by
    obtain ⟨ψ, l, e⟩ := (fails.and_eventually (eventually_bind.2 (eventually_nhdsWithin_of_forall fun _ z =>
      (R.ρ k).S.plateau_isCell fun _ => by rw [update_apply]; split <;> assumption))).exists
    exact (mul_le_iff_le_one_left q.pos).1 (by simpa only [excess_top_embedding] using l.trans ((R.v k).acts_le_excess e ((R.ρ k).mem _) (Class.top _) le_top))
  obtain ⟨n, big, few⟩ : ∃ n : ℕ, x ≤ n * r ∧ n * r ≤ x + 1 :=
    ⟨_, (div_le_iff₀ r0).1 (Nat.le_ceil _), by grw [Nat.ceil_lt_add_one (by positivity), add_one_mul, div_mul_cancel₀ _ r0.ne', r1]⟩
  replace big : G.vol T < n * (c * r * ε / 2) := by linear_combination large + c * ε / 2 * big
  replace small : n * (δ * r) < ε / 2 := by linear_combination small + δ * few
  have pos j := (R.τ j).scale_pos.mul (pt.smul inside.1)
  have cell := (eventually_plateau.1 ((R.ρ k).S.plateau_isCell p)).filter_mono flat
  have main (n : ℕ) : ∃ q, R.Holds (b • t) (n * (δ * r)) q ∧ ∀ᶠ f in 𝒱, n * (c * r * ε / 2) * (cube f).area ≤ (R.ρ k).size q (T • cube f) ∨
      (G.vol T - G.vol (update T i a) - ε) * (cube f).area ≤ (R.ρ k).size q (T • cube f) - (R.ρ k).size q (update T i a • cube f) := by
    induction n with
    | zero => exact (Eqn.exists_zero 𝓕).imp fun q z => ⟨fun j => (plateau_support (R.ρ j).S.nhd_mem).mono fun _ s => by simp [z _ _ s],
        cell.mono fun _ s => by simp [z _ _ s.1]⟩
    | succ n ih =>
      obtain ⟨q', holds', ih⟩ := ih
      obtain ⟨Z, z, y, b⟩ := Sys.exists_sites q.Y q.A
      obtain ⟨g, y', b'⟩ := SteinbergRankThree.Equations.exists_copy q'.Y q'.A z
      have := q.pos; have := q'.pos; have := G.vol_pos p
      obtain ⟨u, -, iso⟩ := iso ((R.ρ k).mem _) ((R.ρ k).mem _) ((R.ρ k).mem _) ((R.ρ k).mem _) ((R.emb k).on y) ((R.emb k).on b) ((R.emb k).on y')
        ((R.emb k).on b') (by positivity) fails (c * r * ε / 2 / G.vol T * (exc ⊤ q.A * exc ⊤ q'.A)) (by positivity) 𝒱 flat
      simp only [(R.ρ k).act_emb, ← Hom.map_sup] at iso
      generalize (R.ρ k).aut.symm u = u at iso
      obtain ⟨w, sum, eY, eA⟩ := (q.map (𝓕.translate u)).exists_sum_on 𝓕 q' (SitedFieldEmbedding.on _ y) (SitedFieldEmbedding.on _ b) y' b'
      refine ⟨w, fun j => ?_, ?_⟩
      · filter_upwards [holds' j, plateau_support (R.ρ j).S.nhd_mem, ((R.ρ j).plateau_size_le (q.map (𝓕.translate u)) (pos j)).2 (by
          simpa [(R.ρ j).emb_translate] using (R.v j).plateau_translate (pos j) ((R.ρ j).mem _) ((R.ρ j).mem _) ((R.ρ j).aut u)
            (((R.ρ j).plateau_size_le q (pos j)).1 (holds j)) : ∀ᶠ _ in _, _ ≤ δ * r * _)] with ψ x s y
        push_cast; linarith [sum.le _ s]
      filter_upwards [iso, ih, cell] with f iso ih cell
      refine or_iff_not_imp_right.2 fun deep => ?_
      replace deep := (sum.right _ cell.1 (scale_le_scale (update_le_self_iff.2 hi.le) _)).trans_lt (not_le.1 deep)
      replace ih := ih.resolve_right deep.not_ge
      have top : exc ⊤ (perm g q'.A) = exc ⊤ q'.A := by simp [exc]
      have up : Width.Pos (update T i a) := fun j => by rw [update_apply]; split; exacts [s0.trans sa, p j]
      have ratio : (a / T i) ^ G.m = G.vol (update T i a) / G.vol T := by
        have := p 0; have := p 1
        obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
        all_goals simp [DimGroup.vol, div_pow, field]
      have cell' : (R.ρ k).S.IsCell (update T i a • cube f) := by simpa only [inv_scale p] using (cell.scale p.inv).scale up
      simp only [Variety.Var.deep, Variety.Var.leaves, excess_top_embedding, Realisation.size, area_scale p, area_scale up, eY, eA, Eqn.map_Y, Eqn.map_A, ratio,
        SteinbergRankThree.Equations.excess_top_sum_eq_mul ((𝓕.translate u).on b) b', top] at iso deep ih ⊢
      rw [(R.emb k).map_perm, (R.emb k).map_perm, (R.v k).acts_perm cell ((R.ρ k).mem _), (R.v k).acts_perm cell' ((R.ρ k).mem _)] at iso
      have := (cube f).area_nonneg
      push_cast
      linear_combination (norm := (apply le_of_eq; field)) ih + c * r * deep.le + G.vol T * (cube f).area / (exc ⊤ q.A * exc ⊤ q'.A) * iso
  obtain ⟨q, holds, h⟩ := main n
  refine ⟨q, widen q fun j => (holds j).mono fun ψ l => l.trans (mul_le_mul_of_nonneg_right small.le ψ.area_nonneg), ?_⟩
  filter_upwards [h, cell] with f h cell
  have l := ((R.ρ k).size_mono q cell.1 (Cell.zero_le _)).2
  have z := pos_of_mul_pos_right (area_scale p _ ▸ cell.pos) (G.vol_pos p).le
  simp [area_scale p] at l
  exact h.resolve_left (not_le.2 (l.trans_lt (by gcongr)))

theorem Jumps.exists_ideal (l : ∀ i, ((R.τ k).scale * t) i < T i) (e : 0 < ε) : ∃ q, R.Holds t ε q ∧ ∀ᶠ f in 𝒱,
    (G.vol T - G.vol ((R.τ k).scale * t) - ε) * (cube f).area ≤ (R.ρ k).size q (T • cube f) := by
  have d : 0 < ε / 3 := by positivity
  have pos := (R.τ k).scale_pos.mul pt
  have p := pos.mono (l · |>.le)
  obtain ⟨s, lo, hi, near⟩ : ∃ s : Width, (∀ i, ((R.τ k).scale * t) i < s i) ∧ (∀ i, s i < T i) ∧ G.vol s ≤ G.vol ((R.τ k).scale * t) + ε / 3 := by
    generalize (R.τ k).scale * t = t at l
    have c := (by fun_prop : Continuous fun b : ℝ => t + fun _ => b).tendsto' 0 t (add_zero t)
    obtain ⟨b, z, h⟩ := ((eventually_all.2 fun i => (tendsto_pi_nhds.1 c i).eventually_lt_const (l i)).and
      (((G.continuous_vol.tendsto t).comp c).eventually_le_const (lt_add_of_pos_right _ d))).exists_gt
    exact ⟨_, fun _ => lt_add_of_pos_right _ z, h⟩
  have le : update T 0 (s 0) ≤ T := update_le_self_iff.2 (hi 0).le
  obtain ⟨q, a, b⟩ := h.round pt iso flat p (lo 0) (hi 0) d
  obtain ⟨q', a', b'⟩ := h.round pt iso flat (T := update T 0 (s 0)) (Fin.forall_fin_two.2 ⟨(pos 0).trans (lo 0), p 1⟩) (lo 1) (hi 1) d
  rw [show update (update T 0 (s 0)) 1 (s 1) = s from funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)] at b'
  obtain ⟨r, sum⟩ := q.exists_sum 𝓕 q'
  refine ⟨r, fun j => ?_, ?_⟩
  · filter_upwards [a j, a' j, plateau_support (R.ρ j).S.nhd_mem] with ψ x y s
    linarith [sum.le _ s, mul_nonneg e.le ψ.area_nonneg]
  · filter_upwards [b, b', flat <| eventually_plateau.1 (plateau_support (t := T) (R.ρ k).S.nhd_mem)] with f x y s
    linarith [sum.left _ s (scale_le_scale le _), sum.right _ ((supp_subset (scale_le_scale le _)).trans s) (Cell.zero_le _),
      ((R.ρ k).size_mono q' ((supp_subset (scale_le_scale (hi · |>.le) _)).trans s) (Cell.zero_le _)).1, (R.ρ k).size_zero r,
      mul_le_mul_of_nonneg_right near (cube f).area_nonneg]

end SteinbergForms.Functions.Family

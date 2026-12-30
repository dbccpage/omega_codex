import Gln.Reciprocity.FontaineMazur.DeRham.Integrality.GraphPairing

noncomputable section

open Finset Filter Real FontaineMazurTheory.Traces CatZeroCone EuclideanCone
open scoped RealInnerProductSpace BigOperators NNReal

namespace FontaineMazurTheory.DeRham.Integral

variable {A B : Type} [Finite A] [Nonempty A] [Finite B] [Nonempty B] {M : Model} {e e' ν b : ℝ}

theorem isFibre_sum {σ : ∀ p, M.Place p → Equiv.Perm A} {σ' : ∀ p, M.Place p → Equiv.Perm B} {η η' h h'}
    (F : M.IsFibre σ η e ν h) (F' : M.IsFibre σ' η' e' ν h') :
    M.IsFibre (fun p v => (σ p v).prodCongr (σ' p v)) (fun X => M.sum (η X) (η' X)) (e + e') ν (M.sum h h') := by
  obtain ⟨pos, ⟨_, height⟩, δ, hδ, near⟩ := F
  obtain ⟨-, ⟨_, height'⟩, δ', hδ', near'⟩ := F'
  refine ⟨pos, ⟨_, M.height_sum height height'⟩, _, lt_min hδ hδ', ?_⟩
  filter_upwards [near, near'] with p near near' prime
  grw [← near prime, ← near' prime, ← expect_add_distrib]
  refine expect_le_expect fun v _ => le_trans ?_ (add_le_add
    (M.atDepth_dis_mono v (lt_min hδ hδ') (min_le_left ..) ..) (M.atDepth_dis_mono v (lt_min hδ hδ') (min_le_right ..) ..))
  refine (abs_le_of_sq_le_sq' ?_ (add_nonneg (Points.Pairing.inducedDist_nonneg ..) (Points.Pairing.inducedDist_nonneg ..))).2
  rw [M.relabel_prodCongr, Points.Pairing.dis_sum_sum_sq]
  exact pow_add_pow_le (Points.Pairing.inducedDist_nonneg ..) (Points.Pairing.inducedDist_nonneg ..) two_ne_zero

theorem isFibre_const {y : M.Point B} (height : M.HeightLE y 0) (pos : 0 < ν) :
    M.IsFibre (fun _ _ => 1) (fun _ => y) 0 ν y := ⟨pos, ⟨_, height⟩, 1, one_pos, by simp⟩

theorem isFibre_smul {σ : ∀ p, M.Place p → Equiv.Perm A} {η η' h} (F : M.IsFibre σ η e ν h) {a : ℝ≥0} (ha : 0 < a)
    (eq : ∀ X > 0, η' X = a • η X) (le : a * e ≤ e') : M.IsFibre σ η' e' ν (a • h) := by
  obtain ⟨pos, ⟨_, height⟩, δ, hδ, near⟩ := F
  refine ⟨pos, ⟨_, M.height_smul height a⟩, δ / a, by positivity, near.mono fun p near prime => ?_⟩
  have := prime.pos
  simp only [eq (p * ν) (by positivity), M.relabel_smul, M.atDepth_dis_smul, ← mul_expect]
  grw [mul_div_cancel₀ _ (by positivity), near prime, le]

theorem inner_le_of_move {σ : ∀ p, M.Place p → Equiv.Perm A} {η h} (F : M.IsFibre σ η e ν h) {τ : Equiv.Perm A}
    (comm : ∀ p v a, σ p v (τ a) = τ (σ p v a)) (moved : ∀ X > 0, M.move τ (η X) ≤ e') {u : M.Point A}
    (hu : M.HeightLE u 0) : ⟪h, u⟫ ≤ ⟪h, M.relabel τ u⟫ + ‖u‖ * (2 * e + e') := by
  obtain ⟨pos, ⟨_, height⟩, δ, hδ, near⟩ := F
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨p, prime, near, generic⟩ := ((Nat.frequently_atTop_iff_infinite.2 Nat.infinite_setOf_prime).and_eventually
    (near.and (M.eventually_pair_le hδ (M.height_relabel hu τ) height hε))).exists
  have := prime.pos
  have u0 := EuclideanCone.norm_nonneg u
  have key : ⟪u, h⟫ - ‖u‖ * e' ≤ 𝔼 v, ((M.atDepth v δ).pair (M.relabel τ u) h +
      2 * ‖u‖ * (M.atDepth v δ).dis (η (p * ν)) (M.relabel (σ p v) h)) := le_expect univ_nonempty fun v _ => by
    have change (u) := abs_le.1 ((M.atDepth v δ).abs_pair_sub_le_norm_mul_pairingDist (M.relabel (σ p v) u) (η (p * ν)) (M.relabel (σ p v) h))
    have h₃ := Boxes.pair_sub_right (M.atDepth v δ) (M.relabel τ (M.relabel (σ p v) u)) (M.relabel τ (η (p * ν))) (η (p * ν))
    simp only [Points.Pairing.pair_relabel, Points.norm_relabel] at change h₃
    have h₂ := (change (M.relabel τ u)).2
    rw [Boxes.relabel_comm (comm p v), M.norm_relabel] at h₂
    grw [← Points.move, moved _ (by positivity)] at h₃
    linarith [(change u).1, (M.atDepth v δ).inner_le_pair u h]
  grw [expect_add_distrib, ← mul_expect, near prime, generic] at key
  simp only [EuclideanCone.inner_comm h]
  linarith

variable {Ω Ω' : Type} [AddCommGroup Ω] [Finite Ω] [AddCommGroup Ω'] [Finite Ω']

theorem inner_graph_le_of_fibres {σ : ∀ p, M.Place p → Equiv.Perm Ω} {σ' : ∀ p, M.Place p → Equiv.Perm Ω'}
    {x h : M.Point Ω} {x' h' : M.Point Ω'} (hb : 0 < b) (F : M.IsFibre σ (M.eta σ x 1 b) e ν h)
    (F' : M.IsFibre σ' (M.eta σ' x' 1 b) e ν h') {T : Ω' → Ω}
    (comm : ∀ p v ω ω', σ p v (ω + T ω') = σ p v ω + T (σ' p v ω')) (moved : M.move (shearBy T) (M.sum x x') ≤ e')
    {y : M.Point B} (height : M.HeightLE y 0) {f : B → Ω} {f' : B → Ω'} {k : ℝ}
    (carry : √(logRange fun a : Ω' × B => T a.1 - T (a.1 - f' a.2) - f a.2) ≤ k) :
    ⟪M.sum h' y, graph M.toPoints f'⟫ ≤ ⟪M.sum h y, graph M.toPoints f⟫ +
      √(log (Nat.card B)) * (4 * e + 4 * e') + (‖h‖ + ‖h'‖ + ‖y‖) * (2 * k) := by
  have commute (p v a) : (σ p v).prodCongr (σ' p v) (shearBy T a) = shearBy T ((σ p v).prodCongr (σ' p v) a) :=
    Prod.ext (comm ..) rfl
  have main := inner_le_of_move (isFibre_sum (isFibre_sum F F') (isFibre_const height F.pos))
    (τ := (shearBy T).prodCongr (.refl B)) (e' := 4 * e') (fun p v a => Prod.ext (commute p v a.1) rfl) (fun X hX => by
      have bary := (M.isBarycentre_eta σ x 1 hb hX).sum (M.isBarycentre_eta σ' x' 1 hb hX)
      rw [Boxes.move_sum_left]
      refine ((bary.relabel _).dist_le bary).trans ((M.integral_le fun p _ v => ?_).trans
        (mul_le_mul_of_nonneg_right (Window.weight_le_four le_rfl hX) (dist_nonneg.trans moved)))
      rwa [← M.relabel_prodCongr, ← Boxes.relabel_comm (commute p v), M.dist_relabel])
    (height_graph M fun e => (0, f' e))
  rw [inner_graph_comm, inner_graph_zero, norm_graph] at main
  have near : dist (M.relabel ((shearBy T).prodCongr (.refl B)) (graph M.toPoints fun e => (0, f' e)))
      (graph M.toPoints fun e => (f e, f' e)) ≤ 2 * k := by
    rw [graph, graph, M.noise_relabel_infoSubWhole, M.noise_dist_infoSubWhole]
    refine dist_info_le _ ((isFrame_graph fun e => ((0 : Ω), f' e)).left.comp_equiv _)
      (isFrame_graph fun e => (f e, f' e)).left (fun a => T a.1.2 - T (a.1.2 - f' a.2) - f a.2)
      (by rwa [← logRange_comp (f := fun a : (Ω × Ω') × B => (a.1.2, a.2)) fun a => ⟨((0, a.1), a.2), rfl⟩] at carry)
      fun ⟨⟨a, a'⟩, s⟩ ⟨⟨c, c'⟩, t⟩ h => ?_
    simp only [Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_apply, shearBy_symm_apply, Prod.mk_sub_mk,
      Prod.mk.injEq, Equiv.refl_symm, Equiv.refl_apply, and_congr_left_iff] at h ⊢
    intro same
    rw [same] at h
    exact Points.eq_iff_eq_of_sub_eq (by linear_combination (norm := abel) -h)
  have k0 := (sqrt_nonneg _).trans carry
  have := (Boxes.pair_sub_right M.innerPairing (M.sum (M.sum h h') y) _ _).trans
    (mul_le_mul_of_nonneg_left near (EuclideanCone.norm_nonneg _))
  simp only [Points.innerPairing_pair] at this
  grw [M.norm_sum_le, M.norm_sum_le] at this
  linarith [inner_graph_le M h h' y f f']

end FontaineMazurTheory.DeRham.Integral

import Gln.Reciprocity.FontaineMazur.Boxes.Reading.RoundingStability
import Gln.Reciprocity.FontaineMazur.Boxes.Reading.Projection

noncomputable section

open Real Filter Topology Function CatZeroCone EuclideanCone FontaineMazurTheory.Boxes
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory

open Traces

variable {B : Boxes.Base} {Ω Ω' D α β : Type} [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω'] [Finite D]
  [Nonempty D] {t n N : ℕ} {ξ ξ' : Ω → B.Torus} {Z : Ω → α} {W : Ω → β} {ε r : ℝ} {F : Finset B.Torus}

namespace Boxes

theorem Fills.isIndependent_shift (h : Fills t ξ) (δ : D → B.Torus) :
    IsIndependent (fun x : Ω × D => B.round t (ξ x.1 + δ x.2)) Prod.snd :=
  (fillsGiven_snd (ζ := fun x : Ω × D => ξ x.1 + δ x.2) fun d => h.add_const (δ d)).isIndependent isUniform_snd

theorem Fills.logRange_shift (h : Fills t ξ) (δ : D → B.Torus) :
    logRange (fun x : Ω × D => (B.round t (ξ x.1 + δ x.2), x.2)) = t * B.unit + log (Nat.card D) := by
  rw [(h.isIndependent_shift δ).logRange_pair, (h.add_snd δ).logRange_round,
    logRange_of_surjective Prod.snd_surjective]

theorem Fills.fst_add {δ : D → B.Torus} (h : Fills n δ) (ξ : Ω → B.Torus) :
    Fills n fun x : Ω × D => ξ x.1 + δ x.2 :=
  (fillsGiven_fst fun x => by simpa only [add_comm] using h.add_const (ξ x)).fills

variable (B) in
theorem Base.fills_digits (n : ℕ) : Fills n (B.read n (.id : B.Adic →ₗ[B.Adic] B.Adic)) :=
  fills_read surjective_id le_rfl

variable (B) in
theorem Base.exists_digits (n : ℕ) : ∃ g : B.Torus → B.Digits n, ∀ x, B.read n .id (g x) = B.round n x :=
  Classical.axiomOfChoice fun x => B.exists_read_eq surjective_id (B.smul_round n x)

theorem FillsGiven.isIndependent_shift (h : FillsGiven t ξ Z) (hZ : IsUniform Z) (δ : D → B.Torus) :
    IsIndependent (fun x : Ω × D => (B.round t (ξ x.1 + δ x.2), x.2)) fun x => Z x.1 := by
  have given : FillsGiven t (fun x : Ω × D => ξ x.1 + δ x.2) fun x => (Z x.1, x.2) := fun a ha =>
    (h a ha).elim fun σ hσ => ⟨σ.prodCongr (.refl D), fun x => by simp [hσ, add_right_comm]⟩
  have indep := given.isIndependent (hZ.prodMap isUniform_id)
  exact ⟨fun x y => (indep.exists_pair x (y.1, x.2)).imp (by grind), indep.pair.congr (by grind)⟩

end Boxes

namespace Traces.Points

variable (P : Points)

theorem dist_info_le_modulus (hZ : IsUniform Z) (hW : IsUniform W) (fine : Fills n ξ) (le : t ≤ n)
    (ξ' : Ω → B.Torus) (near : ∀ x, B.len t (ξ x - ξ' x) ≤ ε)
    (same : ∀ x y, (B.round t (ξ x) = B.round t (ξ y) ↔ B.round t (ξ' x) = B.round t (ξ' y)) →
      (Z x = Z y ↔ W x = W y)) :
    dist (P.info Z) (P.info W) ≤ B.modulus (ε + B.radius / 2 ^ (n - t)) :=
  have := Fintype.ofFinite Ω
  le_sqrt_of_sq_le (le_trans (P.dist_info_sq_le_entropy hZ hW _ fun x y h => same x y (eq_iff_eq_of_sub_eq h))
    (B.exists_holder.choose_spec.2 fine le near))

theorem dist_info_sq_le_carry (hZ : IsUniform Z) (hW : IsUniform W) (ξ ξ' : Ω → B.Torus) (hr : 0 ≤ r)
    (few : ∀ x, ∃ y ∈ F, B.len t (ξ x - ξ' x - y) ≤ 8 * (1 + r) * B.radius)
    (same : ∀ x y, (B.round t (ξ x) = B.round t (ξ y) ↔ B.round t (ξ' x) = B.round t (ξ' y)) →
      (Z x = Z y ↔ W x = W y)) :
    100 * dist (P.info Z) (P.info W) ^ 2 ≤ B.carry * (log (2 + r) + log F.card) := by
  refine le_trans ?_ (B.exists_carry.choose_spec.2 (t := t) (F := F)
    (c := fun x => B.round t (ξ x) - B.round t (ξ' x)) hr (by simp [smul_sub]) fun x =>
      (few x).imp fun y hy => ⟨hy.1, (B.len_round_sub_round_le ..).trans (by nlinarith [hy.2, B.radius_pos])⟩)
  linarith [P.dist_info_sq_le hZ hW (fun x => B.round t (ξ x) - B.round t (ξ' x))
    fun x y h => same x y (eq_iff_eq_of_sub_eq h)]

theorem dist_info_shift_le (h : Fills t ξ) (h' : Fills t ξ') (near : ∀ x, B.len t (ξ x - ξ' x) ≤ ε) (le : t ≤ n) :
    dist (P.info fun x : Ω × B.Digits n => (B.round t (ξ x.1 + B.read n .id x.2), x.2))
      (P.info fun x => (B.round t (ξ' x.1 + B.read n .id x.2), x.2)) ≤
      B.modulus (ε + B.radius / 2 ^ (n - t)) :=
  P.dist_info_le_modulus (h.isIndependent_shift _).pair (h'.isIndependent_shift _).pair
    ((B.fills_digits n).fst_add ξ) le (fun x => ξ' x.1 + B.read n .id x.2) (fun x => by simpa using near x.1)
    fun x y h => by simp only [Prod.mk.injEq, h]

variable [P.Descends]

theorem dist_shiftedReading_le (h : Fills t ξ) (le : t ≤ n) (le' : n ≤ N) :
    dist (P.shiftedReading t N ξ) (P.shiftedReading t n ξ) ≤
      B.modulus (B.radius / 2 ^ (n - t) + B.radius / 2 ^ (N - t)) := by
  obtain ⟨e, he⟩ : ∃ e : B.Digits n × B.Digits (N - n) ≃ B.Digits N,
      ∀ x, B.round n (B.read N .id (e x)) = B.read n .id x.1 := by
    obtain ⟨g, hg⟩ := B.exists_digits n
    refine ⟨(Equiv.prodCongrLeft fun d : B.Digits (N - n) =>
      Equiv.subRight (g (B.read N .id (Submodule.Quotient.mk d.out)))).trans (B.join _ le'), fun ⟨x, d⟩ => ?_⟩
    rw [Equiv.trans_apply, Equiv.prodCongrLeft_apply, B.join_apply, map_add, B.read_levelChange₃ le', add_comm,
      B.round_add _ (B.smul_read _), Equiv.subRight_apply, map_sub, hg, add_sub_cancel]
  have eq : P.shiftedReading t n ξ = P.proj (P.info fun x : Ω × B.Digits N =>
      (B.round t (ξ x.1 + B.round n (B.read N .id x.2)), x.2)) := by
    rw [← P.proj_info_comp_equiv e, shiftedReading,
      ← P.proj_info_pair_snd (D' := B.Digits (N - n)) (h.isIndependent_shift _).pair]
    exact congrArg _ (P.info_congr fun x y => by simp only [he, Prod.ext_iff, e.injective.eq_iff, and_assoc])
  rw [eq]
  exact (P.dist_proj_le ..).trans (P.dist_info_le_modulus (h.isIndependent_shift _).pair
    (h.isIndependent_shift fun d : B.Digits N => B.round n (B.read N .id d)).pair
    ((B.fills_digits N).fst_add ξ) (le.trans le') (fun x => ξ x.1 + B.round n (B.read N .id x.2))
    (fun x => by simpa using B.len_sub_round_le_div le _) fun x y h => by simp only [Prod.mk.injEq, h])

theorem tendsto_shiftedReading (h : Fills t ξ) :
    Tendsto (fun n => P.shiftedReading t n ξ) atTop (𝓝 (P.reading t ξ)) := by
  rw [reading_def]
  refine CauchySeq.tendsto_limUnder (Metric.cauchySeq_iff'.2 fun ε pos => ?_)
  obtain ⟨n, le, small⟩ := ((eventually_ge_atTop t).and
    ((B.tendsto_modulus₂ t 0).eventually_lt_const (B.modulus_zero ▸ pos))).exists
  refine ⟨n, fun N le' => ((P.dist_shiftedReading_le h le le').trans ?_).trans_lt small⟩
  have := B.radius_pos
  rw [zero_add]; gcongr; norm_num

theorem dist_reading_shiftedReading_le (h : Fills t ξ) (le : t ≤ n) :
    dist (P.reading t ξ) (P.shiftedReading t n ξ) ≤ B.error (n - t) :=
  le_of_tendsto_of_tendsto ((P.tendsto_shiftedReading h).dist tendsto_const_nhds) (B.tendsto_modulus t _)
    ((eventually_ge_atTop n).mono fun _ => P.dist_shiftedReading_le h le)

theorem le_inner_reading_of_forall_le (h : Fills t ξ) {y : P.Point Ω} (le : ∀ n,
    r ≤ ⟪P.sum y 0, P.info fun x : Ω × B.Digits n => (B.round t (ξ x.1 + B.read n .id x.2), x.2)⟫) :
    r ≤ ⟪y, P.reading t ξ⟫ :=
  ge_of_tendsto' (tendsto_const_nhds.coneInner (P.tendsto_shiftedReading h))
    fun n => (le n).trans (P.inner_le_inner_proj ..)

theorem le_inner_info_round_reading (h : Fills t ξ) :
    t * B.unit - B.carry * log 2 / 200 ≤ ⟪P.info fun x => B.round t (ξ x), P.reading t ξ⟫ := by
  refine P.le_inner_reading_of_forall_le h fun n => ?_
  have h₁ := h.comp_fst (Ω' := B.Digits n)
  have h₂ := h.add_snd fun d : B.Digits n => B.read n .id d - B.round t (B.read n .id d)
  have near := P.dist_info_sq_le_carry (t := t) (F := {0}) h₂.isUniform_round h₁.isUniform_round _ _ le_rfl
    (fun x => ⟨0, by simp, by
      rw [sub_zero, add_sub_cancel_left]
      exact (B.len_sub_round_le ..).trans (by linarith [B.radius_pos])⟩) fun _ _ => id
  rw [dist_comm, dist_sq_eq, P.norm_info_sq h₁.isUniform_round, P.norm_info_sq h₂.isUniform_round,
    h₁.logRange_round, h₂.logRange_round, Finset.card_singleton, Nat.cast_one, log_one, add_zero, add_zero] at near
  rw [← info_comp_fst]
  refine le_trans (by linarith) (P.inner_info_mono _ (h.isIndependent_shift _).pair
    (U := fun x : Ω × B.Digits n => B.round t (ξ x.1 + (B.read n .id x.2 - B.round t (B.read n .id x.2))))
    fun x y eq => ?_)
  have sub (a b : B.Torus) : B.round t (a + (b - B.round t b)) = B.round t (a + b) - B.round t b := by
    rw [eq_sub_iff_add_eq, ← B.round_add _ (B.smul_round t b), add_assoc, sub_add_cancel]
  dsimp only
  rw [sub, sub, (Prod.mk.inj eq).1, (Prod.mk.inj eq).2]

theorem dist_relabel_sum_proj_le (h : Fills t ξ) {V : Ω' × D → α} (hV : IsUniform V) (e : Equiv.Perm (Ω × Ω'))
    (k : α → B.Torus) (near : ∀ x d, B.len t (ξ (e x).1 - ξ x.1 - k (V (x.2, d))) ≤ ε) (snd : ∀ x, (e x).2 = x.2) :
    dist (P.relabel e (P.sum (P.reading t ξ) (P.proj (P.info V)))) (P.sum (P.reading t ξ) (P.proj (P.info V))) ≤
      B.modulus ε := by
  have lim := ((Isometry.of_dist_eq fun x y : P.Point Ω =>
    P.dist_sum_left x y (P.proj (P.info V))).continuous.tendsto _).comp (P.tendsto_shiftedReading h)
  refine le_of_tendsto_of_tendsto ((((P.isConeEmbedding_relabel e).isometry.continuous.tendsto _).comp lim).dist lim)
    (B.tendsto_modulus₂ t ε) ((eventually_ge_atTop t).mono fun n le => ?_)
  obtain ⟨g, hg⟩ := B.exists_digits n
  let σ (x : Ω × Ω') : Equiv.Perm (B.Digits n × D) := .prodCongrLeft fun d => .addRight (g (k (V (x.2, d))))
  have hσ (x d) : σ x d = (d.1 + g (k (V (x.2, d.2))), d.2) := rfl
  have first := (h.isIndependent_shift (B.read n (.id : B.Adic →ₗ[B.Adic] B.Adic))).pair
  have uniform := (first.prodMap hV).comp_equiv (Equiv.prodProdProdComm Ω Ω' (B.Digits n) D)
  dsimp only [comp_apply]
  rw [← P.dist_relabel e.symm, relabel_symm_relabel, shiftedReading, P.sum_proj_info first hV, relabel_proj_info,
    ← P.proj_info_comp_perm σ, dist_comm]
  refine (P.dist_proj_le ..).trans (P.dist_info_le_modulus ?_ ?_
    ((B.fills_digits n).comp_fst.fst_add fun x => ξ (e x).1) le (fun x => ξ x.1.1 + B.read n .id (σ x.1 x.2).1)
    (fun x => ?_) fun x y h => ?_)
  · exact uniform.comp_equiv (e.prodCongr (.refl _))
  · exact uniform.comp_equiv (.prodCongrRight σ)
  · refine le_trans (le_of_eq (congrArg _ ?_)) ((B.len_add_le ..).trans
      (add_le_add (near x.1 x.2.2) (B.len_sub_round_le_div le (k (V (x.1.2, x.2.2))))))
    simp only [hσ, map_add, hg]; abel
  · simp only [Equiv.symm_symm, Prod.mk.injEq, h, snd]
    exact and_congr_left fun eq => and_congr_right' (by simp only [hσ, eq, add_left_inj])

theorem dist_reading_add_coneAdd_le_sqrt (h : FillsGiven t ξ Z) (hZ : IsUniform Z) (k : α → B.Torus) :
    dist ((P.reading t fun x => ξ x + k (Z x)) ∔ P.info Z) (P.reading t ξ ∔ P.info Z) ≤
      √(2 * ⟪P.info Z, P.reading t fun x => ξ x + k (Z x)⟫) + √(2 * ⟪P.info Z, P.reading t ξ⟫) := by
  have cont : Continuous fun x : P.Point Ω × P.Point Ω =>
      dist (x.1 ∔ P.info Z) (x.2 ∔ P.info Z) - (√(2 * ⟪P.info Z, x.1⟫) + √(2 * ⟪P.info Z, x.2⟫)) := by fun_prop
  rw [← sub_nonpos, ← B.modulus_zero]
  refine le_of_tendsto_of_tendsto ((cont.tendsto _).comp ((P.tendsto_shiftedReading (h.add k).fills).prodMk_nhds
    (P.tendsto_shiftedReading h.fills))) (B.tendsto_modulus₂ t 0) ((eventually_ge_atTop t).mono fun n le => ?_)
  let side (ζ : Ω → B.Torus) : P.Point Ω :=
    P.proj (P.info fun x : Ω × B.Digits n => ((B.round t (ζ x.1 + B.read n .id x.2), x.2), Z x.1))
  have close {ζ} (h : FillsGiven t ζ Z) :
      dist (side ζ) (P.shiftedReading t n ζ ∔ P.info Z) ≤ √(2 * ⟪P.info Z, P.shiftedReading t n ζ⟫) := by
    dsimp only [side]
    rw [P.info_pair (h.isIndependent_shift hZ _), P.info_comp_fst Z]
    exact P.dist_proj_coneAdd_le (P.info_comp_fst (Ω' := B.Digits n) Z ▸ P.inner_info_nonneg ..)
  have same : dist (side fun x => ξ x + k (Z x)) (side ξ) ≤
      B.modulus (0 + B.radius / 2 ^ (n - t) + B.radius / 2 ^ (n - t)) := by
    obtain ⟨g, hg⟩ := B.exists_digits n
    rw [dist_comm]
    dsimp only [side]
    rw [← P.proj_info_comp_perm fun x => Equiv.addRight (g (k (Z x))), dist_comm]
    refine (P.dist_proj_le ..).trans (P.dist_info_le_modulus ((h.add k).isIndependent_shift hZ _).pair ?_
      ((B.fills_digits n).fst_add fun x => ξ x + k (Z x)) le (fun x => ξ x.1 + B.read n .id (x.2 + g (k (Z x.1))))
      (fun x => ?_) fun x y h => ?_)
    · exact (h.isIndependent_shift hZ (B.read n .id)).pair.comp_equiv
        (.prodCongrRight fun x => Equiv.addRight (g (k (Z x))))
    · rw [zero_add, map_add, hg]
      exact le_trans (le_of_eq (congrArg _ (by abel))) (B.len_sub_round_le_div le (k (Z x.1)))
    · simp only [Equiv.coe_addRight, Prod.mk.injEq, h]
      exact and_congr_left fun eq => and_congr_right' (by simp only [eq, add_left_inj])
  have first := close (h.add k)
  rw [dist_comm] at first
  dsimp only [comp_apply]
  linarith [close h, dist_triangle4 ((P.shiftedReading t n fun x => ξ x + k (Z x)) ∔ P.info Z)
    (side fun x => ξ x + k (Z x)) (side ξ) (P.shiftedReading t n ξ ∔ P.info Z)]

end Traces.Points

end FontaineMazurTheory

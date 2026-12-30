import Gln.GaussianModel.SteinbergRankThree.Separation.Tubes.ContactConsequences

namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology RankTwoForms RankTwoForms.ValuedField
open scoped Pointwise

variable [Datum] {Z : Flow} {W : Weil Z} {K : Lin} [Tensor K] [Complete K] {σ : Action Z K} {𝓜 : Model W σ}

namespace Separation.Tubes
variable {B : 𝓜.v.regular} {a : ℝ} {O : Set ArchimedeanGroup₂} {N : ℕ}

theorem act_level {B : 𝓜.Fn.Sub Unit} (h : ∀ k ∈ G.level N, 𝓜.v.act (G.toGt k) B = B) {k} (m : k ∈ G.level N) (r) (φ : tame 𝓜) :
    𝓜.v.act (G.toGt (G.real r * k)) (𝓜.act φ B) = 𝓜.v.act (G.toGt (G.real r)) (𝓜.act φ B) := by
  have e := G.realPart_of_level m
  rw [← (commute_real e r).eq, ← act_translation, map_mul, map_mul, 𝓜.act.mul_apply, ← 𝓜.act.mul_apply φ, (φ.2.2 k e).eq, 𝓜.act.mul_apply,
    act_translation, act_translation, h k m]

theorem Laws.tubes (h : Laws B a O) (fixed : ∀ c, 𝓜.act (translation W (scalar c)) B.1 = B) (n : N ≠ 0)
    (level : ∀ k ∈ G.level N, 𝓜.v.act (G.toGt k) B.1 = B) : ∃ U ∈ 𝓝ˢ (G.level N : Set G), 𝓜.Tubes B a U := by
  obtain ⟨U, u, conj⟩ := h.isConj fixed
  refine ⟨{g | ∃ r ∈ U, ∃ k ∈ G.level N, G.real r * k = g}, mem_nhdsSet_iff_forall.2 fun k m => ?_, fun p => ?_, fun {δ} p => ?_, ?_⟩
  · rw [← map_mul_right_nhds_one, mem_map]
    filter_upwards [G.eventually_level n, G.continuous_realPart.tendsto' 1 1 (map_one _) u] with g l u
    exact ⟨_, u, _, mul_mem l m, by group⟩
  · obtain ⟨δ, d, M, k⟩ := h.contracts fixed p
    refine ⟨δ, d, ?_⟩
    filter_upwards [eventually_stages.1 k, eventually_ge_atTop (∅, ⌈Real.exp M⌉₊)] with t k m L _ _ x y s φ c l
    obtain ⟨x, y, e, rfl, rfl⟩ := exists_same ⟨t, L⟩ s
    exact fun b θ p l' => (far_of_pos B _ _ (mul_pos two_pos p)).ge.trans <|
      k L x y e ⟨φ, c⟩ (Real.exp_le_exp.1 ((Nat.ceil_le.1 m.2).trans l)) ((far_zero ..).trans_le b) θ p ((far_of_pos B x y p).trans_le l')
  · have q := div_pos p four_pos
    obtain ⟨F, -, cover⟩ := h.compact.elim_nhds_subcover _ fun u _ => eventually_far B u q
    refine ⟨F.card, (eventually_stages.1 (h.gap_zero isCompact_empty q)).mono fun t k L _ _ x =>
      ⟨fun i => red (x (𝓜.act (ofReal 𝓜 (F.equivFin.symm i)) B.1)), fun y s l => ?_⟩⟩
    obtain ⟨x, y, e, rfl, rfl⟩ := exists_same ⟨t, L⟩ s
    obtain ⟨r, m, l, -⟩ := k L x y e ((far_zero ..).trans_lt l)
    obtain ⟨u, m, c⟩ := Set.mem_iUnion₂.1 (cover m)
    have b := (far_left B 0 _ _ _).trans (add_le_add (c 0 x) l)
    have b := add_le_add b ((far_comm ..).trans_le b)
    rw [far_zero, far_zero] at b
    exact ⟨F.equivFin ⟨u, m⟩, by simp only [Equiv.symm_apply_apply]; exact b.trans (by linarith)⟩
  filter_upwards [eventually_stages.1 conj] with t conj L _ _ x y s φ c p l
  obtain ⟨x, y, e, rfl, rfl⟩ := exists_same ⟨t, L⟩ s
  rintro _ ⟨r, u, k, m, rfl⟩ _ ⟨r', u', k', m', rfl⟩ f f'
  simp only [map_mul, G.realPart_real, G.realPart_of_level m, G.realPart_of_level m', mul_one]
  refine conj L x y e ((far_zero ..).trans_lt l) ⟨φ, c⟩ (Real.one_le_exp_iff.1 p) r u r' u' fun g g' => ?_
  have f := f _ (regular_tame (ofReal 𝓜 g) B.2)
  have f' := f' _ (regular_tame (ofReal 𝓜 g') B.2)
  simp only [act_level level m, act_level level m', ← val_real] at f f'
  rw [far_zero, far_zero]
  exact congrArg₂ exc f f'

theorem laws {V T} {ψ : Profile 𝔾} (h : 𝓜.v.Contacts V T ψ) (m : T ∈ 𝓜.v.frames) (f : 𝓜.S.Fits T ψ) (n : ψ ≠ 0) (v : tsupport ψ ⊆ V)
    (level : ∀ k ∈ G.level N, 𝓜.v.act (G.toGt k) (T.K 𝓜.v.pt ψ) = T.K 𝓜.v.pt ψ) (c : IsCompact O) (o : O ∈ 𝓝 1)
    (sub : ∀ r ∈ O, G.toGt (G.real r) ∈ V) (small : ∀ S : Subgroup ArchimedeanGroup₂, (S : Set ArchimedeanGroup₂) ⊆ O → S = ⊥)
    (supp : ∀ u ∈ (tsupport ψ)⁻¹ * tsupport ψ, ∃ r ∈ O, ∃ k ∈ G.level N, G.toGt (G.real r * k) = u) :
    Laws ⟨_, Surface.Var.regular_K m f⟩ (T.unit * ψ.area) O := by
  have B := Surface.Var.regular_K m f
  refine ⟨mul_pos T.unit_pos (Divisor.area_pos.2 n), c, o, fun {U} u => ?_, fun c p => ?_, ?_⟩
  · have moves (r) (s : (· * (G.toGt (G.real r))⁻¹) ⁻¹' tsupport ψ ⊆ tsupport ψ) : r = 1 := by
      obtain ⟨g, e⟩ := DFunLike.ne_iff.1 n
      have orbit (i : ℕ) : g * G.toGt (G.real (r ^ i)) ∈ tsupport ψ := by
        induction i with
        | zero => simpa using subset_tsupport ψ e
        | succ i ih => exact s (by simpa [pow_succ, mul_assoc] using ih)
      refine Subgroup.zpowers_eq_bot.1 (small _ (Subgroup.forall_mem_zpowers.2 fun i => ?_))
      obtain ⟨u, o, k, m, e⟩ := supp _ (Set.mul_mem_mul (Set.inv_mem_inv.2 (orbit (-i).toNat)) (orbit i.toNat))
      rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left, ← map_inv, ← map_mul] at e
      have e := congrArg G.realPart (G.isOpenEmbedding_toGt.injective e)
      simp only [map_mul, map_inv, G.realPart_real, G.realPart_of_level m, mul_one] at e
      rwa [e, ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add, neg_add_eq_sub, Int.toNat_sub_toNat_neg] at o
    obtain ⟨δ, d, k⟩ := h.free ((c.diff (isOpen_interior (s := U))).image (G.isOpenEmbedding_toGt.continuous.comp G.continuous_real))
      (Set.forall_mem_image.2 fun r m => sub r m.1) (Set.forall_mem_image.2 fun r m s =>
        m.2 (moves r ((Divisor.tsupport_about_eq _ ψ).superset.trans s) ▸ mem_interior_iff_mem_nhds.2 u))
    refine ⟨δ / 3, by positivity, eventually_stages.2 (k.mono fun t k L _ _ x r o l => interior_subset (by_contra fun n => ?_))⟩
    have := k L x.val x.isValue (by simpa using x.keeps 1) (G.toGt (G.real r)) ⟨r, ⟨o, n⟩, rfl⟩
    rw [far_comm, far_zero, val_real, 𝓜.v.act_K _ m] at l
    linarith [this.trans l]
  · obtain ⟨c, q, k⟩ := h.gap (c.image ((𝓜.act.continuous (T.K 𝓜.v.pt ψ)).comp continuous_subtype_val))
      (Set.forall_mem_image.2 fun φ _ => φ.2.1 _ _ ⟨T, m, 1, ψ, v, (div_mul_cancel₀ _ (Divisor.peak_pos.2 n).ne').le, by rw [one_smul]⟩) p
    refine ⟨c, q, eventually_stages.2 (k.mono fun t k L _ _ x y e θ p l => ?_)⟩
    obtain ⟨u, s, g⟩ := k L _ _ e.isPair θ p ((far_of_pos _ x y p).ge.trans l)
    obtain ⟨r, o, k, m, rfl⟩ := supp u s
    refine ⟨r, o, fun φ i => ?_⟩
    rw [far_of_pos _ _ _ (mul_pos q p), val_smul, val_real, ← act_level level m]
    exact g _ ⟨φ, i, rfl⟩
  obtain ⟨s, k, l⟩ := ((h.double (inv_pos.2 four_pos)).and (eventually_gt_atTop 1)).exists
  obtain ⟨τ, rfl⟩ := exists_centre W (one_pos.trans l)
  refine ⟨τ, Real.one_lt_exp_iff.1 l, fun δ d => eventually_stages.2 <|
    (k _ ((𝓜.sym τ).mem m) ((𝓜.sym τ).width_eq m).ge δ d).mono fun t k L _ _ x y e θ p l => ?_⟩
  obtain ⟨u, s, a, b⟩ := k L _ _ e.isPair θ p ((far_of_pos _ x y p).ge.trans l)
  obtain ⟨r, o, k, i, rfl⟩ := supp u s
  refine ⟨r, o, ?_, ?_⟩
  · have e := act_level level i r 1
    rw [Submonoid.coe_one, 𝓜.act.one_apply] at e
    rwa [far_zero, val_real, ← e, 𝓜.v.act_K _ m]
  have e := act_level level i r (ofCentre 𝓜 τ)
  rw [show (ofCentre 𝓜 τ).1 = τ from rfl] at e
  rw [far_of_pos _ _ _ (mul_pos two_pos p), ← centre_comm, val_centre, val_centre, val_real, ← e, 𝓜.act_K _ f.mem, scaling_app,
    𝓜.v.act_K _ ((𝓜.sym τ).mem m)]
  refine b.trans_eq ?_
  rw [Divisor.area_smul, max_eq_left (Z.exp_pos _).le, ← unit_frame 𝓜 m τ]; ring

end Separation.Tubes

open Separation.Tubes in
theorem Model.hasTubes (h : 𝓜.v.HasContacts) : 𝓜.HasTubes := by
  obtain ⟨V, v, h⟩ := h
  obtain ⟨A, a, small⟩ := Separation.Tubes.noSmallSubgroups
  have : LocallyCompactSpace (Matrix (Fin 3) (Fin 3) ℝ) := inferInstanceAs (LocallyCompactSpace (Fin 3 → Fin 3 → ℝ))
  have := (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 3) (R := ℝ)).locallyCompactSpace
  have : LocallyCompactSpace ArchimedeanGroup₂ := @Pi.locallyCompactSpace_of_finite _ _ _ (fun _ => this) _
  obtain ⟨O, o, sub, c⟩ := local_compact_nhds (inter_mem a ((G.isOpenEmbedding_toGt.continuous.comp G.continuous_real).tendsto' 1 1 (by simp) v))
  have : ∀ᶠ r : ArchimedeanGroup₂ × ArchimedeanGroup₂ in 𝓝 (1, 1), r.1⁻¹ * r.2 ∈ O := Tendsto.eventually_mem (Continuous.tendsto' (by fun_prop) _ 1 (by simp)) o
  rw [nhds_prod_eq] at this
  obtain ⟨U, u, div⟩ := eventually_prod_self_iff'.1 this
  refine ⟨_, inter_mem (inter_mem v 𝓜.S.nhd_mem) (G.isOpenEmbedding_toGt.isOpenMap.image_mem_nhds (G.continuous_realPart.tendsto' 1 1 (map_one _) u)),
    fun N n ψ z s inv real => ?_⟩
  simp only [Set.subset_inter_iff] at s
  obtain ⟨w, h⟩ := h ψ z s.1.1
  refine ⟨max w (𝓜.S.bound * ψ.peak), fun T t l => ?_⟩
  have m : T ∈ 𝓜.v.frames := 𝓜.frames_eq ▸ t
  have level (k) (i : k ∈ G.level N) : 𝓜.v.act (G.toGt k) (T.K 𝓜.v.pt ψ) = T.K 𝓜.v.pt ψ := by
    rw [𝓜.v.act_K _ m, T.K_smul]; congr 1; ext g; simpa [Divisor.about_group_apply (G := 𝔾)] using inv _ (inv_mem i) g
  have real (g) (i : g ∈ tsupport ψ) : ∃ r ∈ U, ∃ k ∈ G.level N, G.toGt (G.real r * k) = g := by
    obtain ⟨r, k, m, rfl⟩ := real g i
    exact ⟨r, by simpa [G.realPart_of_level m] using G.isOpenEmbedding_toGt.injective.mem_set_image.1 (s.2 i), k, m, rfl⟩
  refine (laws (h T m (le_of_max_le_left l)) m ⟨t, s.1.2, le_of_max_le_right l⟩ z s.1.1 level c o (fun r m => (sub m).2)
    (fun S s => small S fun r m => (sub (s m)).1) ?_).tubes (act_scalar 𝓜 m ψ) n level
  rintro _ ⟨g, i, g', i', rfl⟩
  obtain ⟨r, u, k, m, e⟩ := real _ i
  obtain ⟨r', u', k', m', rfl⟩ := real _ i'
  refine ⟨r⁻¹ * r', div r u r' u', _, mul_mem (inv_mem m) m', ?_⟩
  rw [← (commute_real (G.realPart_of_level (inv_mem m)) _).left_comm, ← inv_inv g, ← e]
  simp [mul_assoc]

end SteinbergRankThree

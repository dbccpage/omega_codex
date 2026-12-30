import Gln.GaussianModel.MaassForms.Curve.ChineseRemainder.Theorem
import Gln.GaussianModel.MaassForms.Curve.ChineseRemainder.Product

noncomputable section

namespace Maass.Curve.Remainder

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Divisor Finset

variable {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {ι κ : Type} [Finite ι] [Fintype κ]
  {C : Curve Ω G P} {v : C.Var} {T : Frame Ω G P} {σ : PartialFieldEmb v.const Ω'} {y : κ → PPoint v.field Ω'} {ψ : κ → Profile G}

theorem on_meet (m : T ∈ v.frames) : On T.sites (meet σ y ψ univ T) := Class.inf _ (on_K σ m v.div_zero) (Class.finsetInf _ fun _ _ => on_point m ..)

theorem meet_le (k) : meet σ y ψ univ T ≤ y k (T.K ((ψ k).about v.pt)) := inf_le_right.trans (inf_le (mem_univ k))

theorem meet_move (m : T ∈ v.frames) (g) : meet σ y ψ univ (T.move g) = perm g (meet σ y ψ univ T) := by
  simp [meet, σ.map_perm g (v.const_K_zero m), PPoint.map_perm _ g (v.field_K m _)]

variable [Complete Ω] [IsRich Ω]

theorem sum_le_width (m : T ∈ v.frames) (e : ∀ k, (y k).Extends σ)
    (h : Pairwise fun a b => ∀ g ∈ tsupport (ψ a), ∀ g' ∈ tsupport (ψ b), ¬Same g (y a) g' (y b)) (x : 0 < rk (meet σ y ψ univ T)) :
    ∑ k, (ψ k).mass ≤ T.width := by
  have u := T.unit_pos
  have w : 0 < T.width := by simpa [σ.rk_eq (v.const_K_zero m), T.rk_K, u] using x.trans_le (rk_mono inf_le_left)
  have each k : 0 < T.width - (ψ k).mass := by simpa [rk_point m, u] using x.trans_le (rk_mono (meet_le k))
  obtain _ | ⟨⟨k⟩⟩ := isEmpty_or_nonempty κ
  · simpa using w.le
  by_contra! n
  obtain ⟨U, big, mU, wU, dU⟩ := (((tendsto_meet e h univ).eventually_const_lt n).and ((wide_mem v).and
    ((wide_width v (T.width + 1)).and (wide_disjoint v T.countable)))).exists
  have uU := U.unit_pos
  have gap : 0 < U.unit * (U.width - T.width) := mul_pos uU (by linarith)
  rw [lt_div_iff₀ uU, U.rk_K_of_le (by rw [mass_zero]; linarith), mass_zero] at big
  obtain ⟨θ, lo, hi⟩ := exists_between ((div_lt_one gap).2 (show rk (meet σ y ψ univ U) < _ by linarith))
  have θ0 := (div_nonneg (rk_nonneg _) gap.le).trans lo.le
  obtain ⟨η, p, s, s'⟩ : ∃ η > 0, (Fintype.card κ + 1) * T.unit * η < (1 - θ) * rk (meet σ y ψ univ T) ∧
      rk (meet σ y ψ univ U) + (Fintype.card κ + 1) * U.unit * η < θ * (U.unit * (U.width - T.width)) :=
    ((ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa [x] using hi)).and
      (ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa using (div_lt_iff₀ gap).1 lo))).exists_gt
  obtain ⟨α, δ, A, δ0, ⟨pos, small⟩, a, mA, mul⟩ := exists_mul σ ((Set.finite_range ψ).insert 0) w U.width p
    (thin_mass_pos.and (eventually_all.2 fun k => tendsto_mass_thin.eventually_le_const (each k)))
  have near {S} (mS : S ∈ v.frames) (d : Disjoint S.sites T.sites) (l : T.width ≤ S.width) (l' : S.width ≤ U.width) :
      exc (σ (S.K A) ⊓ meet σ y ψ univ T) (meet σ y ψ univ S ⊓ σ (T.K A) ⊔ σ (S.D T α)) ≤
        (Fintype.card κ + 1) * (S.unit * T.unit * (η * (α.lower δ).mass)) := by
    have one k := mul S mS T m d l' rfl 0 (by simp) (ψ k) (by simp) (by rw [zero_add]; linarith [small k]) _ (e k)
    simp only [zero_add, point_zero (v.sub_mem mS a) (e _)] at one
    simp only [Frame.sub_K, add_zero] at one
    replace one k := (excess_mono₃ (inf_le_inf_left _ (meet_le (σ := σ) k)) le_rfl).trans (one k)
    refine (excess_finsetInf_sup_le (D_inf_K σ mS m d a (by linarith [mass_lower_le α δ])) ..).trans ?_
    grw [sum_le_sum fun k _ => one k, ← point_le mS (e k) (ψ k), one k]
    simp [add_mul, add_comm]
  obtain ⟨g, d⟩ := Site.exists_disjoint T.countable T.countable
  have mg := v.move_mem m g
  have fills := scalar_fills σ mg m d.symm (r := θ * (T.unit * (α.lower δ).mass)) δ0 a mA rfl (on_meet mg) inf_le_left (on_meet m) <|
    (near mg d.symm le_rfl (by simp only [Frame.move_width]; linarith)).trans_lt <| by
      rw [meet_move m, Emb.rk_eq, Frame.move_unit]; linarith [mul_lt_mul_of_pos_right s (mul_pos u pos)]
  have := mul_rank_le_excess_diagonal σ mU m dU δ0 (on_K σ mU a) (K_le σ mU a) (on_meet m) fills
  grw [excess_le_rk_inf_add_excess _ (meet σ y ψ univ U ⊓ σ (T.K A)), near mU dU (by linarith) le_rfl, inf_le_left, (On.indep (on_meet mU) (on_K σ m a) dU).rk_inf,
    σ.rk_eq (v.const_K m a), σ.rk_eq (v.const_K mU a), T.rk_K_of_le (by linarith), U.rk_K_of_le (by linarith),
    show T.width - A.mass = (α.lower δ).mass by linarith, show A.mass ≤ T.width by linarith] at this
  linarith [mul_lt_mul_of_pos_right s' (mul_pos u pos)]

theorem meet_eq_bot (m : T ∈ v.frames) (e : ∀ k, (y k).Extends σ) (h : Pairwise fun a b => Away (ψ a) (y a) (ψ b) (y b)) (w : T.width < ∑ k, (ψ k).mass) :
    meet σ y ψ univ T = ⊥ := by
  obtain ⟨δ, p, w⟩ := ((tendsto_finsetSum univ fun k _ => (ψ k).tendsto_mass_lower).eventually_const_lt w).exists_gt
  have s k : tsupport ((ψ k).lower δ) ⊆ {g | δ ≤ ψ k g} :=
    closure_minimal (fun g h => show δ ≤ _ from le_of_lt (by simpa [p.le] using h)) (isClosed_le (by fun_prop) (by fun_prop))
  by_contra n
  refine w.not_ge (sum_le_width m e (h.mono fun a b h g i g' i' => h g g' (p.trans_le (s a i)) (p.trans_le (s b i'))) ?_)
  exact ((rk_nonneg _).lt_of_ne' (mt rk_eq_zero.1 n)).trans_le (rk_mono (inf_le_inf_left _ (inf_mono_fun fun _ _ => point_anti m _ (le_def.2 (by simp)))))

variable (σ) in
def actual {x} (r : v.Rational x) : PPoint v.field Ω' := σ.toPPoint.comp (v.val x) fun _ _ _ => v.const_val r

theorem actual_apply {x} (r : v.Rational x) (A : Ω.Sub ι) : actual σ r A = σ (v.val x A) := rfl

theorem shift_K (m : T ∈ v.frames) (y : PPoint v.field Ω') (g : G) (ψ : Profile G) : shift g y (T.K (ψ.about v.pt)) = y (T.K ((ψ.about g).about v.pt)) := by
  rw [shift_apply, v.tr_apply, v.val_K _ m, about_about]

open Pointwise in
theorem far_away (y : PPoint v.field Ω') (ψ φ : Profile G) : ∀ᶠ x in far G P, ∀ r : v.Rational x, Away ψ y φ (actual σ r) := by
  obtain ⟨χ, one⟩ := exists_profile_mass G zero_le_one
  obtain ⟨T, m, w, -⟩ := v.exists_frame 2 Set.countable_empty
  have key {x g g'} (r : v.Rational x) (s : Same g y g' (actual σ r)) : y (T.K (χ.about v.pt)) = σ (T.K (χ.about (g⁻¹ • g' • x))) := by
    have := s _ _ (v.field_K m (χ.about g⁻¹))
    rw [shift_K m, shift_K m, actual_apply, v.val_K _ m] at this
    simpa only [about_about, smul_assoc, inv_smul_smul] using this
  by_cases! h : ∀ z, v.Rational z → y (T.K (χ.about v.pt)) ≠ σ (T.K (χ.about z))
  · exact .of_forall fun x r g g' _ _ s => h _ ((r.smul _).smul _) (key r s)
  obtain ⟨z, q, e⟩ := h
  refine ⟨_, {z}, ((φ.hasCompactSupport.isCompact.inv.mul ψ.hasCompactSupport).mul χ.hasCompactSupport.isCompact.inv).mul χ.hasCompactSupport, by simp,
    Set.compl_subset_comm.1 fun x n r g g' p p' s => ?_⟩
  rw [key r s, σ.eq_iff (v.const_K m (((r.smul _).smul _).div χ)) (v.const_K m (q.div χ))] at e
  have d : Disjoint (χ.about (g⁻¹ • g' • x)) (χ.about z) := disjoint_def.2 fun t => by
    by_contra! c
    obtain ⟨u, a, b⟩ := about_pos.1 (apply_pos.2 c.1)
    obtain ⟨u', a', b'⟩ := about_pos.1 (apply_pos.2 c.2)
    refine n ⟨_, Set.mul_mem_mul (Set.mul_mem_mul (Set.mul_mem_mul (Set.inv_mem_inv.2 (subset_tsupport φ p'.ne')) (subset_tsupport ψ p.ne'))
      (Set.inv_mem_inv.2 (subset_tsupport χ a.ne'))) (subset_tsupport χ a'.ne'), z, rfl, by simp [mul_smul, b', ← b]⟩
  have := congrArg rk (T.K_add d)
  rw [e, inf_idem] at this
  norm_num [T.rk_K, w, one, T.unit_pos.ne] at this

theorem remote_add (e : ∀ k, (y k).Extends σ) (h : Pairwise fun a b => Away (ψ a) (y a) (ψ b) (y b)) (φ : Profile G) :
    ∀ᶠ x in remote v, ∃ (y' : Option κ → PPoint v.field Ω') (ψ' : Option κ → Profile G), (∀ k, (y' k).Extends σ) ∧
      (Pairwise fun a b => Away (ψ' a) (y' a) (ψ' b) (y' b)) ∧ ∑ k, (ψ' k).mass = φ.mass + ∑ k, (ψ k).mass ∧
        ∀ T ∈ v.frames, meet σ y' ψ' univ T = meet σ y ψ univ T ⊓ σ (T.K (φ.about x)) := by
  filter_upwards [remote_rational v, mem_inf_of_left (eventually_all.2 fun k => far_away (σ := σ) (y k) (ψ k) φ)] with x r a
  refine ⟨fun k => k.elim (actual σ r) y, fun k => k.elim φ ψ, Option.forall.2 ⟨⟨v.const_le, fun c => ?_⟩, e⟩, ?_, by simp, fun T m => ?_⟩
  · simp [actual_apply, v.val_const x c]
  · rintro (_ | i) (_ | j) n
    exacts [absurd rfl n, (a j r).symm, a i r, h (by simpa using n)]
  · ext; simp [meet, Option.forall, actual_apply, v.val_K x m]; tauto

theorem rk_meet (m : T ∈ v.frames) (e : ∀ k, (y k).Extends σ) (h : Pairwise fun a b => Away (ψ a) (y a) (ψ b) (y b)) :
    rk (meet σ y ψ univ T) = T.unit * max (T.width - ∑ k, (ψ k).mass) 0 := by
  obtain w | w := lt_or_ge T.width (∑ k, (ψ k).mass)
  · simp [meet_eq_bot m e h w, w.le, rk_bot]
  have u := T.unit_pos
  have c := v.const_K_zero m
  rw [max_eq_left (sub_nonneg.2 w)]
  refine le_antisymm (le_of_forall_pos_le_add fun ε p => ?_) ?_
  · obtain ⟨φ, s⟩ := exists_profile_mass G (add_nonneg (sub_nonneg.2 w) (div_pos p u).le)
    obtain ⟨x, r, y', ψ', e', h', s', z⟩ := ((remote_rational v).and (remote_add e h φ)).exists
    have := (excess_mono₃ (show meet σ y ψ univ T ≤ _ from inf_le_left) le_rfl).trans ((σ.exc_apply_apply c (v.const_K m (r.div φ))).trans_le (T.excess_kernel_le ..))
    rw [excess_eq_rank_sub_rank_inf₂, ← z T m, meet_eq_bot m e' h' (by linarith [div_pos p u])] at this
    simpa [s, mul_add, mul_div_cancel₀ _ u.ne', rk_bot] using this
  · have one k : exc (σ (T.K 0)) (y k (T.K ((ψ k).about v.pt))) ≤ T.unit * (ψ k).mass := by
      simpa [(e k).eq c] using ((y k).exc_value_le₂ (v.const_le c) (v.field_K m (ψ k))).trans (T.excess_kernel_le ..)
    have := (excess_mono₃ le_inf_const le_rfl).trans ((exc_finsetInf_le_sum₂ univ _ _).trans (sum_le_sum fun k _ => one k))
    grw [excess_eq_rank_sub_rank_inf₂, σ.rk_eq c, T.rk_K, ← le_max_left, mass_zero, ← mul_sum] at this
    rw [meet]; linarith

theorem remote_inf_eq_bot (m : T ∈ v.frames) {y : PPoint v.field Ω'} (e : y.Extends σ) {ψ φ : Profile G} (w : T.width ≤ φ.mass + ψ.mass) :
    ∀ᶠ x in remote v, y (T.K (ψ.about v.pt)) ⊓ σ (T.K (φ.about x)) = ⊥ := by
  filter_upwards [remote_add (ψ := fun _ : Unit => ψ) (fun _ => e) Subsingleton.pairwise φ] with x ⟨y', ψ', e', h, s, z⟩
  have := rk_meet m e' h
  rw [s, z T m] at this
  simpa [meet, w, inf_eq_right.2 (point_le m e ψ)] using this

end Maass.Curve.Remainder

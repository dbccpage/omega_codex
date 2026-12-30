import Gln.GaussianModel.MaassForms.Curve.Ideals.Lengths

noncomputable section

namespace Maass.Ideals

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Sheaf Filter Topology Function

variable {Ω : Lin} {G : HaarGroup} {P : Type} [MulAction G P] {E A B : Divisor G P} {ψ γ χ : Profile G} {x : P} {δ : ℝ}

theorem exists_lower_le {s : Set (Divisor G P)} (z : 0 ∈ s) (c : SupClosed s) (h : ∀ x, ∃ B ∈ s, A x < B x + δ) : ∃ B ∈ s, A.lower δ ≤ B := by
  obtain ⟨K, F, k, f, l⟩ := A.eventually_zero
  let _ : SemilatticeSup s := Subtype.semilatticeSup fun _ _ a b => c a b
  have : Nonempty s := ⟨0, z⟩
  have e (y : P) : ∀ᶠ B : s in atTop, ∀ g ∈ K, A (g • y) < B.1 (g • y) + δ := by
    have m : Monotone fun B : s => {g : G | A (g • y) < B.1 (g • y) + δ} := fun _ _ l _ h => lt_add_of_lt_add_right h (l _)
    obtain ⟨B, b⟩ := k.elim_directed_cover _ (fun B : s => isOpen_lt (A.continuous_orbit y) ((B.1.continuous_orbit y).add continuous_const))
      (fun g _ => by simpa using h (g • y)) m.directed_le
    exact eventually_atTop.2 ⟨B, fun _ l => b.trans (m l)⟩
  obtain ⟨B, b⟩ := (f.eventually_all.2 fun y _ => e y).exists
  refine ⟨B, B.2, Divisor.le_def.2 fun x => max_le ?_ (B.1.nonneg x)⟩
  by_cases n : A x = 0
  · linarith [le_max_right δ 0, B.1.nonneg x]
  obtain ⟨g, m, y, m', rfl⟩ := l n
  linarith [b y m' g m, le_max_left δ 0]

variable [Points G P]

theorem injOn_of_about (f : ∀ u, 0 < γ u → γ.about x (u • x) = γ u) : (support γ).InjOn (· • x) := fun u a u' b e => by
  by_contra n
  have := f u (Divisor.apply_pos.2 a)
  rw [Divisor.about_eq_sum γ.hasCompactSupport (subset_tsupport γ)] at this
  refine (lt_add_of_pos_right (γ u) (Divisor.apply_pos.2 b)).not_ge (this.le.trans' (Finset.add_le_sum (by simp) ?_ ?_ n)) <;> rw [Set.Finite.mem_toFinset]
  exacts [⟨subset_tsupport γ a, rfl⟩, ⟨subset_tsupport γ b, e.symm⟩]

theorem exists_isBox (γ : Profile G) {a : ℝ} (p : 0 < a) (q : 0 < δ) (y : P) : ∃ ψ χ : Profile G, χ 1 = a ∧
    (∀ u, 0 < ψ u → 0 < γ u ∧ ψ u ≤ γ u + a) ∧ IsBox ψ ((γ.lower δ).about y) (χ.about y) := by
  obtain ⟨V, n, i⟩ := exists_injOn_smul G P
  obtain ⟨χ, one, s, l⟩ := exists_profile_nhds (inter_mem n (γ.star.eventually_le_add (half_pos q)))
  replace s {u} (h : 0 < (a • χ) u) := s (right_ne_zero_of_mul h.ne')
  refine ⟨.map₂ (fun t _ => t + a * min 1 (t / (δ / 2))) γ γ, a • χ, by simp [one.self_of_nhds, p.le], fun u h => ?_, ?_⟩
  · change 0 < γ u + a * min 1 (γ u / (δ / 2)) at h
    exact ⟨Divisor.apply_pos.2 fun z => by simp [z] at h, add_le_add le_rfl (mul_le_of_le_one_right p.le (min_le_left ..))⟩
  rw [← Divisor.isBox_star, ← Divisor.star_star (γ.lower δ)]
  refine Margin.isBox (fun u z h k => ?_) y fun u h => Divisor.about_eq_single fun _ k => i y (s k).1 (s h).1
  have r : γ z⁻¹ ≤ γ (u * z)⁻¹ + δ / 2 := (s h).2 z
  replace k : δ < γ z⁻¹ := by simpa [q.le] using k
  change max a 0 * χ u + max (γ z⁻¹ - max δ 0) 0 ≤ γ (u * z)⁻¹ + a * min 1 (γ (u * z)⁻¹ / (δ / 2))
  rw [min_eq_left ((one_le_div (half_pos q)).2 (by linarith)), max_eq_left p.le, max_eq_left q.le, max_eq_left (by linarith)]
  linear_combination a * l u + r + q / 2

theorem excess_mul_rank_sub_le {α : Type*} [Lattice α] [OrderBot α] [RankLattice α] {Z Z' Q Q' : α} (h : rk (Z ⊓ Q) = rk Z * rk Q)
    (h₁ : rk (Z ⊓ Z' ⊓ Q) = rk (Z ⊓ Z') * rk Q) (h₂ : rk (Z' ⊓ Q') = rk Z' * rk Q') (h₃ : rk ((Z ⊔ Z') ⊓ Q') = rk (Z ⊔ Z') * rk Q') :
    exc Z Z' * (rk Q - rk Q') ≤ exc (Z ⊓ Q) (Z' ⊔ Q') := by
  have l : Z ⊓ Z' ≤ Z ⊓ (Z' ⊔ Q') := inf_le_inf_left _ le_sup_left
  have a := excess_inf_right_le (Z ⊓ (Z' ⊔ Q')) (Z ⊓ Z') Q
  have b := rk_sup_add_inf Z (Z' ⊔ Q')
  rw [excess_of_ge₂ l, excess_of_ge₂ (inf_le_inf_right _ l), inf_right_comm] at a
  rw [← sup_assoc] at b
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]
  linear_combination a + b + rk_sup_add_inf Z' Q' - rk_sup_add_inf (Z ⊔ Z') Q' + (rk Q' - 1) * rk_sup_add_inf Z Z' - h + h₁ - h₂ + h₃

variable [World Ω] [Sheaves Ω] {C : Curve Ω G P} {v : C.Var} (W : v.IsFunctionFieldOf) {T : Frame Ω G P} {X Y Q : Ω.Sub Unit} {V V' : Ω.Div}

def Vanishes (V : Ω.Div) (X Y : Ω.Sub Unit) : Prop := sheaf X ≤ sheaf Y ⊔ ideal V

theorem vanishes_iff_len : Vanishes V X Y ↔ len (sheaf X) (sheaf Y ⊔ (ideal V).pow Unit) ≤ 0 := by
  rw [pow_unit]; exact ⟨fun h => (len_of_le h).le, le_of_len_le (by simp)⟩

theorem Vanishes.anti (h : Vanishes V' X Y) (l : V ≤ V') : Vanishes V X Y := le_trans h (sup_le_sup_left (ideal_anti l) _)

theorem Vanishes.le (h : Vanishes V X Y) (b : Bdl Q) (l : X ≤ Q) (l' : Y ≤ Q) : sheaf X ≤ sheaf Y ⊔ sheaf Q ⊓ ideal V := by
  rw [inf_comm, ← sup_inf_assoc_of_le _ (sheaf_mono b l')]; exact le_inf h (sheaf_mono b l)

theorem Vanishes.sup (h : Vanishes V X Y) (h' : Vanishes V' X Y) (p : 0 ≤ V) (p' : 0 ≤ V') (a : Bdl X) (b : Bdl Y) : Vanishes (V ⊔ V') X Y := by
  have : 0 ≤ len (sheaf X) (sheaf Y ⊔ (ideal (V ⊓ V')).pow Unit) := len_nonneg (by simp)
  have e := congrArg (ddeg · * rk Y) (inf_add_sup V V')
  simp only [vanishes_iff_len, len_eq_lenAt, a, b, p, p', le_inf p p', le_sup_of_le_left p, map_add] at *
  linarith [lenAt_sup_add_inf (.fst + .snd) (X.prod Y) V V']

include W in
theorem bdl_kernel_of_div (m : T ∈ v.frames) (d : v.Div E) : Bdl (T.K E) := Neutral.bdl (W.neutral_iff.2 (v.const_K m d))

variable [IsRich Ω]

theorem vanishes_of_isBox (m : T ∈ v.frames) (a : v.Div A) (b : v.Div B) (h : IsBox ψ A B) : Vanishes (W.div B) (T.K (ψ.about v.pt)) (T.K A) := by
  refine vanishes_iff_len.2 (le_of_h1 (v.subbundle_kernel m ψ) 1 fun w => ?_)
  have k := W.bdl_iff.2 (v.subbundle_kernel m ψ)
  obtain ⟨U, n, e, d⟩ := v.exists_frame (max w 0 + B.mass) T.countable
  have l := (len_sub_jets W n b (by simp [e]) k (On.compl (T.on_K _) d) (v.const_K m a) (On.compl (T.on_K _) d)).2
  rw [Frame.jets, v.Γ_K n m d, excess_eq_zero₂.2 ((T.D_le_box U h).trans (by simp only [Frame.box, Frame.mark, pow_unit]; order)), zero_div] at l
  linarith [h1_anti W k (show w ≤ U.width - B.mass by simp [e])]

theorem vanishes_of_boxes (m : T ∈ v.frames) (r : v.Rational x) (b : v.Div B) (h : IsBox ψ (γ.about v.pt) (χ.about v.pt))
    (h' : ∀ᶠ β in thin G, IsBox χ (β.about x) B) : Vanishes (W.div B) (T.K (ψ.about x)) (T.K (γ.about v.pt)) := by
  have p := W.div_nonneg B
  rw [vanishes_iff_len, ← divisorDegree_mul_excess_red p (bdl_kernel_of_div W m (r.div ψ)) (W.bdl_iff.2 (v.subbundle_kernel m γ))]
  obtain z | q := (divisor_degree_nonneg p).eq_or_lt
  · rw [← z, zero_mul]
  refine mul_nonpos_of_nonneg_of_nonpos q.le (le_of_forall_gt_imp_ge_of_dense fun ε ε₀ => ?_)
  obtain ⟨w, near⟩ := v.dist_Γ_val (v.subbundle_kernel m ψ) ε₀
  obtain ⟨U, n, e, d⟩ := v.exists_frame (max w 1) T.countable
  obtain ⟨β, near, h', μ, μ₁⟩ := (near.and (h'.and (thin_mass_pos.and (tendsto_mass_thin.eventually_le_const one_pos)))).exists
  have o (E) : On U.sitesᶜ (T.K E) := On.compl (T.on_K E) d
  replace near := near U n (by simp [e]) (o _) x
  replace h' := vanishes_of_isBox W n (r.div β) b h'
  rw [vanishes_iff_len, ← divisorDegree_mul_excess_red p (W.bdl_iff.2 (v.subbundle_kernel n χ)) (bdl_kernel_of_div W n (r.div β))] at h'
  replace h' := excess_eq_zero₂.1 ((nonpos_of_mul_nonpos_right h' q).antisymm (exc_nonneg ..))
  generalize W.div B = V at h' ⊢
  have i {Z : (Red V).Sub Unit} (E) (z : RedOn V T.sites Z) : rk (Z ⊓ red V (U.K E)) = rk Z * rk (red V (U.K E)) := by
    simpa using rk_inf_pow_red z (On.compl (U.on_K E) d.symm)
  have t (E) : RedOn V T.sites (red V (T.K E)) := On.redOn (T.on_K E)
  have s (E E') : red V (T.K E) ⊔ red V (U.K E') = red V (T.K E ⊔ U.K E') := eq_of_le_of_rk_le (Lax.sup_le ..) <| by
    have a := red_inf_pow (V := V) (On.indep_compl (U.on_K E') (o E)).symm
    have b := rk_sup_add_inf (red V (T.K E)) (red V (U.K E'))
    simp only [pow_unit] at a
    simp only [← a, Spec.rk_eq] at b ⊢; linarith [rk_sup_add_inf (T.K E) (U.K E')]
  have l : red V (v.Γ U (T.K (ψ.about v.pt)) ⊔ U.K (β.about x)) ≤ red V (T.K (γ.about v.pt)) ⊔ red V (U.K (β.about x)) := by
    rw [red_sup (W.neutral_iff.2 (v.const_Γ ..)) (W.neutral_iff.2 (v.const_K n (r.div β))), v.Γ_K n m d]
    refine sup_le (le_trans ?_ (sup_le_sup_left h' _)) le_sup_right
    rw [s]; exact Lax.mono _ ((T.D_le_box U h).trans (sup_le_sup inf_le_left inf_le_right))
  have g := excess_mul_rank_sub_le (i 0 (t (ψ.about x))) (i _ (Class.inf _ (t _) (t _))) (i (β.about x) (t (γ.about v.pt))) (i _ (Class.sup _ (t _) (t _)))
  have k := red_inf_pow (V := V) (On.indep_compl (U.on_K 0) (o (ψ.about x))).symm
  simp only [Frame.mark, pow_unit, v.val_K x m] at k near
  rw [← k, Spec.rk_eq, Spec.rk_eq, U.rk_K_of_le (by simp [e]), U.rk_K_of_le (by simp [e, μ₁]), β.mass_about, Divisor.mass_zero] at g
  replace g := g.trans <| (excess_mono₃ le_rfl l).trans <| (Spec.excess_spec_le ..).trans <| (excess_mono₃ le_sup_right le_rfl).trans <|
    (excess_le_dist₂ ..).trans <| (dist_comm ..).trans_le near
  exact le_of_mul_le_mul_right (by linarith) (mul_pos U.unit_pos μ)

theorem K_vanishes (m : T ∈ v.frames) (d : v.Div E) (a : v.Div A) (h : Margin γ A E) (i : ∀ x, 0 < A x → (support γ).InjOn (· • x)) :
    Vanishes (W.div A) (T.K E) (T.K (γ.about v.pt)) := by
  have c := bdl_kernel_of_div W m d
  have k (γ) := W.bdl_iff.2 (v.subbundle_kernel m γ)
  have near {δ η} (p : 0 < δ) (q : 0 < η) : Vanishes (W.div (A.lower η)) (T.K E) (T.K ((γ.lower δ).about v.pt)) := by
    suffices ∃ B ∈ {B | Vanishes (W.div B) (T.K E) (T.K ((γ.lower δ).about v.pt))}, A.lower η ≤ B from
      this.elim fun _ h => Vanishes.anti h.1 (W.div_mono h.2)
    refine exists_lower_le (by simp [Vanishes]) (fun B b B' b' => ?_) fun x => ?_
    · change Vanishes ..; rw [W.div_sup]; exact Vanishes.sup b b' (W.div_nonneg _) (W.div_nonneg _) c (k _)
    obtain z | z := (A.nonneg x).eq_or_lt
    · exact ⟨0, by simp [Vanishes], by simpa [← z]⟩
    obtain ⟨ψ, χ, one, l, b⟩ := exists_isBox γ z p v.pt
    have r := a x z.ne'
    refine ⟨(χ.star.lower (η / 2)).about x, (sheaf_mono (bdl_kernel_of_div W m (r.div ψ)) (T.K_anti fun y => not_lt.1 fun n => n.not_ge ?_)).trans
      (vanishes_of_boxes W m r (r.div _) b ((χ.star.thin_isBox (half_pos q)).mono fun _ h => Divisor.isBox_star.1 (h x))), ?_⟩
    · obtain ⟨u, p, rfl⟩ := Divisor.about_pos.1 ((E.nonneg y).trans_lt n)
      exact (Divisor.about_eq_single fun u' q => i x z (l u' q).1.ne' (l u p).1.ne').trans_le ((l u p).2.trans (h u x (l u p).1 z))
    · have := (χ.star.lower (η / 2)).le_about 1 x
      rw [one_smul, Divisor.lower_apply, Divisor.star_apply, inv_one, one] at this; grind
  have far {δ} (p : 0 < δ) : Vanishes (W.div A) (T.K E) (T.K ((γ.lower δ).about v.pt)) := by
    replace near {η} := @near δ η p
    simp only [vanishes_iff_len, len_eq_lenAt (W.div_nonneg _) c (k _)] at near ⊢
    generalize T.K ((γ.lower δ).about v.pt) = Y at near ⊢
    refine sub_self A.mass ▸ ge_of_tendsto ((A.tendsto_mass_lower.const_sub A.mass).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall (s := .Ioi 0) fun η q => ?_)
    have l : A.lower η ≤ A := fun _ => by simp
    have s := lenAt_sub_le (.fst + .snd) ((T.K E).prod Y) (W.div_nonneg _) (W.div_mono l)
    replace near := near q
    have n := sub_nonneg.2 (Divisor.mass_mono l)
    simp only [W.divisorDegree_div a, W.divisorDegree_div (a.mono l)] at s near ⊢
    linarith [s.trans (mul_le_of_le_one_right n (rk_le_one _)), mul_nonneg n (rk_nonneg Y)]
  simp only [vanishes_iff_len, ← divisorDegree_mul_excess_red (W.div_nonneg _) c (k _)] at far ⊢
  have t : Tendsto (fun δ => T.K ((γ.lower δ).about v.pt)) (𝓝 0) (𝓝 (T.K (γ.about v.pt))) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun δ => T.dist_K_about_le ..) ?_)
    have l (δ) : γ.lower δ ≤ γ := fun _ => by simp
    simpa [tsub_eq_zero_of_le (l _), Divisor.mass_sub (l _)] using (γ.tendsto_mass_lower.const_sub γ.mass).const_mul T.unit
  have f : Continuous fun Y => ddeg (W.div A) * exc (red (W.div A) (T.K E)) (red (W.div A) Y) := by fun_prop
  exact le_of_tendsto (((f.tendsto _).comp t).mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall (s := .Ioi 0) fun _ => far)

end Maass.Ideals

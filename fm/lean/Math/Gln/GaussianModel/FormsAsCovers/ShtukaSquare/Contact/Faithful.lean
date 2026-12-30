import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Contact.UniversalCurve

noncomputable section

namespace FormsAsCovers.Blur.Contact

open Grand Grand.Descent GaussianFoundations GaussianFoundations.Galois Maass Maass.Descent Filter Topology Far 𝔸 Matrix MeasureTheory HaarGroup

variable {L Ω : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {P : Type} {ε : ℝ} [Tensor Ω] [Complete Ω] [IsRich Ω] {g : GL (Fin n) 𝔸}
  [MulAction (FarGroup n) P] [Points (FarGroup n) P] {C : Maass.Curve Ω (FarGroup n) P} {e : (Sht.line (matrices L) n).Ext C} {v : C.Var} {A : Ω.Sub Unit}

variable (L) in
def Trivial (g : GL (Fin n) 𝔸) : Prop := ∀ X : (Sht (matrices L) n).Sub Unit, Sht.act _ g X = X

theorem thin_move {p : Profile (FarGroup n) → Prop} (h : ∀ᶠ α in thin (FarGroup n), p α) :
    ∀ᶠ α in thin (FarGroup n), ∀ᶠ g : GL (Fin n) 𝔸 in 𝓝 1, p ((actLevel g⁻¹).profile α) := by
  obtain ⟨V, m, δ, d, h⟩ := eventually_thin.1 h
  have c : Continuous fun q : FarGroup n × GL (Fin n) 𝔸 => shift (q.2⁻¹.1 *ᵥ shift.symm q.1) := by fun_prop
  obtain ⟨V', m', N, near, sub⟩ := mem_nhds_prod_iff.1 (c.tendsto' (shift 0, 1) (shift 0) (by simp) m)
  refine eventually_thin.2 ⟨V', m', δ, d, fun α ne k l => mem_of_superset near fun g i => ?_⟩
  have val u : (actLevel g⁻¹).profile α u = α (shift (g.1 *ᵥ shift.symm u)) := by simp [shiftEquiv, 𝔸.mulEquiv]
  refine h _ (fun z => ne ?_) (fun u z => ?_) fun u => (val u).trans_le (l _)
  · ext u; simpa [shiftEquiv, 𝔸.mulEquiv] using DFunLike.congr_fun z (shift (g⁻¹.1 *ᵥ shift.symm u))
  · simpa using @sub (_, g) ⟨k ((val u).symm.trans_ne z), i⟩

theorem excess_inf_le_sum₂ {K : Lin} [Ranked K] {J : Type} (Z : K.Sub Unit) (s : Finset J) (M : J → K.Sub Unit) : exc Z (s.inf M) ≤ ∑ b ∈ s, exc Z (M b) := by
  induction s using Finset.cons_induction with
  | empty => exact (excess_eq_zero₂.2 le_top).le
  | cons _ _ _ h => grw [Finset.inf_cons, Finset.sum_cons, excess_inf_le₂, h]

theorem exists_test_points (a : v.Subbundle₃ A) (H : ℝ) (p : 0 < ε) : ∃ δ > 0, ∀ᶠ α in thin (FarGroup n), ∀ x : P, ∃ s : Finset P, ↑s ⊆ MulAction.orbit (FarGroup n) x ∧
    ∀ B, v.Subbundle₃ B → (∀ S, On S A → On S B) → v.ht B ≤ H → HalfOscillationLe v B α (δ * α.mass) → ∑ y ∈ s, dist (v.val y B) (v.val y A) ≤ δ → exc B A ≤ ε := by
  obtain ⟨T, m, w, o, -⟩ := Oscillation.exists_frame v ((|H| + 3) / ε) A A
  have u := T.unit_pos
  obtain ⟨M, cloud⟩ := v.dist_inf_mark_sections_le m ⟨a.1, o⟩ u
  refine ⟨min T.unit (max M 0 + 1)⁻¹, by positivity, ?_⟩
  filter_upwards [cloud (max M 0 + 1), thin_mass_pos, tendsto_mass_thin.eventually_le_const one_pos] with α cloud pos le x
  obtain ⟨s, sub, d, mass⟩ := Morphisms.exists_disjoint_finset_orbit x M pos le
  refine ⟨s, sub, fun B b on ht osc near => ?_⟩
  have dom : v.dom T B := ⟨b.1, on _ o⟩
  have one y : exc (v.Γ T B) (T.mark (α.about y) (v.val y A)) ≤ (max M 0 + 1)⁻¹ * α.mass * T.unit + dist (v.val y B) (v.val y A) := by
    refine (excess_triangle₄ _ (T.mark (α.about y) (v.val y B)) _).trans (add_le_add ((div_le_iff₀ u).1 ?_) ?_)
    · exact (Oscillation.jets_val_le m dom (v.const_Γ ..) α y).trans ((osc T m dom.2).trans (by gcongr; exact min_le_right ..))
    · unfold Frame.mark; grw [excess_sup_sup, excess_inf_inf, excess_self₃, excess_self₃, excess_le_dist₂]; simp
  have upper : exc (v.Γ T B) (v.Γ T A) ≤ 3 * T.unit := by
    grw [excess_triangle₄ _ ((T.K 0).pow Unit ⊓ s.inf fun y => T.mark (α.about y) (v.val y A)), excess_inf_le₂, excess_eq_zero₂.2 (v.Γ_le ..), excess_inf_le_sum₂,
      excess_le_dist₂ _ (v.Γ T A), cloud s d mass, Finset.sum_le_sum fun y _ => one y, Finset.sum_add_distrib, near, min_le_left, Finset.sum_const, nsmul_eq_mul]
    have := mul_le_of_le_one_left u.le (inv_mul_le_one_of_le₀ mass.2 (by positivity))
    linarith
  have top := v.h0_le_add (Class.inf _ b.1 a.1) (show 0 ≤ T.width by rw [w]; positivity)
  rw [v.h0_of_nonpos _ le_rfl] at top
  rw [excess_eq_rank_sub_rank_inf₂, ← v.Γ_inf m dom ⟨a.1, o⟩, v.rk_Γ m dom, v.rk_Γ m (Class.inf _ dom ⟨a.1, o⟩), ← mul_sub, mul_comm, mul_le_mul_iff_left₀ u] at upper
  have : T.width * exc B A ≤ |H| + 3 := by rw [excess_eq_rank_sub_rank_inf₂]; linarith [v.le_ht b T.width, le_abs_self H]
  rwa [w, div_mul_eq_mul_div, div_le_iff₀ p, mul_le_mul_iff_right₀ (by positivity)] at this

variable (h : IsOver e v)
include h

theorem eventually_exc_act_kernel_le {U} (m : U ∈ v.frames) (ψ : Profile (FarGroup n)) (p : 0 < ε) :
    ∀ᶠ g : linearGL n in 𝓝 1, exc ((h.act g.2).emb (U.K (ψ.about v.pt))) (U.K (ψ.about v.pt)) ≤ ε := by
  have a := v.subbundle_kernel m ψ
  obtain ⟨δ, d, test⟩ := exists_test_points a (2 * v.ht (U.K (ψ.about v.pt))) p
  obtain ⟨α, test, osc⟩ := (test.and (thin_move ((Mirror.thin_oscLe (v := v) ψ (div_pos d U.unit_pos)).and thin_mass_pos))).exists
  obtain ⟨s, sub, test⟩ := test (e.pt 0)
  have t : Tendsto (fun g : linearGL n => g.1) (𝓝 1) (𝓝 1) := continuous_subtype_val.tendsto 1
  have near : Tendsto (fun g : linearGL n => ∑ y ∈ s, dist (v.val y ((h.act g.2).emb (U.K (ψ.about v.pt)))) (v.val y (U.K (ψ.about v.pt)))) (𝓝 1) (𝓝 (∑ y ∈ s, 0)) := by
    refine tendsto_finsetSum _ fun y i => ?_
    obtain ⟨u, rfl⟩ : ∃ u, e.pt u = y := let ⟨u, k⟩ := sub i; ⟨u • 0, (map_smul ..).trans k⟩
    choose X x using h.exists_val a.1
    have c : Continuous X := e.emb.isometry.comp_continuous_iff.1 <| ((v.continuous_val a.1 (e.pt 0)).comp shift.continuous).congr fun u => by simp [x, ← map_smul]
    have k := Sht.continuous_act (X u)
    have k : Continuous fun g : linearGL n => dist (X (g.1⁻¹.1 *ᵥ u)) (X u) + dist (Sht.act _ g.1 (X u)) (X u) := by fun_prop
    refine squeeze_zero (fun _ => dist_nonneg) (fun g => ?_) (k.tendsto' 1 0 (by simp))
    rw [h.val_act _ a.1, ← x, ← x, h.act_emb, Emb.dist_eq, ← (Sht.act _ g.1).dist_eq (X _)]; exact dist_triangle ..
  filter_upwards [t.eventually osc, near.eventually_le_const (by simpa using d), ((continuous_absDet.tendsto 1).comp t).eventually_le_const (u := 2) (by simp)] with g ⟨osc, pos⟩ near det
  have back : (actLevel g.1).profile ((actLevel g.1⁻¹).profile α) = α := by ext; simp [shiftEquiv, 𝔸.mulEquiv]
  refine test _ (((h.act g.2).subbundle_emb_iff a.1).2 a) (fun _ => PartialFieldEmb.on _ a.1) ?_ ?_ near
  · rw [(h.act g.2).ht_eq a.1, scale_actLevel]; exact mul_le_mul_of_nonneg_right det (v.ht_nonneg a)
  · have := (osc U m).hom (h.act g.2) a pos
    rwa [mul_div_cancel₀ _ U.unit_pos.ne', mul_left_comm, ← Level.mass_profile, back] at this

omit h

theorem exists_eq_one : ∃ N ∈ 𝓝 (1 : linearGL n), ∀ g : linearGL n, Trivial L g.1 → (g ∈ N ∨ ∃ u ≠ 0, g.1.1 *ᵥ u = u) → g = 1 := by
  obtain ⟨Ω, _, _, _, P, _, _, C, e, v, _, -, h⟩ := exists_over (Sht.line (matrices L) n) (Sht.isGeneric _ n).isFull_line
  obtain ⟨ψ, pos⟩ := (thin_mass_pos (G := FarGroup n)).exists
  obtain ⟨U, m, w, -⟩ := (Sht.line (matrices L) n).exists_frame (2 * ψ.mass) Set.countable_empty
  have q := mul_pos U.unit_pos pos
  have a := (v.subbundle_kernel (h.frames U m) ψ).1
  refine ⟨_, eventually_exc_act_kernel_le h (h.frames U m) ψ (half_pos q), fun g t c => ?_⟩
  have b := (h.act g.2).field a
  have val u : v.val (e.pt u) ((e.frame U).K (ψ.about v.pt)) = e.emb (U.K (ψ.about u)) := by rw [v.val_K _ (h.frames U m), e.K_about m]
  have val' u := h.val_act g.2 a u
  simp only [val, h.act_emb, t _] at val'
  have small := c.elim id fun ⟨u, ne, fix⟩ => by
    change exc _ _ ≤ _
    rw [eq_of_frequently b a fun ε p => (tendsto_pt (e := e)).frequently (hasBasis_cocompact.frequently_iff.2 fun K k => ?_), excess_self₃]
    · positivity
    obtain ⟨r, out⟩ := not_forall.1 (mt (eq_zero_of_bounded k) ne)
    have : g.1⁻¹.1 *ᵥ u = u := by nth_rw 1 [← fix]; simp
    exact ⟨_, out, by rw [val, val', mulVec_smul, this, dist_self]; exact p.le⟩
  obtain ⟨K, k, out⟩ := hasBasis_cocompact.eventually_iff.1 ((tendsto_pt (e := e)).eventually (Divisor.eventually_disjoint ψ (ψ.about (e.pt 0))))
  have mem u : g.1⁻¹.1 *ᵥ u - u ∈ K := by_contra fun no => by
    have d : Disjoint (ψ.about (g.1⁻¹.1 *ᵥ u)) (ψ.about u) := disjoint_iff.2 <| DFunLike.ext _ _ fun x => by
      have val a b : ψ.about (e.pt a) (e.pt b) = ψ.about a b := by simp only [Divisor.about_apply, ← map_smul, e.injective.eq_iff]
      simpa [val] using DFunLike.congr_fun (disjoint_iff.1 (out no)) (e.pt (x - u))
    have l := ((v.val (e.pt u)).exc_value_le₂ b a).trans small
    rw [val, val', Emb.excess_hom_eq, excess_eq_rank_sub_rank_inf₂, ← U.K_sup, U.rk_K, U.rk_K, Divisor.sup_eq_add d] at l
    simp [w, two_mul, pos.le] at l; linarith
  exact inv_eq_one.1 <| Subtype.ext <| Units.ext <| ext_of_mulVec_single fun i => by
    refine Eq.trans ?_ (one_mulVec _).symm
    exact sub_eq_zero.1 <| eq_zero_of_bounded (u := g.1⁻¹.1 *ᵥ Pi.single i 1 - Pi.single i 1) k fun r => by rw [smul_sub, ← mulVec_smul]; exact mem _

variable (L n) in
theorem eventually_faithful : ∀ᶠ g : GL (Fin n) 𝔸 in 𝓝 1, g ∈ linearGL n → Trivial L g → g = 1 := by
  obtain ⟨N, m, h⟩ := exists_eq_one (L := L) (n := n)
  obtain ⟨M, m, sub⟩ := (mem_nhds_induced ..).1 m
  exact mem_of_superset m fun g i lin t => congrArg Subtype.val (h ⟨g, lin⟩ t (.inl (sub i)))

theorem Trivial.eq_one (t : Trivial L g) (m : g ∈ linearGL n) {u} (ne : u ≠ 0) (fix : g.1 *ᵥ u = u) : g = 1 :=
  congrArg Subtype.val ((exists_eq_one (L := L)).choose_spec.2 ⟨g, m⟩ t (.inr ⟨u, ne, fix⟩))

theorem Trivial.commute (t : Trivial L g) (m : g ∈ linearGL n) {k} (l : k ∈ linearGL n) : Commute g k := by
  have key {k} (l : k ∈ linearGL n) (c : 𝔸) (ne : c ≠ 0) (fix : c • k.1 = c • 1) : Commute g k := by
    refine commutatorElement_eq_one_iff_commute.1 (Trivial.eq_one (L := L) (g := g * k * g⁻¹ * k⁻¹) (fun X => ?_) (by bound) (u := c • 1)
      (fun z => ne (by simpa using congrFun z 0)) ?_)
    · rw [← Sht.act_act _ (mul_mem (mul_mem m l) (inv_mem m)) (inv_mem l), ← Sht.act_act _ (mul_mem m l) (inv_mem m), ← Sht.act_act _ m l, t,
        ← t (Sht.act _ g⁻¹ _)]; simp
    · have : c • (g * k * g⁻¹ * k⁻¹).1 = c • (k * k⁻¹).1 := by
        simp only [Units.val_mul, ← smul_mul_assoc]; rw [smul_mul_assoc, ← mul_smul_comm, fix]; simp
      rw [mulVec_smul, ← smul_mulVec, this]; simp [smul_mulVec]
  rw [← joinGL_parts k, joinGL_mem_linearGL] at l
  rw [← joinGL_parts k, show joinGL (realGL k) (finiteGL k) = joinGL (realGL k) 1 * joinGL 1 (finiteGL k) by rw [← joinGL_parts (_ * _)]; simp]
  refine (key (joinGL_mem_linearGL.2 ⟨l.1, one_mem _⟩) (0, 1) (by simp) ?_).mul_right (key (joinGL_mem_linearGL.2 ⟨one_mem _, l.2⟩) (1, 0) (by simp) ?_) <;>
    ext i j : 1 <;> by_cases q : i = j <;> simp [joinGL, q, one_apply]

end FormsAsCovers.Blur.Contact

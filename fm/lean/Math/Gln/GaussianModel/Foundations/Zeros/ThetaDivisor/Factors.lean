import Gln.GaussianModel.Foundations.Zeros.ThetaDivisor.RankOneFactors
import Gln.GaussianModel.Foundations.CurveSquare.Jets

noncomputable section
namespace GaussianFoundations.Zeros.ThetaDivisorTraces
open Filter Topology
open Rules (Square Factor)
variable {Z : Flow} {L : Lin} [World L] {C : Square L Z} {φ : Z → ℝ} {w : ℝ}

def scale (w : ℝ) : Z := Z.real (-Real.log w)

theorem exp_scale (p : 0 < w) : Z.exp (scale w) = w⁻¹ := by simp [scale, Real.exp_neg, Real.exp_log p]

theorem IsBoundedProfile.profile (h : IsBoundedProfile φ) : IsProfile φ := ⟨h.2, h.1.integrable, h.1.compact⟩

theorem pullback_eq (u : Z) (φ) : Z.pullback u φ = Z.adj (Z.shift u (Z.adj φ)) := by rw [Rules.adj_shift, Rules.adj_adj]

theorem shift_pullback (u z : Z) (φ) : Z.shift z (Z.pullback u φ) = Z.pullback u (Z.shift z φ) := by
  ext; simp [Flow.shift, Flow.pullback, mul_assoc]

variable [C.Wide]

theorem fin_pullback (h : C.Fin φ) (u) : C.Fin (Z.pullback u φ) ∧ C.E (Z.pullback u φ) = Z.exp u * C.E φ := by
  obtain ⟨k, e⟩ := h.adj.shift u
  rw [pullback_eq, C.E_adj k.1, e, C.E_adj h.1]; exact ⟨k.adj, rfl⟩

theorem exists_leading [C.Subadditive] {F G : Factor C} (d : Disjoint F.sites G.sites) {ψ} (h : Rules.IsOpenProfile ψ) (k : C.Fin φ) (z) {ε : ℝ} (p : 0 < ε) :
    ∃ Y, Bdl Y ∧ On G.sites Y ∧ exc Y (G.K (φ + Z.shift z ψ)) ≤ ε ∧
      ∃ δ > 0, ∀ χ α, IsProfile χ → Rules.Thin δ z α → F.Γ (G.K ψ) ⊓ F.K χ ⊓ G.K φ ≤ F.K (χ + α) ⊔ Y := by
  obtain ⟨θ, i, near, -⟩ := h.exists_within (mul_pos G.width_pos p)
  obtain ⟨χ, e, lo, hi⟩ := C.exists_elementary i h
  obtain ⟨δ, q, H⟩ := Factor.leading C hi.adj h.adj
  have fin := (Square.Subadditive.out k (e.fin.shift z).1).1
  refine ⟨_, G.bundle_kernel_of_finite fin, G.on_K _, le_of_mul_le_mul_left ((G.width_mul_excess_kernel_le fin.profile (k.profile.add (h.profile.shift z))).trans ?_) G.width_pos,
    δ, q, fun _ _ a t => by simpa only [Rules.adj_adj, Factor.symm d.symm h] using H d t a k.profile⟩
  rw [sup_eq_right.2 (add_le_add le_rfl fun _ => hi.le h _), Rules.mass_add k.profile (h.profile.shift z),
    Rules.mass_add k.profile (hi.profile.shift z), Rules.mass_shift, Rules.mass_shift]
  linarith [Rules.mass_mono i.profile hi.profile (lo.le e.isOpen)]

theorem exists_pointEnsembleRules [C.Subadditive] [C.Flat] (T : Tr Z) (H : ∀ A : Test Z, 0 ≤ A → C.Fin A ∧ C.E A = T.E A) : Nonempty (PointEnsembleRules L T) := by
  obtain ⟨F, one, d⟩ : ∃ F : ℕ → Factor C, (∀ i, (F i).width = 1) ∧ ∀ {i j}, i ≠ j → Disjoint (F i).sites (F j).sites := by
    obtain ⟨F, e, h⟩ := Square.Wide.out (C := C) one_pos
    obtain ⟨g, c, -⟩ := exists_copies ℕ Set.countable_empty F.countable Set.countable_empty (by simp)
    choose G h using h
    exact ⟨fun i => G (g i), fun i => by simp [(h _).width, e], fun n => by simpa only [(h _).sites] using c.pairwise n⟩
  have sections {i w} {A : L.Sub Unit} (p : 0 < w) (a : C.Alg A) (o : On (F i).sitesᶜ A) (J) :
      w * rk ((F i).Γ (C.tr (scale w) A) ⊓ (F i).van J) = h0 ⊥ A (w - w * C.degree J) := by
    have x := (F i).rk_sections (C.alg_reg (C.alg_tr (scale w) a)) (C.on_tr a o _) le_rfl J
    have y := C.h0_tr a (scale w) (w * (1 - C.degree J))
    rw [(F i).T_width, inf_top_eq, one, one_mul] at x
    rw [exp_scale p, inv_mul_cancel_left₀ p.ne'] at y
    rw [x, y, mul_inv_cancel_left₀ p.ne', mul_one_sub]
  refine ⟨{
    C with
    S i := (F i).sites
    disjoint := d
    K i w φ := (F i).K (Z.pullback (scale w) φ)
    Γ i w A := (F i).Γ (C.tr (scale w) A)
    alg_K i _ _ := (F i).alg_K _
    on_K i _ _ := (F i).on_K _
    bdl_K i _ A p := (F i).bundle_kernel_of_finite (fin_pullback (H A p).1 _).1
    const_Γ i _ _ := (F i).const_Γ _
    on_Γ i _ _ _ a o := (F i).on_Γ Set.subset_union_left (On.inr (C.on_tr a o _))
    Γ_inf i _ _ _ a b := by rw [(C.tr _).map_inf a b, Factor.Γ_inf]
    Γ_const {i} _ _ k o := by rw [C.tr_const _ k, (F i).Γ_const k o]
    rk_Γ p a o := by simpa using sections p a o 0
    rk_K i w φ p h := ?_
    K_sup i w φ ψ h k := ?_
    ht_K i w A p l := ?_
    symm w v A n p := ?_
    leading {y j} w v z ψ f ε n p q pε := ?_
    freeze s w φ X k h := ?_ }⟩
  · have := (F i).rk_K (h.profile.pullback (scale w))
    rw [one, one_mul] at this
    rw [this, mul_max_of_nonneg _ _ p.le, Rules.mass_pullback, exp_scale p, mul_one_sub, mul_inv_cancel_left₀ p.ne', mul_zero]; rfl
  · rw [← (F i).K_sup (h.profile.pullback _) (k.profile.pullback _)]
    exact congrArg _ (funext fun _ => mul_max_of_nonneg _ _ (Z.exp_pos _).le)
  · have pw := (μ_nonneg p).trans_lt l
    obtain ⟨fin, e⟩ := fin_pullback (H A p).1 (scale w)
    have m : Rules.mass (Z.pullback (scale w) A) = w⁻¹ * μ A := by rw [Rules.mass_pullback, exp_scale pw]; rfl
    have n : Rules.comass (Z.pullback (scale w) A) = ν A := by rw [pullback_eq, Rules.comass_adj, Rules.mass_shift, Rules.mass_adj]; rfl
    have pos : 0 < (F i).width - Rules.mass (Z.pullback (scale w) A) := by rwa [one, m, sub_pos, inv_mul_lt_one₀ pw]
    have := tendsto_nhds_unique ((F i).tendsto_defect fin.1 pos.le (by linarith) ((F i).bundle_kernel_inf_truncation fin (by linarith)).1) (Square.Flat.out fin pos)
    rw [add_sub_cancel, (F i).T_width, inf_top_eq, one, one_mul, sub_eq_iff_eq_add, m, n, e, exp_scale pw, (H A p).2] at this
    rw [this, Tr.hgt]; field_simp; ring
  · have h := (fin_pullback (H A p).1 (scale w)).1.1
    rw [Factor.tr_K _ h.profile, Factor.tr_K _ ((isBoundedProfile_of_nonneg (Test.star_nonneg p)).profile.pullback _), Factor.symm (d n) (h.shift _), Rules.adj_shift,
      pullback_eq (scale w), Rules.adj_adj, shift_pullback]; rfl
  · have h := (fin_pullback (H ψ p).1 (scale v)).1.1
    obtain ⟨Y, b, o, e, δ, pδ, k⟩ := exists_leading (d n) (h.shift (scale w)) (fin_pullback (H f q).1 (scale v)).1 ((scale w)⁻¹ * z) pε
    refine ⟨Y, b, o, ?_, ?_⟩
    · convert e using 3; ext; simp [Flow.shift, Flow.pullback, shift, mul_add, mul_assoc]
    filter_upwards [eventually_add_mul_lt pδ 1, eventually_add_mul_lt pδ (Z.exp (scale w))] with η x x' χ χ' l
    rw [Factor.tr_K _ h.profile]
    convert k _ (Z.pullback (scale w) (χ' - χ)) (l.1.profile.pullback (scale w)) ⟨(l.2.profile.sub l.1.profile l.le).pullback _, fun σ => ?_, fun {σ} n => ?_⟩ using 3
    · ext; simp [Flow.pullback, mul_sub]
    · simp only [Flow.pullback, Pi.sub_apply]; nlinarith [l.thin (scale w * σ), Z.exp_pos (scale w)]
    · rw [← dist_mul_left (scale w), mul_inv_cancel_left]
      linarith [l.near ((l.le _).lt_of_ne' (sub_ne_zero.1 (right_ne_zero_of_mul n)))]
  · obtain ⟨y, dom, e, val⟩ := ((C.eventually_dom (C.const_alg k)).and ((C.val_const k).and (s.eventually_all.2 fun i _ => (F i).val_K))).exists
    have val (i hi) := val i hi _ ((h i hi).2.profile.pullback (scale (w i)))
    have dom' := (C.dom y).finsetInf fun i hi => (val i hi).1
    refine ⟨fun i => (F i).van (C.graph y (Z.pullback (scale (w i)) (φ i))), ?_, fun i hi => ⟨(F i).const_van _, (F i).on_van _, fun A a o => ?_⟩⟩
    · rw [← (C.val y).rk_eq ((C.dom y).inf dom dom'), (C.val y).map_inf dom dom', (C.val y).map_finsetInf fun i hi => (val i hi).1, e,
        Finset.inf_congr rfl fun i hi => (val i hi).2]
    · rw [sections (h i hi).1 a o, C.degree_graph y ((h i hi).2.profile.pullback _), Rules.mass_pullback, exp_scale (h i hi).1,
        mul_inv_cancel_left₀ (h i hi).1.ne']; rfl

end GaussianFoundations.Zeros.ThetaDivisorTraces

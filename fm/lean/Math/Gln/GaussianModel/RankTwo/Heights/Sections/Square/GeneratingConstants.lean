import Gln.GaussianModel.RankTwo.Heights.Sections.Square.Constants
import Gln.GaussianModel.RankTwo.Heights.Sections.Square.MeanFarImage

noncomputable section
namespace RankTwoForms.Square.Narrow
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places GaussianFoundations.Graphs GaussianFoundations.Crossings Lin.Sub Filter Topology MeasureTheory Set Real

variable {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Q : Square Θ} {F G : Q.Factor} {x y : ℝ × ℝ}
  {ε H H' M v v' θ : ℝ} {A : Posn → L.Sub Unit} {V : Set Site}

variable (Q) in
structure Scalar (T : Set Site) (ρ H H' : ℝ) (Z : Posn → L.Sub Unit) : Prop where
  countable : T.Countable
  isFn : Q.IsFn₂ Z
  on_sites (t) : On T (Z t)
  pos : 0 < ρ
  rk_eq : grk Z = 1 - ρ
  boundedAtBothEnds₂Cost : BoundedAtBothEndsCost Θ.field (ρ * H) (ρ * H') Z

theorem scalar (f : Fine F 1 y) (g : Fine G 1 x) (d : Disjoint F.sites G.sites) (a b : Posn) :
    Scalar Q (F.sites ∪ G.sites) (area x * area y) (2 * exp a.1) (2 * exp b.1) fun t => probe F y (t + b) ⊔ probe G x a := by
  have off φ : On G.sitesᶜ (F.K φ) := On.compl (F.on_K φ) d.symm
  have p := f.pos; have q := g.pos
  have z : Q.IsFn₂ fun t => probe F y (t + b) ⊔ probe G x a := by simpa [add_comm b] using (IsFn₂.K F (f.profile b)).sup (.const (G.K_mem _))
  refine ⟨F.countable.union G.countable, z, fun t => Class.sup _ (On.inl (F.on_K _)) (On.inr (G.on_K _)), mul_pos q p,
    tendsto_nhds_unique z.tendsto_rk (tendsto_const_nhds.congr fun t => ?_), .of_ht fun t => ⟨z.mem t, Bdl.sup (f.testElement_mem_class _) (g.testElement_mem_class _), ?_⟩⟩
  · have := rk_sup_pow (G.indep_K (off (strip (t + b) y.1 y.2)) (strip a x.1 x.2))
    simp [f.rk_eq, g.rk_eq] at this; linarith
  · grw [g.ht_sup (f.testElement_mem_class _) (off _), f.ht_le, f.rk_eq, Prod.fst_add, exp_add]; linarith

theorem exists_fills [HasCopies L] [Q.Crossings] (f : Q.IsFn₂ A) (c : BoundedAtBothEndsCost Θ.field H H' A) (cV : V.Countable) (a : Posn) (h : 0 < H) (p : 0 < v) (p' : 0 < v')
    (l : v ≤ M) (thick : 0 < θ) (room : θ ≤ 1) (e : 0 < ε) : ∃ T ρ Z Γ, Disjoint V T ∧ Scalar Q T ρ (2 * v') (2 * v) Z ∧ Neutral Γ ∧
      (∀ᶠ t in Posn.atTop, ∀ B, Bdl B → On Tᶜ B → exc Γ (B ⊔ Z t) ≤ ρ * (2 * exc (A t) B + ht B / (M * exp t.1) + ε)) ∧
      ∀ τ, θ * (v * exp (a.1 + 1)) ≤ τ →
        ρ * (grk A - H' / v - ε - 4 * rayNum * M * H / (v * v' * θ)) ≤ rayNum * ∫ u in Heights.classBox a, Q.taylor τ u (fun _ => Γ) Z := by
  obtain ⟨b, rfl⟩ : ∃ b : Posn, exp b.1 = v := ⟨(_, 0), exp_log p⟩
  obtain ⟨s, rfl⟩ : ∃ s : Posn, exp s.1 = v' := ⟨(_, 0), exp_log p'⟩
  obtain ⟨η, e', small⟩ := exists_small (fun η => max η (max (2 * η) (η + rayNum * (η / θ + η)))) (min H ε) (by simp [h, e])
  simp only [max_lt_iff, lt_min_iff] at small
  obtain ⟨S, cS, on⟩ := f.sites
  obtain ⟨F, w, dF⟩ := Q.exists_factor_eq (cV.union cS) one_pos
  rw [Nat.cast_one] at w; rw [disjoint_union_left] at dF
  have c' : BoundedAtBothEndsCost Θ.field H (H' / exp b.1) fun t => A (t - b) := by
    have := c.scale f.mem 0 (-b); unfold scale at this
    simpa [Θ.tr_zero (f.mem _), exp_neg, inv_mul_eq_div, ← sub_eq_add_neg] using this
  obtain ⟨U, u, bdl, low, rank, fills, obeys⟩ := exists_polynomials (f.sub_const b) c'.fst (fun _ => On.compl (on _) dF.2.symm) w
    (profile_classStrip (ξ := a + b) thick.le) c'.snd ((one_le_div p).2 l) (mass_classStrip.trans_le ((div_le_self thick.le one_le_rayNum).trans room)) e'
  rw [tendsto_nhds_unique (f.sub_const b).tendsto_rk (f.tendsto_rk.comp (by simpa only [sub_eq_add_neg] using Posn.tendsto_add_cocompact (-b)))] at rank
  obtain ⟨S', cS', on'⟩ := exists_on U
  obtain ⟨G, w', dG⟩ := Q.exists_factor_eq (cV.union (F.countable.union cS')) one_pos
  rw [Nat.cast_one] at w'; simp only [disjoint_union_left] at dG
  have off := On.compl on' dG.2.2.symm
  have off' φ : On G.sitesᶜ (F.K φ) := On.compl (F.on_K φ) dG.2.1.symm
  obtain ⟨y, fy, obeys, far⟩ := ((fine w one_pos).and_frequently (obeys.and_frequently (far_mean (η := 1) w thick e' (a + b)))).exists
  obtain ⟨x, fx, Γ, n, near, full⟩ := ((fine w' one_pos).and (exists_constant u bdl off w' s (mul_pos fy.pos e'))).exists
  have := fx.pos; have := fy.pos; have := p.trans_le l
  refine ⟨_, _, _, Γ, disjoint_union_right.2 ⟨dF.1, dG.1⟩, scalar fy fx dG.2.1 s b, n, ?_, fun τ deep => ?_⟩
  · filter_upwards [(Posn.tendsto_add_atTop b).eventually obeys] with t obeys B k o
    specialize obeys B k (On.mono o (by simp))
    rw [add_sub_cancel_right, show M / exp b.1 * exp (t + b).1 = M * exp t.1 by rw [Prod.fst_add, exp_add]; field_simp] at obeys
    grw [← sup_assoc, fx.excess_sup_probe_le Γ off (Class.sup _ (On.mono o (by simp)) (off' _)), near, obeys, ← small.2.2.1]; linarith
  specialize far G x dG.2.1 fx s τ Γ (by rwa [Prod.fst_add, add_right_comm, exp_add, mul_comm _ (exp b.1)])
  simp only [← Heights.integral_classBox_add, ← Q.taylor_add_const b] at far
  have jets : area x * exc U (F.K (classStrip (a + b) θ)) - exc U (Γ ⊔ probe G x s) ≤ exc Γ (F.K (classStrip (a + b) θ) ⊔ probe G x s) := by
    grw [← fx.excess_sup_probe_eq_area_mul off (off' _) s, excess_triangle₄ U (Γ ⊔ probe G x s) (F.K _ ⊔ _), excess_sup_le₂ Γ, excess_eq_zero₂.2 le_sup_right]; simp
  grw [fy.small] at full
  grw [← far, ← jets, full, ← fills, mass_classStrip, ← rank, low, ← small.2.2.2, show H + η ≤ H + H by linarith [small.1.1]]
  apply le_of_eq; field_simp; ring

end RankTwoForms.Square.Narrow

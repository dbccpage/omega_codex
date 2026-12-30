import Gln.GaussianModel.QuaternionForms.GlobalCurve.Cover.Crossing.SheafLengths
import Gln.GaussianModel.QuaternionForms.GlobalCurve.Cover.RiemannRochTheorems
import Gln.GaussianModel.Foundations.Motives.GaloisCurves.ArithmeticCurve
import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.Cover

noncomputable section
namespace QuaternionForms.Global.Export.Crossing
open GaussianFoundations GaussianFoundations.Integers Lin.Sub Sheaf Places Graphs GaussianFoundations.Crossings Filter Topology MeasureTheory
open GaussianFoundations.Motives.GaloisCurveConstruction (Span)
variable {Λ Λ' : Lin} [World Λ] [World Λ'] {Θ : Theta Λ} {Z : GaussianFoundations.Flow} {N : Integers.Cover Θ Z} {ι μ : Type} [Finite ι] [Finite μ]
  {β B C P Q : Profile Z} {w : ℕ} {κ : Measure Z}

theorem haar_eq : haar Z = volume := 
  (haar_unique (Z.measurePreserving_pos.2.trans (ite_eq_left fun t => ⟨Z.real t, by simp [pos_flow]⟩).symm)).symm
theorem mass_eq (P : Profile Z) : GaussianFoundations.Rules.mass P = P.mass := P.mass_eq.symm
theorem isProfile (P : Profile Z) : GaussianFoundations.IsProfile P := P.isOpenProfile.profile
theorem within {U} (h : tsupport P ⊆ U) : Zeros.Within U P := ⟨P.continuous, P.compact, P.nonneg, h⟩

theorem sup_eq (d : Disjoint (tsupport B) (tsupport C)) : B ⊔ C = B + C := by
  ext σ
  obtain h | h := not_and_or.1 fun h : σ ∈ tsupport B ∧ _ => d.le_bot h <;> simp [image_eq_zero_of_notMem_tsupport h]

theorem one_notMem (d : Disjoint (tsupport B) (tsupport C)) : 1 ∉ tsupport (B.adj.conv C) := by
  rw [Profile.tsupport_conv]
  rintro ⟨σ, m, τ, n, e⟩
  exact d.le_bot ⟨by simpa [eq_inv_of_mul_eq_one_left e] using m, n⟩

section
variable {s : Span Λ' Λ} {X Y : Λ.Sub ι} {X' Y' : Λ'.Sub ι} {U V : Λ.Sub μ} {U' : Λ'.Sub μ}

theorem rel_perm (g) : s.Rel X' X → s.Rel (perm g X') (perm g X) := by rintro ⟨X, rfl, rfl⟩; exact ⟨_, s.i.map_perm g X, s.j.map_perm g X⟩

theorem rel_mixed : s.Rel X' X → s.Rel U' U → s.Rel (X'.left μ ⊔ U'.right ι) (X.left μ ⊔ U.right ι) := by
  rintro ⟨X, rfl, rfl⟩ ⟨U, rfl, rfl⟩; exact ⟨X.left μ ⊔ U.right ι, by simp⟩

theorem rel_height (h : s.Rel X' X) (k : s.Rel Y' Y) (x : Bdl X) (y : Bdl Y) : height (sheaf X' ⊔ sheaf Y') = height (sheaf X ⊔ sheaf Y) := by
  obtain ⟨X, rfl, rfl⟩ := h; obtain ⟨Y, rfl, rfl⟩ := k
  rw [Ext.bdl_iff] at x y
  simp only [height_sheaf_sup, Ext.bdl_iff, ← Hom.map_inf, Ext.ht_eq, x, y, Bdl.inf]

theorem isBundle_of_rel (h : s.Rel X' X) (x : Bdl X) : Bdl X' := by obtain ⟨X, rfl, rfl⟩ := h; rwa [Ext.bdl_iff] at *

theorem mixed_pairs {S} (x : (Bdl ⊓ On Sᶜ) X) (y : (Bdl ⊓ On Sᶜ) Y) (u : (Bdl ⊓ On S) U) (v : (Bdl ⊓ On S) V) :
    mixed (sheaf X ⊔ sheaf Y) (sheaf U ⊔ sheaf V) = sheaf (X.left μ ⊔ U.right ι) ⊔ sheaf (Y.left μ ⊔ V.right ι) := by
  rw [sheaf_left_sup_right (On.indep_compl u.2 x.2).symm x.1 u.1, sheaf_left_sup_right (On.indep_compl v.2 y.2).symm y.1 v.1, sup_sup_sup_comm]
  simp only [mixed, ← product_top, ← top_product]
  rw [sup_product (by simp) (by simp), product_sup (by simp) (by simp)]

end

variable (M : Model N)

def cross (w : ℕ) (B C : Profile Z) : Λ.Sheaf (Fin w) := sheaf (perm M.swap (M.K w B)) ⊔ sheaf (perm M.swap (M.K w C))

structure Pair (w : ℕ) (B C : Profile Z) : Prop where
  left : M.Mild B
  right : M.Mild C
  disjoint : Disjoint (tsupport B) (tsupport C)
  mass : B.mass + C.mass < w

theorem lies_cross (w B C) : Lies (Set.range M.frame)ᶜ (cross M w B C) := Class.sup _ (lies_sheaf (M.off_K ..)) (lies_sheaf (M.off_K ..))
theorem on_curve (w P) : On (Set.range M.frame) (M.curve.K w P) := On.mono (M.curve.on_K w P) M.sites

theorem off_curve (w P) : On (Set.range M.frame)ᶜ (perm M.swap (M.curve.K w P)) :=
  On.compl (On.image (on_curve M w P) _) (by rw [Laurent.Frame.image_range, Set.disjoint_range_iff]; exact Laurent.Frame.apart_frame.1 M.apart)

theorem exists_mild (g : β.FitsInside P Q) : ∃ β' Q', M.Mild β' ∧ M.Mild Q' ∧ β ≤ β' ∧ Q' ≤ Q ∧ β'.FitsInside P Q' := by
  obtain ⟨_, _, _, b, p, q, g⟩ := g.exists_room
  obtain ⟨β', m, b, b'⟩ := M.exists_mild b; obtain ⟨Q', n, q', q⟩ := M.exists_mild q
  exact ⟨β', Q', m, n, b.le, q.le, g.mono b'.le p.le q'.le⟩

variable {M}

theorem isBundle_curve_kernel (m : M.Mild P) (w) : Bdl (M.curve.K w P) := isBundle_of_rel (M.rel_K w P) (m.good w).bdl

namespace Pair
variable (h : Pair M w B C)
include h

theorem sup_K : M.K w B ⊔ M.K w C = ⊤ := eq_of_le_of_rk_le le_top <| by
  have := rk_sup_add_inf (M.K w B) (M.K w C); have := h.mass; have := B.mass_nonneg; have := C.mass_nonneg
  simp only [← M.K_sup, M.rk_K, sup_eq h.disjoint, Profile.mass_add, rk_top, Nat.card_fin] at *
  grind

theorem full : sat (cross M w B C) = ⊤ := by
  rw [cross, Hom.map_sup, sat_sheaf ((h.left.good w).copy _).bdl, sat_sheaf ((h.right.good w).copy _).bdl, ← Hom.map_sup, h.sup_K]; simp

theorem height_curve : height (sheaf (M.curve.K w B) ⊔ sheaf (M.curve.K w C)) = height (cross M w B C) := by
  rw [rel_height (M.rel_K ..) (M.rel_K ..) (h.left.good w).bdl (h.right.good w).bdl, ← height_move M.swap, Hom.map_sup, move_sheaf, move_sheaf, cross]

theorem height_eq (k : M.curve.square.energy.Crosses κ) : .ofReal (height (cross M w B C)) = ∫⁻ σ, .ofReal (B.adj.conv C σ) ∂κ := by
  have e {P : Profile Z} (m : M.Mild P) (l : P.mass < w) : ht (M.curve.K w P) = (w - P.mass) * GaussianFoundations.Rules.comass P + M.curve.square.E P := by
    simpa [mass_eq] using M.curve.ht_K_eq_energy m (w := w) (by rwa [mass_eq]) le_rfl
  have b : M.curve.square.energy.Tame B := ⟨h.left, B.continuous⟩; have c : M.curve.square.energy.Tame C := ⟨h.right, C.continuous⟩
  have f := k.finite (B.adj.conv C).compact (one_notMem h.disjoint)
  rw [← ofReal_integral_eq_lintegral_ofReal ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal (.of_forall (by simp))).2 (Profile.lintegral_lt_top f)⟩
    (.of_forall (by simp))]
  simp only [Profile.adj_conv_apply, haar_eq, discExp_flow_eq_exp, ← k.len Zeros.Energy.Tame.zero b c h.disjoint, GaussianFoundations.Rules.Square.energy_len]
  have m := h.mass; have := B.mass_nonneg; have := C.mass_nonneg
  have s : GaussianFoundations.Rules.comass ⇑(B + C) = GaussianFoundations.Rules.comass B + GaussianFoundations.Rules.comass C := by
    simpa [GaussianFoundations.Rules.comass, mul_add] using integral_add b.integrable_exp c.integrable_exp
  rw [← h.height_curve, height_sheaf_sup (isBundle_curve_kernel h.left w) (isBundle_curve_kernel h.right w), ← M.curve.K_sup (isProfile B) (isProfile C),
    show ⇑B ⊔ ⇑C = ⇑(B + C) from congrArg DFunLike.coe (sup_eq h.disjoint), e h.left (by linarith), e h.right (by linarith), e (P := B + C) (b.add c).fin (by simpa), s]
  congr 1
  simp [GaussianFoundations.Rules.Square.cross, mass_eq, show ⇑(B + C) = ⇑B + ⇑C from rfl]; ring

theorem exists_width {ε : ℝ} (p : 0 < ε) : ∃ j, ∀ k (l : j ≤ k),
    rk ((M.D k w B ⊔ M.D k w C).comap ((Mat.widen l).left _)) ≤ j * w - height (cross M w B C) + ε := by
  have d (P : Profile Z) : M.curve.σ.Dom (sheaf (perm M.swap (M.curve.K w P))) :=
    M.curve.σ.dom_sheaf (M.curve.reg_of_alg (by simp)) (On.mono (off_curve M w P) (by simpa using M.sites))
  let F : M.Λ'.Sheaf (Fin w) := sheaf (perm M.swap (M.curve.K w B)) ⊔ sheaf (perm M.swap (M.curve.K w C))
  obtain ⟨j, e⟩ := (((tendsto_H1 (bot_le (a := F))).comp tendsto_natCast_atTop_atTop).eventually_le_const p).exists
  refine ⟨j, fun k l => ?_⟩
  obtain ⟨X, x, x'⟩ := h.left.rel_D k w; obtain ⟨Y, y, y'⟩ := h.right.rel_D k w
  have r := rk_mono (Lin.Sub.comap_mono ((Mat.widen l).left _) (M.curve.σ.sup_Γ_le (k := k) (d B) (d C)))
  rw [← x, ← y, ← Hom.map_sup, ← Hom.map_comap, Emb.rk_eq, Sections.comap_widen, Sections.rk_Γ_eq _ (Class.sup _ (d B) (d C)),
    rel_height (rel_perm _ (M.rel_K ..)) (rel_perm _ (M.rel_K ..)) ((h.left.good w).copy _).bdl ((h.right.good w).copy _).bdl] at r
  grw [← x', ← y', ← Hom.map_sup, ← Hom.map_comap, Emb.rk_eq, r, rk_le_card, ← e]; simp [cross, F]

variable [Large Λ] (f : B.adj.FitsInside C P) (o : 1 ∉ tsupport P)
include f o

theorem excAt_eq_zero (g : β.FitsInside P Q) (j : ℕ) : ∀ᵐ v, ∀ a > 0, 0 < tail (sheaf (M.curve.K w B) ⊔ sheaf (M.curve.K w C)) v a →
    excessAtDepth (M.curve.K j Q) (M.curve.K j β) v a = 0 := by
  have := GaussianFoundations.Zeros.riemann Main.riemann; have := arith (Motives.GaloisCurveConstruction.arithmetic M.R)
  have below {B C P : Profile Z} (f : B.FitsInside C P) x (m : x ∈ tsupport B) y (n : y ∈ tsupport C) : M.curve.Below (P (x * y)) (B x) (C y / Z.exp x) :=
    (binomial M.curve).below (B.nonneg x) (div_nonneg (C.nonneg y) (Z.exp_pos x).le) (f x m y n)
  obtain ⟨B₁, C₁, b, c, lb, lc, -, -, bound⟩ := Inside.bound (c := M.curve)
    ⟨P.isOpenProfile, ⟨B.adj.compact, B.adj.continuous, B.adj.nonneg⟩, ⟨C.compact, C.continuous, C.nonneg⟩, below f⟩ o
  have at' {k : ℕ} {B C : Profile Z} (l : (B ⊔ C).mass ≤ k) (v a) : excessAtDepth (M.curve.K k C) (M.curve.K k B) v a = B.mass - M.curve.crossTail B C v a := by
    simpa [mass_eq, show ⇑(0 : Profile Z) = 0 from rfl] using excAt_curve (c := M.curve) (k := k) (isProfile 0) (isProfile B) (isProfile C)
      (by rw [show ⇑B ⊔ ⇑C = ⇑(B ⊔ C) from rfl, mass_eq, mass_eq]; simpa) v a
  filter_upwards [M.curve.isLocal] with v l a p t
  have e := at' (k := w) (B := B) (C := C) (by simpa [sup_eq h.disjoint] using h.mass.le) v a
  rw [excAt_eq (isBundle_curve_kernel h.right w) (isBundle_curve_kernel h.left w), sup_comm, M.curve.rk_K (isProfile B), ← B.mass_eq,
    max_eq_left (by linarith [h.mass, C.mass_nonneg]), Nat.card_fin] at e
  have lt : a < ∫ z, P z ∂M.curve.κ v := not_le.1 fun le => by
    have := crossTail_mono (c := M.curve) (v := v) (a := a) (isProfile B) (isProfile C) b.self.profile c.self.profile
      (fun σ => by simpa [Flow.adj, discExp_flow_eq_exp, Z.exp_pos] using GaussianFoundations.Rules.Within.le ⟨isProfile _, B.adj.continuous, lb⟩ b.fin.adj.1 σ⁻¹)
      (GaussianFoundations.Rules.Within.le ⟨isProfile _, C.continuous, lc⟩ c.fin.1)
    linarith [crossTail_of_le b.self.profile c.self.profile (bound v _ l.toIsLimit) le]
  have z := l.vanishes (within (P := β) (by simp)) (within (by simpa)) Q.isOpenProfile (below g)
  obtain m | m := le_or_gt (j : ℝ) (GaussianFoundations.Rules.mass β)
  · grw [← z a ⟨p.le, lt⟩, crossTail_comm (isProfile β) (isProfile Q), crossTail_le_mass (isProfile Q) (isProfile β)] at m
    refine le_antisymm ?_ (by simp)
    grw [excessAt_le_excess, excess_le_rk₂, M.curve.rk_K (isProfile Q)]; simpa [GaussianFoundations.Rules.mass] using m
  obtain ⟨k, k₁, k₂⟩ := ((eventually_ge_atTop j).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop (β ⊔ Q).mass)).exists
  have := excTo_widen (c := M.curve) (v := v) (a := ∫ z, P z ∂M.curve.κ v) k₁ (isProfile β) m (M.curve.K k Q)
  rw [M.curve.comap_widen_K, (excTo_eq_zero (X := M.curve.K k Q)).2 fun b m => by simp [at' k₂, z b m, mass_eq]] at this
  exact excTo_eq_zero.1 (this.antisymm (by simp)) a ⟨p.le, lt⟩

theorem mixed_eq (g : β.FitsInside P Q) (b : M.Mild β) (q : M.Mild Q) (j : ℕ) :
    mixed (cross M w B C) (sheaf (M.K j β)) = mixed (cross M w B C) (sheaf (M.K j Q) ⊔ sheaf (M.K j β)) := by
  let F : M.Λ'.Sheaf (Fin w) := sheaf (M.curve.K w B) ⊔ sheaf (M.curve.K w C)
  have e : Sheaf.move M.swap F = sheaf (perm M.swap (M.curve.K w B)) ⊔ sheaf (perm M.swap (M.curve.K w C)) := by simp [F, move_sheaf]
  have key {Q} (q : M.Mild Q) : height (mixed (Sheaf.move M.swap F) (sheaf (M.curve.K j Q) ⊔ sheaf (M.curve.K j β))) =
      height (mixed (cross M w B C) (sheaf (M.K j Q) ⊔ sheaf (M.K j β))) := by
    have x := ((h.left.good w).copy M.swap).bdl; have y := ((h.right.good w).copy M.swap).bdl; have u := (q.good j).bdl; have v := (b.good j).bdl
    rw [e, cross, mixed_pairs ⟨x, M.off_K ..⟩ ⟨y, M.off_K ..⟩ ⟨u, M.on_K ..⟩ ⟨v, M.on_K ..⟩, mixed_pairs ⟨by simp [isBundle_curve_kernel h.left], off_curve M ..⟩
      ⟨by simp [isBundle_curve_kernel h.right], off_curve M ..⟩ ⟨isBundle_curve_kernel q j, on_curve M ..⟩ ⟨isBundle_curve_kernel b j, on_curve M ..⟩]
    exact rel_height (rel_mixed (rel_perm _ (M.rel_K ..)) (M.rel_K ..)) (rel_mixed (rel_perm _ (M.rel_K ..)) (M.rel_K ..)) (by in_class) (by in_class)
  have d (Q) : Sheaf.Apart (Sheaf.move M.swap F) (sheaf (M.curve.K j Q)) := .symm <|
    Lies.apart_compl (lies_sheaf (on_curve M ..)) (e ▸ Class.sup _ (lies_sheaf (off_curve M ..)) (lies_sheaf (off_curve M ..)))
  have s : sat F = ⊤ := by
    have := h.sup_K
    obtain ⟨X, x, x'⟩ := M.rel_K w B; obtain ⟨Y, y, y'⟩ := M.rel_K w C
    rw [← x', ← y', ← Hom.map_sup, ← M.span.j.toLax.map_top, Emb.eq_iff] at this
    rw [Hom.map_sup, sat_sheaf (isBundle_curve_kernel h.left w), sat_sheaf (isBundle_curve_kernel h.right w), ← x, ← y, ← Hom.map_sup, this]; simp
  have z : hid F = 0 := by
    simpa using hid_sheaf_sup_eq_ht (c := M.curve) (k := w) .zero h.left h.right h.disjoint (by rw [zero_add]; exact (mass_eq (B + C)).trans_lt (by simpa using h.mass))
  refine eq_of_le (mixed_mono le_sup_right) (by simp [sat_mixed h.full]) ?_
  rw [← key q, ← sup_idem (sheaf (M.K j β)), ← key b, sup_idem]
  refine height_mixed_le (by rw [sat_move, s]; simp) (by rwa [hiddenDegree_move]) (d _) ((d _).sup_right (d _)) ((h.excAt_eq_zero f o g j).mono fun v k a p t => ?_)
  have := k a p (by rwa [tail_move] at t)
  rw [excAt_eq (isBundle_curve_kernel q j) (isBundle_curve_kernel b j)] at this
  rw [tail_sheaf, sheafCorank_sheaf (isBundle_curve_kernel b j)]; linarith

theorem tail_eq (g : β.FitsInside P Q) (b : M.Mild β) (q : M.Mild Q) (j : ℕ) {v a} (t : 0 < tail (cross M w B C) v a) :
    tail (sheaf (M.K j Q) ⊔ sheaf (M.K j β)) v a = j - rk (M.K j β) := by
  have d (Q) := (Lies.apart_compl (lies_sheaf (M.on_K j Q)) (lies_cross M w B C)).symm
  simpa [tail_mixed (d β), tail_mixed ((d Q).sup_right (d β)), t.ne', tail_sheaf, sheafCorank_sheaf (b.good j).bdl] using
    congrArg (tail · v a) (h.mixed_eq f o g b q j).symm

theorem val_le (g : β.FitsInside P Q) (j : ℕ) {v a} (t : 0 < tail (cross M w B C) v a) : val v (M.K j Q) ≤ val v (M.K j β) := by
  obtain ⟨β', Q', b, q, l, l', g⟩ := exists_mild M g
  have := excess_val_le_excessAt (M.K j Q') (M.K j β') v a
  rw [excAt_eq (q.good j).bdl (b.good j).bdl, h.tail_eq f o g b q j t] at this
  grw [M.K_anti j l', ← M.K_anti j l]
  exact excess_eq_zero₂.1 (le_antisymm (by simpa using this) (by simp))

omit h f in
variable (M) in
theorem _root_.QuaternionForms.Global.Export.Crossing.exists_killer : ∃ β Q j, Pair M j Q β ∧ β.FitsInside P Q ∧ rk (M.K j β) < j := by
  obtain ⟨Q₁, i, s⟩ := P.exists_inside_subset isOpen_compl_singleton (Set.subset_compl_singleton_iff.2 o)
  obtain ⟨Q, q, i, i'⟩ := M.exists_mild i
  have : (tsupport Q)ᶜ ∈ 𝓝 1 := (isClosed_tsupport _).compl_mem_nhds fun m => s (subset_tsupport _ (i'.pos m).ne') rfl
  obtain ⟨δ, ⟨γ, l, -, k⟩, n⟩ := ((Profile.thin_room (i.thin_left.and (Profile.thin_subset this))).and (Profile.thin_ne_zero 1)).exists
  obtain ⟨β, b, l, l'⟩ := M.exists_mild l
  have p := (Profile.mass_pos.2 n).trans_le (Profile.mass_mono l.le)
  obtain ⟨j, m⟩ := exists_nat_gt (Q.mass + β.mass)
  obtain ⟨f, d⟩ := k β (Profile.mass_pos.1 p) l'.le
  exact ⟨β, Q, j, ⟨q, b, Set.subset_compl_iff_disjoint_left.1 d, m⟩, f, by rw [M.rk_K]; apply max_lt <;> linarith [Q.mass_nonneg]⟩

theorem area_eq : area (cross M w B C) = .ofReal (height (cross M w B C)) := by
  obtain ⟨β, Q, j, k, g, r⟩ := exists_killer M o
  have d (Q) := (Lies.apart_compl (lies_sheaf (M.on_K j Q)) (lies_cross M w B C)).symm
  rw [Crossing.area_eq h.full, hiddenLength_eq_zero h.full (by simp [sat_sheaf, (k.left.good j).bdl, (k.right.good j).bdl, k.sup_K]) (k.right.good j).bdl
    (by simpa) (d β) ((d Q).sup_right (d β)) (h.mixed_eq f o g k.right k.left j), sub_zero]

end Pair
end QuaternionForms.Global.Export.Crossing

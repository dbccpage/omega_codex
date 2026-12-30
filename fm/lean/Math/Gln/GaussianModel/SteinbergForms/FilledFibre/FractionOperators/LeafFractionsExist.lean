import Gln.GaussianModel.SteinbergForms.FilledFibre.FractionOperators.LeafFractions
import Gln.GaussianModel.SteinbergForms.FilledFibre.Cells.ApproximateSurjectivity
import Gln.GaussianModel.SteinbergForms.FilledFibre.Cells.BranchExistence
import Gln.GaussianModel.SteinbergForms.Leaf.PotentialTheory.BerkovichTopology

noncomputable section
namespace SteinbergForms.Filling.Stage
open GaussianFoundations Maass RankTwoForms ValuedField Filter Set Topology MeasureTheory MulOpposite SteinbergForms.Leaf Cells
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Datum (ℓ)
open scoped NNReal Pointwise MatrixGroups
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L : Setting K (m + 1) Γ G}

inductive Regime {S : Shape} (D : Discs S) (Y : Set (Pt (m + 1))) : (Pt (m + 1) → ℝ≥0) → Prop
  | fixed : D.outer = S.wide → D.rise = 0 → Regime D Y 1
  | tiny (y) : D.outer = D.inner → D.rise = Real.logb ℓ (S.wide / D.inner) → (∀ z ∈ Y, ‖z.base - y‖ ≤ D.inner) →
    Regime D Y fun z => max 1 (‖z.base - y‖₊ / D.inner.toNNReal)

inductive Mode (P : CellParameters G) {S : Shape} (D : Discs S) (Y : Set (Pt (m + 1))) : (Pt (m + 1) → ℝ≥0) → Prop
  | fixed : D.outer = S.wide → D.rise = 0 → Mode P D Y 1
  | tiny (y) (x : ℝ) : D.outer = D.inner → x ≤ 1 ∧ D.rise = x * Real.logb ℓ (S.wide / D.inner) ∧ (x = 1 ∨ P.depth ≤ P.err * D.rise) →
    (∀ z ∈ Y, ‖z.base - y‖ ≤ D.inner) → Mode P D Y fun z => max 1 (‖z.base - y‖₊ / D.inner.toNNReal) ^ x

theorem Regime.mode {P : CellParameters G} {S : Shape} {D : Discs S} {Y : Set (Pt (m + 1))} {β} : Regime D Y β → Mode P D Y β
  | .fixed a b => .fixed a b
  | .tiny y a b c => by simpa only [NNReal.rpow_one] using Mode.tiny (P := P) y 1 a (by simpa) c

namespace Making
variable {Y V : Set (Pt (m + 1))} {A : Leaf.Annulus} {μ ν : ℝ}

open Potential in
theorem ball_around (h : V ∈ around Y) : ∀ᶠ r in 𝓝[>] 0, ∀ y ∈ Y, ∀ z, apart y z ≤ r → z ∈ V := by
  have := le_close (B := Y) (l := tight _ ⊓ 𝓟 {p | p.1 ∈ Y}) (mem_inf_of_right (mem_principal_self _)) (fun s g m a b l => mem_inf_of_left <| (tight_near m l.pos).mono fun p e =>
    ⟨fun h => by simpa using nn_sub_lt (lt_of_le_of_lt h l) e, fun h => by simpa using nn_add_lt e (lt_of_le_of_lt h l)⟩) h
  obtain ⟨r, p, k⟩ := (Metric.nhds_basis_ball.comap _).mem_iff.1 (mem_inf_principal.1 this)
  filter_upwards [Ioo_mem_nhdsGT p] with _ o y m z d using @k (y, z) (mem_ball_zero_iff.2 (((norm_sub_rev ..).trans_le d).trans_lt o.2)) m

open Potential in
theorem exists_thick {W} (l : ν < μ) : A.Inner μ W Y → ∃ V, A.Inner ν W V ∧ ∀ᶠ r in 𝓝[>] 0, ∀ y ∈ Y, ∀ z, apart y z ≤ r → z ∈ V
  | ⟨b, c, p, s⟩ => let ⟨_, m, a⟩ := around_bounded b
    ⟨_, ⟨a.1.subset inter_subset_left, _, half_pos p, inter_subset_right⟩, ball_around <| inter_mem m <| (around_base b (fun _ m => (s m).1) l).and <|
      W.eventually_all.2 fun w k => ((slow_wall b w.1 w.2).gt (fun _ m => (s m).2 w k) (half_lt_self p)).mono fun _ => le_of_lt⟩

theorem moves_near {C : Set SL(m + 1, ℚ_[ℓ])} (c : IsCompact C) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ r in 𝓝[>] 0, ∀ γ ∈ C, ∀ y z : Pt (m + 1), apart y z ≤ r → apart (γ • y) (γ • z) ≤ ε := by
  obtain ⟨⟨R, b⟩, d, q, H⟩ := And.intro (c.bddAbove_image (f := fun γ => ‖fun i j => γ.1 i j‖₊) (by fun_prop)) (Roots.exists_le_height SteinbergRankThree.Half.Cl p)
  obtain ⟨e, o, l⟩ := exists_pos_mul_lt q R
  obtain ⟨r, o, k⟩ := Roots.exists_le_norm SteinbergRankThree.Half.Cl o
  filter_upwards [Ioo_mem_nhdsGT o] with _ o γ m y z h
  simp only [apart, pi_norm_le_iff_of_nonempty] at h ⊢
  refine fun i j => le_of_not_ge fun a => l.not_ge ((H _ a).trans ?_)
  rw [show ((γ • z).entry - (γ • y).entry) i j = ∑ u, γ.1 i u • (z.entry - y.entry) u j by
    change z.site (γ.1 i) j - y.site (γ.1 i) j = _; simp [Shtuka.site_apply, smul_sub]]
  refine Finset.sum_induction _ (fun x : Roots SteinbergRankThree.Half.Cl => x.height ≤ R * e) (fun _ _ => Roots.height_add_le) (by simp) fun u _ => (Roots.height_smul ..).trans_le ?_
  exact mul_le_mul' (pi_nnnorm_le_iff.1 (pi_nnnorm_le_iff.1 (b ⟨γ, m, rfl⟩) i) u) (le_of_not_ge fun a => o.2.not_ge ((k _ a).trans (h u j)))

theorem exists_inside (A : Leaf.Annulus) (x) {d : ℚ} (H : Finset (_ × ℚ)) (p : 0 < d)
    (l : ∀ y, ‖y - x‖₊ ≤ Leaf.pw d → (∀ h ∈ H, Leaf.pw h.2 ≤ ‖y - h.1‖₊) → y ∈ A.set ν) (o : 0 < ν) :
    ∃ B : Leaf.Annulus, B.set 0 ⊆ A.set ν ∧ B.centre = x ∧ B.depth = d ∧ B.holes = H :=
  let ⟨c, q, k⟩ := A.off
  ⟨⟨x, d, H, p, c, q, fun y a b => k y ((l y a b).1.trans (by simpa using o.le)) fun h m => le_trans (by simpa using o.le) ((l y a b).2 h m)⟩,
    fun y m => l y (by simpa using m.1) (by simpa only [sub_zero] using m.2), rfl, rfl, rfl⟩

theorem exists_control (o : 0 < ν) (l : ν < μ) (A : Leaf.Annulus) : ∃ M : ℕ, ∀ᶠ i in 𝓝[>] 0, ∀ {P : CellParameters G} {S} (D : Discs S) (Y : Set (Pt (m + 1))) β, D.inner = i →
    Mode P D Y β →
    ∀ x ∈ Y, x.base ∈ A.set μ → ∃ (B : Leaf.Annulus) (q : ℚ), 0 < q ∧ B.holes.card ≤ M ∧ B.set 0 ⊆ A.set ν ∧ (∀ z, z.base ∈ B.set 0 → β z ≤ Leaf.pw (2 - q * M)) ∧
      ∀ z ∈ Y, ∀ y ∈ A.set μ, ‖y - z.base‖ ≤ D.outer → y ∈ B.set (2 * q) := by
  classical
  obtain ⟨a, νa, aμ⟩ := exists_rat_btwn l
  obtain ⟨q, q0, qμ⟩ := exists_rat_btwn (half_pos (sub_pos.2 aμ))
  obtain ⟨M, M₁, M₂, M₃⟩ := ((eventually_ge_atTop A.holes.card).and ((eventually_ge_atTop 5).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 / q : ℝ)))).exists
  rw [div_le_iff₀' q0] at M₃; rify at M₂
  obtain ⟨e, e₁, e₂⟩ := ((eventually_ge_atTop (A.depth + μ)).and (A.holes.eventually_all.2 fun h _ => eventually_gt_atTop (h.2 - ν))).exists
  have pos : (0 : ℝ) < A.depth := mod_cast A.pos
  use M; filter_upwards [Ioo_mem_nhdsGT (NNReal.coe_pos.2 (negPower_pos (e + 3)))]; rintro _ ⟨i0, i1⟩ P S D Y β rfl (_ | ⟨y, _, out, ⟨one, -⟩, near⟩) x X ax
  · obtain ⟨B, s, c, d, h⟩ := exists_inside A A.centre (d := A.depth + a) (A.holes.image fun h => (h.1, h.2 - a)) (by rify; linarith)
      (fun y u v => ⟨u.trans (by simpa using νa.le), fun h m => le_trans (negPower_anti (by push_cast; linarith)) (v (h.1, h.2 - a) (Finset.mem_image.2 ⟨h, m, rfl⟩))⟩) o
    refine ⟨B, q, mod_cast q0, h ▸ Finset.card_image_le.trans M₁, s, fun _ _ => negPower_zero.ge.trans (negPower_anti (by linarith)), fun _ _ y m _ => ?_⟩
    rw [Leaf.Annulus.set, c, d, h]
    exact ⟨m.1.trans (negPower_anti (by push_cast; linarith)), Finset.forall_mem_image.2 fun h k => le_trans (negPower_anti (by push_cast; linarith)) (m.2 h k)⟩
  obtain ⟨t, E⟩ := Narrow.exists_negPower_eq (Real.toNNReal_pos.2 i0)
  have I : D.inner = Leaf.pw t := by simp [E, i0.le]
  obtain ⟨d, d₁, d₂⟩ := exists_rat_btwn (show t - 3 < t - 2 by linarith)
  rw [I] at i1 near out; replace i1 := powNeg_lt_powNeg_iff.1 i1
  replace near (z) (m : z ∈ Y) : ‖z.base - y‖₊ ≤ Leaf.pw t := near z m
  obtain ⟨B, s, rfl, rfl, h⟩ := exists_inside A y (d := d) ∅ (by rify; linarith) (fun u h _ => by
    have := nn_sub_le h ((near x X).trans (negPower_anti (by linarith)))
    rw [sub_sub_sub_cancel_right] at this
    exact ⟨by simpa using nn_add_le (this.trans (negPower_anti (show A.depth + ν ≤ _ by linarith))) (ax.1.trans (negPower_anti (by linarith))), fun h m => le_of_not_gt fun k =>
      ((negPower_anti (show _ ≤ h.2 - ν by linarith)).trans (ax.2 h m)).not_gt (by simpa using nn_sub_lt k (this.trans_lt (powNeg_lt_powNeg_iff.2 (by linarith [e₂ h m]))))⟩) o
  refine ⟨B, 1, one_pos, by simp [h], s, fun z m => (NNReal.rpow_le_rpow_of_exponent_le le_sup_left one).trans <| (NNReal.rpow_one _).trans_le <|
    max_le (negPower_zero.ge.trans (negPower_anti (by push_cast; linarith))) ?_, fun z m u _ k => ⟨?_, by simp [h]⟩⟩
  · rw [← E, div_le_iff₀ (negPower_pos _), ← pw_add]; exact m.1.trans (negPower_anti (by push_cast; linarith))
  · rw [← sub_add_sub_cancel _ z.base]; exact (nn_add_le (r := Leaf.pw t) (k.trans out.le) (near z m)).trans (negPower_anti (by push_cast; linarith))

theorem eventually_order (P : CellParameters G) {S : Shape} (p : 0 < S.wide) : ∀ᶠ i in 𝓝[>] 0, ∀ (D : Discs S) (Y : Set (Pt (m + 1))) β, D.inner = i → Mode P D Y β →
    D.order P ≤ 2 ∧ ∀ y ∈ Y, ∀ z, Leaf.pw P.loss * D.weight ((1 - P.err) * D.order P) y z ≤ β z ∧ (‖z.base - y.base‖ ≤ D.outer → β z ≤ 1) := by
  have T := (Real.tendsto_logb_atTop ell_gt).comp (tendsto_inv_nhdsGT_zero.const_mul_atTop p)
  have Z := T.const_div_atTop P.depth
  have W := ((tendsto_const_nhds (x := max 1 (1 / S.wide.toNNReal))).nnrpow (Z.const_mul (1 - P.err)) (.inl (by simp))).const_mul (Leaf.pw P.loss)
  filter_upwards [T.eventually_gt_atTop 0, Z.eventually_le_const P.err_mem.1, W.eventually_le_const (u := 1) (by simp [P.loss_pos])]
  rintro _ pos le w D Y β rfl R
  simp only [Function.comp, ← div_eq_mul_inv] at pos le w
  have q := div_pos P.depth_pos pos; have ⟨_, e⟩ := P.err_mem
  obtain ⟨a, b⟩ | ⟨x, u, a, ⟨one, b, big⟩, c⟩ := R <;> simp only [Discs.order, Discs.weight, a, b, zero_add, add_div, mul_div_cancel_right₀ _ pos.ne']
  · refine ⟨by linarith, fun y _ z => ⟨le_trans ?_ w, by simp⟩⟩
    gcongr; exact (Roots.norm_lt_one _).le
  have I := Real.toNNReal_pos.2 D.inner_pos
  replace big : P.depth / Real.logb ℓ (S.wide / D.inner) ≤ P.err * u := big.elim (by simpa [·]) fun h => by rwa [div_le_iff₀ pos, mul_assoc, ← b]
  replace c (z) (m : z ∈ Y) : ‖z.base - x‖₊ ≤ D.inner.toNNReal := (c z m).trans (Real.le_coe_toNNReal _)
  refine ⟨by linarith, fun y m z => ⟨mul_le_of_le_one_of_le (by simp [P.loss_pos.le]) ((NNReal.rpow_le_rpow_of_exponent_le le_sup_left (z := u) (by nlinarith)).trans
    (NNReal.rpow_le_rpow ?_ (by nlinarith))),
    fun h => NNReal.rpow_le_one (max_le le_rfl ((div_le_one I).2 (by simpa using nn_add_le (h.trans (Real.le_coe_toNNReal _)) (c y m)))) (by nlinarith)⟩⟩
  rw [← div_self I.ne', max_div_div_right I.le, max_div_div_right I.le, ← sub_sub_sub_cancel_right _ y.base x]
  gcongr ?_ / _; exact max_le le_sup_left (nn_sub_le le_sup_right (le_sup_of_le_left (c y m)))

theorem exists_narrow (L : Setting K (m + 1) Γ G) (two : 2 ≤ m) (pν : 0 < ν) (lt : ν < μ) {W} (mem : ∀ k, (k, Pi.single 0 1) ∈ W) {Y₀} (bd : Leaf.Bounded Y₀)
    (inner : A.Inner μ W V) {r} (r0 : 0 < r) (ball : ∀ y ∈ Y₀, ∀ z, apart y z ≤ r → z ∈ V) : ∃ O ∈ 𝓝 (1 : G), ∀ δ ≤ 1, ∀ w > (0 : ℝ), ∀ P : CellParameters G,
      P.radius = r → P.leaves.supp ⊆ O → 5 * P.loss ≤ δ → ∀ᶠ S in thin, ∀ᶠ i in 𝓝[>] 0, ∀ D : Discs S, D.inner = i → ∀ Y ⊆ Y₀, ∀ β, Mode P D Y β → ∀ Ω, A.Inner ν W Ω →
        ∀ θ, ∀ η > 0, ∀ R, R.Countable → L.sites ⊆ R → (R \ L.sites).Infinite → ∃ T : L.Fun, T.On R ∧ T.IsSection Ω θ ∧
          T.IsBoundedByPow univ Ω (fun z => β z * (z.wall 0 (Pi.single 0 1) * z.wall 1 (Pi.single 0 1)) ^ (-w)) ∧
          ∀ Z ρ x, x.2 ∈ Y → ∀ c : Cell L P D Z ρ x, Bop.Deep 0 (c.read T) ∧ (δ - 5 * P.loss) * c.core.rank ≤ (c.read T).len δ + η := by
  obtain ⟨bV, c, c0, iV⟩ := inner
  obtain ⟨d, d0, l⟩ := exists_between (lt_min c0 one_pos)
  obtain ⟨dc, d1⟩ := le_min_iff.1 l.le
  replace iV := iV.trans (A.zone_mono le_rfl dc)
  obtain ⟨M, ctl⟩ := exists_control (m := m) (G := G) pν lt A
  obtain ⟨C, -, O, u, H⟩ := exists_onto L two (l := fun _ => Pi.single 0 1) (by simp) (A.steady ∅ 0) bd r0 d0 M
  refine ⟨O, u, fun δ δ1 w w0 P rad sO le => ?_⟩
  obtain ⟨ε, H, ⟨ε0, εw⟩, (εl : C * ε ≤ _)⟩ := (H.and <| .and (Ioo_mem_nhdsGT w0) <| nhdsWithin_le_nhds <|
    (tendsto_id.const_mul C).eventually_le_const ((mul_zero C).trans_lt P.loss_pos)).exists
  filter_upwards [H δ P rad sO (by linarith), eventually_fits P bd finite_empty] with S H fits
  filter_upwards [ctl, eventually_order (m := m) P fits.wide_pos] with i ctl ord D e Y YY β reg Ω ⟨bΩ, c, c0, iΩ⟩ θ η η0 R cR sR iR
  obtain rfl | ⟨x, X⟩ := Y.eq_empty_or_nonempty; · exact ⟨0, .zero, .zero, .zero, by simp⟩
  obtain ⟨B, q, q0, holes, BA, up, within⟩ := ctl D Y β e reg x X (iV (ball x (YY X) x (by simpa [apart] using r0.le))).1
  replace ord := (ord D Y β e reg).2
  have tube (y) (m : y ∈ Y) : S.tube y P.loss D.outer ⊆ V := fun z i => ball y (YY m) z (rad ▸ fits.small y (YY m) _ z i.1)
  obtain ⟨T, on, sec, bound, len⟩ := H Y YY D A B q ν W β q0 pν mem holes (fun z h => ⟨h, by simp⟩) BA (fun y m z _ => (ord y m z).1)
    (fun z m => (up z m).trans (negPower_anti (by linarith))) (bV.subset (iUnion₂_subset tube)) (fun y m z i => ⟨within y m _ (iV (tube y m i)).1 i.2, (iV (tube y m i)).2⟩) _
    ⟨bΩ.union bV, _, lt_min c0 d0, union_subset (iΩ.trans (A.zone_mono le_rfl inf_le_left)) (iV.trans (A.zone_mono lt.le inf_le_right))⟩ θ η η0 R cR sR iR
  refine ⟨T, on, sec.mono le_sup_left le_rfl, bound.mono le_top le_sup_left fun z i => ?_, fun Z ρ x y X => ⟨X.deep (bound.mono le_top ((tube _ y).trans le_sup_right) fun z i => ?_),
    le_trans (mul_le_mul_of_nonneg_right (by linarith) X.core.rank_nonneg) (len Z ρ x y X)⟩⟩
  · have p (k) := c0.trans_le ((iΩ i).2 _ (mem k))
    have l (k) := (Finset.le_sup (Finset.mem_univ 0)).trans (z.sup_wall ((A.steady W c).log_ne (A.zone_mono pν.le le_rfl (iΩ i))) k).le
    grw [d1, one_mul, one_div, NNReal.inv_rpow, ← NNReal.rpow_neg]
    exact mul_le_mul_right (NNReal.rpow_le_rpow_of_exponent_ge (mul_pos (p 0) (p 1)) (mul_le_one' (l 0) (l 1)) (by linarith)) _
  have l (k) := (iV (tube _ y i)).2 _ (mem k)
  exact (mul_le_one' ((ord _ y z).2 i.2) (NNReal.rpow_le_one (div_le_one_of_le₀ (mul_le_mul' (l 0) (l 1)) zero_le) ε0.le)).trans negPower_zero.ge

omit [SteinbergRankThree.Datum] in
theorem move_preact {β : Type} [Finite β] (g) (W : K.Map Unit β) (M) : move g (W.submodulePreimage M) = ((Sited.perm g).onMap W).submodulePreimage (move g M) := eq_of_forall_le_iff fun X => by
  obtain ⟨X, rfl⟩ : ∃ Z, move g Z = X := ⟨move g⁻¹ X, by simp⟩
  rw [← act_le_iff, ← move_act]; simp [act_le_iff]

open SteinbergRankThree.Bop in
theorem presented_cut {X : Type} {R S B : Set Site} {t : X → Bop K} {e : Bop K} {θ η η' : ℝ} (h : Presented R θ η t) (c : (S ∪ R).Countable) (b : B.Countable)
    (d : Disjoint (S ∪ R) B) (o : ∀ x, (t x).On S) (p : IsProj e) (k : e.On B) (l : η * e.rank ≤ η') : Presented R θ η' (t · * e) := by
  have away {A C : Set Site} (a : A.Countable) (d : Disjoint A B) (c : C.Countable) : ∃ g : Equiv.Perm Site, (∀ s ∈ A, g s = s) ∧ g '' C ⊆ Bᶜ := by
    obtain ⟨Q, q, i, j⟩ := exists_room (a.union b)
    rw [disjoint_union_left] at j
    exact (exists_perm_into c le_sup_left (a.union q) (i.mono (subset_sdiff.2 ⟨le_sup_right, j.1.symm⟩))).imp fun _ =>
      .imp_right (·.trans (union_subset d.subset_compl_right j.2.subset_compl_left))
  obtain ⟨α, β, f, f', W, h⟩ := h
  choose C cC on using fun j => GaussianFoundations.exists_on (W j).graph
  obtain ⟨g, fix, off⟩ := away c d (countable_iUnion cC)
  refine ⟨α, β, f, f', fun j => ((Sited.perm g).onMap (W j)).comp (val e), fun x => ?_⟩
  obtain ⟨j, Y, a, E, lies, int, ⟨u, iu, U⟩, v, iv, V⟩ := h x
  obtain ⟨⟨_, ca, oa⟩, ⟨_, cu, ou⟩, _, cv, ov⟩ := And.intro (g • a).exists_on (And.intro (g • u).exists_on (g • v).exists_on)
  obtain ⟨f, fix', off⟩ := away (c.union ((countable_iUnion cC).image g)) (d.union_left (subset_compl_iff_disjoint_right.1 off)) (ca.union (cu.union cv))
  simp only [image_union, union_subset_iff] at off
  have T : f • g • t x = t x := by rw [(o x).fixed (fix · <| .inl ·), (o x).fixed fun s m => fix' s (.inl (.inl m))]
  have ot := (o x).mono (subset_union_left.trans d.subset_compl_right)
  replace oa := (oa.perm f).mono off.1
  have comp {γ} [Finite γ] (W : K.Map Unit γ) (M) : (W.comp (val e)).submodulePreimage M = (val e).submodulePreimage (W.submodulePreimage M) := by ext; simp [mem_preact]
  refine ⟨j, Y, f • g • a * e, ?_, lies, ((int.perm g).perm f).mul p.deep, ⟨_, (iu.perm g).perm f, ?_⟩, _, (iv.perm g).perm f, ?_⟩
  · have w : (Sited.perm f).onMap ((Sited.perm g).onMap (W j)) = (Sited.perm g).onMap (W j) := Lin.Map.graph_injective <| by
      simpa only [Hom.map_graph] using On.fixed (On.image (on j) g) fun s m => fix' s (.inr (image_mono (subset_iUnion C j) m))
    have := congrArg (move f <| move g ·) E
    simp only [move_preact, move_ball, w, Lies.fixed lies (fix · <| .inr ·), Lies.fixed lies fun s m => fix' s (.inl (.inr m))] at this
    rw [comp, this, ← comp]; rfl
  · replace U := (U.perm g).perm f; simp only [smul_sub, smul_mul', T] at U
    rw [← mul_assoc, ← sub_mul]; exact (U.tensor p.deep b (ot.sub (((ou.perm f).mono off.2.1).mul oa)) k le_rfl).mono
  · replace V := (V.perm g).perm f; simp only [smul_sub, smul_mul', T] at V
    rw [← mul_assoc, ← sub_mul]; exact (V.tensor p.deep b (oa.sub (((ov.perm f).mono off.2.2).mul ot)) k le_rfl).mono
end Making

theorem eventually_fractionData_mass (two : 2 ≤ m) (b : Back L) {A : Leaf.Annulus} {μ ν : ℝ} (pν : 0 < ν) (lt : ν < μ) {W} (mem : ∀ k, (k, Pi.single 0 1) ∈ W)
    {Y₀ : Set (Pt (m + 1))} (inner : A.Inner μ W Y₀) : ∀ᶠ r in 𝓝[>] 0, ∃ O ∈ 𝓝 (1 : G), ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ w > (0 : ℝ), ∀ P : CellParameters G,
      P.radius = r → P.leaves.supp ⊆ O → 100 * (m + 1) * P.err ≤ ε → 100 * P.loss ≤ δ * ε → ∀ᶠ S in thin, ∃ κ, ∃ ρ₀ > 0, ∀ᶠ i in 𝓝[>] 0, ∃ ρ₁ > 0,
        ∀ D : Discs S, D.inner = i → ∀ Y ⊆ Y₀, ∀ β, Mode P D Y β → ∀ ρ, ρ ≤ ρ₁ ∨ D.outer = D.inner ∧ ρ ≤ ρ₀ → ∀ Ω, A.Inner ν W Ω → ∀ (θ N T Z g), Swap T Z g →
          ∀ S e, L.sites ⊆ S → S ⊆ T → (S \ L.sites).Infinite → Bop.IsProj e → e.On (T \ S) → 0 < e.rank →
          ∃ M : SectionFractionData b P D T Z g e Y ρ δ ε, (D.outer = D.inner → M.rank = κ * D.order P) ∧ M.sites = S ∧ N ≤ M.fractionConstruction.size ∧ M.narrow.IsSection Ω θ ∧
            M.narrow.IsBoundedByPow univ Ω fun z => β z * (z.wall 0 (Pi.single 0 1) * z.wall 1 (Pi.single 0 1)) ^ (-w) := by
  obtain ⟨bd, c, c0, zone⟩ := inner
  have b₁ := bd.compact_smul b.isCompact
  obtain ⟨μ', lt, lt'⟩ := exists_between lt
  obtain ⟨V, inner, thick⟩ := Making.exists_thick (A := A) (W := W) lt' ⟨b₁, c, c0, smul_subset_iff.2 fun γ _ z m =>
    ⟨by simpa using (zone m).1, ((A.steady W c).2 γ z (A.zone_mono (by linarith) le_rfl (zone m))).2⟩⟩
  obtain ⟨F, mov⟩ := L.exists_moves b₁ inner.1
  filter_upwards [thick, Ioo_mem_nhdsGT one_pos] with r ball ⟨r0, r1⟩
  obtain ⟨O, u, narrow⟩ := Making.exists_narrow L two pν lt mem b₁ inner r0 ball
  refine ⟨_, inter_mem u b.room_mem, fun δ ⟨δ0, δ1⟩ ε ⟨ε0, ε1⟩ w w0 P rad sO err loss => ?_⟩
  obtain ⟨sO, room⟩ := subset_inter_iff.1 sO
  have l0 := P.loss_pos; have e0 := P.err_mem.1
  replace err : 2 * (m + 1 : ℕ) * P.err ≤ ε / 50 := by push_cast; linarith
  have small : 5 * P.loss ≤ δ := by nlinarith
  filter_upwards [narrow δ δ1 w w0 P rad sO small, eventually_fits P b₁ (F.finite_toSet.image L.toSL), eventually_exists_twig_rank_eq_mul_order L P (by omega) (rad ▸ r1) b₁] with S narrow fits ⟨ratio, twig⟩
  obtain ⟨ρ₀, near, p⟩ := ((Making.moves_near b.isCompact (lt_min r0 fits.wide_pos)).and self_mem_nhdsWithin).exists
  use ratio, ρ₀, p; filter_upwards [narrow, Making.eventually_order (m := m) P fits.wide_pos, self_mem_nhdsWithin] with i narrow ord i0
  obtain ⟨ρ₁, base, q, ρρ⟩ := ((base_near bd.tame i0).and (Ioo_mem_nhdsGT p)).exists
  refine ⟨ρ₁, q, fun D e Y YY β reg ρ hρ Ω iΩ θ N T Z g swap R π sT RT iT proj oπ π0 => ?_⟩
  obtain ⟨τ, prism⟩ := twig D (ord D Y β e reg).1 R sT iT
  have μ0 := τ.rank_mem.1
  have sub : b.moves • Y ⊆ b.moves • Y₀ := smul_subset_smul_left YY
  have rep {x : G × Pt (m + 1)} (h : x.2 ∈ Y) : (b.rep x).2 ∈ b.moves • Y := smul_mem_smul (b.mem_moves _) h
  obtain ⟨φ, on, sec, le, len⟩ := narrow D e _ sub β (by
    obtain ⟨a, b⟩ | ⟨y, x, a, b, c⟩ := reg; exacts [.fixed a b, .tiny y x a b (by rintro _ ⟨γ, -, z, m, rfl⟩; simpa using c z m)]) Ω iΩ θ _ (mul_pos l0 μ0) R (swap.left.mono RT) sT iT
  let pt (x : G × Y) : {x : G × Pt (m + 1) // x.1 • P.leaves.supp ⊆ L.window ∧ x.2 ∈ b.moves • Y₀} :=
    ⟨b.rep (x.1, x.2), smul_set_subset_iff.2 fun _ h => b.window (mul_mem_mul (b.mem_baseRegion _) (room h)), sub (rep x.2.2)⟩
  replace len (x : G × Y) := len _ _ _ (rep x.2.2) (τ.cell (pt x))
  have off : π.On Rᶜ := oπ.mono fun _ => And.right
  have off' := off.mono (compl_le_compl sT)
  have oT := oπ.mono sdiff_subset
  have or (x) := (τ.cell (pt x)).on_read le_rfl on
  have comm {a : Bop K} (h : a.On R) := off.commute h disjoint_compl_left
  have rank (x) := (off.rank_mul (τ.cell (pt x)).on_jets disjoint_compl_left).trans (congrArg _ (Cell.rank_jets _))
  have kit := exists_fractionConstructionData (J := fun x => π * (τ.cell (pt x)).jets) (t := fun x => π * (τ.cell (pt x)).read φ) (ε := ε / 8) swap (fun _ => oT.mul ((Cell.on_jets _).mono RT))
    (fun x => oT.mul ((or x).mono RT)) (fun _ => proj.mul (Cell.proj_jets _) (comm (Cell.on_jets _))) ⟨mul_pos π0 μ0, (mul_le_of_le_one_left μ0.le π.rank_le_one).trans τ.rank_mem.2⟩
    (rank · |>.le) (fun _ => by rw [(comm (Cell.on_jets _)).symm.mul_mul_mul_comm, proj.idem, Cell.jets_read]) (fun x => proj.deep.mul (len x).1) δ0 (by positivity)
    (fun x => by
      rw [proj.len_mul off (or x) disjoint_compl_left]; refine le_of_eq_of_le (b := π.rank * (δ * (τ.rank - ε / 8 * τ.rank))) (by ring) (mul_le_mul_of_nonneg_left ?_ π0.le)
      have k := (len x).2; generalize τ.cell (pt x) = c at k
      have := Bop.rank_add_le (c.jets - c.core) c.core
      grw [sub_add_cancel, c.rank_jets, c.rank_margin, err] at this
      linarith [mul_le_mul_of_nonneg_left this (sub_nonneg.2 small), mul_le_mul_of_nonneg_left loss μ0.le, mul_pos (mul_pos l0 μ0) ε0, mul_pos l0 μ0])
    (fun Q i d => by
      obtain ⟨Q', l, c, i⟩ := i.exists_subset_countable_infinite
      obtain ⟨α, β, f, g, W, h⟩ := Making.presented_cut (η' := ε / 8 * (π.rank * τ.rank)) (τ.presented pt δ i (d.mono (sT.trans RT) l) (len · |>.1))
        ((swap.left.mono RT).union c) (swap.left.mono sdiff_subset) (disjoint_sdiff_right.union_left (d.symm.mono l sdiff_subset)) or proj oπ
        (by grw [err]; linarith [mul_pos (mul_pos π0 μ0) ε0])
      simp only [(comm (or _)).eq]
      exact ⟨α, β, f, g, W, fun x => let ⟨j, Y, a, e, k, h⟩ := h x; ⟨j, Y, a, e, Lies.mono k l, h⟩⟩) N
  rw [← funext fun x => (τ.cell (pt x)).read_left φ off] at kit
  rw [mul_div_cancel₀ _ (by simp)] at kit; obtain ⟨κ, size⟩ := kit
  refine ⟨⟨L.toSL '' F, { fits with small := (fits.small · <| sub ·), move := fun γ h z m => fits.move γ h z (sub m), symm := (fits.symm · <| sub ·) }, room, _, μ0,
    R, ⟨sT, RT⟩, ⟨proj, oπ⟩, fun x => τ.cell (pt x), fun {x y γ} u v s d => ?_, by linarith, L.left π φ, (on.mono (RT.trans le_sup_left)).left off' oT,
    by rw [← Module.End.mul_apply, ← L.left_mul off' off', proj.idem], κ⟩, prism, rfl, size, sec.left off' (by rw [sub_self]; exact Narrow.deep_iff.1 proj.deep),
    (le.left off').mono le_top le_rfl fun _ _ => mul_le_of_le_one_left' (Bop.deep_zero_iff.1 proj.deep)⟩
  obtain ⟨n, w⟩ := le_min_iff.1 (near _ (b.mem_moves y.1) _ _ (d.trans (hρ.elim (·.trans ρρ.le) And.right)))
  refine ⟨mem_image_of_mem _ (mov _ _ (b.window (mul_mem_mul (b.mem_baseRegion y.1) (room (P.leaves.step_subset (P.leaves.inv_step ▸ inv_mem_inv.2 s))))) _ (ball _ (sub (rep v)) _ n)
    ⟨_, b.subset (b.mem_baseRegion x.1), by simp [mul_assoc]⟩ ⟨_, sub (rep u), by simp [Back.rep, mul_smul]⟩), by rwa [map_mul, mul_smul], ?_⟩
  obtain l | ⟨o, -⟩ := hρ; · simpa [e, norm_sub_rev] using base _ (YY v) _ (d.trans l)
  obtain ⟨a, -⟩ | ⟨_, _, -, -, c⟩ := reg; exacts [(D.inner_lt.ne (o.symm.trans a)).elim, by simpa using norm_sub_le' (c _ v) (c _ u)]

theorem eventually_fractionData_on (two : 2 ≤ m) (b : Back L) {A : Leaf.Annulus} {μ ν : ℝ} (pν : 0 < ν) (lt : ν < μ) {W} (mem : ∀ k, (k, Pi.single 0 1) ∈ W)
    {Y₀ : Set (Pt (m + 1))} (inner : A.Inner μ W Y₀) : ∀ᶠ r in 𝓝[>] 0, ∃ O ∈ 𝓝 (1 : G), ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ w > (0 : ℝ), ∀ P : CellParameters G,
      P.radius = r → P.leaves.supp ⊆ O → 100 * (m + 1) * P.err ≤ ε → 100 * P.loss ≤ δ * ε → ∀ᶠ S in thin, ∃ ρ₀ > 0, ∀ᶠ i in 𝓝[>] 0, ∃ ρ₁ > 0,
        ∀ D : Discs S, D.inner = i → ∀ Y ⊆ Y₀, ∀ β, Regime D Y β → ∀ ρ, ρ ≤ ρ₁ ∨ D.outer = D.inner ∧ ρ ≤ ρ₀ → ∀ Ω, A.Inner ν W Ω → ∀ (θ N T Z g), Swap T Z g →
          ∀ S e, L.sites ⊆ S → S ⊆ T → (S \ L.sites).Infinite → Bop.IsProj e → e.On (T \ S) → 0 < e.rank →
          ∃ M : SectionFractionData b P D T Z g e Y ρ δ ε, M.sites = S ∧ N ≤ M.fractionConstruction.size ∧ M.narrow.IsSection Ω θ ∧
            M.narrow.IsBoundedByPow univ Ω fun z => β z * (z.wall 0 (Pi.single 0 1) * z.wall 1 (Pi.single 0 1)) ^ (-w) := by
  refine (eventually_fractionData_mass two b pν lt mem inner).mono fun r ⟨O, o, h⟩ => ⟨O, o, fun δ a ε c w d P e f g k => (h δ a ε c w d P e f g k).mono fun S ⟨_, ρ, p, h⟩ =>
    ⟨ρ, p, h.mono fun i ⟨ρ, p, h⟩ => ⟨ρ, p, fun D a Y c β d ρ e Ω f θ N T Z g k S u l n q s v x => ?_⟩⟩⟩
  exact (h D a Y c β d.mode ρ e Ω f θ N T Z g k S u l n q s v x).imp fun _ => And.right

theorem eventually_fractionData (two : 2 ≤ m) (b : Back L) {A : Leaf.Annulus} {μ ν : ℝ} (pν : 0 < ν) (lt : ν < μ) {W} (mem : ∀ k, (k, Pi.single 0 1) ∈ W)
    {Y₀ : Set (Pt (m + 1))} (inner : A.Inner μ W Y₀) : ∀ᶠ r in 𝓝[>] 0, ∃ O ∈ 𝓝 (1 : G), ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ w > (0 : ℝ), ∀ P : CellParameters G,
      P.radius = r → P.leaves.supp ⊆ O → 100 * (m + 1) * P.err ≤ ε → 100 * P.loss ≤ δ * ε → ∀ᶠ S in thin, ∃ ρ₀ > 0, ∀ᶠ i in 𝓝[>] 0, ∃ ρ₁ > 0,
        ∀ D : Discs S, D.inner = i → ∀ Y ⊆ Y₀, ∀ β, Regime D Y β → ∀ ρ, ρ ≤ ρ₁ ∨ D.outer = D.inner ∧ ρ ≤ ρ₀ → ∀ Ω, A.Inner ν W Ω → ∀ (θ N T Z g), Swap T Z g →
          ∀ S e, L.sites ⊆ S → S ⊆ T → (S \ L.sites).Infinite → Bop.IsProj e → e.On (T \ S) → 0 < e.rank →
          ∃ M : SectionFractionData b P D T Z g e Y ρ δ ε, N ≤ M.fractionConstruction.size ∧ M.narrow.IsSection Ω θ ∧
            M.narrow.IsBoundedByPow univ Ω fun z => β z * (z.wall 0 (Pi.single 0 1) * z.wall 1 (Pi.single 0 1)) ^ (-w) := by
  refine (eventually_fractionData_on two b pν lt mem inner).mono fun r ⟨O, o, h⟩ => ⟨O, o, fun δ a ε c w d P e f g k => (h δ a ε c w d P e f g k).mono fun S ⟨ρ, p, h⟩ =>
    ⟨ρ, p, h.mono fun i ⟨ρ, p, h⟩ => ⟨ρ, p, fun D a Y c β d ρ e Ω f θ N T Z g k S u l n q s v x => ?_⟩⟩⟩
  exact (h D a Y c β d ρ e Ω f θ N T Z g k S u l n q s v x).imp fun _ => And.right

end SteinbergForms.Filling.Stage

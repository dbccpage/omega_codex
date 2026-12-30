import Gln.GaussianModel.SteinbergForms.Canonical.GaussPointTypes.CoordinateConvergence
import Gln.GaussianModel.SteinbergForms.Canonical.GaussPointTypes.TupleEntropy
import Gln.GaussianModel.SteinbergForms.Local.SpecialPoints.LimitTypes
import Gln.GaussianModel.SteinbergForms.Local.Main

noncomputable section
namespace SteinbergForms.Canonical.Types
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology SteinbergForms.Theta SteinbergForms.Local SteinbergForms.Local.Choice
open SteinbergForms.Cover.Points (single count_single Approaches)
open SteinbergRankThree.Datum (ℓ)
open Matrix.SpecialLinearGroup (toGL)
open scoped MatrixGroups

variable {k K Ω : Lin} [Tensor k] [Tensor K] [Tensor Ω] {A Λ I : Type} {ε : ℝ}

def Smooth (x : Λ → Theta.Family Ω A) : Prop := ∀ l, ∀ w > 0, ∀ a, Continuous fun ν : Fin 2 → ℝ => ((x l w).comap fun i => (a, ν i)).count fun _ => ⊥

namespace Smooth
variable {x : Λ → Theta.Family Ω A} {j : SitedFieldEmbedding k Ω}

theorem count_eq {l w} (p : 0 < w) (q : Fin 2 → A × ℝ) : (single l p q fun _ => ⊥).count j x = ((x l w).comap q).count fun _ => ⊥ :=
  (count_single ..).trans (by simp)

theorem of_continuous [TopologicalSpace Λ] (c : Family.Continuous j x) : Smooth x := fun l w p a =>
  ((c (single l p (m := 2) (fun _ => (a, 0)) fun _ => ⊥)).comp (.prodMk_right fun _ => (l, Real.log w))).congr fun ν =>
    (count_eq (Real.exp_pos (Real.log w)) fun i => (a, ν i)).trans (by rw [Real.exp_log p])

theorem congr (h : Smooth x) {j' : SitedFieldEmbedding k K} {y} (s : HaveSameType j j' x y) : Smooth y := fun l w p a =>
  (h l w p a).congr fun _ => (count_eq p _).symm.trans ((s _).trans (count_eq p _))

theorem ker (h : Smooth x) (l w) (p : 0 < w) (a) : Continuous fun ν => (x l w).ker (a, ν) := by
  have c {f g : ℝ → ℝ} (_ : Continuous f) (_ : Continuous g) : Continuous fun t => rk ((x l w).ker (a, f t) ⊓ (x l w).ker (a, g t)) :=
    ((h l w p a).comp (f := fun t => ![f t, g t]) (by fun_prop)).congr fun t => by
      rw [Function.comp_apply, Config.count_eq (by simp [Config.Off])]; congr 1; ext; simp
  refine continuous_iff_continuousAt.2 fun ν => tendsto_iff_dist_tendsto_zero.2 (Continuous.tendsto' ?_ _ _ (dist_self _))
  have d := continuous_const (X := ℝ) (y := ν)
  simpa [dist_eq_excess_add_excess, excess_eq_rank_sub_rank_inf₂] using ((c continuous_id continuous_id).fun_sub (c continuous_id d)).fun_add ((c d d).fun_sub (c d continuous_id))

theorem steady (h : Smooth x) (l) : Cover.Points.Steady (x l) := fun w p a ν =>
  squeeze_zero (fun _ => exc_nonneg ..) (fun _ => excess_le_dist₂ ..) ((((h.ker l w p a).comp (continuous_sub_left ν)).dist continuous_const).tendsto' 0 0 (by simp))

end Smooth

theorem exists_fine (p : Pattern k A) (l : Λ) (d d' : ℕ) {c c' : ℝ} (c0 : 0 < c) (c1 : 0 < c') (e : 0 < ε) : ∃ (n : ℕ) (T : Fin n → Test k Λ A), ∃ δ > 0,
    ∀ {K : Lin} [Tensor K] [ValuedField K] {I : Type} {f : Filter I} {j : SitedFieldEmbedding k K} {x : Λ → Theta.Family K A} {y : I → Λ → Theta.Family K A}, (p.map j).Regular (x l) d c → (∀ i, (p.map j).Regular (y i l) d' c') →
      (∀ t > 0, ∀ ν, Approaches f (fun i => (p.map j).config (y i l) t ν) ((p.map j).config (x l) t ν)) → (∀ a i, (T a).count j x ≤ (T a).count j (y i) + δ) →
        ∀ θ > 0, ∀ᶠ i in f, excMod θ ((p.map j).value (x l)) ((p.map j).value (y i l)) ≤ ε := by
  obtain ⟨n, b, z⟩ := (((tendsto_const_div_atTop_nhds_zero_nat (4 : ℝ)).eventually_le_const (div_pos e three_pos)).and (eventually_ne_atTop 0)).exists
  have := NeZero.mk z
  have := p.slack_pos
  obtain ⟨ν, ν0, v⟩ := exists_between (show 0 < min (c * (p.slack / n)) (c' * (p.slack / n)) by positivity)
  rw [lt_min_iff] at v
  obtain ⟨η, η0, eη⟩ : ∃ η > 0, n * (5 * η) = ε / 3 := ⟨ε / 15 / n, by positivity, by field_simp; ring⟩
  have m := Pattern.leastMass_pos (p := p) (d := d) c0 ν0
  refine ⟨n, fun a => single l (add_pos p.degree_pos (Pattern.param_pos (p := p) a)) (fun b => (p.site b, p.order b - p.param a)) p.mark, _, mul_pos m η0,
    fun {K _ _ I f j x y} r r' near le θ θ0 => ?_⟩
  let B (x : Theta.Family K A) (u : ℝ) (a : Fin n) := (p.map j).step x (p.slack * ((a + u) / n))
  have step (a θ) (θ0 : 0 < θ) : ∀ᶠ i in f, excMod θ (B (x l) 0 a) (B (y i l) 2 a) ≤ 4 * η := by
    by_contra! h
    obtain ⟨Z, k, w⟩ := near _ (Pattern.param_pos a) ν (p.map j).mark (B (x l) 0 a) θ0 (mul_pos m η0)
      (s := ((p.map j).config (x l) ((p.map j).param a) ν).countIn (p.map j).mark ⊤ - p.leastMass d c ν * η) <| h.mono fun i h => ⟨_, by
        refine le_trans ?_ (Config.span_le.1 ((r' i).span_slot ⟨ν0, v.2⟩ a)).ge
        rw [Config.countIn_top, Config.countIn_top, sub_le_iff_le_add]
        exact (count_single ..).ge.trans ((le a i).trans (add_le_add_left (count_single ..).le _)), h⟩
    have mass : p.leastMass d c ν ≤ _ := r.leastMass_le ⟨ν0, v.1⟩ a
    simp only [B, add_zero] at w
    have := (mul_le_mul mass w (by positivity) (m.le.trans mass)).trans ((r.fills_slot ⟨ν0, v.1⟩ a).mass_mul_excess_le_count_sub Z)
    linarith [mul_pos m η0]
  obtain ⟨S, T, -, -, dis, oS, oT⟩ := (p.map j).apart
  have all (s : Finset (Fin n)) : ∀ᶠ θ in atTop, ∀ᶠ i in f,
      excMod θ (s.sup fun a => B (x l) 0 a ⊓ (p.map j).slots n a) (s.sup fun a => B (y i l) 2 a ⊓ (p.map j).slots n a) ≤ s.card * (5 * η) := by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s _ h =>
      filter_upwards [h, eventually_gt_atTop 0, (tendsto_excMod_atTop (B (x l) 0 a ⊓ (p.map j).slots n a)
        (s.sup fun a => B (x l) 0 a ⊓ (p.map j).slots n a)).eventually_const_lt (sub_lt_self _ η0)] with θ h θ0 loss
      filter_upwards [h, step a θ θ0] with i h k
      replace k := (excMod_inf_indep (Q := (p.map j).slots n a) (Pattern.on_step _ oS _) (Pattern.on_step _ oS _) (On.compl (oT _) dis) θ0).trans k
      rw [Finset.sup_cons, Finset.sup_cons, Finset.card_cons, Nat.cast_succ]
      refine (excMod_sup_le _ _ _ θ0).trans ((add_le_add_left (add_le_add ((excMod_le_excMod θ0 le_rfl le_rfl le_sup_left).trans k)
        ((excMod_le_excMod θ0 le_rfl le_rfl le_sup_right).trans h)) _).trans (by linarith))
  have mix (x u) (a : 0 ≤ u) (b : u ≤ 2) : dist (Finset.univ.sup fun a => B x u a ⊓ (p.map j).slots n a) ((p.map j).value x) ≤ 4 / n :=
    le_of_eq_of_le (by congr 1; simp [Partition.mix]) <| (p.map j).dist_mix_of_le (n := n) (x := x) (I := B x u) (fun _ => Pattern.off_step _ _ _)
      (fun k => Pattern.step_mono _ _ (by simp only [Pattern.map_slack]; gcongr)) fun k => Pattern.step_mono _ _ (by simp only [Pattern.map_slack]; gcongr; simpa)
  obtain ⟨Θ, big, h⟩ := ((eventually_ge_atTop θ).and (all .univ)).exists
  refine h.mono fun i h => (excMod_mono _ _ big).trans ((excMod_le_add _ _ _ _ (θ0.trans_le big)).trans ((add_le_add_left h _).trans ?_))
  grw [excess_le_dist₂, excess_le_dist₂, dist_comm, mix _ 0 le_rfl two_pos.le, mix _ 2 two_pos.le le_rfl, Finset.card_fin]; linarith

variable [Datum] [SteinbergRankThree.Datum] {σ : Scale} [ValuedField K] [SteinbergRankThree.AdicField σ K] {𝒦 : Ultrafilter ℕ} (c : Choice) (o : Fin n) (x : Circle K 𝒦)

def shift (g : NormOneGroup D FullAdeleRing) (l : CM.Label) : CM.Label := (g.1 * l.1, l.2)

omit [SteinbergRankThree.Datum] in
@[simp] theorem shift_shift (g h l) : shift g (shift h l) = shift (g * h) l := by simp [shift, mul_assoc]
omit [SteinbergRankThree.Datum] in
@[simp] theorem shift_one (l) : shift 1 l = l := by simp [shift]

@[irreducible] def line (s : SL(n, ℚ_[ℓ])) := c.family x.P.V (fun _ => 1) (linePt o (toGL s) (toGL s)⁻¹ <| x.F.pt ·)

theorem fixed_eq_line (z l) : c.fixed x.P.V o x.F.pt z l = line c o x z.2 (shift (c.lift z) l) := by
  unfold line; exact congrFun (c.fixed_eq_conj ..) l

variable {c o x} (off : Off (.range x.F.pt) Leaf.Roots.up) {s : SL(n, ℚ_[ℓ])}
include off

theorem line_near (s l) : ∀ᶠ t in 𝓝 s, line c o x t l = c.fixed x.P.V o x.F.pt (1, t) (shift (c.lift (1, s))⁻¹ l) := by
  have cont : Continuous fun t : SL(n, ℚ_[ℓ]) => (toGL s⁻¹ * c.mat l.1)⁻¹ * (toGL t⁻¹ * c.mat l.1) := by fun_prop
  filter_upwards [(cont.tendsto' s 1 (inv_mul_cancel _)).eventually (isOpen_integral.mem_nhds (one_mem _))] with t int
  have ne (m) : x.F.pt m ≠ 0 := fun e => let ⟨_, p, l⟩ := off.off; (l _ ⟨m, e⟩).not_gt (by simpa)
  have same (m) : tube ((linePt o (toGL t) (toGL t)⁻¹ (x.F.pt m)).translate (c.mat l.1).1) =
      tube (((t.1 • Leaf.Shtuka.diag o (x.F.pt m)).translate (toGL s⁻¹).1).translate (c.mat l.1).1) := by
    refine Eq.trans ?_ (tube_integral (by simp [Leaf.Shtuka.base_smul, Leaf.Shtuka.base_translate, ne, Matrix.GeneralLinearGroup.det_ne_zero]) int)
    simp only [linePt, Leaf.Shtuka.translate_smul, ← Leaf.Shtuka.translate_mul, ← Units.val_mul, mul_inv_cancel_left, map_inv]; rfl
  rw [← map_inv]
  have e := congrFun (c.family_move x.P.V (fun _ => 1) (fun m => t.1 • Leaf.Shtuka.diag o (x.F.pt m)) (1, s)⁻¹) l
  rw [Function.comp_apply] at e
  rw [fixed, shift, OneMemClass.coe_one, ← e]
  have congr {z z' : ℕ × x.P.J → Leaf.Shtuka SteinbergRankThree.Half.Cl n} (h : ∀ m, tube (z m) = tube (z' m)) (g r) : (c.tame σ).limit x.P.V g z r = (c.tame σ).limit x.P.V g z' r := by
    unfold Local.Sections.limit; rw [show (fun m => tube (z m) r) = fun m => tube (z' m) r from funext fun m => congrFun (h m) r]
  unfold line Choice.family Local.Sections.family
  simp only [Prod.fst_inv, inv_one, OneMemClass.coe_one, mul_one]
  exact congrArg (Family.scale · _) (congr same _ _)

theorem line_lt (T : Test x.P.V.K CM.Label Address) {η η' r : ℝ} (l : η < η') (h : T.count (.id _) (lower η' (line c o x s)) < r) :
    ∀ᶠ t in 𝓝 s, T.count (.id _) (lower η (line c o x t)) < r := by
  have e : ∀ᶠ t in 𝓝 s, ∀ η, T.count (.id _) (lower η (line c o x t)) = (T.relabel (shift (c.lift (1, s))⁻¹)).count (.id _) (lower η (c.fixed x.P.V o x.F.pt (1, t))) :=
    (eventually_all.2 fun b => line_near (c := c) (o := o) off s (T.label b)).mono fun t e η => by unfold Test.count Test.config Local.lower; simp only [e]; rfl
  filter_upwards [e, ((Continuous.prodMk_right 1).tendsto s).eventually (eventually_lt off _ l (e.self_of_nhds η' ▸ h))] with t e h
  exact e η ▸ h 1 _ (by simp)

theorem line_approaches {f : Filter I} {w : I → _} (t : Tendsto w f (𝓝 s)) (h : Smooth (line c o x s)) (p : Pattern _ _) (l r) (q : 0 < r) (ν) :
    Approaches f (fun i => p.config (line c o x (w i) l) r ν) (p.config (line c o x s l) r ν) := fun Y B _ _ _ _ a b k => by
  have e := line_near (c := c) (o := o) off s l
  replace h := h.steady l
  rw [e.self_of_nhds] at h ⊢
  exact approaches_fixed off (tendsto_const_nhds.prodMk_nhds t) h p q ν Y B a b (k.mp ((t.eventually e).mono fun _ e => by simp only [e, imp_self]))

section
variable {j' : SitedFieldEmbedding k Ω} {X : CM.Label → Theta.Family Ω Address} {j : SitedFieldEmbedding k x.P.V.K} (cont : Family.Continuous j' X) (dense : Dense {s | HaveSameType j' j X (line c o x s)})
include cont dense

theorem ample_count (T : Test k CM.Label Address) (e : 0 < ε) : ∀ᶠ s in ample _, T.count j (line c o x s) < T.count j' X + ε := dense.mono fun s h => by
  obtain ⟨η, p, l⟩ := ((cont.tendsto T).eventually_lt_const (lt_add_of_pos_right _ e)).exists_gt
  have := line_lt (c := c) (o := o) (s := s) (r := T.count j' X + ε) off (T.map j) p (by
    rw [count_lower, h, ← count_lower] at l; exact l)
  simp only [lower_zero] at this
  exact mem_interior_iff_mem_nhds.2 this

theorem residual_line [Complete k] (small : IsPart (⊤ : SubField k)) : ∀ᶠ s in residual _, HaveSameType j' j X (line c o x s) := by
  obtain ⟨𝒯, count, tests⟩ := Local.exists_countable_dense_tests small
  filter_upwards [(eventually_countable_ball count).2 fun T _ => eventually_countable_forall.2 fun m : ℕ =>
    mem_of_superset (residual_of_dense_open isOpen_interior (ample_count off cont dense T (Nat.one_div_pos_of_nat (n := m)))) interior_subset] with s h
  refine tests.haveSameType_of_count_le (by unfold line; exact (c.tame _).semi_family x.P.V (fun _ => 1) (tame_fibre o _ _ off) c.continuous_label) cont (fun T _ η p => not_lt.1 fun l => ?_)
    fun T m => le_of_forall_pos_le_add fun ε p => let ⟨n, l⟩ := exists_nat_one_div_lt p; by linarith [h T m n]
  obtain ⟨t, same, k⟩ := dense.inter_nhds_nonempty (line_lt off (T.map j) p l)
  exact (same T).not_gt (by rwa [Set.mem_ofPred, lower_zero] at k)

end

variable {L : Lin} [World L] [GaussianFoundations.Integers.Large L] {Θ : GaussianFoundations.Integers.Theta L} {Z : GaussianFoundations.Flow} {N : GaussianFoundations.Integers.Cover Θ Z} {e : Maass.PPoint N.field K} {φ : Z}
  {y : Sheets.Sheet N e φ 𝒦} (lines : y.FromLines) {V : GL (Fin n) GaussianFoundations.Motives.Qbar} (d : c.IsAlgebraicDirection (V.1 0) ((toGL s).1 · o))
include lines d

theorem smooth_special : Smooth (line c o x s) := fun l w p a => by
  unfold line
  exact ((c.onLine_family o _ (toGL s)⁻¹ off).continuous (single l p (m := 2) (fun _ => (a, 0)) fun _ => (⊥ : K.Sub Unit)) lines d fun _ => ⊥).congr
    fun ν => count_single l p (fun i => (a, ν i)) (fun _ => (⊥ : K.Sub Unit)) _ _

theorem special_fibres {x' : Circle K 𝒦} (off' : Off (.range x'.F.pt) Leaf.Roots.up) : HaveSameType x.P.diag x'.P.diag (line c o x s) (line c o x' s) := fun T => by
  have t {x : Circle K 𝒦} (off) := (c.onLine_family (F := x.F) o _ (toGL s)⁻¹ off).tendsto T (fun _ => 1) T.mark (X := fun _ => ⊤) lines d fun _ => N.field.top
  simpa [Test.count, line] using tendsto_nhds_unique (t off) (t off')

theorem special_rat (γ) : HaveSameType (.id _) (.id _) (fun l => line c o x s (shift (c.lift (c.rat γ))⁻¹ l)) (line c o x ((c.rat γ).2 * s)) := by
  have h := (sameTests_fixed_rational_mul off lines d γ 1).relabel (shift (c.lift (c.rat γ * (1, s)))⁻¹)
  simp only [fixed_eq_line, shift_shift, mul_inv_cancel, shift_one] at h
  rw [map_mul, mul_inv_rev, mul_inv_cancel_left] at h
  exact h

end SteinbergForms.Canonical.Types

import Gln.GaussianModel.RankTwo.SignComparison.NearClasses.ReflectionInvariance
import Gln.GaussianModel.RankTwo.Points.FixedPoints.Main

noncomputable section
namespace RankTwoForms.Same.Near
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Finset Planes Points ValuedField Lattices
open Stable hiding gain
open Lift.Near (Net)

variable {τ : Scale} {L Ω : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {Y : Coordinate W}
  (R : S.Realises Y) (𝒩 𝒩' : Net) {α : Type} [Finite α] {n : ℕ} {θ ε t : ℝ} (U : Set Lattices.Lat) (w : Word n)

abbrev dualNet : Net := { 𝒩 with point c k := dual (𝒩.point c k) }

variable (S) in
abbrev IsGeneric : Prop := TendsToType (Descent.inMean atTop 𝒩.w) (fun _ => .refl S.const) (fun x => S.value (𝒩.point x.1 x.2)) S.member

variable (W) in
abbrev atTopTypicalFilter : Filter (ℕ × Far W) := atTop ×ˢ typicalFar W

abbrev netMean (y : ℕ × Far W) (φ : Pt y.2.K S → ℝ) : ℝ := 𝒩.above U y.1 fun k => φ (fixed R y.2 (𝒩.point y.1 k))

abbrev bias (y : ℕ × Far W) (φ : Pt y.2.K S → ℝ) : ℝ := (y.2.w.restrict (y.2.plane ⁻¹' U) fun z => φ (pt R y.2 z)) - netMean R 𝒩 U y φ

theorem mass_restrict_le {P : Type} (w : Weight P) [w.IsMean] (s) : (w.restrict s).mass ≤ 1 := by simp

variable {R 𝒩 𝒩' U}

omit [Complete Ω] in
theorem IsGeneric.dual (h : IsGeneric S 𝒩) : IsGeneric S (dualNet 𝒩) := fun α _ p m K c => by
  convert h p (fun a => (m a).mirror) _ (S.const_mirror c) using 2 <;> rw [← S.mirror.rk_eq] <;> simp [blockOf, value_dual_dual, -Emb.rk_eq, -Spec.rk_eq]

theorem IsGeneric.hull_le (h : IsGeneric S 𝒩) (emb : ∀ᶠ F in typicalFar W, ∃ f, F.Embeds R f) (u : Fin n → Member) (Λ : ℕ) (e : 0 < ε) : ∀ᶠ y : ℕ × Far W in atTopTypicalFilter W,
    (𝒩.above U y.1).hull Λ ⊤ (fun k => redMod θ ((fixed R y.2 (𝒩.point y.1 k)).ker u)) ≤ rawHull S.const Λ ⊤ (prodKer S u S.member) + ε := by
  obtain ⟨J, c, l⟩ : ∃ J, S.const J ∧ exc ⊤ J + Λ * exc J (prodKer S u S.member) < rawHull S.const Λ ⊤ (prodKer S u S.member) + ε := by
    by_contra! h; linarith [le_rawHull h]
  have t := Descent.tendsto_mean (h.tendsto_excess (.const c) ((Tracks.sigma fun i => (Tracks.gen (u i)).copy (place S i)).map (sumMat _)))
  rw [prodKer_eq] at l
  filter_upwards [(((t.const_mul (Λ : ℝ)).const_add _).eventually_le_const l).prod_mk emb] with ⟨i, F⟩ ⟨l, f, emb⟩
  obtain ⟨J, rfl⟩ := S.const.exists_incl c
  grw [Weight.hull_le _ _ _ _ (redMod θ (f J)), prodKer_eq, ← l, Weight.share, Weight.apply_le (Weight.restrict_le _ _) fun _ => exc_nonneg ..]
  refine add_le_add (by simp [excess_of_ge₂]) (mul_le_mul_of_nonneg_left (Weight.mono _ fun k => ((redMod θ).excess_spec_le ..).trans_eq ?_) Λ.cast_nonneg)
  rw [Pt.ker, show (fixed R F _).value = _ from funext (value_fixed emb _), ← map_prodKer, f.excess_hom_eq, ← S.const.incl.excess_hom_eq, map_prodKer, prodKer_eq]; simp

theorem IsGeneric.compare (h : IsGeneric S 𝒩) (emb : ∀ᶠ F in typicalFar W, ∃ f, F.Embeds R f)
    (same : ∀ {n} (w : Word n), ∀ θ > 0, ∀ t < 1, ∀ δ > 0, ∀ᶠ y : ℕ × Far W in atTopTypicalFilter W, ∀ i (z : Fin i → _), letI φ x := w.gain θ (fun a => fixed R y.2 (𝒩.point y.1 (z a))) x ⊓ t
      netMean R 𝒩' U y φ ≤ netMean R 𝒩 U y φ + δ) (w : Word 1) (o : 0 < θ) (e : 0 < ε) :
    ∀ᶠ y : ℕ × Far W in atTopTypicalFilter W, ∀ p (X : (y.2.K.Red θ).Sub _), netMean R 𝒩' U y (w.share p X) ≤ netMean R 𝒩 U y (w.share p X) + 3 * ε := by
  obtain ⟨N, big⟩ := exists_nat_ge (1 / ε)
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt e (N * ε * 5)
  have layer (i : ℕ) : ∀ᶠ y : ℕ × Far W in atTopTypicalFilter W, ∀ p (X : (y.2.K.Red θ).Sub _), (𝒩'.above U y.1).prob {k | i * ε + ε + ε < w.share p X (fixed R y.2 (𝒩'.point y.1 k))} ≤
      (𝒩.above U y.1).prob {k | i * ε + ε < w.share p X (fixed R y.2 (𝒩.point y.1 k))} + 5 * δ := by
    obtain l | l := le_or_gt 1 (i * ε + ε + ε)
    · exact .of_forall fun y p X => by simp only [((w.share_mem ..).2.trans l).not_gt]; simp [add_nonneg, d.le]
    obtain ⟨k, n, w', Θ, o, η, p, out⟩ := w.exists_layer S o e (show 0 < δ * (ε / 4) by positivity) (by positivity) l
    filter_upwards [eventually_all.2 fun a => h.hull_le (U := U) (θ := Θ) emb (w'.u a) n p,
      same w' Θ o (ε / 4) (by linarith [show 0 ≤ i * ε by positivity]) (δ * (ε / 4)) (by positivity)] with y a b p X
    exact le_of_mul_le_mul_right ((out _ (fun k => fixed R y.2 (𝒩'.point y.1 k)) _ _ (mass_restrict_le ..) a b p X).trans_eq (by ring)) (div_pos e four_pos)
  filter_upwards [(range N).eventually_all.2 fun i _ => layer i] with y h p X
  exact (le_of_layers (n := N) e.le (fun _ => w.share_mem ..) (fun _ => w.share_mem ..) (mass_restrict_le ..) ((div_le_iff₀ e).1 big)
    fun i l => h i (mem_range.2 l) p X).trans (by linarith)

variable {s : Set (Far W)} {𝒜 : Set (Set Lattices.Lat)} (h : 𝒩.Serves S Y s 𝒜) (typ : s ∈ typicalFar W)

omit [Complete Ω] in
theorem fixed_value (F : Far W) (g) : (fixed R F g).value = fun m => F.limit.lim fun i => Y.member (.ofPoint g (F.p i).leg 1) m := by
  simp only [Far.value, Points.far_zero]; rfl

include h typ
set_option linter.unusedSectionVars false

theorem bias_block (u : U ∈ 𝒜) (m : α → Member) (o : 0 < θ) (e : 0 < ε) :
    ∀ᶠ y : ℕ × Far W in atTopTypicalFilter W, ∀ p X, |bias R 𝒩 U y fun x => exc X (redMod θ (blockOf x.value p m))| ≤ ε :=
  ((h.law m u o e).prod_mk typ).mono fun y h p X => by simpa only [← fixed_value (R := R)] using h.1 _ h.2 p X

theorem bias_share (u : U ∈ 𝒜) (o : 0 < θ) (e : 0 < ε) : ∀ᶠ y : ℕ × Far W in atTopTypicalFilter W, ∀ p (X : (y.2.K.Red θ).Sub _), |bias R 𝒩 U y (w.share p X)| ≤ ε := by
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt (mul_pos e w.rank_pos) (1 + 2 * (Nat.card (Σ _ : w.α × Fin n, Unit) + Nat.card (Σ _ : w.α, Unit)))
  filter_upwards [bias_block (R := R) h typ u (fun b : w.α × Fin n => w.u b.1 b.2) o d, bias_block (R := R) h typ u (fun _ : Unit => 1) o d] with y a b p X
  obtain ⟨c, l, eq⟩ : ∃ c, |c| ≤ (Nat.card (Σ _ : w.α × Fin n, Unit) + Nat.card (Σ _ : w.α, Unit) : ℝ) ∧ ∀ x : Pt y.2.K S, w.share p X x =
      w.rank⁻¹ * (exc (X.comap w.mat) (redMod θ (blockOf x.value (fun b => p b.1 * place S b.2) fun b => w.u b.1 b.2)) +
        2 * c * exc ⊤ (redMod θ (blockOf x.value 1 fun _ : Unit => 1))) := by
    have k {ι} [Finite ι] (X Z : (y.2.K.Red θ).Sub ι) : |rk X - rk Z| ≤ Nat.card ι :=
      abs_sub_le_of_nonneg_of_le (rk_nonneg _) ((rk_mono le_top).trans rk_top.le) (rk_nonneg _) ((rk_mono le_top).trans rk_top.le)
    refine ⟨_, (abs_add_le ..).trans (add_le_add (k (redMod θ (blockOf (fixed R y.2 1).value 1 1)) (X.comap w.mat)) (k X (redMod θ (w.ker p (fixed R y.2 1))))), fun x => ?_⟩
    rw [Word.share, excess_swap₂ _ X, excess_swap₂ _ (X.comap _), ← excess_map_eq_comap, ← w.redMod_ker o]
    simp [excess_of_ge₂ le_top, w.rk_ker, rk_sigma, x.rk_value, Far.value]; ring
  simp only [bias, netMean, eq, Weight.const_mul, Weight.map_add]
  grw [← mul_sub, add_sub_add_comm, ← mul_sub, abs_mul, abs_add_le, abs_mul, a, b, abs_mul, l, abs_two, abs_inv, abs_of_pos w.rank_pos, inv_mul_le_iff₀ w.rank_pos]
  linarith

theorem bias_min (u : U ∈ 𝒜) (o : 0 < θ) (l : t < 1) (e : 0 < ε) : ∀ᶠ y : ℕ × Far W in atTopTypicalFilter W, ∀ p (X : (y.2.K.Red θ).Sub _), |bias R 𝒩 U y (w.share p X · ⊓ t)| ≤ 4 * ε := by
  obtain ⟨k, small, pos⟩ := (((Real.tendsto_sqrt_atTop.inv_tendsto_atTop.eventually_le_const e).natCast_atTop).and (eventually_gt_atTop 0)).exists
  have τ := sub_pos.2 l
  filter_upwards [bias_share (R := R) w h typ u o e, bias_share (R := R) (w.pow k) h typ u (θ := k * θ * (1 - t)) (by positivity) (div_pos e τ)] with y a b p X
  obtain ⟨q, Z, power⟩ := w.exists_share (S := S) p X o pos τ
  have k {P : Type} (ν : Weight P) [ν.IsMean] (s) (x : P → Pt y.2.K S) := ((ν.restrict s).abs_le_mass_mul fun z =>
    show |w.share p X (x z) ⊓ t - w.share p X (x z) + (1 - t) * (w.pow k).share q Z (x z)| ≤ ε by
      convert (power (x z)).1.trans small using 2; rw [posPart_def]; grind).trans (mul_le_of_le_one_left e.le (mass_restrict_le ν s))
  have x := k y.2.w (y.2.plane ⁻¹' U) (pt R y.2); have z := k (𝒩.w y.1) {k | ↑(𝒩.point y.1 k) ∈ U} fun k => fixed R y.2 (𝒩.point y.1 k)
  replace a := a p X; replace b := b q Z
  rw [le_div_iff₀' τ, ← congrArg (· * _) (abs_of_pos τ), ← abs_mul] at b
  simp only [bias, netMean, Weight.map_add, Weight.map_sub, Weight.const_mul, abs_le] at a b x z ⊢; constructor <;> linarith

variable (sym : Symmetries R) (emb : ∀ᶠ F in typicalFar W, ∃ f, F.Embeds R f) (meas : ∀ U ∈ 𝒜, MeasurableSet U)
include sym emb meas

theorem bias_dual (u : U ∈ 𝒜) (m : α → Member) (o : 0 < θ) (e : 0 < ε) :
    ∀ᶠ y : ℕ × Far W in atTopTypicalFilter W, ∀ p X, |bias R (dualNet 𝒩) U y fun x => exc X (redMod θ (blockOf x.value p m))| ≤ ε := by
  obtain _ | _ := isEmpty_or_nonempty α
  · refine .of_forall fun y p X => ?_
    have (A : (y.2.K.Red θ).Sub (Σ _ : α, Unit)) : exc X A = 0 := ((excess_le_rk₂ ..).trans ((rk_mono le_top).trans (by simp))).antisymm (exc_nonneg ..)
    simpa [this, bias, netMean] using e.le
  let g (x : 𝒩.P × Bool) := bif x.2 then 𝒩.point x.1.1 x.1.2 else dual (𝒩.point x.1.1 x.1.2)
  have same {n} (w : Word n) (θ) (o : 0 < θ) (t) (l : t < 1) (δ) (d : 0 < δ) : ∀ᶠ y : ℕ × Far W in atTopTypicalFilter W, ∀ i (z : Fin i → _),
      letI φ x := w.gain θ (fun a => fixed R y.2 (g (z a))) x ⊓ t; |netMean R (dualNet 𝒩) U y φ - netMean R 𝒩 U y φ| ≤ δ := by
    replace d : 0 < δ / 8 := by positivity
    filter_upwards [bias_min (R := R) w h typ u o l d, bias_min (R := R) w.mirror h typ u o l d, emb.prod_inr _, Eventually.prod_inr
      (eventually_countable_forall.2 fun z : (Σ i, Fin i → _) × _ => typical_gain w sym (g ∘ z.1.2) (g z.2)) _] with y a b ⟨f, emb⟩ mirror i z
    replace mirror k := mirror (⟨i, z⟩, ⟨y.1, k⟩, true) f emb θ o
    replace a := a 1 (common (redMod θ <| w.ker 1 ·) fun a => fixed R y.2 (g (z a)))
    replace b := b 1 (common (redMod θ <| w.mirror.ker 1 ·) fun a => fixed R y.2 (dual (g (z a))))
    have x := (mirror 0).2 U t (meas U u)
    have x' := (𝒩.above U y.1).congr fun k => congrArg (· ⊓ t) (mirror k).1
    simp only [← Word.gain_eq] at a b
    replace b := congr(|$x - $x'|).ge.trans b
    rw [netMean, show (dualNet 𝒩).above U y.1 = 𝒩.above U y.1 by simp only [Net.above, mk_mul_fricke]]
    exact (abs_sub_le _ _ _).trans ((add_le_add ((abs_sub_comm ..).trans_le b) a).trans (by linarith))
  have gen : IsGeneric S 𝒩 := by simpa only [Net.most, h.filter] using h.type
  have := Fintype.ofFinite α
  let w : Word 1 := ⟨α, fun a _ => m a⟩
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt e (w.rank * 4)
  filter_upwards [bias_share (R := R) w h typ u o d,
    gen.compare (𝒩' := dualNet 𝒩) (U := U) emb (fun w θ o t l δ d => (same w θ o t l δ d).mono fun y h i z =>
      sub_le_iff_le_add'.1 (abs_sub_le_iff.1 (h i fun a => (⟨_, z a⟩, true))).1) w o d,
    gen.dual.compare (𝒩' := 𝒩) (U := U) emb (fun w θ o t l δ d => (same w θ o t l δ d).mono fun y h i z =>
      sub_le_iff_le_add'.1 (abs_sub_le_iff.1 (h i fun a => (⟨_, z a⟩, false))).2) w o d] with y a b c p X
  let q a := p a * (place S (0 : Fin 1))⁻¹
  have eq (x : Pt y.2.K S) : exc X (redMod θ (blockOf x.value p m)) = w.rank * w.share q X x := by
    rw [Word.share, mul_div_cancel₀ _ w.rank_pos.ne']; simp [Word.ker, prodKer, q, w, ← perm_mul]
  replace a := a q X; replace b := b q X; replace c := c q X
  simp only [eq]; simp only [bias, netMean, Weight.const_mul] at a b c ⊢
  grw [← mul_sub, abs_mul, abs_of_pos w.rank_pos, ← small, mul_assoc, mul_le_mul_iff_right₀ w.rank_pos]
  rw [abs_le] at *; constructor <;> linarith

theorem exists_serves_dual : ∃ s ∈ typicalFar W, (dualNet 𝒩).Serves S Y s 𝒜 := by
  obtain ⟨u, dense⟩ := exists_dense_members
  have pos (n : ℕ) := Nat.one_div_pos_of_nat (α := ℝ) (n := n)
  have := h.countable.to_subtype
  choose _ late _ typical law using fun r : (Σ k, Fin k → ℕ) × 𝒜 × ℕ × ℕ =>
    eventually_prod_iff.1 (bias_dual h typ sym emb meas r.2.1.2 (u ∘ r.1.2) r.2.2.1.cast_add_one_pos (pos r.2.2.2))
  have gen : IsGeneric S 𝒩 := by simpa only [Net.most, h.filter] using h.type
  refine ⟨_, eventually_countable_forall.2 typical, h.filter, h.univ, h.countable, by simpa only [Net.most, h.filter] using gen.dual, fun {α} _ m U θ ε mem o e => ?_⟩
  have := Fintype.ofFinite α
  obtain ⟨Θ, deep⟩ := exists_nat_ge θ
  obtain ⟨i, small⟩ := ((tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ((Θ + 1) / θ * (1 + 2 * Fintype.card α))).eventually_le_const (u := ε) (by simpa)).exists
  let σ := (Fintype.equivFin α).symm
  choose r near using fun k => dense.mem_nhds (eventually_near_member (m (σ k)) (div_pos (pow_pos (pos i) 2) Y.C_pos))
  filter_upwards [late (⟨_, r⟩, ⟨U, mem⟩, Θ, i)] with c late F typ p X
  obtain ⟨X', e⟩ := Fixed.exists_deeper (Θ := Θ + 1) F Y.toRules σ p m X o (by linarith)
  have move {P : Type} (ν : Weight P) [ν.IsMean] (s) (x : P → F.Pt) := ((ν.restrict s).abs_le_mass_mul fun z =>
    (F.abs_testOf_sub_le Y.toRules (p ∘ σ) (m ∘ σ) X' (u ∘ r) (x z) (x z)).trans
      (sum_le_card_nsmul _ _ _ fun k _ => F.dist_member_le _ (pos i).le (.of_forall fun _ => near k _))).trans
    (mul_le_of_le_one_left (by positivity) (mass_restrict_le ν s))
  have a := move F.w (F.plane ⁻¹' U) fun z => z
  have b := move (𝒩.w c) {k | ↑(dual (𝒩.point c k)) ∈ U} fun k _ => (dual (𝒩.point c k), 0)
  replace law := law _ late (typ _) (p ∘ σ) X'
  simp only [Far.testOf, Weight.map_sub, card_fin, nsmul_eq_mul, bias, netMean] at e a b law
  simp only [← fixed_value (R := R), e, Weight.const_mul]
  grw [← mul_sub, abs_mul, abs_of_pos (by positivity), ← small, mul_assoc]; gcongr
  rw [abs_le] at *; constructor <;> linarith

end RankTwoForms.Same.Near

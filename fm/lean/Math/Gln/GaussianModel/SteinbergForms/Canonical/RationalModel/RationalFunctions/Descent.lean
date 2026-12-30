import Gln.GaussianModel.SteinbergForms.Canonical.RationalModel.RationalFunctions.MiddleFibre
import Gln.GaussianModel.SteinbergForms.Canonical.RationalModel.RationalFunctions.LinearCongruences
import Gln.GaussianModel.SteinbergForms.Canonical.Descent.Lemmas

noncomputable section

namespace SteinbergForms.Canonical.Model.Const
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology Filling
open SteinbergRankThree (Bop)
open SteinbergRankThree.Bop (Deep deep_iff)
open Filling.Divisor (std)
open PairedFactors (dep)
open Cover (Mapped)

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {θ ε b l : ℝ} {U : Set Site} {𝒰 : Ultrafilter ℕ} [Unbounded (𝒰 : Filter ℕ)]
  {V : ValuedPow 𝒰 1 K} {v : SteinbergRankThree.Limit.Scaled V} {a G : ℕ → Y.Pt → Bop K} {L : (constant Y v).Limit} {F : L.Pt → Bop V.K} {N : Nearly Y} {σ : PairedFactors.Scales}
  {Q : Common fun _ : Unit => σ.chart Y} {X : Twigs Q} {w u : Fin 2 → ℝ}
set_option linter.unusedSectionVars false

variable (X) in
def Plain : Prop := ∀ w : Fin 2 → ℝ, (∀ k, 0 < w k) → ∀ δ > 0, ∃ N, ∀ γ > 0, ∀ θ ≥ 1, ∀ η > 0, ∀ S : Set Site, S.Countable →
  ∃ (U : _) (t a : Fin (N + 1) → _) (B : _), Set.Countable U ∧ Disjoint S U ∧ X.IsLine U θ η w 1 t a B ∧ ∀ δ' ∈ Set.Icc δ δ⁻¹, (σ.chart Y).Generates θ γ δ' w (a · ())

theorem isLine_mono {N η q B T} {t a : Fin N → _} (h : X.IsLine U θ η w q t a B) (l : U ⊆ T) (d : Disjoint Y.sites T) : X.IsLine T θ η w q t a B :=
  ⟨h.1, fun p y => let ⟨a, b, c⟩ := h.2.1 p y; ⟨On.mono a l, b.mono l, (c · |>.mono l)⟩, h.2.2.1, fun p => ⟨d, (h.2.2.2 p).2⟩⟩

theorem Plain.pure (h : Plain X) : X.Pure := fun w p => by
  choose! N h using h w p
  refine ⟨fun _ => N, fun θ one η pos s S c => ?_⟩
  choose U t a B u d line gen using fun x : {x : s // 0 < x.1.1 ∧ 0 < x.1.2} => h _ x.2.2 _ x.2.1 θ one η pos S c
  exact ⟨_, 1, Set.countable_iUnion u, Set.disjoint_iUnion_right.2 d, fun γ g δ d m => ⟨_, _, _,
    isLine_mono (line ⟨⟨_, m⟩, g, d⟩) (Set.subset_iUnion U _) (Set.disjoint_iUnion_right.2 fun x => ((line x).2.2.2 ()).1), fun _ => gen ⟨⟨_, m⟩, g, d⟩⟩⟩

theorem Above.length_low {f} (h : Above Y 0 f) (θ) : Y.gauss.length (-1) θ f = Y.gauss.length 0 θ f :=
  Y.gauss.mean.congr_ae (Eventually.mono h fun _ h => by rw [FilledFibreForms.lenIn_eq (deep_iff.1 h.mono), FilledFibreForms.lenIn_eq (deep_iff.1 h)])

theorem Rep.above_of_length (h : Rep L a F) (p : 0 < θ) {e : ℕ → ℝ} (t : Tendsto e 𝒰 (𝓝 0)) (k : ∀ᶠ i in 𝒰, Y.gauss.length (-1) θ (a i) ≤ e i) : Above L.toFibre θ F :=
  h.above_iff.2 fun s l ε z => (k.and (t.eventually_lt_const (mul_pos (sub_pos.2 (max_lt l p)) z))).mono fun i k => (tally_mono _ (le_max_left s 0)).trans_lt <|
    lt_of_mul_lt_mul_left ((length_mem _ (max_lt l p).le).1.trans_lt ((k.1.trans_lt k.2).trans_le'
      (Y.gauss.mean.mono fun _ => len_mono_left (inf_le_inf_left _ (ball_le_ball (by simp))) _))) (sub_pos.2 (max_lt l p)).le

theorem exists_width (σ : PairedFactors.Scales) (Y : Fibre n K) (p : ∀ k, 0 < w k) : ∃ u, (∀ k, 0 < u k) ∧ (σ.chart Y).weight u = w :=
  ⟨fun k => w (σ.swap⁻¹ k) / σ.scale (σ.swap⁻¹ k), fun _ => div_pos (p _) (σ.pos _), funext fun k => by simp [Chart.weight, mul_div_cancel₀, (σ.pos k).ne']⟩

@[fun_prop] theorem continuous_weight : Continuous (σ.chart Y).weight := continuous_pi fun _ => (continuous_apply _).const_mul _
@[scoped simp] theorem rk_limit (D) : rk (L.frame D) = rk (Y.frame D) := by rw [L.rk_frame, Y.rk_frame, L.unit_eq]

theorem holds_of_row {J : Type} [Fintype J] {q : J → _} {G : Y.Pt → Bop K} {z} (form : ∀ j, Form Y ((σ.chart Y).weight z) (q j)) (int : ∀ y, Deep 0 (G y)) (pu : ∀ k, 0 < u k)
    (le : w ≤ u + z) (sum : ∑ j, Y.gauss.length 0 θ (G * q j) ≤ ε * θ) : letI C := σ.chart Y
    C.Holds θ ε (θ * C.vol w - gap Y θ (C.weight u) (C.weight z) q) w 1 fun y => (Bop.val (G y)).submodulePreimage (ball θ) := by
  have E := (Fintype.equivFin J).symm
  have same {α} [SemilatticeSup α] [OrderBot α] (f : J → α) : (Finset.univ.sup fun j => f (E j)) = Finset.univ.sup f := by rw [← Finset.map_univ_equiv E, Finset.sup_map]; rfl
  have e : (σ.chart Y).reach θ u z (q <| E ·) = len (image Y ((σ.chart Y).weight u) ((σ.chart Y).weight (u + z)) q) (ball θ) :=
    ((σ.chart Y).reach_eq (fun _ => form _) _).2.trans (congrArg (len · _) (same fun j => (Y.act ((σ.chart Y).div u) _ (q j)).act (ball 0)))
  rw [show θ * (σ.chart Y).vol w - gap Y θ ((σ.chart Y).weight u) ((σ.chart Y).weight z) q = (σ.chart Y).reach θ u z (q <| E ·) - θ * ((σ.chart Y).vol (u + z) - (σ.chart Y).vol w) by
    rw [e, gap, Chart.vol_eq _ (u + z), map_add (σ.chart Y).weight]; ring]
  refine (σ.chart Y).holds_of_reach (fun _ => form _) pu le (sum.trans' ?_)
  simp only [Frames.List.length]; rw [← Weight.map_sum]
  refine Y.gauss.mean.mono_ae ((eventually_all.2 (form · |>.1.above)).mono fun y low => ?_)
  have i := values_le low
  have deep := act_le_iff.1 (act_ball_le (deep_iff.1 (int y)) θ)
  rw [clip, show values (q <| E ·) y = values q y from same fun j => (q j y).lattice, inf_of_le_left (i.trans (ball_le_ball (by simp))), Pi.one_apply, map_one, act_one]
  refine (len_mono_right _ le_sup_left ⟨|θ|, le_inf ((twist_le _ (abs_nonneg θ)).trans i) (((twist _).mono i).trans (le_trans (by simpa using ball_le_ball (le_abs_self θ)) deep))⟩).trans ?_
  rw [inf_comm, len_inf_of_le i]
  refine (len_finsetSup_le _ _ _ fun j _ => (Bop.lattice_within_ball _ θ).trans_le deep).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [Pi.mul_apply, FilledFibreForms.lenIn_eq (deep_iff.1 ((int y).mul (low j))), Bop.lattice_mul, FilledFibreForms.len_act_eq _ _ _ (Bop.lattice_mul (G y) _ ▸ Bop.lattice_within_ball ..)]

variable (slow : X.Slow) (plain : Plain X) (near : ∀ {ε f}, N.Near ε f ↔ Q.NearMap ε fun _ y => Bop.val (f y))
include slow plain near

theorem exists_descent (pw : ∀ k, 0 < w k) (pb : 0 < b) : letI C := σ.chart Y; ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ k, ∀ θ ≥ 1, ∀ {U G F l}, Set.Countable U → Disjoint Y.sites U →
    Rep L G F → N.Seq 𝒰 G → (∀ i y, Deep 0 (G i y) ∧ (G i y).On U) → (∀ a > 0, ∀ᶠ i in 𝒰, ∃ l' ≥ l, C.Holds θ a l' w 1 fun y => (Bop.val (G i y)).submodulePreimage (ball θ)) →
      Solvable (Y := L.toFibre) (ring L N) θ (C.weight fun _ => ε) (C.weight w) F k (θ * (C.vol w + b) - l) := by
  filter_upwards [slow.stage pw (b := b / 5) (by positivity), self_mem_nhdsWithin, nhdsWithin_le_nhds ((Continuous.tendsto
    (f := fun ε : ℝ => (σ.chart Y).vol ((fun _ => ε) + w)) (by fun_prop) 0).eventually_le_const (u := (σ.chart Y).vol w + b / 5) (by simpa [← Pi.zero_def]))]
    with ε ⟨k, _, stage⟩ (ε₀ : 0 < ε) (vol : _ ≤ _)
  refine ⟨k, fun θ one U G F l cU dU rep seq good holds => ?_⟩
  have θ₀ : 0 < θ := by positivity
  have eq i y := related_graph (θ := θ) (deep_iff.1 (good i y).1)
  obtain ⟨u, zero, pos, H⟩ := exists_slow (𝒰 := 𝒰) (P := fun u i => ∃ h c s : Fin k → Tuple fun _ : Unit => σ.chart Y,
      (∀ j, ∃ T, Q.IsSection T θ u (θ * u) (fun _ => u) w 1 (h j) (c j) (s j)) ∧ (Y.gauss.mean fun y => clip θ (values (h · ()) y) ((Bop.val (G i y)).submodulePreimage (ball θ))) ≤ 4 * u * θ ∧
        l - 4 * (b / 5) * θ ≤ (σ.chart Y).reach θ (fun _ => ε - u) (w + fun _ => u) (s · ())) <| by
    filter_upwards [stage, self_mem_nhdsWithin] with u ⟨a, pa, γ, g, δ, d, stage⟩ p
    obtain ⟨M, plain⟩ := plain w pw δ d
    obtain ⟨η, stage, p⟩ := ((stage M θ one u p).and self_mem_nhdsWithin).exists
    obtain ⟨T, t, f, B, c, d, line, gen⟩ := plain γ g θ one η p _ Y.countable
    filter_upwards [holds a pa, seq η p] with i ⟨l', le, holds⟩ rat
    obtain ⟨_, h, c, s, -, -, sec, x, y⟩ := stage _ _ t f B (c.union cU) (isLine_mono line (by simp) (d.union_right dU)) (fun _ => gen) Unit _ (near.1 rat)
      (fun _ y => On.inr (good i y).2) θ ⟨θ₀.le, le_rfl⟩ () l' (by simpa only [eq] using! holds)
    exact ⟨h, c, s, fun j => ⟨_, sec j⟩, by simpa only [eq] using! x (), by linarith⟩
  obtain ⟨h, H⟩ := H.choice; obtain ⟨c, H⟩ := H.choice; obtain ⟨s, H⟩ := H.choice
  have sec j := H.mono fun _ h => h.1 j
  have thin : Tendsto (fun i => (σ.chart Y).weight fun _ => u i) 𝒰 (𝓝 0) := (continuous_weight.tendsto' _ _ (map_zero _)).comp (tendsto_pi_nhds.2 fun _ => zero)
  choose g x y form inv off rc rs using fun j => exists_ratio L (a := (c · j ())) (b := (s · j ())) (D := std n ((σ.chart Y).weight w)) Y.countable
    (narrow_of (map_zero _) thin ((sec j).mono fun _ ⟨_, h⟩ => by rw [zero_add]; exact (h.denom ()).1))
    (narrow_of (by simp) thin ((sec j).mono fun _ ⟨_, h⟩ => by rw [← map_add, ← map_add]; exact (h.num ()).1)) (by simp) θ₀ fun e p =>
      ((sec j).and ((zero.const_mul θ).eventually_le_const (u := e) (by simpa))).mono fun _ ⟨⟨_, h⟩, l⟩ =>
        (sub_le_sub_left l θ).trans ((h.denom ()).2.trans_eq (((h.denom ()).1.1.above (height_std ..)).length_low θ))
  rw [← sites_constant (L := L)] at form off
  have low j : ∀ᶠ i in 𝒰, ∀ y, Deep (-1) (h i j () y) := (sec j).mono fun i ⟨_, h⟩ y => (deep_iff.2 (h.above () y)).mono (neg_le_neg (pos i).2)
  choose f rh using fun j => exists_rep' (L := L) (low j)
  have close j : Above L.toFibre θ (g j - f j) := ((((rs j).sub ((rh j).mul (rc j))).above_of_length θ₀ zero ((sec j).mono fun _ ⟨_, h⟩ => by
    simpa using! (h.num ()).2)).mul (inv j).right.above).congr ((inv j).ae.mono fun _ h => by simp [sub_mul, mul_assoc, h])
  refine ⟨g, fun j => ⟨⟨form j, ?_⟩, f j, ⟨_, _, (rh j).above ((low j).mono fun _ => .of_forall), rh j,
    fun _ p => ((sec j).and (zero.eventually_le_const p)).mono fun _ ⟨⟨_, h⟩, l⟩ => N.mono (near.2 h.near) l⟩, close j⟩, ?_⟩
  · simpa [mul_sub] using ((rep.above (.of_forall fun i => .of_forall (good i · |>.1))).mul (close j)).add <|
      (rep.mul (rh j)).above_of_length θ₀ (by simpa using (zero.const_mul 4).mul_const θ) <| (H.and (low j)).mono fun i H => H.1.2.1.trans' <| Y.gauss.mean.mono fun y => by
        refine (len_mono_left inf_le_left _ (Bop.lattice_within_ball ..)).trans ?_
        simp only [Pi.mul_apply]
        rw [Bop.lattice_mul, FilledFibreForms.len_act_eq _ _ _ (Bop.lattice_mul (G i y) _ ▸ Bop.lattice_within_ball ..), clip, sup_of_le_left (act_le_iff.1 (act_ball_le (deep_iff.1 (good i y).1) θ))]
        exact len_mono_left (le_inf (le_values (h i · ()) j y) (deep_iff.1 (H.2 y))) _ ((within_ball inf_le_right θ).trans_le (act_le_iff.1 (act_ball_le (deep_iff.1 (good i y).1) θ)))
  have le := (σ.chart Y).weight_mono (le_add_of_nonneg_right (a := w) zero_le_one)
  have big i : (w + fun _ => u i) ≤ w + 1 := add_le_add le_rfl fun _ => (pos i).2
  have unit j : Form L.toFibre ((σ.chart Y).weight w) ((g * x) j) := ⟨(form j).1.mul (inv j).left, (form j).2.mul (off j).1⟩
  have := ge_of_tendsto (tendsto_image (f := g * x) rs (fun j => (sec j).mono fun i ⟨_, h⟩ => Form.mono (h.num ()).1 ((σ.chart Y).weight_mono (big i))) (unit · |>.mono le)
    ((σ.chart Y).weight fun _ => ε) θ) <| H.mono fun i H => have f j := ((H.1 j).choose_spec.num ()).1
      H.2.2.trans (((σ.chart Y).reach_mono f (fun k => (add_pos (pw k) (pos i).1).le) (big i) (u' := fun _ => ε) (fun _ => sub_le_self _ (pos i).1.le) θ₀).trans
        (by rw [← map_add]; exact ((σ.chart Y).reach_eq (fun j => Form.mono (f j) ((σ.chart Y).weight_mono (big i))) _).2.le))
  rw [len_image_eq unit le, image_unit (Y := L.toFibre) form inv off] at this
  rw [Chart.vol_eq, map_add] at vol; rw [gap, rk_limit]; linear_combination this + θ * vol

set_option maxHeartbeats 500000 in
theorem descend {J : Type} [Fintype J] {x : J → _} (pw : ∀ k, 0 < w k) (pu : ∀ k, 0 < u k) (one : 1 ≤ θ) (pb : 0 < b) (m : F ∈ ring L N) (i : Above L.toFibre 0 F)
    (o : ∀ᶠ y in L.gauss.mean.ae, (F y).On L.sitesᶜ) (h : ∀ j, Form L.toFibre w (x j) ∧ Above L.toFibre θ (F * x j)) :
    ∃ e k, (∀ i, 0 < e i) ∧ Solvable (Y := L.toFibre) (ring L N) θ e w F k (gap L.toFibre θ u w x + b) := by
  have θ₀ : 0 < θ := by positivity
  obtain ⟨⟨w, w₀, rfl⟩, u, u₀, rfl⟩ := And.intro (exists_width σ Y pw) (exists_width σ Y pu)
  obtain ⟨ε, ⟨k, H⟩, p⟩ := ((exists_descent (L := L) slow plain near w₀ (b := b / 3 / θ) (by positivity)).and self_mem_nhdsWithin).exists
  obtain ⟨U, _, _, good, d⟩ := exists_off i m L.countable o
  obtain ⟨z, -, z', e, G, rep, -, seq, int⟩ := good.exists_integral
  obtain ⟨c, c', -, inv, off, -, -, frac⟩ := exists_fraction (L := L) L.countable (fun _ => height_std ..) (h · |>.1)
  choose q r narrow using frac
  rw [sites_constant] at d narrow
  obtain ⟨s, sol, long⟩ := H θ one (l := θ * (σ.chart Y).vol w - gap L.toFibre θ ((σ.chart Y).weight u) ((σ.chart Y).weight w) x - 2 * b / 3) good.countable d rep seq int fun a pa => by
    obtain ⟨η, p, vol⟩ := ((Continuous.tendsto (f := fun η : ℝ => θ * (σ.chart Y).vol (u + (w + fun _ => η))) (by fun_prop) 0).eventually_le_const
      (u := θ * (σ.chart Y).vol (u + w) + b / 3) (by simpa [← Pi.zero_def])).exists_gt
    obtain ⟨δ, δ₀, small⟩ := (eventually_all.2 fun k => eventually_le_nhds (mul_pos (σ.pos k) p)).exists_gt
    have le := (σ.chart Y).weight_mono (le_add_of_nonneg_right (a := w) fun _ => p.le)
    have form j : ∀ᶠ i in 𝒰, Form Y ((σ.chart Y).weight (w + fun _ => η)) (q j i) := (narrow j δ δ₀).mono fun _ h =>
      ⟨widen h.1 (by simp only [map_add]; exact add_le_add le_rfl (std_le small)) (by simp) (by simp), h.2⟩
    have unit j : Form L.toFibre ((σ.chart Y).weight w) ((x * fun _ : J => c) j) := ⟨(h j).1.1.mul inv.left, (h j).1.2.mul off.1⟩
    have lim := tendsto_image (f := x * fun _ => c) r form (unit · |>.mono le) ((σ.chart Y).weight u) θ
    rw [len_image_eq unit le, image_unit (h · |>.1) (fun _ => inv) fun _ => off] at lim
    filter_upwards [eventually_all.2 form, lim.eventually_const_le (sub_lt_self _ (b := b / 3) (by positivity)),
      (tendsto_finsetSum .univ fun j _ => (rep.mul (r j)).tendsto_length 0 θ).eventually_le_const ((mul_pos pa θ₀).trans_eq' (Finset.sum_eq_zero fun j _ =>
        L.gauss.length_eq_zero (Eventually.mono (((e.left.above (Y := L.toFibre)).mul (h j).2 : Above _ θ _).mul inv.left.above : Above _ θ _)
          fun _ h => deep_iff.1 (by simpa only [mul_assoc] using h)) _).symm)] with i form long sum
    refine ⟨_, ?_, holds_of_row form (int i · |>.1) u₀ (fun k => by simp; linarith [u₀ k]) sum⟩
    rw [Chart.vol_eq, Chart.vol_eq, map_add _ u, map_add _ u] at vol
    rw [gap, gap, rk_limit]; linear_combination long + vol
  exact ⟨_, k, fun k => mul_pos (σ.pos k) p, s, fun j => ⟨⟨(sol j).1.1, ((e.right.above (Y := L.toFibre)).mul (sol j).1.2).congr
    (e.ae.mono fun _ h => by simp [← mul_assoc, h])⟩, (sol j).2⟩, long.trans_eq (by field_simp; ring)⟩

variable (L) in
def rules (unit : ∀ {D : Poles n}, Poles.deg D = 0 → ∃ a ∈ ring L N, ∃ b, L.Inverse D.div a b) : Rules L.toFibre where
  ring := ring L N
  congr := mem_congr
  smul_mem g _ := smul_mem g
  exists_on m := let ⟨_, _, i, _⟩ := id m; let ⟨U, _, _, h⟩ := exists_good i m; ⟨U, h.countable, h.lies⟩
  power_mem_aux t := const_mem (a := fun _ => (Bop.power K (t * 1)).1) (b := (Bop.power V.K t).1) (Tends.scalarMap v t) fun _ => N.power _
  packing k := by
    obtain ⟨P, m⟩ := N.packing k
    have (a : Bop K) : ∃ b, Goes V (fun _ => a) b := let ⟨t, h⟩ := a.exists_deep; exists_goes (t := t) v (.of_forall (by simpa))
    choose f h using this
    have int {a} (l : ‖a‖ ≤ 1) : ‖f a‖ ≤ 1 := Bop.deep_zero_iff.1 ((h a).deep v (.of_forall (by simpa)))
    have mul a b : f a * f b = f (a * b) := ((h a).mul (h b)).unique (h _)
    exact ⟨⟨(f <| P.u ·), (f <| P.w ·), f P.q, (int <| P.norm_u ·), (int <| P.norm_w ·), off_empty _, off_empty _, by simp [mul, P.w_u],
      fun e => by rw [mul, P.w_u_ne e, (h 0).unique .zero], Goes.unique (a := fun _ => ∑ j, P.u j * P.w j)
        (by simp only [Goes, map_sum]; exact Tends.sum _ fun j _ => (h _).mul (h _)) .one (.of_forall fun _ => P.sum), by
        convert P.rank_q using 2
        have e : V.diag one_pos (Bop.val P.q).graph = (Bop.val (f P.q)).graph := (h _).lim
        rw [Bop.rank, Bop.rank, ← (V.diag one_pos).rk_eq (Bop.val P.q).range]; simp only [Lin.Map.range, Lin.Map.image, Hom.map_relImage, e, Lax.map_top]⟩, fun i => ⟨const_mem (h _) fun _ => (m i).1, const_mem (h _) fun _ => (m i).2⟩⟩
  inv_mem m e := inv_mem (map_zero _) e m
  unit z := let ⟨a, m, b, e⟩ := unit z; ⟨a, m, b, inv_mem height_limit e m, e⟩
  general := exists_general
  descend := descend slow plain near
  limit := exists_limit (by simp)

end SteinbergForms.Canonical.Model.Const

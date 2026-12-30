import Gln.GaussianModel.SteinbergForms.HodgeMetric.FractionRing.Defs

noncomputable section
namespace SteinbergForms.Cover
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass RankTwoForms Filter Topology Filling Lin.Sub Frac
open SteinbergRankThree (Bop)
open Filling.Divisor (poles)

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {𝒰 : Ultrafilter ℕ} [Unbounded (𝒰 : Filter ℕ)]
  {Γ P ι J : Type} [Group Γ] {G : DimGroup} [MulAction G P] [Fintype ι] [Fintype J] {V : Variety K G P} {T : Y.Toric Γ} {v : V.Var} {ε : ℝ}

open ValuedField in
theorem exists_bounded (f : K.Map Unit ι) (e : 0 < ε) : ∃ c, (Bop.toMap c).range ≤ f.range ∧ rk (f - Bop.toMap c).range ≤ ε := by
  obtain ⟨t, l⟩ := ((tendsto_lead_atTop (f.submodulePreimage (ball 0))).eventually_const_lt (sub_lt_self _ e)).exists
  obtain ⟨X, le, r⟩ := exists_lat_le (ValuedField.twist (-t) (f.submodulePreimage (ball 0)))
  obtain ⟨p, a, b, rfl⟩ := Bop.exists_proj X
  rw [← Bop.IsProj.lattice ⟨by simpa, b⟩, ← preact_twist, ← act_le_iff, Bop.lattice, ← act_comp] at le
  obtain ⟨c, q⟩ := FilledFibreForms.exists_toMap (le.trans_within (by within))
  refine ⟨c, by rw [q, Lin.Map.range, Lin.Map.image_comp]; exact Lin.Map.image_mono _ le_top, ?_⟩
  grw [q, show f - f.comp (Bop.val p) = f.comp (Bop.val (1 - p)) by ext1; simp, Lin.Map.range, Lin.Map.image_comp, Lin.Map.rk_image_le, ← Bop.rank, Bop.rank_one_sub b]
  rw [lead, ← r] at l; simp [Bop.rank] at l ⊢; linarith

theorem rk_comp_le {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] (f : K.Map κ μ) (g : K.Map ι κ) : rk (f.comp g).range ≤ rk f.range ∧ rk (f.comp g).range ≤ rk g.range := by
  rw [Lin.Map.range, Lin.Map.image_comp]; exact ⟨rk_mono (Lin.Map.image_mono _ le_top), Lin.Map.rk_image_le ..⟩

theorem rank_le_of_chart (q : K.Map ι Unit) (c : J → K.Map Unit ι) (x b : J → Bop K) {B} (l : B ≤ q.ker) :
    (∑ j, x j * b j).rank ≤ exc (∑ j, (c j).comp (Bop.val (b j))).range B + ∑ j, dist (Bop.val (x j)).graph (q.comp (c j)).graph := by
  rw [Bop.rank, show Bop.val (∑ j, x j * b j) = q.comp (∑ j, (c j).comp (Bop.val (b j))) + ∑ j, (Bop.val (x j) - q.comp (c j)).comp (Bop.val (b j)) by ext1; simp]
  refine (Lin.Map.rk_image_add_le ..).trans (add_le_add (by rw [Lin.Map.image_comp, Lin.Map.rk_image]; exact excess_mono₃ le_rfl l) ?_)
  refine (Finset.le_sum_of_subadditive (fun f : K.Map Unit Unit => rk f.range) (by simp) (fun _ _ => Lin.Map.rk_image_add_le ..) ..).trans (Finset.sum_le_sum fun j _ => ?_)
  grw [(rk_comp_le ..).1, Lin.Map.dist_graph]; linarith [rk_nonneg (Bop.val (x j) - q.comp (c j)).range]

namespace Mapped
variable [V.Generating] (φ : Mapped T v)

theorem box_le_ker {F F' α β y} {q : K.Map ι Unit} (m : F ∈ v.frames) (m' : F' ∈ v.frames) (hq : v.field q.graph) (ker : (F.box F' v.pt α β).pow ι ≤ q.ker)
    (g : v.Generic (φ.pt y)) : (F.box F' (φ.pt y) α β).pow ι ≤ ((φ.emb y).onMap q).ker := by
  have a := v.const_space m; have b := v.const_space m'
  have a' := v.const_le a; have b' := v.const_le b; have k := v.field_K m α; have k' := v.field_K m' β
  have l := v.field.inf k b'; have r := v.field.inf a' k'
  unfold Frame.box at ker ⊢
  have := (φ.emb y).mono (v.field.pow (κ := ι) (v.field.sup l r)) (Class.HasMap.preimage (f := q) hq v.field.bot) ker
  rwa [PHom.map_pow _ (v.field.sup l r), PHom.map_sup _ l r, PHom.map_inf _ k b', PHom.map_inf _ a' k', φ.emb_K g m, φ.emb_K g m', φ.emb_const y a,
    φ.emb_const y b, PHom.map_preimage (f := q) _ hq v.field.bot, PHom.map_bot] at this

theorem dist_chart (y) {q : K.Map ι Unit} {c : K.Map Unit ι} {Z} (c') (hq : v.field q.graph) (hc : v.const c.graph) (z : v.field Z) :
    dist (φ.emb y Z) (((φ.emb y).onMap q).comp c').graph ≤ dist Z (q.comp c).graph + 2 * rk (c - c').range := by
  refine (dist_triangle _ (((φ.emb y).onMap q).comp c).graph _).trans (add_le_add ?_ ?_)
  · simp only [Lin.Map.graph_comp]
    rw [← (φ.emb y).dist_eq z (v.field.relComp hq (v.const_le hc)), PHom.map_relComp _ hq (v.const_le hc), φ.emb_const y hc, PHom.graph_onMap (f := q) _ hq]
  · generalize (φ.emb y).onMap q = Q
    grw [Lin.Map.dist_graph, show Q.comp c - Q.comp c' = Q.comp (c - c') by ext1; simp, (rk_comp_le ..).2]

theorem excess_range_sum_comp_le_add_dist_graph {q : K.Map ι Unit} {c : J → K.Map Unit ι} {N B : K.Sub ι} (b : J → K.Map Unit Unit) (j Z) (sub : ∀ l, (c l).range ≤ N) (ker : B ≤ q.ker) :
    exc (∑ l, (c l).comp (b l)).range (B ⊔ (c j).range) ≤ exc N B - rk (Z.map .snd) + dist Z (q.comp (c j)).graph := by
  refine (excess_mono₃ (show _ ≤ N from Lin.Map.image_le_iff.2 fun z _ => Lin.Map.mem_preimage.2 ?_) le_rfl).trans ?_
  · rw [Lin.Map.sum_apply]; exact sum_mem fun l _ => sub l (Lin.Map.mem_image.2 ⟨_, trivial, rfl⟩)
  have b := excess_mono₃ (le_refl (c j).range) ker
  have d := (le_of_abs_le (abs_rk_sub_le ..)).trans (dist_map_le .snd Z (q.comp (c j)).graph)
  rw [show (q.comp (c j)).graph.map .snd = q.image (c j).range by ext; rw [mem_map_snd]; simp, Lin.Map.rk_image] at d
  simp only [exc, sup_comm B, ← sup_assoc, sup_eq_left.2 (sub j)] at b d ⊢; linarith

theorem sum_col (ξ : J → Matrix ι Unit (Bop K)) (b : J → Y.Pt → Bop K) (y) :
    HodgeMetricFramesVote.col (fun k => ∑ l, (fun _ => ξ l k ()) * b l) y = ∑ l, (Bop.toMap (ξ l)).comp (Bop.val (b l y)) := by ext; simp [Bop.toMap_apply]

theorem formulas_term (L : ℝ) (e : 0 < ε) : ∃ κ > 0, ∀ {η δ : ℝ} {J ι : Type} [Fintype J] [Fintype ι] {F F' α β j Ψ E} {q : K.Map ι Unit} {c : J → K.Map Unit ι}
    {Z : J → K.Sub (Unit ⊕ Unit)} (x b : J → Y.Pt → Bop K), 0 < η → 0 < δ → 6 * δ ≤ κ → δ ≤ 1 → F ∈ v.frames → F' ∈ v.frames → Disjoint F.sites F'.sites →
    V.Fits F α → V.Fits F' β → α ≠ 0 → β ≠ 0 → (∀ k, F.width k ≤ κ * η) → (∀ k, F'.width k ≤ κ * η) → Fintype.card ι * (F.unit * α.area * (F'.unit * β.area)) ≤ 1 + δ →
    v.field q.graph → (F.box F' v.pt α β).pow ι ≤ q.ker → (∀ l, v.const (c l).graph) → (∀ l, (c l).range ≤ (F.space ⊓ F'.space).pow ι) → (∀ l, v.field (Z l)) →
    (∀ l, dist (Z l) (q.comp (c l)).graph ≤ δ + δ) → 1 - δ ≤ rk ((Z j).map .snd) → (∀ k, Divisor.deg Ψ k ∈ Set.Icc 0 (L * η)) → (∀ k, η ≤ Divisor.deg E k) →
    (∀ l, b l ∈ Y.forms Ψ) → ∃ p : Y.forms E × Y.forms (Ψ + E), 1 - ε ≤ Y.gauss.rank p.1.1 ∧ Y.gauss.rank ((∑ l, x l * b l) * p.1.1 - x j * p.2.1) ≤
      δ + ∑ l, ((Y.gauss.mean fun y => dist (Bop.val (x l y)).graph (φ.emb y (Z l))) + 4 * δ) := by
  classical
  obtain ⟨κ, pos, votes⟩ := φ.chow.fraction T (fun u => have ⟨g, e⟩ := φ.onto u⁻¹; ⟨g, φ.tendsto g, by simpa [e] using φ.pt_move g⟩) (max L 2) e
  refine ⟨κ, pos, ?_⟩
  intro η δ J ι _ _ F F' α β j Ψ E q c Z x b hη d s₂ s₃ m m' dj f f' ne ne' w w' card hq ker hc sub field near full dΨ dE hb
  choose ξ le small using fun l => exists_bounded (c l) d
  have close (l y) : dist (φ.emb y (Z l)) (((φ.emb y).onMap q).comp (Bop.toMap (ξ l))).graph ≤ 4 * δ :=
    (φ.dist_chart y _ hq (hc l) (field l)).trans (by linarith [near l, small l])
  obtain ⟨c, mc, g, mg, r, z⟩ := votes (a := fun k => ∑ l, (fun _ => ξ l k ()) * b l) (t := fun k _ => ξ j k ()) (Ψ := Ψ) (D := Ψ + E) hη d m m' dj f f' ne ne'
    w w' (le_max_of_le_right (by linarith)) (fun k => ⟨(dΨ k).1, (dΨ k).2.trans (by gcongr; simp)⟩) (by simpa using dE)
    (fun k => sum_mem fun l _ => Y.mul_mem' (Y.const_mem _) (hb l)) (fun _ => Y.const_mem _) (Weight.le_const _ fun y => by
      have g := φ.generic y
      rw [sum_col, show HodgeMetricFramesVote.col (fun k _ => ξ j k ()) y = Bop.toMap (ξ j) by ext; simp [Bop.toMap_apply]]
      refine (excess_range_sum_comp_le_add_dist_graph (c := fun l => Bop.toMap (ξ l)) _ j (φ.emb y (Z j)) (fun l => (le l).trans (sub l)) (φ.box_le_ker m m' hq ker g)).trans ?_
      rw [excess_pow, F.excess_box_eq_mul dj, V.exc_K f, V.exc_K f', ← (φ.emb y).map_map _ (field j), (φ.emb y).rk_eq (v.field.map (field j)), Nat.card_eq_fintype_card]
      linarith [close j y])
  refine ⟨(⟨c, by simpa using mc⟩, ⟨g, mg⟩), r, ?_⟩
  have eq (x : J → Y.Pt → Bop K) : (∑ l, x l * b l) * c - x j * g = ∑ l, x l * (b l * c - if l = j then g else 0) := by simp [mul_sub, Finset.sum_mul, mul_assoc]
  simp only [fun k => eq fun l _ => ξ l k (), sum_col, eq x] at z ⊢
  obtain ⟨γ, hγ⟩ : ∃ γ : J → Y.Pt → Bop K, ∀ l, (b l * c - if l = j then g else 0) = γ l := ⟨_, fun _ => rfl⟩
  simp only [hγ, Frames.List.rank, Finset.sum_apply, Pi.mul_apply] at z ⊢
  refine (Y.gauss.mean.mono_ae (φ.chow.generic.mono fun y gen => (rank_le_of_chart _ (Bop.toMap <| ξ ·) (x · y) (γ · y) (φ.box_le_ker m m' hq ker gen)).trans
    (add_le_add le_rfl (Finset.sum_le_sum fun l _ => (dist_triangle _ (φ.emb y (Z l)) _).trans (add_le_add le_rfl (close l y)))))).trans ?_
  simp only [Weight.map_add, Weight.map_sum, Weight.const, Weight.IsMean.mass_eq, one_mul]; linarith

theorem formulas_exact (L : ℝ) (e : 0 < ε) : ∃ κ > 0, ∀ {η w : ℝ} {J : Type} [Fintype J] {s : J → Op (FieldUltrapower 𝒰 K)} {j Ψ E a} {b : J → _}, 0 < η → w ≤ κ * η →
    v.Formulas 𝒰 w s → (∀ l, s l ∈ opsIn 𝒰 v.field) → IsUnit (s j) → (∀ k, Divisor.deg Ψ k ∈ Set.Icc 0 (L * η)) → (∀ k, η ≤ Divisor.deg E k) →
    (∀ l, b l ∈ exact Y 𝒰 Ψ) → φ.pull (s j) * a = ∑ l, φ.pull (s l) * b l → ∃ c ∈ exact Y 𝒰 E, 1 - ε ≤ ‖c‖ ∧ a * c ∈ exact Y 𝒰 (Ψ + E) := by
  obtain ⟨κ, pos, votes⟩ := φ.formulas_term L e
  refine ⟨κ, pos, fun {η w J _ s j Ψ E a b} hη hw ⟨X, hX, chart⟩ mem unit dΨ dE hb eq => exists_exact fun δ₀ d₀ => ?_⟩
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt (lt_min d₀ (lt_min pos one_pos)) (5 * Fintype.card J + 6)
  have nn : 0 ≤ Fintype.card J * δ := by positivity
  simp only [lt_min_iff] at small
  choose b' hb e using hb
  obtain ⟨x, hx⟩ : ∃ x : J → _, ∀ l, val (φ.pull (s l)) = Rand.mk _ _ (x l) := ⟨_, fun _ => (Rand.mk_out _).symm⟩
  suffices ∀ᶠ i in 𝒰, ∃ p : Y.forms E × Y.forms (Ψ + E), 1 - ε ≤ Y.gauss.rank p.1.1 ∧
      Y.gauss.rank ((∑ l, x l i * (b' l i).1) * p.1.1 - x j i * p.2.1) ≤ δ₀ by
    obtain ⟨p, h⟩ := this.choice
    refine ⟨_, ⟨fun i => ⟨_, _, (p i).1.2⟩, fun i => (p i).1.2, rfl⟩, _, ⟨fun i => ⟨_, _, (p i).2.2⟩, fun i => (p i).2.2, rfl⟩,
      (sub_le_self _ d₀.le).trans (ge_of_tendsto (tendsto_rank ..) (h.mono fun _ h => h.1)), ?_⟩
    rw [← norm_unit_mul _ (φ.dominant.isUnit_pull (mem j) unit), mul_sub, ← mul_assoc, eq]
    simp only [norm_def, map_sub, map_mul, map_sum, hx, ← e, val_of, Rand.of_apply]
    simp only [← map_sub, ← map_mul, ← map_sum, Rand.norm_mk]
    exact le_of_tendsto (tendsto_joint _ _ _) (h.mono fun _ h => by simpa [Frames.List.rank] using h.2)
  choose Z _ field lim using fun l => SubField.uprod_apply.1 (mem l)
  have t₁ (l) := (tendsto_joint 𝒰 _ _ (.dist ..)).eventually_le_const ((Rand.hasGraph_mk.1 (hx l ▸ φ.dominant.hasGraph (field l) (lim l))).le.trans_lt d)
  have t₂ (l) := (ultralimit_eq_iff.1 ((lim l).trans (hX l))).eventually_le_const d
  have t₃ := (tendsto_rk_ultralimit 𝒰 fun i => (Z j i).map .snd).eventually_const_le (u := 1 - δ) (by
    rw [ultralimit_map₂, lim, ← Op.range, Op.range_eq_top.2 (Op.isUnit_iff_bijective.1 unit).2]; simpa)
  filter_upwards [chart δ d, eventually_all.2 t₁, eventually_all.2 t₂, t₃] with i
  rintro ⟨F, m, F', m', α, β, ι, _, dj, f, f', ne, ne', wide, card, q, c, hq, ker, hc⟩ t₁ t₂ t₃
  obtain ⟨p, r, z⟩ := votes (Z := (Z · i)) (x · i) (b' · i |>.1) hη d (by linarith [small.2.1]) (by linarith [small.2.2]) m m' dj f f' ne ne' (wide · |>.1.trans hw)
    (wide · |>.2.trans hw) card hq ker (hc · |>.1) (hc · |>.2.1) (field · i) (fun l => (dist_triangle_right ..).trans (add_le_add (t₂ l) (hc l).2.2)) t₃ dΨ dE (hb · i)
  refine ⟨p, r, z.trans ((add_le_add le_rfl (Finset.sum_le_sum fun l _ => add_le_add (t₁ l) le_rfl)).trans ?_)⟩
  simp; linarith [small.1]

variable {𝒜 : SteinbergForms.Forms (FieldUltrapower 𝒰 K) (Unit × Fin 2) G.m} (h : v.IsForms 𝒰 𝒜)

theorem formulas (L : ℝ) (e : 0 < ε) : ∃ κ > 0, ∀ {η w : ℝ} {J : Type} [Fintype J] {s : J → Op (FieldUltrapower 𝒰 K)}, 0 < η → w ≤ κ * η →
    v.Formulas 𝒰 w s → (∀ l, s l ∈ opsIn 𝒰 v.field) → ∀ j (b : J → _) (Ψ : Width) a, IsUnit (s j) → (∀ k, Ψ k ≤ L * η) → (∀ l, b l ∈ (φ.data h).S Ψ) →
    φ.pull (s j) * a = ∑ l, φ.pull (s l) * b l → ∃ c ∈ (φ.data h).S (both η), 1 - ε ≤ ‖c‖ ∧ a * c ∈ (φ.data h).S (Ψ + both η) := by
  obtain ⟨κ, p, k⟩ := φ.formulas_exact (𝒰 := 𝒰) (2 * L + 1) e
  refine ⟨κ / 2, half_pos p, fun {η w J _ s} hη hw f mem j b Ψ a u le hb eq => ?_⟩
  by_cases! z : ∀ l, b l = 0
  · exact ⟨1, (φ.data h).mono (φ.data h).one_mem, by simp [e.le], by simp [show a = 0 by simpa [z, (φ.dominant.isUnit_pull (mem j) u).mul_right_eq_zero] using eq]⟩
  have nn : ∀ k, 0 ≤ Ψ k := (φ.data h).nonneg (hb _) z.choose_spec
  obtain ⟨d, md, ud, m⟩ := exists_common (s := .univ) (fun l _ => hb l) (E := poles n (both (η / 2))) (by simpa [Divisor.Ample])
  obtain ⟨c, mc, r, m⟩ := k (E := poles n (both (η / 2))) (a := a * d) (half_pos hη) (by linarith) f mem u
    (fun k => by simp [both]; constructor <;> linarith [nn k, le k]) (by simp) (m · (by simp)) (by simp only [← mul_assoc, eq, Finset.sum_mul])
  rw [← map_add, ← map_add, mul_assoc] at m
  exact ⟨d * c, (φ.data h).mul_mem (exact_le md) (exact_le mc), by rwa [norm_unit_mul _ ud], (φ.data h).mono (exact_le m)⟩

theorem fraction (C : ℝ) (e : 0 < ε) : ∃ κ > 0, ∀ η > 0, ∀ L, 𝒜.IsLine L → (φ.data h).width L ≤ both (κ * η) → ∀ t ∈ φ.Hom 1 L, IsUnit t →
    ∀ Ψ ≤ both (C * η), ∀ a, t * a ∈ φ.Hom 1 L * (φ.data h).S Ψ → ∃ c ∈ (φ.data h).S (both η), 1 - ε ≤ ‖c‖ ∧ a * c ∈ (φ.data h).S (Ψ + both η) := by
  obtain ⟨κ, p, wide⟩ := φ.formulas h (2 * C + 1) (half_pos e)
  refine ⟨κ / 2, half_pos p, fun η hη L l w t mt ut Ψ le a m => ?_⟩
  replace le (k) : Ψ k ≤ C * η := le k
  obtain ⟨M, lM, wM, twig⟩ := h.twigs (mul_pos (half_pos p) hη)
  obtain ⟨g, mg, ug⟩ := 𝒜.exists_unit l lM (wM ▸ (w ·.2))
  obtain ⟨t, mt', rfl⟩ := (φ.mem_hom h).1 mt
  obtain ⟨J, _, s, b, ms, mb, eq⟩ : ∃ (J : Type) (_ : Fintype J) (s : J → _) (b : J → _), (∀ l, s l ∈ 𝒜.Hom 1 M) ∧ (∀ l, b l ∈ (φ.data h).S Ψ) ∧
      φ.pull g * (φ.pull t * a) = ∑ l, φ.pull (s l) * b l := by
    refine Submodule.mul_induction_on m (fun s hs b mb => ?_) fun _ _ ⟨J, _, s, b, h⟩ ⟨J', _, s', b', k⟩ =>
      ⟨J ⊕ J', inferInstance, Sum.elim s s', Sum.elim b b', Sum.rec h.1 k.1, Sum.rec h.2.1 k.2.1, by simp [mul_add, h.2.2, k.2.2]⟩
    obtain ⟨s, ms, rfl⟩ := (φ.mem_hom h).1 hs
    exact ⟨Unit, inferInstance, _, _, fun _ => 𝒜.comp_mem mg ms, fun _ => mb, by simp [φ.dominant.pull_mul (h.field mg) (h.field ms), mul_assoc]⟩
  obtain ⟨δ, d, hδ⟩ : ∃ δ > (0 : ℝ), (Fintype.card J + 1) * δ = 1 / 2 := ⟨1 / 2 / (Fintype.card J + 1), by positivity, by field_simp⟩
  have eη := congr($hδ * η); have eε := congr($hδ * ε); have dη := mul_pos d hη
  obtain ⟨κ', p', thin⟩ := φ.formulas h ((C + 1) / δ) (mul_pos d e)
  obtain ⟨u, mu, uu, f, f'⟩ := twig (Option.elim' (g * t) s) (Option.rec (𝒜.comp_mem mg mt') ms) (min (κ / 2 * η) (κ' * (δ * η))) ⟨by positivity, by simp⟩
  replace thin := thin dη inf_le_right f' (Fin.forall_fin_two.2 ⟨one_mem _, mu⟩)
  rw [show (C + 1) / δ * (δ * η) = C * η + η by field_simp] at thin
  have U := φ.dominant.isUnit_pull mu uu
  have (I : Finset J) : ∃ c ∈ (φ.data h).S (both (I.card * (δ * η))), 1 - I.card * (δ * ε) ≤ ‖c‖ ∧
      ∀ l ∈ I, (φ.pull u)⁻¹ * b l * c ∈ (φ.data h).S (Ψ + both (I.card * (δ * η))) := by
    induction I using Finset.cons_induction with
    | empty => exact ⟨1, (φ.data h).mono (φ.data h).one_mem (by simp), by simp⟩
    | cons l I _ ih =>
      obtain ⟨c, mc, r, k⟩ := ih
      have : I.card * (δ * η) ≤ Fintype.card J * (δ * η) := by gcongr; exact I.card_le_univ
      obtain ⟨c', mc', r', k'⟩ := thin 1 ![b l * c, 0] (Ψ + both (I.card * (δ * η))) ((φ.pull u)⁻¹ * b l * c) uu (fun k => by simp [both]; linarith [le k])
        (Fin.forall_fin_two.2 ⟨(φ.data h).mul_mem (mb l) mc, zero_mem _⟩) (by simp [mul_assoc, mul_inv_left U])
      rw [Finset.card_cons, Nat.cast_succ]
      simp only [Finset.forall_mem_cons]
      refine ⟨c * c', (φ.data h).mul_mem mc mc', by linarith [sylvester c c'], ?_, fun l m => ?_⟩ <;> rw [← mul_assoc _ c c']
      exacts [(φ.data h).mono (Φ := Ψ + both ((I.card + 1) * (δ * η))) k', (φ.data h).mul_mem (Θ := Ψ + both ((I.card + 1) * (δ * η))) (k l m) mc']
  obtain ⟨c, mc, r, k⟩ := this .univ
  rw [Finset.card_univ] at mc r k
  have F (l) : Option.elim' (g * t) s l ∈ opsIn 𝒰 v.field := h.field (Option.rec (𝒜.comp_mem mg mt') ms l)
  obtain ⟨c', mc', r', k'⟩ := wide (half_pos hη) (by linarith) f (fun l => mul_mem (F l) mu) none (Option.elim' 0 ((φ.pull u)⁻¹ * b · * c))
    (Ψ + both (Fintype.card J * (δ * η))) ((φ.pull u)⁻¹ * a * c)
    ((ug.mul (isUnit_iff_rank.2 ((φ.dominant.norm_pull (h.field mt')).symm.trans (norm_unit ut)))).mul uu) (fun k => by simp [both]; linarith [le k])
    (Option.rec (zero_mem _) (k · (by simp))) (by
      simp only [φ.dominant.pull_mul (F _) mu]
      simpa [mul_assoc, mul_inv_left U, φ.dominant.pull_mul (h.field mg) (h.field mt'), Finset.sum_mul] using congr($eq * c))
  obtain ⟨c'', mc'', r'', k''⟩ := thin 0 ![0, (φ.pull u)⁻¹ * a * c * c'] (Ψ + both (Fintype.card J * (δ * η)) + both (η / 2)) (a * c * c') isUnit_one (fun k => by simp [both]; linarith [le k]) (Fin.forall_fin_two.2 ⟨zero_mem _, k'⟩)
    (by simp [mul_assoc, mul_inv_left U])
  exact ⟨c * c' * c'', (φ.data h).mul_mem ((φ.data h).mul_mem (Θ := both (η - δ * η)) mc mc') mc'', by linarith [sylvester c c', sylvester (c * c') c''],
    by simp only [← mul_assoc]; exact (φ.data h).mono k''⟩

end Mapped
end SteinbergForms.Cover

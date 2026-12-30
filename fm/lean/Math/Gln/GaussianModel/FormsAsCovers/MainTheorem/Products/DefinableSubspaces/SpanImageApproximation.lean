import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.DefinableSubspaces.CoverAsEndomorphism
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.DefinableSubspaces.UniformStability
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FibreFiltration.StepHypotheses

noncomputable section

namespace FormsAsCovers.Summit.Products.Bridges

open CategoryTheory QuaternionForms Grand Grand.Limit RamanujanBound Filter Topology Products.Lat Products.Lat.Stage Products.Union
open Summit.Model (dim)
open Roofs (Cv)

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {η : ℝ} {E W : Stage F} {g t : Point}

set_option maxHeartbeats 1000000 in
theorem exists_lies {N : W.Sub} (h : W.plain.Formula g N) (pos : 0 < η) : ∃ ν < (1 : ℚ≥0), ∃ B > (0 : ℝ), ∀ (p : Point) (k : ℕ), p.Pos → p + Dir.slow.by (k * p .slow) = g →
    ∀ᶠ n in F.𝒰, ∀ r > 0, B * ((k + 1) * dim (W.M n) (F.deg p n)) ≤ r * X.vol (F.deg 1 n) → ∃ S : Site F.n₀ (W.M n) fun _ : Unit => F.deg (ν • p) n,
      S.E.IsLike (sheaf W n) ∧ S.F.IsFree (2 * r) ∧ S.Lies (N n) (F.deg g n) ∧ 2 * ((N.size g - 5 * η) * W.unit n) ≤ xs ((S.roof ()).1 (F.deg g n)) ⊥ := by
  obtain ⟨K, le⟩ := Finite.exists_le fun i => (g i : ℝ)
  obtain ⟨C, C0, slim⟩ := exists_eventually_isSlim W ((NNRat.cast_pos.2 (h.isDef.has .one)).trans_le (le _))
  have lim : Tendsto (fun θ : ℚ≥0 => (1 - θ) • g) (𝓝 0) (𝓝 g) :=
    tendsto_pi_nhds.2 fun i => ((continuous_const (y := (1 : ℚ≥0)) |>.sub continuous_id).mul_const (g i)).tendsto' _ _ (by simp)
  have zero (c : ℝ) := (continuous_cast.const_mul c).tendsto' 0 0 (by simp)
  obtain ⟨v, q, small⟩ := eventually_iff_le.1 <| (eventually_lt_nhds one_pos).and <| ((zero 2).eventually (slim _ (div_pos pos C0))).and <| ((zero K).eventually h.eventually).and
    (((continuousAt_size h.isTame).tendsto.comp lim).eventually_const_lt (sub_lt_self _ pos))
  obtain ⟨m, l⟩ := exists_nat_one_div_lt q
  obtain ⟨θ, θ0, inv, l⟩ : ∃ θ : ℚ≥0, 0 < θ ∧ (m + 1 : ℝ) * θ = 1 ∧ θ ≤ v := ⟨1 / (m + 1), by positivity, by push_cast; field_simp, l.le⟩
  obtain ⟨θ1, slim, formula, size⟩ := small θ l
  obtain ⟨ν, ν0, sum⟩ := exists_pos_add_of_lt θ1
  rw [Function.comp_apply, ← sum, add_tsub_cancel_left] at size
  have eq : (ν : ℝ) = 1 - θ := eq_sub_of_add_eq' (mod_cast sum)
  obtain ⟨A, A0, vol⟩ := exists_vol_le F (g := 1) (e := θ • g) fun i z => ((mul_pos θ0 (h.isDef.has i)).ne' z).elim
  refine ⟨ν, sum ▸ lt_add_of_pos_left ν θ0, 2 * A * C / η, by positivity, fun p k p0 up => ?_⟩
  have scale (q : ℚ≥0) : q • p + Dir.slow.by (k * (q • p) .slow) = q • g := funext fun i => by rw [← up]; cases i <;> simp; ring
  have low : W.plain.Formula (ν • p) N := formula _ (fun i n => by
    rw [Pi.smul_apply, show p i = g i by simp [← up, n], smul_eq_mul, NNRat.cast_mul, eq]; nlinarith [le i, cast_nonneg θ]) (mul_pos ν0 (p0 _))
  rw [← scale, low.size_slow] at size
  filter_upwards [slim p k p0 (up.symm ▸ le), ((Sub.tendsto_size (ν • p) N).const_mul _).eventually_const_lt size,
    ((tendsto_dim W p0 (F.near_deg _)).const_mul (k + 1 : ℝ)).eventually_lt ((tendsto_dim W h.isDef.has (F.near_deg _)).add_const η)
      (by rw [size_top_le _ k rfl, up]; exact lt_add_of_pos_right _ pos)] with n slim one two r r0 rank
  have unit := W.pos n
  have c := cv_frame_deg F p n
  have θ3 : (0 : ℝ) < θ := mod_cast θ0
  have below : Cv (2 • F.deg p n - F.deg (ν • p) n) := (c.smul (1 + θ)).is (by rw [deg_smul, eq]; module)
  replace vol := (vol n).trans (mul_le_mul_of_nonneg_left (scale θ ▸ vol_slow F (θ • p) k n) A0.le)
  have big := pos_of_mul_pos_right (pos_of_mul_pos_right ((vol_pos F n).trans_le vol) A0.le) k.cast_add_one_pos.le
  obtain ⟨δ, δ0, amp⟩ := (isAmpleDegree_deg F p0 n).mono θ3 .zero (add_zero _)
  rw [term_eq, ← mul_div_assoc, lt_div_iff₀ unit, ← div_lt_iff₀' k.cast_add_one_pos, Pi.bot_apply, GradedSubmodules.bot_apply] at one
  have err : xs ((N n).1 (F.deg (ν • p) n)) ⊥ * (2 * dim (W.M n) (F.deg p n) / (r * X.vol (F.deg (θ • p) n))) ≤ η * W.unit n / (k + 1) := by
    refine (mul_le_mul ((relLength_mono₂ le_top le_rfl).trans (slim.size (cv_frame_deg ..) below)) (show _ ≤ η / C from ?_)
      (div_nonneg (mul_nonneg two_pos.le Model.dim_nonneg) (by positivity)) (by positivity)).trans_eq (by field_simp)
    grw [vol] at rank; field_simp at rank ⊢; linarith only [rank]
  obtain ⟨S, like, free, lies, large⟩ := exists_site F.n₀ F.big (sheaf W n) (N n) (a := F.deg p n) (ω := η * W.unit n / (k + 1)) (x := (N.size g - 4 * η) * W.unit n / (k + 1))
    (cv_frame_deg F (ν • p) n) (cv_frame_deg F (θ • p) n) big r0 (by positivity) δ0
    (.anti (M := W.M n) (v := (2 * θ : ℝ) • F.deg p n) (.mono (fun s m u => (Transport.Seeds.le_reach (slim.loss ⟨cv_frame_deg .., below⟩ ⟨c.smul _, Cv.zero.is⟩ m u rfl)).1)
      (le_of_eq (by field_simp))) (Rk_finite ⊤ ⊥) (amp.is (by rw [deg_smul]; module))) (by rw [deg_smul, deg_smul, eq]; module)
    (show _ < xs ((N n).1 _) ⊥ * (1 - 2 * dim (W.M n) _ / _) - _ by linear_combination one + err)
  have step (q : Point) := convex_smul_deg_sub_deg F (K := 1) (g := Dir.slow.by (q .slow)) (e := q) (fun i => by cases i <;> simp) n
  refine ⟨S, like, free, lies.along (F.slowAxis.greatest ((θ • p) .slow) n) (cv_frame_deg ..) (k * (m + 1)) ?_ (cv_frame_deg ..) ((step (θ • p)).is (by rw [deg_smul, deg_smul, eq]; module)), ?_⟩
  · simp only [← up, F.deg_add, F.deg_by, Pi.smul_apply, smul_eq_mul]; push_cast; linear_combination (norm := module) ((k * p .slow : ℝ) * inv) • F.dir .slow n
  have := Site.corank_le (S := S) (F.slowAxis.greatest (p .slow) n) (cv_frame_deg ..) k (a := F.deg p n) (b := F.deg g n)
    (by simp only [← up, F.deg_add, F.deg_by]; push_cast; module) (step p).is
  rw [show dim S.E.M _ = dim (W.M n) _ from like.size c, show dim S.E.M _ = dim (W.M n) _ from like.size (F.convex_deg g n)] at this
  rw [← mul_div_assoc, div_le_iff₀ k.cast_add_one_pos] at large
  rw [← mul_div_assoc, div_add' _ _ _ unit.ne', div_lt_div_iff_of_pos_right unit] at two
  exact (by linarith only [this, large, two] : 2 * ((N.size g - 5 * η) * W.unit n) ≤ xs ((S.roof ()).1 (F.deg g n)) ⊥)

set_option maxHeartbeats 1000000 in
theorem exists_image (full : F.IsFull) {m m'} {N : ((E.pow m').pow m).Sub} (h : (Stage.plain _).Formula g N) (pos : 0 < η) :
    ∃ (D : Stage F) (c : Lat.Copy E D) (e : Point) (π : ((D.pow m').pow m).Endo e), e .slow = 0 ∧ (∀ i, e i < g i) ∧ N.size g - 5 * η ≤ (π.push ⊤).size g ∧
      ∀ {A A'}, N ≤ A → ((c.pow m').pow m).Holds g A A' → Sits g (.principal (π.push ⊤)) (.principal (((c.corner.pow m').pow m).push A')) := by
  obtain ⟨ν, ν1, B, B0, site⟩ := exists_lies h pos
  obtain ⟨K, le⟩ := Finite.exists_le fun i => (g i : ℝ)
  have g0 : g.Pos := h.isDef.has
  obtain ⟨C, C0, slim⟩ := exists_eventually_isSlim E ((NNRat.cast_pos.2 (g0 .one)).trans_le (le _))
  let p (k : ℕ) : Point := Function.update g .slow (g .slow / (k + 1))
  obtain ⟨f, top, fits⟩ := F.exists_diagonal (p := fun k n => ∃ L : Cover (Fin (m.q n)) (Fin (m'.q n)) F.n₀ (E.M n) (F.deg (ν • p k) n),
      L.Fits (B * C * E.unit n / X.vol (F.deg 1 n)) (N n) (F.deg g n) ((N.size g - 5 * η) * ((E.pow m').pow m).unit n)) fun k => by
    have p0 : (p k).Pos := fun i => by have := g0 i; cases i <;> simp [p] <;> positivity
    have up : p k + Dir.slow.by (k * p k .slow) = g := funext fun i => by cases i <;> simp [p]; field_simp; ring
    filter_upwards [site _ k p0 up, (slim 1 one_pos).self_of_nhds _ k p0 (up.symm ▸ le), (tendsto_dim ((E.pow m').pow m) g0 (F.near_deg g)).eventually_const_lt
      ((sub_lt_self (N.size g) (show 0 < 5 * η by positivity)).trans_le (Sub.size_mono g le_top))] with n site slim l
    have unit := E.pos n
    have vol := vol_pos F n
    rw [lt_div_iff₀ (((E.pow m').pow m).pos n)] at l
    refine exists_fits (sheaf E n) (cv_frame_deg ..) (by positivity) l.le fun z => site _ (mul_pos z (by positivity)) ?_
    rw [show dim (((E.pow m').pow m).M n) _ = _ from (dim_power _ _).trans (congrArg _ (dim_power _ _))]
    grw [slim.size (cv_frame_deg F (p k) n) (cv_frame_deg F (p k) n).is]; exact le_of_eq (by field_simp)
  have _ n a : Nonempty (Cover (Fin (m.q n)) (Fin (m'.q n)) F.n₀ (E.M n) a) := ⟨.none (sheaf E n)⟩
  obtain ⟨L, fits⟩ := Filter.skolem.1 fits
  let D : Stage F := ⟨_, _, _, fun n => mul_pos (L n).pos (E.pos n), isTame full (L · |>.pos) (L · |>.isSheaf) (fits.mono fun _ h => h.light)⟩
  let c : Lat.Copy E D := .ofLevels (L · |>.copy) (fun n => (mul_div_cancel_right₀ _ (E.pos n).ne').symm) (L · |>.keeps)
  refine ⟨D, c, ν • Function.update g .slow 0, ⟨_, near_of_tendsto (x := fun n => ν • p (f n)) fun i => ?_, (L · |>.π)⟩, by simp, fun i => ?_,
    ge_of_tendsto (Sub.tendsto_size ..) (fits.mono fun n h => (le_div_iff₀ (Stage.pos ..)).2 (h.large.trans' (le_of_eq (by dsimp only [D]; ring)))),
    fun {A A'} l k => excess_principal_le_of_eventually ((fits.and k.first).mono fun n ⟨h, k⟩ => (relLength_eq_zero_of_le fun y i => ?_).trans_le (zero_mul _).ge)⟩
  · cases i <;> try exact tendsto_const_nhds
    simpa [p, div_eq_mul_inv] using ((tendsto_one_div_add_atTop_nhds_zero_nat.comp top).const_mul (g .slow : ℝ)).const_mul (ν : ℝ)
  · by_cases e : i = .slow <;> simp [e, g0 _, ν1]
  · have key {W W' : Stage F} {c : Lat.Copy W W'} {V V' y} (k : (c.level n).Holds (F.deg g n) V V')
        (h : ∀ {p : Module.End _ ((W.M n).obj (F.deg g n))}, (∀ v ∈ V, p v = v) → c.lim n _ _ p y = y) : y ∈ V'.map (c.lim n _ _ .id) := let ⟨p, q⟩ := exists_projection k.fg
      ⟨y, k.lower (u := p) k.1 (fun _ ⟨v, e⟩ => e ▸ q.map_mem v) ⟨y, h q.map_id⟩, h fun _ _ => rfl⟩
    exact (((c.isCorner.pow m').pow m).push k.1 A').ge (key k fun e => h.lies (fun v m => e v (l n _ m)) y i)

theorem exists_uniform {𝒟 : Family W} {I} (h : 𝒟.Def g I) (fine : 𝒟.IsFine) (z : t .slow = 0) (a : t .round = 0) (b : t .rest = 0) (pos : 0 < η) :
    ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ {W' : Stage F} {c : Lat.Copy W W'} {π 𝒟' I'} (m : c.Maps π 𝒟 𝒟') (A), c.Tracks g I I' → exc g (π.map I') A ≤ δ →
      exc (g + t) (𝒟'.span t (m.transfer.map g I)) (A ⊔ 𝒟'.bot) ≤ η := by
  classical
  obtain ⟨s, l⟩ := exists_finsetSup (g + t) (fun φ => (W.monomial (e := t) φ).endo.map I) (half_pos pos)
  let κ := ↥(insert none s)
  have : Nonempty κ := ⟨none, by simp⟩
  refine (((continuous_const_mul (Fintype.card κ : ℝ)).tendsto' 0 0 (mul_zero _)).eventually_le_const (half_pos pos)).mono fun δ small W' c π 𝒟' I' m A k near => ?_
  have one := m.gap_corner (h.span fine z) (.iSup fun φ : κ => k.map (c.takes_monomial φ.1))
  rw [gap, gap, excess_eq_zero_of_le (J := 𝒟.span t I) (sup_le_sup_right (iSup_le fun _ => map_le_span ..) _)] at one
  have two : exc (g + t) (𝒟.span t I) ((⨆ φ : κ, (W.monomial φ.1).endo.map I) ⊔ 𝒟.bot) ≤ η / 2 := (excess_sup_sup_le₂ ..).trans <| by
    rw [excess_self₂, add_zero]
    exact ((gap_eq_zero.1 ((fine.plain h).gap_monomial a b)).1.excess_le_excess₂ (.of_le (Finset.sup_le fun φ i => le_iSup_of_le ⟨φ, Finset.mem_insert_of_mem i⟩ le_rfl))).trans l
  have three : exc (g + t) (π.map (⨆ φ : κ, (W'.monomial φ.1).endo.map I') ⊔ 𝒟'.bot) (A ⊔ 𝒟'.bot) ≤ η / 2 := (excess_sup_sup_le₂ ..).trans <| by
    rw [excess_self₂, add_zero, π.gc.l_iSup, ← Finset.sup_univ_eq_iSup]
    refine (excess_finsetSup_le_sum₂ ..).trans ((Finset.sum_le_card_nsmul _ _ δ fun φ _ => ?_).trans (by rwa [nsmul_eq_mul]))
    rw [Scalar.map_comm]; exact (excess_mono₂ le_rfl (Scalar.map_le _ A) _).trans ((Scalar.excess_scalar_map_le ..).trans near)
  refine ((gap_eq_zero.1 (m.transfer.span z a b h)).2.excess_le_excess₂ (.of_le le_rfl)).trans ((excess_triangle₃ _ (m.map _ _) _ _).trans ((add_le_add le_rfl three).trans ?_))
  linarith [excess_nonneg₃ (g + t) (π.map (⨆ φ : κ, (W'.monomial φ.1).endo.map I') ⊔ 𝒟'.bot) (m.map (g + t) (𝒟.span t I))]

set_option maxHeartbeats 1000000 in
theorem _root_.FormsAsCovers.Summit.Products.Lat.hasCovers (full : F.IsFull) (K : Rounding F.first) (K' : Rounding F.second) : HasCovers K K' := fun E g I h s η pos => by
  have fine := K.isFine_both K' E
  obtain ⟨δ, δ0, spans⟩ := (s.eventually_all.2 fun t _ => eventually_all.2 fun z => eventually_all.2 fun a => eventually_all.2 fun b =>
    exists_uniform (t := t) h fine z a b pos).exists_gt
  obtain ⟨N, f, mem, l⟩ := ((fine.plain h).frequently.and_eventually ((eventually_mem I).and (eventually_excess_lt₂ g I (show 0 < δ / 6 by positivity)))).exists
  obtain ⟨D, c, e, π, z, low, size, sits⟩ := exists_image full f (show 0 < δ / 6 by positivity)
  have m := c.maps_both K K'
  obtain ⟨I', -, k⟩ := m.exists_tracks h
  obtain ⟨A, -, A', i, le, -, holds⟩ := Copy.Tracks.iff.1 k N mem ⊥ I'.bot_mem
  replace sits := (sits le holds).mono le_rfl (Order.Ideal.principal_le_iff.2 (mem_image (Endo.gc_push _).monotone_l i))
  refine ⟨D, c, e, π, z, low, fun t i x y w => (add_le_add (le_trans (b := 0) ?_ le_rfl) (spans t i x y w m _ k ?_)).trans (zero_add η).le⟩
  · have p : Point.Pos (g - e) := fun i => tsub_pos_of_lt (low i)
    have gen := (Generates.map ⟨.top p, sits_top p⟩ π z).2 t
    rw [show g - e + e = g from funext fun i => tsub_add_cancel_of_le (low i).le, ← Order.Ideal.principal_top, Endo.map_principal] at gen
    exact (gen.trans (((sits.mono le_rfl le_sup_left).trans (gap_eq_zero.1 (m.gap_map h k)).2).span t)).sup (.of_le le_rfl)
  · have := size_sub g (((c.corner.pow _).pow _).map I') (.principal (π.push ⊤))
    rw [k.size m.corner, show exc g _ (Endo.map _ I') = 0 from sits.eq, Sub.size_principal] at this
    rw [excess_eq_size_sub_size_of_le (Order.Ideal.principal_le_iff.2 mem), Sub.size_principal] at l
    linarith only [this, l, size]

end FormsAsCovers.Summit.Products.Bridges

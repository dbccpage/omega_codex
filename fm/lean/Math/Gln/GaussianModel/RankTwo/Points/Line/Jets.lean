import Gln.GaussianModel.RankTwo.Points.Line.RegularDirections
import Gln.GaussianModel.RankTwo.Points.Line.JetDivision
import Gln.GaussianModel.RankTwo.Points.Line.JetConditions

noncomputable section
namespace RankTwoForms.Points.Line
open GaussianFoundations Maass Lattices Planes Filter Topology Real Finset
open GaussianFoundations.Motives (Qbar)
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {Q : Width τ} [Q.Linear] (F : Frame W Q) {α κ : Type} [Finite κ] {e θ δ γ v : ℝ}
  {S : Finset α} {c : α → Qbar} {ε : α → ℝ} {A : Qbar → L.Sub Unit} {K Z : L.Sub κ}

theorem excess_image_eq₂ {L : Lin} [Ranked L] (f : L.Map κ κ) (K Z : L.Sub κ) : exc (f.image K) Z = exc K (f.preimage Z) := by
  have := f.rk_exact (K ⊓ f.preimage Z)
  rw [f.image_inf_preimage, inf_assoc, inf_eq_right.2 (f.preimage_mono bot_le)] at this
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; linarith [f.rk_exact K]

theorem rk_graph_inf {L : Lin} [Ranked L] (f : L.Map κ κ) (K Z : L.Sub κ) : rk (f.graph ⊓ K.prod Z) = rk (K ⊓ f.preimage Z) := by
  rw [← rk_map_fst_add, Lin.Sub.comap_inf, f.graph_functional, bot_inf_eq, rk_bot, add_zero]
  congr 1; ext; simp [Lin.Sub.mem_map_fst, -Lin.Sub.mem_map]

theorem eventually_exc_condition_le (σ : 0 < Q.scale) (K : L.Sub κ) (z) {Y} (y : On F.sitesᶜ Y) (o : 0 ≤ e) (p : 0 < θ) (g : 0 < γ) : ∀ᶠ ζ : ℕ in atTop, ∀ X, On F.sitesᶜ X →
    exc K (condition F.toActs κ z e Y) ≤ exc K (condition F.toActs κ ζ e X) + e * distAt (θ • meet W z ζ) Y X + γ := by
  obtain ⟨t, q, l⟩ := exists_between (show 0 < min (γ / 2) (θ / Q.scale) by positivity)
  rw [lt_min_iff, lt_div_iff₀ σ] at l
  filter_upwards [eventually_finite W z (mul_pos q σ), eventually_exc_le_exc_red W z (mul_pos q σ) (F.jet κ z e).graph (K.prod (Y.pow κ)) (half_pos g)] with ζ ⟨pos, _⟩ h X x
  have pow := powers_meet (W := W) (t := t * Q.scale) (z := z) ζ
  have kills := F.kills pos ((Powers.one.neg (R := W.Integral _) (Q.short_len t)).mul_left (vanishes_meet ζ (Q.ratio_N (Q.ratio_len q.le))))
  simp only [← mul_pow, neg_one_mul, neg_sub] at kills
  grw [← distAt_smul_mono Y X (meet_nonneg W) (mul_pos q σ) l.2.le]
  generalize (t * Q.scale) • meet W z ζ = V at *
  have le : red V (condition F.toActs κ ζ (e + t) X) ≤ condition (F.mod V) κ z e (red V X) := fun f m => by
    rw [mem_condition, ← Acts.jet_jet _ (.nat ζ) pow o q.le kills]
    exact Acts.jet_mem _ (pow.sub (.nat _)) _ (F.stable_mod (On.redOn x)) ((mem_condition _).1 (red_condition F (.nat ζ) m))
  have a := (excess_mono₃ le_rfl le).trans ((red V).excess_spec_le K _)
  grw [excess_triangle₄ K (condition F.toActs κ ζ e X), excess_condition_add_le F x o q.le] at a
  have b : exc (condition (F.mod V) κ z e (red V X)) (condition (F.mod V) κ z e (red V Y)) ≤ e * distAt V Y X := by
    grw [condition_eq _ pow, condition_eq _ pow, Lin.Map.excess_preimage_le₄, excess_mod_polys_le F x y o, excess_le_dist₂, distAt_eq pos, dist_comm]
  have k : exc K (condition F.toActs κ z e Y) ≤ exc (red V K) (condition (F.mod V) κ z e (red V Y)) + γ / 2 := by
    rw [show red V (F.jet κ z e).graph = ((F.mod V).jet κ z e).graph from F.red_oper (.jet pow _)] at h
    simp only [excess_eq_rank_sub_rank_inf₂, Lax.map_prod, Lax.map_pow, rk_graph_inf, Lin.Map.rk_graph, condition, Spec.rk_eq] at h ⊢; linarith
  linarith [excess_triangle₄ (red V K) (condition (F.mod V) κ z e (red V X)) (condition (F.mod V) κ z e (red V Y))]

theorem ht_graph {f : L.Map κ κ} {D} (m : f.Mor 0 fun _ => D) (p : 0 ≤ D) (k : Bdl K) (z : Bdl Z) : let Γ := f.graph ⊓ K.comap .fst; let Z' : L.Sub (κ ⊕ κ) := Z.comap .snd
    exc Γ Z' = exc (f.image K) Z ∧ ht Γ + ht Z' - ht (Γ ⊓ Z') - ht (Γ ⊔ Z') ≤ ht K + ht Z - ht (f.image K ⊔ Z) + ddeg D * exc Γ Z' := by
  intro Γ Z'
  have b : Bdl Γ := Bdl.inf m.bundle_graph₃ (Bdl.comap k)
  have b' : Bdl (Γ ⊓ Z') := Bdl.inf b (Bdl.comap z)
  constructor
  · rw [excess_eq_rank_sub_rank_inf₂, show Γ ⊓ Z' = f.graph ⊓ K.prod Z from inf_assoc .., show Γ = f.graph ⊓ K.prod ⊤ by simp [Γ, Lin.Sub.prod], rk_graph_inf, rk_graph_inf, excess_image_eq₂]
    simp [excess_eq_rank_sub_rank_inf₂]
  have a := (m.restrict b inf_le_left).deg_eq
  have a' := (m.restrict b' (inf_le_left.trans inf_le_left)).deg_eq
  have v := vol_sub_le_of_le (D := Sum.elim 0 fun _ => D) (V := D) (by simp [p]) (inf_le_left (a := Γ) (b := Z'))
  have s := ht_map_le .snd (Bdl.sup b (show Bdl Z' from Bdl.comap z))
  rw [Lin.Sub.map_sup, show Γ.map .snd = f.image K from congrArg _ (inf_comm ..), show Z'.map .snd = Z by ext; simp [Z', Lin.Sub.mem_map_snd, -Lin.Sub.mem_map]] at s
  rw [show Γ.map .fst = K by ext; simp [Γ, Lin.Sub.mem_map_fst, -Lin.Sub.mem_map]] at a
  rw [deg_zero, deg] at a a'; rw [excess_eq_rank_sub_rank_inf₂]
  linarith [ht_comap_le (.snd : Mat (κ ⊕ κ) κ) z, ht_nonneg (Bdl.map (f := .fst) b')]

theorem exc_red_graph_le {V : L.Div} [Fact (W.infty ⊓ V = 0)] {U U' d z t} {ζ : ℕ} {X Y} {f : L.Map κ κ} (u : Planes.IsPoly (W.Integral V) U) (u' : Planes.IsPoly (W.Integral V) U')
    (pow : Powers (W.Integral V) z) (kills : (F.mod V).Kills d) (dvd : ∀ i, .X ^ Q.len e i ∣ U i * (Q.root z t i).taylor (ζ : Qbar) - .C (d i) * U' i)
    (x : On F.sitesᶜ X) (y : On F.sitesᶜ Y) (hv : 0 ≤ v) (p : 0 ≤ e) (q : 0 ≤ t) (le : K ≤ F.polys κ v) (le' : K ≤ condition F.toActs κ z t Y)
    (eq : (F.oper κ κ (divided U ζ (Q.len e))).comp (F.cut κ v) = f) (K' : L.Sub κ) :
    exc (red V (f.graph ⊓ K'.comap .fst)) (red V ((X.pow κ).comap .snd)) ≤ dist K' K + e * exc (red V Y) (red V X) := by
  have sub : red V (f.graph ⊓ K.comap .fst) ≤ ((F.mod V).polys κ e ⊓ (red V Y).pow κ).comap .snd := by
    refine (Reduction.inf_comap_le _).trans (Lin.Sub.rel_le_iff.2 fun a b h => ?_)
    rw [Lin.Sub.rel_inf, Lin.Sub.rel_comap_fst, ((F.reduces_oper (κ := κ) (κ' := κ) (isOper_divided (n := Q.len e) u (.nat ζ))).comp (F.reduces_jet (ε := v) .zero)).rel_iff
      (R := f.graph) fun _ _ => by rw [f.rel_graph, ← eq, Lin.Map.comp_apply]] at h
    obtain ⟨rfl, h⟩ := h
    have m := (red V).mono le h
    rw [F.red_polys hv, Acts.mem_polys, Acts.cut] at m
    rw [Lin.Sub.rel_comap_snd, m, Lin.Sub.mem_inf]
    exact ⟨divided_mem_polys _ u (.nat _), divided_mem _ u (.nat _) pow q kills u' dvd (F.stable_mod (On.redOn y)) (red_condition F pow ((red V).mono le' h))⟩
  refine (excess_triangle₄ _ (red V (f.graph ⊓ K.comap .fst)) _).trans (add_le_add ?_ ?_)
  · exact ((red V).excess_spec_le ..).trans ((excess_inf_inf ..).trans (by rw [excess_self₃, zero_add]; exact (excess_comap_le₄ ..).trans (excess_le_dist₂ ..)))
  · rw [red_comap_of_le fun y _ => ⟨Sum.elim y y, trivial, by simp⟩, Lax.map_pow]
    exact (excess_mono₃ sub le_rfl).trans ((excess_comap_le₄ ..).trans ((excess_mono₃ le_rfl inf_le_right).trans (excess_mod_polys_le F y x p)))

theorem exists_divided (σ : 0 < Q.scale) (oA : ∀ z, On F.sitesᶜ (A z)) (inj : Set.InjOn c S) (p : 0 < e) (hv : 0 ≤ v)
    (reg : ∀ j ∈ S, e ≤ ε j ∧ Regular W A (ε j * Q.scale) δ (c j)) (le : K ≤ F.polys κ v ⊓ conditions F.toActs κ A S c ε) (g : 0 < γ) :
    ∀ᶠ ζ : ℕ in atTop, ∃ I, Bdl I ∧ I ≤ F.polys κ e ∧ ∀ X, On F.sitesᶜ X → |exc I (X.pow κ) - exc K (condition F.toActs κ ζ e X)| ≤ γ ∧ (Bdl X →
      ((∑ j ∈ S, ε j - v) * exc I (X.pow κ) - 2 * (∑ j ∈ S, ε j) * (e * (δ + exc (A ζ) X)) - γ) * (Q.scale * log ζ) ≤ ht (X.pow κ) - ht (I ⊔ X.pow κ)) := by
  classical
  have pos j (m : j ∈ S) : 0 < ε j := p.trans_le (reg j m).1
  have depth j (m : j ∈ S) : 0 < (ε j + e) * Q.scale := mul_pos (add_pos (pos j m) p) σ
  have mass : 0 ≤ ∑ j ∈ S, ε j := sum_nonneg fun j m => (pos j m).le
  obtain ⟨η, q, small⟩ := exists_pos_mul_lt g (2 * ∑ j ∈ S, ε j + 2)
  obtain ⟨K', k, near⟩ := Degrees.dense.exists_dist_lt K q
  rw [dist_comm] at near
  choose! C inv using fun j m => exists_inverse W Q (c j) (pos j m).le (depth j m) p.le
  filter_upwards [S.eventually_all.2 inv, S.eventually_all.2 fun j m => (eventually_finite W (c j) (depth j m)).and (reg j m).2,
    sum_exc_mul_log_le_ht (ι := κ ⊕ κ) W inj (fun j m => (depth j m).le) (mul_pos q σ),
    eventually_le_log (ht K' + (|∑ j ∈ S, C j| + v * Q.scale * log 2) * Nat.card κ) (mul_pos q σ)] with ζ inv fin sum big
  choose! U d whole unit kills dvd using inv
  have u := Whole.prod whole
  obtain ⟨f, hf⟩ : ∃ f, (F.oper κ κ (divided (fun i => ∏ j ∈ S, U j i) ζ (Q.len e))).comp (F.cut κ v) = f := ⟨_, rfl⟩
  set D := (#S * e + v) * Q.scale * log ζ + (|∑ j ∈ S, C j| + v * Q.scale * log 2)
  have mor : f.Mor 0 fun _ => D • W.infty := (hf ▸ mor_divided (κ := κ) F u ζ (Q.len e) hv).mono (fun _ => le_rfl) fun _ =>
    smul_le_smul_of_nonneg_right (by simp only [sum_add_distrib, sum_const, nsmul_eq_mul, D]; linarith [le_abs_self (∑ j ∈ S, C j)]) W.infty_nonneg
  refine ⟨f.image K', mor.bundle_image k, Lin.Map.image_le_iff.2 fun _ _ => ?_, fun X x => ⟨?_, fun b => ?_⟩⟩
  · rw [Lin.Map.mem_preimage, ← hf, Lin.Map.comp_apply]; exact divided_mem_polys _ u.adm (.adm _)
  · have : exc K (condition F.toActs κ ζ e X) = exc K (f.preimage (X.pow κ)) := by
      rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; refine congrArg (fun Z : L.Sub κ => rk K - rk Z) (Lin.Sub.ext fun y => ?_)
      rw [Lin.Sub.mem_inf, Lin.Sub.mem_inf]; refine and_congr_right fun m => ?_
      refine (divided_mem_iff _ u.adm (.adm _) (.prod (fun j m => (whole j m).adm) unit) (F.stable x)).symm.trans (.trans ?_ Lin.Map.mem_preimage.symm)
      rw [← hf, Lin.Map.comp_apply, F.mem_polys.1 (le m).1]
    rw [this, excess_image_eq₂, abs_sub_le_iff]
    constructor <;> linarith only [near, small, q, mul_nonneg mass q.le, excess_triangle₄ K K' (f.preimage (X.pow κ)), excess_triangle₄ K' K (f.preimage (X.pow κ)), dist_eq_excess_add_excess K' K, exc_nonneg K K', exc_nonneg K' K]
  obtain ⟨eq, bound⟩ := ht_graph mor (smul_nonneg (by positivity) W.infty_nonneg) k (Bdl.pow b)
  have sum := (sum _ _ (Bdl.inf mor.bundle_graph₃ (Bdl.comap k)) (Bdl.comap (Bdl.pow b))).trans bound
  set E := exc (f.image K') (X.pow κ)
  have each j (m : j ∈ S) : (ε j + e) * Q.scale * E - 2 * ε j * Q.scale * (η + e * (δ + exc (A ζ) X)) ≤ (ε j + e) * Q.scale *
      (E - exc (red (((ε j + e) * Q.scale) • meet W (c j) ζ) (f.graph ⊓ K'.comap .fst)) (red _ ((X.pow κ).comap .snd))) := by
    obtain ⟨⟨o, _⟩, r⟩ := fin j m
    have r := (distAt_smul_mono _ _ (meet_nonneg W) (depth j m) (by linarith only [mul_le_mul_of_nonneg_right (reg j m).1 σ.le])).trans r
    rw [mul_sub]
    refine sub_le_sub_left (mul_le_mul (mul_le_mul_of_nonneg_right (by linarith only [(reg j m).1]) σ.le) ?_ (exc_nonneg ..) (by have := pos j m; positivity)) _
    refine (exc_red_graph_le F (f := f) u.integral (Whole.prod (S := S.erase j) fun j m => whole j (mem_of_mem_erase m)).integral (powers_meet ζ) (F.kills o (kills j m))
      (fun i => ?_) x (oA _) hv p.le (pos j m).le (le.trans inf_le_left) (le.trans (inf_le_right.trans (inf_le m))) hf K').trans ?_
    · rw [← mul_prod_erase S _ m, mul_right_comm, ← sub_mul]; exact (dvd j m i).mul_right _
    · rw [distAt_eq o] at r
      exact add_le_add near.le (mul_le_mul_of_nonneg_left ((excess_triangle₄ ..).trans (add_le_add ((excess_le_dist₂ ..).trans r) (Spec.excess_spec_le ..))) p.le)
  rw [eq, map_smul, W.degree_infty] at sum
  grw [← sum_le_sum each] at sum
  simp only [sum_sub_distrib, ← sum_mul, ← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, smul_eq_mul, D] at sum
  grw [← show E ≤ Nat.card κ from (excess_le_rk₂ ..).trans (rk_le_card _)] at big
  linarith only [sum, big, mul_le_mul_of_nonneg_right small.le (mul_nonneg σ.le (log_natCast_nonneg ζ))]

theorem excess_generic_le (σ : 0 < Q.scale) (oA : ∀ z, On F.sitesᶜ (A z)) (inj : Set.InjOn c S) (p : 0 < e) (hv : 0 ≤ v)
    (reg : ∀ j ∈ S, e ≤ ε j ∧ Regular W A (ε j * Q.scale) δ (c j)) (le : K ≤ F.polys κ v ⊓ conditions F.toActs κ A S c ε) {x : ℝ} (hx : 0 < x) (g : 0 < γ) :
    ∀ᶠ ζ : ℕ in atTop, ∀ X, On F.sitesᶜ X → Bdl X → SlopesLe 0 X ⊤ ((∑ j ∈ S, ε j - v - x) * (Q.scale * log ζ)) →
      exc K (condition F.toActs κ ζ e X) ≤ 2 * (∑ j ∈ S, ε j) / x * (e * (δ + exc (A ζ) X)) + γ := by
  obtain ⟨η, q, small⟩ := exists_pos_mul_lt (mul_pos g hx) (x + 1)
  filter_upwards [exists_divided F σ oA inj p hv reg le q, tendsto_log.eventually_gt_atTop 0] with ζ ⟨I, i, _, h⟩ l X o b s
  obtain ⟨a, h⟩ := h X o
  have s := (alike_pow κ (⟨b, Bdl.top, le_top⟩ : IsSubbundlePair X ⊤)).le s
  have s := (h b).trans (slopesLe_zero.1 s (I ⊔ X.pow κ) (by in_class) le_sup_right fun _ _ => by simp)
  rw [mul_right_comm _ (Q.scale * _), mul_le_mul_iff_left₀ (by positivity), ← exc] at s
  rw [div_mul_eq_mul_div, ← sub_le_iff_le_add, le_div_iff₀ hx]
  nlinarith [(abs_le.1 a).1]

end RankTwoForms.Points.Line

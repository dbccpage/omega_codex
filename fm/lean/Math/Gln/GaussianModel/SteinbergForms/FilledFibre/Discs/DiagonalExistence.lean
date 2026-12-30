import Gln.GaussianModel.SteinbergForms.FilledFibre.Discs.FrameProduct
import Gln.GaussianModel.SteinbergForms.FilledFibre.Discs.Comparison.Sites

noncomputable section
namespace SteinbergForms.Filling.Stokes
open GaussianFoundations Maass RankTwoForms ValuedField MeasureTheory MulOpposite Filter Topology Set
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop (Deep)
open SteinbergForms.Leaf (Setting Pt Roots Rim)
open Limit (Common Outline Level)
open scoped Pointwise
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G J : Type} [Group Γ] [Group G] [Finite J]
  [TopologicalSpace G] [MeasureSpace G] {L : Setting K (m + 1) Γ G} [m.AtLeastTwo] (X : Region L) (W : Walls m) (D : J → Divisor (m + 1))

def Joined {C : Common L} {P : Outline} (N : Level C P) (Y : Set (Pt (m + 1))) (O : Set G) (r : ℝ) (c : Rim) (x θ δ ε : ℝ) : Prop :=
  ∀ᶠ Q : ℕ in atTop, ∀ᶠ f in fine G, ∀ (α : Type) [Fintype α] (pt : α → G × Pt (m + 1)) (π : α → Bop K) (read : α → L.Fun →ₗ[(Bop K)ᵐᵒᵖ] Bop K) (e : Bop K)
    (S : J → L.Fun) (T₀ F : Set Site), T₀.Countable → L.sites ∪ X.sites ⊆ T₀ → Stage.Blocks T₀ π →
    (∀ i, pt i ∈ X.Z.O ×ˢ Y ∧ ‖(pt i).2.base - c.centre‖₊ ≤ Leaf.pw c.depth ∧ (∀ φ, π i * read i φ = read i φ) ∧
      (∀ (φ : L.Fun) T, T₀ ⊆ T → φ.On T → (read i φ).On T) ∧
      ∀ φ t, Cells.Low φ ((pt i).1 • f.1) {z ∈ blob (pt i).2 f.2 | ‖z.base - c.centre‖₊ ≤ Leaf.pw c.depth} t → Deep t (read i φ)) →
    Bop.IsProj e → e.On (T₀ \ L.sites) → 0 < e.rank →
    (∀ j, let Ω := {z ∈ region X.A W Q | ‖z.base - c.centre‖ ≤ r}
      L.left e (S j) = S j ∧ (S j).On T₀ ∧ (S j).IsSection Ω Q ∧
        (S j).IsBoundedByPow univ Ω fun z => Leaf.pw (low z (D j) - x * (Leaf.Potential.lg (c.size z.base) + c.depth))) →
    F.Countable → Disjoint F T₀ → ∃ (T Z : _) (g : _) (cell : α → L.Fun →ₗ[(Bop K)ᵐᵒᵖ] Bop K) (U V : Bop K),
      Stage.Swap T Z g ∧ T₀ ⊆ T ∧ Disjoint F (T ∪ Z) ∧
      Discs.Bridge T Z (g • π ·) (fun j => (N.sec (1, 0) (D j) (D j)).top) (fun j => g • ∑ i, read i (S j)) (fun j i => cell i (N.frame (D j))) U V θ δ ε ∧
      |V.rank * N.cut.rank - x * e.rank * U.rank| ≤ ε * (x * e.rank * U.rank) ∧
      ∀ i, (∀ j, Deep (-δ) (cell i (N.frame (D j))) ∧ (cell i (N.frame (D j))).On T ∧ (cell i (N.frame (D j))).rank ≤ U.rank) ∧
        (∀ (a : Bop K) φ, a.On Tᶜ → cell i (L.left a φ) = a * cell i φ) ∧
          ∀ φ t, Cells.Low φ ((pt i).1 • O) {z | Cells.apart (pt i).2 z ≤ r ∧ z.base ∈ P.disc N.depth} t → Deep t (cell i φ)

open DiscJoinLifting in
set_option maxHeartbeats 1600000 in
theorem eventually_joined (room : ∃ N ∈ 𝓝 1, X.Z.O * N ⊆ L.window) {ε : ℝ} (pε : 0 < ε) : ∃ E > 0, ∀ (J : Type) [Finite J] (W : Walls m) [Fence W] (D : J → Divisor (m + 1)) (C : Common L)
    (Y : Set (Pt (m + 1))) (θ δ R μ : ℝ), (∀ j, (D j).Ample ∧ D j ∈ poles W) → C.room 4 ⊆ L.sites ∪ X.sites → Leaf.Bounded Y → (∀ z ∈ Y, ∀ l ∈ W, z.wall l.1 l.2 = 1) →
    δ ∈ Ioc 0 θ → R < 1 → 0 < μ → ∃ s > 0, ∀ O ∈ 𝓝 (1 : G), ∀ r > 0, ∀ w, ∀ᶠ M : ℕ in atTop, ∀ x ∈ Icc (E * θ) w, ∀ (c : Rim) (P : Outline), 2 * M ≤ c.depth → c.centre ∈ X.A.set μ →
      P.area.centre = c.centre → P.slack ≤ s → Metric.closedBall c.centre r ⊆ P.area.set 1 → Level.Eventually C P fun N =>
        (∀ j, ∀ z ∈ (N.list (1, 0)).piece j, ‖z.entry‖ ≤ R) → Joined X W D N Y O r c (x / M) θ δ ε := by
  have two : 2 ≤ m := Nat.AtLeastTwo.prop
  have small {x k : ℝ} (p : 0 < x) (q : 0 < k) : ∃ y ∈ Ioc 0 1, k * y ≤ x := ⟨min (x / k) 1, ⟨by positivity, min_le_right ..⟩, (le_div_iff₀' q).1 (min_le_left ..)⟩
  obtain ⟨ε', hε, lε⟩ := small pε three_pos
  obtain ⟨η, ⟨pη, -⟩, lη⟩ := small (k := 100 * (m + 1)) hε.1 (by positivity)
  have ηε : 100 * η ≤ ε' := le_trans (by gcongr; simp) lη
  refine ⟨10 / η / η, by positivity, fun J _ W _ D C Y θ δ R μ hD sites ⟨R', l, _, _, bY⟩ wY ⟨pδ, δθ⟩ lR pμ => ?_⟩
  have pθ := pδ.trans_le δθ; have pε' := hε.1
  obtain ⟨d, hd, ld⟩ := small (k := 10) pδ (by simp)
  have pd := hd.1
  obtain ⟨s, fills, ps, sd⟩ := ((eventually_all.2 fun j => eventually_fills L (hD j).1 (hD j).2 pε').and (Ioc_mem_nhdsGT pd)).exists
  refine ⟨s, ps, fun O nO r pr w₀ => ?_⟩
  obtain ⟨b, home⟩ := exists_back L X.Z.isOpen X.Z.nonempty room.choose_spec.1 room.choose_spec.2
  obtain ⟨Y₀, V, inner, mem, calm⟩ := exists_weightNearOne (A := X.A) (W := W) b pμ (max_lt lR l)
  obtain ⟨w, twin, pw : 0 < w⟩ := ((eventually_all.2 fun j =>
    eventually_twin two b (Θ := 10 / η * θ) pμ ⟨_, half_pos pμ, inner⟩ (hD j).1 (hD j).2 ps (show 0 < 6 * d by positivity) (by positivity)).and self_mem_nhdsWithin).exists
  have pW : (.std _ fun _ => w) ∈ poles W := std_poles _
  obtain ⟨ρ, twin, ⟨O', nO', makes⟩, cW, cD, pρ, ρr⟩ := ((eventually_all.2 twin).and <| (eventually_makes b two pμ inner hd hε pw).and <| (calm pW pd).and <|
    (eventually_all.2 fun j => calm (hD j).2 pd).and (Ioc_mem_nhdsGT pr)).exists
  obtain ⟨Λ, rfl, depth, loss, rfl, supp⟩ : ∃ Λ : Cells.CellParameters G, Λ.radius = ρ ∧ Λ.depth = 10 / η * θ ∧ Λ.loss = d * ε' / 100 ∧ Λ.err = η ∧ Λ.leaves.supp ⊆ O ∩ O' := by
    obtain ⟨_, _, _, _, _⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ := ⟨L.topGroup, L.locallyCompact, L.second, L.borel, L.haar⟩
    obtain ⟨A, a⟩ := Cells.exists_support (inter_mem nO nO') pη
    have : η < 1 := by linarith [hε.2]
    exact ⟨⟨_, _, _, _, by positivity, by grw [hε.2, this]; linarith, ⟨pη, this⟩, pρ, A⟩, rfl, rfl, rfl, rfl, a⟩
  rw [subset_inter_iff] at supp
  obtain ⟨Ξ, twin, ⟨κ, makes⟩, ⟨a, -, wide⟩, inside, pΞ, Ξr⟩ := ((eventually_all.2 fun j => twin j Λ rfl depth).and <| (makes Λ rfl supp.2 lη (by linarith)).and <|
    thin_depth.and (thin_wide ((eventually_inside X.A μ).and (Ioc_mem_nhdsGT pr)))).exists
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_forall_ge_atTop.2 (tendsto_radius.eventually (makes.and (DiscJoinLifting.eventually_lift inner.1 (lt_min pΞ pρ))))),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (a : ℝ), tendsto_natCast_atTop_atTop.eventually_ge_atTop w₀, eventually_gt_atTop 0]
    with M large aM wM pM x hx c P deep cen ec slack ball
  replace deep : (2 * M : ℝ) ≤ c.depth := mod_cast deep
  have px : 0 ≤ x := le_trans (by positivity) hx.1
  obtain ⟨big, lift⟩ := large c.depth (by linarith [M.cast_nonneg (α := ℝ)])
  obtain ⟨E, sits, order, big⟩ := big c rfl cen (x / M) ⟨by positivity, div_le_one_of_le₀ (hx.2.trans wM) M.cast_nonneg⟩ (by
    grw [wide, logb_power_div, ← show (M : ℝ) ≤ c.depth - a by linarith, ← hx.1, depth]; exact le_of_eq (by field_simp))
  have lc : Leaf.pw c.depth ≤ Ξ.wide := sits.inner ▸ E.inner_lt.le
  have t : Tendsto (fun q => ((P.frameCircle q).depth : ℝ)) atTop atTop := by
    simpa only [P.depth_circle_eq_add] using tendsto_atTop_add_const_left _ _ (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_all.2 fun j => fills j C P slack, eventually_all.2 fun j => t.eventually (twin j c E _ (by positivity) cen sits), P.tendsto_pw_rim_depth.eventually makes,
    t.eventually_ge_atTop c.depth, t.eventually_ge_atTop (Λ.depth / Λ.err + a)] with q fills twin tiny cq far
  obtain ⟨E', sits', order', tiny⟩ := tiny (P.frameCircle q) rfl (show P.area.centre ∈ _ from ec ▸ cen) 1 (by simp) (by rw [wide, logb_power_div, ← div_le_iff₀' pη]; linarith)
  replace cq : (Leaf.pw (P.frameCircle q).depth : ℝ) ≤ Leaf.pw c.depth := Leaf.negPower_anti cq
  filter_upwards [eventually_all.2 fills, eventually_all.2 fun j => (tendsto_eval_pi _ (1, 0)).eventually (twin j (P.frameCircle q) rfl ec _ (vertex_gauss P)),
    Limit.eventually_long (P.eventually_pos (L := L) (1, 0) q ∅), Limit.eventually_long (Setting.eventually_generic (L := L) (v := P.vertex (1, 0)) (V := {P.frameCircle q})
      (p := fun _ z => ∀ l ∈ W, z.wall l.1 l.2 = 1) fun c _ => vertex_gauss (m := m) P ▸ generic_walls W c)] with list fills twin pos walls
  have base (j z) (i : z ∈ (list (1, 0)).piece j) : ‖z.base - c.centre‖ ≤ Leaf.pw c.depth := ec ▸ (P.mem_disc.1 (pos j z i).1).trans cq
  by_cases bdd : ∀ j, ∀ z ∈ (list (1, 0)).piece j, ‖z.entry‖ ≤ R; swap; · exact .of_forall fun _ _ _ h => (bdd h).elim
  have on (j z i) : z ∈ Y₀ := mem z (le_max_of_le_left (bdd j z i)) (inside _ cen _ ((base j z i).trans lc)) (walls j z i)
  have self {z} (i : z ∈ Y₀) : z ∈ V := (cW z i 1 b.one_mem z (by simp [pρ.le])).1
  replace twin := (Interior.eventually ⟨_, half_pos pμ, inner⟩).and (eventually_all.2 fun j => twin j fun j z i => ⟨self (on j z i), base j z i⟩)
  obtain ⟨Q₀, reg, twin⟩ := twin.exists
  filter_upwards [eventually_all.2 fills, eventually_all.2 fun j => eventually_circleMassSection (A := X.A) (r := Ξ.wide) C P (hD j).2
    (ec ▸ (Metric.closedBall_subset_closedBall Ξr).trans ball) Q₀] with Q₁ fills frames x₁ x₂ _
  let N : Level C P := ⟨q, list, Q₁, x₁, x₂⟩
  filter_upwards [(interior_region (A := X.A) (W := W) Q₀).eventually, eventually_ge_atTop Q₀] with Q sub lQ
  filter_upwards [eventually_all.2 twin, Eventually.prod_inr (Ioc_mem_nhdsGT pρ) _] with f twin ⟨_, fρ⟩ α _ pt π read e S T₀ F cT sT blocks hp pe oe re hS cF dF
  choose pO pc pπ pT pL using hp
  have pY (i) : (pt i).2 ∈ Y₀ := mem _ (le_max_of_le_right (bY _ (pO i).2).1) (inside _ cen _ (le_trans (pc i) lc)) (wY _ (pO i).2)
  choose z near deepest using fun i => lift _ (self (pY i)) _ (pc i) (Leaf.pw (P.frameCircle q).depth) (by simp)
  simp only [le_min_iff, ← ec] at near deepest
  obtain ⟨R₀, T₁, Z₁, Z, g₁, g, sw₁, sw, r₀, r₁, r₂, t₁, off, dF⟩ := exists_swaps (subset_union_left.trans sT) cT cF dF
  have room (k) (l : k ≤ 4) := ((C.room.mono l).trans sites).trans sT
  have t₂ : T₀ ⊆ T₁ ∪ Z₁ := t₁.trans subset_union_left
  obtain ⟨c₁, c₂, c₃⟩ := N.exists_cut.choose_spec
  replace c₃ : 0 < N.cut.rank := (div_pos (inv_pos.2 C.unit_pos) N.copies_pos).trans_eq c₃.symm
  obtain ⟨A, rA, hA⟩ := tiny Q₀ (e := N.cut) sw₁ r₀ r₁ r₂ c₁ (c₂.mono ((sdiff_subset_sdiff_left (room 1 (by simp))).trans off)) c₃
  obtain ⟨B, rB, hB⟩ := big Q₀ sw r₀ (r₁.trans subset_union_left) r₂ pe (oe.mono (off.trans (sdiff_subset_sdiff_left subset_union_left))) re
  obtain ⟨U, u, pU, oU, rU, ou, du, uU, stem⟩ := exists_stem A
  have sA : A.sites ⊆ T₁ ∪ Z₁ := A.subset.2.trans subset_union_left
  replace hA := (hA.mono subset_union_left pd.le).smul ou du; replace hB := hB.mono .rfl pd.le
  replace frames (j) := (frames j N rfl).mono ((room 3 (by simp)).trans t₂) (slack.trans sd)
  replace hS (j) : CircleMassSection X.A W (T₁ ∪ Z₁) e Ξ.wide Q₀ (D j) c (x / M) d (S j) :=
    have s : {z ∈ region X.A W Q₀ | ‖z.base - c.centre‖ ≤ Ξ.wide} ⊆ {z ∈ region X.A W Q | ‖z.base - c.centre‖ ≤ r} := fun _ i => ⟨sub i.1, i.2.trans Ξr⟩
    ⟨(hS j).1, (hS j).2.1.mono (t₂.trans subset_union_left), (hS j).2.2.1.mono s (mod_cast lQ), ((hS j).2.2.2.onto s).weaken fun _ _ => Leaf.negPower_anti (sub_le_self _ pd.le)⟩
  let y (i) : G × {z ∈ V | ‖z.base - (P.frameCircle q).centre‖ ≤ Leaf.pw (P.frameCircle q).depth} := ((pt i).1, ⟨z i, (cW.self (pY i) (near i).2).1, deepest i⟩)
  have rep (i) : b.rep ((y i).1, (y i).2) = ((pt i).1, z i) := b.rep_eq (home ▸ (pO i).1)
  have cell (i φ t) (h : Cells.Low φ ((pt i).1 • O) {z | Cells.apart (pt i).2 z ≤ Λ.radius ∧ z.base ∈ P.disc q} t) : Deep t ((A.cell (y i)).core * (A.cell (y i)).read φ) :=
    (A.cell _).proj_core.deep.mul (A.deep_read (t := t) _ (by
      rw [rep]; exact h.of_le (smul_set_mono supp.1) (fun _ k => ⟨Cells.apart_trans (near i).2 k.1,
        (P.disc_iff (P.mem_disc.2 (deepest i))).1 (k.2.trans_eq (sits'.outer.trans sits'.inner))⟩) le_rfl))
  have dA {D φ} (k : WeightNearOne b Y₀ V D d Λ.radius) (h : CircleMassSection X.A W (T₁ ∪ Z₁) N.cut Ξ.wide Q₀ D (P.frameCircle q) 1 d φ) (i) :=
    And.intro (cell i φ _ (h.low_of_weightNearOne k reg (cq.trans lc) (pY i) fun _ a => ⟨a.1, P.mem_disc.1 a.2⟩)) (((A.cell (y i)).on_core.mono sA).mul ((A.cell (y i)).on_read sA h.on))
  have oB {φ : L.Fun} (o : φ.On (T₁ ∪ Z₁)) (i) : (read i φ).On (T₁ ∪ Z₁) := pT i φ _ t₂ o
  refine ⟨_, Z, g, fun i => (A.cell (y i)).core • (A.cell (y i)).read, U, B.fractionConstruction.unit, sw, t₂, dF, ⟨⟨pU, oU, rU ▸ mul_pos c₃ A.rank_pos⟩,
    ⟨B.fractionConstruction.plain.proj, B.fractionConstruction.plain.on_unit.mono B.fractionConstruction.subset⟩, fun i => (A.cell (y i)).core * (A.cell (y i)).read (op u • A.narrow), (g • ∑ i, read i B.narrow) * B.fractionConstruction.plain.gen,
    fun i => ⟨(dA cW hA i).2, (dA cW hA i).1.mono, by simp [mul_assoc, uU], ?_⟩, ⟨(on_copy sw (.sum fun i _ => oB hB.on i)).mul (B.fractionConstruction.plain.on_gen.mono B.fractionConstruction.subset),
      ((Deep.sum (F := .univ) fun i _ => pL i _ _ (hB.low_of_weightNearOne cW reg lc (pY i) fun _ a => ⟨le_trans a.1 fρ, a.2⟩)).perm g).mul B.fractionConstruction.plain.deep_gen,
      by rw [mul_assoc, B.fractionConstruction.plain.gen_mul]⟩, fun j => ?_⟩, ?_, fun i => ⟨fun j => ⟨(dA (cD j) (frames j) i).1.mono, (dA (cD j) (frames j) i).2, ?_⟩,
      fun a φ o => (congrArg _ ((A.cell _).read_left φ (o.mono (compl_subset_compl.2 sA)))).trans ((((A.cell _).on_core.mono sA).commute o disjoint_compl_right).left_comm _),
      fun φ t h => cell i φ t (h.of_le .rfl (fun _ a => ⟨a.1.trans ρr, a.2⟩) le_rfl)⟩⟩
  · simp only [_root_.map_smul]; exact (mul_le_mul_of_nonneg_right (by linarith) U.rank_nonneg).trans ((stem _).trans (Bop.count_mono _ (by linarith)))
  rotate_left
  · rw [B.fractionConstruction.rank_unit, rU, rA, rB]; exact exists_ratio order' order (by positivity) (rA ▸ A.rank_pos) re.le c₃.le (by linarith)
  · exact (Bop.rank_mul_le_right ..).trans (A.jets_read (frames j).cut (y i) ▸ (Bop.rank_mul_le_left ..).trans (rU ▸ A.fractionConstruction.rank_jets _))
  obtain ⟨β, jet, o, rank, count⟩ := fills j x₁ x₂
  have pm (j) := ((list (1, 0)).point_mem j).2
  have s₂ := (room 2 (by simp)).trans t₂
  rw [Level.height, weight_gauss P (pos _ _ (pm _)).2.1, low_eq_zero (walls _ _ (pm _)) (hD j).2, neg_neg, zero_add] at count
  obtain ⟨v, k, dv, pk, rk, rel⟩ := exists_solve B ⟨o.1, fun j => (o.on j).mono ((room 1 (by simp)).trans t₂)⟩
    (fun j => (((list (1, 0)).point j).1, ⟨_, self (on j _ (pm j)), base j _ (pm j)⟩)) (fun j => (jet j).mul_read (op u • A.narrow))
    (fun j => deep_iff_nnnorm_le_power.2 ((jet j).le (hA.low (cq.trans lc) fun z i => ⟨(cW.self (on j z i.1) (by simp [pρ.le])).imp_left (reg ·), P.mem_disc.1 (pos j z i.1).1⟩)))
    (fun i => (jet i).mul_read (N.frame (D j))) (fun i => (jet i).on_read s₂ (frames j).on) (hS j).on (hS j).cut
    (fun i => B.deep_read _ ((hS j).low lc fun z a => ⟨(cD j _ (on i _ (pm i)) _ (b.mem_moves _) z a.1).imp_left (reg ·), by
      simpa [Stage.Back.rep, Limit.base_move] using Local.add_le (a.2.trans_eq (sits.outer.trans sits.inner)) (base i _ (pm i))⟩))
    pε'.le rank ((sub_le_sub_left (Bop.count_mono _ sd) _).trans count)
  have six : d ≤ 6 * d := by linarith
  refine ⟨v, dv.mono, (small_of_low sw ⟨blocks.1, fun i => (blocks.on i).mono t₂⟩ pπ (oB (hS j).on) (oB hB.on) (dA cW hA · |>.2) (dA (cD j) (frames j) · |>.2) fun i =>
    pL i _ _ (twin j B _ (fun j => (jet j).widen s₂) (hA.mono .rfl six) ((frames j).mono .rfl six) ((hS j).mono .rfl six) (hB.mono .rfl six) (Deep.one.sub pk.deep).mono
      (B.fractionConstruction.plain.deep_gen.mul dv) rel (pt i) _ (A.cell (y i)) (home ▸ (pO i).1) (by rw [rep]) (by rw [rep]; exact (y i).2.2.1)
      (by rw [rep, Cells.apart_comm]; exact (near i).1) (pc i) (by rw [rep]; exact deepest i) (fun z l => ?_) sA
      ((congrArg (fun r => (A.cell (y i)).Reads _ r _ _) sits'.inner).mp ((A.cell (y i)).reads A.fits (b.rep_mem (x := ((y i).1, (y i).2.1)) (y i).2.2))))).mono ?_ (rk.trans ?_)⟩
  · rw [rep] at l; replace l := Cells.apart_trans (near i).2 l
    exact ⟨(cW.self (pY i) l).1, by linarith [(cW.self (pY i) l).2, ((cD j).self (pY i) l).2, (low z).map_add (D j) (.std _ fun _ => w)]⟩
  · rw [← mul_assoc Λ.err, mul_div_cancel₀ _ pη.ne', loss]; linarith [mul_le_of_le_one_right pd.le hε.2]
  · exact mul_le_mul_of_nonneg_right lε (mul_nonneg (Bop.rank_nonneg _) (Bop.rank_nonneg _))

end SteinbergForms.Filling.Stokes

import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Nodes.FormalCompletion

namespace FormsAsCovers.Summit.Near

open FormsAsCovers.Tests FormsAsCovers.Tests.Global FormsAsCovers.Tests.Sheaves FormsAsCovers.Tests.Space NumberField Fibres Filter
open Grand (HasField Fld frank)
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Graph (Pair graph step IsGauss)
open FormsAsCovers.Near.Copy (whole)
open FormsAsCovers.Infinity.True (IsFamily)
open FormsAsCovers.Infinity.True.Finite (on)
open GaussianFoundations.Ideles (Place)

variable {P : Type} [Divisors P] {W D Z z : P → ℝ}

theorem below_of_le {P : Type} {u v : P → ℝ} (n : 0 ≤ u) (c : ℝ) (l : ∀ p, u p ≤ c * v p) (p : 0 ≤ c := by positivity) : Below u v :=
  ⟨c, p, fun q => (abs_of_nonneg (n q)).trans_le (l q)⟩

theorem eventually_res (w : W ∈ (whole P).Div) (m : z ∈ (whole P).Div) (n : 0 ≤ z) (l : Below (W ⊓ z) Z) : ∀ᶠ S : Sheaves P in (whole P).rich, S.Eff z ∧
    (∀ ⦃t⦄, S.Additive (S.LiesOn Z) t → S.Additive (S.LiesOn W) (S.res z t)) ∧
    ∀ ⦃t s : S.Ob → ℝ⦄, (∀ N, S.LiesOn Z N → S.LiesOn (W ⊓ z) N → t N = s N) → ∀ ⦃M⦄, S.LiesOn W M → S.res z t M = S.res z s M := by
  filter_upwards [eventually_inf w m, eventually_div m] with S inf d
  exact ⟨⟨d, n⟩, fun _ a => (thick_liesOn W).additive_res ⟨d, n⟩ (a.mono fun N k => (inf N k.1 k.2).of_isBelow l),
    fun _ _ e _ => (thick_liesOn W).res_congr ⟨d, n⟩ fun N a b => e N ((inf N a b).of_isBelow l) (inf N a b)⟩

theorem eventually_two (w : W ∈ (whole P).Div) (m : D ∈ (whole P).Div) : ∀ᶠ S : Sheaves P in (whole P).rich, ∀ ⦃t s⦄, S.Additive (S.LiesOn W) t → S.Additive (S.LiesOn W) s →
    (∀ N, S.LiesOn W N → S.LiesOn D N → t N = s N) → (∀ N, S.LiesOn W N → S.LiesOn (W - D) N → t N = s N) → ∀ ⦃M⦄, S.LiesOn W M → t M = s M := by
  filter_upwards [eventually_cover ![D, W - D] w (Fin.forall_fin_two.2 ⟨m, sub_mem w m⟩) 2 fun p _ => Fin.exists_fin_two.2 (by simp; grind)] with S h t s a b x y M k
  exact sub_eq_zero.1 (h _ (a.sub b) (Fin.forall_fin_two.2 ⟨fun N k => sub_eq_zero.2 (x N (k.mono fun _ _ => inf_le_left) (k.mono fun _ _ => inf_le_right)),
    fun N k => sub_eq_zero.2 (y N (k.mono fun _ _ => inf_le_left) (k.mono fun _ _ => inf_le_right))⟩) M k)

theorem eventually_away (w : W ∈ (whole P).Div) (m : z ∈ (whole P).Div) (n : 0 ≤ z) (l : ∀ p, 0 < z p → W p ≤ 0) :
    ∀ᶠ S : Sheaves P in (whole P).rich, ∀ ⦃Z t⦄, S.Additive (S.LiesOn Z) t → ∀ ⦃M⦄, S.LiesOn W M → S.res z t M = 0 := by
  filter_upwards [eventually_inf w m, eventually_div m] with S inf d Z t a M k
  refine ((thick_liesOn W).res_congr (s := 0) ⟨d, n⟩ (fun N x y => ?_) k).trans (by simp)
  have := (inf N x y).mass_eq fun p => (le_or_gt (z p) 0).elim inf_le_of_right_le (inf_le_of_left_le <| l p ·)
  exact a.zero ((thick_liesOn Z).zero this) this

variable {n N : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [IsGauss (Fld n)] {pr : P → Pair n} {𝔭 : Place (Fld n)} {η t : ℝ} {p : P}

set_option linter.unusedSectionVars false

theorem leg_nonneg (p) : 0 ≤ leg pr 𝔭 p := mul_nonneg (Grand.Chain.zFin_nonneg ..) Graph.GraphBandOrders.step_pos.le

theorem leg'_nonneg (p) : 0 ≤ leg' pr 𝔭 p := mul_nonneg (Grand.Chain.zFin_nonneg ..) Graph.GraphBandOrders.step_pos.le

theorem special_nonneg (p) : 0 ≤ special pr 𝔭 p := le_min (leg_nonneg p) (leg'_nonneg p)

theorem sharp_of_leg (q : 0 < leg pr 𝔭 p) : p ∈ sharp pr :=
  (Graph.z_eq_of_fieldAnomaly (pr p).first).symm.trans (Graph.GraphBandOrders.sharp_of_pos (pos_of_mul_pos_left q Graph.GraphBandOrders.step_pos.le))

theorem isInside_leg (h : IsFamily pr) (𝔭) : IsInside (sharp pr) (leg pr 𝔭) := by
  refine ⟨?_, leg_nonneg, fun p n => (leg_nonneg p).antisymm' (not_lt.1 (mt sharp_of_leg n))⟩
  obtain ⟨G, rfl⟩ := Period.exists_good (n := n) (N := 1) (𝔭 := 𝔭) (by simpa using 𝔭.isPrime.one_notMem)
  convert sup_div (Space.mem_div (unit_convex (Set.mem_of_eq_of_mem (funext fun p => (Graph.val_anomalyExponent (pr p).det G.b).symm) (h.dets.unit _)))) (zero_mem _) using 1
  exact funext fun p => (Period.Local.zeros_fieldAnomaly G (pr p).det_fixed).1

theorem on_leg : on (sharp pr) (leg pr 𝔭) = fibre (sharp pr) (fun p => (pr p).chain) 𝔭 := funext fun p => congrArg (· * _) ((pr p).zFin_det 𝔭)

theorem atPrime (h : IsFamily pr) (good : ↑N ∉ 𝔭.asIdeal) : AtPrime N (sharp pr) (fun p => (pr p).chain) (fun p => (pr p).det) 𝔭 :=
  ⟨h.chains, h.dets, fun p m => ⟨m, .inl ((Graph.z_eq_of_fieldAnomaly (pr p).first).trans m)⟩, fun p _ => h.tropical p, ⟨𝔭, rfl, fun p _ => ⟨(pr p).zFin_det 𝔭, (pr p).zFin_det' 𝔭⟩⟩, good⟩

theorem min_graph (𝔭) (ne : graph (pr p).det t ≠ 0) : min (graph (pr p).det t) (leg pr 𝔭 p) = min (leg pr 𝔭 p) (Real.exp (-t) * leg' pr 𝔭 p) := by
  have := Graph.GraphBandOrders.graph_mass (pr p).det_fixed ne 𝔭
  change min (leg pr 𝔭 p) (_ * leg' pr 𝔭 p) ≤ _ ∧ (min (leg pr 𝔭 p) (_ * leg' pr 𝔭 p) < _ → _ * leg' pr 𝔭 p = leg pr 𝔭 p) at this
  generalize Real.exp (-t) * _ = a at this; grind

theorem OnBand.meets (band : OnBand pr η W) (𝔭) : ∃ c > 0, ∀ p, min (W p) (leg pr 𝔭 p) ≤ c * special pr 𝔭 p := by
  obtain ⟨c, pos, l⟩ := band.le
  refine ⟨(c + 1) * Real.exp 1, by positivity, fun p => ?_⟩
  have := special_nonneg (pr := pr) (𝔭 := 𝔭) p
  obtain q | q := le_or_gt (min (W p) (leg pr 𝔭 p)) 0
  · exact q.trans (by positivity)
  rw [lt_min_iff] at q
  obtain ⟨t, near, l⟩ := l p (sharp_of_leg q.2) q.1
  have g := pos_of_mul_pos_right (q.1.trans_le l) pos.le
  calc _ ≤ (c + 1) * min (graph (pr p).det t) (leg pr 𝔭 p) := by rw [mul_min_of_nonneg _ _ (by positivity)]; exact min_le_min (by linarith) (by nlinarith)
    _ ≤ _ := by
      rw [min_graph 𝔭 g.ne', mul_assoc, special, Pi.inf_apply, mul_min_of_nonneg _ _ (Real.exp_pos 1).le]
      gcongr
      exacts [le_mul_of_one_le_left q.2.le (by simp), leg'_nonneg p, by linarith [abs_le.1 near, band.small]]

theorem OnBand.below (band : OnBand pr η W) (𝔭) : Below (W ⊓ leg pr 𝔭) (special pr 𝔭) :=
  let ⟨c, p, l⟩ := band.meets 𝔭; below_of_le (le_inf band.nonneg leg_nonneg) c l p.le

theorem OnBand.mono (band : OnBand pr η W) (d : D ∈ (whole P).Div) (n : 0 ≤ D) (l : D ≤ W) : OnBand pr η D :=
  ⟨d, n, band.small, band.le.imp fun _ h => ⟨h.1, fun p m q => (h.2 p m (q.trans_le (l p))).imp fun _ => And.imp_right (l p).trans⟩⟩

end FormsAsCovers.Summit.Near

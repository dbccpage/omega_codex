import Gln.GaussianModel.RankTwo.Descent.Sides.LatticePlacement
import Gln.GaussianModel.RankTwo.GenericSurface.Bases.EvenPowers
import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.ExchangeableValuedFamilies
import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.HallLemma
import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.Separation

namespace RankTwoForms.Descent.Sides
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Hulls Points ValuedField Filter Topology

theorem peel {K : Lin} [Tensor K] {P : Type} {w : Weight P} {F Γ : Samp K P} {c v y μ m δ : ℝ} (h : y * v * (c * μ) * m ≤ (F * Γ).hull w (c * μ))
    (s : Γ.size ≤ (1 + δ) * c * v) (k : Γ.RankLE w v) (l : m ≤ 1) (c0 : 0 < c := by positivity) (v0 : 0 < v := by positivity) (y0 : 0 ≤ y := by positivity)
    (p : 0 ≤ μ := by positivity) (d : 0 ≤ δ := by positivity) : y * μ * (m - δ) ≤ F.hull w μ := by
  have := hull_mul_le (Λ := μ / v) F s k (by positivity) (by positivity) v0.le
  rw [mul_div_cancel₀ _ v0.ne', mul_assoc _ v, mul_div_cancel₀ _ v0.ne'] at this
  have mono := (F * Γ).hull_mono w (show c * μ ≤ (1 + δ) * c * μ by nlinarith [mul_nonneg d (mul_nonneg c0.le p)])
  refine le_of_mul_le_mul_left ?_ (show 0 < (1 + δ) * c * v by positivity)
  linear_combination h + this + mono + y * v * c * μ * δ * (l + d)

variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} (Q : Quadrics S f)
  {U : Set Lattices.Lat} {F : Samp K.Res Q.P} {p : ℝ × ℝ} {x κ a α β δ θ ε η : ℝ}

omit [Complete Ω] in
theorem rank_pos (S : GenericSurface Ω) (s) : 0 < (S.prod s).rank := by rw [S.rank_prod]; positivity

theorem rankLE_of_isSub {s} (h : F.IsSub ((Q.plain s).map red)) (w) : F.RankLE w (S.prod s).rank :=
  .of_forall fun z => (h.rank_le z).trans (by simp [S.rank_prod])

theorem mass_le_one (U) : (Q.above U).mass ≤ 1 := by simp

structure Probes (a : ℝ) (p : ℝ × ℝ) (α β δ : ℝ) where
  (Γ Γ' : Samp K.Res Q.P)
  sub : Γ.IsSub (Q.blockFibre p a 0)
  sub' : Γ'.IsSub (Q.blockFibre p 0 a)
  size : Γ.size ≤ (1 + δ) * (a / α) * (S.prod (blocksOf p a 0)).rank
  size' : Γ'.size ≤ (1 + δ) * (a / β) * (S.prod (blocksOf p 0 a)).rank

variable {Q}

theorem full_of_hull {b μ} (r : F.HasRank Q.w x)
    (h : x * (S.prod (blocksOf p a b)).rank * (κ * μ) * ((Q.above U).mass - θ) ≤ (F * Q.blockFibre p a b).hull (Q.above U) (κ * μ)) (l : μ * θ ≤ ε)
    (x0 : 0 ≤ x) (k : 0 ≤ κ) : Q.Full F x κ U p a b μ ε := by
  have e := ((r.restrict (Q.plane ⁻¹' U)).mul (Y := Q.blockFibre p a b) (y := (S.prod (blocksOf p a b)).rank) (.of_forall (by simp [S.rank_prod]))).mean_eq
  have := rank_pos S (blocksOf p a b)
  rw [Quadrics.Full, Samp.deficit, e]
  linear_combination h + κ * x * (S.prod (blocksOf p a b)).rank * l

theorem Probes.fullSides (G : Probes Q a p α β δ) (r : F.HasRank Q.w x)
    (h : x * (S.prod (blocksOf p a 0)).rank * (S.prod (blocksOf p 0 a)).rank * (κ * a ^ 2) * ((Q.above U).mass - θ) ≤ (F * (G.Γ * G.Γ')).hull (Q.above U) (κ * a ^ 2))
    (l : (α + β + α * β) * (θ + 2 * δ) ≤ ε) (x0 : 0 ≤ x) (k : 0 < κ) (a0 : 0 < a) (α0 : 0 < α) (β0 : 0 < β) (d : 0 ≤ δ) (t : 0 ≤ θ) :
    Q.FullSides F x κ U a p α β ε := by
  have := rank_pos S (blocksOf p a 0); have := rank_pos S (blocksOf p 0 a); have := mass_le_one Q U
  have e₁ : a / β * (κ * (a * β)) = κ * a ^ 2 := by field_simp
  have e₂ : a / α * (κ * (a * α)) = κ * a ^ 2 := by field_simp
  have e₃ : a / α * (κ * (α * β)) = κ * (a * β) := by field_simp
  have h₁ := peel (F := F * G.Γ) (by rw [e₁, mul_assoc F]; exact h) G.size' (rankLE_of_isSub Q G.sub' _) (by linarith)
  have h₂ := peel (F := F * G.Γ') (y := x * (S.prod (blocksOf p 0 a)).rank) (by rw [e₂, mul_assoc F, mul_comm G.Γ', mul_right_comm x]; exact h) G.size
    (rankLE_of_isSub Q G.sub _) (by linarith)
  have h₃ := peel (F := F) (by rw [e₃]; exact h₁) G.size (rankLE_of_isSub Q G.sub _) (by linarith)
  have : 0 ≤ α * θ ∧ 0 ≤ α * δ ∧ 0 ≤ β * θ ∧ 0 ≤ β * δ ∧ 0 ≤ α * β * θ ∧ 0 ≤ α * β * δ := by and_intros <;> positivity
  rw [sub_sub] at h₁ h₂
  rw [sub_sub, sub_sub] at h₃
  exact ⟨full_of_hull r (θ := θ + (δ + δ)) (by simpa [Quadrics.blockFibre, blocksOf, blocks] using h₃) (by linarith) x0 k.le,
    full_of_hull r (h₂.trans (((Samp.IsSub.refl F).mul G.sub').hull_le _)) (by rw [mul_assoc]; gcongr a * ?_; linarith) x0 k.le,
    full_of_hull r (h₁.trans (((Samp.IsSub.refl F).mul G.sub).hull_le _)) (by rw [mul_assoc]; gcongr a * ?_; linarith) x0 k.le⟩

variable (Q)

structure Separator (U : Set Lattices.Lat) (δ : ℝ) where
  s : Multiset Member
  G : Samp K.Res Q.P
  sub : G.IsSub ((Q.plain s).map red)
  size : G.size ≤ (S.prod s).rank
  on : (Q.above U fun z => (S.prod s).rank - G.rank z) ≤ δ * (S.prod s).rank
  off : Q.above Uᶜ G.rank ≤ δ * (S.prod s).rank

theorem weight_values_condition {X} {A : Q.P → K.Sub Unit} [HasLim A] (a : Q.Values Q.w (fnOver S f X) A) : Q.w.IsMeanExchangeable A := .of_turn fun g ε e => by
  obtain ⟨Θ, c, -, -, d⟩ := S.swaps g ∅ Set.countable_empty (by simp) (X := X) trivial ε e
  refine ⟨f (S.const.toLin Θ), (Q.generic.mean_dist (X := fnOver S f (turn Θ X)) ?_ (Tracks.copy a g)).trans_lt ?_⟩
  · rw [← fnEmb_apply, map_turn, fnEmb_apply, fnOver_const S f c]
    have k := Q.values_const Q.w (packAlong Unit (f (S.const.toLin Θ)))
    rw [Hom.map_packAlong] at k
    unfold turn pack left inter
    exact (Tracks.inf k ((Tracks.finsetInf (fun i : Unit => Tracks.comap a (.pull (·, i))) _).comap .fst)).map .snd
  · simpa only [← fnEmb_apply, ← (fnEmb S f).map_perm, (fnEmb S f).dist_eq] using d

instance plain_over_weight (s) : (Q.plain s).HasMeanExchangeableKernel Q.w := by
  induction s using Multiset.induction with
  | empty => rw [Sample.plain_zero]; infer_instance
  | cons m s _ => have := weight_values_condition Q (Q.values_member Q.w m); rw [Sample.plain_cons, Sample.member]; infer_instance

theorem nonempty_separator (u : MeasurableSet U) (d : 0 < δ) : Nonempty (Separator Q U δ) := by
  obtain ⟨s, -, J, sub, h⟩ := Q.separate u (half_pos d)
  have v := rank_pos S s
  have := sub.old (w := Q.w)
  obtain ⟨G, i, size, k⟩ := J.exists_general Q.w (le_min v.le J.size_nonneg) (min_le_right _ _) (mul_pos (half_pos d) v)
  have e : (S.prod s).rank * 2 ^ s.card = 1 := by rw [S.rank_prod, ← mul_pow]; simp
  have b : Bdd fun z => U.indicator (1 : Lattices.Lat → ℝ) (Q.plane z) := ((Bdd.const 1).indicator U).comp _
  have all : (Q.w fun z => |G.rank z - (S.prod s).rank * U.indicator 1 (Q.plane z)|) ≤ δ * (S.prod s).rank := by
    refine (Q.w.mono (g := fun z => (S.prod s).rank * |2 ^ s.card * J.rank z - U.indicator 1 (Q.plane z)| +
      |min (min (S.prod s).rank J.size) (J.rank z) - G.rank z|) fun z => ?_).trans (by rw [Q.w.map_add, Q.w.const_mul]; linear_combination k + (S.prod s).rank * h)
    rw [min_eq_right (le_min ((sub.rank_le z).trans (by simp [S.rank_prod])) (J.rank_le_size z)), abs_sub_comm (J.rank z)]
    nth_rw 2 [← abs_of_pos v]
    rw [← abs_mul, mul_sub, ← mul_assoc, e, one_mul, add_comm]
    exact abs_sub_le ..
  refine ⟨s, G, i.trans sub, size.trans_le (min_le_left ..), le_trans ?_ all, le_trans ?_ all⟩ <;> rw [Weight.restrict_apply] <;>
    refine Q.w.mono fun z => ?_ <;> by_cases m : Q.plane z ∈ U <;> simp [m, le_abs_self, abs_sub_comm (G.rank z)]

theorem exists_lattice_move {N : K.Sub Unit} {A B L} (l : Q.IsLattice Q.w (sys (Fun.const K N) A) L) (b : fnField S f B) (le : B ≤ Fun.const K N) :
    ∃ L', Q.IsLattice Q.w (sys (Fun.const K N) B) L' ∧ ∀ (F : Samp K.Res Q.P) U r Λ, F.RankLE (Q.above U) r → 0 ≤ r → 0 ≤ Λ →
      (L.map red * F).hull (Q.above U) Λ ≤ (L'.map red * F).hull (Q.above U) Λ + Λ * (exc B A * r) := by
  obtain ⟨_, e, j⟩ := l
  obtain ⟨x, _, vx, rfl⟩ := Sample.evaluates_iff.1 e
  obtain ⟨N', R, i, rfl⟩ := Samp.iso_iff.1 j
  obtain ⟨y, _, vy, -⟩ := Q.generic.exists_values_le b le
  refine ⟨_, ⟨_, Sample.evaluates_sys vy N, Samp.iso_sampled_relImage i y⟩, fun F U r Λ k r0 l => ?_⟩
  rw [Samp.map_sampled_of_le _ fun _ => relImage_le i _, Samp.map_sampled_of_le _ fun _ => relImage_le i _]
  obtain ⟨T, t, n, ox⟩ := exists_common_sites (red N') fun z => red (R.relImage (x z))
  obtain ⟨T', t', -, oy⟩ := exists_common_sites (red N') fun z => red (R.relImage (y z))
  obtain ⟨M, c, W, w, d, m, oc, -, rfl⟩ := F.exists_off (t.union t')
  have := HasLim.of_on w oc
  rw [sampled_mul_of_disjoint d (On.inl n) (fun z => On.inl (ox z)) m oc, sampled_mul_of_disjoint d (On.inl n) (fun z => On.inr (oy z)) m oc,
    Samp.hull_sampled _ _ _ l, Samp.hull_sampled _ _ _ l]
  refine (Weight.hull_le_add_inf _ _ _ _ l).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ l))
  refine ((Q.above U).mono fun z => ?_).trans ((k.mean_mul_le (f := fun z => exc (y z) (x z)) fun _ => exc_nonneg ..).trans ?_)
  · have := ox z; have := oy z; have := oc z
    have e := inf_inf_sup (S := T ∪ T') (N := ⊤) (A := red (R.relImage (y z))) (N' := M) (A' := c z) (by sites) (by sites) (by sites) (by sites)
    rw [top_inf_eq, top_inf_eq, ← inf_sup_assoc_of_le _ inf_le_left] at e
    grw [inf_le_right (a := red N'), ← e, excess_sup_le₂, excess_eq_zero₂.2 (inf_le_right.trans le_sup_right : M ⊓ c z ≤ _), add_zero, inf_comm,
      excess_inf_sup_of_on_compl₂ (S := T ∪ T') (by sites) (by sites) (by sites) (by sites), Samp.rank_sampledSystem]
    exact mul_le_mul_of_nonneg_right ((red.excess_spec_le ..).trans (excess_relImage_le ..)) (exc_nonneg ..)
  · rw [← Q.generic.mean_excess₂ vy vx]
    exact mul_le_mul_of_nonneg_right (Q.w.restrict_le _ _ (by fun_prop) fun _ => exc_nonneg ..) r0

theorem eventually_box (S : GenericSurface Ω) (s) (e : 0 < η) : ∀ᶠ a in atTop, ∀ᶠ p in late,
    ∃ B, Height.IsBox S.height B (fun _ => a) (η * a) η ∧ ∏ i, B i = S.prod (blocksOf p a 0 + blocksOf p 0 a + s) := by
  obtain ⟨ε, e0, e1, le⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 12 * ε ≤ η := ⟨min 1 (η / 12), by positivity, min_le_left .., by linarith [min_le_right 1 (η / 12)]⟩
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (Member.total s / ε / ε)] with a a0 big
  rw [div_le_iff₀' e0, div_le_iff₀ e0] at big
  have t : Tendsto (fun δ : ℝ => ⌊a / δ⌋₊) (𝓝[>] 0) atTop := tendsto_nat_floor_atTop.comp (tendsto_inv_nhdsGT_zero.const_mul_atTop a0)
  have p := mul_pos e0 a0
  rw [eventually_iff_nhdsGT_zero_atTop]
  filter_upwards [Ioc_mem_nhdsGT p, t.eventually (S.isBox_members e0)] with δ ⟨d0, d1⟩ box
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (3 / ε)] with r r0 r1
  have lo : a - δ ≤ ⌊a / δ⌋₊ * δ := by linarith [(div_lt_iff₀ d0).1 (Nat.lt_floor_add_one (a / δ))]
  have hi : ⌊a / δ⌋₊ * δ ≤ a := (le_div_iff₀ d0).1 (Nat.floor_le (by positivity))
  have q : 3 * (⌊a / δ⌋₊ * (δ / r)) ≤ ε * a := by
    grw [← mul_div_assoc, hi, ← r1]; apply le_of_eq; field_simp
  have sc (i j) : (![skew δ r, (skew δ r).mirror] i).scale j = if j = i then δ else δ / r := by
    fin_cases i <;> fin_cases j <;> simp [d0, r0]
  have b := box ![skew δ r, (skew δ r).mirror] (ε * a) (fun i => by rw [sc, ite_eq_left rfl]; gcongr) fun i j n => by rwa [sc, ite_eq_right n]
  have small (i j) : (S.height j).Even (![S.prod s, 1] i) 0 (3 * (ε * a)) ε := by
    fin_cases i
    · exact (Height.block_of_tilt (S.over_prod s) p ((S.tilt_prod s j p.le).trans (Member.degree_le_total s j)) big).even (by nlinarith) (by linarith) le_rfl
    · exact Height.even_one _ (by positivity) e0.le
  have o (i) : (![S.prod s, 1] i).Over S.const ⊤ := by fin_cases i <;> simp
  refine ⟨fun i => _ * ![S.prod s, 1] i, ⟨fun i => (b.over i).mul (o i), fun i => ?_, fun {i j} n => ?_⟩, ?_⟩
  · have := ((((b.same i).block (b.over i)).shift a).even (t' := 3 * (ε * a)) ?_ (by linarith) le_rfl).mul (small i i) (b.over i) (o i) e1
    · exact (add_zero a ▸ this :).mono (by nlinarith) (by linarith)
    · rw [sc, ite_eq_left rfl, abs_of_nonpos (by linarith)]; nlinarith
  · simpa using (((b.other n).mono (by linarith) le_rfl).mul (small i j) (b.over i) (o i) e1).mono (t' := η * a) (η' := η) (by nlinarith) (by linarith)
  · simp [blocksOf, blocks, mul_right_comm _ (S.prod s)]

end RankTwoForms.Descent.Sides

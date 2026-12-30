import Gln.GaussianModel.FormsAsCovers.NearClass.Diagonal.Cover

noncomputable section
namespace FormsAsCovers.Near.Diagonal

section
open GaussianFoundations Rules Lin.Sub Sheaf Places Graphs Filter Topology MeasureTheory GaussianFoundations.Flow
open Grand (HasSize hasSize_perm)

variable {L : Lin} [World L] {E : L.Div} {δ v : ℝ} {I : Type}

def Jets.IsLevel (J : Jets L I) : Prop := ∀ v > 0, v ≤ 1 → ∀ η > 0, ∀ᶠ i in atTop, letI A := J.K i 0 ⊓ J.V v; (Bdl A ∧ ht A ≤ (v + η) * J.μ i) ∧ h0 ⊥ A (J.μ i) = 0

variable [Sheaves L] [Places L] [RegularDivisors L] {Z : GaussianFoundations.Flow} {c : GaussianFoundations.Curve L Z} [MovingDivisors c] [PurePlaces c] [Graphs c] [GraphHeights c] [GraphBoxes c]
  {α : Z → ℝ} (P : IsPole E c)

theorem IsPole.h0_wide {G : Rules.Factor c.square} (g : G.width = 1) (t : c.square.Diagonal δ α) (a : v ≤ 1) (w) : h0 ⊥ (G.K α ⊓ G.van (P.div v)) w = c.square.V α w v := by
  obtain ⟨F, b, d⟩ := c.square.exists_factor G.countable w
  replace d : Disjoint F.sites G.sites := by first | exact d | exact d.symm
  rw [← F.rk_Γ_T _ b, ← F.h0_K_T t.fin.1 b, ← P.rk_sections g a _, F.Γ_inf, G.Γ_inf, Factor.symm d t.fin.1, t.adj,
    F.Γ_eq (G.van _), G.Γ_eq (F.T w), inf_right_comm]

include P in
theorem IsPole.exists_level (σ : SiteDoubling) {R : I → L.Sub (Unit ⊕ Unit)} {δ d : I → ℝ} (h : ∀ r, Vanishing E (δ r) (d r) (R r)) (a : ∀ r, c.Alg (R r)) (o : ∀ r, On σ.Aᶜ (R r))
    {z : ℕ → Z} (zero : z 0 = 1) (pos : ∀ j, Z.pos (z j) = j) :
    ∃ J : Jets L I, J.IsLevel ∧ J.Valid σ (5 * δ ·) d ∧ J.Light ∧ J.In c.C.toClass c.Alg ∧ J.R = R ∧ ∀ i j, J.K i j = c.tr (z j) (J.K i 0) := by
  obtain ⟨F, one, sub, mono, serves⟩ := P.exists_on σ.infinite
  choose N const values big using fun r => serves (h r) (a r) (On.mono (o r) (by simpa))
  have s := F.copy_spec σ.g
  generalize F.copy σ.g = G at s
  have dis : Disjoint F.sites G.sites := σ.disjoint.mono (sub.trans σ.subset) (s.sites ▸ Set.image_mono (sub.trans σ.subset))
  have one' := s.width.trans one
  obtain ⟨θ, θ0, short⟩ := Metric.continuous_iff.1 Z.continuous_pos 1 _ one_half_pos
  obtain ⟨u, -, mem, lim⟩ := exists_seq_strictAnti_tendsto' θ0
  choose α t using fun i => (c.square.eventually_diagonal (mem i).1).exists
  have thin : Tendsto α atTop c.square.thin := c.square.hasBasis_thin.tendsto_right_iff.2 fun _ p => (lim.eventually_le_const p).mono fun i => (t i).mono
  obtain ⟨n, light⟩ := eventually_atTop.1 (thin.eventually (c.square.eventually_mass_le one_pos))
  obtain ⟨α, thin, t, light⟩ : ∃ α : ℕ → _, Tendsto α atTop c.square.thin ∧ (∀ i, ∃ u < θ, c.square.Diagonal u (α i)) ∧ ∀ i, mass (α i) ≤ 1 :=
    ⟨_, thin.comp (tendsto_add_atTop_nat n), fun _ => ⟨_, (mem _).2, t _⟩, fun _ => light _ (by simp)⟩
  choose u lt t using t
  let J : Jets L I := ⟨fun v => F.van (P.div v), fun i j => c.square.tr (z j) (F.K (α i)), fun i => F.Γ (G.K (α i)), R, N⟩
  have K (i) : J.K i 0 = F.K (α i) := by simpa only [J, zero] using c.square.tr_one (F.alg_K _)
  have μ (i) : J.μ i = mass (α i) := by
    have := F.rk_K (t i).thin.1
    rw [one, max_eq_left (by linarith [light i])] at this; rw [Jets.μ, K]; linarith
  have count {v w η} (a : 0 < v) (a' : v ≤ 1) (b : 0 < w) (b' : w ≤ 1) (p : 0 < η) :
      ∀ᶠ i in atTop, (w - mass (α i)) * (v - mass (α i)) - η * mass (α i) ≤ h0 ⊥ (G.K (α i) ⊓ G.van (P.div v)) w := by
    filter_upwards [thin.eventually ((c.square.eventually_diagonal p).and ((c.square.eventually_mass_le a).and (c.square.eventually_mass_le b)))] with i ⟨t, a, b⟩
    have := t.fin.le_V b (t.comass.trans_le a)
    rw [t.comass] at this; rw [P.h0_eq dis one one' t a' b']; linarith [t.E_le]
  have level : J.IsLevel := fun v p l η e => by
    filter_upwards [thin.eventually ((c.square.eventually_diagonal e).and (c.square.eventually_mass_le p))] with i ⟨t, m⟩
    have r := F.rk_van_K (P.div v) t.thin.1 le_rfl
    rw [F.T_width, one, P.sub_degree, min_eq_left l, max_eq_left (by linarith), inf_top_eq, inf_comm, one_mul] at r
    rw [μ, K]
    refine ⟨subbundle_of_h0_bound ((eventually_ge_atTop (mass (α i))).mono fun w k => ?_), (P.h0_wide one t l _).trans (c.square.V_of_le_mass t.fin.1 le_rfl _)⟩
    have := t.fin.le_V k (t.comass.trans_le m)
    change _ * rk (F.K _ ⊓ F.van _) - _ ≤ h0 ⊥ (F.K _ ⊓ F.van _) w
    rw [t.comass] at this; rw [P.h0_wide one t l, r]; linarith [t.E_le, sq_nonneg (mass (α i))]
  refine ⟨J, level, ⟨fun _ => F.on_van' sub, fun i => K i ▸ F.on_K' sub,
    fun i => F.on_Γ (sub.trans Set.subset_union_left) (G.on_K' (s.sites ▸ (Set.image_mono sub).trans Set.subset_union_right)), fun v w l => ?_, P.rk_van one,
    fun i => μ i ▸ (t i).mass_pos, ?_, fun i v n l => ?_, fun i => ?_, fun i δ p => ?_, fun {v w η} a a' b b' p => ?_,
    fun r => by simpa only [μ, K] using thin.eventually (values r), fun r v l => (big r v l).1, fun r v l => (big r v l).2⟩, fun v p l => ?_,
    ⟨fun _ => F.const_van _, fun _ _ => c.square.alg_tr _ (F.alg_K _), fun _ => F.const_Γ _, a, const⟩, rfl, fun i j => by rw [K]; rfl⟩
  · exact mono l
  · refine tendsto_order.2 ⟨fun _ l => .of_forall fun i => l.trans (μ i ▸ (t i).mass_pos), fun _ p => ?_⟩
    exact (thin.eventually (c.square.eventually_mass_le (half_pos p))).mono fun i l => by linarith [μ i]
  · obtain ⟨φ, p, m, -, e⟩ := IsPole.inf_cells (F := F) (t i).thin.1 (fun σ n => by simpa using short σ (((t i).thin.3 n).trans_lt (lt i))) pos n
    have k := F.rk_van_K (P.div v) p le_rfl
    rw [P.rk_van one, μ, max_le_iff] at l
    rw [F.T_width, one, P.sub_degree, max_eq_right (by linarith)] at k
    simpa [J, e] using k
  · change perm σ.g (F.Γ _) = F.Γ _
    rw [← s.Γ, s.K, ← perm_mul, σ.mul_self, perm_one, Factor.symm dis (t i).fin.1, (t i).adj, s.K]
  · obtain ⟨θ, q, k⟩ := F.values (G.alg_K (α i)) (by member) δ p
    simpa only [μ, K, ← s.K] using (thin.eventually (c.square.eventually_diagonal q)).mono fun _ t => k _ t.thin
  · filter_upwards [count a a' b b' p] with i l
    rw [← P.rk_sections one b' _, F.Γ_inf, F.Γ_eq (G.van _), inf_assoc, inf_comm] at l
    rw [μ, excess_eq_rank_sub_rank_inf₂]; simp only [J, ← s.van]
    rw [(F.indep' (A := G.van _) (B := F.van _)).rk_inf, P.rk_van one, P.rk_van one', min_eq_left a', min_eq_left b', max_eq_left a.le, max_eq_left b.le]
    nlinarith [sq_nonneg (mass (α i))]
  · replace p : (0 : ℝ) < v := mod_cast p
    replace l : (v : ℝ) ≤ 1 := mod_cast l
    filter_upwards [count p l one_pos le_rfl p, thin.eventually (c.square.eventually_mass_le p)] with i k m
    have r := F.rk_van_K (P.div v) (t i).thin.1 le_rfl
    rw [F.T_width, one, P.sub_degree, min_eq_left l, max_eq_left (by linarith), inf_top_eq, inf_comm] at r
    rw [s.K, s.van, ← Hom.map_inf, h0_perm'] at k
    rw [μ, K]; change HasSize (F.K _ ⊓ F.van _) _ _
    generalize F.K _ ⊓ F.van _ = A at *
    rw [h0_eq_peak] at k
    have b := subbundle_peak A 1; have le := peak_le A 1
    exact ⟨_, b, by nlinarith [rk_mono le, sq_nonneg (mass (α i))], by rw [dist_of_le le]; nlinarith [Degrees.ht_nonneg b, sq_nonneg (mass (α i))]⟩

end

open GaussianFoundations GaussianFoundations.Galois Maass Grand Filter Topology Powers Powers.Cover
open FormsAsCovers.Graph.Base (HasZeros HasDivisor)

variable {L L' : Lin} [World L] [World L'] [Sheaves L'] [Places L'] {Z : GaussianFoundations.Flow} {I : Type} {E : L.Div}

theorem eventually_jets [Sheaves L] [Places L] [Integers.Large L] [Countable I] {Θ : Integers.Theta L} {N : Integers.Cover Θ Z} (R : Integers.Realisation N L') (p : 0 ≤ E) (e : ddeg E = 1)
    (rat : ∀ t > (0 : ℝ), ∀ δ > 0, ∃ x : Auto L, HasZeros δ (t • E) x ∧ N.field x.1.graph) (σ : SiteDoubling) {X : I → L.Sub (Unit ⊕ Unit)} {δ d : I → ℝ}
    (h : ∀ r, Vanishing E (δ r) (d r) (X r)) (m : ∀ r, N.field (X r)) (o : ∀ r, On σ.Aᶜ (X r)) {z : ℕ → Z} (zero : z 0 = 1) (pos : ∀ j, Z.pos (z j) = j) :
    ∃ J' : Jets L' I, J'.IsLevel ∧ J'.In R.curve.C.toClass R.curve.Alg ∧ ∀ᶠ f : Copy L' L in R.ext.copies, ∃ J : Jets L I, (J.V = (f <| J'.V ·) ∧ J.K = (f <| J'.K · ·)) ∧
      J.Valid σ (5 * δ ·) d ∧ J.Light ∧ J.In Neutral N.field.toClass ∧ J.R = X ∧ ∀ i j, J.K i j = N.act (z j) (J.K i 0) := by
  have P : IsPole (R.ext.div E) R.curve := ⟨R.ext.div_nonneg p, (R.ext.divisorDegree_div _).trans e, fun t n => by
    obtain rfl | n := n.eq_or_lt
    · simpa using R.curve.C.regularLaws.zero
    refine R.curve.C.regularLaws.closed ((Places.integrable_order _).smul t) fun ε e => ?_
    obtain ⟨δ, pos, med⟩ := Period.Fast.exists_median (R.ext.div_nonneg p) n.le e
    obtain ⟨x, z, m⟩ := rat t n δ pos
    obtain ⟨A, a, d⟩ := Metric.mem_closure_iff.1 (R.alg m) δ pos
    have q := med (map_smul R.ext.div t E ▸ Period.Fast.hasZeros_ext z R.ext) (R.curve.isBundle_of_expr a) (by rwa [Grand.Auto.graph_hom])
    exact ⟨_, R.curve.C.regularLaws.quantile ⟨_, _, A, .snd, R.curve.reg_of_alg (R.curve.alg_of_expr a), R.curve.isBundle_of_expr a, rfl⟩ q.1, by simpa [abs_sub_comm] using q.2⟩⟩
  obtain ⟨J, level, valid, light, mem, eR, eK⟩ := P.exists_level σ (fun r => (h r).ext R.ext) (R.alg <| m ·) (fun r => R.ext.toFieldEmbedding.on (o r)) zero pos
  have cont : Continuous J.V := (LipschitzWith.mk_one fun v w => by
    wlog l : v ≤ w generalizing v w
    · simpa only [dist_comm] using this w v (le_of_not_ge l)
    rw [dist_of_le (valid.mono l), valid.rk_V, valid.rk_V, Real.dist_eq]; grind).continuous
  have size (Y : L'.Sub Unit) (s) : ∀ᶠ f : Copy L' L in R.ext.copies, HasSize Y s s → HasSize (f Y) s s := eventually_imp_distrib_left.2 fun ⟨B, b, l, k⟩ => by
    filter_upwards [R.ext.eventually_dom B, R.ext.eventually_dom Y] with f x y using ⟨f B, (f.ht_le x b).1, (f.ht_le x b).2.trans l, (f.emb.dist_eq x y).trans_le k⟩
  refine ⟨J, level, mem, ((R.ext.eventually_forall_dom cont).and <|
    (eventually_countable_forall.2 fun i => eventually_countable_forall.2 fun j =>
      (R.ext.eventually_dom (J.K i j)).and (Eventually.and (R.alg_le_above (mem.K i j)) (R.eventually_tr (mem.K i 0) (z j)))).and <|
    (eventually_countable_forall.2 (R.ext.eventually_dom <| J.D ·)).and <|
    (eventually_countable_forall.2 fun r => (R.ext.eventually_dom (J.N r)).and ((R.ext.eventually_dom (J.R r)).and (R.ext.eventually_fix (X r)))).and <|
    eventually_countable_forall.2 fun t : ℚ => eventually_countable_forall.2 fun i => size (J.K i 0 ⊓ J.V t) (2 * t * J.μ i)).mono fun f ⟨V, K, D, N', size⟩ => ?_⟩
  have const {ι : Type} [Finite ι] {Y : L'.Sub ι} (d : f.dom Y) (c : R.curve.C Y) := f.neutral d (R.curve.C.neutral c)
  refine ⟨J.map (A := ⟨f.dom, f.closed, f.dom_perm⟩) ⟨f.emb, f.map_perm⟩, ⟨rfl, rfl⟩, valid.map (A := ⟨f.dom, f.closed, f.dom_perm⟩) ⟨V, (K · · |>.1), D, (N' · |>.2.1), (N' · |>.1)⟩ ⟨f.emb, f.map_perm⟩, fun t p l => (light t p l).mono fun i k => ?_,
    ⟨fun _ => const (V _) (mem.V _), (K · · |>.2.1), fun _ => const (D _) (mem.D _), fun r => ?_, fun _ => const (N' _).1 (mem.N _)⟩,
    funext fun r => (congrArg (f ·) (congrFun eR r)).trans (N' r).2.2, fun i j => (congrArg (f ·) (eK i j)).trans (K i j).2.2⟩
  · change HasSize (f _ ⊓ f _) (_ * (1 - rk (f _))) (_ * (1 - rk (f _)))
    rw [f.emb.rk_eq (K i 0).1, ← f.emb.map_inf (K i 0).1 (V t)]; exact size t i k
  · change N.field (f (J.R r))
    rw [eR, (N' r).2.2]; exact m r

variable [Arith L]
open GaussianFoundations.Laurent

theorem eventually_polys {N : Integers.Cover (thetaCode L) Z} (R : Integers.Realisation N L') (𝓣 : (CoverField.of N).Two) (σ : SiteDoubling) {Y} (c : Y.Countable) :
    ∃ J : Jets L' (Listed (.of N) σ Y), J.IsLevel ∧ J.In R.curve.C.toClass R.curve.Alg ∧ ∀ᶠ f : Copy L' L in R.ext.copies, ∃ P : Polys (.of N) σ Y,
      (∀ v, (CoverField.of N).incl (P.J.V v) = f (J.V v)) ∧ ∀ i, (CoverField.of N).incl (P.J.K i 0) = f (J.K i 0) := by
  have : Countable (Listed (.of N) σ Y) := 
    have := c.to_subtype
    Function.Injective.countable (f := fun r => ((⟨r.1.1, r.2.1⟩ : Y), r.1.2)) fun _ _ e => Subtype.ext (by simpa [Prod.ext_iff] using e)
  obtain ⟨z, zero, act⟩ : ∃ z : ℕ → Z, z 0 = 1 ∧ ∀ j, Z.pos (z j) = j ∧ ∀ {X : L.Sub Unit}, N.field X → N.act (z j) X = frob L j X := by
    choose z pos e using fun j : ℕ => (exists_act_frob N j).2
    exact ⟨fun | 0 => 1 | j + 1 => z (j + 1), rfl, fun
      | 0 => ⟨by simp, fun m => by
        have := congrArg ((CoverField.of N).incl ·) ((CoverField.of N).flow_zero ((CoverField.of N).field.toLin ‹_›))
        rw [CoverField.incl_flow, (CoverField.of N).field.incl_toLin m] at this
        rw [N.act.one_apply m, Nat.cast_zero, this]⟩
      | _ + 1 => ⟨pos _, e _⟩⟩
  obtain ⟨J', level, mem, most⟩ := eventually_jets (I := Listed (.of N) σ Y) R (E := pole L) (by simpa using (hasDivisor (L := L) one_pos).choose_spec.nonneg) ddeg_pole_eq_one
    (fun t p δ q => let ⟨_, h⟩ := (eventually_zeros 𝓣 p q).exists; ⟨_, h, by rw [Grand.Auto.graph_hom]; exact N.field.incl_mem _⟩) σ (·.2.2.2) (fun _ => N.field.incl_mem _)
    (fun r => SitedFieldEmbedding.on _ (Op.lies_iff.1 (r.2.2.1.mono (by simpa using σ.subset)))) zero (act · |>.1)
  refine ⟨J', level, mem, most.mono fun f ⟨J, same, valid, light, mem, eR, eK⟩ => ?_⟩
  have le {ι : Type} [Finite ι] {X : L.Sub ι} (n : Neutral X) : N.field X := (CoverField.of N).constants_le n
  have inv {ι : Type} [Finite ι] {X : L.Sub ι} (m : N.field X) : (CoverField.of N).incl ((CoverField.of N).field.toLin X) = X := N.field.incl_toLin m
  have const {ι : Type} [Finite ι] {X : L.Sub ι} (n : Neutral X) := (CoverField.of N).consts_iff.2 ((inv (le n)).symm ▸ n)
  refine ⟨⟨_, valid.map (A := (CoverField.of N).field) ⟨(le <| mem.V ·), mem.K, (le <| mem.D ·), mem.R, (le <| mem.N ·)⟩ (SubField.toLin _),
    fun t p l => (light t p l).mono fun i k => ?_, ⟨(const <| mem.V ·), fun _ _ => trivial, (const <| mem.D ·), fun _ => trivial, (const <| mem.N ·)⟩,
    fun r => (CoverField.of N).incl.isometry.injective ((inv (mem.R r)).trans (congrFun eR r)), fun i j => (CoverField.of N).incl.isometry.injective ?_⟩,
    fun v => (inv (le (mem.V v))).trans (congrFun same.1 v), fun i => (inv (mem.K i 0)).trans (congrFun₂ same.2 i 0)⟩
  · rwa [Jets.μ, ← inv (mem.K i 0), ← inv (le (mem.V t))] at k
  · dsimp only
    rw [CoverField.incl_flow, inv (mem.K ..), inv (mem.K ..), eK, (act j).2 (mem.K ..)]

end FormsAsCovers.Near.Diagonal

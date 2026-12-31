import Gln.GaussianModel.FormsAsCovers.NearClass.Diagonal.Curve
import Gln.GaussianModel.FormsAsCovers.Period.Places.Transfer
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.RankOneUnits.RankOneMatrixValues
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Cover.Factor

noncomputable section
namespace FormsAsCovers.Near.Diagonal
open GaussianFoundations GaussianFoundations.Galois Maass Grand Filter Topology Powers Powers.Cover
open FormsAsCovers.Graph.Base (HasZeros HasDivisor)
variable {L : Lin} [World L] {Z : GaussianFoundations.Flow} {I : Type} {E : L.Div} {δ d : ℝ}

theorem Vanishing.ext {L' : Lin} [World L'] {R} (h : Vanishing E δ d R) (φ : Ext L L') : Vanishing (φ.div E) δ d (φ R) :=
  let ⟨B, b, l, k⟩ := h.size
  ⟨h.1, h.2, by simpa using h.3, ⟨φ B, φ.bdl_iff.2 b, (φ.ht_eq b).trans_le l, by simpa using k⟩, by rw [← map_smul, φ.lenAt_eq]; exact h.5⟩

theorem Vanishing.of_zeros {x : Auto L} (h : HasZeros (δ ^ 2) (d • E) x) (e : ddeg E = 1) (a : δ ∈ Set.Ioc 0 1) (b : d ∈ Set.Icc 0 1) : Vanishing E δ d x.1.graph := by
  have : δ ^ 2 * d ≤ δ := by grw [b.2]; nlinarith [a.1, a.2]
  exact ⟨a, b, by simp, h.1.mono (by simp [e]; linarith) le_rfl, h.2.trans (by simpa [e])⟩

theorem exists_jets [Sheaves L] [Places L] [Integers.Large L] [Countable I] {Θ : Integers.Theta L} (N : Integers.Cover Θ Z) (p : 0 ≤ E) (e : ddeg E = 1)
    (rat : ∀ t > (0 : ℝ), ∀ δ > 0, ∃ x : Auto L, HasZeros δ (t • E) x ∧ N.field x.1.graph) (σ : SiteDoubling) {X : I → L.Sub (Unit ⊕ Unit)} {δ d : I → ℝ}
    (h : ∀ r, Vanishing E (δ r) (d r) (X r)) (m : ∀ r, N.field (X r)) (o : ∀ r, On σ.Aᶜ (X r)) {z : ℕ → Z} (zero : z 0 = 1) (pos : ∀ j, Z.pos (z j) = j) :
    ∃ J : Jets L I, J.Valid σ (5 * δ ·) d ∧ J.Light ∧ J.In Neutral N.field.toClass ∧ J.R = X ∧ ∀ i j, J.K i j = N.act (z j) (J.K i 0) := by
  obtain ⟨L', _, _, _, ⟨R⟩⟩ := Integers.CoversAreCurves.out N
  have P : IsPole (R.ext.div E) R.curve := ⟨R.ext.div_nonneg p, (R.ext.divisorDegree_div _).trans e, fun t n => by
    obtain rfl | n := n.eq_or_lt
    · simpa using R.curve.C.regularLaws.zero
    refine R.curve.C.regularLaws.closed ((Places.integrable_order _).smul t) fun ε e => ?_
    obtain ⟨δ, pos, med⟩ := Period.Fast.exists_median (R.ext.div_nonneg p) n.le e
    obtain ⟨x, z, m⟩ := rat t n δ pos
    obtain ⟨A, a, d⟩ := Metric.mem_closure_iff.1 (R.alg m) δ pos
    have q := med (map_smul R.ext.div t E ▸ Period.Fast.hasZeros_ext z R.ext) (R.curve.isBundle_of_expr a) (by rwa [Grand.Auto.graph_hom])
    exact ⟨_, R.curve.C.regularLaws.quantile ⟨_, _, A, .snd, R.curve.reg_of_alg (R.curve.alg_of_expr a), R.curve.isBundle_of_expr a, rfl⟩ q.1, by simpa [abs_sub_comm] using q.2⟩⟩
  obtain ⟨J, valid, light, mem, eR, eK⟩ := P.exists_jets σ (fun r => (h r).ext R.ext) (R.alg <| m ·) (fun r => R.ext.toFieldEmbedding.on (o r)) zero pos
  have := R.ext.neBot_copies R.keeps R.swaps
  have cont : Continuous J.V := (LipschitzWith.mk_one fun v w => by
    wlog l : v ≤ w generalizing v w
    · simpa only [dist_comm] using this w v (le_of_not_ge l)
    rw [dist_of_le (valid.mono l), valid.rk_V, valid.rk_V, Real.dist_eq]; grind).continuous
  have size (Y : L'.Sub Unit) (s) : ∀ᶠ f : Copy L' L in R.ext.copies, HasSize Y s s → HasSize (f Y) s s := eventually_imp_distrib_left.2 fun ⟨B, b, l, k⟩ => by
    filter_upwards [R.ext.eventually_dom B, R.ext.eventually_dom Y] with f x y using ⟨f B, (f.ht_le x b).1, (f.ht_le x b).2.trans l, (f.emb.dist_eq x y).trans_le k⟩
  obtain ⟨f, V, K, D, N', size⟩ := ((R.ext.eventually_forall_dom cont).and <|
    (eventually_countable_forall.2 fun i => eventually_countable_forall.2 fun j =>
      (R.ext.eventually_dom (J.K i j)).and (Eventually.and (R.alg_le_above (mem.K i j)) (R.eventually_tr (mem.K i 0) (z j)))).and <|
    (eventually_countable_forall.2 (R.ext.eventually_dom <| J.D ·)).and <|
    (eventually_countable_forall.2 fun r => (R.ext.eventually_dom (J.N r)).and ((R.ext.eventually_dom (J.R r)).and (R.ext.eventually_fix (X r)))).and <|
    eventually_countable_forall.2 fun t : ℚ => eventually_countable_forall.2 fun i => size (J.K i 0 ⊓ J.V t) (2 * t * J.μ i)).exists
  have const {ι : Type} [Finite ι] {Y : L'.Sub ι} (d : f.dom Y) (c : R.curve.C Y) := f.neutral d (R.curve.C.neutral c)
  refine ⟨_, valid.map (A := ⟨f.dom, f.closed, f.dom_perm⟩) ⟨V, (K · · |>.1), D, (N' · |>.2.1), (N' · |>.1)⟩ ⟨f.emb, f.map_perm⟩, fun t p l => (light t p l).mono fun i k => ?_,
    ⟨fun _ => const (V _) (mem.V _), (K · · |>.2.1), fun _ => const (D _) (mem.D _), fun r => ?_, fun _ => const (N' _).1 (mem.N _)⟩,
    funext fun r => (congrArg (f ·) (congrFun eR r)).trans (N' r).2.2, fun i j => (congrArg (f ·) (eK i j)).trans (K i j).2.2⟩
  · change HasSize (f _ ⊓ f _) (_ * (1 - rk (f _))) (_ * (1 - rk (f _)))
    rw [f.emb.rk_eq (K i 0).1, ← f.emb.map_inf (K i 0).1 (V t)]; exact size t i k
  · change N.field (f (J.R r))
    rw [eR, (N' r).2.2]; exact m r

variable [Arith L]

variable (L) in
theorem exists_pole : ∃ (κ : ℝ) (E E' : L.Div), 0 < κ ∧ ddeg E = 1 ∧ ∀ t > 0, HasDivisor (numPow (matrices L) 2 (t * κ)) (t • E) (t • E') := by
  obtain ⟨E, E', h⟩ : ∃ E E' : L.Div, ∀ t > 0, HasDivisor (numPow (matrices L) 2 t) (t • E) (t • E') := ⟨_, _, fun t p => by
    have e : FarCycle.numAt (matrices L) (Rat.castHom _) 2 t = numPow (matrices L) 2 t := congrArg (number _) (funext fun _ => by simp [FarCycle.powAt, powSeq])
    exact e ▸ Graph.Base.hasDivisor_numAt (Rat.castHom _) two_ne_zero (Graph.Base.isRound _) p⟩
  have pos : 0 < ddeg E := by
    have := (h 1 one_pos).size.tiltHt_le zero_le_one
    rw [← InvertibleMatrixClass.tilt_matrixClass, ← two, (isRay_two L).tilt _ zero_le_one, one_smul] at this
    exact lt_of_lt_of_le (by positivity) (this.trans_eq (by simp))
  exact ⟨(ddeg E)⁻¹, (ddeg E)⁻¹ • E, (ddeg E)⁻¹ • E', by positivity, by simp [pos.ne'], fun t p => by simpa only [smul_smul] using h _ (by positivity)⟩

variable (L) in
def scale : ℝ := (exists_pole L).choose

variable (L) in
def pole : L.Div := (exists_pole L).choose_spec.choose

theorem scale_pos : 0 < scale L := (exists_pole L).choose_spec.choose_spec.choose_spec.1

theorem ddeg_pole_eq_one : ddeg (pole L) = 1 := (exists_pole L).choose_spec.choose_spec.choose_spec.2.1

theorem hasDivisor (p : 0 < d) : ∃ E, HasDivisor (numPow (matrices L) 2 (d * scale L)) (d • pole L) E := ⟨_, (exists_pole L).choose_spec.choose_spec.choose_spec.2.2 d p⟩

theorem exists_zeros (p : 0 < d) (q : 0 < δ) : ∃ ε > 0, ∀ x : Auto L, disc (matrixClass x) (two L (d * scale L)) ≤ ε → HasZeros δ (d • pole L) x := by
  obtain ⟨E, h⟩ := hasDivisor (L := L) p
  refine ⟨min (δ / 7 * d) (δ / 7), by positivity, fun x l => ?_⟩
  rw [disc, two, div_eq_inv_mul, ← matrixClass_inv, ← matrixClass_mul_of_indep ⟨∅, h.inv.scalar, by simpa using on_univ _⟩, InvertibleMatrixClass.tilt_matrixClass] at l
  simpa [mul_div_cancel₀] using h.hasZeros (ε := δ / 7) ((hasSize_tiltHt one_pos l).mono (by simp [ddeg_pole_eq_one]) (by simp))

open GaussianFoundations.Laurent

variable (F : CoverField L) (σ : SiteDoubling) (Y : Set (Op F.lin))

abbrev Listed := {r : Op F.lin × ℚ × ℚ // r.1 ∈ Y ∧ Lies σ.Sᶜ r.1 ∧ Vanishing (pole L) r.2.1 r.2.2 (F.incl r.1.graph)}

structure Polys extends J : Jets F.lin (Listed F σ Y) where
  valid : J.Valid σ (5 * ·.1.2.1) (·.1.2.2)
  light : (J.map (F.incl.toPartialFieldEmb ⊤)).Light
  const : J.In F.consts.toClass ⊤
  graph (r) : J.R r = r.1.1.graph
  flow (i j : ℕ) : J.K i j = F.flow j (J.K i 0)

variable {F σ Y}

theorem eventually_zeros (𝓣 : F.Two) (p : 0 < d) (q : 0 < δ) :
    ∀ᶠ i in atTop, HasZeros δ (d • pole L) (Grand.Auto.hom F.incl.toHom (InvertibleMatrixClass.emb (F.flow (d * scale L).log) (𝓣.x i)).rep) := by
  obtain ⟨ε, z, h⟩ := exists_zeros (L := L) p q
  refine ((𝓣.tendsto (d * scale L).log).eventually_le_const z).mono fun i l => h _ ?_
  rwa [Real.exp_log (mul_pos p scale_pos), ← InvertibleMatrixClass.matrixClass_rep (InvertibleMatrixClass.emb (F.flow _) _), InvertibleMatrixClass.emb_eq _ (Grand.Auto.graph_hom F.incl.toHom _).symm] at l

theorem nonempty_polys (N : Integers.Cover (thetaCode L) Z) (𝓣 : (CoverField.of N).Two) (σ : SiteDoubling) {Y} (c : Y.Countable) : Nonempty (Polys (.of N) σ Y) := by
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
  obtain ⟨J, valid, light, mem, eR, eK⟩ := exists_jets (I := Listed (.of N) σ Y) N (E := pole L) (by simpa using (hasDivisor (L := L) one_pos).choose_spec.nonneg) ddeg_pole_eq_one
    (fun t p δ q => let ⟨_, h⟩ := (eventually_zeros 𝓣 p q).exists; ⟨_, h, by rw [Grand.Auto.graph_hom]; exact N.field.incl_mem _⟩) σ (·.2.2.2) (fun _ => N.field.incl_mem _)
    (fun r => SitedFieldEmbedding.on _ (Op.lies_iff.1 (r.2.2.1.mono (by simpa using σ.subset)))) zero (act · |>.1)
  have le {ι : Type} [Finite ι] {X : L.Sub ι} (n : Neutral X) : N.field X := (CoverField.of N).constants_le n
  have inv {ι : Type} [Finite ι] {X : L.Sub ι} (m : N.field X) : (CoverField.of N).incl ((CoverField.of N).field.toLin X) = X := N.field.incl_toLin m
  have const {ι : Type} [Finite ι] {X : L.Sub ι} (n : Neutral X) := (CoverField.of N).consts_iff.2 ((inv (le n)).symm ▸ n)
  refine ⟨_, valid.map (A := (CoverField.of N).field) ⟨(le <| mem.V ·), mem.K, (le <| mem.D ·), mem.R, (le <| mem.N ·)⟩ (SubField.toLin _),
    fun t p l => (light t p l).mono fun i k => ?_, ⟨(const <| mem.V ·), fun _ _ => trivial, (const <| mem.D ·), fun _ => trivial, (const <| mem.N ·)⟩,
    fun r => (CoverField.of N).incl.isometry.injective ((inv (mem.R r)).trans (congrFun eR r)), fun i j => (CoverField.of N).incl.isometry.injective ?_⟩
  · rwa [Jets.μ, ← inv (mem.K i 0), ← inv (le (mem.V t))] at k
  · dsimp only
    rw [CoverField.incl_flow, inv (mem.K ..), inv (mem.K ..), eK, (act j).2 (mem.K ..)]

end FormsAsCovers.Near.Diagonal

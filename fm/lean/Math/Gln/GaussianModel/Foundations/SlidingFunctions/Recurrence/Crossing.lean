import Gln.GaussianModel.Foundations.Motives.GaloisCurves.Codes
import Gln.GaussianModel.Foundations.Motives.FlagCodes.CodeOrbits
import Gln.GaussianModel.Foundations.Motives.Averages.Main
import Gln.GaussianModel.Foundations.Motives.Reductions.Reductions

noncomputable section
namespace GaussianFoundations.SlidingFunctions.RecurrentFamily
open Lin.Sub Filter Topology Set Galois Rules MeasureTheory GaussianFoundations.Integers GaussianFoundations.Motives
open Arms (probably probably_iff probably_of_ae move)
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z Z' : Flow} {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ]
  (D : PrimeDivisors L Nat.Primes) {ε h : ℝ}

variable (Z) in
def large : Filter ((Nat.Primes × Z) × L.Place) := probably (cofinite.comap Prod.fst) (placesOver D ·.1)

abbrev deep (h : ℝ) (x : (Nat.Primes × Z) × L.Place) : ℝ := h * Real.log x.1.1 * Z.exp x.1.2 * D.ord x.1.1 x.2

theorem large_liesOver : ∀ᶠ x in large Z D, LiesOver D x.1.1 x.2 := probably_of_ae (.of_forall fun i => ae_liesOver D i.1)

theorem deep_mono (x : (Nat.Primes × Z) × L.Place) : Monotone (deep D · x) := fun _ _ _ => by
  have := Places.order_nonneg (D.div x.1.1) x.2; have := Z.exp_pos x.1.2
  simp only [deep]; gcongr

variable {D} in
theorem deep_pos {x : (Nat.Primes × Z) × L.Place} (p : 0 < h) (o : LiesOver D x.1.1 x.2) : 0 < deep D h x :=
  mul_pos (mul_pos (mul_pos p (log_prime_pos _)) (Z.exp_pos _)) o.pos

variable {Θ : GaussianFoundations.Integers.Theta L} (N : Cover Θ Z) (θ : PrimePlace L → Z)

def Agrees (X : L.Sub ι) : Prop :=
  ∀ ε > 0, ∃ h > 0, ∀ᶠ x in large Z D, locDist x.2 (deep D h x) (N.act x.1.2 X) (N.act (x.1.2 * θ (x.1.1, x.2)) X) ≤ ε

variable [HasCopies L]

theorem large_sup {X Y : L.Sub ι} (x : N.field X) (y : N.field Y) (e : 0 < ε) (p : 0 < h) : ∀ᶠ x in large Z D,
    rk (N.act x.1.2 X ⊔ N.act x.1.2 Y) - rk (redAt x.2 (deep D h x) (N.act x.1.2 X) ⊔ redAt x.2 (deep D h x) (N.act x.1.2 Y)) ≤ ε := by
  replace e : 0 < ε / 5 := by positivity
  obtain ⟨A, a, dA, C, hA⟩ := Twist.exists_finiteHeight N x e
  obtain ⟨B, b, dB, C', hB⟩ := Twist.exists_finiteHeight N y e
  refine probably_iff.2 fun c q => ((((tendsto_log_prime.const_mul_atTop p).const_div_atTop ((C + C') / (ε / 5))).eventually_le_const q).comap _).mono
    fun ⟨r, z⟩ l => ?_
  have := Z.exp_pos z; have := log_prime_pos r
  have k := ((cost_lengthBound_sup (hA z).1 (hB z).1).le (K := (C + C') * Z.exp z) (by
    linarith [(hA z).2, (hB z).2, ht_nonneg (Bdl.inf (hA z).1 (hB z).1), ht_nonneg (Bdl.sup (hA z).1 (hB z).1)])).measure_le D e r
      (Δ := h * Real.log r * Z.exp z) (by positivity)
  refine (ofReal_measureReal (by finiteness)).ge.trans (ENNReal.ofReal_le_ofReal (le_trans ?_ ((k.trans_eq (by field_simp)).trans l)))
  refine measureReal_mono fun v (m : ¬_) => ⟨_, le_rfl, ?_⟩
  let d := h * Real.log r * Z.exp z * D.ord r v
  have u := (abs_rk_sub_le _ _).trans (dist_sup_sup (N.act z X) (N.act z Y) (N.act z A) (N.act z B))
  have w := (abs_rk_sub_le _ _).trans ((dist_sup_sup ..).trans
    (add_le_add ((redAt v d).dist_le (N.act z X) (N.act z A)) ((redAt v d).dist_le (N.act z Y) (N.act z B))))
  rw [PartialRankEmbedding.dist_eq _ x a, PartialRankEmbedding.dist_eq _ y b, abs_le] at u w
  dsimp only [deep, d] at m w; linarith!

variable {D N θ} in
theorem Agrees.step {X Y : L.Sub ι} {U V : L.Sub κ} {B : L.Sub μ} (x : Agrees D N θ X) (y : Agrees D N θ Y) (u : N.field U) (w : N.field V)
    (H : ∀ z v, RegularPlace v → ∀ a > 0, ∀ u, locDist v a (N.act z B) (N.act u B) ≤ 2 * (locDist v a (N.act z X) (N.act u X) +
      locDist v a (N.act z Y) (N.act u Y) + (rk (N.act z U ⊔ N.act z V) - rk (redAt v a (N.act z U) ⊔ redAt v a (N.act z V))))) :
    Agrees D N θ B := fun ε e => by
  replace e : 0 < ε / 6 := by positivity
  obtain ⟨h, p, x⟩ := x _ e
  obtain ⟨k, q, y⟩ := y _ e
  refine ⟨min h k, lt_min p q, ?_⟩
  filter_upwards [x, y, large_sup D N u w e (lt_min p q), large_liesOver D] with ω a b c o
  replace a := (monotone_locDist _ _ _ (deep_mono D ω (min_le_left h k))).trans a
  replace b := (monotone_locDist _ _ _ (deep_mono D ω (min_le_right h k))).trans b
  exact (H _ _ o.regular _ (deep_pos (lt_min p q) o) _).trans (by linarith)

def agreeing : SubField L where
  Mem X := N.field X ∧ Agrees D N θ X
  top := ⟨by simp, fun ε e => ⟨1, one_pos, .of_forall fun x => (locDist_le ..).trans (by simp [e.le])⟩⟩
  inf {_ _ X Y} x y := ⟨N.field.inf x.1 y.1, x.2.step y.2 x.1 y.1 fun z v reg a p u => by
    have r : rk (redAt v a (N.act z (X ⊓ Y))) = rk (redAt v a (N.act u (X ⊓ Y))) := by simp only [Spec.rk_eq, PartialRankEmbedding.rk_eq _ (N.field.inf x.1 y.1)]
    simp only [reg.locDist_eq p]
    rw [dist_comm, dist_eq_two_mul_excess, r, add_sub_cancel_right, PHom.map_inf _ x.1 y.1, PHom.map_inf _ x.1 y.1]
    grw [(redAt v a).inf_le (N.act u X), excess_le_dist₂, dist_triangle_left _ _ (redAt v a (N.act z X) ⊓ redAt v a (N.act z Y)), dist_inf_inf, dist_inf_redAt]
    simp⟩
  map {_ _ _ _ f X} x := ⟨N.field.map x.1, x.2.step x.2 x.1 (V := ker f) (N.field.comap N.field.bot) fun z v reg a p u => by
    have r : rk (redAt v a (N.act z (X.map f))) = rk (redAt v a (N.act u (X.map f))) := by simp only [Spec.rk_eq, PartialRankEmbedding.rk_eq _ (N.field.map x.1)]
    simp only [reg.locDist_eq p]
    rw [dist_eq_two_mul_excess, r, add_sub_cancel_right, PHom.map_map _ f x.1, PHom.map_map _ f x.1]
    grw [← (redAt v a).map_le (N.act u X), excess_le_dist₂, dist_triangle_left _ _ ((redAt v a (N.act z X)).map f), dist_map_le]
    rw [N.act.const (X := ker f) z (Neutral.comap Neutral.bot), ← rk_map_sub_eq, dist_of_le ((redAt v a).map_le (N.act z X) f), Spec.rk_eq]
    linarith [dist_nonneg (x := redAt v a (N.act z X)) (y := redAt v a (N.act u X))]⟩
  comap {_ _ _ _ f X} x := ⟨N.field.comap x.1, x.2.step x.2 (U := .map f ⊤) (N.field.map N.field.top) x.1 fun z v reg a p u => by
    have r : rk (redAt v a (N.act z (X.comap f))) = rk (redAt v a (N.act u (X.comap f))) := by simp only [Spec.rk_eq, PartialRankEmbedding.rk_eq _ (N.field.comap x.1)]
    simp only [reg.locDist_eq p]
    rw [dist_comm, dist_eq_two_mul_excess, r, add_sub_cancel_right, PHom.map_comap _ f x.1, PHom.map_comap _ f x.1]
    grw [(redAt v a).comap_le (N.act u X), excess_le_dist₂, dist_triangle_left _ _ ((redAt v a (N.act z X)).comap f), dist_comap_le]
    rw [dist_comm (Lin.Sub.comap ..), dist_of_le ((redAt v a).comap_le (N.act z X) f), N.act.const (X := .map f ⊤) z (Neutral.map Neutral.top),
      redAt_map (v := v) (a := a) f Neutral.top]
    simp only [Spec.rk_eq, rk_comap, exc, Lax.map_top]
    linarith [dist_nonneg (x := redAt v a (N.act z X)) (y := redAt v a (N.act u X))]⟩
  closed ι _ := isClosed_of_closure_subset fun X m => by
    have x : N.field X := closure_minimal (fun _ h => h.1) (N.field.closed ι) m
    refine ⟨x, fun ε e => ?_⟩
    replace e : 0 < ε / 3 := by positivity
    obtain ⟨Y, y, d⟩ := Metric.mem_closure_iff.1 m _ e
    refine (y.2 _ e).imp fun h k => ⟨k.1, k.2.mono fun ω l => (locDist_le_add _ _ _ _ _ _).trans ((add_le_add l le_rfl).trans ?_)⟩
    simp only [PartialRankEmbedding.dist_eq _ x y.1]; linarith
  perm_mem g X x := ⟨N.field.perm_mem g x.1, by simpa only [Agrees, PartialFieldEmb.map_perm _ g x.1, locDist_perm] using x.2⟩

variable {D N} {F : Frobenii D} (T : Motives.Tower F N.act)

theorem agreeing_K (q : Onto Z Z') (lie) {α} {w : ℕ} (o : IsOpenProfile α) (k : ∀ z, 0 < α z → -1 ≤ Z'.pos z ∧ α z = 1) (m : mass α < w) :
    agreeing D N T.frob ((T.curve q lie).K w α) := by
  have i : GaloisCurveConstruction.Inside N.act q (T.curve q lie) := ⟨T.mem_K q lie, T.act_K q lie⟩
  have e := T.frob_curve q lie
  generalize T.curve q lie = C at *
  refine ⟨i.mem .., fun ε p => ?_⟩
  obtain ⟨δ, l, d, d'⟩ := ((nhdsWithin_le_nhds (ContinuousAt.eventually_lt (f := fun δ => (1 + δ) * mass α) (g := fun _ => (w : ℝ)) (by fun_prop) (by fun_prop)
    (by simpa)) |> Eventually.and) (Ioo_mem_nhdsGT (half_pos p))).exists
  refine ⟨δ * Real.exp (-1), by positivity, probably_of_ae ((C.eventually_good.comap _).mono fun ⟨p, z⟩ g => (C.crossing_all p g).mono fun v h => ?_)⟩
  have z0 := Z.exp_pos z; have p0 := prime_pos p
  rw [locDist_comm, i.act _ o m, i.act _ o m]
  refine (GaloisCurveConstruction.locDist_shift_le o d.le l ?_).trans (by linarith)
  convert h w _ _ ((o.shift (q z)).smul (t := 1 + δ) (by linarith)) (o.shift (q (z * T.frob (p, v)))) (by simpa)
    (δ * (Real.exp (-1) * Z.exp z * Real.exp (Real.log p))) (by positivity) fun y n => ?_ using 1
  · simp only [deep, Real.exp_log p0]; field_simp
  obtain ⟨a, b⟩ := k _ n
  simp only [Z'.pos_mul, Z'.pos_inv, q.pos_hom, Z.pos_mul, T.pos_frob] at a
  simp only [map_mul, mul_inv_rev] at b
  simp [Flow.shift, e, mul_assoc, b, Flow.exp, ← Real.exp_add, div_le_iff₀ (Real.exp_pos _), d]; linarith

theorem agrees {X : L.Sub ι} (x : N.field X) : Agrees D N T.frob X := by
  suffices agreeing D N T.frob X from this.2
  refine N.facts.intermediate ?_ (fun _ _ _ h => h.1) x fun g fix => ?_
  · have i : GaloisCurveConstruction.Inside N.act _ (T.curve (.ofHom Z.toLine) Flow.line.lie) := ⟨T.mem_K _ _, T.act_K _ _⟩
    refine i.le_fieldOf.trans (fieldOf_le.2 ⟨fun _ _ X n => ⟨N.act.constants_le n, fun ε e =>
      ⟨1, one_pos, .of_forall fun x => (locDist_le ..).trans (by simp [N.act.const _ n, e.le])⟩⟩, fun u => ⟨N.act.mem u (i.mem ..), fun ε p => ?_⟩⟩)
    obtain ⟨t, t0, k⟩ := (agreeing_K T (.ofHom Z.toLine) Flow.line.lie (w := 4) GaloisCurveConstruction.isOpenProfile_band₃
      (fun _ h => (GaloisCurveConstruction.pos_and_eq_one_of_halfBandIndicator_pos h).imp_left (by grind)) (by simp)).2 ε p
    refine ⟨t * Z.exp u, mul_pos t0 (Z.exp_pos u), probably_iff.2 fun c q => eventually_comap.2 ((eventually_comap.1 (probably_iff.1 k c q)).mono fun p h z e => ?_)⟩
    simpa [i.mem, deep, mul_assoc, mul_left_comm (Z.exp u)] using h (z.1, u * z.2) e
  suffices g = 1 from this ▸ N.act.one_apply x
  by_contra n
  obtain ⟨Z', f, lie, ker⟩ := exists_lie_hom (compl_singleton_mem_nhds (x := g.1) (y := 1) fun e => n (Subtype.ext e.symm))
  let C := T.curve (.ofHom f) lie
  obtain ⟨p, good⟩ := C.eventually_good.exists
  obtain ⟨v, s⟩ := (C.apart_all p good).exists
  refine ker g (GaloisCurveConstruction.Separates.eq_one_of_le s C.rk_K (by simpa [Z.mem_ker.1 g.2] using log_prime_pos p) one_pos fun α o k w m => ?_) rfl
  rw [one_mul] at m
  rw [one_smul, ← fix _ _ (agreeing_K T (.ofHom f) lie o k m)]; exact (congrArg (Places.val v ·) (T.act_K (.ofHom f) lie g o m)).ge

open GaussianFoundations.Flag

theorem large_rampDist {y : L.SubspaceFlag} (h : y.In (N.field ·)) (e : 0 < ε) : ∀ᶠ x in large Z D,
    rampDist x.2 (Z.exp x.1.2 * D.ord x.1.1 x.2) (move N.act x.1.2 y) (move N.act (x.1.2 * T.frob (x.1.1, x.2)) y) ≤ 3 * ε := by
  obtain ⟨z, n, f, d, b, p, s, -⟩ := Arms.exists_steps N.act h e
  have step : ∀ X ∈ range z, ∀ᶠ x in large Z D,
      locDist x.2 (4 * b * Z.exp x.1.2 * D.ord x.1.1 x.2) (N.act x.1.2 X) (N.act (x.1.2 * T.frob (x.1.1, x.2)) X) ≤ ε ^ 2 / (8 * b ^ 2) :=
    forall_mem_range.2 fun t => by
      obtain ⟨h, q, k⟩ := agrees T (n t) (ε ^ 2 / (8 * b ^ 2)) (by positivity)
      filter_upwards [k, Arms.probably_of (((tendsto_log_prime.const_mul_atTop q).eventually_ge_atTop (4 * b)).comap _)] with x k l
      have := Places.order_nonneg (D.div x.1.1) x.2; have := Z.exp_pos x.1.2
      exact (monotone_locDist _ _ _ (by grw [l])).trans k
  filter_upwards [f.eventually_all.2 step, large_liesOver D] with x l o
  have := o.pos; have := Z.exp_pos x.1.2
  generalize x.1.2 * T.frob (x.1.1, x.2) = u at *
  have s' u := Arms.lawSupportedIn_move (ρ := N.act) (u := u) n s
  have : rampDist x.2 (Z.exp x.1.2 * D.ord x.1.1 x.2) (move N.act x.1.2 z) (move N.act u z) ≤ ε := by
    refine le_of_sq_le_sq ((rampDist_sq_le _ _ (s' _) (s' _)).trans ?_) e.le
    grw [sub_neg_eq_add, rampDist₁_le_reduced (b := 4 * b * Z.exp x.1.2 * D.ord x.1.1 x.2) o.regular (s' _) (s' _) (by positivity) (by positivity) (le_of_eq (by ring)),
      integral_mono (integrable_locDist_step ..) ((continuous_const (y := ε ^ 2 / (8 * b ^ 2))).integrableOn_Icc (a := -b) (b := b)
        |>.integrable_indicator measurableSet_Icc) fun t => ?_]
    · rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]; apply le_of_eq; field_simp; ring
    simp only [Arms.move_apply n, indicator_apply, mem_Icc]
    split_ifs with m
    · exact l _ ⟨t, rfl⟩
    refine (locDist_le ..).trans ?_
    obtain k | k := not_and_or.1 m
    · simp [top_le_iff.1 ((lawSupportedIn_Icc_iff.1 s).1.ge.trans (z.antitone (not_le.1 k).le))]
    · simp [(lawSupportedIn_Icc_iff.1 s).2 t (not_le.1 k)]
  have m := Arms.abs_rampDist_sub_le x.2 (Z.exp x.1.2 * D.ord x.1.1 x.2) (move N.act x.1.2 z) (move N.act u z) (move N.act x.1.2 y) (move N.act u y)
  rw [Arms.d2_move n h, Arms.d2_move n h, abs_le] at m
  linarith

theorem placesOver_not_rampDist_le {l : Arms.Line Z} {C : ℝ → L.SubspaceFlag} (h : l.Holds N.act C) (e : 0 < ε) {c : ℝ} (q : 0 < c) : ∃ δ > 0, ∀ᶠ p : Nat.Primes in cofinite,
    (∀ᵐ v ∂placesOver D p, dist (T.frob (p, v)) (l.toFun (Real.log p)) < δ) →
      ∀ ξ, placesOver D p {v | ¬rampDist v (Real.exp ξ * D.ord p v) (C ξ) (C (ξ + Real.log p)) ≤ ε} ≤ .ofReal c := by
  replace e : 0 < ε / 4 := by positivity
  obtain ⟨δ, d, near⟩ := Metric.continuous_iff.1 (Arms.continuous_move (ρ := N.act) h.1) 1 _ e
  refine ⟨δ, d, (eventually_comap.1 (probably_iff.1 (large_rampDist T h.1 e) c q)).mono fun p k a ξ =>
    le_trans (measure_mono_ae (a.mono fun v a => mt fun r => ?_)) (k (p, l.toFun ξ) rfl)⟩
  simp only [Flow.exp, l.pos, h.2] at r
  have := near (l.toFun ξ * T.frob (p, v) * (l.toFun (ξ + Real.log p))⁻¹) (by
    rwa [← dist_mul_right _ _ (l.toFun (ξ + Real.log p)), inv_mul_cancel_right, one_mul, l.add, dist_mul_left])
  rw [Sq.dist_eq, ← Arms.d2_move (ρ := N.act) (u := l.toFun (ξ + Real.log p)) (Arms.move_in h.1) (Arms.move_in h.1), Arms.move_move h.1, Arms.move_move h.1,
    inv_mul_cancel_right, one_mul, h.2] at this
  exact (rampDist_triangle ..).trans ((add_le_add r ((rampDist_le_l2Dist ..).trans this.le)).trans (by linarith))

end GaussianFoundations.SlidingFunctions.RecurrentFamily

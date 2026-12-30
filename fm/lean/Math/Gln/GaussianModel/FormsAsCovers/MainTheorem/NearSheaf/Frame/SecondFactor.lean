import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Frame.FrameSizes
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.SecondLift.TameSequence
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FirstSlices.Statement

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Near.Top

open Grand Grand.Limit Filter Topology Main Fibres Products.Lat Second
open Real (exp exp_pos)

theorem euler_sub {P : Type} [Divisors P] {d} [NeZero d] {X : Summit.Model P d} {H h : (convex P).Convex} (Y : X.Over) (e : Deg h = Deg H) (x y : ℝ) (t χ a) :
    (x • euler Y e (regradedTest e (sign true • y • t))) (.shift a χ) - (x • euler Y e (regradedTest e (sign false • y • t))) (.shift a χ) = 2 * x * y * lifted t (χ <| · + polar e) a := by
  simp only [LinearMap.smul_apply, euler_regradedTest, PolyFun.shift_apply, add_right_comm _ (polar e), sign, cond, smul_eq_mul]
  change _ = _ * t fun g => χ (g + a + polar e); ring

section

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} (F : Products.Lat.Frame ι X H) {w : Point} {b r : ℝ} {u v : P → ℝ}

theorem dominates_self (c : IsConvex u) : (convex P).Dominates u u := ⟨Divisors.add_mem c c, by simp⟩

theorem times_of_lies {Y : X.Over} {D} {O : Y.Cx H} (h : Products.First.LiesOn D O) : ∃ k : ℕ, O.obj.times (Y.all.cen (k • D) 1) (k • D) = 0 := h

variable (pb : 0 < b) (low : ∀ i, b ≤ w i) (n : ι)
include pb low

theorem dominates_deg {g : Point} (le : g ≤ 1) : (convex P).Dominates (b⁻¹ • (F.deg w n).1) (F.deg g n) :=
  ⟨Divisors.add_mem (Divisors.smul_mem (inv_pos.2 pb).le (F.convex_deg ..)) (F.convex_deg ..), by
    simp only [Products.Lat.Frame.deg, Submodule.coe_sum, Submodule.coe_smul, Finset.smul_sum, smul_smul, ← Finset.sum_sub_distrib, ← sub_smul]
    exact sum_mem fun i _ => Divisors.smul_mem (sub_nonneg.2 (le_trans (mod_cast le i) ((one_le_inv_mul₀ pb).2 (low i)))) (F.convex_dir i n)⟩

theorem dominates_dir (i) (p : 0 < r) (c : IsConvex ((F.dir i n).1 - r • u)) (k : (convex P).Dominates u v) : (convex P).Dominates ((b * r)⁻¹ • (F.deg w n).1) v := by
  have := Divisors.smul_mem (inv_pos.2 p).le (Divisors.add_mem (dominates_deg F pb low n (g := i.by 1) (update_le_iff.2 (by simp))).2 c)
  rw [show F.deg (i.by 1) n = F.dir i n by simp [Products.Lat.Frame.deg, Pi.single_apply, apply_ite], sub_add_sub_cancel, smul_sub, inv_smul_smul₀ p.ne', smul_smul, ← mul_inv_rev] at this
  exact ⟨(congrArg IsConvex (by abel)).mp (Divisors.add_mem this k.1), (congrArg IsConvex (by abel)).mp (Divisors.add_mem this k.2)⟩

theorem ample_deg (Y : X.Over) : Transport.IsAmple (Y.all.rich H) (F.deg w n) := let ⟨r, p, l⟩ := F.ample n; ⟨b * r, mul_pos pb p, by
  have := Divisors.smul_mem (mul_pos pb p).le (dominates_dir F pb low n .rest p l (dominates_self H.2)).2
  rwa [smul_sub, smul_inv_smul₀ (mul_pos pb p).ne'] at this⟩

end

variable {G : Given} {C : Choices G} {Q : Fin 2 → C.T.P → ℝ} {H : (convex C.Top).Convex} {𝒰 : Filter ℕ} {M : ℕ → ℕ}

variable (G) in
theorem isCuspForm : RamanujanBound.Statement.IsCuspForm G.φ := Grand.Cusp.isCuspForm_iff.2 ⟨G.ne, G.form.1⟩

def second (F : C.Frame Q H) (a : ℂ) (σ : Bool) (n : F.ι) : PolyFun (Deg H) →ₗ[ℝ] ℝ := have e := deg_along (F := F.frame) one_pos n
  Copy.share (scale C.dim) • euler C.top.self e (regradedTest e (signed C 0 a (F.N' n) σ H))

theorem IsReady.hasLifts (ready : IsReady C) (a) : ∀ᶠ H in polars C.Top, ∀ {Q} {F : C.Frame Q H} {𝒰 M u c} {p : 0 < u}, IsStandardFrame F 𝒰 M → (sizesOf F p).Fits c →
    Products.First.HasLifts F.frame 1 (width C.dim) (bound C.dim) (weights C.dim) (second F a) := (ready.hasNorm 0 a).mono fun H h Q F 𝒰 M u c p ours fits => by
  choose γ pos small using fun n => h (deg_along (F := F.frame) one_pos n) _ (ours.large n)
    ((congrArg IsConvex (by simp only [one_smul, deg_ray, ours.round, Products.Lat.Frame.dir]; abel)).mp
      (Divisors.add_mem (Divisors.add_mem (F.frame.convex_dir .two n) (F.frame.convex_dir .rest n)) (plus_edge F n).1))
  refine hasLifts_stage one_pos (fun n => ⟨_, (F.pos n).2.2, le_trans ?_ (fits.deg_le (p := Dir.rest.by 1) (fun i => by cases i <;> simp) n)⟩) _ pos
    (fun _ _ => by simp [signed, sign]) fun σ n => small n σ
  simpa [Products.Bridges.deg_eq, F.rest] using add_nonneg (F.pad.nonneg _).1 (smul_nonneg (F.pos n).1.le (F.pad.nonneg (F.L n)).2)

theorem suits {P : Type} [Divisors P] {d} {X : Summit.Model P d} (w : FactorWithLines C.pr C.total X) {ρ} (h : Lifting X C.top ρ) : (w.plan ρ C.bandData).IsTrue C.N G.φ (C.pr <| w.σ <| ρ ·) C.classes.ρ :=
  C.classes.class_params_eq.2.2.1 ▸ (C.bandData.suits_pull (σ := w.σ ∘ ρ) (l := w.l.map fun x => (x.1 ∘ ρ, x.2)) (spare := w.spare.map (· ∘ ρ))
    ⟨(w.lifting.andThen h).pulls, h.family w.factors.family, List.forall_mem_map.2 (h.unit _ <| w.factors.unit · ·),
    fun _ m => by
      obtain ⟨x, i, rfl⟩ := List.mem_map.1 m
      exact let ⟨a, b, c, d, e⟩ := w.factors.each x i; ⟨fun _ k => h.pulls (a k), h.unit _ b, h.family c, (d <| ρ ·), e⟩⟩).toIsTrue

variable {A : C.FilterPositions} (S : Support A) (a : ℂ)

abbrev IsFaintAt (H₀ : C.Top → ℝ) (L : ℕ) := IsFaint C.dim (pairs C 0) (S.W L) (dot C 0) H₀ (nearClass C 0 a) [unit C 5, unit C 4]

def fading : Set (ℕ → PolarisedTester C.Top) := {t | ∃ H₀, IsConvex H₀ ∧ ∀ B ≥ 1, ∀ δ > 0, ∀ᶠ L in periodic C.S, ∃ x, |x| ≤ δ ∧ IsFaintAt S a H₀ L B x (t L)}

theorem filtered_fading {t : ℕ → PolarisedTester C.Top} {H₀} (c : IsConvex H₀)
    (h : ∀ B ≥ 1, ∀ δ > 0, ∀ j : Fin A.weights.m, ∀ᶠ L in periodic C.S, IsFaintAt S a H₀ L B δ (t ((j.1 + 1) * (2 * L)))) : (filtered A.weights t <| 2 * ·) ∈ fading S a := by
  obtain ⟨K, le⟩ := A.weights.bounded
  refine ⟨H₀, c, fun B one ε p => ?_⟩
  obtain ⟨δ, q, small⟩ := exists_pos_mul_lt p (∑ _ : Fin A.weights.m, K)
  refine (eventually_all.2 (h B one δ q)).mono fun L h => ⟨(∑ j, |A.weights.c ↑(2 * L) j|) * δ, by grw [abs_of_nonneg (by positivity), le, small], ?_⟩
  unfold filtered
  induction (Finset.univ : Finset (Fin A.weights.m)) using Finset.cons_induction with
  | empty => exact .of_forall fun _ => by intros; simp
  | cons j s _ i => simpa only [Finset.sum_cons, one_smul] using (h j).combine i (A.weights.c ↑(2 * L) j) 1 (by simp [add_mul])

set_option maxHeartbeats 800000 in
theorem IsReady.enough [C.HasGrids] (ready : IsReady C) (null : C.IsUncorrelated) (a : Fin 2 → Choices.signs) : A.Enough a (fading S (a 0)) := by
  have plan := suits (C.oneFactorWithLines (a 0)) ((C.lifting_side 0).andThen C.lifting_down)
  have first := ready.classes 0 _ (a 0).2
  rw [weightOf_far, neg_zero, show farCutoff G.n (a 0) C.classes.ρ 0 = ((a 0).1 * C.classes.ρ ·) from funext (by simp [farCutoff])] at first
  have far (s) : IsStrip (pairs C 0) C.S (C.classes.ψ · / 8) (-s) (C.bandData.B s ∘ C.place 0) ∧ C.bandData.V s ∘ C.place 0 ≤ C.bandData.B s ∘ C.place 0 ⊔ 0 :=
    ⟨C.classes.class_params_eq.2.2.2 s ▸ (isStrip_place G.bases.hi G.bases.two C.family C.classes.outer C.classes.good (-s)).pull (lifting C 0).pulls, fun _ => C.bandData.suits.le s _⟩
  let B := Choices.FilterPositions.towerLevels C 0
  have pos (i v) := ((B.C i).restricts.pos _).trans (C.frob.pos v)
  have central := C.classes.cutoff.central (n := G.n) (by linarith [C.classes.small.2]) plan.tame (a 0)
  have div := Exact.point_div (isStrip C).div (unit_near C 0)
  replace first := extends_mono first (Exact.point_le (υ := C.nearLine 0) le_rfl)
  have late {y} (m : y ∈ [A.y₀, A.y₁]) (j : Fin A.weights.m) := (avoids_position m j (c := 2) (by norm_num)).and
    ((S.trimmed.mono fun L h => h _ (mem_positions m j L)).filter_mono inf_le_left)
  refine ⟨?_, fun i x m => ?_⟩
  · obtain ⟨H₀, c, h⟩ := faint_plain C.dim (B.X 0).toGraphs (C.bandData.pull (lifting C 0).pulls) plan rfl (isCuspForm G) (good C) (pos 0) (null _ (B.real 0)).1 (null _ (B.real 0)).2 (isBell C)
      C.classes.bell.eighth C.classes.cutoff C.classes.small.2 C.classes.class_params_eq.2.1.le (isStrip C) far central div le_sup_right first (ℓ := 2 + |A.y₀|) (by simp)
    exact filtered_fading S _ c fun B one δ p j => ((((tendsto_position A.y₁ j).eventually (h B one δ p)).filter_mono inf_le_left).and (late (y := A.y₁) (by simp) j)).mono
      fun _ k => k.1 k.2.1 k.2.2
  obtain ⟨early, _, -, k⟩ := of_thetas m
  filter_upwards [faint_signed C.dim (B.X i).toGraphs (C.bandData.pull (lifting C 0).pulls) plan rfl (isCuspForm G) (good C) (pos i) (null _ (B.real i)).1 (null _ (B.real i)).2 (isBell C)
    C.classes.bell.eighth C.classes.cutoff C.classes.small.2 C.classes.class_params_eq.2.1.le (isStrip C) far central div le_sup_right first (u := (x.2 · ∘ C.place 0)) early
    (fun j => ⟨(lifting C 0).unit _ (k j).1.mem, fun _ => (k j).2 _⟩) A.y₀] with ε ⟨H₀, c, h⟩
  exact filtered_fading S _ c fun B one δ p j => ((((tendsto_multiple j).eventually (h B one δ p)).filter_mono inf_le_left).and (late (y := A.y₀) (by simp) j)).mono
    fun _ k => k.1 k.2.1 k.2.2

theorem IsStandardFrame.dominates {F : C.Frame Q H} (ours : IsStandardFrame F 𝒰 M) {w : Point} {b : ℝ} (pb : 0 < b) (low : ∀ i, b ≤ w i) (n) :
    letI D (r : ℝ) := (Summit.convex C.Top).Dominates ((b * r)⁻¹ • (F.frame.deg w n).1)
    D (F.N' n) (fastPencil (pairs C 0)) ∧ D (F.N' n) (dot C 0) ∧ ∀ υ ∈ [unit C 5, unit C 4], D (F.N n) (υ ⊔ 0) := by
  obtain ⟨pN, pN', -⟩ := F.pos n
  have pt (j) := Divisors.add_mem (Divisors.add_mem ((lifting C 0).pulls (ours.polytope 0)) ((isPlus_point (unit_near C 0)).smul pN'.le).1) ((isPlus_point ((boxes C).unit j)).smul pN.le).1
  have k := C.classes.near.dominates _ (.inr (.inr rfl))
  have dom := @dominates_dir _ _ _ _ _ _ F.frame w b
  refine ⟨dom pb low n .fast pN' ?_ (dominates_self ((plus_legs C).1.1.div_const (Nat.cast_nonneg _))), dom (u := wall C ∘ factorWithNearLine C 0) pb low n .round pN' ?_
    ⟨frame_pulls C 0 ((Exact.pulls_place 0).map k.1), frame_pulls C 0 ((Exact.pulls_place 0).map k.2)⟩, List.forall_iff_forall_mem.1
    ⟨dom pb low n .two pN ?_ (dominates_self (isPlus_point ((boxes C).unit 5)).1), dom pb low n .two pN ?_ (dominates_self (isPlus_point ((boxes C).unit 4)).1)⟩⟩
  all_goals rw [Products.Lat.Frame.dir]; first | rw [F.fast] | rw [F.two] | rw [ours.round]
  · exact ((plus_legs C).1.smul (sub_nonneg.2 ((half_le_self pN'.le).trans (le_legUnit pN'.le)))).1.congr fun _ => by simp [fastPencil, G.bases.two]; ring
  · exact IsConvex.congr (Divisors.add_mem (frame_pulls C 0 (exists_round C).choose_spec.1.1) (plus_edge F n).1) fun _ => by dsimp [lens]; ring
  · exact IsConvex.congr (pt 4) fun _ => by simp [Choices.farPoints, unit]; ring
  · exact IsConvex.congr (pt 5) fun _ => by simp [Choices.farPoints, unit]; ring

theorem lifted_sub (F : C.Frame Q H) (n) {Y : C.top.Over} (O : Y.Cx H) : Products.First.lifted (second F a true n) O - Products.First.lifted (second F a false n) O =
    (2 * Copy.share (scale C.dim) * (weight C * F.N' n)) • lifted (nearTest C 0 a H) (O.obj.chi <| · + F.frame.deg ((1 : ℚ≥0) • Products.First.ray) n) := funext (euler_sub _ _ _ _ _ _)

theorem Support.below (L) {D : Deg H} {r : ℝ} (p : 0 ≤ r) (e : D.1 = r • (S.W L ⊔ 0)) (k : ℕ) : 0 ≤ (k • D).1 ∧ Tests.Below (k • D).1 (S.W L ⊔ 0) := by
  rw [Submodule.coe_smul_of_tower, e, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  have q := mul_nonneg k.cast_nonneg p; have eff := smul_nonneg q (le_sup_right : 0 ≤ S.W L ⊔ 0)
  exact ⟨eff, _, q, fun p => (abs_of_nonneg (eff p)).le⟩

set_option maxHeartbeats 400000 in
theorem cancels [𝒰.NeBot] {t H₀} (cH : IsConvex H₀) (lim : Tendsto M 𝒰 atTop) (h : ∀ q : ℕ, ∀ᶠ L in 𝒰, ∃ x, |x| ≤ ((M L + 1 : ℝ) ^ 2)⁻¹ ∧ IsFaintAt S a H₀ L ((q + 1) * (M L + 1)) x (t L)) :
    ∀ᶠ H in polars C.Top, ∀ {Q} {F : C.Frame Q H} {D : _ → Deg H}, IsStandardFrame F 𝒰 M → (∀ n, ∃ r ≥ (0 : ℝ), (D n).1 = r • (S.W (F.L n) ⊔ 0)) →
      Products.First.Cancels F.frame (second F a) D (F.scaled 2 t) := by
  choose x h using fun q => (h q).choice
  filter_upwards [eventually_deg cH, eventually_countable_forall.2 fun q : ℕ => eventually_countable_forall.2 fun L => eventually_imp_distrib_left.2
    fun k : IsFaintAt S a H₀ L ((q + 1) * (M L + 1)) (x q L) (t L) => IsFaint.le k cH] with H mem bound Q F D ours on w pos ε pε
  obtain ⟨b, low, pb, one⟩ := (((eventually_all.2 fun i => eventually_le_nhds (NNRat.cast_pos (K := ℝ) |>.2 (pos i))).filter_mono nhdsWithin_le_nhds).and (Ioc_mem_nhdsGT one_pos)).exists
  obtain ⟨q, round⟩ : ∃ q : ℕ, (convex C.Top).Dominates ((b * (q + 1)) • H.1) H₀ :=
    ((tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop |>.const_mul_atTop pb).eventually ((ample_polar (H := H) C.top.self).eventually ⟨_, mem⟩)).exists
  have pw := weight_pos C; have ps := Copy.share_pos (s := scale C.dim)
  filter_upwards [ours.lim.eventually (h q), (tendsto_scales F).eventually (eventually_large b⁻¹), (((tendsto_one_div_add_atTop_nhds_zero_nat.comp (lim.comp ours.lim)).const_mul
    (8 * Copy.share (scale C.dim) * weight C * (2 * b⁻¹) ^ Tests.Cox.const C.dim 0 / b ^ 4)).eventually_le_const ((mul_zero _).trans_lt pε))] with n ⟨le, faint⟩ large small
  obtain ⟨⟨pN, pN', pc⟩, r, pr, eD⟩ := And.intro (F.pos n) (on n)
  obtain ⟨d₁, d₂, d₃⟩ := ours.dominates pb low n
  have nef := (dominates_dir F.frame pb low n .rest (r := F.c n / (b * (q + 1))) (by positivity) (by
    rw [Products.Lat.Frame.dir, F.rest, smul_smul, div_mul_cancel₀ _ (by positivity), add_sub_cancel_right]
    exact Divisors.add_mem (F.pad.isConvex _).1 (Divisors.smul_mem pN.le (F.pad.isConvex _).2)) round).2
  rw [show (b * (F.c n / (b * (q + 1))))⁻¹ = (q + 1) * (M (F.L n) + 1) by rw [ours.small]; field_simp] at nef
  intro Y O _ lies
  obtain ⟨k, zero⟩ := times_of_lies lies
  obtain ⟨eff, below⟩ := S.below _ pr eD k
  have key := bound q (F.L n) faint (Y := Y) (Z := k • D n) (E := O) (ample_deg F.frame pb low n Y) nef _ ⟨inv_pos.2 (mul_pos pb pN'), inv_le_one_of_one_le₀ ((inv_le_iff_one_le_mul₀' pb).1 (large.1.trans large.2.1))⟩
    d₁ d₂ _ (inv_pos.2 (mul_pos pb pN)) d₃ _ ((one_le_inv₀ pb).2 one)
    (dominates_deg F.frame pb low n (g := (1 : ℚ≥0) • Products.First.ray) fun i => by cases i <;> simp [Products.First.ray]) eff below zero
  have z := Transport.size_nonneg (F.frame.deg w n) O; have ratio := ours.ratio n
  rw [lifted_sub, map_smul, Choices.Frame.scaled, LinearMap.smul_apply, smul_smul, smul_eq_mul]
  generalize t (F.L n) H _ = y, Transport.size _ O = m at key z
  clear * - key z ratio le small pw ps pN pN' pb
  have := legUnit_pos
  replace ratio : legUnit * ⌈exp (F.L n / 9)⌉₊ * F.N n ≤ 4 * ((M (F.L n) + 1) * F.N' n) := by
    grw [← ratio, legUnit_mem.2, Nat.ceil_le_two_mul (le_trans (by norm_num) (Real.one_le_exp (by positivity)))]; exact le_of_eq (by ring)
  rw [abs_mul, abs_of_pos (by positivity), pow_succ', ← mul_assoc (legUnit * _)]
  grw [key, le, ratio, ← small]
  exact le_of_eq (by simp only [List.length, Nat.reduceAdd, Function.comp]; field_simp; ring)

theorem exists_ratio [𝒰.NeBot] {J : Type} [Countable J] (le : 𝒰 ≤ periodic C.S) (a : J → ℂ) {t : J → _} (h : ∀ j, t j ∈ fading S (a j)) :
    ∃ M : ℕ → ℕ, Tendsto M 𝒰 atTop ∧ (∀ᶠ L in 𝒰, (M L + 1 : ℝ) ^ 2 ≤ exp (L / 9)) ∧ ∀ᶠ H in polars C.Top, ∀ j {Q} {F : C.Frame Q H} {D}, IsStandardFrame F 𝒰 M →
      (∀ n, ∃ r ≥ (0 : ℝ), (D n : Deg H).1 = r • (S.W (F.L n) ⊔ 0)) → Products.First.Cancels F.frame (second F (a j)) D (F.scaled 2 (t j)) := by
  choose H₀ c h using h
  obtain ⟨M, lim, k⟩ := exists_diagonal (le.trans inf_le_left) (p := fun (j : Option (J × ℕ)) M L => j.elim ((M + 1 : ℝ) ^ 2 ≤ exp (L / 9)) fun j =>
      ∃ x, |x| ≤ ((M + 1 : ℝ) ^ 2)⁻¹ ∧ IsFaintAt S (a j.1) (H₀ j.1) L ((j.2 + 1) * (M + 1)) x (t j.1 L)) fun
    | none, _ => ((Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.atTop_div_const (by simp))).eventually_ge_atTop _).filter_mono (le.trans inf_le_left)
    | some j, M => (h j.1 ((j.2 + 1) * (M + 1)) (one_le_mul_of_one_le_of_one_le (by simp) (by simp)) ((M + 1 : ℝ) ^ 2)⁻¹ (by positivity)).filter_mono le
  exact ⟨M, lim, k none, eventually_countable_forall.2 fun j => cancels S _ (c j) lim fun q => k (some (j, q))⟩

end FormsAsCovers.Summit.Near.Top

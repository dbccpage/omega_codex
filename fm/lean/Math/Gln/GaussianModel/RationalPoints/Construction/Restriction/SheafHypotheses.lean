import Gln.GaussianModel.RationalPoints.Construction.Restriction.BoundedApproximation
import Gln.GaussianModel.RationalPoints.Construction.Peeling.ProbeInequality

noncomputable section
namespace GaussianFoundations.Points.Construction.Peel
open Lin.Sub Filter Topology MeasureTheory Rules SlopeInstability Peel.Fibres Cut
open Construction.Mixture (dirac)
open scoped RealInnerProductSpace NNReal
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {ι : Type} [Finite ι] {c : Curve L Z} {α : Type} [Lattice α] [OrderBot α] [RankLattice α]
  {𝔣 : Fibres ι c α} {V : Vars c} {Y Y' : α} {D : Axis c → Z → ℝ}

theorem Fibres.large_off (𝔣 : Fibres ι c α) (V Y Y') : ∀ᶠ B in Pole.large c, 𝔣.Off B V Y Y' :=
  let ⟨S, n, l, o, o'⟩ := Site.exists_large ((Site.eventually_subset V.countable).and ((𝔣.eventually_on Y).and (𝔣.eventually_on Y')))
  (Pole.eventually_on n).mono fun _ h => ⟨S, l, o, o', h⟩

variable [c.Spectral] [c.spectrum.Growth] [𝔣.Gridded] {γ Dir E U : Type*} [Lattice γ] [BoundedOrder γ] [RankLattice γ] [AddCommGroup E] [Module ℝ E] [AddCommGroup U]
  [Module ℝ U] [ShiftRightModule c.spectrum U] [FiniteDimensional ℝ U] {X : Directions Dir E} {p : ShiftEquivariantMap U (Axis c → c.spectrum.N)} {S : DegreeData γ X} {χ : Dir → Dir → ℝ}

theorem Direction.eventually_quot_le [CompleteSpace α] {R : Direction 𝔣 V.axes} {x} {K ε : ℝ} (d : V.Lifts x D) (f : 𝔣.Fin V x Y) (f' : 𝔣.Fin V x Y') (l : Y ≤ Y')
    (y : (R.D V).Bounded Y) (y' : (R.D V).C Y') (fin : ∀ B : Pole c, 0 ≤ B.order → 𝔣.Off B V Y Y' → ∀ w, R.Finite d.fits.wide (𝔣.moving V D B.B Y Y') w) (a : ℝ)
    (peel : ∀ μ ≥ 0, ∀ δ > 0, ∀ᶠ B in Pole.large c, R.quot d.fits B Y Y' a - R.quot d.fits B Y Y' (a - μ) + -K * (𝔣.h0 V x Y Y' a - 𝔣.h0 V x Y Y' (a - μ)) ≤ δ)
    (pos : 0 < ε) : ∀ᶠ B in Pole.large c, R.quot d.fits B Y Y' a ≤ K * 𝔣.h0 V x Y Y' a + ε := by
  obtain ⟨K', y⟩ := y
  obtain ⟨u, small, le⟩ := ((((Fibres.tendsto_h0 f f' l).const_mul (K' - K)).eventually_le_const (u := ε / 2) (by simpa)).and (eventually_le_atBot a)).exists
  filter_upwards [peel _ (sub_nonneg.2 le) _ (half_pos pos), 𝔣.large_off V Y Y', Pole.tendsto_order.eventually_ge_atTop 0, Pole.tendsto_order.eventually_gt_atTop (-u)]
    with B h o z z'
  rw [sub_sub_cancel] at h
  linarith [Direction.quot_le (a := u) le_rfl d l f f' y y' o (fin B z o _) (by linarith)]

namespace Setting
variable (T : Setting 𝔣 V p S χ) {law : γ → γ → U → Measure ℝ} {a b : γ} {P : Construction.Mixture Dir} {x v : U} {w : ℝ≥0}

theorem le_of_le (l : T.j a ≤ T.j b) : a ≤ b := by rw [← inf_eq_left, ← dist_eq_zero, ← T.dist_eq, T.map_inf, inf_eq_left.2 l, dist_self]

abbrev oblique (P : Construction.Mixture Dir) (φ : Dir → c.spectrum.N) (o : 0 < w) (v : U) (t : c.spectrum.N) : Direction 𝔣 V.axes :=
  .mix (fun i : Bool => cond i (w : ℝ) 1) (Bool.forall_bool.2 ⟨one_pos, o⟩) fun i => cond i (T.R (T.inl v) t) (T.mix P φ)

theorem mem_oblique (o : 0 < w) {u v : Dir} : u ∈ (w • dirac v + P).support ↔ u = v ∨ u ∈ P.support := by
  classical
  by_cases e : v = u <;> simp [dirac, e, o.ne', eq_comm (a := u)]

theorem oblique_base (φ) (o : 0 < w) (t) : (T.oblique P φ o v t).D V = (T.mix (w • dirac (T.inl v) + P) 0).D V := by
  refine Deg.ext (funext fun Y => propext ?_) (funext fun Y => ?_)
  · refine and_congr_right fun s => Bool.forall_bool.trans ?_
    simp only [Bool.cond_true, Bool.cond_false, T.mix_base P φ, T.R_base _ t]
    exact ⟨fun h u => ((mem_oblique o).1 u.2).elim (fun e => by simpa only [e, Pi.zero_apply] using h.2) fun m => h.1.2 ⟨u, m⟩,
      fun h => ⟨⟨s, fun u => h ⟨u, (mem_oblique o).2 (.inr u.2)⟩⟩, h ⟨_, (mem_oblique o).2 (.inl rfl)⟩⟩⟩
  · refine (Fintype.sum_bool fun i => cond i (w : ℝ) 1 * ((cond i (T.R (T.inl v) t) (T.mix P φ)).D V).d Y).trans ?_
    simp only [Bool.cond_true, Bool.cond_false, T.mix_base P φ, T.R_base _ t, T.mix_d, Mixture.eval_add, Mixture.eval_smul, Mixture.eval_dirac, one_mul]

variable (slopes : ∀ ⦃a b⦄, S.Fin a → S.Fin b → a ≤ b → ∀ x, ∀ᶠ q in 𝔣.l, V.slopes (p x) (𝔣.fib (T.j a) q) (𝔣.fib (T.j b) q) = law a b x)
include slopes

theorem general (f : S.Fin a) (f' : S.Fin b) (l : a ≤ b) :
    General V p 𝔣.l (𝔣.fib (T.j a)) (𝔣.fib (T.j b)) (rk b - rk a) (T.base + T.form (S.deg a)) (T.base + T.form (S.deg b)) (law a b) where
  rk_eq := by filter_upwards [𝔣.fib_rk (T.j a), 𝔣.fib_rk (T.j b)] with _ e e'; rw [e, e', T.rk_eq a, T.rk_eq b]; ring
  subq u := eventually_subquotient_fibre (T.probe f u).1 (T.probe f' u).1 (T.mono l)
  left u := (T.probe f u).2 ▸ deg_general (T.probe f u).1
  right u := (T.probe f' u).2 ▸ deg_general (T.probe f' u).1
  slopes := slopes f f' l

variable [CompleteSpace α]

theorem cut (d : V.Lifts (p x) D) (f : S.Fin a) (f' : S.Fin b) (l : a ≤ b) (lower : ∀ t w, (T.R (T.inl v) t).Finite d.fits.wide (𝔣.ev V D (T.j a)) w)
    (upper : ∀ t (B : Pole c), 0 ≤ B.order → 𝔣.Off B V (T.j a) (T.j b) → ∀ w, (T.R (T.inl v) t).Finite d.fits.wide (𝔣.moving V D B.B (T.j a) (T.j b)) w)
    (inc : ∀ μ, Tendsto (fun u => (T.R (T.inl v) 0).q d.fits (T.j a) u - (T.R (T.inl v) 0).q d.fits (T.j a) (u - μ)) atTop (𝓝 (μ * ((T.R (T.inl v) 0).D V).d (T.j a))))
    (u t) {ψ β : Z → ℝ} {β₀ ε : ℝ} : c.spectrum.Divisor ψ → Continuous β → (Integrable fun z => ψ z * β z) → ∫ z, ψ z * β z = mass ψ * β₀ → 0 < ε →
      ∀ᶠ B in Pole.large c, (T.R (T.inl v) t).quot d.fits B (T.j a) (T.j b) (u + mass ψ) - (T.R (T.inl v) (t + c.spectrum.classOf ψ)).quot d.fits B (T.j a) (T.j b) u ≤
        cost (fun u => slopeLawHZero (law a b u)) x v ψ β β₀ u t + ε := by
  simp only [T.R_inl, Direction.probe_D_eq_of_axes_subset le_rfl, Fibres.probe_d_eq_deg, (T.probe f v).2] at lower upper inc ⊢
  have F := (T.probe f x).1
  have one (t) {u} (z : -V.ν D < u) : ∀ᶠ q in 𝔣.l, d.fits.wide.HasFiniteSectionDegree (V.ev D (𝔣.fib (T.j a) q)) (u + V.ν D) (p v) t ∧
      d.fits.q (𝔣.fib (T.j a) q) u (p v) t = (Direction.probe 𝔣 V.axes (p v) t).q d.fits (T.j a) u := by
    filter_upwards [(lower t (u + V.ν D)).general rfl (moving_ev d F) (by linarith), (is_ev (sh_of_fin F) D).1] with _ h e
    rwa [e] at h
  refine (T.general slopes f f' l).cut (Q := fun u t => (Direction.probe 𝔣 V.axes (p v) t).q d.fits (T.j a) u)
    (W := fun B u t => (Direction.probe 𝔣 V.axes (p v) t).quot d.fits B (T.j a) (T.j b) u) d ((eventually_gt_atTop _).mono fun _ z t => one t z) inc (𝔣.fib_rk _) (fun u t => ?_) u t
  filter_upwards [𝔣.large_off V (T.j a) (T.j b), Pole.tendsto_order.eventually_ge_atTop 0, Pole.tendsto_order.eventually_gt_atTop (-u - V.ν D)] with B o z z'
  obtain ⟨_, M⟩ := o.moving d F (T.probe f' x).1 (T.mono l)
  have ⟨S, s, o₁, o₂, o₃⟩ := o
  filter_upwards [(upper t B z o (u + B.order + V.ν D)).general rfl M.moving_grid (by linarith), one t (u := u + B.order) (by linarith), M.is.1, o₁, o₂] with q h h' e o₁ o₂
  rw [e] at h
  exact ⟨⟨S, s, o₁, o₂, o₃⟩, h.1, congrArg₂ (fun r s : ℝ => 2 * (r - s)) h.2 h'.2⟩

theorem exists_sections (d : V.Lifts (p x) D) (f : S.Fin a) (f' : S.Fin b) (l : a ≤ b) (o : 0 < w) (pos : P.Positive X.forms) {Q} (eq : Q = w • dirac (T.inl v) + P) {K : ℝ}
    (low : ∀ y, S.Fin y → S.along (X.mix Q) y ≤ S.along (X.mix Q) a + K * dist y a) (high : ∀ y, S.Fin y → S.along (X.mix Q) y ≤ S.along (X.mix Q) b + K * dist y b)
    {g} (chern : (rk b - rk a) • g = S.deg b - S.deg a) {m m'} (cap : Caps S.Fin (S.along (X.mix Q)) a b m) (cap' : Caps S.Fin (S.along (X.mix P)) a b m') :
    ∃ q, Cut.Sections (fun u => slopeLawHZero (law a b u)) x v w m m' q ∧ ∀ u t, q u t ≤ K * slopeLawHZero (law a b x) u ∧
      (rk b - rk a) * (u * X.mix Q g - w * (2 * ⟪(T.form g).kappa x v, t⟫ + ‖t‖ ^ 2) + P.eval fun v => X.mixed (T.inl x) v g g) +
        ((T.mix Q 0).chi d.fits (T.j b) - (T.mix Q 0).chi d.fits (T.j a)) - K * (slopeLawHZero (law a b x) u - (rk b - rk a) * (u + T.form g x)) ≤ q u t := by
  have G := T.general slopes f f' l
  have le := T.mono l
  have ⟨F, F'⟩ := And.intro (T.probe f x).1 (T.probe f' x).1
  have eh : slopeLawHZero (law a b x) = 𝔣.h0 V (p x) (T.j a) (T.j b) := 𝔣.general (by filter_upwards [G.h0_eq x, h0_general F F' le] with _ e e' using e.symm.trans e')
  have pos' : Q.Positive X.forms := eq ▸ pos.add_left _
  have large {p : Pole c → Prop} (h : ∀ᶠ B in Filter.comap Pole.order atTop, 𝔣.Off B V (T.j a) (T.j b) → p B) := (𝔣.large_off ..).mp (h.filter_mono inf_le_left)
  obtain ⟨φ, twist⟩ := T.exists_twist (P := Q) x g
  choose! k twist using twist d
  have base (t) : (T.oblique P φ o v t).D V = (T.mix Q 0).D V := eq ▸ T.oblique_base φ o t
  have y := T.bounded pos' f ⟨K, low⟩
  obtain ⟨K₁, p₁⟩ := id y
  obtain ⟨K₂, p₂⟩ := T.bounded pos' f' ⟨K, high⟩
  have M := Direction.Moderate.price_moderate_of_slopeTailBound (K := max K₁ K₂) ⟨p₁.mem, le_max_of_le_left p₁.nonneg, fun h => by grw [p₁.le h, ← le_max_left]⟩ F
  have M' := Direction.Moderate.price_moderate_of_slopeTailBound (K := max K₁ K₂) ⟨p₂.mem, le_max_of_le_left p₁.nonneg, fun h => by grw [p₂.le h, ← le_max_right]⟩ F'
  have roch {a r} (f : S.Fin a) (M : (T.mix Q 0).Moderate V (p x) (T.j a) r) (t) := (((T.tendsto_chi d M).add
      ((T.tendsto_twist (u := v) d f M (eq ▸ (mem_oblique o).2 (.inl rfl)) t).const_mul (w : ℝ))).add
      (tendsto_finsetSum P.support fun u h => (twist u (eq ▸ (mem_oblique o).2 (.inr h)) f M).const_mul (P u : ℝ))).congr'
      (f₂ := fun u => (T.oblique P φ o v t).q d.fits (T.j a) u - u * ((T.oblique P φ o v t).D V).d (T.j a)) <| (eventually_gt_atTop 0).mono fun u z => by
    have fin (i w) := ((M.congr (base t)).finite le_rfl d w).of_mix i
    dsimp only
    rw [base, T.q_mix 0 d M z, Direction.q_mix le_rfl d M.fin fin z, Fintype.sum_bool, ← Mixture.eval_eq]
    simp only [Bool.cond_true, Bool.cond_false]
    rw [Direction.q_mix le_rfl d M.fin (fun i w => Direction.Finite.of_mix (fin false w) i) z, sum_support P fun v => (T.R v (φ v)).q d.fits (T.j a) u, Mixture.eval_fun_sub]
    simp only [eq, Mixture.eval_add, Mixture.eval_smul, Mixture.eval_dirac, Pi.zero_apply]; ring
  have fin (t) (B : Pole c) := Direction.finite_moving (b := B) le_rfl d (M.congr (base t)) (M'.congr (base t)) le (roch f M t) (roch f' M' t)
  have inc (t) := (M.congr (base t)).tendsto_increment le_rfl d (roch f M t)
  have split (u t) : ∀ᶠ B in Pole.large c, (T.oblique P φ o v t).quot d.fits B (T.j a) (T.j b) u =
      w * (T.R (T.inl v) t).quot d.fits B (T.j a) (T.j b) u + (T.mix P φ).quot d.fits B (T.j a) (T.j b) u := by
    filter_upwards [𝔣.large_off V (T.j a) (T.j b), Pole.tendsto_order.eventually_ge_atTop 0, Pole.tendsto_order.eventually_gt_atTop (-u)] with B off z z'
    rw [Direction.quot_mix le_rfl d (M.congr (base t)) (M'.congr (base t)) le (fin t) z off (by linarith)]; simp
  have caps {Q : Construction.Mixture Dir} (pos : Q.Positive X.forms) {s B}
      (h : ∀ y, S.Fin y → a ≤ y → y ≤ b → S.along (X.mix Q) y - S.along (X.mix Q) a + s * (rk y - rk a) ≤ B) : ((T.mix Q 0).D V).h0 (T.j a) (T.j b) s ≤ B :=
    HarderNarasimhanLattice.h0_le _ ⟨T.mix_mem Q f, T.mix_mem Q f', le⟩ fun Y mem l l' => by
      obtain ⟨y, k, rfl⟩ := (T.inside pos 0).onto mem ((T.mono bot_le).trans l) (l'.trans (T.mono le_top))
      rw [T.mix_d_eq Q k, T.mix_d_eq Q f, T.rk_eq y, T.rk_eq a]; linarith [h y k (T.le_of_le l) (T.le_of_le l')]
  have peel (t u s) {μ δ : ℝ} (z : 0 ≤ μ) (q : 0 < δ) := large <| Direction.quot_sub_le le_rfl d le F F' (base t ▸ T.mix_mem Q f) (base t ▸ T.mix_mem Q f') z (fin t)
    (by convert ((roch f M t).sub ((roch f M t).comp (tendsto_atTop_add_const_right _ (-μ) tendsto_id))).add_const (μ * ((T.oblique P φ o v t).D V).d (T.j a)) using 2
        · simp only [Function.comp_apply, id, ← sub_eq_add_neg]; ring
        · ring) u s q
  simp only [base] at peel
  refine Cut.exists_sections (l := Pole.large c) (W := fun B u t => (T.R (T.inl v) t).quot d.fits B (T.j a) (T.j b) u)
    (W' := fun B => (T.mix P φ).quot d.fits B (T.j a) (T.j b)) o ?_ (fun u t s δ z ε q => ?_) (fun u s δ z ε q => ?_) fun u t ε q => ?_
  · exact T.cut slopes d f f' l (fun t w => ((M.congr (base t)).finite le_rfl d w).of_mix true) (fun t B z o w => (fin t B z o w).of_mix true) (inc 0 true)
  · filter_upwards [peel t (u + δ) s z q, split u t, split (u + δ) t] with B h e e'
    grw [add_sub_cancel_right, e, e', caps pos' (cap s)] at h; rw [eh]; linarith
  · filter_upwards [large (Direction.quot_sub_le (R := T.mix P φ) le_rfl d le F F' (T.mix_base P φ ▸ T.mix_mem P f) (T.mix_base P φ ▸ T.mix_mem P f') z
      (fun B z o w => (fin 0 B z o w).of_mix false) (inc 0 false δ) (u + δ) s q)] with B h
    grw [add_sub_cancel_right, T.mix_base, caps pos (cap' s)] at h; rwa [eh]
  · have up := caps pos' (s := -K) (B := 0) fun y k l _ => by have := low y k; rw [dist_comm, dist_of_le l] at this; linarith
    have down := caps pos' (s := K) (B := S.along (X.mix Q) b - S.along (X.mix Q) a + K * (rk b - rk a)) fun y k _ l => by
      have := high y k; rw [dist_of_le l] at this; linarith
    filter_upwards [split u t, Direction.eventually_quot_le (K := K) d F F' le (base t ▸ y) (base t ▸ T.mix_mem Q f') (fin t) u
      (fun μ z δ q => (peel t u (-K) z q).mono fun _ h => h.trans (by nlinarith)) q, large (Direction.le_quot (a := u) le_rfl d (M.congr (base t)) (M'.congr (base t)) le
      (roch f M t) (roch f' M' t) (.const (B := K) (by rw [base, Deg.h1, HarderNarasimhanLattice.h1, T.mix_d_eq Q f, T.mix_d_eq Q f', T.rk_eq a, T.rk_eq b, ← Deg.h0]; linarith)) q)] with B e h h'
    rw [← e, eh]; refine ⟨h'.trans_eq' ?_, h⟩
    simp only [base, Fibres.h1, T.mix_d_eq Q f, T.mix_d_eq Q f', T.rk_eq a, T.rk_eq b, (T.probe f x).2, (T.probe f' x).2, DegreeData.along, ← eq_sub_iff_add_eq.1 chern,
      ← Mixture.eval_eq, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, Form.add_apply, Form.smul_apply, inner_add_left, real_inner_smul_left, smul_eq_mul,
      Mixture.eval_fun_sub, Mixture.eval_fun_add, Mixture.eval_const_mul]
    ring

@[simps dir form law] def probed (below : ∀ v, ∃ f : Form U, ∀ x, f x ≤ χ (T.inl x) v) : Probed U S χ where
  dir := T.inl
  form := T.form
  law := law
  h0 a b x := slopeLawHZero (law a b x)
  ev_eq := T.ev_inl
  mixed_eq := by simp [T.mixed_inl]
  below := below
  slopes f f' l := by simpa using (T.general slopes f f' l).toSlopes
  isLaw f f' l x := by simpa [slopeLawHZero] using (T.general slopes f f' l).isLaw x
  tendsto {y c} t j x u := by
    have G (c : Chain S.Fin) := T.general slopes (c.mem j) (c.mem (j + 1)) (c.monotone j.le_succ)
    obtain ⟨q, ⟨s, a, b⟩, e, h, near⟩ := ((G c).all.and <| ((G c).h0_eq x).and <| (eventually_countable_forall.2 fun i => (G (y i)).all.and ((G (y i)).h0_eq x)).and <|
      eventually_countable_forall.2 fun j => eventually_countable_forall.2 fun i => (𝔣.is (T.j (y i j))).dist (𝔣.is (T.j (c j)))).exists
    have step (j) : Tendsto (fun i => 𝔣.fib (T.j (y i j)) q) atTop (𝓝 (𝔣.fib (T.j (c j)) q)) :=
      tendsto_iff_dist_tendsto_zero.2 (by simpa only [← near, T.dist_eq] using tendsto_iff_dist_tendsto_zero.1 (t.step j))
    have deg (j) := (t.along (X.ev (T.inl x)) j).const_add (T.base x)
    simp only [DegreeData.along, T.ev_inl, ← Form.add_apply] at deg
    simpa only [e, (h _).2] using Vars.tendsto_h0_of_deg (fun i => (h i).1.1 x) (s x) (step _) (step _) (by simpa only [a, (h _).1.2.1] using deg j)
      (by simpa only [b, (h _).1.2.2] using deg (j + 1)) u
  sections {P} c _ bounded := by
    choose K h using bounded
    refine ⟨fun j => max (K j) (K (j + 1)), fun x v w P' o pos e => ?_⟩
    rw [e] at h ⊢
    have d := V.lifts (p x)
    let k (j) := (T.mix (w • dirac (T.inl v) + P') 0).chi d.fits (T.j (c j))
    refine ⟨fun j => k (j + 1) - k j, ?_, fun j m m' => T.exists_sections slopes d (c.mem _) (c.mem _) (c.monotone j.le_succ) o pos rfl
      (fun y f => by dsimp only; grw [h j y f, ← le_max_left]) (fun y f => by dsimp only; grw [h (j + 1) y f, ← le_max_right]) (S.smul_chern c j)⟩
    rw [Finset.sum_range_sub k]; simpa [k] using T.le_chi (P := w • dirac (T.inl v) + P') d

end Setting
end GaussianFoundations.Points.Construction.Peel

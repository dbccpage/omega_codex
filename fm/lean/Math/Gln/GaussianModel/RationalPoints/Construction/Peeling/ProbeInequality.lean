import Gln.GaussianModel.RationalPoints.Construction.Peeling.MixtureDirections
import Gln.GaussianModel.RationalPoints.Construction.Peeling.LatticeInequality
import Gln.GaussianModel.RationalPoints.Construction.Restriction.GeneralFibre

noncomputable section
namespace GaussianFoundations.Points.Construction.Peel
open Lin.Sub Filter Topology
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {ι : Type} [Finite ι] {c : Curve L Z} {α : Type} [Lattice α] [OrderBot α] [RankLattice α]
  [c.Spectral] [c.spectrum.Growth] {γ Dir E U : Type*} [Lattice γ] [BoundedOrder γ] [RankLattice γ] [AddCommGroup E] [Module ℝ E] [AddCommGroup U] [Module ℝ U]
  [ShiftRightModule c.spectrum U] [FiniteDimensional ℝ U] {X : SlopeInstability.Directions Dir E}
open Peel.Fibres SlopeInstability
open scoped RealInnerProductSpace

structure Setting (𝔣 : Fibres ι c α) [𝔣.Gridded] (V : Vars c) (p : ShiftEquivariantMap U (Axis c → c.spectrum.N)) (S : DegreeData γ X) (χ : Dir → Dir → ℝ) where
  j : γ → α
  map_inf (a b) : j (a ⊓ b) = j a ⊓ j b
  rk_eq (a) : rk (j a) = rk (j ⊥) + rk a
  onto {Y} : j ⊥ ≤ Y → Y ≤ j ⊤ → ∃ a, j a = Y
  inl : U → Dir
  form : E →ₗ[ℝ] Form U
  ev_inl (u g) : X.ev (inl u) g = form g u
  mixed_inl (x u g h) : X.mixed (inl x) (inl u) g h = ⟪(form g).kappa x u, (form h).kappa x u⟫
  R : Dir → c.spectrum.N → Direction 𝔣 V.axes
  R_inl (u φ) : R (inl u) φ = .probe 𝔣 V.axes (p u) φ
  other (v) : (∃ u, inl u = v) ∨ (∀ φ, R v φ = R v 0) ∧ (R v 0).Untwisted V ∧ ∀ x, X.mixed (inl x) v = 0
  mem {a} (v) : S.Fin a → ((R v 0).D V).C (j a)
  d_eq {a} (v) : S.Fin a → ((R v 0).D V).d (j a) = ((R v 0).D V).d (j ⊥) + X.ev v (S.deg a)
  base : Form U
  base_eq (u) : 𝔣.deg V (p u) (j ⊥) = base u
  fin {P : Construction.Mixture Dir} {a} : P.Positive X.forms → 𝔣.IsAmbientSubsheaf V (j a) → (∀ v ∈ P.support, ((R v 0).D V).C (j a)) → S.Fin a
  finite_along_probe {P : Construction.Mixture Dir} {Y} : P.Positive X.forms → 𝔣.IsAmbientSubsheaf V Y → (∀ v ∈ P.support, ((R v 0).D V).C Y) → ∀ u, 𝔣.Fin V (p u) Y
  bot (v) : ((R v 0).D V).Bounded (j ⊥)
  top (v) : ((R v 0).D V).Bounded (j ⊤)
  roch {x D} (d : V.Lifts (p x) D) (v) {δ : ℝ} : 0 < δ → ∀ᶠ a in atTop,
    a * (((R v 0).D V).d (j ⊤) - ((R v 0).D V).d (j ⊥)) + χ (inl x) v - δ ≤ (R v 0).q d.fits (j ⊤) a - (R v 0).q d.fits (j ⊥) a

namespace Setting
variable {𝔣 : Fibres ι c α} [𝔣.Gridded] {V : Vars c} {p : ShiftEquivariantMap U (Axis c → c.spectrum.N)} {S : DegreeData γ X} {χ : Dir → Dir → ℝ} (T : Setting 𝔣 V p S χ)
  (P : Construction.Mixture Dir) (φ : Dir → c.spectrum.N) {a b : γ} {x : U} {D : Axis c → Z → ℝ} {Y : α} {r : ℕ → ℝ}

abbrev mix : Direction 𝔣 V.axes := .mix (fun v : P.support => P v) (fun v => NNReal.coe_pos.2 (Finsupp.mem_support_iff.1 v.2).bot_lt) fun v => T.R v (φ v)

theorem _root_.GaussianFoundations.Points.Construction.Peel.sum_support (f : Dir → ℝ) : ∑ v : P.support, P v * f v = P.eval f := by
  rw [Mixture.eval_eq, ← Finset.sum_coe_sort P.support]

theorem R_base (v t) : (T.R v t).D V = (T.R v 0).D V := by
  obtain ⟨u, rfl⟩ | h := T.other v
  exacts [by simp only [T.R_inl, Direction.probe_D_eq_of_axes_subset le_rfl], by rw [h.1]]

theorem mix_base : (T.mix P φ).D V = (T.mix P 0).D V := by simp only [Direction.mix_D, T.R_base _ (φ _), Pi.zero_apply]
theorem mix_d (Y) : ((T.mix P 0).D V).d Y = P.eval fun v => ((T.R v 0).D V).d Y := sum_support P fun v => ((T.R v 0).D V).d Y
theorem mono : Monotone T.j := .of_map_inf T.map_inf
theorem dist_eq (a b) : dist (T.j a) (T.j b) = dist a b := by simp only [dist_eq_excess_add_excess, excess_eq_rank_sub_rank_inf₂, ← T.map_inf, T.rk_eq a, T.rk_eq b, T.rk_eq (_ ⊓ _), add_sub_add_left_eq_sub]

theorem probe (h : S.Fin a) (u) : 𝔣.Fin V (p u) (T.j a) ∧ 𝔣.deg V (p u) (T.j a) = (T.base + T.form (S.deg a)) u := by
  have := And.intro (T.mem (T.inl u) h) (T.d_eq (T.inl u) h)
  rwa [T.R_inl, Direction.probe_D_eq_of_axes_subset le_rfl, Fibres.probe_d_eq_deg, Fibres.probe_d_eq_deg, T.base_eq, T.ev_inl] at this

theorem mix_mem (h : S.Fin a) : ((T.mix P 0).D V).C (T.j a) := ⟨sh_of_fin (T.probe h 0).1, fun v => T.mem v h⟩

theorem mix_d_eq (h : S.Fin a) : ((T.mix P 0).D V).d (T.j a) = ((T.mix P 0).D V).d (T.j ⊥) + S.along (X.mix P) a := by
  simp only [mix_d, T.d_eq _ h, Mixture.eval_fun_add]; rfl

theorem mix_bounded (h : ∀ v, ((T.R v 0).D V).Bounded Y) : ((T.mix P 0).D V).Bounded Y := by
  rw [Direction.mix_D]; exact Direction.bounded_mix _ _ (Direction.sh _ (h (T.inl 0)).mem) (h ·)

include T in
theorem boundedSlopes : S.BoundedSlopes := fun v =>
  have H {a} (f : S.Fin a) (h : ((T.R v 0).D V).Bounded (T.j a)) : SlopeInstability.Bounded S.Fin (S.along (X.ev v)) a := h.imp fun K p b m => by
    have := p.le (T.mem v m); rw [T.d_eq v m, T.d_eq v f, T.dist_eq] at this; unfold DegreeData.along; linarith
  ⟨H (S.isDegree v).isLat.bot (T.bot v), H (S.isDegree v).isLat.top (T.top v)⟩

theorem inside {P : Construction.Mixture Dir} (pos : P.Positive X.forms) (x) : Inside ((T.mix P 0).D V) (𝔣.along V .univ (p x)) S P (T.inl x) T.j 1 where
  pos := one_pos
  map_inf := T.map_inf
  rk_eq a := by rw [one_mul, T.rk_eq]
  onto m l h := by obtain ⟨a, rfl⟩ := T.onto l h; exact ⟨a, T.fin pos m.1 fun v h => m.2 ⟨v, h⟩, rfl⟩
  mem h := ⟨T.mix_mem P h, (T.probe h x).1, .of_forall fun _ => on_univ _⟩
  d_eq h := by rw [one_mul, T.mix_d_eq P h]
  along_eq h := by simp [(T.probe h x).2, T.base_eq, DegreeData.along, T.ev_inl]
  bot := T.mix_bounded P T.bot
  top := T.mix_bounded P T.top

theorem bounded {P : Construction.Mixture Dir} (pos : P.Positive X.forms) (f : S.Fin a) (h : SlopeInstability.Bounded S.Fin (S.along (X.mix P)) a) :
    ((T.mix P 0).D V).Bounded (T.j a) := h.elim fun K k =>
  (T.mix_bounded P T.bot).of_between (K := K) (T.mix_bounded P T.top) (T.mix_mem P f) (T.mono bot_le) (T.mono le_top) fun _ m l h => by
    obtain ⟨b, g, rfl⟩ := (T.inside pos 0).onto m l h
    rw [T.mix_d_eq P f, T.mix_d_eq P g, T.dist_eq]; linarith [k b g]

variable [CompleteSpace α] (d : V.Lifts (p x) D) {P}

theorem tendsto_chi (m : (T.mix P 0).Moderate V (p x) Y r) :
    Tendsto (fun w => (T.mix P 0).q d.fits Y w - w * ((T.mix P 0).D V).d Y) atTop (𝓝 ((T.mix P 0).chi d.fits Y)) :=
  m.tendsto_chi le_rfl d <| Direction.untwisted_mix le_rfl fun v =>
    (T.other v).elim (fun ⟨u, e⟩ => by rw [Pi.zero_apply, ← e, T.R_inl]; exact Direction.untwisted_probe_zero) (·.2.1)

theorem finite (m : (T.mix P 0).Moderate V (p x) Y r) {v} (h : v ∈ P.support) (t w) : (T.R v t).Finite d.fits.wide (𝔣.ev V D Y) w :=
  ((m.congr (T.mix_base P fun _ => t)).finite le_rfl d w).of_mix ⟨v, h⟩

theorem q_mix (m : (T.mix P 0).Moderate V (p x) Y r) {w} (z : 0 < w) : (T.mix P φ).q d.fits Y w = P.eval fun v => (T.R v (φ v)).q d.fits Y w := by
  rw [Direction.q_mix le_rfl d m.fin (fun v => T.finite d m v.2 _) z, ← sum_support]

theorem tendsto_twist (f : S.Fin a) (m : (T.mix P 0).Moderate V (p x) (T.j a) r) {u} (h : T.inl u ∈ P.support) (t) :
    Tendsto (fun w => (T.R (T.inl u) t).q d.fits (T.j a) w - (T.R (T.inl u) 0).q d.fits (T.j a) w) atTop
      (𝓝 (-2 * ⟪(T.base + T.form (S.deg a)).kappa x u, t⟫ - rk (T.j a) * ‖t‖ ^ 2)) := by
  refine d.tendsto_twist_general (l := 𝔣.l) (Y := 𝔣.fib (T.j a)) (Q := fun w t => (T.R (T.inl u) t).q d.fits (T.j a) w) ?_ ?_ (fun μ => ?_) t
  · filter_upwards [𝔣.fib_rk (T.j a), m.fin, Vars.eventually_forall_deg (p := p) (Y := 𝔣.fib (T.j a)) (g := T.base + T.form (S.deg a)) fun u =>
      ((T.probe f u).1.and (deg_general (T.probe f u).1)).mono fun _ h => ⟨h.1.1, h.1.2, h.2.trans (T.probe f u).2⟩] with _ r h e using ⟨r, h.2, e⟩
  · filter_upwards [eventually_gt_atTop (-V.ν D)] with w z t
    have := T.finite d m h t (w + V.ν D)
    rw [T.R_inl] at this ⊢
    filter_upwards [this.general rfl (moving_ev d m.fin) (by linarith), (is_ev (sh_of_fin m.fin) D).1] with _ h e; rwa [e] at h
  · convert m.tendsto_increment le_rfl d (T.tendsto_chi d m) ⟨_, h⟩ μ using 3
    rw [T.R_inl, Direction.probe_D_eq_of_axes_subset le_rfl]; exact (T.probe f u).2.symm

theorem exists_twist (x : U) (g : E) : ∃ φ : Dir → c.spectrum.N, ∀ {D} (d : V.Lifts (p x) D) v, v ∈ P.support → ∃ K, ∀ {a r}, S.Fin a →
    (T.mix P 0).Moderate V (p x) (T.j a) r → Tendsto (fun w => (T.R v (φ v)).q d.fits (T.j a) w - (T.R v 0).q d.fits (T.j a) w) atTop
      (𝓝 (K + 2 * X.mixed (T.inl x) v (S.deg a) g - rk a * X.mixed (T.inl x) v g g)) := by
  classical
  refine ⟨fun v => if h : ∃ u, T.inl u = v then -(T.form g).kappa x h.choose else 0, fun d v m => ?_⟩
  dsimp only; split_ifs with h
  · have e := h.choose_spec
    generalize h.choose = u at e; subst e
    refine ⟨2 * ⟪T.base.kappa x u, (T.form g).kappa x u⟫ - rk (T.j ⊥) * ‖(T.form g).kappa x u‖ ^ 2, fun {a _} f k => ?_⟩
    convert T.tendsto_twist d f k m _ using 2; simp [T.mixed_inl, T.rk_eq a, inner_add_left]; ring
  · exact ⟨0, by simp [((T.other v).resolve_left h).2.2]⟩

theorem le_chi : P.eval (χ (T.inl x)) ≤ (T.mix P 0).chi d.fits (T.j ⊤) - (T.mix P 0).chi d.fits (T.j ⊥) := le_of_forall_sub_le fun ε z => by
  obtain ⟨δ, z, e⟩ := exists_pos (eventually_mul_le (P.eval 1) z)
  have lat := (S.isDegree (T.inl 0)).isLat
  have m := Direction.Moderate.price_moderate_of_slopeTailBound (T.mix_bounded P T.bot).choose_spec (T.probe lat.bot x).1
  have m' := Direction.Moderate.price_moderate_of_slopeTailBound (T.mix_bounded P T.top).choose_spec (T.probe lat.top x).1
  refine ge_of_tendsto ((T.tendsto_chi d m').sub (T.tendsto_chi d m)) ?_
  filter_upwards [P.support.eventually_all.2 fun v _ => T.roch d v z, eventually_gt_atTop 0] with w h l
  have := Finset.sum_le_sum fun v m => mul_le_mul_of_nonneg_left (h v m) (P v).coe_nonneg
  simp only [← Mixture.eval_eq, Mixture.eval_fun_add, Mixture.eval_fun_sub, Mixture.eval_const_mul] at this
  simp only [← Mixture.eval_mul_const, Pi.one_apply, one_mul] at e
  simp only [T.q_mix 0 d m l, T.q_mix 0 d m' l, mix_d, Pi.zero_apply]; linarith

theorem le_flagDeg [CompleteSpace γ] (pos : P.Positive X.forms) (x : U) {F G : Flag γ} (finite : F.IsFinite) (mem : F.In S.Fin)
    (cooling : IsMaximisingFlag S.Fin (S.along (X.mix P)) F G) (c : Chain S.Fin) (steps : Set.range c ⊆ Set.range G) :
    P.eval (fun v => χ (T.inl x) v + S.mean c fun g => X.mixed (T.inl x) v g g) + flagDeg (S.along (X.ev (T.inl x))) F ≤ flagDeg (S.along (X.ev (T.inl x))) G := by
  have d := V.lifts (p x)
  rw [Mixture.eval_fun_add, ← S.mean_eval]
  refine (T.inside pos x).le_flagDeg T.boundedSlopes pos finite mem cooling c steps ((T.mix P 0).chi d.fits) (by rw [one_mul]; exact T.le_chi d) fun a b g f f' _ y y' e δ z => ?_
  obtain ⟨φ, H⟩ := T.exists_twist (P := P) x g
  choose! K H using H d
  have m := Direction.Moderate.price_moderate_of_slopeTailBound y.choose_spec (T.probe f x).1
  have m' := Direction.Moderate.price_moderate_of_slopeTailBound y'.choose_spec (T.probe f' x).1
  have G := tendsto_finsetSum P.support fun v h => ((H v h f' m').sub (H v h f m)).const_mul (P v : ℝ)
  simp only [← Mixture.eval_eq] at G
  rw [show (fun v => K v + 2 * _ - _ - _) = fun v => (rk b - rk a) * X.mixed (T.inl x) v g g by ext v; simp [← eq_sub_iff_add_eq.1 e]; ring, Mixture.eval_const_mul] at G
  refine Eventually.frequently ?_
  filter_upwards [eventually_gt_atTop 0, tendsto_natCast_atTop_atTop.eventually ((((T.tendsto_chi d m').sub (T.tendsto_chi d m)).add G).eventually_const_le (sub_lt_self _ z))]
    with n z l
  refine ⟨((T.mix P φ).q d.fits · n), ?_, ?_⟩
  · have := (T.mix P φ).windows le_rfl d (T.mix_base P φ ▸ fun Y m => T.finite_along_probe pos m.1 (fun v h => m.2 ⟨v, h⟩) x) z
    rw [T.mix_base] at this; simpa only [along_h0, Int.cast_natCast]
  · simp only [T.q_mix _ d m (Nat.cast_pos.2 z), T.q_mix _ d m' (Nat.cast_pos.2 z), Mixture.eval_fun_sub, Pi.zero_apply] at l ⊢; linarith

end Setting
end GaussianFoundations.Points.Construction.Peel

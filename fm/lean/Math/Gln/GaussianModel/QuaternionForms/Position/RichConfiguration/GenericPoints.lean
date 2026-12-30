import Gln.GaussianModel.QuaternionForms.Position.RichConfiguration.Cone

noncomputable section
namespace QuaternionForms.Position
open Set Function Filter Topology MeasureTheory
open ConfigurationRing (var)
set_option linter.unusedSectionVars false

theorem support_map_of_on {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [T2Space Y]
    [MeasurableSpace Y] [BorelSpace Y] {μ : Measure X} [μ.Regular] {f : X → Y} (m : Measurable f) (c : ContinuousOn f μ.support) :
    (μ.map f).support = f '' μ.support := by
  have k := (μ.isClosed_support.isCompact.image_of_continuousOn c).isClosed
  have ae : ∀ᵐ x ∂μ, x ∈ μ.support := μ.support_mem_ae_of_innerRegular
  refine (Measure.support_subset_of_isClosed k ((ae_map_iff m.aemeasurable k.measurableSet).2 (ae.mono fun _ => mem_image_of_mem f))).antisymm ?_
  rintro _ ⟨x, h, rfl⟩
  refine (Measure.mem_support_iff_forall _).2 fun N n => ((Measure.mem_support_iff_forall _).1 h _ (eventually_nhdsWithin_iff.1 (c x h n))).trans_le ?_
  exact (measure_mono_ae (ae.mono fun x m (h : x ∈ μ.support → f x ∈ N) => h m)).trans (Measure.le_map_apply m.aemeasurable N)

variable {F D B R κ : Type} [VField F] [VComplete F] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] [NRing R] [NRing B] [HasConst B]
  {d : Const F →ᵣ R} {c : Const F →ᵣ B} {S : Scaling F D} {Δ : Disc S}

namespace Ground
variable (Γ : Ground Δ)

def sphere (τ : ℝ) : Measure Γ.Cone := (gen Δ Γ.pt τ).map (Γ.spot (fun i => var F (some i)) (var F none))

def Shows (q : Pt (ConfigurationRing F κ)) (a : κ → Γ.Cone) : Prop := ∃ (R : Type) (_ : NRing R) (_ : HasConst R) (d : Const F →ᵣ R) (p : Pt R) (m : Γ.ι → Point d) (x : κ → Point d),
  conf p x = q ∧ ∀ j, Γ.Lands p m (x j) (a j)

variable {Γ} {y : Pt B} {p : Pt R} {m : Γ.ι → Point c} {x : Point c} {a b : Γ.Cone} {P : Profile D} {τ : ℝ}

theorem Lands.old (h : Γ.Lands y m x a) (V : Vars c d κ) (e : p.comap V.alg = y) : Γ.Lands p (fun i => V.old (m i)) (V.old x) a := by
  have := (lands_configuration_var_iff (fun o : Option Γ.ι => o.elim x m) some none).2 h
  rwa [← e, ← configuration_extendedPoint, lands_configuration_var_iff] at this

theorem map_sphere (V : Vars c d Unit) (e : conf y m = Γ.pt) (τ) : (Δ.gauss V y (Real.exp τ)).map (Γ.spot (fun i => V.old (m i)) (V.var ())) = Γ.sphere τ := by
  rw [sphere, ← e, ← map_gen V m (lands_member e Γ.nonempty.some).good, Measure.map_map (by fun_prop) (continuous_configuration _).measurable]
  refine congrArg (Measure.map · _) (funext fun p => ?_)
  have : Γ.raw (conf p fun o : Option Γ.ι => o.elim (V.var ()) fun i => V.old (m i)) (fun i => var F (some i)) (var F none) =
    Γ.raw p (fun i => V.old (m i)) (V.var ()) := by simp [raw]
  classical
  exact congrArg (fun r => if h : r ∈ Γ.rawPointClosure then (⟨r, h⟩ : Γ.Cone) else Γ.member Γ.nonempty.some) this.symm

theorem lands_new (V : Vars c d κ) (e : conf y m = Γ.pt) (h : p.comap V.alg = y) {x} (g : Good p x) :
    Γ.Lands p (fun i => V.old (m i)) x (Γ.spot (fun i => V.old (m i)) x p) := lands_spot (by rwa [configuration_extendedPoint, h]) g

theorem of_support (V : Vars c d Unit) [y.IsAnchored] (h : p ∈ (Δ.gauss V y (Real.exp τ)).support) : p.comap V.alg = y ∧ Good p (V.var ()) ∧ lev p (V.var ()) = τ :=
  And.imp_right depth_iff.1 <| Measure.support_subset_of_isClosed
    ((isClosed_eq (Pt.continuous_comap _) continuous_const).inter (isClosed_eq (V.var ()).continuous_depthAt continuous_const)) (Δ.ae_gauss V (Real.exp_pos τ)) h

theorem anchored (e : conf y m = Γ.pt) : y.IsAnchored := (lands_member e Γ.nonempty.some).good.anchored

theorem support_sphere (V : Vars c d Unit) (e : conf y m = Γ.pt) (τ) :
    (Γ.sphere τ).support = Γ.spot (fun i => V.old (m i)) (V.var ()) '' (Δ.gauss V y (Real.exp τ)).support := by
  have := anchored e
  rw [← map_sphere V e]
  exact support_map_of_on (by fun_prop) ((continuousOn_spot _ _).mono fun p h => ⟨by rwa [configuration_extendedPoint, (of_support V h).1], (of_support V h).2.1⟩)

theorem level_of_support (h : a ∈ (Γ.sphere τ).support) : a.1.1 = τ := by
  rw [support_sphere (Vars.option F _) (conf_var Γ.pt)] at h
  obtain ⟨p, k, rfl⟩ := h
  obtain ⟨e, g, l⟩ := of_support _ k
  exact (lands_new _ (conf_var _) e g).lev.symm.trans l

section
variable {q : Pt (ConfigurationRing F κ)} {a : κ → Γ.Cone}

theorem exists_shows (a : κ → Γ.Cone) : ∃ q, Γ.Shows q a := let ⟨_, h⟩ := exists_ext a; ⟨_, _, _, inferInstance, _, _, _, _, rfl, h⟩

theorem Shows.lev (h : Γ.Shows q a) (j) : Good q (var F j) ∧ lev q (var F j) = (a j).1.1 := by
  obtain ⟨_, _, _, _, p, m, x, rfl, h⟩ := h; simp [(h j).good, (h j).lev]

theorem Shows.gr (h : Γ.Shows q a) (i j) (o : Off P ((a i).1.1 - (a j).1.1)) : gr Δ P q (var F i) (var F j) = Γ.green P (a i) (a j) := by
  obtain ⟨_, _, _, _, p, m, x, rfl, h⟩ := h; rw [gr_configuration_var, (h i).gr (h j) o]

theorem Shows.generic [ne : Nonempty κ] (h : Γ.Shows q a) (τ) : (∀ r ∈ (gen Δ q τ).support, ∃ b ∈ (Γ.sphere τ).support, Γ.Shows r (·.elim b a)) ∧
    ∀ b ∈ (Γ.sphere τ).support, ∃ r ∈ (gen Δ q τ).support, Γ.Shows r (·.elim b a) := by
  obtain ⟨B, _, _, c, y, m, x, rfl, h⟩ := h
  have e := (h ne.some).ext
  have := anchored e
  let V := Vars.tensor c
  rw [support_sphere V e, ← map_gen V x (h ne.some).good, support_map_of_on (continuous_configuration _).measurable (continuous_configuration _).continuousOn]
  constructor <;> rintro _ ⟨p, k, rfl⟩ <;> refine ⟨_, ⟨p, k, rfl⟩, _, _, inferInstance, _, p, fun i => V.old (m i), _, rfl, ?_⟩ <;> rintro (_ | j)
  all_goals first | exact lands_new V e (of_support V k).1 (of_support V k).2.1 | exact (h j).old V (of_support V k).1

theorem exists_common {Γ' : Ground Δ} {a : Γ.Cone} {b : Γ'.Cone} (e : a.1.1 = b.1.1) : ∃ q, (Γ.Shows q fun _ : Unit => a) ∧ Γ'.Shows q fun _ => b := by
  obtain ⟨q, h⟩ := exists_shows fun _ : Unit => a
  obtain ⟨r, k⟩ := exists_shows fun _ : Unit => b
  exact ⟨q, h, ConfigurationRing.eq_of_depth (p := r) (q := q) (fun i => by rw [depth_iff.2 (h.lev i), depth_iff.2 (k.lev i), e]) ▸ k⟩

end

instance : IsProbabilityMeasure (Γ.sphere τ) := ⟨by rw [sphere, Measure.map_apply (by fun_prop) .univ]; simp⟩

theorem green_add {Q} (o : Off (P + Q) (a.1.1 - b.1.1)) : Γ.green (P + Q) a b = Γ.green P a b + Γ.green Q a b := by
  obtain ⟨q, f, g⟩ := exists_two a b
  rw [← f.gr g o, ← f.gr g (o.mono fun _ => by simp), ← f.gr g (o.mono fun _ => by simp), gr_add g.good (f.lev ▸ g.lev ▸ o)]

theorem exists_twin (a : Γ.Cone) :
    ∃ b ∈ (Γ.sphere a.1.1).support, ∀ τ, ∀ w ∈ (Γ.sphere τ).support, ∀ P, Off P (w.1.1 - a.1.1) → Γ.green P w a = Γ.green P w b := by
  obtain ⟨o, m⟩ := (Γ.sphere a.1.1).nonempty_support (IsProbabilityMeasure.ne_zero _)
  obtain ⟨q, h, k⟩ := exists_common (level_of_support m)
  obtain ⟨q, s, h⟩ := (h.generic _).2 o m
  obtain ⟨b, n, k⟩ := (k.generic _).1 q s
  refine ⟨b, n, fun τ w t P off => ?_⟩
  obtain ⟨q, s, k⟩ := (k.generic _).2 w t
  obtain ⟨z, u, h⟩ := (h.generic _).1 q s
  have h := h.gr (P := P) none
  have k := k.gr (P := P) none
  rw [level_of_support t] at off
  simp only [Option.forall, Option.elim, level_of_support u, level_of_support m, level_of_support t, level_of_support n] at h k
  rw [← k.2.2 () off, ← k.2.1 off, h.2.2 () off, h.2.1 off]

theorem green_eq_of_generic {w : Γ.Cone} (a : Fin 2 → Γ.Cone) (l : ∀ i, (a i).1.1 = τ) (u : Under P (w.1.1 - τ))
    (e : ∀ t, ∀ w ∈ (Γ.sphere t).support, Off P (w.1.1 - τ) → Γ.green P w (a 0) = Γ.green P w (a 1)) : Γ.green P w (a 0) = Γ.green P w (a 1) := by
  obtain ⟨q, h⟩ := exists_ext fun o : Option (Fin 2) => o.elim w a
  simp only [Option.forall, Option.elim] at h
  obtain ⟨δ, pos, v⟩ := u.room
  have s : Γ.Shows _ a := ⟨_, _, inferInstance, _, q, _, _, rfl, h.2⟩
  rw [← h.1.gr (h.2 0) (l 0 ▸ u.off), ← h.1.gr (h.2 1) (l 1 ▸ u.off)]
  rw [sub_right_comm] at v
  refine gr_eq_of_generic Δ (τ := w.1.1 - δ) (fun i => var F (Sum.inr (some i))) h.1.good (fun i => (h.2 i).good)
    (fun i => by rwa [(h.2 i).lev, l]) (by simpa [h.1.lev]) (Eventually.mono Measure.support_mem_ae_of_innerRegular fun r n => ?_)
  obtain ⟨z, n, k⟩ := (s.generic _).1 r n
  have k (i) := k.gr (P := P) none (some i)
  simp only [Option.elim, l, level_of_support n] at k
  rw [k 0 v.off, k 1 v.off, e _ z n (level_of_support n ▸ v.off)]

theorem mem_support (a : Γ.Cone) : a ∈ (Γ.sphere a.1.1).support := by
  choose t m e using exists_twin (Γ := Γ)
  have l (a) := level_of_support (m a)
  have inner (a w : Γ.Cone) {P} (u : Under P (w.1.1 - a.1.1)) : Γ.green P w a = Γ.green P w (t a) := by
    simpa using green_eq_of_generic ![a, t a] (Fin.forall_fin_two.2 ⟨rfl, l a⟩) u fun τ w m o => by simpa using e a τ w m P o
  suffices a = t a by conv => enter [2]; rw [this]
                      exact m a
  refine ext_green (l a).symm fun P w o => ?_
  obtain ⟨A, B, rfl, u, v⟩ := o.split
  have b : Off B (a.1.1 - w.1.1) := o.mono fun _ => by simp
  rw [green_add o, green_add (l a ▸ o), ← green_adj b, ← green_adj (P := B) (a := t a) (l a ▸ b), inner a w (neg_sub a.1.1 _ ▸ v), inner w a u,
    inner w (t a) (l a ▸ u), ← green_adj (P := A) (l w ▸ u.off), ← green_adj (P := A) (a := t a) (by rw [l, l]; exact u.off), e a _ _ (m w) _ (l w ▸ u.off.adj)]

instance : Layered Γ.Cone where
  level a := a.1.1
  continuous_level := Γ.continuous_val.fst
  isCompact_level := isCompact
  law := Γ.sphere
  ae_level _ := mem_of_superset Measure.support_mem_ae fun _ => level_of_support
  mem_support := mem_support
  continuous_law {f} c := continuous_iff_continuousAt.2 fun τ => by
    have k := (isClosed_eq (continuous_configuration fun i : Γ.ι => var F (some i)) (continuous_const (y := Γ.pt))).inter (isClosed_lev (var F none) (isCompact_closedBall τ 1))
    obtain ⟨g, e⟩ := ContinuousMap.exists_restrict_eq k ⟨_, (c.comp_continuousOn ((continuousOn_spot (Γ := Γ) (fun i => var F (some i)) (var F none)).mono
      fun _ h => ⟨h.1, h.2.1⟩)).domRestrict⟩
    refine ((Variety.continuousAt_integral_gauss (Z := Δ.variety (Vars.option F Γ.ι)) (y := Γ.pt) (by simp [Real.exp_pos]) g.continuous).comp
      (f := fun τ _ => (Real.exp τ).toNNReal) (by fun_prop)).congr (mem_of_superset (Metric.closedBall_mem_nhds τ one_pos) fun x m => ?_)
    refine .trans (integral_congr_ae ((ae_gen x).mono fun p h => ?_)) (integral_map (by fun_prop) c.aestronglyMeasurable).symm
    exact congr($e ⟨p, h.1, h.2.1, h.2.2 ▸ m⟩)

theorem Lands.level {m : Γ.ι → Point d} {x} (h : Γ.Lands p m x a) : Position.lev p x = level a := h.lev

theorem level_move (σ : D) (a : Γ.Cone) : level (σ • a) = pos σ + level a := by
  obtain ⟨_, f, -⟩ := exists_two a a; rw [← (f.move σ).level, (f.good.move S σ).2, f.level]

instance : Cylinder D Γ.Cone where
  level_smul := level_move
  ker P a b := Real.exp (-((level a + level b) / 2)) * Γ.green P a b
  continuousAt_ker o := .mul (by fun_prop) (continuousAt_green o)
  ker_adj o := by rw [green_adj o, add_comm]
  ker_smul {P a b σ} o := by
    obtain ⟨q, f, g⟩ := exists_two a b
    rw [← f.gr (g.move σ) o, gr_move_right, f.gr g (Off.shift (level_move σ b ▸ o)), ← mul_assoc, ← Real.exp_add, level_move]; ring_nf
  origin P ε e := by
    obtain ⟨δ, pos, h⟩ := Δ.G_boundary P.adj e
    obtain ⟨M, m⟩ := P.compact.isCompact.bddAbove_image continuous_pos.continuousOn
    refine ⟨max (M + 1) (-Real.log δ), fun a b l => ?_⟩
    obtain ⟨q, f, g⟩ := exists_two a b
    have o : Off P (level a - level b) := fun σ s e => by linarith [m ⟨σ, s, rfl⟩, le_of_max_le_left l]
    have k := h _ _ ((var F (.inr 1)).map q.hom) ((var F (.inr 0)).map q.hom)
    rw [Δ.G_adj, ← Δ.greenAt_eq_green_map, ← Point.depthAt, ← Point.depthAt, f.good.depth, g.good.depth, ← ofReal_gr g.good (f.level ▸ g.level ▸ o), f.gr g o, f.level, g.level] at k
    simp only [← ENNReal.ofReal_mul' (Real.exp_nonneg _)] at k
    obtain ⟨u, v⟩ := k (ENNReal.ofReal_le_ofReal (by rw [← Real.exp_log pos, ← Real.exp_add]; gcongr; linarith [le_of_max_le_right l]))
    rw [ENNReal.ofReal_le_ofReal_iff (f.gr g o ▸ gr_nonneg), ← le_div_iff₀ (Real.exp_pos _)] at u
    rw [ENNReal.ofReal_le_ofReal_iff (by have := P.adj.mass_nonneg; positivity), ← div_le_iff₀ (Real.exp_pos _)] at v
    rw [← mul_assoc, ← Real.exp_add, show (level a - level b) / 2 + -((level a + level b) / 2) = -level b by ring, Real.exp_neg, inv_mul_eq_div]
    simp only [mul_comm (P _), ← P.mass_adj]
    exact abs_le.2 ⟨by linarith, by linarith⟩

theorem green_eq (P : Profile D) (a b : Γ.Cone) : Γ.green P a b = Real.exp ((level a + level b) / 2) * ker P a b :=
  .symm (show _ * (_ * _) = _ by simp [Real.exp_neg])

theorem mean_sq {t : ℝ} (o : Off P t) (a b : Γ.Cone) : mean (fun z => ker P z a ^ 2) (t + level a) = mean (fun z => ker P z b ^ 2) (t + level b) := by
  have key {q} {a : Γ.Cone} (h : Γ.Shows q fun _ : Unit => a) : ∫ r, gr Δ P r (var F none) (var F (some ())) ^ 2 ∂gen Δ q (t + level a) =
      Real.exp (t / 2 + level a) ^ 2 * mean (fun z => ker P z a ^ 2) (t + level a) := by
    obtain ⟨B, _, _, c, y, m, x, rfl, h⟩ := h
    have := anchored (h ()).ext
    let V := Vars.tensor c
    have i := (integrable_law_of_on (τ := t + level a) ((continuousOn_ker (P := P) (b := a) (by simpa)).fun_pow 2)).1
    rw [mean, show law (t + level a) = _ from (map_sphere V (h ()).ext _).symm] at *
    rw [← map_gen V x (h ()).good, integral_map (continuous_configuration _).aemeasurable (by fun_prop), integral_map (by fun_prop) i, ← integral_const_mul]
    refine integral_congr_ae ((Δ.ae_gauss V (Real.exp_pos _)).mono fun p e => ?_)
    have n := lands_new V (h ()).ext e.1 (depth_iff.1 e.2).1
    have l := n.level.symm.trans (depth_iff.1 e.2).2
    simp only [gr_configuration_var, Option.elim]
    generalize Γ.spot _ _ p = z at n l
    rw [n.gr ((h ()).old V e.1) (show Off P (level z - level a) by simpa [l]), green_eq, l]; ring_nf
  obtain ⟨q, h⟩ := exists_shows fun _ : Unit => a
  obtain ⟨r, k⟩ := exists_shows fun _ : Unit => b
  have := (h.lev ()).1.anchored
  have p := Real.exp_pos (level b - level a)
  obtain rfl : r = q.scale (Real.exp (level b - level a)) := ConfigurationRing.eq_of_depth fun i => by
    rw [Point.depthAt_scale _ p, depth_iff.2 (h.lev i), depth_iff.2 (k.lev i), ← ENNReal.ofReal_mul p.le, ← Real.exp_add]
    exact congr(.ofReal (Real.exp $((sub_add_cancel ..).symm)))
  have := key k
  rw [gen, show Real.exp (t + level b) = Real.exp (level b - level a) * Real.exp (t + level a) by rw [← Real.exp_add]; ring_nf,
    Δ.gauss_scale _ (Real.exp_pos _) p, integral_map (Pt.continuous_scale p).aemeasurable (by fun_prop)] at this
  simp only [gr, Δ.greenAt_scale₂ _ _ p, ENNReal.toReal_mul, ENNReal.toReal_ofReal p.le, mul_pow, integral_const_mul] at this key
  rw [key h, ← mul_assoc, ← mul_pow, ← Real.exp_add, show level b - level a + (t / 2 + level a) = t / 2 + level b by ring] at this
  exact mul_left_cancel₀ (by simp) this

variable (Γ) in
structure Matches (q : Pt (ConfigurationRing F κ)) (a : κ → Γ.Cone) : Prop where
  lev (j) : Good q (var F j) ∧ lev q (var F j) = level (a j)
  gr {P : Profile D} (i j) : Off P (level (a i) - level (a j)) → gr Δ P q (var F i) (var F j) = Γ.green P (a i) (a j)

theorem Shows.matches {q} {a : κ → Γ.Cone} (h : Γ.Shows q a) : Γ.Matches q a := ⟨h.lev, h.gr⟩

theorem exists_common_configuration (Γ : Ground Δ) {Γ' : Ground Δ} {s : Set Γ'.Cone} (f : s.Finite) :
    ∃ (κ : Type) (_ : Nonempty κ) (q : Pt (ConfigurationRing F κ)) (a b : _), Γ'.Shows q a ∧ Γ.Shows q b ∧ s ⊆ range a := by
  induction s, f using Set.Finite.induction_on with
  | empty =>
    obtain ⟨b, e⟩ := (ae_level (C := Γ.Cone) (level (Γ'.member Γ'.nonempty.some))).exists
    obtain ⟨q, h, k⟩ := exists_common e.symm
    exact ⟨_, inferInstance, q, _, _, h, k, by simp⟩
  | @insert x s _ _ i =>
    obtain ⟨κ, _, q, a, b, h, k, l⟩ := i
    obtain ⟨q, m, h⟩ := (h.generic _).2 x (mem_support x)
    obtain ⟨y, -, k⟩ := (k.generic _).1 q m
    exact ⟨_, inferInstance, q, _, _, h, k, insert_subset ⟨none, rfl⟩ (l.trans (range_subset_iff.2 fun i => ⟨some i, rfl⟩))⟩

theorem exists_matches (Γ : Ground Δ) (q : Pt (ConfigurationRing F κ)) (g : ∀ j, Good q (var F j)) : ∃ a, Γ.Matches q a := by
  classical
  have fin (s : Finset κ) : ∃ a, Γ.Matches (conf q fun j : s => var F j.1) a := by
    cases isEmpty_or_nonempty s; · exact ⟨isEmptyElim, isEmptyElim, isEmptyElim⟩
    obtain ⟨Γ', f, e⟩ := exists_ground Δ (conf q fun j : s => var F j.1) (by simp [g])
    have m : Γ'.Shows _ fun j => Γ'.member (f j) := ⟨_, _, inferInstance, _, _, _, _, e, fun j => lands_member (conf_var _) _⟩
    obtain ⟨ι, _, r, a, b, h, k, l⟩ := Γ.exists_common_configuration (finite_range fun j => Γ'.member (f j))
    choose t l using range_subset_iff.1 l
    have lv (i) : (a i).1.1 = (b i).1.1 := (h.lev i).2.symm.trans (k.lev i).2
    simp only [← l] at m
    refine ⟨fun j => b (t j), fun j => (m.lev j).imp_right (·.trans (lv _)), fun {P} i j o => ?_⟩
    have : Off P ((a (t i)).1.1 - (a (t j)).1.1) := by rwa [lv, lv]
    rw [m.gr i j this, ← h.gr _ _ this, k.gr _ _ o]
  choose a h using fin
  choose o e using fun j => (ae_level (C := Γ.Cone) (lev q (var F j))).exists
  let b (j s) := if m : j ∈ s then a s ⟨j, m⟩ else o j
  have l (j s) : level (b j s) = lev q (var F j) := by
    simp only [b]; split_ifs with m; exacts [by simpa using ((h s).lev ⟨j, m⟩).2.symm, e j]
  obtain ⟨u, top⟩ := Ultrafilter.exists_le (atTop : Filter (Finset κ))
  choose z m t using fun j => (isCompact_level (isCompact_singleton (x := lev q (var F j)))).ultrafilter_le_nhds' (u.map (b j)) (univ_mem' (f := u.1) (l j))
  refine ⟨z, fun j => ⟨g j, (m j).symm⟩, fun {P} i j o => tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds
    ((continuousAt_green o).tendsto.comp (Tendsto.prodMk_nhds (f := u.1) (t i) (t j))) ?_⟩
  filter_upwards [top (eventually_ge_atTop {i, j})] with s n
  have n : i ∈ s ∧ j ∈ s := ⟨n (by simp), n (by simp)⟩
  rw [show level (z i) = _ from m i, show level (z j) = _ from m j, ← l i s, ← l j s] at o
  simp only [comp, uncurry, b, n, dite_true] at o ⊢
  simpa using (h s).gr _ _ o

end Ground
end QuaternionForms.Position

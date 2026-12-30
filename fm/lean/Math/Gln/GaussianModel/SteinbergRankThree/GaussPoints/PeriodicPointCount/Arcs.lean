import Gln.GaussianModel.SteinbergRankThree.GaussPoints.PeriodicPointCount.FrobeniusGraphOrders
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.PeriodicPointCount.CentralFrobenius
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.OrderCalculus.Orders
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.TrivialValuation
import Gln.GaussianModel.SteinbergRankThree.Frames.Classes
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.VarietyTheory

noncomputable section
namespace SteinbergRankThree.Gauss.Count
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology RankTwoForms RankTwoForms.ValuedField Separation.Tubes Hodge Hodge.Variety
open scoped NNReal

variable [Datum] {Z : Flow} {K : Lin} [Tensor K] [Complete K] {W : Weil Z} {σ : Action Z K} {𝓜 : Model W σ} {R : 𝓜.S.Laws} {ε : ℝ}
  {P : Path 𝓜 → Prop} {X N A : 𝓜.Fn.Sub Unit} {𝒳 : Set (𝓜.Fn.Sub Unit)}

theorem continuous_action {H : Type} [Group H] [TopologicalSpace H] {L : Lin} [Tensor L] (ρ : Action H L) :
    Continuous fun p : H × L.Sub Unit => ρ p.1 p.2 :=
  continuous_prod_of_continuous_lipschitzWith' _ 1 (fun g => .mk_one fun X Y => ((ρ g).dist_eq X Y).le) ρ.continuous

theorem eventually_forall_dist (c : IsCompact 𝒳) (e : 0 < ε) : ∀ᶠ u in 𝓝 1, ∀ X ∈ 𝒳, dist (tr 𝓜 u X) X ≤ ε :=
  c.eventually_forall_of_forall_eventually fun X _ => (((continuous_action (tr 𝓜)).dist continuous_snd).tendsto (1, X)).eventually_le_const
    (by simpa [Action.one_apply])

variable (R) in
structure Accuracy where
  𝒳 : Set (𝓜.Fn.Sub Unit)
  compact : IsCompact 𝒳
  subset : 𝒳 ⊆ contactElements R
  δ : ℝ
  pos : 0 < δ

namespace Accuracy
variable (𝒜 ℬ : Accuracy R) {f g : 𝓜.Fn.Sub Unit → ℝ}

def Holds (f : 𝓜.Fn.Sub Unit → ℝ) : Prop := ∀ X ∈ 𝒜.𝒳, f X ≤ 𝒜.δ

@[simps] def half : Accuracy R := { 𝒜 with δ := 𝒜.δ / 2, pos := half_pos 𝒜.pos }

def and : Accuracy R := ⟨𝒜.𝒳 ∪ ℬ.𝒳, 𝒜.compact.union ℬ.compact, Set.union_subset 𝒜.subset ℬ.subset, min 𝒜.δ ℬ.δ, lt_min 𝒜.pos ℬ.pos⟩

variable {𝒜 ℬ}

theorem Holds.left (h : (𝒜.and ℬ).Holds f) : 𝒜.Holds f := fun X m => (h X (.inl m)).trans (min_le_left ..)

theorem Holds.right (h : (𝒜.and ℬ).Holds f) : ℬ.Holds f := fun X m => (h X (.inr m)).trans (min_le_right ..)

theorem Holds.add {h : _ → ℝ} (a : 𝒜.half.Holds f) (b : 𝒜.half.Holds g) (l : ∀ X, h X ≤ f X + g X) : 𝒜.Holds h :=
  fun X m => (l X).trans ((add_le_add (a X m) (b X m)).trans_eq (add_halves _))

end Accuracy

theorem exists_accuracy (h : ∀ᶠ π in near R, P π) : ∃ 𝒜 : Accuracy R, ∀ᶠ π in soundPaths 𝓜, 𝒜.Holds π.gap → P π := by
  obtain ⟨S, s, T, ⟨U, u, sub⟩, h⟩ := eventually_inf.1 h
  rw [nhds_pi, mem_pi] at u
  obtain ⟨I, fin, t, m, l⟩ := u
  obtain ⟨δ, p, k⟩ := (fin.eventually_all.2 fun i _ => eventually_closedBall_subset (m i)).exists_gt
  exact ⟨⟨(↑) '' I, (fin.image _).isCompact, by simp, δ, p⟩, mem_of_superset s fun π a b => h π ⟨a, sub (l fun i j => k i j <| by
    simpa [abs_of_nonneg (a := π.gap i) (exc_nonneg ..)] using b i ⟨i, j, rfl⟩)⟩⟩

theorem eventually_move (h : ∀ᶠ π in soundPaths 𝓜, P π) : ∀ᶠ π in soundPaths 𝓜, ∀ φ, P (π.move φ) := by
  obtain ⟨T, m, l⟩ := (mem_lift'_sets (by exact fun _ _ l _ ⟨s, m, k⟩ => ⟨s, l m, k⟩)).1 h
  exact mem_of_superset (mem_lift' m) fun π ⟨s, i, k⟩ φ => l ⟨s, i, fun χ => by have := k (χ * φ); simp only [𝓜.act.mul_apply] at this; exact this⟩

theorem Kernel.eventually_holds (k : Kernel R) (𝒜 : Accuracy R) :
    ∀ᶠ π : Path 𝓜 in soundPaths 𝓜, π.gap k.B < k.a / 2 → ∃ u ∈ k.O, 𝒜.Holds fun X => exc (red (π.y X)) (red (π.x (tr 𝓜 u X))) := by
  obtain ⟨c, pos, h⟩ := k.gap 𝒜.compact 𝒜.subset 𝒜.pos
  filter_upwards [eventually_isPair h] with π ⟨t, h, p⟩ l
  replace p := p 1
  simp only [𝓜.act.one_apply] at p
  obtain ⟨θ, l, q : 0 < θ⟩ := (((tendsto_excMod_zero _ _).eventually_le_const l).and self_mem_nhdsWithin).exists
  refine (h _ _ _ ⟨p.right, p.left, fun c => (p.const c).symm, fun X a Y b c d => p.const c ▸ p.const d ▸ p.keeps X a Y b c d⟩ θ q
    ((π.far_swap _ q).trans_le l)).imp fun u => .imp_right fun h X m => ?_
  simpa [excess_swap₂ (red (π.x (tr 𝓜 u X)))] using (red_le_excMod ..).trans (h X m)

theorem Accuracy.exists_fine (𝒜 : Accuracy R) :
    ∃ U ∈ 𝓝 1, ∀ k : Kernel R, k.O ⊆ U → ∀ᶠ π in soundPaths 𝓜, π.gap k.B < k.a / 2 → 𝒜.Holds π.gap :=
  ⟨_, eventually_forall_dist 𝒜.compact 𝒜.half.pos, fun k sub => (k.eventually_holds 𝒜.half).mono fun π h l => let ⟨u, m, h⟩ := h l
    h.add (sub m) fun X => (excess_triangle₄ _ (red (π.x (tr 𝓜 u X))) _).trans (add_le_add le_rfl (by grw [red.excess_spec_le, π.x.excess_spec_le, excess_le_dist₂]))⟩

variable {x : Place W σ} (𝓢 : Setting 𝓜 x)

theorem const_baseChange_of_const (c : 𝓜.v.const X) : 𝓢.V.const (𝓢.old X) := 𝓢.toMap.const c

theorem excess_reduction_arc (w : 𝓢.B.Arc) (X Y : 𝓢.B.κ.Sub Unit) : exc (red (w.j X)) (red (w.j Y)) = exc X Y := w.centre.j.excess_hom_eq X Y

def path (w : 𝓢.B.Arc) (y : 𝓢.B.Rat) : Path 𝓜 where
  L := w.κ
  x := w.x.comp 𝓢.old.toPoint
  y := (w.j.toPoint.comp y.x).comp 𝓢.old.toPoint
  const c := (congrArg (fun X => w.j X) (y.const (const_baseChange_of_const 𝓢 c))).trans (w.const (const_baseChange_of_const 𝓢 c)).symm
  flat _ _ := ((w.j.excess_hom_eq ..).trans (excess_reduction_arc 𝓢 w ..).symm).le

theorem ord_const (w : 𝓢.B.Arc) (y) (c : 𝓜.v.const X) (r A) : w.ord r (𝓢.old A) (𝓢.B.c (𝓢.old X)) = ordOf r ((path 𝓢 w y).share X A) := by
  rw [Fibre.Arc.ord, ← w.const (const_baseChange_of_const 𝓢 c)]; rfl

theorem eventually_path (h : ∀ᶠ π in soundPaths 𝓜, P π) : ∀ᶠ x in sound W σ, ∀ (𝓢 : Setting 𝓜 x) (w y), P (path 𝓢 w y) := by
  classical
  obtain ⟨T, m, l⟩ := (mem_lift'_sets (by exact fun _ _ l _ ⟨s, m, k⟩ => ⟨s, l m, k⟩)).1 h
  obtain ⟨t, m⟩ := nonempty_of_mem m
  filter_upwards [eventually_sound 𝓜 t] with x h 𝓢 w y
  exact l ⟨t, m, (h 𝓢 w.κ w.j (w.j.toPoint.comp y.x) w.x w.trivial (fun _ c => congrArg (fun X => w.j X) (y.const c)) fun _ => w.const).keeps⟩

theorem Kernel.eventually_translate (k : Kernel R) (𝒜 : Accuracy R) : ∀ᶠ x in sound W σ, ∀ (𝓢 : Setting 𝓜 x) (z : 𝓢.B.Pt) (y),
    z.gap y (𝓢.old k.B) < k.a / 2 → ∃ u : Gt, u ∈ k.O ∧ 𝒜.Holds fun X => (z.move 𝓢.ρ u).gap y (𝓢.old X) := by
  filter_upwards [eventually_path (k.eventually_holds 𝒜)] with x h 𝓢 z y l
  obtain ⟨L, _, valued, j, t⟩ := exists_trivial z.κ
  let w : z.fibre.Arc := @Fibre.Arc.mk _ _ _ _ { κ := L, j, x := j.toPoint.comp z.x, const _ := rfl } valued t
  obtain ⟨u, m, h⟩ := h 𝓢 w.down y ((w.centre.j.excess_hom_eq ..).trans_lt l)
  exact ⟨u, m, fun X i => le_of_eq_of_le (by simp only [z.type_move, 𝓢.ρ_tr]; exact (w.centre.j.excess_hom_eq ..).symm) (h X i)⟩

structure Within (a : Letters 𝓢.F) (c : ℝ) : Prop where
  finite : a.Finite 𝓢.V
  le : a.cls 𝓢.V ≤ c • 𝓢.v.H

theorem finite_top (k : X ∈ contactElements R) (p : 0 < exc ⊤ X) : 𝓜.v.variety.Finite (sys ⊤ X) := by
  obtain ⟨T, m, g, ψ, s, w, rfl⟩ := k
  rw [T.K_smul] at p ⊢
  rw [𝓜.v.tower.toPolarised_eq]
  exact 𝓜.v.finite_of_exprAt _ (𝓜.v.exprAt_K 𝓜.v.tower.small m Level.bot_fixes 
    (le_of_eq_of_le (congrArg _ (Divisor.peak_about ..)) (Surface.Laws.Fits.fits ⟨s, w⟩ m).wide)) 𝓜.v.const.top p

def Forward (a : 𝓜.v.variety.Cl) : Prop := 0 ≤ a ⬝ a ∧ 0 ≤ 𝓜.v.H ⬝ a

theorem eventually_forward (p : 0 < ε) : ∀ᶠ a in 𝓝 (ε • 𝓜.v.H), Forward a :=
  (((continuous_id.hodgeDot continuous_id).tendsto _).eventually_const_le (by simp [p])).and
    (((continuous_const.hodgeDot continuous_id).tendsto _).eventually_const_le (by simpa))

theorem exists_forward (a : 𝓜.v.variety.Cl) : ∃ c > (0 : ℝ), Forward (c • 𝓜.v.H - a) := by
  obtain ⟨t, p, h, k⟩ := ((Continuous.tendsto' (f := fun t : ℝ => 𝓜.v.H - t • a) (by fun_prop) 0 _ (by simp)).eventually (eventually_forward one_pos)).exists_gt
  refine ⟨t⁻¹, by positivity, ?_⟩
  rw [← inv_smul_smul₀ p.ne' a, ← smul_sub]
  generalize 𝓜.v.H - t • a = b at h k
  simp [Forward, p, h, k]

theorem within_act (fin : 𝓜.v.variety.Finite (sys N A)) {c : ℝ} (l : Forward (c • 𝓜.v.H - 𝓜.v.variety.cls (sys N A))) (φ) :
    Within 𝓢 (.single (sys (𝓢.old (𝓜.act φ N)) (𝓢.old (𝓜.act φ A))) 1) (c * Z.exp φ.1.1) := by
  have all (X : 𝓜.Fn.Sub Unit) : 𝓜.v.field X := 𝓜.field_eq ▸ trivial
  have bot {G} (τ : Scaling G) : ∀ u ∈ (⊥ : Level G), τ.aut.symm u ∈ (⊥ : Level G) := by simp
  have f := (𝓜.toMap φ).finite (s' := 𝓜.v.tower) (bot _) fin
  have g := 𝓢.toMap.finite (s' := 𝓢.v.tower) (bot _) f
  have h := nonneg_of_sq (h := 𝓢.toMap.towerHom.cl ((𝓜.toMap φ).towerHom.cl 𝓜.v.H))
    (a := 𝓢.toMap.towerHom.cl ((𝓜.toMap φ).towerHom.cl (c • 𝓜.v.H - 𝓜.v.variety.cls (sys N A))))
    (by simpa [show (1 : Scaling 𝔾).scale = 1 from rfl] using (𝓢.v.tower.nef_H.smul (scaling φ.1).scale_pos.le).timelike (by simp [Flow.exp]))
    (by simpa only [Hom.cl_dot] using mul_nonneg (Hom.scale_nonneg _) (mul_nonneg (Hom.scale_nonneg _) l.1))
    (by simpa only [Hom.cl_dot] using mul_nonneg (Hom.scale_nonneg _) (mul_nonneg (Hom.scale_nonneg _) l.2))
  rw [map_sub, map_sub, Surface.Var.Map.cl_cls _ _ fin, Surface.Var.Map.cl_cls _ _ f] at h
  simp only [Sys.map_sys _ (all _) (all _)] at g h
  refine ⟨.single g 1, ?_⟩
  simp only [map_smul, Surface.Var.Map.cl_H, smul_smul, show (1 : Scaling 𝔾).scale = 1 from rfl, mul_one, sub_nonneg] at h
  rwa [Letters.cls, Finsupp.linearCombination_single, one_smul]

namespace Within
variable {𝓢} {a b : Letters 𝓢.F} {c d : ℝ}

theorem add (h : Within 𝓢 a c) (k : Within 𝓢 b d) : Within 𝓢 (a + b) (c + d) :=
  ⟨h.1.add k.1, by rw [map_add, add_smul]; exact add_le_add h.2 k.2⟩

theorem smul (h : Within 𝓢 a c) (t : ℝ≥0) : Within 𝓢 (t • a) (t * c) :=
  ⟨h.1.smul t, by rw [map_smul, mul_smul]; exact smul_le_smul_of_nonneg_left (a := (t : ℝ)) h.2 t.2⟩

theorem mono (h : Within 𝓢 a c) (l : c ≤ d) : Within 𝓢 a d := ⟨h.1, h.2.trans (smul_le_smul_of_nonneg_right l 𝓢.v.tower.nef_H.nonneg)⟩

theorem of_finite (f : a.Finite 𝓢.V) : ∃ c, Within 𝓢 a c := let ⟨_, h⟩ := exists_le_norm_smul 𝓢.v.tower.timelike_H; ⟨_, f, h _⟩

theorem nef (a : Letters 𝓢.F) : Nef (a.cls 𝓢.V) := by
  induction a using Finsupp.induction_linear with
  | zero => simpa using (nef_cls (V := 𝓢.V) 1).smul le_rfl
  | add a b x y => exact map_add (Letters.cls 𝓢.V) a b ▸ x.add y
  | single X t => rw [Letters.cls, Finsupp.linearCombination_single]; exact (nef_cls X).smul t.2

theorem degree (h : Within 𝓢 a c) : 𝓢.v.H ⬝ a.cls 𝓢.V ∈ Set.Icc 0 c :=
  ⟨𝓢.v.tower.nef_H.dot_nonneg (nef a), by simpa using 𝓢.v.tower.nef_H.dot_le h.2⟩

theorem volume (h : Within 𝓢 a c) : a.cls 𝓢.V ⬝ a.cls 𝓢.V ≤ c ^ 2 := by
  have k : a.cls 𝓢.V ⬝ a.cls 𝓢.V ≤ c * (𝓢.v.H ⬝ a.cls 𝓢.V) := by simpa [dot_comm 𝓢.v.H] using (nef a).dot_le h.2
  nlinarith [h.degree.1, h.degree.2]

variable (𝓢) in
theorem exists_norm (c : ℝ) : ∃ C, ∀ a, Within 𝓢 a c → ‖a.cls 𝓢.V‖ ≤ C := by
  obtain ⟨C, p, k⟩ := 𝓢.v.tower.exists_norm_le
  refine ⟨C * c, fun a h => le_trans ?_ (mul_le_mul_of_nonneg_left h.degree.2 p)⟩
  clear h
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b x y => simpa [mul_add] using (norm_add_le _ _).trans (add_le_add x y)
  | single X t => simpa [Letters.cls, NNReal.smul_def, norm_smul, mul_left_comm] using mul_le_mul_of_nonneg_left (k X) t.2

end Within

end SteinbergRankThree.Gauss.Count

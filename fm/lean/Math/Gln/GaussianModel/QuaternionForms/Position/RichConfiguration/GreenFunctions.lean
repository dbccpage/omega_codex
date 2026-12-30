import Gln.GaussianModel.QuaternionForms.Position.Nahm.SeparatedPotentials
import Gln.GaussianModel.QuaternionForms.Disc.Potential.Theorems

noncomputable section
namespace QuaternionForms.Position
open Set Function Filter Topology MeasureTheory
open scoped ENNReal
set_option linter.unusedSectionVars false

variable {F D B R ι κ : Type} [VField F] [VComplete F] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] [NRing B] [NRing R]
  {c : Const F →ᵣ B} {d : Const F →ᵣ R} {S : Scaling F D} (Δ : Disc S)

structure Good (p : Pt R) (x : Point d) : Prop where
  ne_zero : x.depthAt p ≠ 0
  ne_top : x.depthAt p ≠ ⊤

def lev (p : Pt R) (x : Point d) : ℝ := Real.log (x.depthAt p).toReal

def conf (p : Pt R) (x : ι → Point d) : Pt (ConfigurationRing F ι) := p.comap (ConfigurationRing.lift x)

def gr (P : Profile D) (p : Pt R) (x y : Point d) : ℝ := (Δ.GAt P x y p).toReal

variable {Δ} {p : Pt R} {x y : Point d} {P Q : Profile D} {σ : D} {τ : ℝ}

theorem depthAt_of_hom {φ : B →ᵣ R} {z : Point c} (h : ∀ a, φ (z a) = x a) : z.depthAt (p.comap φ) = x.depthAt p := by
  obtain rfl : φ.comp c = d := NHom.ext fun a => by simpa using h (𝒪.ofConst F a)
  rw [Point.depthAt_comap, show z.map φ = x from Point.ext h]

theorem greenFunctionAt_of_hom {φ : B →ᵣ R} {z w : Point c} (h : ∀ a, φ (z a) = x a) (k : ∀ a, φ (w a) = y a) : Δ.GAt P z w (p.comap φ) = Δ.GAt P x y p := by
  obtain rfl : φ.comp c = d := NHom.ext fun a => by simpa using h (𝒪.ofConst F a)
  rw [Δ.greenAt_comap₂, show z.map φ = x from Point.ext h, show w.map φ = y from Point.ext k]

section
variable (x : ι → Point d) (i j : ι)

@[simp] theorem depthAt_configuration_var : (ConfigurationRing.var F i).depthAt (conf p x) = (x i).depthAt p := depthAt_of_hom (by simp)
@[simp] theorem lev_configuration_var : lev (conf p x) (ConfigurationRing.var F i) = lev p (x i) := by simp [lev]
@[simp] theorem good_configuration_var_iff : Good (conf p x) (ConfigurationRing.var F i) ↔ Good p (x i) := by constructor <;> exact fun ⟨a, b⟩ => ⟨by simpa using a, by simpa using b⟩
@[simp] theorem gr_configuration_var : gr Δ P (conf p x) (ConfigurationRing.var F i) (ConfigurationRing.var F j) = gr Δ P p (x i) (x j) := by
  rw [gr, gr, conf, greenFunctionAt_of_hom (ConfigurationRing.lift_var x i) (ConfigurationRing.lift_var x j)]

theorem configuration_comap {φ : B →ᵣ R} {z : ι → Point c} (e : ∀ a, φ (c a) = d a) (h : ∀ i a, φ (z i a) = x i a) : conf (p.comap φ) z = conf p x :=
  congrArg (Pt.comap · p) (ConfigurationRing.hom_ext (φ := φ.comp _) (by simpa) (by simpa))

@[simp] theorem configuration_configuration_var (f : κ → ι) : conf (conf p x) (fun k => ConfigurationRing.var F (f k)) = conf p fun k => x (f k) := configuration_comap _ (by simp) (by simp)
@[simp] theorem conf_var (q : Pt (ConfigurationRing F ι)) : conf q (ConfigurationRing.var F) = q := by rw [conf, ConfigurationRing.lift_var_eq_id]; rfl
@[fun_prop] theorem continuous_configuration : Continuous (conf · x) := Pt.continuous_comap _

end

theorem Good.depth (h : Good p x) : x.depthAt p = .ofReal (Real.exp (lev p x)) := by
  rw [lev, Real.exp_log (ENNReal.toReal_pos h.1 h.2), ENNReal.ofReal_toReal h.2]

theorem depth_iff : x.depthAt p = .ofReal (Real.exp τ) ↔ Good p x ∧ lev p x = τ :=
  ⟨fun e => ⟨⟨by simp [e, Real.exp_pos], by simp [e]⟩, by simp [lev, e, Real.exp_nonneg]⟩, fun h => h.2 ▸ h.1.depth⟩

theorem isOpen_good (x : Point d) : IsOpen {p | Good p x} := by
  convert ((isOpen_ne (x := 0)).inter (isOpen_ne (x := ⊤))).preimage x.continuous_depthAt
  exact Set.ext fun _ => ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

theorem isClosed_lev (x : Point d) {K : Set ℝ} (k : IsCompact K) : IsClosed {p | Good p x ∧ lev p x ∈ K} := by
  convert (k.image (ENNReal.continuous_ofReal.comp Real.continuous_exp)).isClosed.preimage x.continuous_depthAt
  exact Set.ext fun p => ⟨fun h => ⟨_, h.2, h.1.depth.symm⟩, fun ⟨τ, m, e⟩ => (depth_iff.1 e.symm).imp_right fun e : lev p x = τ => e ▸ m⟩

theorem Good.continuousAt (h : Good p x) : ContinuousAt (lev · x) p :=
  .log ((ENNReal.continuousAt_toReal h.2).comp x.continuous_depthAt.continuousAt) (ENNReal.toReal_pos h.1 h.2).ne'

@[fun_prop] theorem measurable_lev (x : Point d) : Measurable (lev · x) := x.continuous_depthAt.measurable.ennreal_toReal.log
@[fun_prop] theorem measurable_gr (x y : Point d) : Measurable (gr Δ P · x y) := (Δ.lowerSemicontinuous_greenAt x y).measurable.ennreal_toReal

theorem Good.move (h : Good p x) (S : Scaling F D) (σ) : Good p (S.move σ x) ∧ lev p (S.move σ x) = pos σ + lev p x :=
  depth_iff.1 (by rw [S.depthAt_move, h.depth, ← ENNReal.ofReal_mul (by simp), Real.exp_add, expo])

theorem gr_nonneg : 0 ≤ gr Δ P p x y := ENNReal.toReal_nonneg
@[simp] theorem gr_adj : gr Δ P.adj p y x = gr Δ P p x y := by simp only [gr, Δ.greenAt_eq_green_map, Δ.G_adj]
theorem gr_move_right : gr Δ P p x (S.move σ y) = gr Δ (P.shift σ) p x y := by simp only [gr, Δ.greenAt_eq_green_map, S.map_move, Δ.G_move_right]

theorem ne_of_off (g : Good p y) (o : Off P (lev p x - lev p y)) (m : σ ∈ tsupport P) : x.map p.hom ≠ S.move σ (y.map p.hom) := fun e => by
  have : lev p x = lev p (S.move σ y) := congr(Real.log (Point.depth $e).toReal)
  exact o σ m (by rw [this, (g.move S σ).2]; ring)

theorem greenFunctionAt_ne_top (g : Good p y) (o : Off P (lev p x - lev p y)) : Δ.GAt P x y p ≠ ⊤ :=
  Δ.greenAt_eq_green_map x y ▸ (Δ.G_lt_top fun _ => ne_of_off g o).ne

theorem ofReal_gr (g : Good p y) (o : Off P (lev p x - lev p y)) : .ofReal (gr Δ P p x y) = Δ.GAt P x y p := ENNReal.ofReal_toReal (greenFunctionAt_ne_top g o)

theorem continuousAt_greenFunctionAt (f : Good p x) (g : Good p y) (o : Off P (lev p x - lev p y)) : ContinuousAt (Δ.GAt P x y) p :=
  Δ.continuousAt_greenAt x y f.1 g.1 fun _ m => ne_of_off g o (closure_mono (fun _ h => ne_of_gt h) m.1)

theorem continuousAt_gr (f : Good p x) (g : Good p y) (o : Off P (lev p x - lev p y)) : ContinuousAt (gr Δ P · x y) p :=
  .comp (ENNReal.continuousAt_toReal (greenFunctionAt_ne_top g o)) (continuousAt_greenFunctionAt f g o)

theorem Off.mono {t : ℝ} (o : Off P t) (l : Q ≤ P) : Off Q t := fun σ m =>
  o σ (closure_mono (fun σ n => (((Q.nonneg σ).lt_of_ne' n).trans_le (l σ)).ne') m)

theorem gr_add (g : Good p y) (o : Off (P + Q) (lev p x - lev p y)) : gr Δ (P + Q) p x y = gr Δ P p x y + gr Δ Q p x y := by
  rw [gr, gr, gr, ← ENNReal.toReal_add (greenFunctionAt_ne_top g (o.mono fun _ => by simp)) (greenFunctionAt_ne_top g (o.mono fun _ => by simp))]
  simp only [Δ.greenAt_eq_green_map, Δ.G_add]

def Under (P : Profile D) (t : ℝ) : Prop := ∀ σ ∈ tsupport P, pos σ < t

theorem Under.off {t} (h : Under P t) : Off P t := fun σ m => (h σ m).ne
theorem Under.mono {s t} (h : Under P s) (l : s ≤ t) : Under P t := fun σ m => (h σ m).trans_le l

theorem Under.room {t} (h : Under P t) : ∃ δ > 0, Under P (t - δ) := by
  have : IsOpen {δ | Under P (t - δ)} := isOpen_forall_compact P.compact (isOpen_lt (by fun_prop) (by fun_prop))
  exact Eventually.exists_gt (this.mem_nhds (by simpa))

theorem Off.split {t} (o : Off P t) : ∃ A B, P = A + B ∧ Under A t ∧ Under B.adj (-t) := by
  obtain ⟨A, e, s, l⟩ := Profile.exists_eqOn (f := P) (P.compact.isCompact.inter_right (isClosed_le continuous_pos (continuous_const (y := t))))
    (isOpen_lt continuous_pos (continuous_const (y := t))) (fun σ m => lt_of_le_of_ne m.2 (o σ m.1)) (by fun_prop) (by simp)
  have l (σ) : A σ ≤ P σ := by by_cases z : A σ = 0; exacts [by simp [z], l σ (s (subset_closure z))]
  refine ⟨A, P - A, by ext; simp [l], s, fun σ m => ?_⟩
  have : tsupport ⇑(P - A) ⊆ tsupport P ∩ {σ | t ≤ pos σ} := closure_minimal (fun σ n => by
    have m : σ ∈ tsupport P := subset_closure fun z => n (by simp [z])
    exact ⟨m, le_of_not_ge fun k : pos σ ≤ t => n (by simp [e ⟨m, k⟩])⟩) (isClosed_closure.inter (isClosed_le continuous_const continuous_pos))
  have := this (mem_tsupport_adj.1 m)
  simpa [lt_neg] using lt_of_le_of_ne' this.2 (o _ this.1)

variable (Δ) in
theorem gr_bound {K : Set (ℝ × ℝ)} (k : IsCompact K) (o : ∀ z ∈ K, Off P (z.1 - z.2)) : ∃ M > 0, ∀ {R : Type} [NRing R] {d : Const F →ᵣ R} {p} {x y : Point d},
    Good p x → Good p y → (lev p x, lev p y) ∈ K → gr Δ P p x y ≤ M := by
  let x := ConfigurationRing.var F (0 : Fin 2)
  let y := ConfigurationRing.var F (1 : Fin 2)
  have e := ENNReal.continuous_ofReal.comp Real.continuous_exp
  obtain ⟨M, pos, b⟩ := (((k.image (e.prodMap e)).isClosed.preimage (x.continuous_depthAt.prodMk y.continuous_depthAt)).isCompact.image_of_continuousOn
    (f := (gr Δ P · x y)) fun p ⟨z, m, e⟩ => by
      have u := depth_iff.1 congr($e.symm.1)
      have v := depth_iff.1 congr($e.symm.2)
      exact (continuousAt_gr u.1 v.1 (u.2 ▸ v.2 ▸ o z m)).continuousWithinAt).isBounded.exists_pos_norm_le
  refine ⟨M, pos, fun {R _ d p x' y'} f g m => ?_⟩
  simpa [x, y] using (le_abs_self _).trans (b _ ⟨conf p ![x', y'], ⟨_, m, by simp [x, y, f.depth, g.depth]⟩, rfl⟩)

variable (Δ) in
theorem gr_near {K : Set (ℝ × ℝ)} (k : IsCompact K) (o : ∀ z ∈ K, Off P (z.1 - z.2)) {ε : ℝ} (e : 0 < ε) : ∀ᶠ Q in 𝓝 P,
    ∀ {R : Type} [NRing R] {d : Const F →ᵣ R} {p} {x y : Point d}, Good p x → Good p y → (lev p x, lev p y) ∈ K → |gr Δ Q p x y - gr Δ P p x y| ≤ ε := by
  have u := ((k.image continuous_sub).isClosed.preimage (continuous_pos (D := D))).isOpen_compl
  have s : tsupport P ⊆ (pos ⁻¹' ((fun z : ℝ × ℝ => z.1 - z.2) '' K))ᶜ := fun σ m ⟨z, n, e⟩ => o z n σ m e.symm
  obtain ⟨A, one, t, -⟩ := Profile.exists_bump P.compact u s
  have a (z) (m : z ∈ K) : Off A (z.1 - z.2) := fun σ n e => t n ⟨z, m, e.symm⟩
  obtain ⟨M, pos, b⟩ := gr_bound Δ k a
  filter_upwards [Profile.eventually_subset u s, Profile.eventually_le_add (P := P) (A := (ε / M) • A) fun σ m => by simp [one σ m, e, pos]]
  intro Q t l R _ d p x y f g m
  have key {P Q : Profile D} (o : Off P (lev p x - lev p y)) (l : Q ≤ P + (ε / M) • A) : gr Δ Q p x y - gr Δ P p x y ≤ ε := by
    refine sub_le_iff_le_add'.2 (ENNReal.toReal_le_of_le_ofReal (add_nonneg gr_nonneg e.le) ?_)
    rw [Δ.greenAt_eq_green_map]
    refine (Δ.G_mono l).trans ?_
    rw [Δ.G_add, Δ.G_smul, ← Δ.greenAt_eq_green_map, ← Δ.greenAt_eq_green_map, ← ofReal_gr g o, ← ofReal_gr g (a _ m), ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add gr_nonneg e.le]
    gcongr; exact (mul_le_mul_of_nonneg_left (b f g m) (by positivity)).trans_eq (by field_simp)
  exact abs_sub_le_iff.2 ⟨key (o _ m) l.1, key (fun σ n e => t n ⟨_, m, e.symm⟩) l.2⟩

variable (Δ) in
abbrev gen (q : Pt (ConfigurationRing F ι)) (τ : ℝ) : Measure (Pt (ConfigurationRing F (Option ι))) := Δ.gauss (Vars.option F ι) q (Real.exp τ)

theorem Good.anchored (h : Good p x) : p.IsAnchored := x.isAnchored h.1 h.2

theorem configuration_extendedPoint (V : Vars c d κ) (x : ι → Point c) : (conf p fun i => V.old (x i)) = conf (p.comap V.alg) x := (configuration_comap _ (by simp) (by simp)).symm

theorem map_gen [HasConst B] (V : Vars c d Unit) {y : Pt B} (x : ι → Point c) {i} (g : Good y (x i)) (τ) :
    (Δ.gauss V y (Real.exp τ)).map (conf · fun o : Option ι => o.elim (V.var ()) fun i => V.old (x i)) = gen Δ (conf y x) τ := by
  have := ((good_configuration_var_iff x i).2 g).anchored
  refine Δ.map_gauss _ V (ConfigurationRing.lift x) _ (fun b => ?_) (by simp) rfl (Real.exp_pos τ)
  simp only [← NHom.comp_apply]; congr 1; ext <;> simp

theorem ae_gen {q : Pt (ConfigurationRing F ι)} [q.IsAnchored] (τ) :
    ∀ᵐ p ∂gen Δ q τ, (conf p fun i => ConfigurationRing.var F (some i)) = q ∧ Good p (ConfigurationRing.var F none) ∧ lev p (ConfigurationRing.var F none) = τ :=
  (Δ.ae_gauss _ (Real.exp_pos τ)).mono fun _ h => ⟨h.1, depth_iff.1 h.2⟩

instance isProbabilityMeasure_gen {q : Pt (ConfigurationRing F ι)} [q.IsAnchored] : IsProbabilityMeasure (gen Δ q τ) := Δ.isProbabilityMeasure_gauss _ (Real.exp_pos τ)

end QuaternionForms.Position

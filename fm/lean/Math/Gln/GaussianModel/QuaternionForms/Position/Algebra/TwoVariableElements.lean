import Gln.GaussianModel.QuaternionForms.Position.Algebra.LinearGradients
import Gln.GaussianModel.QuaternionForms.Position.Algebra.RelativePosition

noncomputable section
namespace QuaternionForms.Position
open Set Function Filter Topology MeasureTheory Walls Quaternion
open scoped ENNReal
set_option linter.unusedSectionVars false

section
variable {X X' ι : Type} [Fintype ι] [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X] [SigmaCompactSpace X] {H : Set (X → ℝ≥0∞)} [Boxed H]
  [TopologicalSpace X'] [MeasurableSpace X'] [BorelSpace X'] [T2Space X'] [SigmaCompactSpace X'] {H' : Set (X' → ℝ≥0∞)} [Boxed H'] {V V'} {Y : Cut H V}
  {W : Cut H' V'} {p q : X' → X} {t φ ψ : X → ℝ}

theorem testOn_pair (e : W.IsFibreProduct Y Y p q 0 t) (a : TestOn φ V) (b : TestOn ψ V) : TestOn (φ ∘ p * ψ ∘ q) (p ⁻¹' V ∩ q ⁻¹' V) := by
  have k := e.proper.isCompact_preimage (a.compact.isCompact.prod b.compact)
  have s : tsupport (φ ∘ p * ψ ∘ q) ⊆ _ := k.isClosed.closure_subset_iff.2 fun x n => (mul_ne_zero_iff.1 n).imp (subset_closure ·) (subset_closure ·)
  obtain ⟨M, m⟩ := a.bounded
  obtain ⟨N, n⟩ := b.bounded
  exact ⟨⟨(a.measurable.comp e.pulls.1.measurable).mul (b.measurable.comp e.pulls'.1.measurable), ⟨M * N, fun x => norm_mul_le_of_le (α := ℝ) (m (p x)) (n (q x))⟩,
    k.of_isClosed_subset isClosed_closure s⟩, fun x m => ⟨a.subset (s m).1, b.subset (s m).2⟩⟩

theorem form_legs (e : W.IsFibreProduct Y Y p q 0 t) (a : TestOn φ V) (b : TestOn ψ V) {f g h : ι → X → ℝ} (sf : ∀ i, SmoothOn H (f i) V)
    (sg : ∀ i, SmoothOn H (g i) V) (sh : ∀ i, SmoothOn H (h i) V) {u w : X' → ℝ} (eu : ∀ x, p x ∈ V → q x ∈ V → u x = ∑ i, f i (p x) * g i (q x))
    (ew : ∀ x, p x ∈ V → q x ∈ V → w x = ∑ i, f i (p x) * h i (q x)) :
    W.Ω (φ ∘ p * ψ ∘ q) u w = ∑ i, ∑ j, (Y.Ω (ψ * g i * h j) t t).re • Y.Ω φ (f i) (f j) := by
  let U := p ⁻¹' V ∩ q ⁻¹' V
  have test {φ ψ} (a : TestOn φ V) (b : TestOn ψ V) : TestOn (φ ∘ p * ψ ∘ q) V' := ⟨(testOn_pair e a b).1, (testOn_pair e a b).2.trans e.subset⟩
  have two {φ ψ} {u : X' → ℝ} (a : TestOn φ V) (b : TestOn ψ V) (s : SmoothOn H' u U) : SmoothOn H' u (tsupport (φ ∘ p * ψ ∘ q)) := fun x m => s x ((testOn_pair e a b).2 m)
  have one {φ} {f : X → ℝ} (a : TestOn φ V) (s : SmoothOn H f V) : SmoothOn H f (tsupport φ) := fun x m => s x (a.2 m)
  have mul {φ f} (a : TestOn φ V) (s : SmoothOn H f V) : TestOn (φ * f) V := ⟨a.1.mul_smoothOn (one a s), tsupport_mul_subset_left.trans a.2⟩
  have left {f : X → ℝ} (s : SmoothOn H f V) : SmoothOn H' (f ∘ p) U := fun x m => e.pulls.smoothAt (s _ m.1)
  have right {f : X → ℝ} (s : SmoothOn H f V) : SmoothOn H' (f ∘ q) U := fun x m => e.pulls'.smoothAt (s _ m.2)
  have zero {φ f} (a : TestOn φ V) (s : SmoothOn H f V) : Y.Ω φ f 0 = 0 := by
    rw [← Y.star_Ω (f := 0) a (fun _ _ => smoothAt_const) (one a s), star_eq_zero]
    simpa using Y.Ω_sum (κ := Empty) (f := 0) a 0 isEmptyElim (one a s)
  have expand {g : ι → X → ℝ} {u} (sg : ∀ i, SmoothOn H (g i) V) (eu : ∀ x, p x ∈ V → q x ∈ V → u x = ∑ i, f i (p x) * g i (q x)) : SmoothOn H' u U ∧
      ∀ {φ ψ w}, TestOn φ V → TestOn ψ V → SmoothOn H' w U → W.Ω (φ ∘ p * ψ ∘ q) u w =
        ∑ i, (W.Ω ((φ * f i) ∘ p * ψ ∘ q) (g i ∘ q) w + W.Ω (φ ∘ p * (ψ * g i) ∘ q) (f i ∘ p) w) := by
    have near (x) (m : x ∈ U) : u =ᶠ[boxes H' x] ∑ i, (1 : ℝ) • (f i ∘ p * g i ∘ q) :=
      mem_of_superset ((e.pulls.isRegion Y.isRegion).inter (e.pulls'.isRegion Y.isRegion) x m) fun x m => by simp [eu x m.1 m.2]
    have s (i) : SmoothOn H' (f i ∘ p * g i ∘ q) U := fun x m => (left (sf i) x m).mul (right (sg i) x m)
    have k : SmoothOn H' (∑ i, (1 : ℝ) • (f i ∘ p * g i ∘ q)) U := fun x m => by simpa only [one_smul, Finset.sum_fn] using SmoothAt.sum fun i _ => s i x m
    refine ⟨fun x m => (k x m).congr (near x m), fun {φ ψ w} a b c => ?_⟩
    rw [W.Ω_congr (test a b) (two a b k) (two a b c) fun x m => near x ((testOn_pair e a b).2 m), W.Ω_sum (test a b) _ (fun i => two a b (s i)) (two a b c)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [one_smul, W.Ω_mul (test a b) (two a b (left (sf i))) (two a b (right (sg i))) (two a b c), mul_right_comm, mul_assoc _ _ (g i ∘ q)]; rfl
  obtain ⟨sw, ex⟩ := expand sh ew
  rw [(expand sg eu).2 a b sw]
  refine Finset.sum_congr rfl fun i _ => ?_
  have a' := mul a (sf i)
  have b' := mul b (sg i)
  rw [← W.star_Ω (test a' b) (two a' b sw) (two a' b (right (sg i))), ← W.star_Ω (test a b') (two a b' sw) (two a b' (left (sf i))), ex a' b (right (sg i)),
    ex a b' (left (sf i)), star_sum, star_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have a₂ := mul a (sf j)
  have b₂ := mul b (sh j)
  rw [(e.right (mul a' (sf j)) b (one b (sh j)) (one b (sg i))).1, e.mixed a' b₂ (one a' (sf j)) (one b₂ (sg i)),
    ← W.star_Ω (test a₂ b') (two a₂ b' (left (sf i))) (two a₂ b' (right (sh j))), e.mixed a₂ b' (one a₂ (sf i)) (one b' (sh j)),
    (e.left a (mul b' (sh j)) (one a (sf j)) (one a (sf i))).1, zero (f := 0) (mul a' (sf j)) fun _ _ => smoothAt_const, zero a' (sf j), zero a₂ (sf i)]
  simp [Y.star_Ω a (one a (sf j)) (one a (sf i))]

end

variable {F D B B' R R' ι : Type} [VField F] [VComplete F] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] [NRing R] [NRing R'] [NRing B] [NRing B']
  [HasConst B] [HasConst B'] {d : Const F →ᵣ R} {d' : Const F →ᵣ R'} {c : Const F →ᵣ B} {c' : Const F →ᵣ B'} {S : Scaling F D} (Δ : Disc S) (Z : Shape D)
  (V : Vars c d (Unit ⊕ Unit)) (y : Pt B) [y.IsAnchored] (χ : ℝ → ℝ) (g : Pt R → ℝ)

def cutoffOfLevel (x : Point d) : Pt R → ℝ := {p | Good p x}.indicator fun p => χ (lev p x)

def probe (p : (Δ.variety V).space y) : ℝ := cutoffOfLevel χ (V.var (.inl ())) p * (cutoffOfLevel χ (V.var (.inr ())) p * g p)

def dipole (q : ℍ) (p : (Δ.variety V).space y) : ℝ := Real.exp (lev p.1 (V.var (.inr ()))) * (rel Δ Z p.1 (V.var (.inl ())) (V.var (.inr ())) * q).re

def element (q : ℍ) : ℍ := (Δ.variety V).Ω y {.sq (0 - (Δ.variety V).realDepth y (.inr ()))} (probe Δ V y χ g) (dipole Δ Z V y 1) (dipole Δ Z V y q)

variable {Δ Z V y χ g} {x : Point d}

theorem tsupport_wave_subset (k : Cutoff χ) : tsupport (cutoffOfLevel χ x) ⊆ {p | Good p x ∧ lev p x ∈ tsupport χ} :=
  closure_minimal (fun _ n => (indicator_apply_ne_zero.1 n).imp_right (subset_closure ·)) (isClosed_lev x k.compact)

theorem continuous_cutoffOfLevel (k : Cutoff χ) (x : Point d) : Continuous (cutoffOfLevel χ x) := continuous_of_tsupport fun _ m =>
  have g := (tsupport_wave_subset k m).1
  (k.continuous.continuousAt.comp g.continuousAt).congr (mem_of_superset ((isOpen_good x).mem_nhds g) fun _ m => (indicator_of_mem m _).symm)

theorem tests_probe_dipole_mul (o : Δ.Obeys Z) (r : Z.Rigid) (k : Cutoff χ) (cg : Continuous g) (q) : Tests ((Δ.variety V).coords y) (probe Δ V y χ g)
    (.mul (dipole Δ Z V y 1) (dipole Δ Z V y q) ::ₘ {.sq (0 - (Δ.variety V).realDepth y (.inr ()))}) := by
  have s (i) : tsupport (probe Δ V y χ g) ⊆ {p | Good p.1 (V.var i) ∧ lev p.1 (V.var i) ∈ tsupport χ} :=
    closure_minimal (fun p n => tsupport_wave_subset k (subset_closure fun z => n (by cases i <;> simp [probe, z]))) ((isClosed_lev _ k.compact).preimage continuous_subtype_val)
  obtain ⟨τ, low⟩ := k.compact.isCompact.bddBelow
  have dep (i) : (fun p : (Δ.variety V).space y => (V.var i).depthAt p.1) ∈ (Δ.variety V).coords y := by simpa using (Δ.variety V).depth_mem_coords (y := y) i
  have sm (q p) (m : p ∈ tsupport (probe Δ V y χ g)) : SmoothAt ((Δ.variety V).coords y) (dipole Δ Z V y q) p := by
    have t (i) := tendsto_coord (x := p) (dep i) (by fun_prop)
    refine AffineAt.smoothAt ⟨_, eventually_all.2 fun i => ((t i).eventually_ne (s i m).1.2).and <| (((ENNReal.tendsto_toReal (s i m).1.2).comp (t i)).log
      (ENNReal.toReal_pos (s i m).1.1 (s i m).1.2).ne').eventually_mem (Metric.closedBall_mem_nhds _ one_pos), ?_⟩
    have sub : greens Δ _ (V.var (.inl ())) (V.var (.inr ())) ⊆ (Δ.variety V).coords y := image_subset_iff.2 fun P _ => (Δ.coord_var V P (by simp)).mem
    refine affineOn_rel o r sub ((isCompact_closedBall _ 1).prod (isCompact_closedBall _ 1))
      (fun p h => ⟨⟨((mem_space p).2 _).ne', (h _).1⟩, ⟨((mem_space p).2 _).ne', (h _).1⟩, (h _).2, (h _).2⟩)
      ((affineOn_coord (dep (.inr ())) (by fun_prop) fun p h => (h _).1).congr fun p h => Real.exp_log (ENNReal.toReal_pos ((mem_space p).2 _).ne' (h _).1)) q
  refine tests_cons_iff.2 ⟨fun p m => ⟨sm _ p m, sm _ p m⟩, tests_singleton_iff.2 ⟨fun p m => and_self_iff.2 (smoothAt_const.sub ?_), .of_continuous ?_ ?_⟩⟩
  · unfold Variety.realDepth; simpa using (affineAt_coord (dep _) (by fun_prop) (s (.inr ()) m).1.2).smoothAt
  · exact ((continuous_cutoffOfLevel k _).mul ((continuous_cutoffOfLevel k _).mul cg)).comp continuous_subtype_val
  · refine ((Δ.variety V).isCompact_deep y (c := fun _ => .ofReal (Real.exp τ)) (by simp [Real.exp_pos])).of_isClosed_subset isClosed_closure fun p m i => ?_
    rw [Δ.variety_depth, (s i m).1.depth]; gcongr; exact low (s i m).2

theorem element_map (o : Δ.Obeys Z) (r : Z.Rigid) (k : Cutoff χ) (cg : Continuous g) (V' : Vars c' d' (Unit ⊕ Unit)) {y' : Pt B'} [y'.IsAnchored] {β : B →ᵣ B'}
    {φ : R →ᵣ R'} (const : ∀ a, β (c a) = c' a) (alg : ∀ b, φ (V.alg b) = V'.alg (β b)) (var : ∀ i a, φ (V.var i a) = V'.var i a) (e : y'.comap β = y) (q) :
    y'.rot β (element Δ Z V y χ g q) = element Δ Z V' y' χ (fun p => g (p.comap φ)) q := by
  obtain ⟨π, rfl, rfl, l⟩ := (Δ.isPower V).exists_hom (Δ.isPower V') β φ (.refl _) const (by simpa) var
  have dip (q) : dipole Δ Z V y q ∘ π.map e = dipole Δ Z V' y' q := by
    ext; simp only [comp, dipole, Variety.Hom.coe_map, lev, depthAt_of_hom (var _), rel_comap (var _) (var _)]
  have good (i p) : Good (Pt.comap π.ring p) (V.var i) ↔ Good p (V'.var i) := by
    constructor <;> exact fun ⟨a, b⟩ => ⟨by simpa only [depthAt_of_hom (var _)] using a, by simpa only [depthAt_of_hom (var _)] using b⟩
  rw [element, ← π.Ω_map e (l ▸ surjective_id) (tests_probe_dipole_mul o r k cg q), dip, dip, element]
  congr 1
  · simp [Pi.neg_comp, π.realDepth_map, l]
  · classical
    ext; simp only [comp, probe, cutoffOfLevel, indicator_apply, mem_ofPred_eq, Variety.Hom.coe_map, good, lev, depthAt_of_hom (var _)]

variable {Γ : Ground Δ} {m : Γ.ι → Point c}

structure Ground.Chart (Γ : Ground Δ) (Z : Shape D) (ray : Γ.Cone → S3) : Prop where
  places {R ι : Type} [NRing R] [HasConst R] {d : Const F →ᵣ R} {p : Pt R} {m : Γ.ι → Point d} {x : ι → Point d} {a : ι → Γ.Cone} : (∀ i, Γ.Lands p m (x i) (a i)) →
    Δ.PlacesAt Z x p fun i => place (level (a i)) (ray (a i))

theorem element_eq_smul_integral_conj (o : Δ.Obeys Z) (r : Z.Rigid) (k : Cutoff χ) (e : conf y m = Γ.pt) : ∃ ray, Γ.Chart Z ray ∧ ∀ g (f : S3 → ℝ) q, Continuous f →
    (∀ p a, p.comap V.alg = y → Γ.Lands p (fun i => V.old (m i)) (V.var (.inr ())) a → level a ∈ tsupport χ → g p = f (ray a)) →
    element Δ Z V y χ g q = ((∫ τ, χ τ * (Real.exp τ ^ 2)⁻¹) / 4 * ∫ τ, χ τ * Real.exp τ ^ 4) • ∫ p, f p • (p.1 * q * star p.1) ∂haarOn ⊤ := by
  obtain ⟨R₁, _, d₁, ⟨U⟩⟩ : ∃ (R : Type) (_ : NRing R) (d : Const F →ᵣ R), Nonempty (Vars c d Unit) := ⟨_, _, _, ⟨.tensor c⟩⟩
  obtain ⟨Y, G, _, _, ω, lin, has⟩ := exists_calculus U e
  obtain ⟨o', rfl⟩ : ∃ o : Γ.Cone, shape D o = Z := by
    obtain ⟨g, h⟩ := o.eq_conj (obeys_shape (Γ.member Γ.nonempty.some)) r.bot
    obtain ⟨o, -, a⟩ := exists_ray (Γ.member Γ.nonempty.some) 0 g⁻¹
    exact ⟨o, by rw [shape_conj a, h]; ext ⟨σ, q⟩; simp [mul_assoc]⟩
  clear o; rename' o' => o
  choose ray at' using exists_at D o
  have chart : Γ.Chart (shape D o) ray := ⟨fun {R ι _ _ d p m x a} h => Ground.Matches.places at' <| by
    rw [← ConfigurationRing.comp_lift, ← Pt.comap_pt, Pt.pt_hom]; exact Ground.Shows.matches ⟨_, _, inferInstance, _, _, _, _, rfl, h⟩⟩
  refine ⟨ray, chart, fun g f q cf eq => ?_⟩
  have cr : Continuous ray := continuous_iff_continuousAt.2 fun a => continuousAt_of_closed (f := fun _ q => q) (isClosed_at o) at' fun q h =>
    ⟨continuousAt_snd, by simpa [r.bot, inv_mul_eq_one] using mem_H_of_hat (D := D) fun Y => (h Y).trans (at' a Y).symm⟩
  obtain ⟨π, a, ba, la, ra, left⟩ := exists_side (V := U) e V (.inl ())
  obtain ⟨σ, b, bb, lb, rb, right⟩ := exists_side (V := U) e V (.inr ())
  have one := Pulls.of_subset (chosen_subset Γ m U y)
  have reg : IsRegion ((Δ.variety U).coords y) (punctured Δ U y) := one.isRegion Y.isRegion
  have z : IsCut ((Δ.variety U).coords y) 0 (punctured Δ U y) := by simp [IsCut]
  have up {f} (s : Sm (chosen Γ m U y) (punctured Δ U y) (position Γ m U y) f) :
    SmoothOn ((Δ.variety U).coords y) (fun x => f (position Γ m U y x)) (punctured Δ U y) := fun x h => one.smoothAt (s.2 x h)
  let t := (Δ.variety U).realDepth y ()
  have near {x} (h : x ∈ punctured Δ U y) : t =ᶠ[boxes (chosen Γ m U y) x] fun x => Real.exp (level (position Γ m U y x)) :=
    mem_of_superset (isRegion_punctured x h) fun x h => by simp [exp_level e h, t, Variety.realDepth]
  have st (x) (h : x ∈ punctured Δ U y) := (lin.affine h).smoothAt.congr (near h)
  have form : (0 : (Δ.variety U).space y → ℝ) ∘ π.map a - t ∘ σ.map b = 0 - (Δ.variety V).realDepth y (.inr ()) := by rw [σ.realDepth_map, lb]; rfl
  have cut : IsCut ((Δ.variety V).coords y) {.sq ((0 : (Δ.variety U).space y → ℝ) ∘ π.map a - t ∘ σ.map b)} (π.map a ⁻¹' punctured Δ U y ∩ σ.map b ⁻¹' punctured Δ U y) :=
    fun q n x h => Multiset.mem_singleton.1 n ▸ ⟨rfl, smoothAt_const.sub ((σ.pulls b).smoothAt (one.smoothAt (st _ h.2)))⟩
  have fib := ((Δ.isPower U).indep (Δ.isPower U) (Δ.isPower V) (π := π) (σ := σ) (by simp [Unique.forall_iff, la, lb]) (fun _ => la ▸ ra) fun _ => lb ▸ rb).isFibreProduct
    (η := 0) (η' := t) (Sum.rec (fun _ => .inl ⟨_, la⟩) fun _ => .inr ⟨_, lb⟩) ba bb a b (by simp) reg z reg z (((π.pulls a).isRegion reg).inter ((σ.pulls b).isRegion reg)) cut
    (fun _ _ => smoothAt_const) (fun x h => one.smoothAt (st x h)) rfl le_rfl
  let A (a : Γ.Cone) := place (level a) (ray a)
  let w (q : ℍ) (a : Γ.Cone) := Real.exp (level a) ^ 2 • (q * star (A a))
  have hl := has_linear lin.toCovers has r.bot at'
  have sw (q i) : Sm (chosen Γ m U y) (punctured Δ U y) (position Γ m U y) fun a => part i (w q a) := by
    convert (lin.rad (α := fun τ => Real.exp τ ^ 2) (by fun_prop)).1.mul (hl (star q * unit i)).1 using 2 with a
    simp only [w, A, map_smul, smul_eq_mul]; congr 1
    generalize place (level a) (ray a) = x; fin_cases i <;> simp [part_apply] <;> simp [unit] <;> ring
  have ck := k.continuous
  have := V.hasConst
  have s₁ : Supp (tsupport χ) fun a : Γ.Cone => χ (level a) := fun _ => image_eq_zero_of_notMem_tsupport
  have dip (q x) (u : π.map a x ∈ punctured Δ U y) (v : σ.map b x ∈ punctured Δ U y) : dipole Δ (shape D o) V y q x =
      ∑ i, (A (position Γ m U y (π.map a x)) * unit i).re * part i (w q (position Γ m U y (σ.map b x))) := by
    have h := chart.places (x := V.var) (a := Sum.elim (fun _ => _) fun _ => _) (Sum.rec (fun _ => left x u) fun _ => right x v)
    have sum (a b : ℍ) : ∑ i, (a * unit i).re * part i b = (a * b).re := by
      conv_rhs => rw [← sum_part b]
      simp only [Fin.sum_univ_four, mul_add, mul_smul_comm, re_add, re_smul, smul_eq_mul, mul_comm]
    rw [sum, dipole, rel_eq r h, Quaternion.inv_def, normSq_eq_norm_mul_self, ← sq, ← exp_lev h, (right x v).level]
    simp only [Sum.elim_inl, Sum.elim_inr, w, A]
    have turn (t : ℝ) (a b : ℍ) : t * (t • star b * a * q).re = (a * t ^ 2 • (q * star b)).re := by simp; ring
    exact turn ..
  have main := form_legs fib (lin.testOn (by fun_prop) k.compact s₁) (lin.testOn (by fun_prop) k.compact (supp_level_mul χ fun a => f (ray a)))
    (fun i => up (hl (unit i)).1) (fun i => up (sw 1 i)) (fun i => up (sw q i)) (dip 1) (dip q)
  simp only [Variety.cut_Ω, form, ← ω] at main
  refine .trans (congrArg ((Δ.variety V).Ω y _ · _ _) (funext fun x => ?_)) (main.trans ?_)
  · have u : π.map a x ∈ punctured Δ U y ↔ Good x.1 (V.var (.inl ())) := ⟨fun h => (left x h).good, fun h e => h.2 ((depthAt_of_hom ra).symm.trans e)⟩
    have v : σ.map b x ∈ punctured Δ U y ↔ Good x.1 (V.var (.inr ())) := ⟨fun h => (right x h).good, fun h e => h.2 ((depthAt_of_hom rb).symm.trans e)⟩
    by_cases i : Good x.1 (V.var (.inl ())); swap; · simp [probe, cutoffOfLevel, u, i]
    by_cases j : Good x.1 (V.var (.inr ())); swap; · simp [probe, cutoffOfLevel, v, j]
    simp only [probe, cutoffOfLevel, Pi.mul_apply, comp, indicator_of_mem (u.2 i), indicator_of_mem (v.2 j), 
      indicator_of_mem (s := {p | Good p (V.var (.inl ()))}) i, indicator_of_mem (s := {p | Good p (V.var (.inr ()))}) j,
      (left x (u.2 i)).level, (right x (v.2 j)).level]
    by_cases n : χ (level (position Γ m U y (σ.map b x))) = 0
    exacts [by simp [n], by rw [eq _ _ (mem_space x).1 (right x (v.2 j)) (subset_closure n)]]
  have half (τ : ℝ) : Real.exp (-τ / 2) * Real.exp (-τ / 2) = (Real.exp τ)⁻¹ := by rw [← Real.exp_add, add_halves, Real.exp_neg]
  have first (i j) := (lin.form (by fun_prop) k.compact s₁ (hl (unit i)) (hl (unit j))).2.trans <| .trans (integral_congr_ae (.of_forall fun a => by
    simp only [place, Quaternion.star_smul, star_mul, smul_mul_assoc, mul_smul_comm, smul_smul, ← GaussianFoundations.Lie.S3.inv_eq, mul_assoc,
      inv_mul_cancel_left₀ (ne_zero_of_mem_unit_sphere (ray a)), Real.exp_neg]
    congr 1; linear_combination χ (level a) * (Real.exp (level a))⁻¹ / 4 * half (level a)))
    (integral_ray r.bot at' (k.mul (α := fun τ => (Real.exp τ ^ 2)⁻¹) (by fun_prop (disch := simp))) (continuous_const (y := (4⁻¹ : ℝ) • (star (unit i) * unit j))))
  let ψ (i j) (a : Γ.Cone) := χ (level a) * (f (ray a) * part i (w 1 a) * part j (w q a))
  have cψ (i j) : Continuous (ψ i j) := .mul (by fun_prop) (.mul (.mul (by fun_prop) (sw 1 i).1) (sw q j).1)
  have second (i j) : (Y.Ω ((((punctured Δ U y).indicator fun x => χ (level (position Γ m U y x)) * f (ray (position Γ m U y x))) *
      fun x => part i (w 1 (position Γ m U y x))) * fun x => part j (w q (position Γ m U y x))) t t).re = ∫ a, ψ i j a * Real.exp (level a) ∂vol Γ.Cone := by
    have T := lin.testOn (cψ i j) k.compact (supp_level_mul _ _)
    have E := lin.rad Real.contDiff_exp
    rw [show _ * _ * _ = (punctured Δ U y).indicator fun x => ψ i j (position Γ m U y x) by ext x; by_cases h : x ∈ punctured Δ U y <;> simp [h, ψ, mul_assoc],
      Y.Ω_congr T (fun x h => E.smooth x (T.2 h)) (fun x h => st x (T.2 h)) fun x h => near (T.2 h), ← Y.star_Ω T (fun x h => st x (T.2 h)) fun x h => E.smooth x (T.2 h),
      Y.Ω_congr T (fun x h => E.smooth x (T.2 h)) (fun x h => E.smooth x (T.2 h)) fun x h => near (T.2 h), (lin.form (cψ i j) k.compact (supp_level_mul _ _) E E).2]
    refine .trans (congrArg (fun x : ℍ => (star x).re) ((integral_congr_ae (.of_forall fun a => ?_)).trans (integral_smul_const (fun a => ψ i j a * Real.exp (level a)) 1))) (by simp)
    ext <;> simp [Real.exp_neg]
  have int (i j) : Integrable (fun a => (ψ i j a * Real.exp (level a)) • (star (unit i) * unit j)) (vol Γ.Cone) :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (hasCompactSupport_level k.compact).mul_right.mul_right.smul_right
  rw [mul_smul, ← integral_ray r.bot at' (k.mul (α := fun τ => Real.exp τ ^ 4) (by fun_prop)) (by fun_prop), integral_congr_ae
    (g := fun a => ∑ i, ∑ j, (ψ i j a * Real.exp (level a)) • (star (unit i) * unit j)) (μ := vol Γ.Cone) (.of_forall fun a => ?_),
    integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => int i j]
  · simp only [fun i => integral_finsetSum .univ fun j _ => int i j, integral_smul_const, Finset.smul_sum, first, second, integral_const, probReal_univ, one_smul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by module
  trans (χ (level a) * f (ray a) * Real.exp (level a)) • (star (∑ i, part i (w 1 a) • unit i) * ∑ j, part j (w q a) • unit j)
  · simp only [sum_part]
    simp only [w, A, place, Quaternion.star_smul, one_mul, star_star, smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
    congr 1; field_simp; rw [sq (Real.exp (-(level a / 2))), ← neg_div, half]; field_simp
  · simp only [star_sum, Finset.sum_mul_sum, Finset.smul_sum, Quaternion.star_smul, smul_mul_assoc, mul_smul_comm, ψ]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by module

end QuaternionForms.Position

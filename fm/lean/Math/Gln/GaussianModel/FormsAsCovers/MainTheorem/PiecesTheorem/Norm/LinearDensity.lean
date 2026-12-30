import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.FarTests.ProfileTests

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Fibres
open FormsAsCovers.Tests FormsAsCovers.Period FormsAsCovers.Close Filter Topology NumberField MeasureTheory
open Grand (HasField Fld frank fdeg Arith thetaCode)
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Graph (Pair IsGauss)
open FormsAsCovers.Summit.Near (hilbertOf)
open FormsAsCovers.Summit.Products.Rough (shift)
open GaussianFoundations.Ideles (Place DegOne)

variable {n N d : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero N] [NeZero d] {φ : RamanujanBound.Cusp.GA (frank n) (Fld n) → ℂ} {P : Type} [Divisors P]

def IsSteady (T : Sheaves P) (V : T.Ob) : Prop := ∀ ⦃E⦄, T.Eff E → Tendsto (fun δ : ℝ => T.mass (T.cone (δ • E) V)) (𝓝[>] 0) (𝓝 0)

omit [Divisors P] in
theorem IsSteady.twist {T : Sheaves P} {V U} (h : IsSteady T V) (div : U ∈ T.Div) : IsSteady T (T.twist U V) := fun E e => by
  obtain ⟨R, one, dom⟩ := T.exists_dom div
  refine squeeze_zero' (.of_forall fun _ => T.mass_nonneg _) (eventually_nhdsWithin_of_forall fun δ p => ?_) (by simpa using (h e).const_mul (T.cost R))
  rw [T.cone_twist (Sheaves.eff_smul e (le_of_lt p)) div]; exact dom.mass_le one _

section
variable {ι : Type} {Z : GaussianFoundations.Flow} {B : Boxes (Fld n) Z ι} {𝒯 : AddSubmonoid (Z → ℝ)} {D : Base B (total P) 𝒯} {l : List ((P → Pair n) × ℂ)} {lines : List (P → ℝ)} {slow : P → ℝ}
  {V : Submodule ℝ (Z → ℝ)} {δ : ∀ H : (convex P).Convex, (Deg H → ℝ) →ₗ[ℝ] Z → ℝ}

variable (N d φ D l lines V δ) in
structure IsRule : Prop where
  mem (H χ) : δ H χ ∈ V
  null {Ψ : Z → ℝ} : (0, Ψ) ∈ integrals N d φ D l lines → ∀ H χ, ∫ z, Ψ z * δ H χ z = 0
  density : ∀ᶠ T in theories P d, ∀ ⦃H a χ M⦄, T.Div = Deg H → T.IsTest (fun _ => True) a χ → IsSteady T M →
    IsThick D T M ∧ IsDensity N D φ l T (T.op (points lines) χ) M (δ H (hilbertOf H χ M))

variable (deg : HasDegrees D slow) (cont : ∀ g ∈ V, Continuous g)
include deg cont

theorem exists_rule [FiniteDimensional ℝ V] (dens : HasDensities N d φ D l (· ∈ V))
    (enough : ∀ μ : Module.Dual ℝ V, ∃ t ∈ integrals N d φ D l lines, ∀ g : V, ∫ z, t.2 z * g.1 z = μ g) : ∃ δ, IsRule N d φ D l lines V δ := by
  classical
  obtain ⟨W, seen, least⟩ := exists_minimal_of_wellFoundedLT (fun W : Submodule ℝ V => ∀ᶠ T in theories P d, ∀ ⦃H : (convex P).Convex⦄ ⦃a χ M⦄ (g : V), T.Div = Deg H →
    T.IsTest (fun _ => True) a χ → IsThick D T M → IsDensity N D φ l T (T.op (points lines) χ) M g → g ∈ W) ⟨⊤, by simp⟩
  have := Module.Free.of_divisionRing ℝ W
  let b := Module.finBasis ℝ W
  choose μ coord using fun i => LinearMap.exists_extend (b.coord i)
  choose t mem eq using fun i => enough (μ i)
  let fibre (H : (convex P).Convex) : Module.End ℝ (Deg H → ℝ) := if m : D.fast ∈ Deg H then 1 - .funLeft ℝ ℝ (-⟨_, m⟩ + ·) else 0
  let δ H : (Deg H → ℝ) →ₗ[ℝ] W := ∑ i, ((t i).1 H ∘ₗ fibre H).smulRight (b i)
  refine ⟨fun H => V.subtype ∘ₗ W.subtype ∘ₗ δ H, fun H χ => (δ H χ).1.2, fun {Ψ} m H χ => ?_, ?_⟩
  · have int (g : V) := (m.1.1.mul (cont _ g.2)).integrable_of_hasCompactSupport (μ := volume) m.1.2.mul_right
    let μ : Module.Dual ℝ V := ⟨⟨fun g => ∫ z, Ψ z * g.1 z, fun f g => by simpa [mul_add] using integral_add (int f) (int g)⟩,
      fun c g => by simp [mul_left_comm _ c, integral_const_mul]⟩
    exact (least (y := W ⊓ μ.ker) ((seen.and m.2).mono fun _ h _ _ _ _ g e a k f => ⟨h.1 g e a k f, (h.2 e a k f).symm⟩) inf_le_left (δ H χ).2).2
  filter_upwards [dens, seen, eventually_all.2 fun i => (mem i).2, eventually_theories_of_rich (deg.fast.eventually deg.fast.1)] with T dens seen values flat H a χ M div test along
  obtain ⟨thick, g, dens, sol⟩ := dens (Sheaves.thick_top.exists_op test (points lines)).choose_spec along
  have e : fibre H (hilbertOf H χ M) = fibreOf T D.fast χ M := funext fun g => by
    simp [fibre, div.le flat.1.1, hilbertOf, fibreOf, T.twist_add (neg_mem flat.1.1) (div.ge g.2)]
  suffices k : δ H (hilbertOf H χ M) = ⟨⟨g, sol⟩, seen _ div test thick dens⟩ from ⟨thick, by simpa [k] using dens⟩
  refine (LinearMap.sum_apply ..).trans (.trans (Finset.sum_congr rfl fun i _ => congrArg (fun x : ℝ => x • b i) ?_) (b.sum_repr _))
  exact (congrArg _ e).trans ((values i div test thick dens).trans ((eq i ⟨g, sol⟩).trans (LinearMap.congr_fun (coord i) ⟨_, seen _ div test thick dens⟩)))

variable (rule : IsRule N d φ D l lines V δ)
include rule

omit cont in
theorem IsRule.value {t} (m : t ∈ integrals N d φ D l lines) : ∀ᶠ H in polars P, ∀ {X : Summit.Model P d} {Y : X.Over} {E : Y.Cx H}, Transport.IsThick E →
    ∀ (g f : Deg H), ∀ x ≥ (0 : ℝ), f.1 = x • D.fast → t.1 H (shift (g + f) E.obj.chi - shift g E.obj.chi) = x * ∫ z, t.2 z * δ H (shift g E.obj.chi) z := by
  filter_upwards [polars_theory (rule.density.and (m.2.and (eventually_theories_of_rich (deg.fast.eventually deg.fast.1))))] with H all X Y E thick g f x pos eq
  have ample := ample_polar (H := H) Y
  have same := deg_polarOf ample
  have div := (div_theory _ Y).trans same
  obtain ⟨⟨dens, values, flat⟩, M, rows, along⟩ := And.intro (all Y _ same) (exists_changePolarisation ample thick)
  have test : (theory (polarOf ample) Y).IsTest (fun _ => True) 1 Local.euler := Cox.isTest_chi ..
  obtain ⟨thick, dens⟩ := dens div test (IsSteady.twist along (div.ge g.2))
  have e (g : Deg H) : hilbertOf H Local.euler ((theory (polarOf ample) Y).twist g M) = shift g E.obj.chi := funext fun c =>
    (congrArg _ (Sheaves.twist_add _ (div.ge c.2) (div.ge g.2) M).symm).trans (rows (c + g)).1
  rw [← e, ← e, ← values div test thick dens, ← smul_eq_mul, ← map_smul]
  refine congrArg _ (funext fun c => ?_)
  rw [Pi.smul_apply, smul_eq_mul, fibreOf, ← flat_linear flat test pos, ← eq]
  refine congrArg (Local.euler · - _) ?_
  rw [← Sheaves.twist_add _ (div.ge c.2) (div.ge (g + f).2), ← Sheaves.twist_add _ (div.ge c.2) (div.ge g.2), ← Sheaves.twist_add _ (div.ge f.2) (div.ge (add_mem c.2 g.2)),
    Submodule.coe_add, ← add_assoc, add_comm]

set_option maxHeartbeats 400000 in
theorem IsRule.values {s : Set (PolarisedTester P)} (count : s.Countable) : ∀ᶠ H in polars P, ∀ t ∈ integrals N d φ D l lines,
    t.1 ∈ Submodule.span ℝ {u ∈ s | ∃ Ψ, (u, Ψ) ∈ integrals N d φ D l lines} → ∀ {X : Summit.Model P d} {Y : X.Over} {E : Y.Cx H}, Transport.IsThick E →
      ∀ (g f : Deg H), ∀ x ≥ (0 : ℝ), f.1 = x • D.fast → t.1 H (shift (g + f) E.obj.chi - shift g E.obj.chi) = x * ∫ z, t.2 z * δ H (shift g E.obj.chi) z := by
  have := (count.mono (Set.sep_subset s fun u => ∃ Ψ, (u, Ψ) ∈ integrals N d φ D l lines)).to_subtype
  choose Ψ mem using fun u : {u ∈ s | ∃ Ψ, (u, Ψ) ∈ integrals N d φ D l lines} => u.2.2
  filter_upwards [eventually_countable_forall.2 fun u => rule.value deg (mem u)] with H all t m span X Y E thick g f x pos eq
  have int (t : integrals N d φ D l lines) := (t.2.1.1.mul (cont _ (rule.mem H (shift g E.obj.chi)))).integrable_of_hasCompactSupport (μ := volume) t.2.1.2.mul_right
  let μ : Module.Dual ℝ (integrals N d φ D l lines) := ⟨⟨fun t => ∫ z, t.1.2 z * δ H (shift g E.obj.chi) z, fun a b => by simpa [add_mul] using integral_add (int a) (int b)⟩,
    fun c t => by simp [mul_assoc, integral_const_mul]⟩
  let p := LinearMap.fst ℝ _ _ ∘ₗ (integrals N d φ D l lines).subtype
  let ν : Module.Dual ℝ (PolarisedTester P) := ⟨⟨(· H (shift (g + f) E.obj.chi - shift g E.obj.chi)), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have ker : p.ker ≤ (ν ∘ₗ p).eqLocus (x • μ) := by
    rintro ⟨⟨u, Ψ⟩, m⟩ z; obtain rfl : u = 0 := z; exact (mul_eq_zero_of_right x (rule.null m ..)).symm
  have le : Submodule.span ℝ {u ∈ s | ∃ Ψ, (u, Ψ) ∈ integrals N d φ D l lines} ≤ ((ν ∘ₗ p).eqLocus (x • μ)).map p := by
    rw [Submodule.span_le]
    intro u i
    exact Submodule.mem_map_of_mem (f := p) (r := ⟨_, mem ⟨u, i⟩⟩) (LinearMap.mem_eqLocus.2 (all ⟨u, i⟩ thick g f x pos eq))
  obtain ⟨v, good, same⟩ := le span
  have : ν (p (⟨t, m⟩ - v + v)) = (x • μ) (⟨t, m⟩ - v + v) := add_mem (S := Submodule ℝ _) (s := (ν ∘ₗ p).eqLocus (x • μ)) (ker (sub_eq_zero.2 same.symm : p (⟨t, m⟩ - v) = 0)) good
  rw [show (⟨t, m⟩ - v + v : integrals N d φ D l lines) = ⟨t, m⟩ from Subtype.ext (sub_add_cancel t v.1)] at this
  exact this

end

variable {L : GaussianFoundations.Lin} [GaussianFoundations.World L] [Arith L] [IsGauss (Fld n)] {Z : GaussianFoundations.Flow} {W : GaussianFoundations.Integers.Cover (thetaCode L) Z} {Λ : LanglandsGroupTheory.Labels W (Fld n)}
  {Fr : DegOne (Fld n) → flow Λ} {S : Finset (Place (Fld n))} {pr : P → Pair n} {h : Recurrence (Fld n)} {B : TowerBands Fr S pr} {K : FactorListData P n}

variable (N d φ h B K) in
irreducible_def TowerBands.density (j : ℕ) : ∀ H : (convex P).Convex, (Deg H → ℝ) →ₗ[ℝ] flow (B.C j).labels → ℝ :=
  Classical.epsilon (IsRule (n := n) N d φ (B.X j).base K.forms K.lines (h.solutions ((B.C j).q ∘ Fr)))

variable (N φ Fr S pr h K) in
structure FactorListData.IsSolved : Prop where
  frob : AreFrobenius Λ Fr
  solves : Solves N Fr S φ h
  few : K.forms.length ≤ 2
  suits : ∃ (R : NestedBandPair (n := Graph.base n) (fun p => (pr p).det) S) (ρ : _), R.Suits N φ K ρ

omit [NeZero N] in
theorem of_thetas_units {j x} (m : x ∈ thetas (B.X j).toGraphs) (t : ℤ) : x.2 t ∈ Grand.Limit.units P ∧ ∀ p, FormsAsCovers.Graph.IsFinite (pr p).det →
    (B.X j).order p (GaussianFoundations.Flow.shift _ (GaussianFoundations.Flow.real _ t) x.1) = x.2 t p := let ⟨_, _, k⟩ := (of_thetas m).2; ⟨(k t).1.1, (k t).2⟩

variable (solved : K.IsSolved N φ Fr S pr h)
include solved

variable (d B) in
theorem FactorListData.IsSolved.isRule (j) : IsRule (n := n) N d φ (B.X j).base K.forms K.lines (h.solutions ((B.C j).q ∘ Fr)) (B.density N d φ h K j) := by
  obtain ⟨frob, solves, few, R, ρ, suits⟩ := solved
  have cheb := FormsAsCovers.Cover.Eqns.isChebotarev_onto frob.isChebotarev (B.C j).onto
  have lie := lie_flow (B.C j).labels (B.C j).lie
  have : FiniteDimensional ℝ (h.solutions ((B.C j).q ∘ Fr)) := h.finiteDimensional_solutions cheb lie
  rw [TowerBands.density]
  refine Classical.epsilon_spec (exists_rule (n := n) (V := h.solutions ((B.C j).q ∘ Fr)) ((B.X j).hasDegrees suits.family.dets) (fun _ (m : h.Holds _ _) => m.1)
    (solves.2 _ (B.X j) (l := K.forms) (List.forall_mem_map.2 (suits.each · · |>.1)) few d) fun μ => ?_)
  obtain ⟨x, mem, eq⟩ := R.exists_theta (B.X j).toGraphs h cheb lie (y := 0) (by simp) (K.forms.length * ((frank n - 1) / 2)) μ
  obtain ⟨M, _, le⟩ := mild_bounded (of_thetas mem).1.2
  have : (0 : ℝ) < fdeg n := mod_cast Module.finrank_pos
  refine ⟨_, suits.signed_mem (B.X j) (B.legs j).to_subtype.some (of_thetas mem).1 (of_thetas_units mem) 0 (ε := Real.exp (-1) / fdeg n / M) (by positivity)
    (fun z => by grw [le z, div_mul_cancel₀ _ (ne_of_gt ‹_›)]) 0, fun g => .trans ?_ (eq g.1 g.2)⟩
  simp [GaussianFoundations.Flow.shift]

theorem Flight.eventually_value {y 𝓛} (F : Flight d N φ h B K y 𝓛) : ∀ᶠ H in polars P, ∀ ⦃ψ⦄, B.IsProfile y ψ → ∀ᶠ j in atTop,
    ∀ {X : Summit.Model P d} {Y : X.Over} {E : Y.Cx H}, Transport.IsThick E → ∀ (g f : Deg H), ∀ x ≥ (0 : ℝ), f.1 = x • (pr · |>.det.z) → ∀ L,
      F.test ψ L H (shift (g + f) E.obj.chi - shift g E.obj.chi) = x * fdeg n * ∫ z, ψ z * B.density N d φ h K j H (shift g E.obj.chi) ((B.C j).q z) := by
  have := F.countable
  obtain ⟨R, ρ, suits⟩ := solved.suits
  filter_upwards [eventually_countable_forall.2 fun j => (solved.isRule d B j).values (n := n) ((B.X j).hasDegrees suits.family.dets) (fun _ (m : h.Holds _ _) => m.1)
    (Set.countable_range fun i : F.J × ℕ => (F.x i.1).1 i.2)] with H all ψ profile
  filter_upwards [(F.gives profile).2, (F.c ψ).support.eventually_all.2 fun i _ => (F.mem i).1.2] with j whole parts X Y E thick g f x pos eq L
  obtain ⟨Ψ, mem, same⟩ := whole L
  have : (0 : ℝ) < fdeg n := mod_cast Module.finrank_pos
  refine (all j _ mem ?_ thick g f (x * fdeg n) (by positivity) (eq.trans (funext fun p => ?_))).trans (congrArg _ (same _ ((solved.isRule d B j).mem ..)))
  · simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply]
    exact Submodule.sum_mem _ fun i m => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨(i, L), rfl⟩, (parts i m L).imp fun _ => And.left⟩)
  · simp [(B.X j).orders.fast, show fdeg (Graph.base n) = fdeg n from rfl, field]

variable (d B) in
theorem FactorListData.IsSolved.eventually_mean (i) : ∀ᶠ H in polars P, ∀ᶠ j in atTop, ∀ {X : Summit.Model P d} {Y : X.Over} {E : Y.Cx H}, Transport.IsThick E → ∀ (g : Deg H) {χ : _ → ℝ},
    Continuous χ → HasCompactSupport χ → letI mean j := ∫ z, χ ((B.C i).q z) * B.density N d φ h K j H (shift g E.obj.chi) ((B.C j).q z); mean j = mean i := by
  obtain ⟨R, ρ, suits⟩ := solved.suits
  obtain ⟨m, x, spans⟩ := B.exists_thetas (h := h) (R := R) solved.frob (y := 0) (by simp) (K.forms.length * ((frank n - 1) / 2)) i
  have pos : (0 : ℝ) < fdeg n := mod_cast Module.finrank_pos
  have units (l) := of_thetas_units (x l).2
  choose M M0 le using fun l => mild_bounded (of_thetas (x l).2).1.2
  have key (l j) (lift : ∃ θ, Cover.Early (-1) θ ∧ θ ∘ (B.C j).q = (x l).1.1 ∘ (B.C i).q ∧ ∀ (t : ℤ) p, FormsAsCovers.Graph.IsFinite (pr p).det →
      (B.X j).order p (GaussianFoundations.Flow.shift _ (GaussianFoundations.Flow.real _ t) θ) = (x l).1.2 t p) : ∀ᶠ H in polars P, ∀ {X : Summit.Model P d} {Y : X.Over} {E : Y.Cx H}, Transport.IsThick E →
      ∀ g f : Deg H, f.1 = (pr · |>.det.z) → R.signed 0 (x l).1.2 (K.test d) (Real.exp (-1) / fdeg n / M l) 0 H (shift (g + f) E.obj.chi - shift g E.obj.chi) =
        fdeg n * ∫ z, (x l).1.1 ((B.C i).q z) * R.window (K.forms.length * ((frank n - 1) / 2)) ((flow Λ).pos z - 0) * B.density N d φ h K j H (shift g E.obj.chi) ((B.C j).q z) := by
    obtain ⟨θ, early, eq, order⟩ := lift
    have := M0 l
    have mem := suits.signed_mem (d := d) (B.X j) (B.legs j).to_subtype.some (x := (θ, (x l).1.2)) early (fun t => ⟨(units l t).1, order t⟩) 0
      (ε := Real.exp (-1) / fdeg n / M l) (by positivity) ((B.C j).onto.surjective.forall.2 fun z =>
        (mul_le_mul_of_nonneg_left ((congrArg abs (congrFun eq z)).trans_le (le l _)) (by positivity)).trans (div_mul_cancel₀ _ this.ne').le) 0
    refine ((solved.isRule d B j).value (n := n) ((B.X j).hasDegrees suits.family.dets) mem).mono fun H all X Y E thick g f e => (all thick g f _ pos.le (e.trans (funext fun p => ?_))).trans
      (congrArg _ ((integral_onto (B.C j).onto (mem.1.1.mul (show h.Holds _ _ from (solved.isRule d B j).mem ..).1) mem.1.2.mul_right).symm.trans (congrArg _ (funext fun z => ?_))))
    · simp [(B.X j).orders.fast, show fdeg (Graph.base n) = fdeg n from rfl, field]
    · rw [show (B.C j).onto.hom z = (B.C j).q z from rfl]
      simp [GaussianFoundations.Flow.shift, show θ ((B.C j).q z) = _ from congrFun eq z, (B.C j).restricts.pos z]
  filter_upwards [eventually_all.2 fun l => eventually_countable_forall.2 fun j => eventually_imp_distrib_left.2 (key l j),
    polars_mem (u := (fdeg n : ℝ) • (B.X i).base.fast) (Submodule.smul_mem _ _ ((B.X i).hasDegrees suits.family.dets).fast.1)] with H key mem
  filter_upwards [eventually_all.2 fun l => B.lift (of_thetas (x l).2).1] with j lift X Y E thick g χ c k
  obtain ⟨a, sum⟩ := spans c k
  have up (j) := (holds_onto h (B.C j).onto.surjective).2 ((solved.isRule d B j).mem H (shift g E.obj.chi))
  have e : (fdeg n : ℝ) • (B.X i).base.fast = (pr · |>.det.z) := funext fun p => by simp [(B.X i).orders.fast, show fdeg (Graph.base n) = fdeg n from rfl, field]
  refine (sum _ (up j)).symm.trans (.trans (Finset.sum_congr rfl fun l _ => congrArg _ (mul_left_cancel₀ pos.ne' ?_)) (sum _ (up i)))
  exact (key l j ((lift l).imp fun _ k => ⟨k.1, k.2.1, fun t p f => (k.2.2 t p f).trans ((units l t).2 p f)⟩) thick g ⟨_, mem⟩ e).symm.trans
    (key l i ⟨_, (of_thetas (x l).2).1, rfl, fun t => (units l t).2⟩ thick g ⟨_, mem⟩ e)

theorem Flight.eventually_level {y 𝓛} (F : Flight d N φ h B K y 𝓛) : ∀ᶠ H in polars P, ∀ ⦃ψ j⦄ ⦃χ : _ → ℝ⦄, B.IsProfile y ψ → Continuous χ → HasCompactSupport χ → ψ = χ ∘ (B.C j).q →
    ∀ {X : Summit.Model P d} {Y : X.Over} {E : Y.Cx H}, Transport.IsThick E → ∀ (g f : Deg H), ∀ x ≥ (0 : ℝ), f.1 = x • (pr · |>.det.z) → ∀ L,
      F.test ψ L H (shift (g + f) E.obj.chi - shift g E.obj.chi) = x * fdeg n * ∫ z, ψ z * B.density N d φ h K j H (shift g E.obj.chi) ((B.C j).q z) := by
  filter_upwards [F.eventually_value solved, eventually_countable_forall.2 (solved.eventually_mean d B)] with H value mean ψ j χ profile c k e X Y E thick g f x pos eq L
  obtain ⟨_, value, mean⟩ := ((value profile).and (mean j)).exists
  exact (value thick g f x pos eq L).trans (congrArg _ (e ▸ mean thick g c k))

end FormsAsCovers.Summit.Fibres

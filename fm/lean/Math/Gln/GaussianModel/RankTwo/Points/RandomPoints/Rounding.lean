import Gln.GaussianModel.RankTwo.Points.RandomPoints.Laws
import Gln.GaussianModel.RankTwo.Points.RandomPoints.Sequences
import Gln.GaussianModel.RankTwo.Planes.FactorExchange

noncomputable section
namespace RankTwoForms.Points
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Planes Filter Topology MeasureTheory
open Weight (uniform IsLimit)
open scoped Classical
variable {p : RayPrime} {N : Ideal FldInt} {n : ℕ} {ε θ : ℝ} {μ : RayPrime → Weight G} {J : RayPrime → ℕ}

theorem measurable_lattice_coord {X : Type} [MeasurableSpace X] {f : Lattices.Lat → IntMat → X} (m : ∀ γ, Measurable (f · γ)) : Measurable fun B : G => f B (coord B) :=
  let _ : MeasurableSpace IntMat := ⊤
  (measurable_from_prod_countable_left (f := fun x : _ × IntMat => f x.1 x.2) m).comp (measurable_mk.prodMk (measurable_coord id))

theorem isClassFn_of {f : Lattices.Lat → IntMat ⧸ keeps N → ℝ} (m : ∀ q, Measurable (f · q)) (b : ∀ Λ q, |f Λ q| ≤ 1) : IsClassFn N fun B => f B (coord B) :=
  ⟨measurable_lattice_coord (f := fun Λ γ => f Λ γ) fun _ => m _, fun _ => b .., fun _ _ k => by simp [QuotientGroup.mk_mul_of_mem _ k]⟩

theorem tendsto_prob_altitude : Tendsto (fun R => (Weight.ofMeasure volume).prob {Λ | R < altitude Λ}) atTop (𝓝 0) := by
  obtain ⟨C, -, h⟩ := volume_altitude
  exact squeeze_zero' (by simp) ((eventually_gt_atTop 0).mono fun R r => (Weight.prob_mono _ fun _ => le_of_lt (α := ℝ)).trans
    ((Weight.prob_ofMeasure_le _).trans (h R r))) ((tendsto_pow_atTop two_ne_zero).const_div_atTop C)

theorem fromLine_snd (B B' z) : (fromLine p B z).2 = (fromLine p B' z).2 := rfl

theorem measurable_fromLine {f : G → G} (m : Measurable f) : Measurable fun B => (fromLine p (f B)).1 := (m.mul_const _).mul_const _

theorem tendsto_base : Tendsto (fun p : RayPrime => dyadicBase p) cofinite atTop := tendsto_dyadicBase.comp (tendsto_atTop.2 eventually_prime_ge)

def slopeOf (q : IntMat ⧸ keeps (p.asIdeal ^ n)) : Fin (p.1 ^ n) := Classical.epsilon fun ρ => (IntMat.upper ρ.1 : _ ⧸ keeps (p.asIdeal ^ n)) = q

def HasSlope (q : IntMat ⧸ keeps (p.asIdeal ^ n)) : Prop := (IntMat.upper (slopeOf q).1 : _ ⧸ keeps (p.asIdeal ^ n)) = q

@[simp] theorem hasSlope_upper (ζ : ℕ) : HasSlope (IntMat.upper ζ : _ ⧸ keeps (p.asIdeal ^ n)) :=
  Classical.epsilon_spec (p := fun ρ : Fin (p.1 ^ n) => (IntMat.upper ρ.1 : _ ⧸ keeps (p.asIdeal ^ n)) = IntMat.upper ζ) ⟨.ofNat _ ζ, by simp [keeps_pow_eq_iff]⟩

@[simp] theorem slopeOf_upper (ζ : ℕ) : (slopeOf (IntMat.upper ζ : _ ⧸ keeps (p.asIdeal ^ n))).1 = ζ % p.1 ^ n := by
  simpa [HasSlope, keeps_pow_eq_iff, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt, eq_comm] using hasSlope_upper (p := p) (n := n) ζ

@[simp] theorem mk_line (Λ) (ζ : ℕ) : ((basis Λ * upper (ζ : Adele) : G) : Lattices.Lat) = Λ := by simpa using mk_mul_upper (basis Λ) ζ

@[simp] theorem coord_line (Λ) (ζ : ℕ) : coord (basis Λ * upper (ζ : Adele)) = IntMat.upper ζ := by simp [coord_eq]

variable (p n) in
def straighten (B : G) : G := basis B * upper ((slopeOf (coord B : _ ⧸ keeps (p.asIdeal ^ n))).1 : Adele)

theorem HasSlope.exists_eq {B} (h : HasSlope (coord B : _ ⧸ keeps (p.asIdeal ^ n))) : ∃ γ ∈ keeps (p.asIdeal ^ n), straighten p n B * ofInt γ = B :=
  ⟨_, QuotientGroup.eq.1 h, by simp [straighten, mul_assoc]⟩

def roundBasis (p : RayPrime) (J : ℕ) (B : G) : G := net (dyadicBase p) B * upper ((slopeOf (coord B : _ ⧸ keeps (p.asIdeal ^ J))).1 : Adele)

def roundLaw (p : RayPrime) (J : ℕ) : Weight G := ((netLaw (dyadicBase p)).prod (uniform (Fin (p.1 ^ J)))).map fun a => a.1 * upper (a.2.1 : Adele)

instance {J} : (roundLaw p J).IsMean := inferInstanceAs (Weight.map _ _).IsMean

structure Reaches (μ : RayPrime → Weight G) (J : RayPrime → ℕ) : Prop where
  random : RandomBasis μ
  tendsto : Tendsto J cofinite atTop
  le : ∀ᶠ p in cofinite, J p ≤ p
  near : ∀ ε > 0, ∀ᶠ p : RayPrime in cofinite, ∀ f, IsClassFn (p.asIdeal ^ J p) f → |μ p f - lineLaw p f| ≤ ε

theorem reaches_line (t : Tendsto J cofinite atTop) (l : ∀ᶠ p in cofinite, J p ≤ p) : Reaches lineLaw J :=
  ⟨randomBasis_line, t, l, fun _ e => .of_forall (by simp [e.le])⟩

theorem RandomBasis.exists_reaches (h : RandomBasis μ) : ∃ J, Reaches μ J := by
  obtain ⟨J, t, k⟩ := exists_slow fun n => (eventually_prime_ge (n + 1)).and (h.near _ n.succ_pos _ (Nat.one_div_pos_of_nat (n := n)))
  refine ⟨(J · + 1), h, (tendsto_add_atTop_nat 1).comp t, k.mono fun _ k => (k _ le_rfl).1, fun ε e => ?_⟩
  filter_upwards [k, (tendsto_one_div_add_atTop_nhds_zero_nat.comp t).eventually_le_const e] with p k l f c using ((k _ le_rfl).2 f c).trans l

namespace Reaches
variable (h : Reaches μ J)
include h

theorem prob_le (e : 0 < ε) : ∀ᶠ p : RayPrime in cofinite, ∀ A : IntMat ⧸ keeps (p.asIdeal ^ J p) → Set Lattices.Lat, (∀ q, MeasurableSet (A q)) →
    (μ p).prob {B | ↑B ∈ A (coord B)} ≤ (Weight.ofMeasure volume fun Λ => slopes p fun ζ => (A (IntMat.upper ζ)).indicator 1 Λ) + ε :=
  (h.near ε e).mono fun p k A m => by
    simpa [lineLaw] using! sub_le_iff_le_add'.1 (le_of_abs_le (k _ (isClassFn_of (f := fun Λ q => (A q).indicator 1 Λ) (fun q => measurable_one.indicator (m q))
      fun Λ q => by unfold Set.indicator; split <;> simp)))

theorem round (e : 0 < ε) : ∀ᶠ p in cofinite, ∀ A, ((μ p).map (roundBasis p (J p))).prob A ≤ (roundLaw p (J p)).prob A + ε := by
  filter_upwards [h.prob_le e, h.le] with p k l A
  refine (k (fun q => net (dyadicBase p) ⁻¹' {B | B * upper ((slopeOf q).1 : Adele) ∈ A}) fun _ => SimpleFunc.measurableSet_preimage ..).trans_eq ?_
  simp only [slopeOf_upper, add_left_inj]
  exact Weight.congr (.ofMeasure volume) fun Λ => slopes_mod l fun ρ => A.indicator 1 (net (dyadicBase p) Λ * upper (ρ : Adele))

theorem rare : Tendsto (fun p => (μ p).prob {B | ¬(HasSlope (coord B : _ ⧸ keeps (p.asIdeal ^ J p)) ∧ altitude B ≤ dyadicBase p)}) cofinite (𝓝 0) :=
  (tendsto_zero_iff_le (by simp)).2 fun ε e => by
    filter_upwards [h.prob_le (half_pos e), (tendsto_prob_altitude.comp (tendsto_natCast_atTop_atTop.comp tendsto_base)).eventually_le_const (half_pos e)] with p k l
    exact (k (fun q => {Λ | ¬(HasSlope q ∧ altitude Λ ≤ dyadicBase p)}) (by measurability)).trans ((add_le_add_left (by simpa using! l) _).trans_eq (add_halves ε))

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {Y : Rules W} (σ : SmallNumbers W) (H : Scattered Y)

theorem congruent (W : AllFields τ L) (m : Member) (θ) (e : 0 < ε) : ∀ᶠ p : RayPrime in cofinite, ∀ B, HasSlope (coord B : _ ⧸ keeps (p.asIdeal ^ J p)) →
    Congruent W (power W p θ) ε (m.problem ⟨straighten p (J p) B, p.leg, 1, 0⟩) (m.problem ⟨B, p.leg, 1, 0⟩) := by
  filter_upwards [h.tendsto.eventually (eventually_congruent W θ (m.scale 0) e (m.leg 1)), (tendsto_prime.const_mul_atTop (m.pos 0)).eventually_ge_atTop (m.scale 1)]
    with p c l B s
  obtain ⟨γ, k, e⟩ := s.exists_eq
  simpa [Member.problem, mul_assoc, e] using c p _ (l.trans (coe_far m p).ge) (coe_far m p).le γ k (m.g * straighten p (J p) B)

end Reaches

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {Y : Rules W} (σ : SmallNumbers W) (H : Scattered Y)
include σ H

omit σ H in
theorem RandomBasis.localEx_le (r : RandomBasis μ) (m : Member) (o : 0 < θ) (e : 0 < ε) : ∀ᶠ p in cofinite,
    (μ p fun B => localEx Y p θ (m.problem ⟨B, p.leg, 1, 0⟩)) ≤ (lineLaw p fun B => localEx Y p θ (m.problem ⟨B, p.leg, 1, 0⟩)) + ε := by
  obtain ⟨J, h⟩ := r.exists_reaches
  have c := Y.C_pos
  obtain ⟨δ, d, rfl⟩ : ∃ δ > 0, 4 * Y.C * δ = ε := ⟨ε / (4 * Y.C), by positivity, by field_simp⟩
  filter_upwards [h.near δ d, h.congruent W m θ d] with p near con
  let f (Λ) (q : _ ⧸ keeps (p.asIdeal ^ J p)) := if HasSlope q then Points.localEx Y p θ (m.problem ⟨basis Λ * upper ((slopeOf q).1 : Adele), p.leg, 1, 0⟩) / (2 * Y.C) else 1
  have cl : IsClassFn (p.asIdeal ^ J p) fun B => f B (coord B) := isClassFn_of (fun q => by
    have := continuous_localEx Y (p := p) (s := m.leg 0 * p.leg) (w := m.leg 1 * 1) o 0
    exact .ite (.const _) ((this.measurable.comp (by dsimp only; fun_prop)).div_const _) measurable_const) fun Λ q => by
      unfold f; split
      exacts [by rw [abs_of_nonneg (div_nonneg (localEx_nonneg Y) (by positivity))]; exact div_le_one_of_le₀ (Points.localEx_le Y) (by positivity), by simp]
  have b : Bdd fun B : G => f B (coord B) := ⟨1, cl.abs_le⟩
  have one := (μ p).mono (f := fun B => Points.localEx Y p θ (m.problem ⟨B, p.leg, 1, 0⟩)) (g := fun B => f B (coord B) * (2 * Y.C) + Y.C * δ) fun B => by
    unfold f; split
    · rw [div_mul_cancel₀ _ (by positivity)]; exact localEx_le_add Y o (con B ‹_›)
    · grw [Points.localEx_le]; nlinarith
  have two : (lineLaw p fun B => f B (coord B) * (2 * Y.C)) ≤ lineLaw p fun B => Points.localEx Y p θ (m.problem ⟨B, p.leg, 1, 0⟩) + Y.C * δ :=
    Weight.mono_ae _ <| (show ∀ᶠ B in (lineLaw p).ae, HasSlope (coord B : _ ⧸ keeps (p.asIdeal ^ J p)) by simp [lineLaw]).mono fun B s => by
      simpa [f, s, c.ne', straighten] using localEx_le_add Y o (con B s).symm
  have := r.isMean p
  simp only [Weight.map_add, Weight.mul_const, Weight.const, Weight.IsMean.mass_eq] at one two
  nlinarith [le_of_abs_le (near _ cl)]

theorem RandomBasis.localEx (r : RandomBasis μ) (m : Member) (e : 0 < ε) : ∀ᶠ θ in atTop, ∀ᶠ P in atTop,
    (dyadicLaw P fun p => μ p fun B => localEx Y p θ (m.problem ⟨B, p.leg, 1, 0⟩)) ≤ ε := by
  have d : 0 < ε / 5 := by positivity
  filter_upwards [eventually_localEx σ H m d, eventually_gt_atTop 0] with θ line o
  filter_upwards [line, eventually_dyadic (r.localEx_le (Y := Y) m o d)] with P line k
  linarith [dyadicLaw_le_add d.le k]

omit σ H in
theorem le_of_sq_le {d x δ : ℝ} (h : d ^ 2 ≤ 2 * x) (o : 0 < δ) : d ≤ x / δ + δ := by rw [div_add' _ _ _ o.ne', le_div_iff₀ o]; nlinarith [sq_nonneg (d - δ)]

theorem RandomBasis.distAt (r : RandomBasis μ) (m : Member) {Q : RayPrime → G → Problem} (o : 0 < θ) (e : 0 < ε)
    (k : ∀ Θ, ∀ h > 0, ∀ᶠ p in cofinite, (μ p).prob {B | ¬Congruent W (power W p Θ) h (m.problem ⟨B, p.leg, 1, 0⟩) (Q p B)} ≤ h) :
    ∀ᶠ P in atTop, (dyadicLaw P fun p => μ p fun B => distAt (power W p θ) (Y.member ⟨B, p.leg, 1, 0⟩ m) (Y.val (Q p B))) ≤ ε := by
  have c := Y.C_pos
  obtain ⟨δ, d, rfl⟩ : ∃ δ > 0, 13 * δ = ε := ⟨ε / 13, by positivity, by field_simp⟩
  obtain ⟨Θ, small, l⟩ := ((r.localEx σ H m (pow_pos d 2)).and (eventually_ge_atTop θ)).exists
  filter_upwards [small, eventually_dyadic (k Θ (min δ (δ ^ 2 / Y.C)) (by positivity))] with P small k
  refine (dyadicLaw_le_add (g := fun p => (μ p fun B => Points.localEx Y p Θ (m.problem ⟨B, p.leg, 1, 0⟩)) / δ) (c := 3 * δ) (by positivity) fun p mem => ?_).trans
    (by grw [Weight.div_const, small]; field_simp; norm_num)
  have := r.isMean p; have v := (modulus_power (W := W) (p := p) o).toPosDiv
  have one B : GaussianFoundations.distAt (power W p θ) (Y.member ⟨B, p.leg, 1, 0⟩ m) (Y.val (Q p B)) ≤ 1 := (distAt_le_dist (h := v) ..).trans (Y.dist_le_one ..)
  grw [(μ p).le_add_prob (g := fun B => Points.localEx Y p Θ (m.problem ⟨B, p.leg, 1, 0⟩) / δ + 2 * δ) (c := 1)
    {B | ¬Congruent W (power W p Θ) (min δ (δ ^ 2 / Y.C)) (m.problem ⟨B, p.leg, 1, 0⟩) (Q p B)} _
    (fun B _ => le_add_of_nonneg_of_le (add_nonneg (div_nonneg (localEx_nonneg Y) d.le) (by positivity)) (one B))
    (.of_mem fun B => ⟨distAt_nonneg (h := v) .., one B⟩), k p mem, min_le_left]
  · simp only [Weight.map_add, Weight.div_const, Weight.const, Weight.IsMean.mass_eq]; linarith
  intro B n
  refine (distAt_smul_mono _ _ ((W.wide _).div_nonneg _) (mul_pos o (log_prime_pos p)) (by gcongr)).trans
    ((le_of_sq_le (distAt_le_localEx Y (o.trans_le l) ((not_not.1 n).mono (min_le_right ..))) d).trans_eq (by field_simp; ring))

variable [Sheaves L] [Places L]

omit σ H in
theorem measurable_gapAt_mk {X : Type} [MeasurableSpace X] {v : X → L.Place} {B B' : X → G} (a : Measurable v) (b : Measurable B) (c : Measurable B') (m θ p z z') :
    Measurable fun x => gapAt Y m θ p (v x) (B x, z) (B' x, z') := by
  have k z : Continuous fun B => Y.member (far p (B, z)) m :=
    have c : Continuous fun B => Y.val (.on (-p.cls) B (m.leg 0 * p.leg) (m.leg 1 * 1) z) := (Y.continuous (i := ⟨-p.cls⟩) z).comp (Continuous.prodMk_left (_, _))
    c.comp ((continuous_mul_const (dil p.leg⁻¹)).const_mul m.g)
  have (A A' : G → L.Sub Unit) (x : Continuous A) (y : Continuous A') (V : L.Div) : Measurable fun u => (testAt V (v u)).dist θ (A (B u)) (A' (B' u)) := by
    have := measurable_uncurry_of_continuous_of_measurable (u := fun (B : G × G) v => (testAt V v).dist θ (A B.1) (A' B.2)) (by fun_prop) (by fun_prop)
    simpa only [Function.comp_def, Function.uncurry_apply_pair] using this.comp ((b.prodMk c).prodMk a)
  exact this (fun B => Y.member (far p (B, z)) m) (fun B => Y.member (far p (B, z')) m) (k z) (k z') _

omit σ H in
theorem measurable_gapAt {X : Type} [MeasurableSpace X] {v : X → L.Place} {B B' : X → G} (a : Measurable v) (b : Measurable B) (c : Measurable B') (m θ p z z') :
    Measurable fun x => gapAt Y m θ p (v x) (ofFar p (B x) z) (ofFar p (B' x) z') := measurable_gapAt_mk a (b.mul_const _) (c.mul_const _) m θ p z z'

abbrev Far.ofBasis (F : Far W) (B : F.I → G) : F.Pt := fun i => fromLine (F.p i) (B i)

theorem RandomBasis.value_eq (r : RandomBasis μ) (z : RayPrime → G → G × Motives.Qbar) (a : ∀ p, Measurable fun B => (z p B).1) (c : ∀ p B, (z p 1).2 = (z p B).2)
    (k : ∀ (m : Member) Θ, ∀ h > 0, ∀ᶠ p in cofinite, (μ p).prob {B | ¬Congruent W (power W p Θ) h (m.problem ⟨B, p.leg, 1, 0⟩) (m.problem (far p (z p B)))} ≤ h) :
    ∀ᶠ F in typicalFar W, ∀ w, IsLimit F.𝒰 (fun i => μ (F.p i)) w → ∀ᶠ B in w.ae, F.value Y (F.ofBasis B) = F.value Y fun i => z (F.p i) (B i) := by
  have := r.isMean; have := r.isIntegral
  refine typical_value_eq Y μ (fun p _ B => fromLine p B) (fun p _ => z p) fun m θ o => ?_
  have j p : Measurable fun x : _ × _ => gapAt Y m θ p x.1 (fromLine p x.2) (z p x.2) := by
    have e B : z p B = ((z p B).1, (z p 1).2) := by rw [c p B]
    simpa only [← e, fromLine, ofFar] using measurable_gapAt_mk (Y := Y) (B' := fun x : L.Place × G => (z p x.2).1) measurable_fst
      ((measurable_snd.mul_const (exists_fromLine p 0).choose.1).mul_const (dil p.leg)) ((a p).comp measurable_snd) m θ p (exists_fromLine p 0).choose.2 (z p 1).2
  have b p v := (μ p).mem_Icc fun B => gapAt_mem Y (m := m) (θ := θ) (p := p) (v := v) (z := fromLine p B) (z' := z p B)
  refine typicalFar_tendsto (f := fun _ p v => μ p fun B => gapAt Y m θ p v (fromLine p B) (z p B))
    ⟨fun p v => (b p v).1, .of_mem fun _ => b .., fun p => Weight.IsIntegral.measurable _ (j p) (.of_mem fun _ => gapAt_mem Y)⟩ fun ε e => ?_
  filter_upwards [r.distAt σ H m o e (k m), eventually_dyadic (eventually_far_le m)] with P l big
  grw [dyadicMean_eq, ← l]
  refine (dyadicLaw_le_add le_rfl fun p mem => ?_).trans_eq (by rw [mul_zero, add_zero])
  rw [Weight.IsIntegral.integral (μ p) (f := fun v B => gapAt Y m θ p v (fromLine p B) (z p B)) (places W p) (j p) (.of_mem fun _ => gapAt_mem Y)]
  simp only [gapAt, member_fromLine Y (big p mem), (placeLaw_power W _ one_pos).integral_dist o, smul_power, mul_one, add_zero]; rfl

theorem Reaches.typical (h : Reaches μ J) : ∀ᶠ F in typicalFar W, ∀ w u, IsLimit F.𝒰 (fun i => μ (F.p i)) w → IsLimit F.𝒰 (fun i => roundLaw (F.p i) (J (F.p i))) u →
    ∀ Φ : _ → ℝ, Measurable (fun z => Φ (F.data Y z)) → Bdd Φ → (w fun B => Φ (F.data Y (F.ofBasis B))) = u fun B => Φ (F.data Y (F.ofBasis B)) := by
  have := h.random.isMean
  refine (h.random.value_eq σ H (fun p B => fromLine p (straighten p (J p) B)) (fun p => measurable_fromLine (f := straighten p (J p)) (measurable_lattice_coord
    (f := fun Λ γ => basis Λ * upper ((slopeOf (γ : _ ⧸ keeps (p.asIdeal ^ J p))).1 : Adele)) (by fun_prop))) (fun _ _ => fromLine_snd ..) fun m Θ δ d => ?_).mono fun F k w u l l' Φ m b => ?_
  · filter_upwards [h.congruent W m Θ d, h.rare.eventually_le_const d, eventually_far_le m] with p c l big
    exact (Weight.prob_mono _ fun B => mt fun s => (c B s.1).symm.congr .refl (near_fromLine big ..)).trans l
  refine (w.congr_ae ?_ (b.comp _) (b.comp _)).trans <| (l.map fun i => roundBasis (F.p i) (J (F.p i))).apply_eq l'
    (fun ε e => F.tendsto_cofinite.eventually (h.round e)) (f := fun B => Φ (F.data Y (F.ofBasis B))) (m.comp (Loeb.measurable_map F.𝒰 fun i B => fromLine (F.p i) B)) (b.comp _)
  filter_upwards [k w l, (l.ae_iff (p := fun i B => HasSlope (coord B : _ ⧸ keeps ((F.p i).asIdeal ^ J (F.p i))) ∧ altitude B ≤ dyadicBase (F.p i))).2
    (h.rare.comp F.tendsto_cofinite)] with B e s
  refine congrArg Φ (Eq.trans (b := F.data Y (F.ofBasis fun i => straighten (F.p i) (J (F.p i)) (B i))) (Prod.ext (F.plane_congr ?_) e) (F.data_eq_of_tendsto Y ?_ fun _ => rfl))
  · filter_upwards [s, (h.tendsto.comp F.tendsto_cofinite).eventually_ne_atTop 0] with i s n
    obtain ⟨γ, k, e⟩ := s.1.exists_eq
    simpa [e] using (mul_dil_eq_iff (F.p i) (straighten (F.p i) (J (F.p i)) (B i)) γ 1).2 <| keeps_eq_iff.2 <| by
      simpa using Ideal.pow_le_self n (mem_keeps.1 k)
  refine nhds_one_basis.tendsto_right_iff.2 fun ε e => ?_
  filter_upwards [s, (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_dyadicBase.comp F.tendsto)).eventually_le_const e] with i s l
  simpa [fromLine, ofFar, roundBasis, straighten, mul_assoc] using ((net_spec _ _).resolve_right fun n => n.2.not_ge s.2).le.trans l

end RankTwoForms.Points

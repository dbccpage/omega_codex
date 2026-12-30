import Gln.GaussianModel.RankTwo.Points.RandomPoints.MirrorSymmetry.Members
import Gln.GaussianModel.RankTwo.Points.RandomPoints.MirrorSymmetry.StandardPoints
import Gln.GaussianModel.RankTwo.Points.RandomPoints.MirrorSymmetry.DirectSumReaders
import Gln.GaussianModel.RankTwo.Points.RandomPoints.MirrorSymmetry.SequencesInLargeSets

noncomputable section
namespace RankTwoForms.Points.Mirror
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Planes Square Lin.Sub Filter Topology MeasureTheory ValuedField Real

def height (k : ℤ) : ℝ := 26 + 5 * k ^ 2

theorem blurred_std (b : Bool) : Blurred atTop height std (if b then fricke else 1) := fun ε _ => by
  have := Adele.one_le_cellSize; have := angleSize_pos
  obtain ⟨C, h⟩ := exists_markRegion_le (A := dilConst * (3 * Adele.cellSize)) (by nlinarith [one_le_dilConst])
  refine ⟨C + 1, by positivity, ((tendsto_intCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (log (26 * angleSize))).mono fun k large => ?_⟩
  have r := one_le_exp (sq_nonneg (k : ℝ))
  have w : 1 ≤ 3 * exp (k ^ 2) ^ 3 := by grw [← r]; simp
  refine ⟨_, _, fun s => mul_le_mul_right (Measure.restrict_le_self s) _, (h _ _ r _ w).trans (by simp [ENNReal.ofReal_add]), le_of_eq_of_le (mem_ae_iff.1 ?_) zero_le⟩
  filter_upwards [size_standard r, ProbabilityTheory.ae_cond_mem measurableSet_box] with g s m
  replace m := box_subset_markRegion r w ((norm_centre (exp_nonneg _)).le) m
  refine ⟨(log_le_log (size_pos _) s).trans ?_, fun σ l => ?_⟩
  · rw [log_mul (by positivity) (by simp), log_pow, log_exp, height]; push_cast; nlinarith [sq_nonneg (k - 1 : ℝ)]
  cases b
  · simpa using mul_dil_mem m l
  convert mul_dil_mem m (r := σ⁻¹) (by simpa) using 2
  rw [ite_eq_left rfl, mul_inv_eq_iff_eq_mul, dil_mul_fricke, dil_inv, inv_inv]

theorem beyond_std : Beyond atTop (height · ^ 2) fun k : ℤ => k / 2 := by
  have t := tendsto_intCast_atTop_atTop (R := ℝ)
  refine ⟨tendsto_atTop_mono (fun k => by unfold height; nlinarith [sq_nonneg (k - 1 : ℝ), sq_nonneg (k ^ 2 : ℝ)]) t, fun N => ?_⟩
  filter_upwards [t.eventually_ge_atTop 6, t.eventually (isLittleO_pow_exp_pos_mul_atTop (3 * (2 * N)) one_half_pos).eventuallyLE] with k big l
  grw [← pow_mul, height, show (26 + 5 * k ^ 2 : ℝ) ≤ k ^ 3 by nlinarith, ← pow_mul, le_norm_self (_ ^ _)]
  exact l.trans (by simp [inv_mul_eq_div])

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} (Y : Coordinate W) {Θ : Integers.Theta L} {α ι κ μ : Type} [Finite α] [Finite ι] [Finite κ] [Finite μ]
  {n : ℕ} (b : Bool) (s : Leg) {θ u : ℝ} (p : α → Equiv.Perm Site) {N : Type} (x : α → N × Member)

variable (Θ) in
def turned (A : Posn → L.Sub ι) (t : Posn) : L.Sub ι := Θ.tr (posn s.log + if b then t else 0) (A (if b then -t else t))

def blockFn (z : N → Anchor) (t : Posn) : L.Sub (Σ _ : α, Unit) := .sigma fun a => perm (p a) (Y.fn (z (x a).1) (x a).2 t)

variable [Sheaves L] [Places L] {Q : Square Θ}

theorem turned_eq {A : Posn → L.Sub ι} (a : Q.IsFn₂ A) : turned Θ b s A = if b then mirror Θ (scale Θ (posn s.log) (posn s.log) A) else scale Θ (posn s.log) (posn s.log) A := by
  funext t; cases b <;> simp [-posn_apply, turned, mirror, scale, Θ.tr_tr _ _ (a.mem _)]

theorem turned_prod {A : Posn → L.Sub ι} {B : Posn → L.Sub κ} (a : Q.IsFn₂ A) (c : Q.IsFn₂ B) :
    (turned Θ b s fun t => (A t).prod (B t)) = fun t => (turned Θ b s A t).prod (turned Θ b s B t) := funext fun _ => (Θ.tr _).map_prod (a.mem _) (c.mem _)

theorem on_turned {A : Posn → L.Sub ι} {T} (a : Q.IsFn₂ A) (o : ∀ t, On T (A t)) (t) : On T (turned Θ b s A t) := (Θ.tr _).on (a.mem _) (o _)

variable (Θ) in
def atFar (F : Far W) (A : F.I → Posn → L.Sub ι) : F.K.Sub ι := F.limit.lim fun i => turned Θ b s (A i) (F.p i).frob

variable [Q.Crossings]

section
variable [Q.Reciprocity]

theorem isFn_turned {A : Posn → L.Sub ι} (a : Q.IsFn₂ A) : Q.IsFn₂ (turned Θ b s A) := by
  rw [turned_eq b s a]; split; exacts [Reciprocity.isFn_mirror (Reciprocity.isFn_scale (posn s.log) (posn s.log) a), Reciprocity.isFn_scale (posn s.log) (posn s.log) a]

theorem taylor_turned {A B : Posn → L.Sub ι} (a : Q.IsFn₂ A) (c : Q.IsFn₂ B) (o : 0 < θ) : Q.taylor (s * θ) 0 (turned Θ b s A) (turned Θ b s B) = Q.taylor θ 0 A B := by
  have x := Reciprocity.taylor_scale (posn s.log) (posn s.log) 0 a c o
  have y := Reciprocity.taylor_mirror 0 (Reciprocity.isFn_scale (posn s.log) (posn s.log) a) (Reciprocity.isFn_scale (posn s.log) (posn s.log) c) (mul_pos s.pos o)
  rw [turned_eq b s a, turned_eq b s c]; split
  exacts [.trans (by simpa [-posn_apply] using! y) (x.trans (by simp [-posn_apply])), x.trans (by simp [-posn_apply])]

def reader [Q.Taylor] {F : Far W} (h : F.HasUnit Q u) : Reader F.K Q (u * s) :=
  have lim {ι : Type} [Finite ι] {A : Posn → L.Sub ι} (a : Q.IsFn₂ A) : HasLim fun i => turned Θ b s A (F.p i).frob :=
    let ⟨_, c, o⟩ := (isFn_turned b s a).sites; .of_on c fun _ => o _
  { value A := atFar Θ b s F fun _ => A
    pos := mul_pos h.pos s.pos
    on a o := have := lim a; F.limit.point.on (on_ultralimit (.of_forall fun _ => on_turned b s a o _))
    rk_eq a := by
      have := lim a
      have t := (Posn.tendsto_atTop (f := fun i => (F.p i).frob)).2 (tendsto_log_atTop.comp F.tendsto_real)
      refine F.limit.rk_lim_eq ((a.tendsto_rk.comp ?_).congr fun _ => ((Θ.tr _).rk_eq (a.mem _)).symm)
      cases b; exacts [t.mono_right Posn.atTop_le_cocompact, (Posn.tendsto_neg_atTop.comp t).mono_right Posn.atBot_le_cocompact]
    block {A B} m n a c := by
      have := lim a; have := lim c
      have e t : turned Θ b s (fun t => scalarBlock (Fin m) (Fin n) (A t) (B t)) t = scalarBlock (Fin m) (Fin n) (turned Θ b s A t) (turned Θ b s B t) := by
        have z := IsFn₂.const (Q := Q) (ι := Fin n) (Class.bot _)
        unfold scalarBlock
        rw [turned_prod b s (a.pow.prod z) (c.pow.prod c.pow), turned_prod b s a.pow z, turned_prod b s c.pow c.pow]
        simp [turned, (Θ.tr _).map_pow (a.mem _), (Θ.tr _).map_pow (c.mem _)]
      simp only [atFar, e]; simp [scalarBlock]
    excMod_eq {_ _ θ} a c o := by
      have := h.pos
      rw [atFar, atFar, h.excMod_eq (ξ := 0) (Legs.isGaloisExt_self _) (isFn_turned b s a).toIsFn (isFn_turned b s c).toIsFn (by simp) o,
        ← taylor_turned b s a c (by positivity)]
      congr 1; field_simp }

end

variable [Q.Pointwise]

abbrev standardProductMeasure (n : ℕ) (k : ℤ) : Measure (Fin n → G) := .pi fun _ => std k

variable (Q) in
structure Stable (A : (Fin n → G) → Posn → L.Sub ι) : Prop where
  isFn (z) : Q.IsFn₂ (A z)
  sites : ∃ T : Set Site, T.Countable ∧ ∀ z t, On T (A z t)
  admissible (b : Bool) (s : Leg) : Admissible Q atTop (height · ^ 2) (· / 2) (standardProductMeasure n) fun z => turned Θ b s (A z)

variable {A : (Fin n → G) → Posn → L.Sub ι} {B : (Fin n → G) → Posn → L.Sub κ}

theorem Stable.hasLim (a : Stable Q A) {I : Type} (z : I → Fin n → G) (t : I → Posn) : HasLim fun i => turned Θ b s (A (z i)) (t i) :=
  let ⟨_, c, o⟩ := a.sites; .of_on c fun _ => on_turned b s (a.isFn _) (o _) _

theorem Stable.atFar_prod (a : Stable Q A) (c : Stable Q B) (F : Far W) (z : F.I → _) :
    (atFar Θ b s F fun i t => (A (z i) t).prod (B (z i) t)) = (atFar Θ b s F fun i => A (z i)).prod (atFar Θ b s F fun i => B (z i)) := by
  have := a.hasLim b s z; have := c.hasLim b s z
  simp [atFar, turned_prod b s (a.isFn _) (c.isFn _)]

variable [Q.Taylor]

theorem Stable.prod (a : Stable Q A) (c : Stable Q B) : Stable Q fun z t => (A z t).prod (B z t) :=
  let ⟨T, t, o⟩ := a.sites; let ⟨U, u, v⟩ := c.sites
  ⟨fun z => (a.isFn z).prod (c.isFn z), ⟨T ∪ U, t.union u, fun z t => Class.prod _ (On.mono (o z t) (by simp)) (On.mono (v z t) (by simp))⟩,
    fun b s => by simpa only [turned_prod b s (a.isFn _) (c.isFn _)] using (a.admissible b s).prod beyond_std (c.admissible b s)⟩

theorem Stable.fixed [Q.Rationals] [Q.Reciprocity] {B : Posn → L.Sub ι} (a : Q.IsFn₂ B) : Stable Q fun _ : Fin n → G => B :=
  ⟨fun _ => a, a.sites.imp fun _ h => ⟨h.1, fun _ => h.2⟩, fun b s => .fixed beyond_std (isFn_turned b s a)⟩

section
variable (Q) [M : Q.HasMembers Y]
include M

omit [Q.Taylor] [Q.Pointwise] in
theorem turned_blockFn (z) : turned Θ b s (blockFn Y p x z) = fun t => .sigma fun a => perm (p a) (turned Θ b s (Y.fn (z (x a).1) (x a).2) t) := funext fun _ =>
  (Θ.tr _).toPPoint.map_blockOf (A := fun y : N × Member => Y.fn (z y.1) y.2 _) (fun _ => (M.isFn ..).mem _) p x

omit [Q.Taylor] [Q.Pointwise] in
theorem isFn_blockFn (z) : Q.IsFn₂ (blockFn Y p x z) := by have := M.isFn; unfold blockFn; is_fn

theorem stable_blockFn (x : α → Fin n × Member) : Stable Q fun z => blockFn Y p x (z ·) where
  isFn _ := isFn_blockFn Y p x Q _
  sites := ⟨⋃ a, p a '' Y.sites, Set.countable_iUnion fun _ => Y.countable.image _, fun _ _ => Class.sigma _ fun a => On.mono (On.image (Y.on _) (p a)) (Set.subset_iUnion (p · '' _) a)⟩
  admissible b s := by
    simp only [turned_blockFn Y b s p x Q]
    refine .sigma beyond_std fun a => .copy ?_ _
    convert ((blurred_std b).admissible Y (if b then ((x a).2 * .ofLegs s s).mirror else (x a).2 * .ofLegs s s) Q beyond_std).comp
      (continuous_apply (x a).1) fun k => measurePreserving_eval (fun _ => std k) (x a).1 using 2
    cases b <;> simp [-posn_apply, turned_eq _ s (M.isFn ..), HasMembers.scale_fn Y _ _ Q, HasMembers.mirror_fn Y _ _ Q, Anchor.mirror]

end

variable (W Q n) in
structure Case where
  F : Far W
  u : ℝ
  unit : F.HasUnit Q u
  z : F.I → Fin n → G

variable (W Q n) in
def usual : Filter (Case W n Q) := by
  refine .ofCountableInter {S | ∀ᶠ F in mostFar W, ∀ u h k, IsLevel F k → ∀ᶠ z in typical F.𝒰 fun i => standardProductMeasure n (k i), ⟨F, u, h, z⟩ ∈ S} (fun _ c h => ?_) fun _ _ h m => ?_
  · filter_upwards [(eventually_countable_ball c).2 fun _ m => (h m).out] with _ h u v k l using (eventually_countable_ball c).2 fun S m => h S m u v k l
  filter_upwards [h.out] with _ h u v k l using (h u v k l).mono fun _ => @m _

instance : CountableInterFilter (usual W n Q) := countableInter_ofCountableInter ..

variable [Q.Reciprocity] (same : ∀ p, Θ.primes.div p = W.primes.div p)
include same

theorem Stable.test_eq (a : Stable Q A) (M : Mat ι κ) (o : 0 < θ) : ∀ᶠ c in usual W n Q,
    test (c.u * s * θ) M (atFar Θ b s c.F fun i => A (c.z i)) = ultrafilterLimitMean c.F.𝒰 fun i => Q.taylor θ 0 (A (c.z i)) fun _ => ker M := by
  have primes : Θ.primes = W.primes := by
    have (D E : PrimeDivisors L RayPrime) (h : D.div = E.div) : D = E := by cases D; cases E; congr
    exact this _ _ (funext same)
  have N : Neutral (ker M : L.Sub ι) := Class.comap _ (Class.bot _)
  have e z := taylor_turned b s (a.isFn z) (.const (Θ.neutral_mem N)) o
  rw [show (turned Θ b s fun _ => ker M) = fun _ => ker M from funext fun _ => Θ.tr_neutral _ N] at e
  have h (j : ℤ) (m : ℕ) := mostFar_of_most (W := W) <| most_of_levels (P := fun k x => standardProductMeasure n (k + j)
      {z | 1 / (m + 1) < |Q.reductionRankModulo x (s * θ) (turned Θ b s (A z) x.1.frob) (ker M) - Q.taylor θ 0 (A z) fun _ => ker M|} ≤ .ofReal (1 / (m + 1))) fun δ d => by
    filter_upwards [(tendsto_atTop_add_const_right _ j tendsto_id).eventually ((a.admissible b s).agree beyond_std M (mul_pos s.pos o) (Nat.one_div_pos_of_nat (n := m)) d),
      eventually_ge_atTop j] with k h l
    simpa only [not_le, e, primes, id] using h k (by rify at l; simp; linarith)
  refine (eventually_countable_forall.2 fun j => eventually_countable_forall.2 (h j)).mono fun F h u unit k ⟨j, l⟩ => ?_
  suffices ∀ᶠ z in typical F.𝒰 fun i => standardProductMeasure n (k i), Tendsto (fun i => Q.reductionRankModulo (F.p i, F.v i) (s * θ) (turned Θ b s (A (z i)) (F.p i).frob) (ker M) -
      Q.taylor θ 0 (A (z i)) fun _ => ker M) F.𝒰 (𝓝 0) from this.mono fun z t => by
    have := a.hasLim b s z
    exact (ultrafilterLimitMean_eq (by simpa [mul_assoc] using! (unit.tendsto_test (fun i => turned Θ b s (A (z i)) (F.p i).frob) M (mul_pos s.pos o)).sub t)).symm
  refine (typical_tendsto_nhds_iff (f := fun i z => Q.reductionRankModulo (F.p i, F.v i) (s * θ) (turned Θ b s (A z) (F.p i).frob) (ker M) - Q.taylor θ 0 (A z) fun _ => ker M)).2 fun ε e => ?_
  obtain ⟨m, lt⟩ := exists_nat_one_div_lt e
  filter_upwards [l, h j m] with i l h
  exact ENNReal.toReal_le_of_le_ofReal e.le (l ▸ (measure_mono fun z h => lt.trans (by simpa using h)).trans (h.trans (by gcongr)))

variable [Q.Rationals] [HasCopies L] [Q.Kernels] [Q.Margins]

theorem Stable.universal (a : Stable Q A) (g : Mat ι κ) (h : Mat ι μ) : ∃ Ψ : ∀ {I : Type}, Ultrafilter I → (I → Fin n → G) → ∀ (ν : Type) [Finite ν], Mat μ ν → ℝ → ℝ,
    ∀ b (s : Leg), ∀ᶠ c in usual W n Q, ∀ (ν : Type) [Finite ν] M, ∀ θ > 0,
      test (c.u * s * θ) M (((atFar Θ b s c.F fun i => A (c.z i)) ⊓ ker g).map h) = Ψ c.F.𝒰 c.z ν M θ := by
  obtain ⟨T, t, on⟩ := a.sites
  obtain ⟨𝓑, count, all⟩ := exists_universal Q t g h
  choose Ψ all using all
  refine ⟨fun 𝒰 z => Ψ fun B _ M q => ultrafilterLimitMean 𝒰 fun i => Q.taylor q 0 (fun t => ((A (z i) t).prod (B.1.toFun t)).prod (B.2.toFun t)) fun _ => ker M, fun b s => ?_⟩
  have f (B : Fixed Q) := Stable.fixed (n := n) B.isFn
  filter_upwards [(eventually_countable_ball count).2 fun B _ => eventually_countable_forall.2 fun k => eventually_countable_forall.2 fun M : Mat _ (Fin k) =>
    eventually_countable_forall.2 fun q : ℚ => eventually_all.2 (((a.prod (f B.1)).prod (f B.2)).test_eq b s same (θ := q) M)] with c k
  have := a.hasLim b s c.z
  refine all _ (reader b s c.unit) (c.F.limit.point.on (on_ultralimit (.of_forall fun _ => on_turned b s (a.isFn _) (on _) _))) fun B m _ M q o => ?_
  rw [← k B m _ M q o, (a.prod (f B.1)).atFar_prod b s (f B.2), a.atFar_prod b s (f B.1)]; rfl

end RankTwoForms.Points.Mirror

import Gln.GaussianModel.RankTwo.Arithmetic.Assembly.BaseFields
import Gln.GaussianModel.RankTwo.Algebraicity.Statement
import Gln.GaussianModel.RankTwo.SignComparison.Defs
import Gln.GaussianModel.RankTwo.SignComparison.AlgebraicClasses.NearSeries

noncomputable section
namespace RankTwoForms.Same.Fixed
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Descent Surf Arithmetic ArithmeticSynthesis Filter Topology Set MeasureTheory
open Points (Canonical typicalFar)
open scoped RealInnerProductSpace

variable {L Ω : Lin} [World L] [Sheaves L] [Places L] [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {τ : Scale} {W : AllFields τ L}
  {Y : Planes.Coordinate W} {R : S.Realises Y} {Θ : Integers.Theta L} {Q : Square Θ} [Q.Crossings] {φ : Lattices.Lat → ℝ} {b : RayPrime → ℝ} {t d : ℕ → ℝ}

def beyond (t : ℝ) : Set LogLeg := Icc (t + 1) (t + 2) ×ˢ Metric.closedBall 0 8⁻¹

theorem _root_.RankTwoForms.Same.Frequent.beyond {T} (h : Frequent Θ T) :
    ∃ c > 0, ∀ᶠ t in atTop, ∀ σ ∈ beyond t, c ≤ window Θ.primes 1 t {x ∈ T | σ - x.1.leg.log ∈ box} := by
  obtain ⟨c, p, h⟩ := h
  refine ⟨.ofReal (c * 8⁻¹ ^ (datum.d + 1)), by positivity, (h 8⁻¹ (by norm_num) 0 (by simp)).mono fun t h σ m => h.trans <|
    .trans (Sampling.windowOn_mono Θ (S' := {x ∈ T | σ - x.1.leg.log ∈ box}) fun x k i => ⟨k, ?_⟩) <|
    (Sampling.windowOn_le Θ Sampling.primesAt_subset _).trans (window_le_one (by norm_num) _)⟩
  obtain ⟨_, _⟩ := (Sampling.mem_primesAt.1 i).1
  exact mem_box.2 ⟨by constructor <;> dsimp at * <;> linarith [m.1.1, m.1.2],
    (norm_sub_le_of_le (mem_closedBall_zero_iff.1 m.2) (r₂ := 8⁻¹) (by simpa using (norm_snd_le _).trans (Sampling.norm_le_of_mem i))).trans (by norm_num)⟩

theorem exists_good_legs (B : ℕ → ℕ → Set (LogLeg × PrimePlace L)) (small : ∀ δ > 0, ∃ a, ∀ᶠ n in atTop, legs Θ 1 (t n) (B a n) ≤ δ) :
    ∃ σ : ℕ → LogLeg, (∀ n, σ n ∈ beyond (t n)) ∧
      ∀ δ > 0, ∃ a, ∀ᶠ n in atTop, window Θ.primes 1 (t n) {x | (σ n, x) ∈ B a n ∧ σ n - x.1.leg.log ∈ box} ≤ δ := by
  obtain ⟨η, p, sum⟩ := ENNReal.exists_pos_sum_of_countable' (Metric.measure_closedBall_pos volume (0 : LegTurn) (r := 8⁻¹) (by norm_num)).ne' ℕ
  have q (j : ℕ) : (j + 1 : ENNReal)⁻¹ ≠ 0 := by simp
  choose a small using fun j => small _ (ENNReal.mul_pos (q j) (p j).ne')
  have (n : ℕ) : ∃ σ ∈ beyond (t n), ∀ j, legs Θ 1 (t n) (B (a j) n) ≤ (j + 1 : ENNReal)⁻¹ * η j →
      window Θ.primes 1 (t n) {x | (σ, x) ∈ B (a j) n ∧ σ - x.1.leg.log ∈ box} < (j + 1 : ENNReal)⁻¹ := by
    contrapose! sum
    refine le_trans (by norm_num [beyond, Measure.volume_eq_prod]) ((measure_mono (μ := volume) (s := beyond (t n)) (t := ⋃ j, {σ | _}) fun σ m => mem_iUnion.2 (sum σ m)).trans
      ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun j => ?_)))
    by_cases h : legs Θ 1 (t n) (B (a j) n) ≤ (j + 1 : ENNReal)⁻¹ * η j <;> simp only [h, true_and]
    exacts [(ENNReal.mul_le_mul_iff_right (q j) (by simp)).1 ((mul_le_legs _).trans h), by simp]
  choose σ m h using this
  refine ⟨σ, m, fun δ e => ?_⟩
  obtain ⟨j, l⟩ := ENNReal.exists_inv_nat_lt e.ne'
  exact ⟨a j, (small j).mono fun n k => (h n j k).le.trans (le_trans (by simp) l.le)⟩

variable [Large L] [Q.Taylor] [Q.Rationals] [Q.HasMembers Y] (G : Series R Q φ t d) (Λ : Arithmetic.Legs)

structure Series.Start where
  I : Type
  𝒱 : Ultrafilter I
  n : I → ℕ
  tendsto : Tendsto n 𝒱 Λ.𝒰
  ξ : I → LogLeg
  ξ₀ : LogLeg
  placed : ∀ᶠ i in 𝒱, ξ i ∈ box
  position : Tendsto ξ 𝒱 (𝓝 ξ₀)
  N : Coeff S
  ρ : Point (ratField R Q Λ).k N.k
  onto : Onto ρ
  ν : (baseField R Q Λ).Hom N
  comm {ι : Type} [Finite ι] (X : (baseField R Q Λ).k.Sub ι) : ρ (SubField.inclusion inf_le_left X) = ν.emb X
  testOfRepresents {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {A X} : Λ.Represents Q A (SubField.incl _ X) →
    Tendsto (fun p : ℝ × I => Q.taylor (p.1 * d (n p.2)) (posn (ξ p.2)) (A (n p.2)) fun _ => .ker f) ((𝓝[>] 0).curry 𝒱) (𝓝 (rk ((ρ X).map f)))
  y : G.α → (ratField R Q Λ).k.Sub Unit
  represents (j) : Λ.Represents Q (G.y j) (SubField.incl _ (y j))

variable {G Λ}

def Series.Start.η (T : G.Start Λ) : T.N.surf.Prim := (G.out T.ξ₀ T.N fun j => T.ρ (T.y j)).choose

def Series.Start.Pairs (T : G.Start Λ) (D : (farField R Q Λ).surf.Prim) (l : ℝ) : Prop :=
  ∃ (A : Coeff S) (near : T.N.Hom A) (far : (farField R Q Λ).Hom A), near.comp T.ν = far.comp (ofBase R Q Λ _) ∧
    Dense {X | Algebraicity₂.Averaged (Λ.toFar Q Θ.field) far.emb (near.emb X)} ∧ (∃ (B : Shallow S) (x : T.N.Spec B.coeff), |B.ξ| ≤ 2 ∧ Descent.IsNear x φ T.η) ∧
    ⟪far.prim D, near.prim T.η⟫ = l

theorem algebraic [Algebraicity₂.TheoremB] (diagonals : HasDiagonals S) (mass : S.HasMass) (hard : HardSubspace₂.HardSubspaces (constants L)) (type : IsType φ)
    (sq : ∫ Λ, φ Λ ^ 2 = 1) {D} (one : ‖D‖ ≤ 1) (h : ∀ ε > 0, ∃ (T : G.Start Λ) (l : _), T.Pairs D l ∧ 1 - ε ≤ l) :
    Algebraicity₂.Algebraic (ofBase R Q Λ inf_le_right).ground D := by
  obtain ⟨a, nef, l⟩ := ((Descent.IsNear.nef (S := S) 2 type).and (eventually_gt_atTop 1)).exists
  replace h ε (p : 0 < ε) : ∃ (N A : Coeff S) (ν : Coeff.Hom _ N) (near : N.Hom A) (far : (farField R Q Λ).Hom A) (η : _), near.comp ν = far.comp (ofBase R Q Λ _) ∧
      Dense {X | Algebraicity₂.Averaged (Λ.toFar Q Θ.field) far.emb (near.emb X)} ∧ (Nef (fun _ => a, η) ∧ Nef (fun _ => a, -η)) ∧ dist (far.prim D) (near.prim η) ≤ ε := by
    obtain ⟨T, _, ⟨A, near, far, c, dense, ⟨B, x, two, n⟩, rfl⟩, d⟩ := h (ε ^ 2 / 2) (by positivity)
    exact ⟨_, A, _, near, far, T.η, c, dense, nef _ B x _ two n,
      dist_le_of_inner (by simpa) (by simpa using (sq_le_one_iff₀ (norm_nonneg _)).1 (n.norm_le.trans_eq sq)) p.le d⟩
  refine Algebraicity₂.TheoremB.out (a := fun _ => a) (K := (baseField R Q Λ).ground) ⟨Ω, S, mass, _, S.surf.isChange _⟩
    (hard.map (((udiag Λ.𝒰 L).comp (constants L).incl).codRestrict _ fun _ _ X => Legs.constants_le_base le_rfl (SubField.subfieldUltrapower_udiag_iff.2 (SubField.incl_mem _ X))) fun _ _ _ => trivial)
    ((classes diagonals).nef_of_near (one.trans_lt l) fun ε p => ?_) ((classes diagonals).nef_of_near ((norm_neg D).trans_lt (one.trans_lt l)) fun ε p => ?_) fun ε p => ?_
  all_goals obtain ⟨N, A, ν, near, far, η, c, dense, n, d⟩ := h ε p
  · exact ⟨A, far, near.prim η, near.ground.change.nef n.1, by rwa [← dist_eq_norm]⟩
  · exact ⟨A, far, near.prim (-η), near.ground.change.nef n.2, by rwa [← dist_eq_norm, map_neg, map_neg, dist_neg_neg]⟩
  exact ⟨⟨N.ground, A.ground, ν.ground, near.ground, far.ground, (congrArg Coeff.Hom.ground c :)⟩, _, dense, n.1,
    max_le ((dist_self _).trans_le p.le) ((dist_comm ..).trans_le d)⟩

variable (G) [Legs.Residues Q] (same : ∀ p, Θ.primes.div p = W.primes.div p) {diagonals : HasDiagonals S}
  (side : FarSide R (Canonical R) Q (classes diagonals) φ b t d)
include same

theorem Series.exists_far (le : ↑Λ.𝒰 ≤ (atTop : Filter ℕ)) (depth : Λ.D = d) (fits : ∀ n, Λ.σ n ∈ beyond (t n)) :
    ∃ D, ‖D‖ ≤ 1 ∧ ∀ {k c 𝒱 l}, Λ.HasMeasureBoundedBelow (fun n => window Θ.primes 1 (t n)) 𝒱 → Tendsto (fun y : ℕ × PrimePlace L => b y.2.1) 𝒱 (𝓝 l) →
      (∀ᶠ y : ℕ × PrimePlace L in 𝒱, Sound Q c y.2 ∧ Λ.σ y.1 - y.2.1.leg.log ∈ box ∧ (Λ.σ y.1, y.2) ∉ side.bad k y.1) →
      (∀ h V, Points.Legs.farOf 𝒱 Prod.snd h V ∈ {F ∈ G.s | ∃ f, F.IsGood R f}) → ∃ T : G.Start Λ, T.Pairs D (-(l / 2)) := by
  let F : FarField R Θ fun n => √(d n) := ⟨farField R Q Λ, ℕ, Λ.𝒰, id, Λ.σ, le, ⟨_, .of_forall fun n => mem_closedBall_zero_iff.1 (fits n).2⟩,
    Legs.generic Λ.tendsto_legs, SubField.incl _, incl_f R Q Λ _, fun Z _ b h =>
    SubField.exists_incl _ (Legs.IsFar.mem ⟨fun n => (b n).2, fun ε p => by
      filter_upwards [h ε p, Λ.tendsto.eventually_ge_atTop 1] with n h l
      grw [h, ← depth, id, Real.sqrt_le_self_iff.2 (.inr l)]⟩)⟩
  have (j : G.α) : ∃ y : (ratField R Q Λ).k.Sub Unit, Λ.Represents Q (G.y j) (SubField.incl _ y) := by
    have l n : t n ≤ (Λ.σ n).1 := by linarith [(fits n).1.1]
    have r : Q.Rational Θ.field Λ.𝒰 (fun n => (Λ.σ n).1) (G.y j) := ⟨tendsto_remote.1 Λ.tendsto_legs, le (G.rational j).isFn, fun ε p =>
      le (((G.rational j).near ε p).mono fun n ⟨B, s, d⟩ => ⟨B, s.mono le_rfl (by grw [l]), fun σ k => d σ ((l n).trans k)⟩)⟩
    exact (SubField.exists_incl _ (Legs.rational_ultralimit r)).imp fun _ e => ⟨r, inferInstance, e⟩
  choose y rep using this
  obtain ⟨D, one, far⟩ := side.out F
  refine ⟨-D, by rwa [norm_neg], fun {k c 𝒱 l} heavy value good typ => ?_⟩
  simp only [eventually_and] at good
  obtain ⟨sound, placed, good⟩ := good
  obtain ⟨E⟩ := Legs.Residues.out (Q := Q) Λ le_rfl heavy (placed.mono fun _ => And.left)
  obtain ⟨ξ, mem, (position : Tendsto _ _ _)⟩ := isCompact_box.ultrafilter_le_nhds' (𝒱.map fun y : ℕ × PrimePlace L => Λ.σ y.1 - y.2.1.leg.log) placed
  have t := heavy.tendsto
  obtain ⟨p, ⟨V⟩⟩ := exists_path same (x := Prod.snd) (Λ.tendsto_legs.comp t) position sound
  have B := Points.chosen ⟨Points.Legs.farOf 𝒱 Prod.snd p V, (Λ.σ ·.1), ξ, position, cls_of_mem_box mem⟩ (typ p V).2.choose_spec
  obtain ⟨A, e, red⟩ := exists_residue same B (d := d ∘ Prod.fst) sound (depth ▸ Λ.tendsto.comp t) (x := E.point) (depth ▸ E.isReduction)
  replace red {ι : Type} [Finite ι] (X : (FieldUltrapower Λ.𝒰 L).Sub ι) : e (A.red (FieldUltraproduct.reindex (fun _ => L) t X)) = E.red X := by
    obtain ⟨X, _, rfl⟩ := exists_ultralimit_eq X
    rw [red, E.reduction_ultralimit, FieldUltraproduct.reindex_ultralimit]
  let u : A.Hom (push (farField R Q Λ) E.far) := ⟨e, SitedFieldEmbedding.ext fun _ _ X => by rw [SitedFieldEmbedding.comp_apply, ← red_f A F t rfl]; exact (red _).trans (E.far_eq _).symm⟩
  obtain ⟨N, _, _, _, ρ, j, onto, eq⟩ := exists_image E.red (Λ.rational Q Θ.field).incl (k := Λ.base Q Θ.field) (Legs.rich_baseField le_rfl) (by simp [Legs.base])
    (fun _ _ X _ => auxiliaryOperator_mono (Legs.constants_le_base le_rfl) (ultrapower_constants_condition X)) (.ofLin (E.far.comp (Λ.toFar Q _))) fun X m => by simp [E.far_toFar, m]
  have comm {ι : Type} [Finite ι] (X : (baseField R Q Λ).k.Sub ι) : j (ρ (SubField.inclusion inf_le_left X)) = E.far (Λ.toFar Q _ X) := by
    rw [eq, E.far_toFar]; exact congrArg (E.red ·) (SubField.incl_inclusion ..)
  obtain ⟨ν, h⟩ := j.exists_lift (E.far.comp (Λ.toFar Q Θ.field)) fun _ _ X => ⟨_, trivial, comm X⟩
  let near : (push (baseField R Q Λ) ν).Hom (push (farField R Q Λ) E.far) :=
    ⟨j, SitedFieldEmbedding.ext fun _ _ X => (h _).trans (congrArg (E.far ·) (emb_f (ofBase R Q Λ inf_le_right) X))⟩
  obtain ⟨f, ef⟩ := exists_lift u (toPush (farField R Q Λ) E.far) fun _ _ X => ⟨_, trivial, (red _).trans (E.far_eq X).symm⟩
  obtain ⟨g, eg⟩ := exists_lift u near fun ι _ X => (onto ι).induction_on X ((e.range.preimage j).closed ι) fun X => ⟨_, trivial, (red _).trans (eq X).symm⟩
  have is := (G.out ξ (push (baseField R Q Λ) ν) fun j => ρ (y j)).choose_spec (B := B) (n := Prod.fst) A g (fun y => posn (Λ.σ y.1)) (typ p V).1 rfl (t.mono_right le)
    (heavy.eventually (ENNReal.tendsto_nhds_zero.2 fun δ p => le ((G.usual δ p).mono fun _ h => h _ le_rfl))) sound (placed.mono fun _ => And.left) fun k => e.eq_iff.1 <|
      congr($(eg).emb _).trans ((eq _).trans (by rw [← red, (rep k).eq, FieldUltraproduct.reindex_ultralimit]))
  refine ⟨⟨_, 𝒱, Prod.fst, t, _, ξ, placed, position, push (baseField R Q Λ) ν, ρ, onto, toPush (baseField R Q Λ) ν, fun X => j.eq_iff.1 ((comm X).trans (h X).symm),
    fun f A X r => ?_, y, rep⟩, _, near, toPush (farField R Q Λ) E.far, hom_ext fun _ _ => h, Dense.mono (range_subset_iff.2 fun X => ?_) (onto _),
    ⟨B.shallow, _, (abs_of_nonneg mem.1.1).trans_le mem.1.2, is⟩, ?_⟩
  · have := r.hasLim (I := ℕ × PrimePlace L) Prod.fst (Λ.σ ·.1)
    rw [← j.rk_eq, Hom.map_map, eq, r.eq, E.reduction_ultralimit, ← depth]
    have pos := ((Λ.tendsto.comp t).eventually_gt_atTop 0).mp (sound.mono fun _ g p => mul_pos p g.unit_pos)
    refine tendsto_means E.isReduction (pos.mono fun _ => le_of_lt) tendsto_id f _ fun h p ε e => ?_
    filter_upwards [sound, placed, pos, eventually_taylor heavy (fun n => by linarith [(fits n).1.2]) r.1
      ((Λ.laws Q).fixed le_rfl le_rfl (.const (X := .ker f) (Θ.field.comap (Class.bot _)))) p e] with y g m q k
    rw [← mul_assoc, meanAt_eq Q g.regular (g.ord_eq ▸ g.order_pos) (by rw [mul_assoc]; exact mul_pos p q)]
    exact k m.1
  · exact (congrArg (Algebraicity₂.Averaged _ _) (eq X)).mpr (E.averaged (SubField.incl_mem _ X))
  rw [map_neg, inner_neg_left, neg_inj]
  change ⟪_, near.prim _⟫ = _
  rw [← ef, ← eg, Coeff.Hom.prim_comp, Coeff.Hom.prim_comp, LinearIsometry.inner_map_map]
  refine far _ B Prod.fst A f k l _ t rfl good (fun _ _ X Z _ z => e.eq_iff.1 ?_) value (is.map g)
  exact congr($(ef).emb X).trans ((E.far_eq X).trans ((red _).symm.trans congr(e (A.red $((congrArg _ z).trans (FieldUltraproduct.reindex_ultralimit _ t Z))))))

include side in
theorem Series.exists_start [Algebraicity₂.TheoremB] (mass : S.HasMass) (hard : HardSubspace₂.HardSubspaces (constants L)) (quadrics : Points.HasQuadrics R) (type : IsType φ)
    (sq : ∫ Λ, φ Λ ^ 2 = 1) (top : Tendsto t atTop atTop) (depths : Arithmetic.Depths t d) (often : ∀ ε > 0, ∃ T, Frequent Θ T ∧ ∀ x ∈ T, |b x.1 + 2| ≤ ε)
    {𝒰 : Ultrafilter ℕ} (le : ↑𝒰 ≤ (atTop : Filter ℕ)) : ∃ (Λ : _) (T : G.Start Λ), Λ.𝒰 = 𝒰 ∧ ∃ l > 0, NearAlgebraic T.ν T.η l := by
  obtain ⟨σ, mem, rare⟩ := exists_good_legs side.bad side.small
  obtain ⟨Λ, rfl, depth, rfl⟩ : ∃ Λ : Arithmetic.Legs, Λ.𝒰 = 𝒰 ∧ Λ.D = d ∧ Λ.σ = σ :=
    ⟨⟨𝒰, σ, d, depths.tendsto.mono_left le, fun ε p => le ((depths.moderate ε p).mono fun n l => l.trans (by gcongr; linarith [(mem n).1.1]))⟩, rfl, rfl, rfl⟩
  obtain ⟨D, one, h⟩ := G.exists_far same side le depth mem
  have key ε (e : 0 < ε) : ∃ (T : G.Start Λ) (l : _), T.Pairs D l ∧ 1 - ε ≤ l := by
    obtain ⟨T, freq, two⟩ := often ε e
    obtain ⟨w, p, freq⟩ := freq.beyond
    obtain ⟨δ, q, small⟩ := ENNReal.exists_pos_mul_lt (a := 4) (by simp) p.ne'
    obtain ⟨bad, few, typ⟩ := Points.Legs.exists_bad (Eventually.and G.typical quadrics) same q
    obtain ⟨c, sound⟩ := exists_sound Q q
    obtain ⟨k, rare⟩ := rare δ q
    obtain ⟨𝒱, (g : ∀ᶠ _ in 𝒱.toFilter, _), heavy⟩ := Legs.exists_ultrafilter_measureBoundedBelow (Λ := Λ) (μ := fun n => window Θ.primes 1 (t n))
      (G := {y | y.2 ∈ {x ∈ T | Λ.σ y.1 - x.1.leg.log ∈ box} \
        (bad ∪ {x | ¬Sound Q c x} ∪ {x | (Λ.σ y.1, x) ∈ side.bad k y.1 ∧ Λ.σ y.1 - x.1.leg.log ∈ box})}) q <| le <| by
        filter_upwards [top.eventually (freq.and (few.and sound)), rare] with n ⟨freq, few, sound⟩ rare
        refine le_of_not_ge fun l => small.not_ge ?_
        grw [freq _ (mem n), measure_le_inter_add_sdiff _ {x ∈ T | _}, show window Θ.primes 1 (t n) ({x ∈ T | Λ.σ n - x.1.leg.log ∈ box} \ _) ≤ δ from l, inter_subset_right, measure_union_le, measure_union_le,
          few, sound, rare]
        exact le_of_eq (by ring)
    obtain ⟨l, m, t⟩ := exists_tendsto (g.mono fun _ g => abs_le.1 (two _ g.1.1))
    exact (h (k := k) (c := c) heavy (by simpa using t.sub_const 2) (g.mono fun _ g => ⟨of_not_not (g.2 <| .inl <| .inr ·), g.1.2, fun m => g.2 (.inr ⟨m, g.1.2⟩)⟩)
      fun _ _ => typ _ (g.mono fun _ g => (g.2 <| .inl <| .inl ·))).imp fun _ (h : Series.Start.Pairs _ D (-((l - 2) / 2))) => ⟨_, h, by linarith [m.2]⟩
  obtain ⟨T, l, ⟨A, near, far, c, -, -, e⟩, p⟩ := key _ one_half_pos
  exact ⟨Λ, T, rfl, l, by linarith, nearAlgebraic c (algebraic diagonals mass hard type sq one key) one e.ge⟩

end RankTwoForms.Same.Fixed

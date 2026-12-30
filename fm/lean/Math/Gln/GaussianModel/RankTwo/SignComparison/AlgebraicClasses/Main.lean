import Gln.GaussianModel.RankTwo.Arithmetic.Assembly.UniformAlgebraicClass
import Gln.GaussianModel.RankTwo.SignComparison.AlgebraicClasses.NearlyAlgebraic
import Gln.GaussianModel.RankTwo.SignComparison.AlgebraicClasses.UltrafilterIteration
import Gln.GaussianModel.RankTwo.SignComparison.AlgebraicClasses.UltrapowerOrthogonality

noncomputable section
namespace RankTwoForms.Same.Fixed
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Descent Arithmetic ArithmeticSynthesis Hybrid.EigenvalueCorrelation Filter Topology Set
open Points (Canonical)
open scoped RealInnerProductSpace

variable {L Ω : Lin} [World L] [Sheaves L] [Places L] [Integers.Large L] [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {τ : Scale} {W : AllFields τ L}
  {Y : Planes.Coordinate W} {R : S.Realises Y} {Θ : Integers.Theta L} {Q : Square Θ} [Q.Crossings] [Q.Taylor] [Q.Rationals] [Q.HasMembers Y]
  {φ : Lattices.Lat → ℝ} {b : RayPrime → ℝ} {t d : ℕ → ℝ}

theorem exists_term {I : Type} {𝒱 : Ultrafilter I} [Unbounded (𝒱 : Filter I)] {E F M N A : Coeff S} {B : Shallow S} {y : N.Spec M} {z : Coeff.Spec _ A}
    {s : A.Spec B.coeff} {e : E.Hom M} {e' : E.Hom B.coeff} {κ : F.Hom _} {k : F.Hom A} {η ζ X}
    (inner : Descent.IsNear (((s.comp z).comp (diag 𝒱 M).spec).comp y) φ ζ) (outer : Descent.IsNear s φ η)
    (c : z.comp ((umap 𝒱 fun _ => e).comp κ).spec = k.spec) (c' : ((s.comp z).comp (diag 𝒱 M).spec).comp e.spec = e'.spec) (n : ⟪k.prim X, η⟫ ≠ 0) :
    ∃ η, NearAt φ B η ∧ ∃ ν, ⟪e'.prim ν, η⟫ ≠ 0 := by
  obtain ⟨θ, near, -⟩ := inner.reduce y
  obtain ⟨_, same, p⟩ := (near.map _).reduce z
  obtain rfl := outer.unique same
  refine (Descent.IsNear.reduce (x := B.coeff.id.spec) ((s.comp z).comp (diag 𝒱 M).spec) near).imp fun _ => .imp_right fun q => ?_
  contrapose! n
  rw [← p _ _ _ c, Coeff.Hom.prim_comp, inner_diag 𝒱 fun ν => (q _ _ _ c' ν).trans (n ν)]

namespace Series.Start
variable {G : Series R Q φ t d} {Λ : Arithmetic.Legs} (T : G.Start Λ) {P : Arithmetic.Path W} {V} {B' : (iterate (𝒱 := T.𝒱) P V).Chosen R (Canonical R)} {c : ℝ}
  (leg : ∀ i, P.σ i = T.ξ₀ + (P.p i).leg.log) (fine : Tendsto P.x P.𝒰 (most Θ.primes)) (sound : ∀ᶠ i in P.𝒰, Sound Q c (P.x i))
include leg fine sound

theorem sameTests_red_after (A : B'.Residue Q fun i => d (T.n i.1)) (deep : Tendsto (d <| T.n ·) T.𝒱 atTop) {v : SitedFieldEmbedding (ratField R Q Λ).k _}
    (reads : Λ.Reads Q (SubField.incl _) v (fun i : T.I × P.I => T.n i.1) fun i => T.ξ i.1 - T.ξ₀ + P.σ i.2) : HaveEqualRanks T.ρ (A.red.after v) := fun _ _ _ _ f X => by
  have : ((𝓝[>] (0 : ℝ)).curry T.𝒱.toFilter).NeBot := (frequently_true_iff_neBot _).1 ((frequently_curry_iff _).2 (.of_forall fun _ => .of_forall fun _ => trivial))
  have huge : Tendsto P.x P.𝒰 Q.huge := fine.mono_right fun _ m => most_iff.1 (Square.Taylor.most m)
  obtain ⟨Z, a, fn⟩ := Legs.exists_represents ((Λ.rational Q Θ.field).incl_mem X)
  have := a.hasLim (fun i : T.I × P.I => T.n i.1) fun i => T.ξ i.1 - T.ξ₀ + P.σ i.2
  replace deep := deep.eventually_gt_atTop 0
  refine tendsto_nhds_unique ?_ (T.testOfRepresents f a)
  rw [Point.after_apply, reads a]
  refine tendsto_means A.isReduction ((tendsto_fst_uiter.eventually deep).mono fun _ h => mul_nonneg h.le (Square.Crossings.unit_nonneg _)) tendsto_fst_uiter f _
    fun h p ε e => eventually_uiter.2 (deep.mono fun y q => ?_)
  have := (Square.Taylor.tendsto le_top (fn (T.n y)).toTop (.const (X := .ker f) trivial)).tendsto_at (a := (h * d (T.n y), posn (T.ξ y))) ⟨mul_pos p q, trivial⟩
  filter_upwards [sound, huge.eventually (Metric.tendsto_nhds.1 this ε e)] with z g l
  rw [← mul_assoc, leg, ← add_assoc, sub_add_cancel, _root_.map_add posn]
  exact (congrArg (dist · _) (meanAt_eq Q g.regular (g.ord_eq ▸ g.order_pos) (mul_pos (mul_pos p q) g.unit_pos) _ _)).trans_lt l

theorem meets (same : ∀ p, Θ.primes.div p = W.primes.div p) (top : Tendsto d atTop atTop) (big : Tendsto T.n T.𝒱 atTop) (position : P.ξ = T.ξ₀)
    (B : P.Chosen R (Canonical R)) {u} (unit : P.HasUnit Q u) (mem : (iterate P V).toFar ∈ G.s) {m} (large : Tendsto m P.𝒰.toFilter atTop)
    (inner : ∀ᶠ j in P.𝒰, (m j, P.x j) ∈ G.u) (outer : ∀ᶠ i in T.𝒱, ∀ᶠ j in P.𝒰, (T.n i, P.x j) ∈ G.u) {𝔈 : Same.Algebraic R Θ}
    {e' : 𝔈.coeff.Hom B'.shallow.coeff} (ev' : 𝔈.Evaluates 1 e') {l} (pos : 0 < l) (alg : NearAlgebraic T.ν T.η l) :
    ∃ η, NearAt φ B'.shallow η ∧ ∃ ν, ⟪e'.prim ν, η⟫ ≠ 0 := by
  have : Unbounded T.𝒱.toFilter := ⟨_, big⟩
  have snd := tendsto_snd_uiter (𝒱 := T.𝒱) (𝒳 := P.𝒰)
  obtain ⟨N⟩ := nonempty_residue B same sound (top.comp large)
  obtain ⟨N'⟩ := nonempty_residue B' same (snd.eventually sound) (top.comp (large.comp snd))
  obtain ⟨A⟩ := nonempty_residue B' same (snd.eventually sound) (top.comp (big.comp tendsto_fst_uiter))
  obtain ⟨i, ei⟩ := exists_inner N N' (top.comp large)
  obtain ⟨z, ez⟩ := exists_outer B (d := d ∘ T.n) A (top.comp big) unit
  obtain ⟨e, ev⟩ := 𝔈.exists_evaluates unit B 1
  obtain ⟨α, reads⟩ := exists_germs Q P 𝔈 T.tendsto (tendsto_sub_nhds_zero_iff.2 T.position)
  have key {ι : Type} [Finite ι] (X : (FieldUltrapower P.𝒰 L).Sub ι) :
      A.spec.point (z.point ((diag T.𝒱 B.shallow.coeff).emb (P.limit.point X))) = V.point (FieldUltraproduct.reindex (fun _ => L) snd X) := by
    have h := congr(A.spec.point ($(ez).point (ulim T.𝒱 fun _ => X)))
    rw [Coeff.Spec.comp_point, Point.comp_apply, ultraproductSpec_point, Point.uprod_ultralimit] at h
    refine h.trans ((A.spec_red _).trans (congrArg (V.point ·) ?_))
    obtain ⟨X, _, rfl⟩ := exists_ultralimit_eq X
    have := HasLim.comp X (Prod.snd : T.I × _ → _)
    exact (FieldUltraproduct.flatten_ultralimit (M := fun _ _ => L) fun _ => X).trans (FieldUltraproduct.reindex_ultralimit _ snd X).symm
  obtain ⟨ζ, h⟩ := G.out P.ξ N.toCoeff fun j => N.red (ulim P.𝒰 fun i => G.y j (m i) (P.p i).frob)
  replace h := h (B := B') (n := (m ·.2)) N' i (fun i => (P.p i.2).frob) mem rfl (large.comp snd) (snd.eventually inner) (snd.eventually sound) (by simp)
    fun j => congr($(ei).point _).trans (congrArg (N'.red ·) (FieldUltraproduct.reindex_ultralimit _ snd _))
  rw [show N'.spec.comp i.spec = ((A.spec.comp z).comp (diag T.𝒱 _).spec).comp N.spec from Coeff.Spec.ext (Onto.ext N.dense fun _ _ X =>
    (congr(N'.spec.point ($(ei).point X)).trans ((N'.spec_red _).trans (key X).symm)).trans
      (congrArg (((A.spec.comp z).comp (diag T.𝒱 _).spec).point ·) (N.spec_red X).symm))] at h
  have tests := T.sameTests_red_after leg fine sound A (top.comp big) reads
  let x := (toResidue A).comp (iteratedUltrafilterHom Q P T.𝒱 𝔈).spec
  obtain ⟨F, -, κ, X, -, -, -, near⟩ := alg.exists_class (ofBase R Q Λ inf_le_left) α (𝔈.closed.isClosure_top_ultrapower_lin (𝔈.germs_isRich _) T.𝒱) (ratField_sub_over_ofBase_range R Q Λ) T.onto T.comm
    (x₀ := x.point) tests
  obtain ⟨n, k, en, ek, le⟩ := near _ x fun _ _ _ _ _ _ => rfl
  have is := (G.out T.ξ₀ T.N fun j => T.ρ (T.y j)).choose_spec (B := B') (n := (T.n ·.1)) A n (fun i => posn (T.ξ i.1 - T.ξ₀ + P.σ i.2)) mem position
    (big.comp tendsto_fst_uiter) (eventually_uiter.2 outer) (snd.eventually sound)
    (eventually_uiter.2 (T.placed.mono fun _ h => .of_forall fun _ => by simpa [leg, ← add_assoc] using h.1))
    fun j => (en _).trans (congrArg (A.red ·) (reads (T.represents j)))
  refine exists_term (e := e) (κ := κ) h (is.map n) ?_ (spec_ext fun _ _ X => ?_) (pos.trans_le le).ne'
  · rw [← ek, Coeff.Hom.spec_comp, ultraproductMap_spec, show e.spec = (toShallow B).comp (eval Q P 𝔈).spec from spec_ext ev, ← ultraproductSpec_comp, ← ultraproductMap_spec]
    exact congr($(ez).comp ((umap T.𝒱 fun _ => eval Q P 𝔈).spec.comp κ.spec))
  have := (𝔈.isFunction_fn (SubField.incl _ X)).hasLim P.σ fun _ => 1
  exact (congrArg (((A.spec.comp z).comp (diag T.𝒱 _).spec).point ·) (ev X)).trans
    ((key _).trans ((congrArg (V.point ·) (FieldUltraproduct.reindex_ultralimit _ snd _)).trans (ev' X).symm))

end Series.Start

omit [Q.Taylor] [Q.Rationals] in
theorem Remote.exists_path (same : ∀ p, Θ.primes.div p = W.primes.div p) {s : Set (Points.Far W)} {u} (X : Remote Q s u) {ξ : LogLeg} (cls : ξ.2.2 = 0) :
    ∃ (P : Arithmetic.Path W) (m : _), P.ξ = ξ ∧ (∀ i, P.σ i = ξ + (P.p i).leg.log) ∧ Tendsto P.x P.𝒰 X.𝒲 ∧ Tendsto m P.𝒰.toFilter atTop ∧
      ∀ᶠ i in P.𝒰, (m i, P.x i) ∈ u := by
  have snd := tendsto_snd_uiter (𝒱 := X.𝒰) (𝒳 := X.𝒲)
  have position : Tendsto (fun i : ℕ × PrimePlace L => ξ + i.2.1.leg.log - i.2.1.leg.log) (uiter X.𝒰 fun _ => X.𝒲) (𝓝 ξ) := by simp
  obtain ⟨p, ⟨K⟩⟩ := ArithmeticSynthesis.exists_path same (tendsto_remote.2 <| tendsto_atTop_add_const_left _ ξ.1 (tendsto_log_most.comp (snd.mono_right X.most))) position (snd.eventually X.sound)
  exact ⟨⟨Points.Legs.farOf _ Prod.snd p K, _, _, position, cls⟩, Prod.fst, rfl, fun _ => rfl, snd, tendsto_fst_uiter.mono_right X.le, eventually_uiter.2 X.usual⟩

theorem meets [Q.Gluing] [Algebraicity₂.TheoremB] [Legs.Residues Q] (same : ∀ p, Θ.primes.div p = W.primes.div p) (diagonals : HasDiagonals S) (mass : S.HasMass)
    (hard : HardSubspace₂.HardSubspaces (constants L)) (quadrics : Points.HasQuadrics R) (type : IsType φ) (sq : ∫ Λ, φ Λ ^ 2 = 1) (depths : Arithmetic.Depths t d)
    (near : Lift.Near.HasSeries Q R t d) (far : FarSide R (Canonical R) Q (classes diagonals) φ b t d)
    (often : ∀ ε > 0, ∃ T, Frequent Θ T ∧ ∀ x ∈ T, |b x.1 + 2| ≤ ε) (𝔈 : Same.Algebraic R Θ) : 𝔈.Meets φ := fun s typ => by
  have top : Tendsto t atTop atTop := Real.tendsto_exp_comp_atTop.1 (tendsto_atTop_mono' _ ((depths.moderate 1 one_pos).mono fun _ => by simp) depths.tendsto)
  obtain ⟨G⟩ := nonempty_series near depths diagonals type
  obtain ⟨X⟩ := nonempty_remote Q same ((Eventually.and typ G.typical).and (Eventually.and quadrics (Points.typical_hasUnit Q same))) G.usual
  obtain ⟨Λ, T, eq, l, pos, alg⟩ := G.exists_start same far mass hard quadrics type sq top depths often X.le
  obtain ⟨P, m, position, leg, places, large, usual⟩ := X.exists_path same (cls_of_mem_box (isCompact_box.isClosed.mem_of_tendsto T.position T.placed))
  have fine := places.mono_right X.most
  have next := tendsto_snd_uiter (𝒱 := T.𝒱) (𝒳 := P.𝒰)
  obtain ⟨-, ⟨V⟩⟩ := exists_path same (x := P.x ∘ Prod.snd) ((Places.tendsto_leg P).comp next) (P.position.comp next) ((places.comp next).eventually X.sound)
  obtain ⟨-, ⟨_, good⟩, _, unit⟩ := X.mem P.toFar places
  obtain ⟨mem, ⟨_, good'⟩, _, unit'⟩ := X.mem (iterate P V).toFar (places.comp next)
  have B := Points.chosen (iterate P V) good'
  obtain ⟨e, ev⟩ := 𝔈.exists_evaluates unit' B 1
  have n : Tendsto T.n T.𝒱 X.𝒰 := eq ▸ T.tendsto
  obtain ⟨η, near, h⟩ := T.meets (B' := B) (𝔈 := 𝔈) (e' := e) leg fine (places.eventually X.sound) same depths.tendsto (n.mono_right X.le) position
    (Points.chosen P good) unit mem.2 large usual ((n.eventually X.usual).mono fun _ => places.eventually) ev pos alg
  have divs (D : PrimeDivisors L RayPrime) (e : ∀ p, D.div p = W.primes.div p) : D = W.primes := by cases D; congr; exact funext e
  exact ⟨⟨iterate P V, mem.1, (fine.comp next).mono_right (congrArg most (divs _ same)).le, B, e, ev, η, near⟩, h⟩

end RankTwoForms.Same.Fixed

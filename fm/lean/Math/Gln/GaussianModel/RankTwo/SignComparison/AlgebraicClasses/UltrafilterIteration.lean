import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.EigenvalueCorrelation.FieldsOverSequence
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.EigenvalueCorrelation.UltraproductReductions
import Gln.GaussianModel.RankTwo.SignComparison.Places.Basic

noncomputable section
namespace RankTwoForms.Same.Fixed
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Descent Arithmetic ArithmeticSynthesis Hybrid.EigenvalueCorrelation Filter Topology Set
open Maass.Reduction.ValuationRanks.Valuations (ord)

variable {L Ω : Lin} [World L] [Sheaves L] [Places L] [Integers.Large L] [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {τ : Scale} {W : AllFields τ L}
  {Y : Planes.Coordinate W} {R : S.Realises Y} {Θ : Integers.Theta L} {Q : Square Θ} [Q.Crossings] {𝒞 : Choice S W} {I ι : Type} [Finite ι]
  (P : Arithmetic.Path W) {𝒱 : Ultrafilter I} {c : ℝ}

abbrev iterate (V : ValuedLimit (uiter 𝒱 fun _ => P.𝒰) (fun _ => L) fun i => testAt (Planes.power W (P.p i.2) 1) (P.v i.2)) : Arithmetic.Path W :=
  have t : Tendsto Prod.snd (uiter 𝒱 fun _ => P.𝒰).toFilter P.𝒰 := fun _ h => eventually_uiter.2 (.of_forall fun _ => h)
  ⟨⟨I × P.I, uiter 𝒱 fun _ => P.𝒰, (P.p ·.2), (P.v ·.2), P.tendsto.comp t, V⟩, (P.σ ·.2), P.ξ, P.position.comp t, P.cls_eq⟩

theorem tendsto_snd_uiter {J : Type} {𝒳 : Ultrafilter J} : Tendsto Prod.snd (uiter 𝒱 fun _ => 𝒳).toFilter 𝒳 := fun _ h => eventually_uiter.2 (.of_forall fun _ => h)

variable {P} (B : P.Chosen R 𝒞)

def toShallow : (whole R (Places.tendsto_leg P)).Spec B.shallow.coeff :=
  ⟨P.limit.point, Point.ext fun _ _ X => (B.embeds.eq_point P.generic (S.const.incl_mem X)).symm.trans (congrArg (B.f ·) (S.const.toLin_incl X))⟩

theorem nonempty_residue (same : ∀ p, Θ.primes.div p = W.primes.div p) (sound : ∀ᶠ i in P.𝒰, Sound Q c (P.x i)) {d} (t : Tendsto d P.𝒰 atTop) :
    Nonempty (B.Residue Q d) := by
  obtain ⟨_, _, _, x, r, -⟩ := Maass.Remote.Reductions.out P.𝒰 P.v ((sound.and (t.eventually_gt_atTop 0)).mono fun _ h => ⟨h.1.regular, mul_pos h.2 h.1.unit_pos⟩) (.inl rfl)
  exact (exists_residue same B sound t r).nonempty

variable {B}

def toResidue {d} (A : B.Residue Q d) : (whole R (Places.tendsto_leg P)).Spec A.toCoeff := ⟨A.red, Point.ext fun _ _ => A.comm⟩

theorem tests_has_red {d} (A : B.Residue Q d) (t : Tendsto d P.𝒰 atTop) : (placeLimitRanks Q P.𝒰 P.x d).Has A.red :=
  Ranks.has_limit A.isReduction ((t.eventually_ge_atTop 0).mono fun _ h => mul_nonneg h (Square.Crossings.unit_nonneg _))

variable {V : ValuedLimit (uiter 𝒱 fun _ => P.𝒰) (fun _ => L) fun i => testAt (Planes.power W (P.p i.2) 1) (P.v i.2)} {B' : (iterate P V).Chosen R 𝒞}

theorem exists_inner {d} (A : B.Residue Q d) (A' : B'.Residue Q (d ·.2)) (t : Tendsto d P.𝒰 atTop) :
    ∃ i : A.Hom A'.toCoeff, i.spec.comp (toResidue A) = (toResidue A').comp (reindex R (Places.tendsto_leg P) tendsto_snd_uiter).spec :=
  exists_hom A.dense ((tests_has_red A t).same (by
    rw [placeLimitRanks, ← Ranks.comap_reindex _ _ (tendsto_snd_uiter (𝒱 := 𝒱))]; exact (tests_has_red A' (t.comp tendsto_snd_uiter)).comap _))

variable (B) in
theorem exists_outer {d : I → ℝ} (A : B'.Residue Q (d ·.1)) (t : Tendsto d 𝒱 atTop) (u : P.HasUnit Q c) : ∃ z : Coeff.Spec _ A.toCoeff,
    z.comp (ultraproductSpec 𝒱 fun _ => toShallow B) = (toResidue A).comp (flatten R 𝒱 fun _ => Places.tendsto_leg P).spec := by
  refine exists_spec (onto_uprod fun _ _ _ => Function.Surjective.denseRange P.limit.surjective) fun _ _ _ _ f X => ?_
  have has := (tests_has_red A (t.comp tendsto_fst_uiter)).comap (FieldUltraproduct.flatten 𝒱 (fun _ => P.𝒰) fun _ _ => L)
  rw [placeLimitRanks, Ranks.comap_flatten] at has
  obtain ⟨X, _, rfl⟩ := exists_ultralimit_eq X
  rw [ultraproductSpec_point, Point.uprod_ultralimit, ← ultralimit_map₂]
  refine ((Ranks.mono ..).le_of_tendsto (has f _) 0).trans (le_of_tendsto_of_tendsto' (Ranks.tendsto ..) (tendsto_rk_ultralimit ..) fun i => ?_)
  obtain ⟨Z, _, e⟩ := exists_ultralimit_eq (X i)
  obtain ⟨θ, p, l⟩ := ((eventually_gt_atTop 0).and (eventually_gt_atTop (|d i| * c))).exists
  rw [← e]
  refine (le_of_tendsto_of_tendsto (Ranks.tendsto ..) (P.limit.tendsto_test f Z p) ?_).trans (ValuedField.test_le_rk_map _ _ p)
  filter_upwards [u.eventually_pos, (u.tendsto.const_mul |d i|).eventually_le_const l] with j ⟨a, b⟩ l
  refine intervalIntegral.integral_mono_on zero_le_one (integrable_rkAt ..) (integrable_rkAt ..) fun _ m =>
    Maass.Remote.monotone_rkAt _ f _ (mul_le_mul_of_nonneg_left ?_ m.1)
  rwa [Real.exp_zero, one_mul, abs_mul, abs_of_pos a, ← div_le_iff₀' b, mul_div_assoc]

theorem tendsto_add {l : Filter I} {σ δ : I → LogLeg} {a} (big : Tendsto σ l remote) (t : Tendsto δ l (𝓝 a)) : Tendsto (fun i => δ i + σ i) l remote :=
  tendsto_remote.2 (t.fst_nhds.add_atTop (tendsto_remote.1 big))

omit [Sheaves L] [Places L] in
theorem eval_add (C : Arithmetic.Closure Θ) {σ δ : I → LogLeg} (big : Tendsto σ 𝒱 remote) (t : Tendsto δ 𝒱 (𝓝 0)) (X : (FieldUltrapower infinity L).Sub ι) :
    C.eval (tendsto_add big t) 1 X = C.eval big 1 X := eq_of_forall_dist_le fun ε p => by
  have h := C.isFunction_fn X
  have := h.hasLim σ 1; have := h.hasLim (fun i => δ i + σ i) 1
  obtain ⟨r, q, V, v, d⟩ := h.uniform p
  refine le_of_tendsto (tendsto_dist_ultralimit 𝒱 _ _) ?_
  filter_upwards [big.eventually d, Metric.tendsto_nhds.1 t r q] with i d l
  simpa using d _ (by simpa using l) 1 (mem_of_mem_nhds v) 1

variable (Q P) [Q.Taylor] [Q.Rationals] [Q.HasMembers Y] (𝔈 : Same.Algebraic R Θ)

def eval : 𝔈.coeff.Hom (whole R (Places.tendsto_leg P)) := ⟨(𝔈.eval (Places.tendsto_leg P) 1).toSitedFieldEmbedding, SitedFieldEmbedding.ext fun _ _ X => 𝔈.eval_f Q (Places.tendsto_leg P) 1 P.generic X⟩

variable (𝒱) in
def iteratedUltrafilterHom := (flatten R 𝒱 fun _ => Places.tendsto_leg P).comp (umap 𝒱 fun _ => eval Q P 𝔈)

theorem exists_germs {Λ : Arithmetic.Legs} {n δ} (t : Tendsto n 𝒱.toFilter Λ.𝒰) (small : Tendsto δ 𝒱.toFilter (𝓝 0)) :
    ∃ α : (ratField R Q Λ).Hom _, Λ.Reads Q (SubField.incl _) ((iteratedUltrafilterHom Q P 𝒱 𝔈).comp α).emb (n ·.1) fun i => δ i.1 + P.σ i.2 := by
  have big (i) := tendsto_add (Places.tendsto_leg P) (tendsto_const_nhds (x := δ i))
  obtain ⟨α, -, reads⟩ := Legs.exists_seqs (fun _ _ => (Λ.rational Q Θ.field).incl_mem) t 𝔈.toClosure
  replace reads := reads (σ := fun i => δ i.1 + P.σ i.2) big
  refine (exists_lift (iteratedUltrafilterHom Q P 𝒱 𝔈) (E := ratField R Q Λ) ⟨(𝔈.iteratedEvalEmbedding 𝒱 (σ := fun i => δ i.1 + P.σ i.2) big).comp α, SitedFieldEmbedding.ext fun _ _ X => ?_⟩ fun _ _ X => ?_).imp
    fun _ e => by rwa [e]
  · refine (reads.atLegs R.toMembers (tendsto_legs big) (SitedFieldEmbedding.ext fun _ _ => incl_f R Q Λ inf_le_left) X).trans ?_
    exact (𝔈.eval_f Q _ 1 _ X).symm.trans
      ((eval_add _ ((Places.tendsto_leg P).comp tendsto_snd_uiter) (small.comp tendsto_fst_uiter) _).trans (𝔈.eval_f Q _ 1 _ X))
  obtain ⟨a, h, -, e⟩ := 𝔈.exists_seq (α X)
  let δ' (i) : LogLeg := ((δ i).1, (δ i).2.1, 0)
  have same : ∀ᶠ i in 𝒱, δ' i = δ i := (small.snd_nhds.snd_nhds.eventually (p := (0 = ·)) (by simp)).mono fun _ e => Prod.ext rfl (Prod.ext rfl e)
  have k : 𝔈.IsSeq fun i t => a i (δ' i + t) :=
    ⟨fun i => by simpa using (h.isFunction i).translate (δ' i) 1 rfl, h.sites.imp fun _ h => ⟨h.1, fun _ _ _ => h.2 ..⟩⟩
  refine ⟨𝔈.seq 𝒱 fun i t => a i (δ' i + t), trivial, (k.iteratedEvalEmbedding_seq (σ := (P.σ ·.2)) fun _ => Places.tendsto_leg P).trans
    (.trans ?_ ((h.iteratedEvalEmbedding_seq (σ := fun i => δ i.1 + P.σ i.2) big).symm.trans (congrArg _ e)))⟩
  obtain ⟨T, c, o⟩ := h.sites
  have (s : I × P.I → LogLeg) : HasLim fun p => a p.1 (s p) 1 := .of_on c fun _ => o ..
  exact ultralimit_congr₄ ((tendsto_fst_uiter.eventually same).mono fun _ e => by simp only [e])

end RankTwoForms.Same.Fixed

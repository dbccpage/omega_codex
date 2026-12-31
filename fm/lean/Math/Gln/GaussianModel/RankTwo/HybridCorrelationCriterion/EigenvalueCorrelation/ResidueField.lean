import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.EigenvalueCorrelation.FieldsOverSequence
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.EigenvalueCorrelation.RecurrentUltrafiltersSample
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.EigenvalueCorrelation.UltraproductReductions

noncomputable section
namespace RankTwoForms.Hybrid.EigenvalueCorrelation
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Descent Arithmetic ArithmeticSynthesis Filter Topology Set MeasureTheory
open Maass.Reduction.ValuationRanks.Valuations (ord)
open scoped RealInnerProductSpace RankTwoForms.Arithmetic.Values

variable {L Ω : Lin} [World L] [Sheaves L] [Places L] [Integers.Large L] [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {τ : Scale} {W : AllFields τ L}
  {Y : Planes.Coordinate W} {R : S.Realises Y} {Θ : Integers.Theta L} {Q : Square Θ} [Q.Crossings] [Q.Taylor] [Q.Rationals] [Q.HasMembers Y]
  (G : Data R Q) (C : Arithmetic.Closure Θ) {Λ : Arithmetic.Legs} {I ι : Type} [Finite ι]

theorem tendsto_iterated {J : Type} {𝒱 : Ultrafilter I} {𝒳 : I → Ultrafilter J} {f : I × J → ℝ} {g c} (h : ∀ᶠ y in 𝒱, Tendsto (f ⟨y, ·⟩) (𝒳 y) (𝓝 (g y)))
    (t : Tendsto g 𝒱 (𝓝 c)) : Tendsto f (uiter 𝒱 𝒳) (𝓝 c) :=
  tendsto_nhds.2 fun _ o m => eventually_uiter.2 ((t.eventually (o.mem_nhds m)).mp (h.mono fun _ h m => h (o.mem_nhds m)))

theorem exists_reduction (𝒰 : Ultrafilter I) (v : I → L.Place) (a : I → ℝ) (h : ∀ᶠ i in 𝒰, Motives.RegularPlace (v i) ∧ 0 < a i) :
    ∃ (K : Lin) (_ : Tensor K) (_ : Complete K) (_ : IsRich K) (x : Point _ K), (Ranks.limit 𝒰 fun i => .place (v i) (a i)).Has x := by
  obtain ⟨_, _, _, x, r, -⟩ := Remote.Reductions.out _ _ h (.inl rfl)
  obtain ⟨σ, k⟩ := exists_partialFieldEmb x (F := (constants L).upow 𝒰) (by
    rintro _ _ _ _ f _ ⟨X, _, n, rfl⟩
    refine le_of_forall_lt_imp_le_of_dense fun c l => r.le_rk_map (.of_forall fun h => ?_)
    simpa only [Remote.rkAt_neutral _ _ _ (n _)] using (tendsto_rk_ultralimit 𝒰 fun i => (X i).map f).eventually_const_le (by simpa using l))
  obtain ⟨N, _, _, _, y, e, -, eq⟩ := exists_image x (.id _) (ArithmeticSynthesis.rich_of_ultrapower_le le_rfl) (fun _ _ X _ => ⟨X, trivial, rfl⟩) (fun _ _ X _ => ArithmeticSynthesis.ultrapower_constants_condition X) σ fun X _ => k X
  exact ⟨N, _, ‹_›, ‹_›, y, Ranks.has_limit (fun _ _ _ _ f X _ => by rw [← e.rk_eq, Hom.map_map, eq]; exact r f X) (h.mono fun _ h => h.2.le)⟩

variable (Q) in
theorem eventually_regular : ∀ᶠ z in (𝒲 Θ).toFilter, 0 < Q.unit z ∧ Motives.RegularPlace z.2 ∧ 0 < ord (Θ.primes.div z.1) z.2 :=
  .and (le_principal_iff.1 (le_inf_iff.1 (le_inf_iff.1 (le_huge Q)).1).2) (Ultrafilter.of_le _ (most_le_likely (likely_of_ae (.of_forall fun p => by
    filter_upwards [Remote.ae_regular Θ.primes p, (placesOver_ac Θ.primes p).ae_le (ae_ord_eq_order (Θ.primes.div p))] with v r e using ⟨r.1, e ▸ r.2⟩))))

variable (Q) in
theorem limit_reference (𝒱 : Ultrafilter I) (θ : I → ℝ) (ξ : I → LogLeg) : (Ranks.limit 𝒱 fun i => reference Q C (θ i) (ξ i)) =
    (placeLimitRanks Q (uiter 𝒱 fun _ => 𝒲 Θ) Prod.snd (θ ·.1)).comap (C.iteratedEvalEmbedding 𝒱 (σ := fun p => p.2.1.leg.log + ξ p.1) fun i => tendsto_leg Q (ξ i)) := by
  rw [Closure.iteratedEvalEmbedding, ← Ranks.comap_comap, Ranks.comap_flatten, Ranks.comap_uprod]; rfl

open Classical in
def Data.coeff (j n : ℕ) : (C.germs C.field).lin.Sub Unit :=
  if Q.IsFn Θ.field (G.near.y j n) then SubField.toLin _ (C.germ fun t _ => G.near.y j n (posn t)) else ⊤

instance (j) (n : I → ℕ) (σ : I → Posn) : HasLim fun i => G.near.y j (n i) (σ i) := let ⟨_, c, o⟩ := G.near.sites j; .of_on c fun _ => o ..

instance (j) (n : I → ℕ) : HasLim fun i => G.coeff C j (n i) := by
  obtain ⟨_, c, o⟩ := G.near.sites j
  refine .of_on c fun i => ?_
  unfold Data.coeff; split
  · rw [← (SubField.incl _).on_iff, SubField.incl_toLin (isFunction C ‹_›).algebraic.mem]; exact on_ultralimit (.of_forall fun _ => o ..)
  · exact Class.top _

theorem Data.eval_coeff (j) : ∀ᶠ n in atTop, (∀ g, (act R Q C g).emb (G.coeff C j n) = G.coeff C j n) ∧ ∀ {I : Type} {𝒰 : Ultrafilter I} {σ} (big : Tendsto σ 𝒰 remote),
    C.eval big 1 (SubField.incl _ (G.coeff C j n)) = ulim 𝒰 fun i => G.near.y j n (posn (σ i)) := (G.near.rational j).isFn.mono fun n h => by
  have f := isFunction C h
  have e : SubField.incl _ (G.coeff C j n) = C.germ fun t _ => G.near.y j n (posn t) := by rw [Data.coeff, ite_eq_left h, SubField.incl_toLin f.algebraic.mem]
  exact ⟨fun g => (SubField.incl _).eq_iff.1 (by rw [incl_act, e, C.galExt.fixes _ f.mem]), fun big => e ▸ C.eval_germ big 1 f⟩

namespace Sample
variable {G C} (P : Sample G C Λ) (T : Frame R Q C Λ)

include P in
theorem exists_coeff (j) : ∃ y : (ratField R Q Λ).k.Sub Unit, Λ.Represents Q (G.near.y j) (SubField.incl _ y) := by
  have le n : G.t n ≤ (Λ.σ n).1 := (P.mem n).1.1
  have r : Q.Rational Θ.field Λ.𝒰 (fun n => (Λ.σ n).1) (G.near.y j) := ⟨tendsto_remote.1 Λ.tendsto_legs, P.le (G.near.rational j).isFn, fun ε p =>
    P.le (((G.near.rational j).near ε p).mono fun n ⟨B, s, d⟩ => ⟨B, s.mono le_rfl (by grw [le]), fun σ l => d σ ((le n).trans l)⟩)⟩
  exact (SubField.exists_incl _ (Legs.rational_ultralimit r)).imp fun _ e => ⟨r, inferInstance, e⟩

theorem big : Tendsto Prod.fst P.𝒳.toFilter atTop := P.heavy.tendsto.mono_right P.le
theorem leg : Tendsto (Λ.σ ∘ Prod.fst) P.𝒳.toFilter remote := Λ.tendsto_legs.comp P.heavy.tendsto
theorem deep : ∀ᶠ z in P.𝒳.toFilter, 0 < G.d z.1 := (G.depths.tendsto.comp P.big).eventually_gt_atTop 0
theorem unit_pos : ∀ᶠ z in P.𝒳.toFilter, 0 < Q.unit z.2 := P.sound.mono fun _ ⟨_, s⟩ => s.unit_pos

abbrev ranks := placeLimitRanks Q P.𝒳 Prod.snd (G.d ·.1)
abbrev reference := Ranks.limit P.𝒳 fun z => EigenvalueCorrelation.reference Q C (G.d z.1) (Λ.σ z.1 - z.2.1.leg.log)

def α : (ratField R Q Λ).Hom (whole R P.leg) := (reindex R Λ.tendsto_legs P.heavy.tendsto).comp (toWhole R Q Λ _)

theorem conj_far (X : T.F.k.Sub ι) : conj C P.heavy.tendsto P.h (T.incl.emb (T.j.emb X)) = FieldUltraproduct.reindex (fun _ => L) P.heavy.tendsto (T.incl.emb (T.j.emb X)) :=
  conj_eq C _ _ (T.range.le (SitedFieldEmbedding.range_self _ X)).2

def β : T.M.Hom (whole R P.leg) := ⟨(conj C P.heavy.tendsto P.h).after T.incl.emb fun _ _ => T.mem, SitedFieldEmbedding.ext fun _ _ X => by
  rw [SitedFieldEmbedding.comp_apply, ← emb_f T.j]
  exact (P.conj_far T _).trans (emb_f ((reindex R Λ.tendsto_legs P.heavy.tendsto).comp (T.incl.comp T.j)) X)⟩

theorem β_comp : (P.β T).comp T.j = (reindex R Λ.tendsto_legs P.heavy.tendsto).comp (T.incl.comp T.j) := hom_ext fun _ _ => P.conj_far T

theorem comm : P.α.comp (ofBase R Q Λ _) = (P.β T).comp (T.j.comp T.e) := by
  rw [← comp_assoc, β_comp, comp_assoc, comp_assoc, T.base]
  exact congrArg (reindex R Λ.tendsto_legs P.heavy.tendsto).comp (hom_ext fun _ _ => SubField.incl_inclusion inf_le_left :
    (toWhole R Q Λ inf_le_left).comp (ofBase R Q Λ _) = toWhole R Q Λ le_rfl)

theorem exists_view [Legs.Residues Q] : ∃ (N : _) (ρ : Coeff.Spec _ N) (ν : Coeff.Hom _ N) (V : View P.ranks P.α (P.β T) ρ), Onto ρ.point ∧
    ρ.comp (ofBase R Q Λ _).spec = ν.spec ∧ Dense {X | Algebraicity₂.Averaged T.e.emb (V.far.comp T.j).emb (V.near.emb X)} := by
  obtain ⟨E⟩ := Legs.Residues.out (Q := Q) Λ le_rfl P.heavy P.placed
  have red {ι : Type} [Finite ι] (X : (FieldUltrapower Λ.𝒰 L).Sub ι) : E.point (FieldUltraproduct.reindex (fun _ => L) P.heavy.tendsto X) = E.red X := by
    obtain ⟨X, _, rfl⟩ := exists_ultralimit_eq X
    rw [E.reduction_ultralimit, FieldUltraproduct.reindex_ultralimit]
  let w := (reindex R Λ.tendsto_legs P.heavy.tendsto).comp (toWhole R Q Λ inf_le_right)
  let x : (whole R P.leg).Spec (push (farField R Q Λ) E.far) :=
    ⟨E.point, Point.ext fun _ _ X => (congrArg (E.point ·) (emb_f w X).symm).trans ((red _).trans (E.far_eq _).symm)⟩
  obtain ⟨u, eu⟩ := exists_lift (toWhole R Q Λ inf_le_right) (T.incl.comp T.j) fun _ _ X => (SubField.range_incl _).ge (T.range.le (SitedFieldEmbedding.range_self _ X)).1
  obtain ⟨far, ef, c⟩ := T.gal.exists_hom (x.comp (P.β T).spec) (σ := (toPush (farField R Q Λ) E.far).comp u) <| by
    rw [Coeff.Spec.comp_assoc, ← Coeff.Hom.spec_comp, β_comp, ← eu]; exact spec_ext fun _ _ X => (red _).trans (E.far_eq _).symm
  have base : x.comp (P.α.comp (ofBase R Q Λ _)).spec = (far.comp (T.j.comp T.e)).spec := by rw [P.comm T, far.spec_comp, ef]; rfl
  obtain ⟨N, ρ, near, onto, en⟩ := exists_factor x P.α (ofBase R Q Λ _) (fun _ _ X => (SitedFieldEmbedding.rich_range _).compatible_with_map (P.α.emb.toPartialFieldEmb ⊤) le_top
    (by rintro _ _ _ ⟨X, -, rfl⟩; exact ⟨X, trivial, rfl⟩) trivial (ratField_sub_over_ofBase_range R Q Λ X)) base
  have eq {ι : Type} [Finite ι] (X : Lin.Sub _ ι) := congr($(en).point ((ofBase R Q Λ _).emb X)).trans congr($(base).point X)
  obtain ⟨ν, h⟩ := exists_lift near (far.comp (T.j.comp T.e)) fun _ _ X => ⟨_, trivial, eq X⟩
  refine ⟨N, ρ, ν, ⟨_, x, Ranks.has_limit (P.depth ▸ E.isReduction) ((P.deep.and P.unit_pos).mono fun _ h => (mul_pos h.1 h.2).le), near, far, en, ef.symm⟩, onto,
    spec_ext fun _ _ X => near.emb.eq_iff.1 ((eq X).trans congr($(h).emb X).symm), Dense.mono (range_subset_iff.2 fun X => ?_) (onto _)⟩
  have : u.emb.comp T.e.emb = Λ.toFar Q Θ.field := SitedFieldEmbedding.ext fun _ _ X => (SubField.incl _).eq_iff.1 <|
    (congr($(eu).emb (T.e.emb X)).trans congr($(T.base).emb X)).trans (SubField.incl_inclusion inf_le_right X).symm
  simp only [mem_ofPred, c, show near.emb (ρ.point X) = E.red (SubField.incl _ X) from congr($(en).point X).trans (red _)]
  exact averaged_restrict (this ▸ E.averaged (SubField.incl_mem _ X))

theorem exists_germs : ∃ α : (ratField R Q Λ).Hom (uprod P.𝒳 fun _ => alg R Q C), P.reference.comap α.emb = P.ranks.comap P.α.emb ∧
    ∀ j y, Λ.Represents Q (G.near.y j) (SubField.incl _ y) → α.emb y = ulim P.𝒳 fun z => G.coeff C j z.1 := by
  obtain ⟨α, -, reads⟩ := Legs.exists_seqs (fun _ _ => (Λ.rational Q Θ.field).incl_mem) P.heavy.tendsto C
  let σ (p : (ℕ × PrimePlace L) × PrimePlace L) := p.2.1.leg.log + (Λ.σ p.1.1 - p.1.2.1.leg.log)
  have big z : Tendsto (σ ⟨z, ·⟩) (𝒲 Θ) remote := tendsto_leg Q (Λ.σ z.1 - z.2.1.leg.log)
  have far : Tendsto σ (uiter P.𝒳 fun _ => 𝒲 Θ).toFilter remote := tendsto_legs (σ := fun z w => σ (z, w)) big
  replace reads := reads (σ := σ) big
  refine ⟨⟨α, SitedFieldEmbedding.ext fun _ _ X => (C.iteratedEvalEmbedding P.𝒳 big).eq_iff.1 ?_⟩, Ranks.ext fun f X r => ?_, fun j y r => (C.iteratedEvalEmbedding P.𝒳 big).eq_iff.1 ((reads r).trans ?_)⟩
  · refine (reads.atLegs R.toMembers far (SitedFieldEmbedding.ext fun _ _ => incl_f R Q Λ inf_le_left) X).trans (.symm ?_)
    exact emb_f ((flatten R P.𝒳 big).comp (umap P.𝒳 (A := fun _ => alg R Q C) fun z => ⟨(C.eval (big z) 1).toSitedFieldEmbedding, SitedFieldEmbedding.ext fun _ _ => eval_alg R Q C (big z)⟩)) X
  · obtain ⟨A, a, fn⟩ := Legs.exists_represents ((Λ.rational Q Θ.field).incl_mem X)
    have := a.hasLim (·.1.1) σ; have := a.hasLim (I := ℕ × PrimePlace L) Prod.fst (Λ.σ ·.1)
    rw [reference, limit_reference, Ranks.comap_comap, Ranks.comap_val, Ranks.comap_val, reads a,
      show P.α.emb X = _ from (congrArg _ a.eq).trans (FieldUltraproduct.reindex_ultralimit _ P.heavy.tendsto _)]
    refine tendsto_nhds_unique (Ranks.tendsto ..) (tendsto_iterated
      (g := fun z => Q.taylor (r.exp * G.d z.1) (posn (Λ.σ z.1 - z.2.1.leg.log)) (A z.1) fun _ => .ker f) (P.deep.mono fun z d => ?_) ((Ranks.tendsto ..).congr_dist ?_))
    · refine (((Square.Taylor.tendsto le_top (fn z.1).toTop (.const (X := .ker f) trivial)).tendsto_at (a := (r.exp * G.d z.1, posn (Λ.σ z.1 - z.2.1.leg.log)))
        ⟨mul_pos r.exp_pos d, trivial⟩).mono_left (le_huge Q)).congr' ((eventually_regular Q).mono fun w g => ?_)
      simp only [Ranks.place_val]
      rw [abs_of_pos (mul_pos d g.1), ← mul_assoc, meanAt_eq Q g.2.1 g.2.2 (mul_pos (mul_pos r.exp_pos d) g.1), add_comm, RayPrime.frob, ← map_add posn]
    refine Metric.tendsto_nhds.2 fun ε e => ?_
    filter_upwards [P.sound, P.placed, P.deep, eventually_taylor P.heavy (P.mem · |>.1.2) a.1
      ((Λ.laws Q).fixed le_rfl le_rfl (.const (X := .ker f) (Θ.field.comap (Class.bot _)))) r.exp_pos e] with z ⟨_, s⟩ m d k
    rw [Ranks.place_val, abs_of_pos (mul_pos d s.unit_pos), ← mul_assoc, meanAt_eq Q s.regular (s.ord_eq ▸ s.order_pos) (mul_pos (mul_pos r.exp_pos d) s.unit_pos)]
    simpa [P.depth] using k m
  · rw [Closure.iteratedEvalEmbedding, SitedFieldEmbedding.comp_apply, SitedFieldEmbedding.uprod_ultralimit]
    have := HasLim.outer (M := fun _ _ => L) (fun _ => 𝒲 Θ) fun p : (ℕ × PrimePlace L) × _ => G.near.y j p.1.1 (posn (σ p))
    exact (FieldUltraproduct.flatten_ultralimit (𝒰 := P.𝒳) (𝒱 := fun _ => 𝒲 Θ) (M := fun _ _ => L) fun z w => G.near.y j z.1 (posn (σ (z, w)))).symm.trans
      (congrArg _ (ultralimit_congr₄ ((P.big.eventually (G.eval_coeff C j)).mono fun z h => (h.2 (big z)).symm)))

theorem exists_mirror {N} {ρ : Coeff.Spec _ N} {ν : Coeff.Hom _ N} (V : View P.ranks P.α (P.β T) ρ) (onto : Onto ρ.point) (c : ρ.comp (ofBase R Q Λ _).spec = ν.spec)
    {α : (ratField R Q Λ).Hom (uprod P.𝒳 fun _ => alg R Q C)} (e : P.reference.comap α.emb = P.ranks.comap P.α.emb) :
    ∃ (β : T.E.Hom _) (U : View (U := uprod P.𝒳 fun _ => alg R Q C) P.reference α β ρ), α.comp (ofBase R Q Λ _) = β.comp T.i ∧
      ∀ X η, ⟪U.far.prim X, U.near.prim η⟫ = ⟪(V.far.comp T.κ).prim X, V.near.prim η⟫ := by
  obtain ⟨K, _, _, _, x, has⟩ : ∃ (K : Lin) (_ : Tensor K) (_ : Complete K) (_ : IsRich K) (x : Point _ K), P.reference.Has x := by
    obtain ⟨K, _, _, _, x, h⟩ := exists_reduction (uiter P.𝒳 fun _ => 𝒲 Θ) (·.2.2) (fun p => G.d p.1.1 * Q.unit p.2)
      (eventually_uiter.2 (P.deep.mono fun _ d => (eventually_regular Q).mono fun _ g => ⟨g.2.1, mul_pos d g.1⟩))
    rw [reference, limit_reference]
    exact ⟨K, _, ‹_›, ‹_›, _, h.comap _⟩
  obtain ⟨n, h⟩ := onto.exists_emb ((V.has.restrict V.near_eq).same (e ▸ has.comap α.emb))
  let x : (uprod P.𝒳 fun _ => alg R Q C).Spec (push N n) := ⟨x, Point.ext fun _ _ X => 
    (congrArg (x ·) (emb_f α X).symm).trans ((h _).symm.trans (congrArg (n ·) (point_f ρ X)))⟩
  have near : (toPush N n).spec.comp ρ = x.comp α.spec := spec_ext fun _ _ => h
  have : Unbounded P.𝒳.toFilter := ⟨_, P.big⟩
  obtain ⟨β, eβ⟩ := exists_hom_closed T.gal' (α.comp (ofBase R Q Λ _)) (C.closed.isClosure_top_ultrapower_lin (C.germs_isRich _) P.𝒳)
  obtain ⟨k, ek, ck⟩ := T.gal'.exists_hom (x.comp β.spec) (σ := (toPush N n).comp ν) <| by
    rw [Coeff.Spec.comp_assoc, ← β.spec_comp, eβ, α.spec_comp, ← Coeff.Spec.comp_assoc, ← near, Coeff.Spec.comp_assoc, c]; rfl
  obtain ⟨g, fix, same⟩ := exists_conj T.gal' (k := V.far.comp T.κ) (by rw [comp_assoc, T.comm, V.comm (P.comm T) c]) ck
  exact ⟨β.comp g, ⟨_, x, has, toPush N n, k.comp g, near, by rw [k.spec_comp, ek]; rfl⟩, by rw [comp_assoc, fix, eβ], same⟩

end Sample
end RankTwoForms.Hybrid.EigenvalueCorrelation

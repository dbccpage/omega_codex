import Gln.GaussianModel.RankTwo.Arithmetic.Assembly.BaseFields
import Gln.GaussianModel.RankTwo.Arithmetic.Sampling.Values.FrobeniusCongruence
import Gln.GaussianModel.RankTwo.BaseChange.Continuity
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.EigenvalueCorrelation.ReducedRanks

noncomputable section
namespace RankTwoForms.Hybrid.EigenvalueCorrelation
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Descent Arithmetic ArithmeticSynthesis Filter Topology
open scoped RankTwoForms.Arithmetic.Values

variable {L Ω : Lin} [World L] [Sheaves L] [Places L] [Integers.Large L] [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {τ : Scale} {W : AllFields τ L}
  {Y : Planes.Coordinate W} (R : S.Realises Y) {Θ : Integers.Theta L} (Q : Square Θ) [Q.Crossings] [Q.Taylor] [Q.Rationals] [H : Q.HasMembers Y]
  (C : Arithmetic.Closure Θ) {I J ι κ : Type} [Finite ι] [Finite κ] {𝒰 : Ultrafilter I} {𝒳 : Ultrafilter J} {σ : I → LogLeg} {u : J → I}

variable {Q} in
theorem isFunction {A : Posn → L.Sub ι} (h : Q.IsFn Θ.field A) : C.IsFunction Θ.field fun t _ => A (posn t) := by
  refine .of_near (h.sites.imp fun _ h => ⟨h.1, fun _ _ => h.2 _⟩) fun ε p => ?_
  obtain ⟨R, ⟨_, _, Y, B, m, y, b, e⟩, d⟩ := h.exists_rat p
  refine ⟨_, C.isFunction_expr (C.le y) b m, (tendsto_toLogPosition.eventually (d.filter_mono Posn.atTop_le_cocompact)).mono fun t d g => ?_⟩
  rwa [C.move_base t g b, C.act_base t b, ← e]

include Q in
theorem germs_atLegs {X : Ω.Sub ι} (c : S.const X) : C.germs Θ.field (R.atLegs (Legs.generic (σ := id) infinity_le) X) := by
  refine ((R.atLegs _).restrict R.const_eq.ge).mem_of_adjoin (fun X h => ?_) (fun ⟨g, m⟩ => ?_) (R.const_eq.le c) <;> rw [PartialFieldEmb.restrict_apply]
  · rw [R.atLegs_base _ h]; exact C.udiag_mem (C.le (Θ.constants_le (R.neutral h)))
  · rw [Legs.atLegs_fn _ (σ := id) infinity_le]; exact (isFunction C (H.isFn _ m).1).mem

abbrev alg : Coeff S := ⟨(C.germs C.field).lin,
  (R.atLegs (Legs.generic (σ := id) infinity_le)).toSitedFieldEmbedding.codRestrict _ fun _ _ X => C.germs_mono (germs_atLegs R Q C (S.const.incl_mem X))⟩

theorem incl_alg (X : S.const.lin.Sub ι) : SubField.incl _ ((alg R Q C).f X) = R.atLegs (Legs.generic (σ := id) infinity_le) (S.const.incl X) :=
  SitedFieldEmbedding.incl_codRestrict ..

theorem eval_alg (big : Tendsto σ 𝒰 remote) (X : S.const.lin.Sub ι) :
    C.eval big 1 (SubField.incl _ ((alg R Q C).f X)) = R.atLegs (Legs.generic big) (S.const.incl X) := by
  rw [incl_alg]
  refine R.ext_const ((C.eval big 1).comp (R.atLegs _) fun _ _ _ c => C.germs_mono (germs_atLegs R Q C c)) _ (fun X h => ?_) (fun g m _ => ?_) (S.const.incl_mem X)
  · rw [PartialFieldEmb.comp_apply, R.atLegs_base _ h, R.atLegs_base _ h]
    exact C.eval_germ big 1 (.const (F := C.field) (C.le (Θ.constants_le (R.neutral h))))
  · rw [PartialFieldEmb.comp_apply, Legs.atLegs_fn _ (σ := id) infinity_le, Legs.atLegs_fn _ big]
    exact C.eval_germ big 1 (isFunction C (H.isFn _ m).1)

def act (g : C.G) : (alg R Q C).Hom (alg R Q C) := ⟨C.galExt.action g, SitedFieldEmbedding.ext fun _ _ X => (SubField.incl _).eq_iff.1 <| by
  rw [SitedFieldEmbedding.comp_apply, GalExt.incl_action, incl_alg, C.galExt.fixes _ (germs_atLegs R Q C (S.const.incl_mem X))]⟩

theorem incl_act (g) (X : (alg R Q C).k.Sub ι) : SubField.incl _ ((act R Q C g).emb X) = C.galExt g (SubField.incl _ X) := GalExt.incl_action ..

theorem act_mul (g h) : act R Q C (g * h) = (act R Q C h).comp (act R Q C g) := hom_ext fun _ _ X => (SubField.incl _).eq_iff.1 <| by
  rw [Coeff.Hom.comp_emb, SitedFieldEmbedding.comp_apply, incl_act, incl_act, incl_act, C.galExt.mul_apply _ _ (SubField.incl_mem _ X)]

theorem continuous_act (X) : Continuous fun g => (act R Q C g).prim X := Metric.continuous_iff'.2 fun g ε e => by
  obtain ⟨n, a, δ, p, h⟩ := Ground.exists_near (E := ⟨_, S.surf⟩) (A := (alg R Q C).ground) ⟨_, S.surf.isChange _⟩ X (half_pos e)
  filter_upwards [Metric.continuous_iff'.1 (C.galExt.continuous (SubField.incl_mem _ a)) g δ p] with k d
  refine (h _ (act R Q C k).ground (act R Q C g).ground (Ground.Hom.ext ((act R Q C k).comm.trans (act R Q C g).comm.symm)) ?_).trans_lt (half_lt_self e)
  rw [← incl_act R Q, ← incl_act R Q, Emb.dist_eq] at d; exact d.le

def conj (t : Tendsto u 𝒳 𝒰) (h : J → C.G) : PartialFieldEmb (C.field.upow 𝒰) (FieldUltrapower 𝒳 L) :=
  (PartialFieldEmb.uprod 𝒳 fun j => C.gal (h j)).comp ((FieldUltraproduct.reindex (fun _ => L) t).toPartialFieldEmb _) <| by
    rintro _ _ _ ⟨X, _, m, rfl⟩; exact ⟨_, .comp X _, fun _ => m _, (FieldUltraproduct.reindex_ultralimit _ t X).symm⟩

theorem conj_ultralimit (t : Tendsto u 𝒳 𝒰) (h) {X : _ → L.Sub ι} [HasLim X] (m : ∀ i, C.field (X i)) : conj C t h (ulim 𝒰 X) = ulim 𝒳 fun j => C.gal (h j) (X (u j)) := by
  have := HasLim.comp X u
  rw [conj, PartialFieldEmb.comp_apply, SitedFieldEmbedding.toPartialFieldEmb_apply, FieldUltraproduct.reindex_ultralimit, PartialFieldEmb.uprod_ultralimit _ fun _ => m _]

theorem conj_eq (t : Tendsto u 𝒳 𝒰) (h) {X : (FieldUltrapower 𝒰 L).Sub ι} (m : Θ.field.upow 𝒰 X) : conj C t h X = FieldUltraproduct.reindex (fun _ => L) t X := by
  obtain ⟨X, _, k, rfl⟩ := m
  simp only [conj_ultralimit C t h fun i => C.le (k i), C.gal.fixes _ (k _), FieldUltraproduct.reindex_ultralimit]

variable (Θ) in
def 𝒲 : Ultrafilter (PrimePlace L) := .of (most Θ.primes)

theorem le_huge : ↑(𝒲 Θ) ≤ Q.huge := (Ultrafilter.of_le _).trans fun _ m => most_iff.1 (Square.Taylor.most m)

include Q in
theorem tendsto_leg (ξ : LogLeg) : Tendsto (fun z : PrimePlace L => z.1.leg.log + ξ) (𝒲 Θ) remote := tendsto_remote.2 <|
  tendsto_atTop_add_const_right _ ξ.1 (tendsto_log_prime.comp (tendsto_iff_comap.2 (le_inf_iff.1 (le_inf_iff.1 (le_huge Q)).1).1))

abbrev placeLimitRanks (𝒳 : Ultrafilter J) (x : J → PrimePlace L) (θ : J → ℝ) : Ranks (FieldUltrapower 𝒳 L) := .limit 𝒳 fun j => .place (x j).2 (θ j * Q.unit (x j))

def reference (θ : ℝ) (ξ : LogLeg) : Ranks (C.germs C.field).lin := (placeLimitRanks Q (𝒲 Θ) id fun _ => θ).comap (C.eval (tendsto_leg Q ξ) 1).toSitedFieldEmbedding

theorem exists_test (f : Mat ι κ) (X : (alg R Q C).k.Sub ι) (r : ℝ) {θ : ℝ} (p : 0 < θ) : ∃ T : C.Test,
    (∀ ξ, (limUnder (𝒲 Θ) fun y => T.value Q y (y.1.leg.log + ξ) 1 1) = (reference Q C θ ξ).val f X r) ∧
    ∀ {I J : Type} {𝒰 : Ultrafilter I} {𝒳 : Ultrafilter J} {σ u x} (big : Tendsto σ 𝒰 remote) (t : Tendsto u 𝒳.toFilter 𝒰.toFilter) (g h),
      (∀ᶠ j in 𝒳, 0 < Q.unit (x j)) → Tendsto (fun j => T.value Q (x j) (σ (u j)) g (h j)) 𝒳
        (𝓝 ((placeLimitRanks Q 𝒳 x fun _ => θ).val f (conj C t h (C.eval big 1 (SubField.incl _ ((act R Q C g).emb X)))) r)) := by
  obtain ⟨U, c, o⟩ := exists_on (SubField.incl _ X)
  obtain ⟨a, fn, e, m⟩ := C.exists_function (SubField.incl_mem _ X) c o
  have eq {x} (q : 0 < Q.unit x) (X) : (Ranks.place x.2 (θ * Q.unit x)).val f X r = meanAt x.2 (r.exp * θ * Q.unit x) f X := by
    rw [Ranks.place_val, abs_of_pos (mul_pos p q), mul_assoc]
  refine ⟨⟨f, a, r.exp * θ, fn, fun _ _ => (m ..).1, by positivity⟩, fun ξ => Tendsto.limUnder_eq ?_, fun {I J 𝒰 𝒳 σ u x} big t g h pos => ?_⟩
  · have := fn.hasLim (fun z : PrimePlace L => z.1.leg.log + ξ) 1
    rw [reference, Ranks.comap_val, PartialFieldEmb.toFEmb_apply, ← e, C.eval_germ _ _ fn]
    refine (Ranks.tendsto ..).congr' (Eventually.mono (le_principal_iff.1 (le_inf_iff.1 (le_inf_iff.1 (le_huge Q)).1).2) fun z q => (eq q _).trans ?_)
    simp only [Closure.Test.value, meanAt, C.gal.one_apply (m ..).1]; rfl
  · have := fn.hasLim σ fun _ => g
    have := (fn.hasLim (σ <| u ·) fun _ => g).partialFieldEmb_apply (fun j => C.gal (h j)) fun _ => (m ..).1
    rw [incl_act, C.eval_galExt _ _ _ (SubField.incl_mem _ X), ← e, C.eval_germ _ _ fn]
    simp only [Pi.one_apply, mul_one]
    rw [conj_ultralimit C t h fun _ => (m ..).1]
    exact (Ranks.tendsto ..).congr' (pos.mono fun _ q => eq q _)

end RankTwoForms.Hybrid.EigenvalueCorrelation

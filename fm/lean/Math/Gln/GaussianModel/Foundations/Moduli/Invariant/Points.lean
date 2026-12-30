import Gln.GaussianModel.Foundations.Moduli.Invariant.Defs
import Gln.GaussianModel.Foundations.Moduli.Integers.CurvesMeet
import Gln.GaussianModel.Foundations.Nullstellensatz.Shadow.Limit

noncomputable section
namespace GaussianFoundations.Moduli
open Lin.Sub Filter Topology Galois Set Tripod
open Nullstellensatz (SitedUltraproduct)
variable {L Ω : Lin} [World L] [Sheaves L] [Places L] [Tensor Ω] {c : SmoothCurve L} {α β ι I : Type} [Finite α] [Finite β] [Finite ι]
  {𝒰 : Ultrafilter I} {K : I → Lin} [∀ i, Tensor (K i)] (Λ : SitedUltraproduct 𝒰 K Ω) [Λ.Termwise] {ε : ℝ}

abbrev InvariantExpression.value (r : InvariantExpression L ι) (x : c.Valued Ω) : InvariantExpression Ω ι := ⟨r.p, x r.rel, r.S, r.countable⟩

theorem Invariants.tendsto_type {V : ∀ i, Rough (K i) β} {W} (h : SpecZ.Tends Λ V W) (p : Pattern α) (l : W.HasLeg p.t) {Y : ∀ i, (K i).Sub α}
    (y : Families.supported K Y) : Tendsto (fun i => (V i).type p (Y i)) 𝒰 (𝓝 (W.type p (Λ.lim Y))) := by
  obtain ⟨R, r, w, v⟩ := h.on
  obtain ⟨S, s, o⟩ := id y
  obtain ⟨g, d⟩ := Site.exists_disjoint s r
  replace o i := On.compl (On.image (o i) g) d
  have y' := Families.perm_mem _ g y
  have inf {X X' : ∀ i, (K i).Sub β} {Z Z'} (a : Families.supported K X ∧ Λ.lim X = Z) (b : Families.supported K X' ∧ Λ.lim X' = Z') :
      Families.supported K (fun i => X i ⊓ X' i) ∧ Λ.lim (fun i => X i ⊓ X' i) = Z ⊓ Z' := ⟨Families.inf _ a.1 b.1, by rw [Λ.lim_inf a.1 b.1, a.2, b.2]⟩
  have k a := inf (inf (inf (h.A (p.step a).1) (h.x (p.step a).2.1)) (h.m (p.step a).2.2)) (h.A p.t)
  have m : Families.supported K fun i => (V i).steps p := ⟨R, r, fun i => (v i).steps p⟩
  have e : Λ.lim (fun i => (V i).steps p) = W.steps p := (Λ.lim_pi fun a => (k a).1).trans (congrArg _ (funext fun a => (k a).2))
  have := ((Λ.tendsto_rk (Families.inf _ m (Families.left _ y'))).sub ((Λ.tendsto_rk y').mul (Λ.tendsto_rk h.zero.1))).div (Λ.tendsto_excess₂ (h.A p.t).1 h.zero.1)
  rw [Λ.lim_inf m (Families.left _ y'), Λ.lim_left y', e, h.zero.2, (h.A _).2, ← w.type_eq p (Λ.on_lim y' (.of_forall o)), Λ.lim_perm g y, W.type_perm] at this
  exact (this l.pos.ne').congr fun i => ((v i).type_eq p (o i)).symm.trans ((V i).type_perm ..)

namespace SmoothCurve
variable [Complete Ω] [∀ i, Complete (K i)] [Tripod.Theory] [Converges] (c)

theorem eventually_approx (p : Pattern α) (e : 0 < ε) :
    ∀ᶠ s in c.stages, ∀ ⦃Ω : Lin⦄ [Tensor Ω] [Complete Ω] ⦃x : c.Valued Ω⦄, Moved c x → (c.tripod s x).Approx (c.tangentType x) p ε := by
  obtain ⟨δ, d, a⟩ := Rough.exists_approx p e
  filter_upwards [((SpecZ.allOrbits c).uniform d).curry] with s h Ω _ _ x m
  exact .of_tendsto (m.cauchy.tendsto_type p) (h.mono fun _ h => a (by simpa only [SpecZ.slab_value_eq_tripod] using h m))

theorem shadow_mem {x : c.Valued Ω} (m : Moved c x) {F : SubField Ω} (h : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, c.Alg X → F (x X)) (r : InvariantExpression Ω ι)
    (k : F r.rel) (s) : F (r.shadow (c.tangentType x) s) := by
  refine ((m.cauchy.lim_in (F := F) fun _ => in_tripod fun _ a => h a.1).takes.shadow (fun ι _ _ => ?_) r k s).1
  obtain ⟨_, p, k⟩ := c.C.ample.packing ι
  obtain ⟨Φ, rfl⟩ := c.consts.exists_incl k
  let σ : PartialFieldEmb c.consts Ω := ⟨x.const, fun g _ k => x.map_perm g (c.alg_of_const k)⟩
  exact ⟨_, (SubField.isPacking_of_emb _ p).hom σ.toSitedFieldEmbedding.toHom, h (c.alg_of_const k)⟩

variable {x : ∀ i, c.Valued (K i)} (m : ∀ i, Moved c (x i)) (n : Moved c (c.limit Λ x))
include m n

theorem tendsto_tangentType (p : Pattern α) {Y : ∀ i, (K i).Sub α} (y : Families.supported K Y) :
    Tendsto (fun i => c.tangentType (x i) p (Y i)) 𝒰 (𝓝 (c.tangentType (c.limit Λ x) p (Λ.lim Y))) := Metric.tendsto_nhds.2 fun ε e => by
  replace e : 0 < ε / 3 := by positivity
  obtain ⟨s, a, v⟩ := ((c.eventually_approx p e).and c.eventually_validStage).exists
  have t := (SpecZ.slab_over_of_tame c v.tame).tends Λ x
  simp only [SpecZ.slab_value_eq_tripod] at t
  filter_upwards [Metric.tendsto_nhds.1 (Invariants.tendsto_type Λ t p (a n).1 y) _ e] with i h
  exact abs_lt.2 (by constructor <;> linarith [abs_lt.1 h, abs_le.1 ((a (m i)).near (Y i)), abs_le.1 ((a n).near (Λ.lim Y))])

theorem near_shadow (r : InvariantExpression L ι) (k : c.Alg r.rel) : Flag.Near ((r.value (c.limit Λ x)).shadow (c.tangentType (c.limit Λ x)))
    fun s => Λ.lim fun i => (r.value (x i)).shadow (c.tangentType (x i)) s := by
  have all {Ω : Lin} [Tensor Ω] [Complete Ω] {x : c.Valued Ω} (m : Moved c x) : (c.tangentType x).In ⊤ := m.cauchy.lim_in (by simp [Rough.In])
  have t {Z : ∀ i, (K i).Sub ι} (z : Families.supported K Z) : Tendsto (fun i => (r.value (x i)).meet (c.tangentType (x i)) (Z i)) 𝒰
      (𝓝 ((r.value (c.limit Λ x)).meet (c.tangentType (c.limit Λ x)) (Λ.lim Z))) := by
    have a := Families.left _ (κ := r.κ) z
    have b := Families.comap _ (f := (.snd : Mat (r.α ⊕ _) _)) a
    have y := Families.inf _ (c.supported_values x k) b
    have := (((c.tendsto_tangentType Λ m n r.p (Families.map _ (f := .fst) y)).sub (c.tendsto_tangentType Λ m n r.p (Families.comap _ (f := .inl) y))).add
      (Λ.tendsto_rk (Families.comap _ (f := .inr) y))).div_const (Nat.card r.κ)
    rwa [Λ.lim_map _ y, Λ.lim_comap _ y, Λ.lim_comap _ y, Λ.lim_inf (c.supported_values x k) b, Λ.lim_comap _ a, Λ.lim_left z] at this
  have h i := (r.value (x i)).isShadow (all (m i))
  have best s : Invariants.Best r.S ((r.value (c.limit Λ x)).meet (c.tangentType (c.limit Λ x))) s
      (Λ.lim fun i => (r.value (x i)).shadow (c.tangentType (x i)) s) := by
    have y := Nullstellensatz.supported_of_on r.countable fun i => (h i).mem s
    refine ⟨Λ.on_lim y (.of_forall fun i => (h i).mem s), fun Z w => ?_⟩
    obtain ⟨Z, z, o, rfl⟩ := Λ.exists_lim_on_sites w
    exact le_of_tendsto_of_tendsto' ((t z).sub ((Λ.tendsto_rk z).const_mul s)) ((t y).sub ((Λ.tendsto_rk y).const_mul s)) fun i => (h i).max s (o i)
  have e := (r.value (c.limit Λ x)).isShadow (all n)
  have sm := (r.value (c.limit Λ x)).supermodular ((all n).supermodular _)
  exact fun s u l => ⟨sm.le_of_max (fun _ _ _ => le_rfl) l (e.max u (Class.inf _ (e.mem u) (best s).1)) ((best s).2 _ (Class.sup _ (e.mem u) (best s).1)),
    sm.le_of_max (fun _ _ _ => le_rfl) l ((best u).2 _ (Class.inf _ (best u).1 (e.mem s))) (e.max s (Class.sup _ (best u).1 (e.mem s)))⟩

end SmoothCurve
end GaussianFoundations.Moduli

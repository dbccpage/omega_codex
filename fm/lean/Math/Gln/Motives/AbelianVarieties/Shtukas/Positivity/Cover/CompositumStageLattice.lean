import Gln.Motives.AbelianVarieties.Covers.ProductSpaceSlopes
import Gln.Motives.AbelianVarieties.Covers.Curve.CrossingSplitting
import Gln.Motives.AbelianVarieties.Covers.Curve.Horizontal
import Gln.Motives.AbelianVarieties.Shtukas.Basic.Places
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory.Positive.Cover
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Set Filter ShtukaTheory.ModelOverPrimes
open AbelianMotives (Z kappa logPrime QGroup)
open AbelianMotives.Cloth (IsRed CurveSquareRulesPrice Realised Almost)
open GaussianFoundations (Lin Sheaves Places Flow)
open GaussianFoundations.Flag (extendedHeight)
open GaussianFoundations.Motives (Onto IsPart)
open GaussianFoundations.Crossings (IsFrob)
open GaussianFoundations.Integers (PrimePlace)
open FiniteCoverTheory.DivisibilityMarkings.Host (IsEmb IsProd)
open ShtukaTheory.Scaling (Indep)
open scoped ENNReal
variable {L : Lin} [GaussianFoundations.World L] [Sheaves L] [Places L] {Zn : Zones L} {S : Sites Zn.D} {𝒲 : HeightedPlaceSystem} {𝒵 : Flow}
  {c : GaussianFoundations.Curve L 𝒵} {γ : 𝒵 →ₜ* GalQ}

variable {X : Colours 𝒲} {I : 𝒲.In S} {k : ℕ} {p : Nat.Primes} {N : OpenNormalSubgroup GalQ}

variable (X I c k p N) in
structure Floor where
  Λ : CompositumGroupData X.G (GalQ ⧸ N.toSubgroup)
  π : Onto 𝒵 (Z.flow Λ.G)
  Good : Set Nat.Primes
  g : Nat.Primes → L.Place → Λ.G
  measurable (q) : Measurable (g q)
  five : 5 ≤ p.val
  five' {q} : q ∈ Good → 5 ≤ q.val
  isFrob {q} : q ∈ Good → IsFrob c π q fun v => (⟨logPrime q, g q v⟩ : Z Λ.G)
  parameterCondition₂Price : CurveSquareRulesPrice c Λ π p k
  good (q : Nat.Primes) : X.q₀ ≤ q.val → q ∈ Good
  frob (q : Nat.Primes) : X.q₀ ≤ q.val → ∀ᵐ ω ∂𝒲.above q.val, Λ.φ (g q (I.site ω).v) = X.g ω ∧ Λ.κ (g q (I.site ω).v) = 𝒲.frob ω

variable (𝒲) in
structure Conull where
  set : Nat.Primes → Set 𝒲.Place
  measurableSet (q) : MeasurableSet (set q)
  ae (q) : ∀ᵐ ω ∂𝒲.above q.val, ω ∈ set q
  char {q ω} : ω ∈ set q → 𝒲.char ω = q.val

theorem Conull.law (T : Conull 𝒲) (q) :
    MeasurePreserving (Subtype.val : T.set q → _) ((𝒲.above q.val).comap Subtype.val) (𝒲.above q.val) :=
  ⟨measurable_subtype_coe, (map_comap_subtype_coe (T.measurableSet q) _).trans (Measure.restrict_eq_self_of_ae_mem (T.ae q))⟩

theorem Conull.probability (T : Conull 𝒲) (q) : IsProbabilityMeasure ((𝒲.above q.val).comap (Subtype.val : T.set q → _)) :=
  have := 𝒲.isProbability_above (.inr q.2)
  ⟨by simpa using (T.law q).measure_preimage (s := univ) MeasurableSet.univ.nullMeasurableSet⟩

theorem Conull.law_v (T : Conull 𝒲) (t : Tied Zn c γ) (I : 𝒲.In S) {q : Nat.Primes} (h : 5 ≤ q.val) :
    MeasurePreserving (fun x : T.set q => (I.site x.1).v) ((𝒲.above q.val).comap Subtype.val) (AbelianMotives.Cloth.above c q) :=
  (Tied.law t I h).comp (T.law q)

theorem Floor.measurable_g (F : Floor c X I k p N) (T : Conull 𝒲) (q) : Measurable fun x : T.set q => F.g q (I.site x.1).v :=
  (F.measurable q).comp ((Site.measurableEmbedding_x.measurable.snd.comp I.law_site.measurable).comp measurable_subtype_coe)

theorem Floor.central (F : Floor c X I k p N) (t : Tied Zn c γ) (T : Conull 𝒲) {q} (h : q ∈ F.Good) (a : F.Λ.G) :
    ((𝒲.above q.val).comap Subtype.val).map (fun x : T.set q => a * F.g q (I.site x.1).v * a⁻¹) =
      ((𝒲.above q.val).comap Subtype.val).map fun x : T.set q => F.g q (I.site x.1).v := by
  have := Tied.arith t
  have l := T.law_v t I (F.five' h)
  have m := F.measurable q
  have m' : Measurable fun v => a * F.g q v * a⁻¹ := (m.const_mul a).mul_const _
  have f := F.isFrob h
  have e := congrArg (Measure.map (Z.g : Z F.Λ.G → _)) (f.conj (⟨0, a⟩ : Z F.Λ.G))
  rw [Measure.map_map Z.measurable_g f.measurable, Measure.map_map Z.measurable_g ((f.measurable.const_mul _).mul_const _)] at e
  refine (Measure.map_map m' l.measurable).symm.trans (.trans ?_ (Measure.map_map m l.measurable))
  rw [l.map_eq]
  exact e

abbrev Floor.stage (F : Floor c X I k p N) (t : Tied Zn c γ) (T : Conull 𝒲) : Stage X k p N where
  Pl q := T.set q
  law q := (𝒲.above q.val).comap Subtype.val
  probability := T.probability
  pl := Subtype.val
  charPlace x := T.char x.2
  measurePreservingPlace := T.law
  L := F.Λ
  Good := F.Good
  g q x := F.g q (I.site x.1).v
  measurable := F.measurable_g T
  central := F.central t T
  Meets x := AbelianMotives.Cloth.Meets c F.Λ F.π p (I.site x.1).v
  good := F.good
  frob q h := (T.law q).quasiMeasurePreserving.ae (F.frob q h)

namespace Weave
open AbelianMotives AbelianMotives.Cloth
open GaussianFoundations.Graphs (excessUpToDepth)
open FiniteCoverTheory.DivisibilityMarkings.Av.NeutralBundleDegrees (ht_emb gap_embed len_grade)
variable (F : Floor c X I k p N) (t : Tied Zn c γ)

structure Fine (q : Nat.Primes) (ω : 𝒲.Place) : Prop where
  char : 𝒲.char ω = q.val
  ord : 5 ≤ q.val → (I.site ω).ord = c.ord q (I.site ω).v
  vanish : q = p → ∀ ξ h B u w Δ, InPeriod p ξ h B → 0 ≤ u → w ≤ 1 → 0 < Δ → Δ ≤ (w - u - h * Real.log p) * Real.exp ξ →
    excessUpToDepth (fil c p u) (kf c p B w) (I.site ω).v (Δ * c.ord p (I.site ω).v) = 0
  split : q ∈ F.Good → ∀ (ι : Type) (s : Finset ι) (U : ι → Set (Z.flow F.Λ.G)) (ξ h w a),
    (∀ i ∈ s, MeasurableSet (U i) ∧ ∀ z ∈ U i, (Z.flow F.Λ.G).pos z ∈ Icc ξ (ξ + Real.log q)) → 0 ≤ h → w ∈ Icc (h * Real.log q) 1 → 0 < a →
    ∀ (R : Type) [CompleteLattice R] [GaussianFoundations.RankLattice R] [CompleteSpace R] (r : GaussianFoundations.Flag.Map (L.Sub Unit) R), IsRed (I.site ω).v a r →
      r (fil c p w) ⊓ s.inf (fun i => r (kf c p (lift F.π h (U i)) w)) ≤ r (kf c p (lift F.π h (⋃ i ∈ s, U i)) w)

include t in
theorem ae_fine (q : Nat.Primes) : ∀ᵐ ω ∂𝒲.above q.val, Fine F q ω := by
  have := Tied.arith t
  have d := Tied.drawn t F.five
  filter_upwards [𝒲.ae_above q.val, eventually_imp_distrib_left.2 (Tied.ae_ord (p := q) t I),
    eventually_imp_distrib_left.2 fun e : q = p => (Tied.law t I (e ▸ F.five : 5 ≤ q.val)).quasiMeasurePreserving.ae
      (Eventually.filter_mono (congrArg (fun r => ae (above c r)) e).le (ae_vanish d)),
    eventually_imp_distrib_left.2 fun g : q ∈ F.Good => (Tied.law t I (F.five' g)).quasiMeasurePreserving.ae (ae_split (F.isFrob g) d)]
    with ω a b e f using ⟨a, b, e, f⟩

include t in
theorem exists_conull : ∃ T : Conull 𝒲, ∀ q, ∀ ω ∈ T.set q, Fine F q ω := by
  choose s a m h using fun q => (ae_fine F t q).exists_measurable_mem
  exact ⟨⟨s, m, a, fun i => (h _ _ i).char⟩, h⟩

variable [Layers S] (T : Conull 𝒲) {Ω : Type} (M : ProductSpaceData I Ω)

abbrev preloom : Preloom (F.stage t T) Ω where
  V := L.Sub Unit
  total_eq := FiniteCoverTheory.DivisibilityMarkings.Av.NeutralBundleDegrees.total_eq
  right := M.right
  Left Y := ∃ K, M.left K = Y
  left_top := ⟨⊤, M.left.top⟩
  left_inf := by rintro _ _ ⟨K, rfl⟩ ⟨K', rfl⟩; exact ⟨_, M.emb.embed.inf K K'⟩
  left_sup := by rintro _ _ ⟨K, rfl⟩ ⟨K', rfl⟩; exact ⟨_, M.emb.embed.sup K K'⟩
  indep := by rintro _ ⟨K, rfl⟩; exact M.indep K
  ht := extendedHeight
  ht_top := GaussianFoundations.Flag.eheight_top
  ht_cond := by rintro _ Y ⟨K, rfl⟩; exact M.ht_cond K
  R x Δ := (I.site x.1).Red Δ
  sp x Δ := (I.site x.1).red Δ
  rightAt x Δ := M.rightAt x.1 Δ
  grade x := (I.site x.1).grade_red
  right_stability x := M.right_stability x.1
  indepAt := by rintro q x Δ _ ⟨K, rfl⟩; exact M.indepAt x.1 Δ K
  measurable q Δ Y Y' := ((measurable_meet Δ Y Y').comp I.law_site.measurable).comp measurable_subtype_coe
  antitone x := antitone_meet (I.site x.1)
  det A Δ Y Y' d := by
    refine le_of_eq_of_le (congrArg _ (Finset.sum_congr rfl fun q _ => ?_)) (det I A Y Y' d)
    exact (T.law q).lintegral_comp_emb (.subtype_coe (T.measurableSet q))
      fun ω => .ofReal (Δ * (GaussianFoundations.rk ((I.site ω).red Δ Y ⊓ (I.site ω).red Δ Y') - GaussianFoundations.rk (Y ⊓ Y')))
  sym e := by
    obtain ⟨g, a, b, d, f⟩ := M.sym e
    exact ⟨g, a, by rintro _ ⟨K, rfl⟩; exact b K, d, fun q x => f _⟩
  fil w := M.left (fil c p w)
  left_fil _ := ⟨_, rfl⟩
  ht_fil w := (ht_emb M.emb _).trans (GaussianFoundations.Flag.eheight_eq_zero.2 (neutral_fil p w))
  len_fil m := have := Tied.arith t; (len_grade M.emb.embed.toIsSpec _).trans ((rfl).trans (rk_fil m))
  fil_mono _ _ l := M.left.mono (fil_mono p l)
  ker h U := M.left (c.kernel 1 (lift F.π h U))
  left_ker _ _ := ⟨_, rfl⟩

theorem kf_eq (h U w) : (preloom F t T M).kf h U w = M.left (kf c p (lift F.π h U) w) := (M.emb.embed.inf _ _).symm

theorem curve {K : ℝ → L.Sub Unit} {μ H : ℝ} (a : Antitone K) (r : ∀ u ≥ 0, 1 - μ * u ≤ GaussianFoundations.rk (K u)) (h : ∀ u, extendedHeight (K u) ≤ .ofReal H) :
    (preloom F t T M).Curve (fun u => M.left (K u)) μ H :=
  ⟨fun _ => ⟨_, rfl⟩, fun _ _ l => M.left.mono (a l),
    fun u n => (r u n).trans_eq ((len_grade M.emb.embed.toIsSpec _).trans (rfl)).symm, fun u => (ht_emb M.emb _).trans_le (h u)⟩

variable {F} {q : Nat.Primes} {ω : 𝒲.Place} {Δ : ℝ}

theorem Fine.isRed (f : Fine F q ω) (h : 5 ≤ q.val) (d : 0 < Δ) :
    IsRed (I.site ω).v (Δ * c.ord q (I.site ω).v) (((I.site ω).red Δ).comp M.left) :=
  f.ord h ▸ Cover.isRed (I.site ω) d M.emb

theorem Fine.le (f : Fine F q ω) (h : 5 ≤ q.val) (d : 0 < Δ) {Y Y'} (e : excessUpToDepth Y Y' (I.site ω).v (Δ * c.ord q (I.site ω).v) = 0) :
    (I.site ω).red Δ (M.left Y) ≤ (I.site ω).red Δ (M.left Y') :=
  (f.isRed M h d).le (mul_pos d (f.ord h ▸ (I.site ω).ord_pos)) e

variable (F) [Finite Ω] [Nonempty Ω] {π₀} (ca : Carries X I c π₀) (fine : ∀ q, ∀ ω ∈ T.set q, Fine F q ω)

def compositumStageLattice : StageLattice (F.stage t T) Ω where
  toPreloom := preloom F t T M
  ker_anti o m s n l := M.left.mono ((c.factor 1).K_anti (profile_lift m (fun z i => o.mem z (s i)) n)
    (profile_lift o.measurable o.mem (n.trans l)) (lift_mono s (n.trans l) l))
  len_kf o n m := by
    have := Tied.arith t
    rw [kf_eq, len_grade M.emb.embed.toIsSpec, kappa_eq_volume]
    exact (rk_kf (profile_lift o.measurable o.mem n) m).trans (by rw [mass_lift o.measurable])
  upper {ξ U r η h w s Y C} o pl hr hη hh hw hs le st cap H := by
    obtain ⟨K, flat, lo, g⟩ := F.parameterCondition₂Price.slope o pl hr hη hh hw
    rw [kf_eq] at H ⊢
    obtain ⟨Y', y, z, e⟩ := M.respects ca st cap (GaussianFoundations.Neutral.bdl (neutral_fil p w)) flat le hs fun q u d => by
      rw [← (T.law q).map_eq, (MeasurableEmbedding.subtype_coe (T.measurableSet q)).ae_map_iff]
      exact (H q u d).mono fun x l => l.trans (((I.site x.1).red u).mono (sup_le_sup_right (M.left.mono lo) _))
    exact ⟨Y', y, e, (FiniteCoverTheory.Flags.excess_mono_left z _).trans ((GaussianFoundations.excess_sup_right_le ..).trans
      (((gap_embed M.emb.embed _ _).trans (rfl)).trans_le g))⟩
  plainSubspaceCondition o pl hr := by
    obtain ⟨K, anti, rank, ht, le⟩ := F.parameterCondition₂Price.existsAntitoneFamily o pl hr
    exact ⟨_, curve F t T M anti rank ht, fun u m => M.left.mono (le u m)⟩
  horizontal {q A ε} hq ne cl hε := by
    have := Tied.arith t
    have l := T.law_v t I (F.five' hq)
    obtain ⟨K, neu, anti, rank, le⟩ := Cloth.horizontal (F.isFrob hq) ne (A := (Z.g ⁻¹' A : Set (Z F.Λ.G))) (cl.preimage Z.continuous_g) hε
    have e := l.measureReal_preimage (F.measurable q cl.measurableSet).nullMeasurableSet
    refine ⟨_, curve F t T M anti (fun u n => le_of_eq_of_le (congrArg (fun a => 1 - (a + ε) * u) e) (rank u n))
      fun u => (GaussianFoundations.Flag.eheight_eq_zero.2 (neu u)).trans_le zero_le, fun u m ξ U h w Δ o n hw d b => ?_⟩
    refine (l.quasiMeasurePreserving.ae le).mono fun x g z => ?_
    rw [kf_eq]
    exact (congrArg _ (M.emb.embed.inf _ _).symm).trans_le
      ((fine q _ x.2).le M (F.five' hq) d (g u ξ U h w Δ o.measurable o.mem n hw d b z))
  cross {q} hq := by
    have := Tied.arith t
    refine ((T.law_v t I (F.five' hq)).quasiMeasurePreserving.ae (ae_cross (F.isFrob hq) (Tied.drawn t F.five))).mono
      fun x g ξ U j h h' Δ w o n hw d b => ?_
    rw [kf_eq, kf_eq]
    exact (fine q _ x.2).le M (F.five' hq) d (g ξ U j h h' Δ w o.measurable o.mem n hw d b)
  vanish x {ξ h u v Δ} n u0 v1 d l := by
    rw [kf_eq]
    exact (fine p _ x.2).le M F.five d ((fine p _ x.2).vanish rfl ξ h _ u v Δ
      (inPeriod_lift (Z.measurable_t measurableSet_Ico) (fun _ h => Ico_subset_Icc_self h) n) u0 v1 d l)
  height hh hw := by
    rw [kf_eq]
    exact (ht_emb M.emb _).trans_le (F.parameterCondition₂Price.height hh hw)
  split {ι s U q ξ h w Δ} x hq o n hw d := by
    simp only [kf_eq]
    exact (fine q _ x.2).split hq ι s U ξ h w _ (fun i m => ⟨(o i m).measurable, (o i m).mem⟩) n hw
      (mul_pos d (I.site x.1).ord_pos) _ _ (Cover.isRed (I.site x.1) d M.emb)
  poles o _ dj hr hh hw := by
    obtain ⟨e, me, int, le⟩ := F.parameterCondition₂Price.poles o dj hr hh hw
    have l := T.law_v t I F.five
    refine ⟨fun x => e (I.site x.1).v, me.comp l.measurable, (l.lintegral_comp me.ennreal_ofReal).trans_le int,
      (l.quasiMeasurePreserving.ae le).mono fun x g Δ d => ?_⟩
    simp only [kf_eq]
    exact g Δ d _ _ ((fine p _ x.2).isRed M F.five d)
  meets x {a r h Δ} m _ z hz w hw h' hh := by
    rw [kf_eq, kf_eq]
    exact (fine p _ x.2).le M F.five (hh.1.trans_le hh.2) (m z hz w hw h' hh)

end Weave

theorem Floor.hasLooms [Layers S] (F : Floor c X I k p N) (t : Tied Zn c γ) {π₀} (h : Carries X I c π₀) :
    ∃ T, (F.stage t T).HasLooms :=
  (Weave.exists_conull F t).imp fun T f Ω _ _ => (exists_productSpaceData I Ω).map fun M => Weave.compositumStageLattice F t T M h f

end ShtukaTheory.Positive.Cover

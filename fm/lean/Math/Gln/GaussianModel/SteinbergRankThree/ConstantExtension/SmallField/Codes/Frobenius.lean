import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.SmallField.Codes.Periods
import Gln.GaussianModel.SteinbergRankThree.Shimura.DecompositionGroups.InducedEulerFactors
import Gln.GaussianModel.SteinbergRankThree.Shimura.DecompositionGroups.Transport

noncomputable section
namespace SteinbergRankThree.Constants.Small.Codes
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Motives GaussianFoundations.Places Filter Topology MeasureTheory Decomposition
open Maass.Legs (CoverPoint Restricts exists_restricts)
open Maass.Reduction.Primes (IsOver likely_moved)

variable {Z Z' : Flow} {F : Type} [Field F] [NumberField F]

theorem exists_ind_mul (A : Artin Z F) (χ : Ideles.Class F →ₜ* Circle) :
    ∃ V ∈ 𝓝 (1 : Z), ∀ i, (∀ k : ℤ, i ^ k ∈ V) → ∀ z, ind A (χ ·) (z * i) = ind A (χ ·) z := by
  obtain ⟨U, n, small⟩ := Galois.noSmallSubgroups_of_injective Circle.coeHom continuous_subtype_val Subtype.val_injective
  let φ := χ.comp (hom A)
  obtain ⟨r, pos, sub⟩ := Metric.mem_nhds_iff.1 (A.isOpen_group.isOpenMap_subtype_val.image_mem_nhds ((map_continuous φ).tendsto' 1 1 (map_one φ) n))
  have key i (h : ∀ k : ℤ, i ^ k ∈ Metric.ball 1 r) z : value A (χ ·) (z * i) = value A (χ ·) z := by
    obtain ⟨i, -, rfl⟩ := sub (zpow_one i ▸ h 1)
    have one : φ i = 1 := Subgroup.zpowers_eq_bot.1 <| small _ <| Subgroup.forall_mem_zpowers.2 fun k =>
      map_zpow φ i k ▸ (Subtype.val_injective.mem_set_image (a := (⟨i.1, i.2⟩ : A.group) ^ k) (s := φ ⁻¹' U)).1 (sub (h k))
    have e : z * i ∈ A.group ↔ z ∈ A.group := mul_mem_cancel_right i.2
    by_cases m : z ∈ A.group
    · rw [value, value, dite_eq_left m, dite_eq_left (e.2 m)]
      exact congrArg Subtype.val ((map_mul φ ⟨z, m⟩ i).trans (by rw [one, mul_one]; rfl))
    · rw [value, value, dite_eq_right m, dite_eq_right (mt e.1 m)]
  refine ⟨_, Metric.ball_mem_nhds 1 pos, fun i h z => finsum_congr fun c => ?_⟩
  refine Eq.trans (congrArg (value A (χ ·)) (by group)) (key (c.out⁻¹ * i * c.out⁻¹⁻¹) (fun k => ?_) (c.out⁻¹ * z * c.out))
  rw [conj_zpow, Metric.mem_ball, Crossings.dist_conj]; exact h k

variable {L L' : Lin} [World L] [Sheaves L] [Places L] [Integers.Large L] [World L'] [Sheaves L'] [Places L'] [Integers.Large L'] {Θ : Integers.Theta L}
  {Θ' : Integers.Theta L'} {N : Cover Θ Z} {N' : Cover Θ' Z'} {𝔽 : SmallField N} {j : PartialFieldEmb 𝔽.field L'} {f : Z' →ₜ* Z} (e : Extends 𝔽 N' j f)
  (faithful : Faithful 𝔽) (carries : ∀ᶠ p in cofinite, Carries j (Θ.primes.div p) (Θ'.primes.div p))
include e faithful carries

theorem isEuler {A : Artin Z F} (h : A.IsEuler N) : (A.comap f e.onto e.pos).IsEuler N' := fun χ => by
  obtain ⟨V, n, small⟩ := exists_ind_mul A χ
  obtain ⟨_, _, _, _, ⟨R⟩⟩ := CoversAreCurves.out N'
  let E (p : Nat.Primes) (k : ℕ) : Set Z :=
    {z | Real.log p * ind A (χ ·) z = ∑ x ∈ HeckeCharacters₂.powers F (p ^ k), Real.log (Ideles.pnorm x.1) * Decomposition.euler χ x.1 ^ (x.2 : ℕ)}
  have closed p k : IsClosed (E p k) := isClosed_eq ((continuous_ind A (by fun_prop)).const_mul _) continuous_const
  have := likely_periods e faithful carries (C := fun p => ⋂ k > 0, (· ^ k) ⁻¹' E p k) (fun p => isClosed_biInter fun k _ => (closed p k).preimage (continuous_pow k))
    (by
      filter_upwards [tendsto_fst_likely.eventually (h χ), likely_moved Θ] with x h moved w m l
      exact Set.mem_iInter₂.2 fun k pos => h (.place N x.2) ⟨moved, w, m, l⟩ k pos _ ((CoverPoint.place N x.2).periods.pow_mem m k) (by simp [l])) n
  filter_upwards [exists_of_likely (this.and ((likely_moved Θ').and N'.exists_period))] with p ⟨v, ⟨w, m, near⟩, moved, per⟩ Ω _ x o k pos z mem l
  rw [ind_comap]
  refine Measure.support_subset_of_isClosed ((closed p k).preimage (map_continuous f)) ?_ (mem_support R (hasLength o p.2) pos mem l)
  filter_upwards [ae_periods R (hasLength (x := .place N' v) ⟨moved, per⟩ p.2) pos p.2]
  rintro _ ⟨g, u, per, l, rfl⟩
  refine Eq.trans ?_ (Set.mem_iInter₂.1 m k pos)
  rw [map_mul, map_mul, map_inv, ind_conj, ← small _ (near k u per l) (w ^ k), mul_inv_cancel_left]

theorem fields {M : Cover Θ (.prod GalQ)} (t : TrueFrobenius M) (le : M.field ≤ N.field) :
    ∃ M' : Cover Θ' (.prod GalQ), TrueFrobenius M' ∧ M'.field ≤ N'.field := by
  obtain ⟨g, r⟩ := exists_restricts N M le
  have pos z := (r.pos_eq _).trans (e.pos z)
  let q : Z'.Hom (.prod GalQ) := ⟨g.comp f, r.surjective.comp e.onto, pos, fun t => Flow.prod_ext ((pos _).trans (by simp)) <| by
    simpa using! TotallyDisconnectedSpace.eq_of_continuous (fun t => Flow.snd GalQ (g (f (Z'.real t)))) (by fun_prop) t 0⟩
  obtain ⟨M', mem, act⟩ := N'.exists_quotient q
  have r' : Restricts N' M' q.1 := ⟨fun _ _ _ m => (mem.1 m).1, q.surjective, q.pos_map, act⟩
  refine ⟨M', fun U n => ?_, r'.le⟩
  obtain ⟨H, le⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_interior (mem_interior_iff_mem_nhds.2 n)
  let φ := (Flow.snd GalQ).comp g
  have := QuotientGroup.discreteTopology (N := H.toSubgroup) H.isOpen'
  filter_upwards [likely_periods e faithful carries (C := fun p => (fun w => (φ w : GalQ ⧸ H.toSubgroup)) ⁻¹' (QuotientGroup.mk '' {σ | IsFrobenius p σ}))
    (fun p => (isClosed_discrete _).preimage (by fun_prop))
    ((t _ H.toOpenSubgroup.mem_nhds_one).mono fun x ⟨σ, frob, h⟩ w m l =>
      ⟨σ, frob, QuotientGroup.eq.2 (h _ ((map_periods r (.place N x.2)).le ⟨w, m, rfl⟩) ((r.pos_eq w).trans l))⟩)
    ((map_continuous φ).tendsto' 1 1 (map_one φ) H.toOpenSubgroup.mem_nhds_one)] with x ⟨w, ⟨σ, frob, k⟩, h⟩
  refine ⟨σ, frob, fun u m l => interior_subset (le (QuotientGroup.eq.1 (k.trans (QuotientGroup.eq.2 ?_))))⟩
  obtain ⟨u, per, rfl⟩ := (map_periods r' (.place N' x.2)).ge m
  simpa using! h 1 u per (((pos u).symm.trans l).trans (by simp)) 1

end SteinbergRankThree.Constants.Small.Codes

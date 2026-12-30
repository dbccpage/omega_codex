import Gln.Reciprocity.FontaineMazur.Automorphy.HasseWeil.SerreGammaFactor.HodgeTate.Defs
import Gln.Reciprocity.FontaineMazur.Automorphy.HasseWeil.SerreGammaFactor.HodgeTate.Periods
import Gln.Reciprocity.FontaineMazur.Local.HodgeTate.Polygon
import Gln.Reciprocity.FontaineMazur.Local.Periods.Finite
import Gln.Reciprocity.FontaineMazur.Character.Pole.TateMultiplicity
import Gln.Reciprocity.FontaineMazur.Character.Reduction.Trace
import Gln.Reciprocity.FontaineMazur.WittVectors.IdealsOverAlgebraicClosure

noncomputable section

open Filter Topology Matrix PeriodRingTheory FontaineMazurTheory.Local.Hodge
open FontaineMazurTheory.DeRham.Kummer (action decomposition decomposition_apply)
open FontaineMazurTheory.Traces.Galois (inclusion)
open FontaineMazurTheory.Character.Euler (extendedTrace)

namespace FontaineMazurTheory.Automorphy.Serre.Tate

theorem nonarchimedean_gal {K L : Type} [Field K] [Field L] [Algebra K L] : NonarchimedeanGroup Gal(L/K) :=
  ⟨fun U near => have ⟨E, _, sub⟩ := (krullTopology_mem_nhds_one_iff K L U).1 near; ⟨⟨E.fixingSubgroup, E.fixingSubgroup_isOpen⟩, sub⟩⟩

attribute [local instance] nonarchimedean_gal

theorem continuous_of_unitBall {K L : Type} [NormedField K] [NontriviallyNormedField L] (f : K ≃+* L) (ball : ∀ x, ‖x‖ ≤ 1 → ‖f x‖ ≤ 1) :
    Continuous f := Metric.continuous_iff.2 fun b ε pos => by
  obtain ⟨y, pos, lt⟩ := f.surjective.exists.1 (NormedField.exists_norm_lt L pos)
  refine ⟨‖y‖, by simpa using pos, fun a near => lt_of_le_of_lt ?_ lt⟩
  have := ball ((a - b) / y) (by rw [norm_div, ← dist_eq_norm]; exact div_le_one_of_le₀ near.le (norm_nonneg _))
  rwa [map_div₀, norm_div, div_le_one pos, map_sub, ← dist_eq_norm] at this

theorem eq_of_countP {h h' : Multiset ℕ} (eq : ∀ i, h.countP (i ≤ ·) = h'.countP (i ≤ ·)) : h = h' := Multiset.ext' fun i => by
  have step (h : Multiset ℕ) : h.countP (i ≤ ·) = h.count i + h.countP (i + 1 ≤ ·) := by
    induction h using Multiset.induction with
    | empty => rfl
    | cons a h ih => simp only [Multiset.countP_cons, Multiset.count_cons, ih]; split_ifs <;> omega
  simpa only [step, eq (i + 1), add_left_inj] using eq i

variable {ℓ r w : ℕ} [Fact ℓ.Prime]

local notation "𝒪" => DeRham.Kummer.PadicAlgClosureIntegers₄ ℓ
local notation "𝐂" => CompletedAlgebraicClosure (PadicInt ℓ) (Padic ℓ)
local notation "𝕜" => PadicAlgCl ℓ

variable (ℓ) in
def tateCharacter : GalK ℚ_[ℓ] →* 𝐂 := ((toC ℤ_[ℓ] ℚ_[ℓ]).comp ((algebraMap ℚ_[ℓ] 𝕜).comp PadicInt.Coe.ringHom)).toMonoidHom.comp
  ((Units.coeHom _).comp ((cyclotomicCharacter 𝕜 ℓ).comp (MulSemiringAction.toRingAut (GalK ℚ_[ℓ]) 𝕜))⁻¹)

theorem tateCharacter_apply (g : GalK ℚ_[ℓ]) :
    tateCharacter ℓ g = toC ℤ_[ℓ] ℚ_[ℓ] (algebraMap ℚ_[ℓ] 𝕜 (PadicInt.Coe.ringHom ((cyclotomicCharacter 𝕜 ℓ g.toRingEquiv)⁻¹).val)) := rfl

variable (ℓ) in
theorem exists_toComplex : ∃ f : 𝐂 →+* ℂ_[ℓ], (∀ x, f (toC ℤ_[ℓ] ℚ_[ℓ] x) = algebraMap 𝕜 ℂ_[ℓ] x) ∧
    ∀ (g : GalK ℚ_[ℓ]) c, f (g • c) = UniformSpace.Completion.map (α := 𝕜) (β := 𝕜) g (f c) := by
  have cont := continuous_of_unitBall (L := 𝕜) (WithAbs.equiv (av ℤ_[ℓ] ℚ_[ℓ])) fun _ le => Witt.isIntegral_iff_norm_le.1 ((absValue_le_one_iff_isIntegral ℤ_[ℓ] ℚ_[ℓ]).1 le)
  obtain ⟨f, cont, eq⟩ : ∃ f : 𝐂 →+* ℂ_[ℓ], Continuous f ∧ ∀ x, f (toC ℤ_[ℓ] ℚ_[ℓ] x) = algebraMap 𝕜 ℂ_[ℓ] x :=
    ⟨UniformSpace.Completion.mapRingHom (WithAbs.equiv (av ℤ_[ℓ] ℚ_[ℓ])).toRingHom cont, UniformSpace.Completion.continuous_map,
      fun x => UniformSpace.Completion.mapRingHom_coe (f := (WithAbs.equiv (av ℤ_[ℓ] ℚ_[ℓ])).toRingHom) cont (WithAbs.toAbs _ x)⟩
  refine ⟨f, eq, fun g c => (denseRange_toCompletion ℤ_[ℓ] ℚ_[ℓ]).induction_on c (isClosed_eq
    (cont.comp (AddMonoidHomClass.isometry_of_norm (MulSemiringAction.toRingHom _ 𝐂 g) (norm_gal g)).continuous)
    (UniformSpace.Completion.continuous_map.comp cont)) fun x => ?_⟩
  rw [smul_toCompletion, eq, eq]
  exact (UniformSpace.Completion.map_coe (AddMonoidHomClass.isometry_of_norm g fun x : 𝕜 => (spectralNorm_eq_of_equiv g x).symm).uniformContinuous x).symm

theorem Splits.hasTateWeights {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] {ρ : Gal(Ω/F) →* GL (Fin r) 𝕜} {e : Ω →+* 𝕜} {a : Fin r → ℤ}
    {s : GalK ℚ_[ℓ] → Gal(Ω/F)} (splits : Splits (tateCharacter ℓ) (fun g => (ρ (s g)).val.map (toC ℤ_[ℓ] ℚ_[ℓ])) a)
    (restricts : ∀ᶠ g in 𝓝 1, ∀ y, e (s g y) = g (e y)) (nonneg : ∀ j, 0 ≤ a j) : HasTateWeights ρ e ((Finset.univ.val.map a).map Int.toNat) := by
  obtain ⟨f, eq, act⟩ := exists_toComplex ℓ
  obtain ⟨x, near⟩ := splits.exists_basis f _ act
  refine ⟨x, fun j => (a j).toNat, (Multiset.map_map Int.toNat a _).symm, ?_⟩
  filter_upwards [near, restricts] with g eigen restricts
  rw [Matrix.map_map, show f ∘ toC ℤ_[ℓ] ℚ_[ℓ] = algebraMap 𝕜 ℂ_[ℓ] from funext eq, tateCharacter_apply, eq, ← IsScalarTower.algebraMap_apply,
    map_units_inv, map_inv₀] at eigen
  exact ⟨s g, restricts, fun j => by rw [← zpow_natCast, Int.toNat_of_nonneg (nonneg j)]; exact eigen j⟩

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] (τ : Gal(Ω/ℚ) → PadicAlgCl ℓ) (e : Ω →+* PadicAlgCl ℓ)

def HasWeightsAt (h : Multiset ℤ) : Prop := HasTraceWeights (tateCharacter ℓ) (fun g => toC ℤ_[ℓ] ℚ_[ℓ] (τ (decomposition e g))) h

variable {τ e}

theorem HasWeightsAt.sum {κ : Type} [Fintype κ] {τ : κ → Gal(Ω/ℚ) → 𝕜} {h : κ → Multiset ℤ} (w : ∀ x, HasWeightsAt (τ x) e (h x)) :
    HasWeightsAt (∑ x, τ x) e (∑ x, h x) :=
  (HasTraceWeights.sum w).congr (.of_forall fun g => by rw [Finset.sum_apply, map_sum])

theorem hasWeightsAt_comp {b : Gal(Ω/ℚ)} {h} : HasWeightsAt τ (e.comp b.toRingHom) h ↔ HasWeightsAt (fun g => τ (b⁻¹ * g * b)) e h := by
  simp only [HasWeightsAt, DeRham.Kummer.decomposition_comp]

variable [IsAlgClosed Ω]

variable (e) in
theorem exists_hasSection : ∃ t, (∀ i, fil ℓ 𝒪 i = .span {t ^ i}) ∧ HasSection (action ℓ) (Polygon.localNorm e) (toB ℓ 𝒪) (thetaP ℓ 𝒪 𝐂)
    (fun g => (deRhamPlusAction ℓ 𝒪 g).toRingHom) t (qp ℓ 𝒪) (emb ℓ ℤ_[ℓ] ℚ_[ℓ]) (toC ℤ_[ℓ] ℚ_[ℓ]) (tateCharacter ℓ) := by
  obtain ⟨t, steps, F⟩ := Polygon.exists_isFontaine e
  refine ⟨t, steps, F, Local.Periods.emb_algebraMap, thetaP_emb, fun g => ?_, fun y => ?_, fun c near => ?_⟩
  · rw [tateCharacter_apply, Character.cyclotomicCharacter_eq_of_comm e (g := (decomposition e g).toRingEquiv) (g' := g.toRingEquiv)
      fun x => (decomposition_apply e g x).symm]
    rfl
  · exact eventually_of_mem ((stabilizer_isOpen_of_isIntegral (K := ℚ_[ℓ]) y).mem_nhds (one_mem _)) fun g fixes =>
      (deRhamPlusAction_embedding g y).trans (congrArg _ fixes)
  · obtain ⟨U, sub⟩ := NonarchimedeanGroup.is_nonarchimedean _ near
    exact (exists_eq_of_fixed ℓ U.toSubgroup U.isOpen (c := c) fun _ m => sub m).imp fun _ => Eq.symm

theorem HasWeightsAt.unique {h h'} (a : HasWeightsAt τ e h) (b : HasWeightsAt τ e h') : h = h' :=
  have ⟨_, _, F⟩ := exists_hasSection e
  F.hasNoPeriod.unique a b

theorem hasWeightsAt_of_jumps {ρ : Gal(Ω/ℚ) →* GL (Fin r) 𝕜} {h} (jumps : HasHodgeTateWeights ρ e h)
    (eff : IsEffective (action ℓ) (toB ℓ 𝒪) fun g => (ρ (decomposition e g)).val) (deRham : Submodule.span (DeRhamPeriods ℓ) (invariants ρ e) = ⊤) :
    HasWeightsAt (fun g => (ρ g).val.trace) e (h.map Nat.cast) := by
  rw [Polygon.invariants_eq] at deRham
  obtain ⟨t, steps, F⟩ := exists_hasSection e
  obtain ⟨h', weights, rank⟩ := F.exists_jumps eff deRham
  obtain rfl : h = h' := eq_of_countP fun i =>
    Nat.cast_injective ((jumps.rank i).symm.trans ((Polygon.rank_hodgeStep ρ (Polygon.invariants_eq e ρ) (steps i)).trans (rank i)))
  exact weights

theorem exists_hasWeightsAt {F : Type} [Field F] [NumberField F] [Algebra F Ω] {ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) 𝕜} (deRham : IsDeRham ρ)
    (i : Ω ≃ₐ[F] AlgebraicClosure F) (e : Ω →+* 𝕜) : ∃ h, HasWeightsAt (extendedTrace (ρ.comp i.autCongr.toMonoidHom)) e h ∧
      ((∀ a ∈ h, 0 ≤ a) → HasTateWeights ρ (e.comp i.symm.toRingHom) (h.map Int.toNat)) := by
  obtain ⟨s, near⟩ : ∃ s : GalK ℚ_[ℓ] → Gal(Ω/F), ∀ᶠ g in 𝓝 1, inclusion Ω F (s g) = decomposition e g :=
    (skolem (P := fun g σ => inclusion Ω F σ = decomposition e g)).1 ((Traces.Galois.eventually_fixes ℚ_[ℓ] (e.comp (algebraMap F Ω))).mono fun g fixes =>
      Traces.Galois.mem_range_inclusion fun x => e.injective ((decomposition_apply e g _).trans (fixes x)))
  have restricts : ∀ᶠ g in 𝓝 1, ∀ y, e.comp i.symm.toRingHom (i.autCongr (s g) y) = g (e.comp i.symm.toRingHom y) := near.mono fun g eq y =>
    (congrArg e ((i.symm_apply_apply _).trans (DFunLike.congr_fun eq (i.symm y)))).trans (decomposition_apply e g _)
  obtain ⟨t, -, E⟩ := exists_hasSection e
  obtain ⟨a, splits⟩ := E.exists_splits (ρ := fun g => (ρ (i.autCongr (s g))).val) (deRham (e.comp i.symm.toRingHom)) fun d mem =>
    restricts.mono fun g eq => mem g _ (action ℓ g).toAlgHom eq (DeRham.Kummer.isLift_action g)
  refine ⟨_, splits.hasTraceWeights.congr (near.mono fun g eq => ?_), fun nonneg =>
    splits.hasTateWeights restricts fun j => nonneg _ (Multiset.mem_map_of_mem a (Finset.mem_univ_val j))⟩
  rw [← eq, Character.Euler.extendedTrace_inclusion]
  exact (AddMonoidHom.map_trace (toC ℤ_[ℓ] ℚ_[ℓ]) _).symm

end FontaineMazurTheory.Automorphy.Serre.Tate

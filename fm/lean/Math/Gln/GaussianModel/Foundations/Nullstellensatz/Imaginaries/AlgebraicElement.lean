import Gln.GaussianModel.Foundations.Nullstellensatz.Imaginaries.Classes

noncomputable section
namespace GaussianFoundations.Nullstellensatz.Imaginaries
open Galois Filter Topology Set

variable {K L Ω : Lin} [Tensor K] [Tensor L] [Tensor Ω] {m : ℕ} {τ : TypeOverField K (SingletonIndex m)}

@[simp] theorem only_eta {Ω : Lin} (B : Family (SingletonIndex m) Ω) : Family.only (B m .mk) = B := by funext n a; cases a; rfl
@[simp] theorem only_mk {Ω : Lin} (X : Ω.Sub (Fin m)) : Family.only X m .mk = X := rfl
theorem only_image (σ : SitedFieldEmbedding L Ω) (X : L.Sub (Fin m)) : Family.only (σ X) = (Family.only X).image σ := only_eta ((Family.only X).image σ)

def usual (π : TypeOverField K (SumIndex (SingletonIndex m) (SingletonIndex m))) : ℝ := π.gap (.var (.inr (.inl .mk))) (.var (.inr (.inr .mk)))

@[simp] theorem onPair_usual (j : SitedFieldEmbedding K Ω) (B B' : Family (SingletonIndex m) Ω) : onPair usual j B B' = dist (B m .mk) (B' m .mk) := Family.gap_type ..

theorem isCompactInvariant_usual (c : ∀ E : Extension K, IsCompact {Y | typeOver E.j (.only Y) = τ}) : IsCompactInvariant τ usual := by
  refine ⟨(TermValueList.continuous_gap ..).continuousOn, by simp, by simp [dist_comm], by simp [dist_triangle], fun ε e0 => ?_⟩
  by_contra! h
  choose E n B t far l using h
  obtain ⟨Ω, _, _, Λ, _⟩ := exists_fUltra (hyperfilter ℕ) fun N => (E N).Ω
  let A k N := B N ⟨min k N, (min_le_right ..).trans_lt (l N)⟩
  have p k r a : Families.supported _ (A k · r a) := (exists_on (A 0 0 r a)).imp fun _ o => ⟨o.1, fun _ => on_of_typeOver ((t ..).trans (t ..).symm) o.2⟩
  obtain ⟨_, -, φ, mono, lim⟩ := (c ⟨Ω, Λ.into fun N => (E N).j⟩).tendsto_subseq (x := fun k => Λ.family (A k) m .mk) fun k => by
    simpa using tendsto_nhds_unique (Λ.tendsto_typeOver (p k) fun N => (E N).j) (tendsto_const_nhds.congr fun _ => (t ..).symm)
  obtain ⟨k, near⟩ := Metric.cauchySeq_iff'.1 lim.cauchySeq ε e0
  refine (near _ k.le_succ).not_ge (ge_of_tendsto (Λ.tendsto_dist (p ..) (p ..)) (Nat.hyperfilter_le_atTop ((eventually_ge_atTop (φ (k + 1))).mono fun N l => ?_)))
  refine le_of_le_of_eq (far N (Fin.ne_of_val_ne ?_)).le (onPair_usual (E N).j (A _ N) (A _ N))
  have := mono k.lt_succ_self; grind

variable [Complete K]

theorem exists_closure (rich : Rich K) : Nonempty (Closure K) :=
  let ⟨L, _, _, i, l, _, ⟨Γ, _, _, _, _, _, ρ, f, e, _⟩, _⟩ := theorem_1 K rich; ⟨⟨L, i⟩, l, Γ, ρ, f, e⟩

theorem corollary93 [Spectral] (sep : UltraproductSeparablyClosed) : CompactConjugatesOfFlatElement := fun K _ _ rich C E m X f c E' Y y Z z => by
  simpa using onPair_eq_zero rich (flatType f) sep (isCompactInvariant_usual c) E' (Above.down ⟨E, _, rfl, rfl⟩ y) (y.trans z.symm)

theorem imaginariesExample : ImaginariesHypothesesNonvacuous := by
  obtain ⟨L, _, _, ρ, f, r⟩ := every_group_occurs Circle
  have rich : Rich ρ.fixed.lin := .of_image ρ.fixed.incl (by convert r; exact ρ.fixed.range_incl)
  obtain ⟨C⟩ := exists_closure rich
  obtain ⟨σ, e⟩ := C.largest.2 L ρ.fixed.incl (by simpa using ρ.isGalois)
  have := mt (f (.exp Real.pi)) Circle.exp_pi_ne_one
  push Not at this; obtain ⟨ι, _, X, n⟩ := this
  have flat := flatExt_of_isGalois rich C.largest.1
  have c {m} (X : C.Ω.Sub (Fin m)) (E : Extension _) : IsCompact {Y | typeOver E.j (.only Y) = typeOver C.j (.only X)} := by
    obtain ⟨M, σ, e, -⟩ := flat.amalgam E.j
    refine (M.j.isometry.isClosedEmbedding.isCompact_preimage (isCompact_range (σ.continuous.comp (C.ρ.continuous X)))).of_isClosed_subset
      (isClosed_eq ((continuous_typeOver _).comp (continuous_pi fun _ => continuous_pi fun ⟨⟩ => continuous_id)) continuous_const) fun Y y => ?_
    obtain ⟨g, t⟩ := exists_twist C.ρ rich C.fixed (j := σ) (j' := .id _) (B := .only (M.j Y)) (B' := .only X) (by rwa [e, only_image, typeOver_image])
    exact ⟨g⁻¹, (Family.eq_of_type t (e := .var (.inl (C.ρ g⁻¹ X))) (e' := .var (.inr .mk))).2 (C.ρ.apply_inv_apply)⟩
  refine ⟨_, _, inferInstance, C, ⟨_, .id _⟩, _, σ (toFin X), σ.comp (ρ (.exp Real.pi)) (toFin X), usual, rich, FlatTheory.family _ flat, c _,
    isCompactInvariant_usual (c _), ?_, by simpa [toFin_inj] using n.symm⟩
  change typeOver C.j _ = typeOver C.j _
  rw [only_image, only_image σ, ← e, typeOver_image, ← typeOver_image (σ.comp (ρ (.exp Real.pi))) ρ.fixed.incl]
  exact congrArg₂ _ (SitedFieldEmbedding.ext fun _ _ Y => congrArg (σ ·) (ρ.fixed_apply.1 (ρ.fixed.incl_mem Y) _).symm) rfl

end GaussianFoundations.Nullstellensatz.Imaginaries

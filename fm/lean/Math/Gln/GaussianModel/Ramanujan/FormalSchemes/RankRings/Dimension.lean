import Gln.GaussianModel.Ramanujan.FormalSchemes.RankRings.DimensionConstructionCost
import Gln.GaussianModel.Ramanujan.FormalSchemes.RankRings.Coherent

namespace RamanujanBound.Formal
open Module Submodule Function ENNReal Rank

variable {R M N P ι κ : Type*} [Ring R] [AddCommGroup M] [AddCommGroup N] [AddCommGroup P] [Module R M] [Module R N] [Module R P] [RankRing R]

theorem dim_quotient_add (A : Submodule R M) : dim R (M ⧸ A) + dim R A = dim R M := by
  rw [dim_of_exact (LinearMap.exact_subtype_mkQ A) A.injective_subtype A.mkQ_surjective, add_comm]

theorem dim_le_of_injective (f : M →ₗ[R] N) (h : Injective f) : dim R M ≤ dim R N := dim_le_of_semilinear_injective surjective_id (fun _ => rfl) f h
theorem dim_le_of_surjective (f : M →ₗ[R] N) (h : Surjective f) : dim R N ≤ dim R M := dim_le_of_semilinear_surjective (fun _ => rfl) f h
theorem dim_congr (e : M ≃ₗ[R] N) : dim R M = dim R N := (dim_le_of_injective _ e.injective).antisymm (dim_le_of_surjective _ e.surjective)

@[simp] theorem dim_of_subsingleton [Subsingleton M] : dim R M = 0 :=
  dim_def.trans (iSup_eq_zero.2 fun _ => cost_dimIncrements_eq_zero fun _ _ => Subsingleton.elim ..)

theorem dim_submodule_le (A : Submodule R M) : dim R A ≤ dim R M := dim_le_of_injective _ A.injective_subtype
theorem dim_quotient_le (A : Submodule R M) : dim R (M ⧸ A) ≤ dim R M := dim_le_of_surjective _ A.mkQ_surjective
@[simp] theorem dim_top : dim R (⊤ : Submodule R M) = dim R M := dim_congr topEquiv
theorem dim_mono {A B : Submodule R M} (h : A ≤ B) : dim R A ≤ dim R B := dim_le_of_injective _ (inclusion_injective h)

theorem dim_range_add_ker (f : M →ₗ[R] N) : dim R f.range + dim R f.ker = dim R M := by rw [← dim_congr f.quotKerEquivRange, dim_quotient_add]

theorem dim_map_of_injective {f : M →ₗ[R] N} (h : Injective f) (A : Submodule R M) : dim R (A.map f) = dim R A :=
  dim_congr (equivMapOfInjective f h A).symm

theorem dim_map_add (f : M →ₗ[R] N) (A : Submodule R M) : dim R (A.map f) + dim R ↥(A ⊓ f.ker) = dim R A := by
  rw [← dim_range_add_ker (f ∘ₗ A.subtype), LinearMap.range_comp, range_subtype, LinearMap.ker_comp, ← map_comap_subtype,
    dim_map_of_injective A.injective_subtype]

theorem dim_map_le (f : M →ₗ[R] N) (A : Submodule R M) : dim R (A.map f) ≤ dim R A := le_self_add.trans (dim_map_add f A).le
theorem dim_range_le (f : M →ₗ[R] N) : dim R f.range ≤ dim R M := dim_le_of_surjective _ f.surjective_rangeRestrict

theorem dim_le_of_exact {f : M →ₗ[R] N} {g : N →ₗ[R] P} (h : g.ker ≤ f.range) : dim R N ≤ dim R M + dim R P := by
  rw [← dim_range_add_ker g, add_comm]; exact add_le_add ((dim_mono h).trans (dim_range_le f)) (dim_submodule_le _)

theorem dim_sup_add_inf (A B : Submodule R M) : dim R ↥(A ⊔ B) + dim R ↥(A ⊓ B) = dim R A + dim R B := by
  rw [← dim_map_add B.mkQ (A ⊔ B), ← dim_map_add B.mkQ A, ker_mkQ, Submodule.map_sup, mkQ_map_self, sup_bot_eq,
    inf_of_le_right (le_sup_right : B ≤ A ⊔ B), add_right_comm]

theorem dim_sup_le (A B : Submodule R M) : dim R ↥(A ⊔ B) ≤ dim R A + dim R B := le_self_add.trans (dim_sup_add_inf A B).le

@[simp] theorem dim_prod : dim R (M × N) = dim R M + dim R N := dim_of_exact Exact.inl_snd LinearMap.inl_injective LinearMap.snd_surjective

@[simp] theorem dim_pi [Fintype ι] {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] : dim R (∀ i, M i) = ∑ i, dim R (M i) := by
  revert M
  refine Fintype.induction_empty_option (P := fun ι _ => ∀ {M : ι → Type _} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)],
    dim R (∀ i, M i) = ∑ i, dim R (M i)) (fun α β _ e h M _ _ => ?_) (by simp) (fun α _ h M _ _ => ?_) ι
  · let := Fintype.ofEquiv β e.symm
    rw [← dim_congr (LinearEquiv.piCongrLeft R M e), h, ← e.sum_comp]
  · rw [dim_congr (LinearEquiv.piOptionEquivProd R), dim_prod, h, Fintype.sum_option]

theorem dim_eq_iSup_fg (A : Submodule R M) : dim R A = ⨆ (B : Submodule R M) (_ : B.FG) (_ : B ≤ A), dim R B :=
  le_antisymm (dim_le_iff.2 fun l h => le_iSup₂_of_le _ (fg_listSpan₂ l) (le_iSup_of_le h (dim_listSpan_eq_totalDimensionIncrement l).ge)) (iSup₂_le fun _ _ => iSup_le dim_mono)

theorem dim_iSup {A : ι → Submodule R M} (h : Directed (· ≤ ·) A) : dim R ↥(⨆ i, A i) = ⨆ i, dim R (A i) := by
  cases isEmpty_or_nonempty ι
  · rw [iSup_of_empty A]; simp
  refine le_antisymm (dim_le_iff.2 fun l s => ?_) (iSup_le fun i => dim_mono (le_iSup A i))
  obtain ⟨_, ⟨i, rfl⟩, le⟩ := (isCompactElement_iff_le_of_directed_sSup_le _).1 ((fg_iff_compact _).1 (fg_listSpan₂ (R := R) l))
    _ (Set.range_nonempty A) h.directedOn_range s
  exact le_iSup_of_le i ((dim_listSpan_eq_totalDimensionIncrement l).ge.trans (dim_mono le))

theorem dim_span_singleton (a : R) : dim R (R ∙ a) = .ofReal (rk a) := by
  obtain ⟨b, h⟩ := RankRing.regular a
  rw [dim_singleton]
  refine le_antisymm ((cost_addedDimension_le_rank (a := a * b) (by simp [h])).trans (ofReal_le_ofReal (rk_mul_le_left ..))) (le_iInf fun ⟨c, e⟩ => ?_)
  have e : a = c * a := sub_eq_zero.1 e
  exact ofReal_le_ofReal ((congrArg rk e).trans_le (rk_mul_le_left ..))

theorem dim_self : dim R R = .ofReal (rk (1 : R)) := by
  rw [← dim_span_singleton, show (R ∙ (1 : R)) = ⊤ from Ideal.span_singleton_one, dim_top]

theorem dim_span_range_le [Fintype ι] (v : ι → M) : dim R (span R (.range v)) ≤ Fintype.card ι * dim R R := by
  rw [← Fintype.range_linearCombination]; exact (dim_range_le _).trans (by simp)

theorem dim_span_le (s : Finset M) : dim R (span R (s : Set M)) ≤ s.card * dim R R := by
  have := dim_span_range_le (R := R) ((↑) : s → M)
  rwa [Subtype.range_coe_subtype, Fintype.card_coe] at this

@[simp] theorem dim_ne_top [Module.Finite R M] : dim R M ≠ ⊤ := by
  obtain ⟨n, f, s⟩ := Module.Finite.exists_fin' R M
  exact ne_top_of_le_ne_top (by simp [dim_self, mul_eq_top]) (dim_le_of_surjective f s)

theorem dim_eq_zero_iff [Coherent R M] : dim R M = 0 ↔ Subsingleton M := by
  refine ⟨fun h => subsingleton_of_forall_eq 0 fun x => ?_, fun _ => dim_of_subsingleton⟩
  obtain ⟨e, ee, k⟩ := exists_idempotent (fg_ker (LinearMap.toSpanSingleton R M x))
  have k (a : R) : a • x = 0 ↔ ∃ c, c * e = a := (SetLike.ext_iff.1 k a).trans mem_span_singleton
  have : .ofReal (rk (1 - e)) ≤ dim R M := le_trans (le_iInf fun ⟨b, hb⟩ => by
    obtain ⟨c, hc⟩ := (k (1 - b)).1 (by simpa [sub_smul] using hb)
    have : (1 - b) * (1 - e) = 0 := by simp [← hc, mul_sub, mul_assoc, ee]
    rw [sub_mul, one_mul, sub_eq_zero] at this
    exact ofReal_le_ofReal ((congrArg rk this).trans_le (rk_mul_le_left ..))) ((dim_singleton x).ge.trans (dim_submodule_le _))
  rw [h, nonpos_iff_eq_zero, ofReal_eq_zero] at this
  simpa using (k 1).2 ⟨1, by rw [one_mul, sub_eq_zero.1 (rk_eq_zero.1 (this.antisymm (rk_nonneg _)))]⟩

theorem dim_of_basis (b : Basis ι R M) : dim R M = ENat.card ι * dim R R := by
  cases fintypeOrInfinite ι
  · simp [dim_congr b.equivFun]
  by_cases z : dim R R = 0
  · have := dim_eq_zero_iff.1 z
    have := Module.subsingleton R M
    simp
  refine le_antisymm (by simp [z]) ?_
  rw [ENat.card_eq_top_of_infinite, ENat.toENNReal_top, ← iSup_natCast, iSup_mul]
  refine iSup_le fun n => ?_
  have := b.linearIndependent.comp _ (Fin.valEmbedding (n := n).trans (Infinite.natEmbedding ι)).injective
  simpa using dim_le_of_injective _ this.fintypeLinearCombination_injective

theorem eq_of_le_of_dim_le [Coherent R M] {A B : Submodule R M} (a : A.FG) (l : A ≤ B) (h : dim R B ≤ dim R A) : A = B := by
  have := Module.Finite.of_fg a
  have := Coherent.quotient a
  rw [← dim_map_add A.mkQ B, ker_mkQ, inf_of_le_right l] at h
  have := (ENNReal.add_le_add_iff_right dim_ne_top).1 (h.trans (zero_add _).ge)
  rw [nonpos_iff_eq_zero, dim_eq_zero_iff, subsingleton_iff_eq_bot, ← LinearMap.le_ker_iff_map, ker_mkQ] at this
  exact l.antisymm this

theorem injective_of_dim_le [FinitePresentation R M] (f : M →ₗ[R] N) (h : dim R M ≤ dim R f.range) : Injective f := by
  rw [← dim_range_add_ker f] at h
  have := (ENNReal.add_le_add_iff_left dim_ne_top).1 (h.trans (add_zero _).ge)
  rwa [nonpos_iff_eq_zero, dim_eq_zero_iff, subsingleton_iff_eq_bot, LinearMap.ker_eq_bot] at this

theorem isRank_range {A : Type*} [Ring A] [FinitePresentation R M] (ρ : A → M →ₗ[R] M) (add : ∀ a b x, ρ (a + b) x = ρ a x + ρ b x)
    (mul : ∀ a b x, ρ b (ρ a x) = ρ (a * b) x) (i : ∀ a, ρ a = 0 → a = 0) : IsRank fun a => (dim R (ρ a).range).toReal where
  pos n := toReal_pos (fun h => n (i _ (by rwa [dim_eq_zero_iff, subsingleton_iff_eq_bot, LinearMap.range_eq_bot] at h))) dim_ne_top
  mul_le_left a b := toReal_mono dim_ne_top <| (dim_map_le (ρ b) _).trans' (dim_mono fun _ ⟨x, e⟩ => ⟨_, ⟨x, rfl⟩, (mul ..).trans e⟩)
  mul_le_right a b := toReal_mono dim_ne_top (dim_mono fun _ ⟨x, e⟩ => ⟨_, (mul ..).trans e⟩)
  add {e f} ee ff ef fe := by
    have z (x) : ρ 0 x = 0 := by simpa using add 0 0 x
    have s : (ρ e).range ⊔ (ρ f).range = (ρ (e + f)).range := by
      refine le_antisymm (sup_le ?_ ?_) ?_ <;> rintro _ ⟨x, rfl⟩
      exacts [⟨ρ e x, by simp [*]⟩, ⟨ρ f x, by simp [*]⟩, add .. ▸ add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩]
    have t : (ρ e).range ⊓ (ρ f).range = ⊥ := eq_bot_iff.2 <| by
      rintro _ ⟨⟨x, rfl⟩, y, h⟩
      simpa [mul, ee, fe, z] using congrArg (ρ e) h.symm
    rw [← toReal_add dim_ne_top dim_ne_top, ← dim_sup_add_inf, s, t]; simp

noncomputable def mrank (w : Matrix ι κ R) : ℝ := (dim R (span R (.range w.row))).toReal

theorem mrank_eq [Fintype ι] (w : Matrix ι κ R) : mrank w = (dim R w.vecMulLinear.range).toReal := by rw [range_vecMulLinear, mrank]

theorem mrank_mul_le_left {μ : Type*} [Finite ι] [Fintype κ] (v : Matrix ι κ R) (w : Matrix κ μ R) : mrank (v * w) ≤ mrank v := by
  have := Fintype.ofFinite ι
  rw [mrank_eq, mrank_eq]
  exact toReal_mono dim_ne_top <|
    (dim_map_le w.vecMulLinear _).trans' (dim_mono fun _ ⟨x, e⟩ => ⟨_, ⟨x, rfl⟩, (Matrix.vecMul_vecMul ..).trans e⟩)

theorem mrank_mul_le_right {μ : Type*} [Fintype κ] (v : Matrix ι κ R) (w : Matrix κ μ R) : mrank (v * w) ≤ mrank w := by
  rw [mrank_eq w]
  exact toReal_mono dim_ne_top (dim_mono (span_le.2 fun _ ⟨i, e⟩ => ⟨v i, e⟩))

noncomputable instance [Fintype ι] [DecidableEq ι] : RankRing (Matrix ι ι R) where
  rk := mrank
  isRank := by
    rw [funext mrank_eq]
    exact isRank_range (fun w : Matrix ι ι R => w.vecMulLinear) (fun _ _ _ => Matrix.vecMul_add ..) (fun _ _ _ => Matrix.vecMul_vecMul ..)
      fun _ => Matrix.toLinearMapRight'.map_eq_zero_iff.1
  regular := exists_matrix_inner_inverse

instance {R : Type*} [Ring R] [IsRankRing R] [Fintype ι] [DecidableEq ι] : IsRankRing (Matrix ι ι R) :=
  letI := IsRankRing.toRankRing R; inferInstance

variable {k : Type*} [Field k] [Module k M]

theorem dim_eq_rank : dim k M = (Module.rank k M).toENat := by
  rw [dim_of_basis (Free.chooseBasis k M), Free.rank_eq_card_chooseBasisIndex, dim_self]; simp [rk, ENat.card]

theorem dim_eq_finrank [FiniteDimensional k M] : dim k M = finrank k M := by rw [dim_eq_rank, ← finrank_eq_rank]; simp [-finrank_eq_rank]

theorem dim_ne_top_iff : dim k M ≠ ⊤ ↔ FiniteDimensional k M := by simp [dim_eq_rank, rank_lt_aleph0_iff]

end RamanujanBound.Formal

import Gln.GaussianModel.Foundations.SlidingFunctions.Systems.Defs

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Systems
open Set Submodule Module
variable {G K K' X I : Type} [Group G] [Field K] [Field K'] {H H' : Subgroup G}

section
variable {f x : G → K} {g : G}

theorem translate_mem (f : G → K) (m : g ∈ H) : (fun σ => f (σ * g)) ∈ translates H f := subset_span ⟨g, m, rfl⟩

theorem self_mem_translates : f ∈ translates H f := by simpa using translate_mem f H.one_mem

theorem translates_mono (l : H ≤ H') : translates H f ≤ translates H' f := span_mono (image_mono l)

theorem translates_le {V : Submodule K (G → K)} : translates H f ≤ V ↔ ∀ g ∈ H, (fun σ => f (σ * g)) ∈ V := span_le.trans image_subset_iff

theorem translate_mem_of_mem (h : x ∈ translates H f) (m : g ∈ H) : (fun σ => x (σ * g)) ∈ translates H f :=
  (translates_le (V := (translates H f).comap (LinearMap.funLeft K K (· * g)))).2 (fun a k => by simpa [← mul_assoc] using! translate_mem f (mul_mem m k)) h

theorem translates_le_of_mem (h : x ∈ translates H f) : translates H x ≤ translates H f := translates_le.2 fun _ => translate_mem_of_mem h

theorem eq_zero_of_mem_translates (h : x ∈ translates H f) (o : ∀ σ ∉ H, f σ = 0) (n : g ∉ H) : x g = 0 :=
  (translates_le (V := (LinearMap.proj g).ker)).2 (fun a k => o _ (mt (H.mul_mem_cancel_right k).1 n)) h

theorem mem_kernel_of_mem_translates (h : x ∈ translates H f) (k : ∀ a ∈ H, a⁻¹ * g * a ∈ kernel f) : g ∈ kernel x := fun σ =>
  (translates_le (V := LinearMap.eqLocus (.proj (σ * g)) (.proj σ : (G → K) →ₗ[K] K))).2 (fun a m => by simpa [mul_assoc] using k a m (σ * a)) h

theorem le_kernel_of_mem_translates {N : Subgroup G} [n : N.Normal] (h : x ∈ translates H f) (l : N ≤ kernel f) : N ≤ kernel x :=
  fun _ m => mem_kernel_of_mem_translates h fun a _ => l (n.conj_mem' _ m a)

theorem continuous_of_mem_translates [TopologicalSpace G] [ContinuousMul G] [TopologicalSpace K] [IsTopologicalRing K] (h : x ∈ translates H f)
    (c : Continuous f) : Continuous x :=
  (translates_le (V := continuousSubmodule G K K)).2 (fun a _ => c.comp (continuous_mul_const a)) h

end

variable (ι : K →+* K') {s : Set (X → K)} {x : X → K} {y : X → K'}

def along : (X → K) →ₛₗ[ι] X → K' where
  toFun x σ := ι (x σ)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

@[simp] theorem along_apply (σ : X) : along ι x σ = ι (x σ) := rfl

theorem span_along (s : Set (X → K)) : span K' (along ι '' span K s) = span K' (along ι '' s) :=
  le_antisymm (span_le.2 (image_span_subset_span _ _)) (span_mono (image_mono subset_span))

theorem comp_mem_span [Algebra K K'] (h : y ∈ span K' (along (algebraMap K K') '' s)) (φ : K' →ₗ[K] K) : φ ∘ y ∈ span K s := by
  induction h using span_induction generalizing φ with
  | mem _ h =>
    obtain ⟨x, m, rfl⟩ := h
    convert smul_mem _ (φ 1) (subset_span (R := K) m)
    ext; simp [Algebra.algebraMap_eq_smul_one, mul_comm]
  | zero => convert zero_mem (span K s); ext; simp
  | add _ _ _ _ h k => convert add_mem (h φ) (k φ); ext; simp
  | smul a _ _ h => exact h (φ ∘ₗ .mulLeft K a)

theorem along_mem_span : along ι x ∈ span K' (along ι '' s) ↔ x ∈ span K s := by
  refine ⟨fun h => ?_, fun h => image_span_subset_span _ _ ⟨x, h, rfl⟩⟩
  let _ := ι.toAlgebra
  obtain ⟨φ, e⟩ := (Algebra.linearMap K K').exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 ι.injective)
  convert comp_mem_span h φ
  exact funext fun σ => (LinearMap.congr_fun e _).symm

theorem independent_along {v : I → X → K} : LinearIndependent K' (fun i => along ι (v i)) ↔ LinearIndependent K v := by
  simp only [linearIndependent_iff_notMem_span, ← along_mem_span ι (x := v _), image_image]

theorem rank_along (s : Set (X → K)) : Module.rank K' (span K' (along ι '' s)) = Module.rank K (span K s) := by
  obtain ⟨t, -, e, i⟩ := exists_linearIndependent K s
  have j := (independent_along ι).2 i
  rw [← span_along, ← e, span_along, image_eq_range, rank_span j, rank_span_set i, Cardinal.mk_range_eq _ j.injective]

theorem finrank_along (s : Set (X → K)) : finrank K' (span K' (along ι '' s)) = finrank K (span K s) := congrArg _ (rank_along ι s)

theorem translates_along (f : G → K) : translates H (along ι f) = span K' (along ι '' translates H f) := by
  rw [translates, translates, span_along, image_image]; rfl

theorem finrank_translates_along (f : G → K) : finrank K' (translates H (along ι f)) = finrank K (translates H f) := by
  rw [translates_along, finrank_along, span_eq]

theorem mem_span_along [Algebra K K'] {t : Set (X → K)} (h : y ∈ span K' (along (algebraMap K K') '' s)) (k : ∀ φ : K' →ₗ[K] K, φ ∘ y ∈ t) :
    y ∈ span K' (along (algebraMap K K') '' t) := by
  classical
  let b := Basis.ofVectorSpace K K'
  obtain ⟨n, a, x, e⟩ := mem_span_set'.1 h
  convert sum_mem (t := Finset.univ.biUnion fun i => (b.repr (a i)).support) fun i _ =>
    smul_mem (span K' (along (algebraMap K K') '' t)) (b i) (subset_span ⟨_, k (b.coord i), rfl⟩)
  ext σ
  rw [← b.linearCombination_repr (y σ), Finsupp.linearCombination_apply, Finset.sum_apply]
  refine (Finsupp.sum_of_support_subset _ (fun i m => ?_) _ (by simp)).trans (Finset.sum_congr rfl (by simp [Algebra.smul_def, mul_comm]))
  contrapose m
  choose z _ c using fun i => (x i).2
  simp only [Finset.mem_biUnion, Finset.mem_univ, Finsupp.mem_support_iff, true_and, not_exists, not_not] at m
  simp [← e, ← c, mul_comm (a _), ← Algebra.smul_def, m]

theorem inf_classes_along (f : G → K) : translates H' (along ι f) ⊓ classes K' H = span K' (along ι '' ↑(translates H' f ⊓ classes K H)) := by
  let _ := ι.toAlgebra
  rw [translates_along]
  refine le_antisymm (fun y ⟨h, a, b⟩ => mem_span_along h fun φ => ⟨by simpa using comp_mem_span h φ, fun σ m => by simp [a σ m],
    fun g m σ => congrArg φ (b g m σ)⟩) (span_le.2 ?_)
  rintro _ ⟨x, ⟨h, a, b⟩, rfl⟩
  exact ⟨subset_span ⟨x, h, rfl⟩, fun σ m => by simp [a σ m], fun g m σ => congrArg ι (b g m σ)⟩

theorem isClosed_zeros [TopologicalSpace X] [TopologicalSpace K] [IsTopologicalRing K] [T2Space K] (h : y ∈ span K' (along ι '' {x | Continuous x})) :
    IsClosed {σ | y σ = 0} := by
  let _ := ι.toAlgebra
  simp only [← forall_dual_apply_eq_zero_iff K (y _), ofPred_forall]
  exact isClosed_iInter fun φ => isClosed_eq ((span_le (p := continuousSubmodule X K K)).2 le_rfl (comp_mem_span h φ)) continuous_const

open Cardinal in
instance instNonemptyRingHomPadicComplex {ℓ : ℕ} [Fact ℓ.Prime] : Nonempty (ℚ_[ℓ] →+* ℂ) := by
  have a : #ℚ_[ℓ] ≤ 𝔠 := mk_quotient_le.trans ((mk_subtype_le _).trans (by simp))
  have b : #(PadicAlgCl ℓ) = 𝔠 := le_antisymm ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[ℓ] _).trans (max_le a aleph0_le_continuum))
    ((continuum_le_cardinal_of_nontriviallyNormedField ℚ_[ℓ]).trans (mk_le_of_injective (algebraMap ℚ_[ℓ] _).injective))
  obtain ⟨e⟩ := IsAlgClosed.ringEquiv_of_equiv_of_charZero (K := PadicAlgCl ℓ) (L := ℂ) (b ▸ aleph0_lt_continuum) (Cardinal.eq.1 (by simp [b]))
  exact ⟨e.toRingHom.comp (algebraMap ..)⟩

end GaussianFoundations.SlidingFunctions.Systems

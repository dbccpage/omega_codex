import Gln.GaussianModel.MaassForms.Variety.Hull.Basic

namespace Maass
open GaussianFoundations GaussianFoundations.Galois Lin.Sub

variable {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] {k F : SubField Ω} {k' F' : SubField Ω'} {Λ : ℝ}

section
variable {ι : Type} [Finite ι] {N A : Ω.Sub ι}

theorem unnormalisedHull_point_le (x : PPoint F Ω') (le : k ≤ F) (into : ∀ K : Ω.Sub ι, k K → k' (x K)) (n : F N) (a : F A) (l : 0 ≤ Λ) :
    rawHull k' Λ (x N) (x A) ≤ rawHull k Λ N A :=
  le_rawHull fun K m => (rawHull_le l (into K m)).trans (add_le_add (x.exc_value_le₂ n (le m)) (mul_le_mul_of_nonneg_left (x.exc_value_le₂ (le m) a) l))

theorem unnormalisedHull_emb (σ : PartialFieldEmb F Ω') (le : k ≤ F) (onto : ∀ K' : Ω'.Sub ι, k' K' ↔ ∃ K, k K ∧ σ K = K') (n : F N) (a : F A) (Λ : ℝ) :
    rawHull k' Λ (σ N) (σ A) = rawHull k Λ N A :=
  (Function.Surjective.iInf_congr (fun K : {K : Ω.Sub ι // k K} => (⟨σ K.1, (onto _).2 ⟨_, K.2, rfl⟩⟩ : {K : Ω'.Sub ι // k' K}))
    (fun K' => let ⟨K, m, e⟩ := (onto _).1 K'.2; ⟨⟨K, m⟩, Subtype.ext e⟩) fun K => by simp [σ.exc_apply_apply n (le K.2), σ.exc_apply_apply (le K.2) a]).symm

end

namespace Sys
variable {X Y : Sys Ω} (x : PPoint F Ω') (σ : PartialFieldEmb F Ω')

@[simp] protected theorem map_one : (1 : Sys Ω).map x = 1 := by simp [one_def, map_sys x F.top F.bot]

protected theorem map_mul (le : k ≤ F) (h : X.Over k F) (h' : Y.Over k F) : (X * Y).map x = X.map x * Y.map x := by
  obtain ⟨N, A, N', A', S, -, n, a, n', a', rfl, rfl⟩ := exists_pair X Y
  obtain ⟨p, q, -⟩ := over_sys.1 (h.mono le le_rfl)
  obtain ⟨p', q', -⟩ := over_sys.1 (h'.mono le le_rfl)
  rw [sys_mul n a n' a', map_sys x p q, map_sys x p' q', map_sys x (F.inf p p') (F.sup q q'), sys_mul (x.on p n) (x.on q a) (x.on p' n') (x.on q' a'),
    x.map_inf_of_indep p p' ⟨S, n, n'⟩, x.map_sup_of_indep q q' ⟨S, a, a'⟩]

protected theorem map_prod {α : Type*} {s : Finset α} {X : α → Sys Ω} (le : k ≤ F) (h : ∀ a ∈ s, (X a).Over k F) :
    (∏ a ∈ s, X a).map x = ∏ a ∈ s, (X a).map x := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ e =>
    rw [Finset.forall_mem_cons] at h
    rw [Finset.prod_cons, Finset.prod_cons, Sys.map_mul x le h.1 (.prod h.2), e h.2]

protected theorem map_pow (le : k ≤ F) (h : X.Over k F) (m : ℕ) : (X ^ m).map x = X.map x ^ m := by
  simpa using Sys.map_prod x (s := .range m) le fun _ _ => h

theorem size_map (le : k ≤ F) (h : X.Over k F) : (X.map x).size = X.size := (size_sys ..).trans (x.rk_eq (le h.source))
theorem rank_map_le (le : k ≤ F) (h : X.Over k F) : (X.map x).rank ≤ X.rank := (rank_sys ..).trans_le (x.exc_value_le₂ (le h.source) h.kernel)

theorem unnormalizedHull_map_le (le : k ≤ F) (into : ∀ K : Ω.Sub Unit, k K → k' (x K)) (h : X.Over k F) (l : 0 ≤ Λ) : (X.map x).raw k' Λ ≤ X.raw k Λ :=
  (raw_sys_eq_unnormalisedHull ..).trans_le (unnormalisedHull_point_le x le into (le h.source) h.kernel l)

theorem rank_map (le : k ≤ F) (h : X.Over k F) : (X.map σ.toPPoint).rank = X.rank := (rank_sys ..).trans (σ.exc_apply_apply (le h.source) h.kernel)

theorem Over.map (h : X.Over k F) (le : k ≤ F) (into : ∀ K : Ω.Sub Unit, k K → k' (σ K)) (into' : ∀ A : Ω.Sub Unit, F A → F' (σ A)) :
    (X.map σ.toPPoint).Over k' F' :=
  over_sys.2 ⟨into _ h.source, into' _ h.kernel, h.pos.trans_eq (σ.exc_apply_apply (le h.source) h.kernel).symm⟩

theorem hull_map (le : k ≤ F) (onto : ∀ K' : Ω'.Sub Unit, k' K' ↔ ∃ K, k K ∧ σ K = K') (h : X.Over k F) (Λ : ℝ) :
    (X.map σ.toPPoint).hull k' Λ = X.hull k Λ :=
  congr($((raw_sys_eq_unnormalisedHull ..).trans (unnormalisedHull_emb σ le onto (le h.source) h.kernel Λ)) / $(rank_map σ le h))

end Sys
end Maass

import Gln.GaussianModel.Ramanujan.Variety.Smooth.RegularLocal.Depth

namespace RamanujanBound.RegularLocal
open IsLocalRing Function
variable {R S : Type} [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S] {l : List R} {J : Ideal R} {f : R →+* S}

inductive Params : List R → Prop
  | nil : Params []
  | snoc {l : List R} {a : R} : Params l → a ∈ maximalIdeal R → a ∉ Ideal.ofList l ⊔ maximalIdeal R ^ 2 → Params (l ++ [a])

theorem Params.mem (h : Params l) : ∀ a ∈ l, a ∈ maximalIdeal R := by
  induction h with
  | nil => simp
  | snoc _ m _ ih => exact List.forall_mem_append.2 ⟨ih, List.forall_mem_singleton.2 m⟩

theorem params_ofFn {n : ℕ} {v : Fin n → R} (m : ∀ i, v i ∈ maximalIdeal R)
    (h : ∀ c : Fin n → R, ∑ i, c i * v i ∈ maximalIdeal R ^ 2 → ∀ i, c i ∈ maximalIdeal R) : Params (.ofFn v) := by
  induction n with
  | zero => simpa using .nil
  | succ n ih =>
    rw [List.ofFn_succ_last]
    refine .snoc (ih (fun _ => m _) fun c hc i => ?_) (m _) fun e => ?_
    · simpa using h (Fin.snoc c 0) (by simpa [Fin.sum_univ_castSucc]) i.castSucc
    obtain ⟨a, ha, b, hb, e⟩ := Submodule.mem_sup.1 e
    obtain ⟨c, rfl⟩ := (Ideal.mem_span_range_iff_exists_fun (v := fun i : Fin n => v i.castSucc) (x := a)).1 (by simpa [Ideal.ofList, Set.range] using ha)
    simpa using h (Fin.snoc c (-1)) (by simpa [Fin.sum_univ_castSucc, ← e]) (.last n)

theorem Params.inf_le (h : Params l) : .ofList l ⊓ maximalIdeal R ^ 2 ≤ maximalIdeal R * .ofList l := by
  induction h with
  | nil => simp
  | @snoc l a _ m n ih =>
    rw [ofList_snoc]
    rintro z ⟨hz, sq⟩
    obtain ⟨b, hb, c, hc, rfl⟩ := Submodule.mem_sup.1 hz
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hc
    have mc : c ∈ maximalIdeal R := fun u => n <| (Ideal.unit_mul_mem_iff_mem _ u).1 <|
      (Ideal.add_mem_iff_right _ (Ideal.mem_sup_left hb)).1 (Ideal.mem_sup_right sq)
    refine add_mem (Ideal.mul_mono_right le_sup_left (ih ⟨hb, (Ideal.add_mem_iff_left _ ?_).1 sq⟩))
      (Ideal.mul_mem_mul mc (Ideal.mem_sup_right (Ideal.mem_span_singleton_self a)))
    rw [pow_two]; exact Ideal.mul_mem_mul mc m

theorem isLocalRing_quotient (h : J ≤ maximalIdeal R) : IsLocalRing (R ⧸ J) :=
  have : Nontrivial (R ⧸ J) := Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top h)
  .of_surjective' _ Ideal.Quotient.mk_surjective

variable (J) in
theorem le_of_quotient [Nontrivial (R ⧸ J)] : J ≤ maximalIdeal R := le_maximalIdeal (Ideal.Quotient.nontrivial_iff.1 ‹_›)

variable (R) in
noncomputable abbrev embeddingDimension : ℕ := (maximalIdeal R).spanFinrank

theorem embeddingDim_le_card {s : Finset R} (h : .span s = maximalIdeal R) : embeddingDimension R ≤ s.card := by
  rw [embeddingDimension, ← h, ← Set.ncard_coe_finset]
  exact Submodule.spanFinrank_span_le_ncard_of_finite s.finite_toSet

theorem exists_lift [IsNoetherianRing S] (hf : Surjective f) : ∃ s : Finset R, s.card ≤ embeddingDimension S ∧ .span s ⊔ RingHom.ker f = maximalIdeal R := by
  classical
  obtain ⟨s, c, e⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank (IsNoetherian.noetherian (maximalIdeal S))
  refine ⟨s.image (surjInv hf), Finset.card_image_le.trans c.le, ?_⟩
  have : (Ideal.span (s.image (surjInv hf) : Set R)).map f = maximalIdeal S := by
    simpa [Ideal.map_span, Set.image_image, surjInv_eq] using e
  rw [← Ideal.comap_map_of_surjective' f hf, this]
  exact eq_maximalIdeal (Ideal.comap_isMaximal_of_surjective f hf)

variable [IsNoetherianRing R]

theorem embeddingDim_eq_zero_iff : embeddingDimension R = 0 ↔ maximalIdeal R = ⊥ := Submodule.spanFinrank_eq_zero_iff_eq_bot (IsNoetherian.noetherian _)

theorem embeddingDim_lt_of_surjective (hf : Surjective f) {x : R} (h : f x = 0) (n : x ∉ maximalIdeal R ^ 2) : embeddingDimension S < embeddingDimension R := by
  classical
  obtain ⟨s, c, e⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank (IsNoetherian.noetherian (maximalIdeal R))
  obtain ⟨u, -, rfl⟩ := Submodule.mem_span_finset.1 (e.ge (show x ∈ maximalIdeal R from fun u => (u.map f).ne_zero h))
  obtain ⟨a, ha, hu⟩ : ∃ a ∈ s, IsUnit (u a) := by
    contrapose! n
    rw [pow_two]
    exact sum_mem fun a ha => Ideal.mul_mem_mul (n a ha) (e.le (Submodule.subset_span ha))
  refine (embeddingDim_le_card (s := (s.erase a).image f) ?_).trans_lt (Finset.card_image_le.trans_lt ((Finset.card_erase_lt_of_mem ha).trans_eq c))
  rw [← map_maximalIdeal_of_surjective f hf, ← e, Finset.coe_image, ← Ideal.map_span]
  refine le_antisymm (Ideal.map_mono (Ideal.span_mono (by simp))) (Ideal.map_le_iff_le_comap.2 (Ideal.span_le.2 fun b hb => ?_))
  obtain rfl | ne := eq_or_ne b a
  · refine (Ideal.unit_mul_mem_iff_mem _ hu).1 ((Ideal.add_mem_iff_left _ (b := ∑ c ∈ s.erase b, u c • c) ?_).1 ?_)
    · exact Ideal.le_comap_map (sum_mem fun c hc => Ideal.mul_mem_left _ _ (Ideal.subset_span hc))
    · rw [← smul_eq_mul, Finset.add_sum_erase s (fun c => u c • c) ha, Ideal.mem_comap, h]; exact zero_mem _
  · exact Ideal.le_comap_map (Ideal.subset_span (Finset.mem_erase.2 ⟨ne, hb⟩))

theorem exists_notMem (n : maximalIdeal R ≠ ⊥) {s : Set (Ideal R)} (fin : s.Finite) (p : ∀ P ∈ s, P.IsPrime) (m : maximalIdeal R ∉ s) :
    ∃ x ∈ maximalIdeal R, x ∉ maximalIdeal R ^ 2 ∧ ∀ P ∈ s, x ∉ P := by
  by_contra! c
  obtain ⟨P, rfl | hP, le⟩ := (Ideal.subset_union_prime_finite (fin.insert (maximalIdeal R ^ 2)) (f := id) (maximalIdeal R ^ 2) ⊥
    (fun P h n _ => p P (h.resolve_left n)) (I := maximalIdeal R)).1 fun x hx => by simpa using or_iff_not_imp_left.2 (c x hx)
  · exact n (le_bot_iff.1 (nakayama (by simpa [pow_two] using le)))
  · exact m (le_antisymm (le_maximalIdeal (p P hP).ne_top) le ▸ hP)

theorem exists_params_le {ι : Type*} (v : ι → R) (e : .span (.range v) = J) (m : J ≤ maximalIdeal R) :
    ∃ l : List ι, Params (l.map v) ∧ .ofList (l.map v) ≤ J ∧ J ≤ .ofList (l.map v) ⊔ maximalIdeal R ^ 2 := by
  subst e
  obtain ⟨_, ⟨l, p, rfl⟩, max⟩ := set_has_maximal_iff_noetherian.2 ‹_› {I : Ideal R | ∃ l : List ι, Params (l.map v) ∧ .ofList (l.map v) = I}
    ⟨_, [], .nil, rfl⟩
  refine ⟨l, p, ofList_le.2 (List.forall_mem_map.2 fun i _ => Ideal.subset_span ⟨i, rfl⟩), Ideal.span_le.2 (Set.range_subset_iff.2 fun i => ?_)⟩
  refine by_contra fun n => max _ ⟨l ++ [i], by simpa using p.snoc (m (Ideal.subset_span ⟨i, rfl⟩)) n, rfl⟩ ?_
  rw [List.map_append, List.map_singleton, ofList_snoc]
  exact Submodule.lt_sup_iff_notMem.2 fun h => n (Ideal.mem_sup_left h)

end RamanujanBound.RegularLocal

import Gln.Reciprocity.FontaineMazur.Ground.Depth

open Filter Topology

namespace FontaineMazurTheory

variable {Λ : DepthSpace} {δ δ' η η' : Λ} {a b : ℝ} {ι : Type*} {s : Finset ι} {d : ι → Λ}

namespace Depth

theorem eq_of_le_of_size_le (h : δ ≤ η) (h' : size η ≤ size δ) : δ = η := by
  by_contra ne
  have := size_pos (sub_pos.2 (h.lt_of_ne ne))
  rw [size_sub] at this; linarith

theorem pos_of_size_pos (h : 0 ≤ δ) (h' : 0 < size δ) : 0 < δ := h.lt_of_ne (by rintro rfl; simp at h')

theorem smul_inf (h : 0 ≤ a) (δ η : Λ) : a • (δ ⊓ η) = a • δ ⊓ a • η := by
  rcases h.eq_or_lt with rfl | pos
  · simp
  · exact (OrderIso.smulRight pos).map_inf δ η

theorem smul_sup (h : 0 ≤ a) (δ η : Λ) : a • (δ ⊔ η) = a • δ ⊔ a • η := by
  rcases h.eq_or_lt with rfl | pos
  · simp
  · exact (OrderIso.smulRight pos).map_sup δ η

theorem abs_smul (a : ℝ) (δ : Λ) : |a • δ| = |a| • |δ| := by
  have key : ∀ a : ℝ, 0 ≤ a → |a • δ| = a • |δ| := fun a h => by
    change a • δ ⊔ -(a • δ) = a • (δ ⊔ -δ)
    rw [smul_sup h, smul_neg]
  rcases le_total 0 a with h | h
  · rw [key a h, abs_of_nonneg h]
  · rw [abs_of_nonpos h, ← key _ (neg_nonneg.2 h), neg_smul, abs_neg]

theorem min_smul (h : 0 ≤ δ) (a b : ℝ) : min a b • δ = a • δ ⊓ b • δ :=
  Monotone.map_inf (f := fun a : ℝ => a • δ) (fun _ _ le => smul_le_smul_of_nonneg_right le h) a b

theorem max_smul (h : 0 ≤ δ) (a b : ℝ) : max a b • δ = a • δ ⊔ b • δ :=
  Monotone.map_sup (f := fun a : ℝ => a • δ) (fun _ _ le => smul_le_smul_of_nonneg_right le h) a b

theorem inf_add_le (hδ : 0 ≤ δ) (hη : 0 ≤ η) (hη' : 0 ≤ η') : δ ⊓ (η + η') ≤ δ ⊓ η + δ ⊓ η' := by
  rw [inf_add]
  refine le_inf (inf_le_left.trans (le_add_of_nonneg_right (le_inf hδ hη'))) ?_
  rw [add_inf]
  exact inf_le_inf_right _ (le_add_of_nonneg_left hη)

theorem nonneg_left (h : δ ⊓ η = 0) : 0 ≤ δ := h ▸ inf_le_left

theorem nonneg_right (h : δ ⊓ η = 0) : 0 ≤ η := h ▸ inf_le_right

theorem sup_eq_add (h : δ ⊓ η = 0) : δ ⊔ η = δ + η := by rw [← inf_add_sup, h, zero_add]

theorem inf_eq_zero_of_le (h : δ ⊓ η = 0) (hδ : 0 ≤ δ') (hη : 0 ≤ η') (le : δ' ≤ δ) (le' : η' ≤ η) :
    δ' ⊓ η' = 0 := le_antisymm (h ▸ inf_le_inf le le') (le_inf hδ hη)

theorem inf_add_eq_zero (h : δ ⊓ η = 0) (h' : δ ⊓ η' = 0) : δ ⊓ (η + η') = 0 :=
  le_antisymm ((inf_add_le (nonneg_left h) (nonneg_right h) (nonneg_right h')).trans (by rw [h, h', add_zero]))
    (le_inf (nonneg_left h) (add_nonneg (nonneg_right h) (nonneg_right h')))

theorem inf_sum_eq_zero (hδ : 0 ≤ δ) (h : ∀ i ∈ s, δ ⊓ d i = 0) : δ ⊓ ∑ i ∈ s, d i = 0 :=
  Finset.sum_induction d (δ ⊓ · = 0) (fun _ _ => inf_add_eq_zero) (inf_eq_right.2 hδ) h

theorem smul_inf_smul_eq_zero (h : δ ⊓ η = 0) (ha : 0 ≤ a) (hb : 0 ≤ b) : a • δ ⊓ b • η = 0 :=
  inf_eq_zero_of_le (δ := (a + b) • δ) (η := (a + b) • η) (by rw [← smul_inf (by positivity), h, smul_zero])
    (smul_nonneg ha (nonneg_left h)) (smul_nonneg hb (nonneg_right h))
    (smul_le_smul_of_nonneg_right (by linarith) (nonneg_left h))
    (smul_le_smul_of_nonneg_right (by linarith) (nonneg_right h))

structure Apart (s : Finset ι) (d : ι → Λ) : Prop where
  nonneg : ∀ i ∈ s, 0 ≤ d i
  disjoint : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → d i ⊓ d j = 0

theorem Apart.subset {t : Finset ι} (h : Apart s d) (le : t ⊆ s) : Apart t d :=
  ⟨fun i hi => h.1 i (le hi), fun i hi j hj => h.2 i (le hi) j (le hj)⟩

theorem Apart.of_le {d' : ι → Λ} (h : Apart s d) (nonneg : ∀ i ∈ s, 0 ≤ d' i) (le : ∀ i ∈ s, d' i ≤ d i) :
    Apart s d' :=
  ⟨nonneg, fun i hi j hj ne =>
    inf_eq_zero_of_le (h.2 i hi j hj ne) (nonneg i hi) (nonneg j hj) (le i hi) (le j hj)⟩

theorem Apart.smul {f : ι → ℝ} (h : Apart s d) (hf : ∀ i ∈ s, 0 ≤ f i) : Apart s fun i => f i • d i :=
  ⟨fun i hi => smul_nonneg (hf i hi) (h.1 i hi),
    fun i hi j hj ne => smul_inf_smul_eq_zero (h.2 i hi j hj ne) (hf i hi) (hf j hj)⟩

theorem Apart.map {Λ' : DepthSpace} (h : Apart s d) (φ : DepthHom Λ Λ') : Apart s fun i => φ (d i) :=
  ⟨fun i hi => φ.nonneg (h.1 i hi), fun i hi j hj ne => by rw [← InfHomClass.map_inf, h.2 i hi j hj ne, map_zero]⟩

theorem Apart.sum_nonneg (h : Apart s d) : 0 ≤ ∑ i ∈ s, d i := Finset.sum_nonneg h.1

theorem Apart.inf_sum {t : Finset ι} {i : ι} (h : Apart s d) (hi : i ∈ s) (le : t ⊆ s) (not : i ∉ t) :
    d i ⊓ ∑ j ∈ t, d j = 0 :=
  inf_sum_eq_zero (h.1 i hi) fun j hj => h.2 i hi j (le hj) fun e => not (e ▸ hj)

theorem Apart.sum_inf_sum_eq_zero {t t' : Finset ι} (h : Apart s d) (le : t ⊆ s) (le' : t' ⊆ s)
    (disj : Disjoint t t') : (∑ i ∈ t, d i) ⊓ ∑ i ∈ t', d i = 0 :=
  inf_sum_eq_zero (h.subset le).sum_nonneg fun _ hj =>
    (inf_comm ..).trans (h.inf_sum (le' hj) le (Finset.disjoint_right.1 disj hj))

theorem Apart.map_sum {F : Λ → ℝ} (h : Apart s d) (add : ∀ δ η : Λ, δ ⊓ η = 0 → F (δ + η) = F δ + F η) :
    F (∑ i ∈ s, d i) = ∑ i ∈ s, F (d i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using add 0 0 (by simp)
  | cons i s hi ih =>
    rw [Finset.sum_cons, Finset.sum_cons, add _ _ (h.inf_sum (by simp) (Finset.subset_cons hi) hi),
      ih (h.subset (Finset.subset_cons hi))]

theorem Apart.sum_le (h : Apart s d) (hη : 0 ≤ η) (le : ∀ i ∈ s, d i ≤ η) : ∑ i ∈ s, d i ≤ η := by
  induction s using Finset.cons_induction with
  | empty => simpa
  | cons i s hi ih =>
    rw [Finset.sum_cons, ← sup_eq_add (h.inf_sum (by simp) (Finset.subset_cons hi) hi)]
    exact sup_le (le i (by simp)) (ih (h.subset (Finset.subset_cons hi)) fun j hj => le j (by simp [hj]))

theorem Apart.sum_inf_sum (h : Apart s d) (f g : ι → ℝ) :
    (∑ i ∈ s, f i • d i) ⊓ ∑ i ∈ s, g i • d i = ∑ i ∈ s, min (f i) (g i) • d i := by
  rw [← sub_eq_zero, inf_sub]
  simp only [← Finset.sum_sub_distrib, ← sub_smul]
  have hf (i) : 0 ≤ f i - min (f i) (g i) := by simp
  have hg (i) : 0 ≤ g i - min (f i) (g i) := by simp
  refine inf_sum_eq_zero (h.smul fun i _ => hf i).sum_nonneg fun j hj => (inf_comm ..).trans ?_
  refine inf_sum_eq_zero (smul_nonneg (hg j) (h.1 j hj)) fun i hi => ?_
  rcases eq_or_ne j i with rfl | ne
  · rw [← min_smul (h.1 j hj), min_sub_sub_right, min_comm, sub_self, zero_smul]
  · exact smul_inf_smul_eq_zero (h.2 j hj i hi ne) (hg j) (hf i)

end Depth

namespace PrimeDepths

variable (P : PrimeDepths Λ) {s : Finset ℕ} {f : ℕ → ℝ}

theorem pos {p : ℕ} (h : p.Prime) : 0 < P p :=
  Depth.pos_of_size_pos (P.nonneg p) (P.size_eq h ▸ Real.log_pos (by exact_mod_cast h.one_lt))

theorem apart (s : Finset ℕ) : Depth.Apart s P := ⟨fun p _ => P.nonneg p, fun _ _ _ _ => P.disjoint⟩

theorem size_sum_smul (h : ∀ p ∈ s, p.Prime) (f : ℕ → ℝ) :
    size (∑ p ∈ s, f p • P p) = ∑ p ∈ s, f p * Real.log p := by
  rw [size_sum]
  exact Finset.sum_congr rfl fun p hp => by rw [size_smul, P.size_eq (h p hp)]

end PrimeDepths

theorem PlaceDepths.apart {P : PrimeDepths Λ} {K : Type} [Fintype K] {bad : Finset ℕ} {law : ℕ → K → ℝ}
    (V : PlaceDepths P bad law) (s : Finset (ℕ × K)) : Depth.Apart s fun v => V v.1 v.2 := by
  have le (p g) : V p g ≤ P p := by
    by_cases h : p ∈ bad
    · rw [V.eq_zero h]; exact P.nonneg p
    · rw [← V.sum_eq h]; exact Finset.single_le_sum (fun g _ => V.nonneg p g) (Finset.mem_univ g)
  refine ⟨fun _ _ => V.nonneg _ _, ?_⟩
  rintro ⟨p, g⟩ - ⟨q, g'⟩ - ne
  rcases eq_or_ne p q with rfl | ne'
  · exact V.disjoint p (by simpa using ne)
  · exact Depth.inf_eq_zero_of_le (P.disjoint ne') (V.nonneg ..) (V.nonneg ..) (le ..) (le ..)

end FontaineMazurTheory

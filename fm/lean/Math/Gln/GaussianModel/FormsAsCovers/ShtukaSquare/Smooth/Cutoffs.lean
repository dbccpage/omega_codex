import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Smooth.Lengths

noncomputable section
namespace FormsAsCovers.Blur.Diagonal.Square
open Grand GaussianFoundations GaussianFoundations.Laurent Filter Topology Image
open Gens (all)
open scoped ENNReal

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {S : Square L n} {ι : Type} {A : Set (Label n)} {U V : ι → Set (Label n)} {𝔞 𝔟 : Gens S.R}
  {D E : ℝ × ℝ} {σ f : S.R} {χ : ι → S.R} {θ δ ε : ℝ}

theorem nearly_zero : S.Nearly A θ 0 0 := .of_norm norm_zero.le

theorem nearly_sum {s : Finset ι} (h : ∀ i ∈ s, S.Nearly A θ 0 (χ i)) : S.Nearly A θ 0 (∑ i ∈ s, χ i) :=
  Finset.sum_induction _ _ (fun _ _ a b => by simpa using a.add b) nearly_zero h

theorem nearly_iUnion [Finite ι] (h : ∀ i, S.Nearly (U i) θ ε f) : S.Nearly (⋃ i, U i) θ ε f := by
  have := Fintype.ofFinite ι
  simpa using Finset.sup_induction (s := .univ) (f := U) (p := (S.Nearly · θ ε f)) .empty (fun _ a _ b => a.union b) fun i _ => h i

theorem exists_cutoffs [Finite ι] (h : ∀ i, S.Separated 1 (U i) (V i)) :
    ∃ E σ, S.IsDenom E σ ∧ ∀ i, ∃ χ ∈ S.sec E, S.Nearly (U i) 1 0 (σ - χ) ∧ S.Nearly (V i) 1 0 χ := by
  classical
  have := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, ∃ E σ, S.IsDenom E σ ∧ ∀ i ∈ s, ∃ χ ∈ S.sec E, S.Nearly (U i) 1 0 (σ - χ) ∧ S.Nearly (V i) 1 0 χ by simpa using this .univ
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨_, _, .one, by simp⟩
  | insert j s _ i =>
    obtain ⟨E, σ, d, i⟩ := i
    obtain ⟨D, -, f, x, g, y, d'⟩ := h j
    refine ⟨_, _, d.mul d', (Finset.forall_mem_insert ..).2 ⟨⟨_, S.mul_mem d.1 y.1, by simpa [mul_add] using x.2.mul_left (S.poly_mem d.1),
      y.2.mul_left (S.poly_mem d.1)⟩, fun k m => ?_⟩⟩
    obtain ⟨χ, m, a, b⟩ := i k m
    exact ⟨_, S.mul_mem m d'.1, sub_mul σ .. ▸ a.mul_right (S.poly_mem d'.1), b.mul_right (S.poly_mem d'.1)⟩

variable [Fintype ι]

variable (S) in
structure IsPartition (A : Set (Label n)) (U : ι → Set (Label n)) (E : ℝ × ℝ) (σ : S.R) (χ : ι → S.R) : Prop where
  denom : S.IsDenom E σ
  mem (i : ι) : χ i ∈ S.eqns (A \ U i) 1 E
  sum : ∑ i, χ i = σ

theorem exists_partition [Nonempty ι] {W : ι → Set (Label n)} (cover : A ⊆ ⋃ i, W i) (h : ∀ i, S.Separated 1 (W i) (A \ U i)) : ∃ E ≥ 0, ∃ σ χ, S.IsPartition A U E σ χ := by
  classical
  have this (s : Finset ι) : ∃ E ≥ 0, ∃ f ∈ S.eqns (⋃ i ∈ s, W i) 1 E, ∃ χ : ι → S.R, (∀ i, χ i ∈ S.eqns (A \ U i) 1 E) ∧ S.IsDenom E (f + ∑ i, χ i) := by
    induction s using Finset.induction with
    | empty => exact ⟨0, le_rfl, 1, ⟨S.one_mem, by simpa using .empty⟩, 0, fun _ => ⟨zero_mem _, nearly_zero⟩, by simpa using .one⟩
    | insert j s _ i =>
      obtain ⟨E, p, r, m, χ, c, d⟩ := i
      obtain ⟨D, q, f, x, g, y, d'⟩ := h j
      refine ⟨_, add_nonneg p q, r * f, ⟨S.mul_mem m.1 x.1, by simpa using (x.2.mul_left (S.poly_mem m.1)).union (m.2.mul_right (S.poly_mem x.1))⟩,
        fun i => χ i * (f + g) + if i = j then r * g else 0, fun i => ?_, by convert d.mul d' using 1; simp [Finset.sum_add_distrib, ← Finset.sum_mul]; noncomm_ring⟩
      have a := S.mul_mem (c i).1 d'.1; have b := (c i).2.mul_right (S.poly_mem d'.1)
      dsimp only; split_ifs with e
      · exact ⟨add_mem a (S.mul_mem m.1 y.1), by simpa using b.add (e ▸ y.2.mul_left (S.poly_mem m.1))⟩
      · rw [add_zero]; exact ⟨a, b⟩
  obtain ⟨E, p, f, m, χ, c, d⟩ := this .univ
  refine ⟨E, p, _, fun i => χ i + if i = Classical.arbitrary _ then f else 0, d, fun i => ?_, by simp [Finset.sum_add_distrib, add_comm]⟩
  split_ifs
  exacts [⟨add_mem (c i).1 m.1, by simpa using (c i).2.add (m.2.subset (Set.sdiff_subset.trans (by simpa)))⟩, by simpa using c i]

namespace IsPartition
variable (h : S.IsPartition A U E σ χ)
include h

protected theorem move (J) : S.IsPartition A U E (QuaternionForms.move J σ) (QuaternionForms.move J <| χ ·) :=
  ⟨h.denom.move J, fun i => ⟨let ⟨g, e⟩ := QuaternionForms.exists_move_eq J (χ i); e ▸ S.copy_mem g (h.mem i).1, (h.mem i).2.move J⟩, h.sum ▸ (map_sum (QuaternionForms.moveHom J) ..).symm⟩

theorem glue {𝔠 : ι → Gens S.R} (comm : ∀ i, ∀ p ∈ 𝔠 i, Commute (χ i) p.2) (D) : (⨅ i, S.space₂.ideal S.Γ (𝔠 i ∪ S.rels (U i)) D).map (S.act σ) ≤
    S.space₂.ideal S.Γ ((⋃ i, (𝔠 i).mul {(E, χ i)}) ∪ S.rels A) (E + D) := by
  rintro _ ⟨ξ, m, rfl⟩
  rw [DistribSMul.toLinearMap_apply, ← h.sum, Finset.sum_smul]
  refine sum_mem fun i _ => (?_ : Submodule.map (S.act (χ i)) _ ≤ _) ⟨ξ, (Submodule.mem_iInf _).1 m i, rfl⟩
  rw [Space₂.ideal_union, Space₂.ideal_union, Submodule.map_sup]
  refine sup_le_sup ((S.space₂.ideal_mul_comm (comm i) _ E D).ge.trans (Space₂.ideal_mono _ (Set.subset_iUnion (fun i => (𝔠 i).mul {(E, χ i)}) i))) ?_
  refine Submodule.map_le_iff_le_comap.2 (S.space₂.ideal_le_iff.2 fun p k ξ m => ?_)
  simpa [mul_smul] using S.space₂.smul_mem_ideal (X := S.Γ) (D := E + D) (𝔞 := S.rels A) (p := (E + p.1, χ i * p.2)) (ξ := ξ) ⟨S.mul_mem (h.mem i).1 k.1,
    (((h.mem i).2.mul_right (S.poly_mem k.1)).union (k.2.mul_left (S.poly_mem (h.mem i).1))).subset (Set.subset_sdiff_union ..)⟩ (by simpa)

theorem inf_eq_zero (pure : S.IsPure) [Nonempty ι] (D) : S.G (⨅ i, S.space₂.ideal S.Γ (S.rels (U i)) D) (S.space₂.ideal S.Γ (S.rels A) D) = 0 :=
  ((pure.injects h.denom A).map (A := ⨅ i, S.space₂.ideal S.Γ (S.rels (U i)) D) (D := D)
    (iInf_le_of_le (Classical.arbitrary ι) (S.space₂.isSub_Γ.ideal_le rels_subset))).symm.trans
    (S.G.eq_zero (by simpa [Gens.mul] using h.glue (𝔠 := fun _ => ∅) (by simp) D))

theorem excess_le {𝔠 : ι → Gens S.R} (comm : ∀ i, ∀ p ∈ 𝔞 ∪ 𝔠 i, Commute (χ i) p.2) (D) :
    S.space₂.excess (𝔞.mul {(E, σ)}) ((⋃ i, (𝔠 i).mul {(E, χ i)}) ∪ S.rels A) (E + D) ≤ ∑ i, S.space₂.excess 𝔞 (𝔠 i ∪ S.rels (U i)) D := by
  rw [← S.space₂.gap_add fun _ => subset_refl 𝔞, Space₂.excess, S.space₂.ideal_mul_comm fun p m => h.sum ▸ .sum_left _ _ _ fun i _ => comm i p (.inl m)]
  exact (S.G.anti_right (h.glue (fun i p m => comm i p (.inr m)) D)).trans ((S.G.map_le ..).trans le_add_self)

theorem narrow (pos : 0 ≤ E) : ∃ E' ∈ Set.Icc 0 1, ∃ δ > 0, ∃ χ : ι → S.R, S.IsDenom E' (∑ i, χ i) ∧ ∀ i, χ i ∈ S.eqns (A \ U i) δ E' := by
  obtain ⟨k, p, a, b⟩ := (tendsto_natCast_atTop_atTop.eventually ((eventually_gt_atTop 0).and ((eventually_ge_atTop E.1).and (eventually_ge_atTop E.2)))).exists
  have z : k ≠ 0 := Nat.cast_ne_zero.1 p.ne'
  obtain ⟨m, τ, poly, e⟩ := h.denom
  refine ⟨(k : ℝ)⁻¹ • E, ⟨smul_nonneg (by positivity) pos, (inv_mul_le_one₀ p).2 a, (inv_mul_le_one₀ p).2 b⟩, _, by positivity, _, ⟨?_, _, (S.lifts_root z).poly poly, ?_⟩,
    fun i => ⟨S.root_mem z (h.mem i).1, (h.mem i).2.flow (S.lifts_root z)⟩⟩ <;> rw [← map_sum, h.sum]
  exacts [S.root_mem z m, by rw [← map_mul, e, map_one]]

end IsPartition

theorem isSlight {f : ι → S.R} (disj : Pairwise fun i j => Disjoint (V i) (V j)) (sub : ∀ i, U i ⊆ V i) (sep : ∀ i, S.Separated 1 (U i) (A \ V i)) (le : δ ≤ 1)
    (pos : 0 ≤ ε) (poly : ∀ i, f i ∈ S.poly) (near : ∀ i, S.Nearly (V i) δ ε (f i)) {X : Set S.R}
    (h : ∀ x ∈ X, ∃ i, ∃ a ∈ S.poly, S.Nearly (A \ U i) δ 0 a ∧ x = f i * a) : S.IsSlight A δ ε X := by
  classical
  obtain ⟨E, σ, ⟨-, τ, pτ, e⟩, cut⟩ := exists_cutoffs sep
  choose ψ mem one zero using cut
  have rest (i) : S.Nearly (A ∩ V i) δ 0 (∑ j ∈ .erase .univ i, f j * ψ j) := nearly_sum fun j m => (((zero j).mono le le_rfl).mul_left (poly j)).subset
    fun _ k => ⟨k.1, (disj (Finset.ne_of_mem_erase m)).notMem_of_mem_right k.2⟩
  refine ⟨∑ i, f i * ψ i, sum_mem fun i _ => S.poly.mul_mem (poly i) (S.poly_mem (mem i)), ?_, fun x m => ?_⟩
  · refine (Pair.Nearly.union (A := A \ ⋃ i, V i) (.mono (nearly_sum fun j _ => ((zero j).mul_left (poly j)).subset
      (Set.sdiff_subset_sdiff_right (Set.subset_iUnion V j))) le pos) (nearly_iUnion (U := (A ∩ V ·)) fun i => ?_)).subset (by simp [← Set.inter_iUnion])
    simpa using (((near i).mul_right (S.poly_mem (mem i))).subset Set.inter_subset_right).add (rest i)
  obtain ⟨i, a, pa, off, rfl⟩ := h x m
  refine ⟨τ * a, S.poly.mul_mem pτ pa, ?_⟩
  rw [← mul_assoc, ← sub_mul]
  refine ((off.mul_left (sub_mem (poly i) (S.poly.mul_mem (sum_mem fun i _ => S.poly.mul_mem (poly i) (S.poly_mem (mem i))) pτ))).union (A' := A ∩ U i) (.mul_right ?_ pa)).subset (by simp)
  simpa [mul_sub, sub_mul, mul_assoc, mul_eq_one_symm e] using (((((one i).mono le le_rfl).mul_left (poly i)).subset Set.inter_subset_right).sub
    ((rest i).subset (Set.inter_subset_inter_right _ (sub i)))).mul_right pτ

end FormsAsCovers.Blur.Diagonal.Square

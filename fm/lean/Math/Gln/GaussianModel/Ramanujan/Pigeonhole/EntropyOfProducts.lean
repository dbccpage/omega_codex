import Gln.GaussianModel.Ramanujan.Pigeonhole.Entropy

namespace RamanujanBound.Colours
open Finset
open scoped symmDiff

variable {Ω : Type} [MeasurableSpace Ω] {𝒞 : Colours Ω} {Γ : Type*} [Group Γ] [MulAction Γ Ω] [𝒞.Invariant Γ]
  {I : Type} [Fintype I] {Ω' : I → Type} [∀ i, MeasurableSpace (Ω' i)] {𝒟 : ∀ i, Colours (Ω' i)} {Δ : I → Type*} [∀ i, Group (Δ i)]
  [∀ i, MulAction (Δ i) (Ω' i)] [∀ i, (𝒟 i).Invariant (Δ i)]

private theorem mass_finsetSup_le {ι : Type*} (s : Finset ι) (B : ι → 𝒞) : 𝒞.mass (s.sup B) ≤ ∑ i ∈ s, 𝒞.mass (B i) :=
  apply_sup_le_sum mass_bot (mass_sup_le ..) s

private theorem mem_finsetSup {ι : Type*} {s : Finset ι} {B : ι → 𝒞} {ω} : ω ∈ (s.sup B).1 ↔ ∃ i ∈ s, ω ∈ (B i).1 := by
  induction s using Finset.cons_induction <;> simp [*]

private theorem mem_finsetInf {ι : Type*} {s : Finset ι} {B : ι → 𝒞} {ω} : ω ∈ (s.inf B).1 ↔ ∀ i ∈ s, ω ∈ (B i).1 := by
  induction s using Finset.cons_induction <;> simp [*]

theorem FiniteEntropy.of_factors (h : ∀ i, (𝒟 i).FiniteEntropy (Δ i)) (j : ∀ i, BoundedLatticeHom (𝒟 i) 𝒞)
    (m : ∀ i B, 𝒞.mass (j i B) = (𝒟 i).mass B) (e : ∀ i (γ : Γ), ∃ δ : Δ i, ∀ B, γ • j i B = j i (δ • B))
    (g : BooleanSubalgebra.closure (⋃ i, Set.range (j i)) = ⊤) : 𝒞.FiniteEntropy Γ := by
  classical
  choose δ e using e
  have dep (B : 𝒞) : ∃ 𝔅 : ∀ i, Finset (𝒟 i), ∀ ω ω', (∀ i, ∀ A ∈ 𝔅 i, ω ∈ (j i A).1 ↔ ω' ∈ (j i A).1) → (ω ∈ B.1 ↔ ω' ∈ B.1) := by
    have mem : B ∈ BooleanSubalgebra.closure (⋃ i, Set.range (j i)) := by simp [g]
    induction mem using BooleanSubalgebra.closure_bot_sup_induction with
    | mem B h => obtain ⟨i, A, rfl⟩ := Set.mem_iUnion.1 h; exact ⟨Function.update (fun _ => ∅) i {A}, fun _ _ h => h i A (by simp)⟩
    | bot => exact ⟨fun _ => ∅, by simp⟩
    | compl B _ h => exact h.imp fun _ h _ _ k => (h _ _ k).not
    | sup B _ B' _ h h' =>
      obtain ⟨a, h⟩ := h; obtain ⟨b, h'⟩ := h'
      exact ⟨a ⊔ b, fun _ _ k => (h _ _ fun i A m => k i A (mem_union_left _ m)).or (h' _ _ fun i A m => k i A (mem_union_right _ m))⟩
  choose parts dep using dep
  refine ⟨fun G ε ε0 => ?_⟩
  obtain ⟨a, a0, la⟩ := exists_pos_mul_lt ε0 (Fintype.card I)
  choose D h using fun i => (h i).out (G.image (δ i)) a a0
  refine ⟨∏ i, D i, fun 𝔅 ε' ε0' => ?_⟩
  obtain ⟨b, b0, lb⟩ := exists_pos_mul_lt ε0' #(univ.sigma fun i => 𝔅.biUnion (parts · i))
  choose ι _ c h using fun i => h i (𝔅.biUnion (parts · i)) b b0
  let c' (k : ∀ i, ι i) := univ.inf fun i => j i (c i (k i))
  have mem (k ω) : ω ∈ (c' k).1 ↔ ∀ i, ω ∈ (j i (c i (k i))).1 := by simp [c', mem_finsetInf]
  have le (k i) : c' k ≤ j i (c i (k i)) := inf_le (mem_univ i)
  have same {i k k' ω} (p : ω ∈ (j i (c i k)).1) (q : ω ∈ (j i (c i k')).1) : k = k' :=
    by_contra fun n => Set.disjoint_left.1 (disjoint_coe.2 (Disjoint.map (j i) ((h i).disjoint n))) p q
  have dis : Pairwise (Function.onFun Disjoint c') := fun k k' n =>
    disjoint_coe.1 (Set.disjoint_left.2 fun ω p q => n (funext fun i => same (le k i p) (le k' i q)))
  clear_value c'
  refine ⟨_, inferInstance, c', dis, ?_, fun B inB => ?_, fun γ inG k => ?_⟩
  · refine (mass_mono ?_).trans ((mass_finsetSup_le univ fun i => j i (univ.sup (c i))ᶜ).trans
      ((sum_le_sum fun i _ => (m ..).trans_le (h i).cover).trans (by simpa using la.le)))
    intro ω n; by_contra o
    have some (i) : ∃ k, ω ∈ (j i (c i k)).1 := by_contra fun q =>
      o (mem_finsetSup.2 ⟨i, mem_univ i, by simpa [map_compl', mem_finsetInf] using q⟩)
    choose k o using some
    exact n (mem_finsetSup.2 ⟨k, mem_univ k, (mem ..).2 o⟩)
  · choose! s near using fun i => (h i).fine
    let N := (univ.sigma fun i => 𝔅.biUnion (parts · i)).sup fun x => j x.1 ((x.2 ⊓ univ.sup (c x.1)) ∆ (s x.1 x.2).sup (c x.1))
    have key {k ω i A} (p : ω ∈ (c' k).1) (n : ω ∉ N.1) (q : A ∈ parts B i) : ω ∈ (j i A).1 ↔ k i ∈ s i A := by
      have o : ω ∉ (j i ((A ⊓ univ.sup (c i)) ∆ (s i A).sup (c i))).1 := fun o => n (mem_finsetSup.2 ⟨⟨i, A⟩, mem_sigma.2 ⟨mem_univ i, mem_biUnion.2 ⟨B, inB, q⟩⟩, o⟩)
      have u (k') : ω ∈ (j i (c i k')).1 ↔ k' = k i := ⟨(same · (le k i p)), (· ▸ le k i p)⟩
      simp [symmDiff_def, map_sdiff', map_finset_sup, mem_finsetSup, u] at o; exact ⟨o.1, o.2⟩
    refine ⟨univ.filter fun k => ∃ ω ∈ (c' k).1, ω ∉ N.1 ∧ ω ∈ B.1, (mass_mono (B := N) fun ω p => by_contra fun n => ?_).trans ((mass_finsetSup_le ..).trans
      ((sum_le_sum fun x p => (m ..).trans_le (near _ _ (mem_sigma.1 p).2)).trans (by rw [sum_const, nsmul_eq_mul]; exact lb.le)))⟩
    obtain ⟨⟨p, q⟩, o⟩ | ⟨q, o⟩ := p <;> obtain ⟨k, r, q⟩ := mem_finsetSup.1 q
    · exact o (mem_finsetSup.2 ⟨k, mem_filter.2 ⟨r, ω, q, n, p⟩, q⟩)
    · obtain ⟨-, ω', q', n', p⟩ := mem_filter.1 r
      exact o ⟨(dep B ω ω' fun i A x => (key q n x).trans (key q' n' x).symm).2 p, mem_finsetSup.2 ⟨k, mem_univ k, q⟩⟩
  · refine le_trans (card_le_card fun k' p => Fintype.mem_piFinset.2 fun i => mem_filter.2 ⟨mem_univ _, fun z => (mem_filter.1 p).2 ?_⟩)
      ((Fintype.card_piFinset _).trans_le (prod_le_prod fun i _ => (h i).meets _ (mem_image_of_mem _ inG) (k i)))
    refine le_antisymm (le_trans (mass_mono ?_) ((m ..).trans z).le) (mass_nonneg _)
    rw [map_inf, ← e]; exact inf_le_inf ((𝒞.orderIso γ).monotone (le k i)) (le k' i)

end RamanujanBound.Colours

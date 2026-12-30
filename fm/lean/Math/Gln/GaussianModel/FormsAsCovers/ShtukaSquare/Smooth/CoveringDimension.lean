import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Smooth.ModuleUpperBound

namespace FormsAsCovers.Blur.Diagonal
open Grand Filter Topology Set

def Coloured (G C : Type) [AddGroup G] [TopologicalSpace G] : Prop := ∀ W ∈ 𝓝 (0 : G), ∃ (I : Type) (O : I → Set G) (c : I → C), (∀ i, IsOpen (O i)) ∧
  (∀ x, ∃ i, x ∈ O i) ∧ (∀ i j x, c i = c j → x ∈ O i → x ∈ O j → i = j) ∧ ∀ i, ∀ x ∈ O i, ∀ y ∈ O i, x - y ∈ W

theorem coloured_adeles : Coloured 𝔸 Bool := fun W m => by
  obtain ⟨⟨δ, N⟩, ⟨p, z⟩, sub⟩ := (Metric.nhds_basis_ball.prod_nhds 𝔸.hasBasis_multiples).mem_iff.1 m
  dsimp only at p z sub
  have o := (𝔸.multiples N).isOpen_of_mem_nhds (𝔸.hasBasis_multiples.mem_of_mem z)
  have := QuotientAddGroup.discreteTopology o
  refine ⟨ℤ × 𝔸f ⧸ 𝔸.multiples N, fun i => ((2 * · / δ) ⁻¹' Ioo (i.1 - 1 : ℝ) (i.1 + 1)) ×ˢ (QuotientAddGroup.mk ⁻¹' {i.2}), fun i => i.1 % 2 = 0, fun _ => ?_,
    fun x => ?_, fun i j x e a b => Prod.ext ?_ (a.2.symm.trans b.2), fun i x a y b => sub ⟨?_, QuotientAddGroup.eq_iff_sub_mem.1 (a.2.trans b.2.symm)⟩⟩
  · exact (isOpen_Ioo.preimage (by fun_prop)).prod ((isOpen_discrete _).preimage QuotientAddGroup.continuous_mk)
  · exact ⟨(⌊2 * x.1 / δ⌋, x.2), ⟨(sub_one_lt _).trans_le (Int.floor_le _), Int.lt_floor_add_one _⟩, rfl⟩
  · have u : i.1 - 1 < j.1 + 1 := by exact_mod_cast a.1.1.trans b.1.2
    have v : j.1 - 1 < i.1 + 1 := by exact_mod_cast b.1.1.trans a.1.2
    rw [decide_eq_decide] at e; omega
  · simp only [mem_prod, mem_preimage, mem_Ioo, lt_div_iff₀ p, div_lt_iff₀ p] at a b
    exact mem_ball_zero_iff.2 (abs_sub_lt_iff.2 ⟨by linarith [a.1, b.1], by linarith [a.1, b.1]⟩)

variable {G C T : Type} [AddGroup G] [TopologicalSpace G] [TopologicalSpace T]

theorem Coloured.pi (h : Coloured G C) (ι : Type) [Finite ι] : Coloured (ι → G) (ι → C) := fun W m => by
  rw [nhds_pi] at m
  obtain ⟨_, -, t, m, sub⟩ := mem_pi.1 m
  choose I O c o cover disj small using fun k => h (t k) (m k)
  choose index cover using cover
  exact ⟨∀ k, I k, fun i => .pi univ fun k => O k (i k), fun i k => c k (i k), fun _ => isOpen_set_pi finite_univ fun _ _ => o .., fun x => ⟨_, fun k _ => cover k (x k)⟩,
    fun i j x e a b => funext fun k => disj k _ _ _ (congrFun e k) (a k trivial) (b k trivial), fun i x a y b => sub fun k _ => small k _ _ (a k trivial) _ (b k trivial)⟩

theorem Coloured.hasColours [IsTopologicalAddGroup G] [T2Space G] [Finite C] (h : Coloured G C) {φ : T → G} (cont : Continuous φ) (inj : φ.Injective) {E : Set T}
    (compact : IsCompact E) (ne : E.Nonempty) : HasFiniteCoveringDim E := by
  obtain ⟨N, ⟨e⟩⟩ := Finite.exists_equiv_fin C
  refine ⟨N, fun U nhds => ?_⟩
  let _ := IsTopologicalAddGroup.rightUniformSpace G
  obtain ⟨_, ⟨W, m, sub⟩, lebesgue⟩ := lebesgue_number_lemma (compact.image cont) (U := fun h => (φ '' (E \ interior (U h)))ᶜ)
    (fun _ => ((compact.diff isOpen_interior).image cont).isClosed.isOpen_compl) <| image_subset_iff.2 fun x k =>
      mem_iUnion_of_mem (⟨x, k⟩ : E) fun n => (inj.mem_set_image.1 n).2 (mem_interior_iff_mem_nhds.2 (nhds ⟨x, k⟩))
  obtain ⟨I, O, c, o, cover, disj, small⟩ := h W m
  choose piece inside using fun i : {i // ∃ x ∈ E, φ x ∈ O i} => show ∃ h, E ∩ φ ⁻¹' O i ⊆ interior (U h) from
    let ⟨x, k, a⟩ := i.2; (lebesgue _ ⟨x, k, rfl⟩).imp fun _ l y b => not_not.1 fun n => l (sub (a := (φ x, φ y)) (by simpa [sub_eq_add_neg] using small _ _ b.2 _ a)) ⟨y, ⟨b.1, n⟩, rfl⟩
  obtain ⟨s, all⟩ := compact.elim_finite_subcover (fun i : {i // ∃ x ∈ E, φ x ∈ O i} => φ ⁻¹' O i.1 ∩ interior (U (piece i))) 
    (fun _ => ((o _).preimage cont).inter isOpen_interior) fun x k => let ⟨i, a⟩ := cover (φ x); mem_iUnion_of_mem ⟨i, x, k, a⟩ ⟨a, inside _ ⟨k, a⟩⟩
  obtain ⟨_ | k, ⟨f⟩⟩ := Finite.exists_equiv_fin s
  · obtain ⟨i, m, -⟩ := mem_iUnion₂.1 (all ne.some_mem); exact (f ⟨i, m⟩).elim0
  refine ⟨k, fun i => φ ⁻¹' O (f.symm i).1.1 ∩ interior (U (piece (f.symm i).1)), fun i => e (c (f.symm i).1.1), ⟨fun _ => ((o _).preimage cont).inter isOpen_interior,
    all.trans (iUnion₂_subset fun i m => subset_iUnion_of_subset (f ⟨i, m⟩) (by rw [f.symm_apply_apply])), fun eq n => disjoint_left.2 fun _ a b =>
      n (f.symm.injective (Subtype.ext (Subtype.ext (disj _ _ _ (e.injective eq) a.1 b.1))))⟩, fun _ => ⟨_, inter_subset_right.trans interior_subset⟩⟩

theorem hasColours {n : ℕ} [HasField n] {E : Set (Label n)} (compact : IsCompact E) (ne : E.Nonempty) : HasFiniteCoveringDim E :=
  ((coloured_adeles.pi (Fin n)).pi (Fin n)).hasColours (φ := fun h : Label n => h.1.1) ((Units.continuous_val (M := Matrix (Fin n) (Fin n) 𝔸)).comp continuous_subtype_val)
    ((Units.val_injective (α := Matrix (Fin n) (Fin n) 𝔸)).comp Subtype.val_injective) compact ne

end FormsAsCovers.Blur.Diagonal

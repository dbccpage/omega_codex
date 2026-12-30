import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.HomologyRank

namespace SteinbergRankThree.Picard.Modules

open GaussianFoundations Lin.Sub Maass Finset

variable {Ω : Lin} [Tensor Ω] {ι κ α : Type} [Fintype ι] [Fintype κ]

namespace Flat

omit [Tensor Ω] in
theorem tuple_surjective (F : Ω.Map Unit (ι × Unit)) : ∃ a, Lin.Map.tuple a = F :=
  ⟨fun i => (Lin.Map.ofMat (.pull (i, ·))).comp F, by ext; simp⟩

theorem excess_tuple_le_sum (a : ι → Ω.Map Unit Unit) (Z) : exc (Lin.Map.tuple a).range (.pi Z) ≤ ∑ i, exc (a i).range (Z i) := by
  rw [← excess_pi₂]; exact excess_mono₃ (Lin.Map.image_le_iff.2 fun x _ => by simp) le_rfl

theorem excess_le_excess_tuple (a : ι → Ω.Map Unit Unit) (Z i) : exc (a i).range (Z i) ≤ exc (Lin.Map.tuple a).range (.pi Z) :=
  (excess_mono₃ (Lin.Map.image_le_iff.2 fun x _ => by simp) (Lin.Sub.map_le_iff.2 fun x m => by simpa using Lin.Sub.mem_pi.1 m i)).trans
    (excess_map_le₃ (.pull (i, ·)) ..)

theorem excess_inf_preimage_le (f : Ω.Map ι κ) {X Y} (l : X ≤ Y) (Z) : exc X (Y ⊓ f.preimage Z) ≤ exc (f.image X) Z := by
  grw [excess_inf_le₂, excess_eq_zero₂.2 l, zero_add, ← f.excess_preimage_le₄]; exact excess_mono₃ (f.gc.le_u_l X) le_rfl

theorem excess_range_add (f g : Ω.Map ι κ) (Z) : exc (f + g).range Z ≤ exc f.range Z + exc g.range Z := by
  grw [← excess_sup_le₂, ← f.image_add_le]

theorem excess_image_sup_le_sum (f : Ω.Map ι κ) (s : Finset α) (X Z) : exc (f.image (s.sup X)) Z ≤ ∑ a ∈ s, exc (f.image (X a)) Z := by
  induction s using Finset.cons_induction with
  | empty => simp [exc]
  | cons a s _ h => grw [sup_cons, sum_cons, f.image_sup, excess_sup_le₂, h]

variable [Complete Ω] [IsRich Ω]

theorem exists_retraction (X : Ω.Sub ι) : ∃ f : Ω.Map ι ι, (∀ x, f x ∈ X) ∧ ∀ x ∈ X, f x = x :=
  let ⟨_, _, i⟩ := (rich_top (Ω := Ω)).exists_isCompl (X := X) (Nullstellensatz.Constants.le_baseConstantPart trivial)
  ⟨projAlong i, by simp, by simp⟩

theorem exists_range (X : Ω.Sub ι) : ∃ f : Ω.Map ι ι, f.range = X :=
  (exists_retraction X).imp fun f ⟨a, b⟩ => by ext; simp; grind

theorem exists_columns (X : Ω.Sub ι) : ∃ F : ι → Ω.Map Unit ι, univ.sup (fun i => (F i).range) = X := by
  classical
  obtain ⟨f, a, b⟩ := exists_retraction X
  refine ⟨fun i => f.comp (.ofMat (.of fun x j => if j = i then x () else 0)),
    le_antisymm (Finset.sup_le fun i _ => Lin.Map.image_le_iff.2 fun x _ => by simp [a]) fun x m => ?_⟩
  refine mem_finsetSup.2 ⟨_, fun i => Lin.Map.mem_image.2 ⟨fun _ => x i, mem_top, rfl⟩, .trans ?_ (b x m)⟩
  simp only [Lin.Map.comp_apply, ← map_sum]; congr; ext; simp

theorem exists_section (f : Ω.Map ι κ) (Y Z) : ∃ s : Ω.Map κ ι, s.range ≤ Y ∧ (1 - f.comp s).image (f.image Y ⊔ Z) ≤ Z := by
  obtain ⟨π, a, b⟩ := exists_retraction (Y ⊓ f.preimage Z)
  obtain ⟨R, r⟩ : ∃ R : Ω.Sub (κ ⊕ ι), ∀ {v y}, R.Rel v y ↔ (y ∈ Y ∧ π y = 0) ∧ v - f y ∈ Z :=
    ⟨(Y ⊓ π.ker).comap .snd ⊓ (Lin.Map.ofMat .fst - f.comp (.ofMat .snd)).preimage Z, by simp [Lin.Sub.Rel]⟩
  obtain ⟨s, -, l, e⟩ := (rich_top (Ω := Ω)).exists_extension (R := R) trivial <| eq_bot_iff.2 fun y m => by
    have : (y ∈ Y ∧ π y = 0) ∧ f y ∈ Z := by simpa [r] using mem_relImage.1 ((relImage_bot R).ge m)
    simpa [this, eq_comm] using b y
  refine ⟨s, e ▸ fun _ m => let ⟨_, m⟩ := mem_map_snd.1 m; (r.1 m).1.1, Lin.Map.image_le_iff.2 fun v m => ?_⟩
  simp only [Lin.Sub.mem_sup, Lin.Map.mem_image] at m
  obtain ⟨_, ⟨y, i, rfl⟩, z, m, rfl⟩ := m
  have k : f y + z - f (y - π y) ∈ Z := by convert add_mem m (Lin.Map.mem_preimage.1 (a y).2) using 1; rw [map_sub]; abel
  have : s (f y + z) = y - π y := Lin.Map.rel_graph.1 (l (r.2 ⟨⟨sub_mem i (a y).1, by simp [b _ (a y)]⟩, k⟩))
  rwa [Lin.Map.mem_preimage, Lin.Map.sub_apply, Lin.Map.comp_apply, this]

end Flat

theorem exact_iff [Complete Ω] [IsRich Ω] {h : ℕ} {t : ℕ → Fin h → Ω.Map Unit Unit} {N Z ε} : Exact t N Z ε ↔ defect t N Z ≤ ε := by
  refine ⟨Exact.defect_le, fun l => ?_⟩
  obtain ⟨π, a, b⟩ := Flat.exists_retraction ((koszulMap t).image (chains h N) ⊔ chains h Z)
  refine ⟨((1 - π).image (chains h N ⊓ (koszulMap t).preimage (chains h Z))).reindex (Equiv.prodPUnit _), ?_, fun f n z => ?_⟩
  · rw [rk_reindex, Lin.Map.rk_image]; exact (excess_mono₃ le_rfl fun x m => by simp [b x m]).trans l
  obtain ⟨_, j, w, m, e⟩ := Lin.Sub.mem_sup.1 (a f.uncurry)
  obtain ⟨g, i, rfl⟩ := Lin.Map.mem_image.1 j
  refine ⟨fun I i => g (I, i), fun I => (1 - π) f.uncurry (I, ()), mem_reindex.2 (Lin.Map.mem_image.2 ⟨f.uncurry, ⟨Lin.Sub.mem_pi.2 n,
    Lin.Map.mem_preimage.2 (Lin.Sub.mem_pi.2 fun I => koszulMap_apply t _ I ▸ z I)⟩, rfl⟩), fun I => ⟨(Lin.Sub.mem_pi.1 i I :), ?_⟩⟩
  convert Lin.Sub.mem_pi.1 m I using 1
  rw [← koszulMap_apply]; ext; simp [← e]

end SteinbergRankThree.Picard.Modules

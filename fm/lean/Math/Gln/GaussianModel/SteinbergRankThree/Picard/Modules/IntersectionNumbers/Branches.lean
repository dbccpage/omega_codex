import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.IntersectionNumbers.TwoFactors
import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.IntersectionNumbers.Tree

namespace SteinbergRankThree.Picard.Modules

open GaussianFoundations Maass Divisor Finset

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var} {𝓛 : LeafFamily v} {I I' : ℕ}
  {b s : ℝ} {N : Set G} {g : G} (B : Branch 𝓛 I) (B' : Branch 𝓛 I') (k : Fin I → ℕ) (k' : Fin I' → ℕ) (T T' : Frame Ω G P) (β ψ : Profile G)

namespace Numbers

abbrev frames (o : Option (Fin I)) : Frame Ω G P := o.elim B.root fun j => (B.leaf j).frame (k j)

theorem frames_le (o) : (frames B k o).sites ⊆ B.sites := o.rec B.root_le fun _ => B.frame_le ..

theorem frames_disjoint : Pairwise fun i j => Disjoint (frames B k i).sites (frames B k j).sites := by
  have a (j) := (B.apart j).mono_right (Leaf.sites_le _ (k j))
  rintro (_ | i) (_ | j) n
  exacts [(n rfl).elim, a j, (a i).symm, (B.disjoint (mt (congrArg some) n)).mono (Leaf.sites_le ..) (Leaf.sites_le ..)]

abbrev Edge (I I' : ℕ) := Option (Option (Fin I) ⊕ Option (Fin I'))

abbrev vertex (o : Option (Edge I I')) : Frame Ω G P := o.elim T (·.elim T' (Sum.elim (frames B k) (frames B' k')))

abbrev up (o : Edge I I') : Option (Edge I I') :=
  o.elim none (Sum.elim (·.elim none fun _ => some (some (.inl none))) (·.elim (some none) fun _ => some (some (.inr none))))

noncomputable abbrev edge (o : Edge I I') : Profile G := o.elim ψ (Sum.elim (·.elim β.star B.α) (·.elim β.star B'.α))

end Numbers

open Numbers

variable {B B' k k' T T' β ψ} (m : T ∈ v.frames ∧ T' ∈ v.frames) (f : Four T T' B.sites B'.sites) (near : ∀ x ∈ tsupport ψ, g * x ∈ N)
  (cell : tsupport β.star ⊆ N) (peak : b * ψ.peak ≤ s ∧ b * β.peak ≤ s ∧ b * ∑ j, (B.α j).peak ≤ s ∧ b * ∑ j, (B'.α j).peak ≤ s)
  (wide : 2 * s ≤ T.width ∧ 2 * s ≤ T'.width ∧ 2 * s ≤ B.root.width ∧ 2 * s ≤ B'.root.width)
  (l : ∀ j, tsupport (B.α j) ⊆ N ∧ b * (B.α j).peak ≤ ((B.leaf j).frame (k j)).width)
  (l' : ∀ j, tsupport (B'.α j) ⊆ N ∧ b * (B'.α j).peak ≤ ((B'.leaf j).frame (k' j)).width)

include m f near cell peak wide l l'

theorem Numbers.isTree : (Frames.mk v.frames b N).IsTree (vertex B B' k k' T T') up (edge B B' β ψ) where
  mem := by rintro (_ | _ | (_ | _) | _ | _); exacts [m.1, m.2, B.root_mem, Leaf.mem .., B'.root_mem, Leaf.mem ..]
  disjoint := by
    obtain ⟨d₁, d₂⟩ := Set.disjoint_union_left.1 f.left
    obtain ⟨d₃, d₄⟩ := Set.disjoint_union_left.1 f.right
    have x := frames_le B k; have y := frames_le B' k'
    rintro (_ | _ | i | i) (_ | _ | j | j) n
    exacts [(n rfl).elim, f.frames, d₁.mono_right (x j), d₃.mono_right (y j), f.frames.symm, (n rfl).elim, d₂.mono_right (x j), d₄.mono_right (y j),
      d₁.symm.mono_left (x i), d₂.symm.mono_left (x i), frames_disjoint B k (by simpa using n), f.roots.mono (x i) (y j),
      d₃.symm.mono_left (y i), d₄.symm.mono_left (y i), f.roots.symm.mono (y i) (x j), frames_disjoint B' k' (by simpa using n)]
  depth := ⟨(·.elim 0 (Sum.elim (·.elim 1 fun _ => 2) (·.elim 1 fun _ => 2))), by rintro i (_ | (_ | _) | _ | _) ⟨⟩ <;> simp⟩
  small := by
    have one {α : Profile G} (h : tsupport α ⊆ N) : ∃ g h : G, ∀ x ∈ tsupport α, g * x * h ∈ N := ⟨1, 1, fun x m => by simpa using h m⟩
    rintro (_ | (_ | j) | _ | j); exacts [⟨g, 1, by simpa using near⟩, one cell, one (l j).1, one cell, one (l' j).1]
  wide := by
    rintro (_ | _ | (_ | j) | _ | j) <;> simp only [sum_filter, Fintype.sum_option, Fintype.sum_sum_type] <;>
      simp [fun j => (l j).2, fun j => (l' j).2] <;> linarith only [peak, wide]

theorem number_branch_le (trees : (Frames.mk v.frames b N).Trees) (z : 0 ≤ b) : number T T' β (B.toRoot k) (B'.toRoot k') (T.D T' ψ) ≤
    (T.width + T'.width + B.root.width + B'.root.width + ∑ j, ((B.leaf j).frame (k j)).width + ∑ j, ((B'.leaf j).frame (k' j)).width + 5 * s) ^ 2 *
      (ψ.area * (β.area * T.unit * B.unit / B.root.width ^ 2) * (β.area * T'.unit * B'.unit / B'.root.width ^ 2)) := by
  refine le_trans (excess_mono₃ (Finset.le_inf ?_) (Finset.sup_le ?_)) ((trees (isTree m f near cell peak wide l l')).trans ?_)
  · have h {I} (B : Branch 𝓛 I) (k) (o : Option _) : B.space k ≤ (frames B k o).space :=
      o.rec inf_le_left fun j => inf_le_right.trans (inf_le (f := fun j => ((B.leaf j).frame (k j)).space) (mem_univ j))
    rintro (_ | _ | i | i) -
    exacts [inf_le_left.trans inf_le_left, inf_le_left.trans inf_le_right, inf_le_right.trans (inf_le_left.trans (h B k i)),
      inf_le_right.trans (inf_le_right.trans (h B' k' i))]
  · have h {I} (B : Branch 𝓛 I) (k : Fin I → ℕ) (T j) : B.root.D ((B.leaf j).frame (k j)) (B.α j) ≤ (B.toRoot k).rootRelations T β :=
      le_sup_of_le_right (le_sup (f := fun j => B.root.D ((B.leaf j).frame (k j)) (B.α j)) (mem_univ j))
    have e (r : Root Ω G P) (T : Frame Ω G P) : T.D r.frame β.star ≤ r.rootRelations T β := (Frame.D_star ..).trans_le le_sup_left
    rintro (_ | (_ | j) | _ | j) -
    exacts [le_sup_left, le_sup_of_le_right (le_sup_of_le_left (e (B.toRoot k) T)), le_sup_of_le_right (le_sup_of_le_left (h B k T j)),
      le_sup_of_le_right (le_sup_of_le_right (e (B'.toRoot k') T')), le_sup_of_le_right (le_sup_of_le_right (h B' k' T' j))]
  rw [mul_left_comm]
  refine mul_le_mul (pow_le_pow_left₀ (add_nonneg (sum_nonneg fun _ _ => (Frame.width_pos _).le) (mul_nonneg z (sum_nonneg fun _ _ => peak_nonneg _))) ?_ 2)
    (le_of_eq ?_) (mul_nonneg (prod_nonneg fun _ _ => (Frame.unit_pos _).le) (prod_nonneg fun _ _ => area_nonneg _)) (sq_nonneg _)
  · simp only [Fintype.sum_option, Fintype.sum_sum_type, vertex, frames, edge, Option.elim, Sum.elim_inl, Sum.elim_inr, peak_star]; linarith only [peak]
  · have e (R : Frame Ω G P) (x y : ℝ) : x * (rk R.space * y) / R.width ^ 2 = x * R.unit * y := by have := R.width_pos; rw [Frame.rk_space]; field_simp
    simp only [Fintype.prod_option, Fintype.prod_sum_type, vertex, frames, edge, Option.elim, Sum.elim_inl, Sum.elim_inr, area_star, Branch.unit, e, Stars.jets,
      prod_mul_distrib, fun j => (B.leaf j).unit_eq (k j), fun j => (B'.leaf j).unit_eq (k' j)]
    ring

end SteinbergRankThree.Picard.Modules

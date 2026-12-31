import Gln.GaussianModel.SteinbergRankThree.Surface.Variety
import Gln.GaussianModel.SteinbergRankThree.Surface.FatPointVanishing
import Gln.GaussianModel.SteinbergRankThree.Surface.Sections

noncomputable section
namespace SteinbergRankThree.Descent.Tower.Holder
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Divisor Hulls Stars Filter Topology Finset Surface Var

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var}
  {ι : Type} {R : Frame Ω G P} {L : ι → Frame Ω G P} {α γ φ : ι → Profile G} {E : Profile G} {N A Y D : Ω.Sub Unit} {Λ ε κ θ : ℝ}

theorem exists_near_minimiser_excess_le [p : v.Pointed] (m : R ∈ v.frames) (f : S.Fits R E) (n : v.const N) (o : On R.sitesᶜ N) (y : v.dom R Y) (a : v.dom R A)
    (h : v.Vanishes E Y A) (c : v.const D) (le : D ≤ v.jets R E A) (l : 0 ≤ Λ) (e : 0 < ε) :
    ∃ W, v.const W ∧ Λ * exc N W ≤ exc (N ⊓ R.space) D + ε ∧ R.unit * E.area * exc W A ≤ Λ * exc N Y + ε := by
  let F (W : {W : Ω.Sub Unit // v.const W ∧ On R.sitesᶜ W}) := exc (W.1 ⊓ R.space) D + Λ * exc N W.1
  have : Nonempty {W : Ω.Sub Unit // v.const W ∧ On R.sitesᶜ W} := ⟨N, n, o⟩
  have low (W) : iInf F ≤ F W := ciInf_le ⟨0, Set.forall_mem_range.2 fun _ => add_nonneg (exc_nonneg ..) (mul_nonneg l (exc_nonneg ..))⟩ W
  obtain ⟨⟨W, w, off⟩, near⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (iInf F) e)
  obtain ⟨Z, z, mem⟩ := v.exists_values (v.field.inf (v.const_le w) y.1) (Class.inf _ off y.2)
  have next := ge_of_tendsto_of_frequently ((v.tendsto_excess₂ (z.inf (v.values_const (v.const_space m))) (v.values_const c)).add
    ((v.tendsto_excess₂ (v.values_const n) z).const_mul Λ)) (p.out.mono fun x r => low ⟨Z x, r.adjoin_eq.le (mem x).1, (mem x).2⟩)
  have first := low ⟨N, n, o⟩
  have onto := v.excess_inf_space_jets₂ m f a w off
  have zero := h.le_jets m f a.2
  generalize iInf F = b at *
  simp only [F, pow_unit] at first near onto zero
  refine ⟨W, w, by rw [excess_self₃] at first; linarith [exc_nonneg (W ⊓ R.space) D], ?_⟩
  have sum := Hulls.excess_inf_eq_add₂ (W ⊓ R.space) (v.jets R E A) D
  rw [inf_eq_right.2 le] at sum
  have : exc (W ⊓ Y ⊓ R.space) D ≤ exc (W ⊓ R.space ⊓ v.jets R E A) D := excess_mono₃ (by grw [← zero]; order) le_rfl
  linarith [mul_le_mul_of_nonneg_left (excess_inf_le₂ N W Y) l]

variable (m : ∀ i, L i ∈ v.frames) (d : Pairwise fun i j => Disjoint (L i).sites (L j).sites) (a : ∀ i, S.Fits (L i) (α i))
  (g : ∀ i, S.Fits (L i) (γ i)) (l : ∀ i, φ i ≤ γ i) (h : ∀ i, Margin (α i) (φ i) (γ i))
include m d a g l h

theorem vanishes_sum (s : Finset ι) : v.Vanishes (∑ i ∈ s, φ i) (s.inf fun i => (L i).K v.pt (γ i)) (s.sup fun i => (L i).K v.pt (α i)) ∧
    tsupport (∑ i ∈ s, φ i : Profile G) ⊆ S.nhd ∧ S.bound * (∑ i ∈ s, φ i).peak ≤ ∑ i ∈ s, (L i).width := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨v.vanishes_zero (Class.bot _), by simp [tsupport, Function.support], by simp⟩
  | cons i s n ih =>
    have f := (g i).mono (l i)
    simp only [sum_cons, inf_cons, sup_cons, tsupport_add_eq]
    refine ⟨(v.vanishes_K (m i) (g i) (a i) (h i)).mul ih.1 (On.indep_compl ((L i).on_K ..) (Class.finsetInf _ fun j k =>
      On.mono ((L j).on_K ..) (d fun e : j = i => n (e ▸ k)).subset_compl_right)), Set.union_subset f.small ih.2.1, ?_⟩
    linarith [mul_le_mul_of_nonneg_left (peak_add_le (φ i) (∑ i ∈ s, φ i)) S.bound_pos.le, f.wide, ih.2.2]

theorem exists_relations [v.Pointed] [Fintype ι] [Nonempty ι] (z : ∀ i, α i ≠ 0) (p : 0 < Λ) (k : κ ∈ Set.Ioc 0 1) (t : θ ∈ Set.Icc 0 1)
    (big : κ * (∑ i, (L i).width) ^ 2 ≤ (∑ i, φ i).area) (few : rawHull v.const (8 * Λ) (spaces L) (kernels L α v.pt) < (1 + θ) * Λ * Stars.jets L α) :
    ∃ Q, v.const Q ∧ exc (univ.inf fun i => (L i).K v.pt (γ i)) Q + Λ * exc Q (kernels L α v.pt) ≤ (1 + θ - κ / 200) * Λ * Stars.jets L α := by
  obtain ⟨van, small, wide⟩ := vanishes_sum m d a g l h univ
  have s0 : 0 < ∑ i, (L i).width := sum_pos (fun i _ => (L i).width_pos) univ_nonempty
  have r := jets_pos L z; have k0 := k.1
  have pr := mul_pos p r
  have le : (univ.inf fun i => (L i).K v.pt (γ i)) ≤ spaces L := inf_mono_fun fun _ _ => Frame.K_le ..
  have y : v.field (univ.inf fun i => (L i).K v.pt (γ i)) := Class.finsetInf _ fun i _ => v.field_K (m i) _
  change v.Vanishes _ _ (kernels L α v.pt) at van
  generalize (univ.inf fun i => (L i).K v.pt (γ i)) = Y at *
  obtain ⟨Q, q, few⟩ : ∃ Q, v.const Q ∧ exc (spaces L) Q + 8 * Λ * exc Q (kernels L α v.pt) < (1 + θ) * Λ * Stars.jets L α := by
    contrapose! few; exact le_rawHull few
  have b : v.field (kernels L α v.pt ⊔ Q) := Class.sup _ van.field (v.const_le q)
  obtain ⟨Z, c, oN, oY, oA⟩ : ∃ Z : Set Site, Z.Countable ∧ On Z (spaces L) ∧ On Z (Q ⊔ Y) ∧ On Z (kernels L α v.pt ⊔ Q) := by
    obtain ⟨_, _, Z, c, o, -⟩ := Sys.exists_apart 1 ![spaces L, Q ⊔ Y, kernels L α v.pt ⊔ Q]
    exact ⟨Z, c, o 0, o 1, o 2⟩
  obtain ⟨R, mem, w, off⟩ := v.exists_frame_off (c.union (Set.countable_iUnion fun i => (L i).countable)) s0
  rw [Set.disjoint_union_right, Set.disjoint_iUnion_right] at off
  have sub := off.1.subset_compl_left
  have u := R.unit_pos; have w0 := R.width_pos
  have thin : ∑ i, S.bound * (α i).peak ≤ R.width := w ▸ sum_le_sum fun i _ => (a i).wide
  rw [← w] at big wide
  have f : S.Fits R (∑ i, φ i) := ⟨v.subset mem, small, wide⟩
  have dom : v.dom R (kernels L α v.pt ⊔ Q) := ⟨b, On.mono oA sub⟩
  have star : exc (spaces L ⊓ R.space) (v.Γ R (kernels L α v.pt ⊔ Q)) ≤ R.unit * (3 * R.width) ^ 2 * Stars.jets L α := by
    refine le_trans (excess_mono₃ (inf_comm ..).le (Finset.sup_le fun i n => ?_))
      ((S.star_le (T := R) ⟨f.mem, by rwa [mul_sum], a, off.2, d⟩).trans (mul_le_mul_of_nonneg_right ?_ r.le))
    · rw [← v.Γ_K mem (m i) (off.2 i) ((a i).of_width_le f.mem (w ▸ single_le_sum (fun j _ => (L j).width_pos.le) n)) (a i)]
      exact v.Γ_mono _ (le_sup_of_le_left (le_sup (f := fun i => (L i).K v.pt (α i)) n))
    · have : 0 ≤ ∑ i, S.bound * (α i).peak := sum_nonneg fun i _ => mul_nonneg S.bound_pos.le (peak_nonneg _)
      rw [sum_add_distrib, ← w]; gcongr; linarith
  obtain ⟨W, cW, h₁, h₂⟩ := exists_near_minimiser_excess_le (Λ := R.unit * R.width ^ 2 * 40 / Λ) (ε := R.unit * R.width ^ 2 * κ * Stars.jets L α / 20) mem f
    (N := spaces L) (Class.finsetInf _ fun i _ => v.const_space (m i)) (On.mono oN sub) ⟨Class.sup _ (v.const_le q) y, On.mono oY sub⟩ dom
    ((v.vanishes_of_le q b le_sup_right).sup (van.mono le_rfl le_rfl le_sup_left b)) (v.const_Γ ..) (v.Γ_le_jets mem f dom) (by positivity) (by positivity)
  grw [star] at h₁; grw [← big] at h₂; swap; exact exc_nonneg ..
  generalize kernels L α v.pt = A at *; generalize Stars.jets L α = ρ at *
  rcases le_total (exc W A) (ρ / 2) with half | half
  · have : exc (spaces L) W ≤ Λ * ρ * (9 + κ / 20) / 40 := by
      linear_combination (norm := (apply le_of_eq; field)) h₁ * (Λ / (R.unit * R.width ^ 2 * 40))
    exact ⟨W, cW, by nlinarith [excess_mono₃ le (le_refl W), k.2, t.1]⟩
  have rel : exc Q A ≤ ρ / 4 := le_of_mul_le_mul_left (by nlinarith [exc_nonneg (spaces L) Q, t.2]) p
  grw [← show ρ / 4 ≤ exc W (A ⊔ Q) by linarith [excess_triangle₄ W (A ⊔ Q) A, excess_sup_le₂ A Q A, excess_self₃ A], exc_sup_eq_sub_of_le le] at h₂
  have : Λ * ρ * κ / 200 ≤ exc (spaces L) Q - exc Y Q := by
    linear_combination (norm := (apply le_of_eq; field)) h₂ * (Λ / (R.unit * R.width ^ 2 * 40))
  exact ⟨Q, q, by linarith [mul_nonneg p.le (exc_nonneg Q A)]⟩

end SteinbergRankThree.Descent.Tower.Holder

import Gln.GaussianModel.SteinbergRankThree.Surface.FatPointVanishing
import Gln.GaussianModel.SteinbergRankThree.Surface.Polarisation.Multiplicities

noncomputable section
namespace SteinbergRankThree.Surface
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Divisor Stars Filter Topology Finset
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {ι : Type} [Fintype ι]
  {T : Frame Ω G P} {L : ι → Frame Ω G P} {α φ A B : ι → Profile G} {β C : Profile G} {K : ι → Ω.Sub Unit} {x : P} {Λ : ℝ}

theorem fits_root (s : S.IsStar T L α) (i) : S.Fits T (α i) :=
  ⟨s.mem, (s.fits i).small, (mul_le_mul_of_nonneg_left (single_le_sum (fun j _ => (α j).peak_nonneg) (mem_univ i)) S.bound_pos.le).trans s.wide⟩

theorem space_inf_kernels_le_ties_sup (s : S.IsStar T L α) (c : S.Fits T (∑ i, A i)) (m : ∀ i, Margin (α i) (A i) (B i)) (x) :
    T.space ⊓ (univ.inf fun i => (L i).K x (B i)) ≤ starRelations₂ T L α ⊔ T.K x (∑ i, A i) ⊓ spaces L := by
  unfold starRelations₂ spaces
  generalize (univ : Finset ι) = r at c ⊢
  induction r using Finset.cons_induction with
  | empty => simp [T.K_zero]
  | cons i r n h =>
    rw [sum_cons] at c ⊢
    have e j (m : j ∈ r) : Disjoint (L i).sites (L j).sites := s.leaves fun e => n (e ▸ m)
    have a : On (L i).sitesᶜ (r.sup fun j => T.D (L j) (α j)) := sup_induction (Class.bot _) (fun _ a _ b => Class.sup _ a b) fun j m =>
      On.compl (T.on_D ..) ((s.root i).symm.union_right (e j m))
    have b : On (T.sites ∪ (L i).sites)ᶜ (r.inf fun j => (L j).space) := on_inf fun j m => (s.root j).union_left (e j m)
    have h₁ := inf_le_inf_left ((L i).K x (B i)) (h (c.mono (le_def.2 (by simp))))
    have h₂ := inf_le_inf_right (r.inf fun j => (L j).space) (S.le_D_sup (A := ∑ j ∈ r, A j) (fits_root s i) (s.fits i) (s.root i) c x
      (margin_mono (m i) le_rfl (le_def.2 (by simp)) le_rfl))
    rw [Indep.inf_sup (On.indep_compl ((L i).on_K ..) a) (On.indep_compl ((L i).on_K ..) (Class.inf _ (On.compl (T.on_K ..) (s.root i).symm) (on_inf e)))] at h₁
    rw [Indep.sup_inf (On.indep_compl (T.on_D ..) b) (On.indep_compl (Class.inf _ (On.inl (T.on_K ..)) (On.inr (L i).on_space)) b)] at h₂
    rw [inf_cons, inf_cons, sup_cons]
    refine le_trans (by order) (h₁.trans (sup_le (by order) (le_trans (by order) (h₂.trans (by order)))))

omit [Complete Ω] in
theorem prod_sys_sub (d : Pairwise fun i j => Disjoint (L i).sites (L j).sites) (o : ∀ i, On (L i).sites (K i)) (φ : ι → Profile G) (y) :
    ∏ i, sys (K i) ((L i).K y (φ i)) = sys (univ.inf K) (kernels L φ y) := by
  unfold kernels
  induction (univ : Finset ι) using Finset.cons_induction with
  | empty => rfl
  | cons i r n h =>
    have e j (m : j ∈ r) : Disjoint (L i).sites (L j).sites := d fun e => n (e ▸ m)
    rw [prod_cons, h, inf_cons, sup_cons, sys_mul (o i) ((L i).on_K ..)
      (inf_induction (Class.top _) (fun _ a _ b => Class.inf _ a b) fun j m => On.compl (o j) (e j m)) (on_sup e φ y)]

namespace Var
variable (v : S.Var) (t : T ∈ v.frames)
include t

theorem excess_cell_le_generic (c : S.Fits T C) {Y} (y : v.const Y) (x) : exc Y (T.K x C) ≤ exc Y (T.K v.pt C) := by
  simpa [kernels] using v.excess_kernels_le_generic (ι := Unit) (fun _ => t) (fun _ => c) Subsingleton.pairwise y x

variable (m : ∀ i, L i ∈ v.frames)
include m

theorem const_starRelations (s : S.IsStar T L α) : v.const (starRelations₂ T L α) :=
  sup_induction (Class.bot _) (fun _ a _ b => Class.sup _ a b) fun i _ => v.const_D t (m i) (s.root i) (fits_root s i) (s.fits i)

variable [IsRich Ω]

theorem excess_star_eq_mul_jets (s : S.IsStar T L α) (c : S.Fits T C) : exc (T.space ⊓ spaces L) (starRelations₂ T L α ⊔ T.K v.pt C) = T.unit * C.area * Stars.jets L α := by
  obtain ⟨a, e⟩ : v.dom T (kernels L α v.pt) ∧ v.jets T C (kernels L α v.pt) = starRelations₂ T L α ⊔ T.K v.pt C := by
    unfold kernels starRelations₂
    induction (univ : Finset ι) using Finset.cons_induction with
    | empty => exact ⟨Class.bot _, by simp [v.jets_bot t c]⟩
    | cons i r n h =>
      have a : v.dom T ((L i).K v.pt (α i)) := ⟨v.field_K (m i) _, On.compl ((L i).on_K ..) (s.root i)⟩
      rw [sup_cons, sup_cons, v.jets_sup t c a h.1, h.2, v.jets_K t c (m i) (s.root i) (fits_root s i) (s.fits i), ← sup_sup_distrib_right]
      exact ⟨Class.sup _ a h.1, rfl⟩
  rw [← excess_kernels_eq_jets s (fun _ => le_rfl) v.pt, ← e, inf_comm, ← v.excess_inf_space_jets₂ (Y := spaces L) t c a
    (inf_induction (Class.top _) (fun _ a _ b => Class.inf _ a b) fun i _ => v.const_space (m i)) (on_spaces s.root), pow_unit]

theorem excess_cell_ties_le (s : S.IsStar T L α) (c : S.Fits T C) (x) : exc (T.K x C ⊓ spaces L) (starRelations₂ T L α) ≤
    T.unit * ((T.width + ∑ i, ((L i).width + S.bound * (α i).peak)) ^ 2 - C.area) * Stars.jets L α := by
  have a := v.excess_cell_le_generic t c (Y := spaces L ⊓ starRelations₂ T L α)
    (Class.inf _ (inf_induction (Class.top _) (fun _ a _ b => Class.inf _ a b) fun i _ => v.const_space (m i)) (v.const_starRelations t m s)) x
  have r y : rk (T.K y C ⊓ spaces L) = _ := (On.indep_compl (T.on_K y C) (on_spaces s.root)).rk_inf
  have b : exc (T.space ⊓ spaces L) (starRelations₂ T L α) ≤ _ * Stars.jets L α := S.star_le s
  have e := (v.excess_star_eq_mul_jets t m s c).ge.trans (excess_mono₃ le_rfl (sup_le_sup_left (inf_le_left (b := spaces L)) _))
  rw [Hulls.exc_sup_eq_sub_of_le (inf_le_inf_right _ (T.K_le ..))] at e
  rw [excess_eq_rank_sub_rank_inf₂ (T.K _ C ⊓ _), r, S.rk_K c, inf_assoc, inf_comm (T.K _ C)] at e ⊢
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂] at a
  linarith

theorem rawHull_cells_le (f : ∀ i, S.Fits (L i) (α i)) (wide : S.bound * ∑ i, (α i).peak ≤ T.width) (c : S.Fits T (∑ i, A i))
    (b : ∀ i, Margin (α i) (A i) (B i)) (k : ∀ i, K i ≤ (L i).K x (B i)) (i : ∀ i, InGraphs (α i) β (φ i)) (n : 0 ≤ Λ) :
    (v.pad T β * ∏ i, sys (K i) ((L i).K v.pt (φ i))).raw v.const Λ ≤
      T.unit * ((T.width + ∑ i, ((L i).width + S.bound * (α i).peak)) ^ 2 - (∑ i, A i).area) * Stars.jets L α := by
  have mono (r : Finset ι) (M : Sys Ω) : (M * ∏ i ∈ r, sys (K i) ((L i).K v.pt (φ i))).raw v.const Λ ≤
      (M * ∏ i ∈ r, sys ((L i).K x (B i)) ((L i).K v.pt (φ i))).raw v.const Λ := by
    induction r using Finset.cons_induction generalizing M with
    | empty => rfl
    | cons i r _ h =>
      rw [prod_cons, prod_cons, ← mul_assoc]
      refine (h _).trans ?_
      rw [mul_assoc, mul_left_comm, mul_left_comm M]
      exact Sys.unnormalizedHull_mul_mono n (k i) le_rfl _
  obtain ⟨g, r, d⟩ := Frame.exists_moves T.countable L
  have s : S.IsStar T (fun i => (L i).move (g i)) α := ⟨v.subset t, wide, fun i => (f i).move _, fun i => (r i).symm, d⟩
  have m' i := v.move_mem (m i) (g i)
  have e : ∏ i, sys ((L i).K x (B i)) ((L i).K v.pt (φ i)) = _ :=
    (prod_congr rfl fun i _ => (sys_perm (g i) ..).symm).trans (prod_sys_sub d (fun i => ((L i).move (g i)).on_K x (B i)) φ v.pt)
  grw [mono, e, pad, sys_mul T.on_space (T.on_K ..) (inf_induction (Class.top _) (fun _ a _ b => Class.inf _ a b) fun j _ =>
    On.compl (Frame.on_K ..) (s.root j)) (on_kernels s.root ..), Sys.raw_sys_eq_unnormalisedHull, rawHull_le n (v.const_starRelations t m' s), excess_eq_zero₂.2 (starRelations_le₂ i _),
    space_inf_kernels_le_ties_sup s c b, excess_sup_le₂, v.excess_cell_ties_le t m' s c]
  simp [Stars.jets]

end Var
end SteinbergRankThree.Surface

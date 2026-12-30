import Gln.GaussianModel.SteinbergRankThree.Surface.Jets
import Gln.GaussianModel.MaassForms.Variety.Hull.Product
namespace SteinbergRankThree.Surface
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hulls Filter Topology Finset

variable {Ω : Lin} [Tensor Ω] {G : HaarGroup} {P ι : Type} [MulAction G P] {T : Frame Ω G P} {L : ι → Frame Ω G P} {α : ι → Profile G} {β : Profile G}

theorem excess_top_sup_kernel (d : Pairwise fun i j => Disjoint (L i).sites (L j).sites) (α : ι → Profile G) (x) (s : Finset ι) :
    exc ⊤ (s.sup fun i => (L i).K x (α i)) = ∏ i ∈ s, (exc ⊤ (L i).space + exc (L i).space ((L i).K x (α i))) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s n h =>
    rw [prod_cons, ← h, sup_cons, ← inf_idem ⊤, excess_inf_sup_of_on_compl₂ (Class.top _) ((L i).on_K ..) (Class.top _)
      (Class.finsetSup _ fun j m => On.compl ((L j).on_K ..) (d fun e => n (e ▸ m)))]
    simp [excess_of_ge₂]

variable [Complete Ω] [Fintype ι] {S : Surface Ω G P} (s : S.IsStar T L α) (f : S.Fits T β)
include s f

theorem excess_star_sup_kernel_le (x) : exc T.space ((univ.sup fun i => T.D (L i) (α i)) ⊔ T.K x β) ≤
    exc T.space (T.K x β) * ∏ i, (exc ⊤ (L i).space + (L i).unit * (α i).area) := by
  have w (i) : S.Fits T (α i) := ⟨s.mem, (s.fits i).small,
    (mul_le_mul_of_nonneg_left (single_le_sum (fun j _ => (α j).peak_nonneg) (mem_univ i)) S.bound_pos.le).trans s.wide⟩
  let c (δ) := ∏ i, (exc ⊤ (L i).space + (L i).unit * ((α i).area + δ))
  refine ge_of_tendsto (x := 𝓝[>] 0) (f := fun δ => exc T.space (T.K x β) * c δ)
    ((Continuous.tendsto' (by fun_prop) _ _ (by simp [c])).mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall fun δ p => ?_)
  choose χ i _ _ r using fun i => (α i).exists_outside univ_mem p
  set D := univ.sup fun i => T.D (L i) (α i)
  refine thin_layer_induction bot_le (p := fun C => exc T.space (D ⊔ T.K x C) ≤ exc T.space (T.K x C) * c δ) (by simp [T.K_zero, excess_eq_zero₂.2]) ?_
  filter_upwards [eventually_all.2 fun j => S.thin_le_D_sup (i j)] with γ h A u _ l ih
  have b := T.K_anti x (le_self_add : A ≤ A + γ.about u)
  replace h (j) := h j (w j) (s.fits j) (s.root j) x u (f.mono l) le_rfl
  generalize A + γ.about u = C at b h
  have o (j) : On T.sitesᶜ ((L j).K (u • x) (χ j)) := On.compl ((L j).on_K ..) (s.root j)
  have k := inf_pow_finsetSup (s := univ) fun j _ => On.indep_compl (T.on_K x A) (o j)
  have e := excess_inf_sup_of_on_compl₂ (T.on_K x A) (T.on_K x C) (Class.top _) (Class.finsetSup (s := univ) _ fun j _ => o j)
  simp only [pow_unit] at k
  rw [inf_top_eq, excess_top_sup_kernel s.leaves] at e
  have m : exc (T.K x A) (D ⊔ T.K x C) ≤ exc (T.K x A) (T.K x C) * c δ := by
    refine le_trans ?_ (e.trans_le ?_)
    · rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]
      refine sub_le_sub_left (rk_mono (le_inf inf_le_left ?_)) _
      rw [sup_comm, ← inf_sup_assoc_of_le _ b, k]
      exact sup_le (Finset.sup_le fun j m => (h j).trans (sup_le_sup (le_sup (f := fun i => T.D (L i) (α i)) m) inf_le_left)) le_sup_right
    unfold c; gcongr with j
    exacts [exc_nonneg .., fun _ _ => add_nonneg (exc_nonneg ..) (exc_nonneg ..),
      ((L j).excess_space_le₂ ..).trans (mul_le_mul_of_nonneg_left (r j) (L j).unit_pos.le)]
  have t := (excess_triangle₄ T.space _ (D ⊔ T.K x C)).trans (add_le_add ih (excess_sup_le₂ ..))
  rw [excess_eq_zero₂.2 le_sup_left] at t
  simp only [excess_of_ge₂, b, T.K_le] at t m ⊢; linarith

theorem Var.rk_star_sup_K_le [IsRich Ω] (v : S.Var) (m : T ∈ v.frames) (l : ∀ i, L i ∈ v.frames) (y) :
    rk ((univ.sup fun i => T.D (L i) (α i)) ⊔ T.K v.pt β) ≤ rk ((univ.sup fun i => T.D (L i) (α i)) ⊔ T.K y β) := by
  have w (i) : S.Fits T (α i) := ⟨s.mem, (s.fits i).small,
    (mul_le_mul_of_nonneg_left (single_le_sum (fun j _ => (α j).peak_nonneg) (mem_univ i)) S.bound_pos.le).trans s.wide⟩
  have d (i) : v.dom T ((L i).K v.pt (α i)) := ⟨v.field_K (l i) _, On.compl ((L i).on_K ..) (s.root i)⟩
  have j (r : Finset ι) : v.jets T β (r.sup fun i => (L i).K v.pt (α i)) = (r.sup fun i => T.D (L i) (α i)) ⊔ T.K v.pt β := by
    induction r using Finset.cons_induction with
    | empty => simp [v.jets_const m f, Frame.mark]
    | cons i r _ h =>
      rw [sup_cons, v.jets_sup m f (d i) (Class.finsetSup _ fun i _ => d i), h, v.jets_K m f (l i) (s.root i) (w i) (s.fits i), sup_cons,
        ← sup_sup_distrib_right]
  have e := v.rk_jets m f (Class.finsetSup (s := univ) _ fun i _ => d i)
  have a := excess_star_sup_kernel_le s f y
  have b := excess_top_sup_kernel s.leaves α v.pt univ
  simp only [S.exc_K (s.fits _)] at b
  rw [← b, S.exc_K f, excess_of_ge₂ le_top, excess_of_ge₂ (by simp), T.rk_space] at a
  rw [j, pow_unit, S.rk_K f] at e
  simp at a; linarith

end SteinbergRankThree.Surface

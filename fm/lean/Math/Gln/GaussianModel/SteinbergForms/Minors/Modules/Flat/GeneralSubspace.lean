import Gln.GaussianModel.SteinbergForms.Minors.Modules.Flat.DiagonalSums
import Gln.GaussianModel.SteinbergForms.Variety.Sections
import Gln.GaussianModel.SteinbergForms.Variety.Extension.GenericPoints

noncomputable section
namespace SteinbergForms.Minors.Modules
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset SteinbergForms.Stars

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P ι J : Type} [MulAction G P] [Fintype ι] [Fintype J] {S : Variety Ω G P}
  {T B Z : Frame Ω G P} {X C : Ω.Sub Unit} {ψ β : Cell G} {Q H : Set Site} {r : ℝ}

theorem eventually_le_excess {L : J → Frame Ω G P} {α} (s : S.IsStar T L α) (f : S.Fits B β)
    (l : r < B.unit * β.area * (T.unit * G.vol (T.width + ∑ j, ((L j).width - S.bound • (α j).peak)) * jets L α)) :
    ∀ᶠ p : Finset P in atTop, ∀ H C, B.sites ⊆ H → Disjoint H T.sites → (∀ j, Disjoint H (L j).sites) → On H C → C ≤ B.space →
      (∀ y ∈ p, B.space ≤ C ⊔ B.K y β) → r ≤ exc (C ⊓ (T.space ⊓ spaces L)) (T.D B β ⊔ starRelations T L α) := by
  classical
  obtain ⟨δ, l, (p : 0 < δ)⟩ := (((((β.tendsto_area_lower.mono_left nhdsWithin_le_nhds).const_mul _).mul (((tendsto_jets L α).const_mul _).sub
    (tendsto_id.mono_left nhdsWithin_le_nhds))).eventually_const_lt (by rwa [sub_zero])).and self_mem_nhdsWithin).exists
  have le (j) := Cell.peak_mono ((α j).lower_le_self δ); have b := S.bound_pos.le
  obtain ⟨κ, _, y, γ, t, -, k, -⟩ := exists_thin_list (α := fun j => (α j).lower δ) { s with
    wide := le_trans (by gcongr; exact Cell.lower_le_self ..) s.wide, fits j := (s.fits j).lower δ }
      ((β.thin_inGraphs p).and (eventually_all.2 fun j => (α j).thin_inGraphs p)) p rfl rfl
  filter_upwards [eventually_ge_atTop (univ.image y)] with q m H C sub d d' o c spans
  refine le_trans ?_ ((mul_excess_finsetInf_le (c := B.unit * (β.lower δ).area) (M := fun j => T.K (y j) (γ j) ⊔ kernels L (fun j => (α j).lower δ) (y j)) o
    (fun j => On.mono (B.on_K (y j) (β.lower δ)) sub) (Class.inf _ (On.mono T.on_space d.subset_compl_left) (on_spaces d'))
    (fun j => Class.sup _ (On.mono (T.on_K ..) d.subset_compl_left) (on_kernels d' ..)) (fun j => ?_) univ).trans <| excess_mono₃ le_rfl <|
      Finset.le_inf fun j _ => sup_le ((T.D_le_box B (y j) (t j).1).trans (by unfold Frame.box; order)) (le_sup_of_le_right (starRelations_le (t j).2 _)))
  · refine l.le.trans (mul_le_mul_of_nonneg_left (le_trans ?_ k) (mul_nonneg B.unit_pos.le (Cell.area_nonneg _)))
    refine sub_le_sub_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (G.vol_mono ?_ ?_) T.unit_pos.le) (jets_nonneg ..)) _
    · rw [sum_sub_distrib, ← smul_sum, ← add_sub_assoc, sub_nonneg]
      exact le_add_of_le_of_nonneg s.wide (sum_nonneg fun _ _ => (Frame.width_pos _).le)
    gcongr; exact Cell.lower_le_self ..
  rw [← S.exc_K (f.lower δ) (y j)]
  exact (excess_mono₃ c le_rfl).antisymm ((excess_mono₃ ((spans (y j) (m (by simp))).trans (sup_le_sup_left (B.K_anti _ (β.lower_le_self δ)) _)) le_rfl).trans (by simp [exc]))

def General (T : Tuple Ω G P ι) (α : ι → Cell G) (Q : Set Site) (p : Finset P) (C : Ω.Sub Unit) : Prop := ∃ (H : ι → Set Site) (D : ι → Ω.Sub Unit),
  univ.inf D = C ∧ Pairwise (fun i j => Disjoint (H i) (H j)) ∧ ∀ i, Room Q (T.frame i).sites (H i) ∧ On (H i) (D i) ∧ D i ≤ (T.frame i).space ∧
    rk (D i) = (T.frame i).unit * (α i).area ∧ ∀ y ∈ p, (T.frame i).space ≤ D i ⊔ (T.frame i).K y (α i)

theorem General.spec {T : Tuple Ω G P ι} {α p} : General T α Q p C → On Qᶜ C ∧ C ≤ T.space ∧ rk C = T.unit * ∏ i, (α i).area := by
  rintro ⟨H, D, rfl, d, h⟩
  refine ⟨Class.finsetInf _ fun i _ => On.mono (h i).2.1 (h i).1.off.subset_compl_left, inf_mono_fun fun i _ => (h i).2.2.1, ?_⟩
  simpa [(h _).2.2.2.1, prod_mul_distrib, Tuple.unit] using excess_finsetInf (s := univ) (Y := fun _ => ⊥) d fun i _ => ⟨(h i).2.1, Class.bot _⟩

variable [IsRich Ω]

theorem exists_general {T : Tuple Ω G P ι} {α : ι → Cell G} (f : ∀ i, S.Fits (T.frame i) (α i)) (c : Q.Countable) (d : Disjoint Q T.sites) (p) :
    ∃ C, General T α Q p C := by
  obtain ⟨H, d, room⟩ := exists_rooms c (T.frame · |>.countable) T.disjoint (d.mono_right <| T.subset_sites ·)
  suffices ∀ i, ∃ D, On (H i) D ∧ D ≤ (T.frame i).space ∧ rk D = (T.frame i).unit * (α i).area ∧ ∀ y ∈ p, (T.frame i).space ≤ D ⊔ (T.frame i).K y (α i) by
    choose D h using this; exact ⟨_, H, D, rfl, d, fun i => ⟨room i, h i⟩⟩
  intro i
  obtain ⟨D, -, l, e, h⟩ := (rich_top : (⊤ : SubField Ω).Rich).exists_general (Y := fun y : p => (T.frame i).K y (α i)) (fun _ => auxiliaryOperator_top) trivial
    (mul_nonneg (T.frame i).unit_pos.le (α i).area_nonneg) ((S.exc_K (f i) S.nonempty.some).ge.trans (excess_le_rk₂ ..))
  obtain ⟨U, u, o⟩ := exists_on D
  obtain ⟨g, fix, sub⟩ := SteinbergRankThree.Near.exists_perm_into (T.frame i).countable u (room i).infinite
  have k := On.fixed (T.frame i).on_space fix
  refine ⟨perm g D, On.mono (On.image o g) (sub.trans (Set.union_subset (room i).subset le_rfl)), k ▸ (perm g).mono l, by simpa, fun y m => ?_⟩
  rw [← k, ← On.fixed ((T.frame i).on_K ..) fix, ← Hom.map_sup]
  exact (perm g).mono (eq_of_le_of_rk_le (sup_le l (Frame.K_le ..)) (by
    have := h ⟨y, m⟩
    rw [← S.exc_K (f i) y, min_self] at this; simpa [exc] using this.ge)).ge

theorem le_D_of_thin (f : S.Fits T ψ) (f' : S.Fits Z ψ) (d : Disjoint T.sites Z.sites) (l : X ≤ T.space)
    (h : ∀ δ > 0, ∀ᶠ γ in G.thin, ∀ x, X ≤ T.K x γ ⊔ Z.K x (ψ.lower δ)) : X ≤ T.D Z ψ := by
  refine ge_of_tendsto ((T.tendsto_D_lower Z ψ).mono_left (nhdsWithin_le_nhds (s := .Ioi 0))) (eventually_nhdsWithin_of_forall fun δ p => ?_)
  obtain ⟨_, _, _, _, _, _, S', e, v, c, a, -⟩ := S.exists_var
  have m := a.ge (e.mem f.mem); have m' := a.ge (e.mem f'.mem); have x := c.ge (e.emb.range_self X)
  replace l := (e.emb.mono l).trans (e.space_eq f.mem).ge
  rw [← e.emb.le_iff, ← e.D_eq f.mem f'.mem d, ← v.Γ_K m m' ((e.disjoint f.mem f'.mem).2 d) (e.fits (f.lower δ)) (e.fits (f'.lower δ))]
  refine Variety.Var.IsSection.le_Γ ⟨x, by simpa, fun {ε} q => (h δ p).mono fun γ h => (excess_eq_zero₂.2 ?_).trans_le (mul_nonneg q.le γ.area_nonneg)⟩
  rw [Frame.mark, Lin.Sub.pow_unit, Lin.Sub.pow_unit, ← sup_inf_assoc_of_le _ (Frame.K_le ..)]
  exact le_inf (excess_eq_zero₂.1 (tendsto_nhds_unique ((v.tendsto_excess₂ (v.values_const x) ((v.values_K m γ).sup (v.values_K m' _))).comp e.tendsto_generic)
    (tendsto_const_nhds.congr fun y => (excess_eq_zero₂.2 (by simpa [e.K_eq f.mem, e.K_eq f'.mem] using e.emb.mono (h y))).symm))) l

theorem mul_excess_le_excess_inf_sup (f : S.Fits T ψ) (f' : S.Fits Z ψ) (d : Disjoint T.sites Z.sites) (b : S.Fits B β) (t : Disjoint B.sites T.sites)
    (z : Disjoint B.sites Z.sites) : B.unit * β.area * exc T.space (T.D Z ψ) ≤ exc (B.space ⊓ T.space) (T.D Z ψ ⊔ T.D B β) := by
  refine le_of_tendsto (((β.tendsto_area_lower.mono_left (nhdsWithin_le_nhds (s := .Ioi 0))).const_mul _).mul_const _)
    (eventually_nhdsWithin_of_forall fun δ p => ?_)
  let M (p : {p : P × Cell G × Cell G // InGraphs β p.2.1 (β.lower δ) ∧ InGraphs ψ p.2.1 p.2.2}) := T.K p.1.1 p.1.2.1 ⊔ Z.K p.1.1 p.1.2.2
  have le : T.space ⊓ ⨅ p, M p ≤ T.D Z ψ := le_D_of_thin f f' d inf_le_left fun _ q =>
    ((β.thin_inGraphs p).and (ψ.thin_inGraphs q)).mono fun _ h x => inf_le_of_right_le (iInf_le M ⟨(x, _, _), h⟩)
  refine (mul_le_mul_of_nonneg_left ((excess_mono₃ le_rfl le).trans (by simp [excess_eq_rank_sub_rank_inf₂])) (mul_nonneg B.unit_pos.le (Cell.area_nonneg _))).trans <|
    le_of_tendsto' ((((continuous_excess₃ (continuous_const (y := T.space)) continuous_id).tendsto _).comp (tendsto_finsetInf M)).const_mul _) fun s => ?_
  refine (mul_excess_finsetInf_le B.on_space (fun p => B.on_K p.1.1 _) (On.mono T.on_space t.subset_compl_left)
    (fun _ => Class.sup _ (On.mono (T.on_K ..) t.subset_compl_left) (On.mono (Z.on_K ..) z.subset_compl_left)) (fun _ => S.exc_K (b.lower δ) _) s).trans <|
      excess_mono₃ le_rfl <| Finset.le_inf fun p _ => (sup_le_sup (T.D_le_box Z p.1.1 p.2.2) (T.D_le_box B p.1.1 p.2.1)).trans (by unfold Frame.box; order)

end SteinbergForms.Minors.Modules

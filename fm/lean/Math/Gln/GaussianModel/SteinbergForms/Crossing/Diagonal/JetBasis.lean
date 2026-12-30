import Gln.GaussianModel.SteinbergForms.Crossing.Diagonal.FrameAbsorption
import Gln.GaussianModel.SteinbergForms.HodgeMetric.RationalSections.KernelTransfer

noncomputable section
namespace SteinbergForms.Crossing.Diagonal
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Finset Filter Topology Filling ValuedField
open SteinbergRankThree (Bop)
open Cover (Algebraic)
open Cover.Lengths (value Reads gaussValueMap)
open HodgeMetricFramesVote (ev)

variable [SteinbergRankThree.Datum] {K : Lin} [Tensor K] [ValuedField K] {n : ℕ} [n.AtLeastTwo] {Y : Fibre n K} {H : Filling.Divisor n} {S U : Set Site} {C m : K.Sub Unit} {ε : ℝ}
set_option linter.unusedSectionVars false

theorem reads_lat (o : On Y.sitesᶜ C) : Y.gauss.Reads H (fun _ => lat C) (lat (Y.gauss.jets H ⊓ C.pow _)) := by
  obtain ⟨c, e⟩ := Cover.Rational.exists_lattice (lat_within_ball C 0)
  obtain ⟨U, l, u, o⟩ := On.exists_countable o
  obtain ⟨S, s, on⟩ := exists_on (Bop.val c).graph
  obtain ⟨g, fix, off⟩ := exists_perm_disjoint u s Y.countable (Set.subset_compl_iff_disjoint_left.1 l)
  replace on : (g • c).On Y.sitesᶜ := by simpa using! On.compl (On.image on g) off
  replace e : (g • c).lattice = lat C := by simp [e, On.fixed o fix]
  have j := on_range (Y.gauss.on_jet H H)
  have := (Frames.List.Reads.ball (v := Y.gauss.toList) (E := H) 0).act (Y.const_mem (g • c)) fun _ => on
  rwa [twist_zero, Frames.List.onJets, Y.gauss.value_const on, Tame.diag_eq_smul on (lies_lat.2 (by rwa [compl_compl])) (lat_within_ball ..), ← Bop.lattice, e,
    lat_smul_lat (On.indep_compl j (On.mono o l)).symm] at this

theorem out_jets {κ : Type} [Fintype κ] {g : Matrix Unit κ _} (mem : ∀ i k, g i k ∈ HodgeMetricFramesVote.all Y Y.sites) (c : On Y.sitesᶜ C) (o : On Y.sitesᶜ m) :
    out 1 (lat (Y.gauss.jets H ⊓ C.pow _)) (lat (Y.gauss.jets H ⊓ m.pow _) ⊔ sub ((gaussValueMap Y g).range.pow _)) ≤
      rk (Y.frame H) * Y.gauss.mean fun y => gens (lat C) (lat m ⊔ sub (ev g y).range) := by
  have a := reads_lat (H := H) c
  have b := ((reads_lat (H := H) o).sup (.finsetSup (fun k => .act .top (mem () k).1.choose_spec (mem () k).2) univ))
  have split {ι : Type} [Finite ι] (C : K.Sub ι) (X) : len (lat C ⊓ ball 0) (ball 1) - len (lat C ⊓ X ⊓ ball 0) (ball 1) = out 1 (lat C) (lat C ⊓ X) := by
    have e {X} (l : X ≤ lat C) : len (X ⊓ ball 0) (ball 1) = len X (twist 1 (lat C)) := by
      rw [inf_eq_left.2 (l.trans (lat_le_ball _)), twist_lat, inf_comm, len_inf_of_le (l.trans (lat_le_sub _))]
    rw [e le_rfl, e inf_le_left]; linarith [size_eq (θ := 1) (inf_le_left : lat C ⊓ X ≤ _)]
  have := congr($(a.len_eq 0 1) - $((a.inf b).len_eq 0 1))
  rw [split, ← mul_sub, ← Weight.map_sub] at this
  refine le_trans (len_mono_right _ (sup_le_sup_right (inf_le_of_right_le (sup_le_sup_left (Finset.sup_le fun k _ => ?_) _)) _) ((within_twist ..).trans_le le_sup_right))
    (this.trans_le (mul_le_mul_of_nonneg_left (Y.gauss.mean.mono (b' := .of_mem fun _ => ⟨gens_nonneg .., gens_le_rk ..⟩) fun y => ?_) (rk_nonneg _)))
  · rw [act_sub, sub_le_sub_iff_le, Lin.Map.image_le_iff, Sections.preimage_pow, gaussValueMap, HodgeMetricFramesVote.range_row]
    exact le_top.trans (Lin.Sub.pow_top.ge.trans (Lin.Sub.pow_mono (Lin.Map.image_le_iff.1 (Finset.le_sup_of_le (mem_univ k) le_rfl))))
  rw [split]
  have := ((((Near.iff_gens (e := (0, gens (lat C) (lat m ⊔ sub (ev g y).range))) (Y := lat m ⊔ sub (ev g y).range) (lat_within_ball C 0)).2
    ⟨le_rfl, by rw [twist_zero]⟩).inf (lat C)).left (le_inf le_rfl le_rfl)).out_le zero_le_one
  rw [twist_zero, len_self, zero_add, one_mul] at this
  refine this.trans_eq' ?_
  simp only [HodgeMetricFramesVote.range_row, sub.map_finsetSup, ← act_sub, Lax.map_top]

variable {P : Type} {G : DimGroup} [MulAction G P] {V : Variety K G P} {pt : Y.Pt → P} {T : Frame K G P} {ψ : Cell G}

theorem exists_basis (t : Algebraic Y pt T) (f : V.Fits T ψ) (u : U.Countable) (l : Y.sites ⊆ U) (d : Disjoint U T.sites) (p : 0 < ε) : ∃ m ≤ T.space, On Uᶜ m ∧ rk m = T.unit * ψ.area ∧
    Near (ε, ε) (lat (Y.gauss.jets H ⊓ T.space.pow _)) (lat (Y.gauss.jets H ⊓ m.pow _) ⊔ sub ((value Y fun y => T.K (pt y) ψ).pow _)) := by
  have r := t.reads (d.mono_left l) ψ
  obtain ⟨τ, τ₀, one, half⟩ := ((eventually_le_nhds one_pos).and (eventually_le_nhds (half_pos p))).exists_gt
  obtain ⟨δ, z, small, tiny⟩ := (((Continuous.tendsto' (f := fun x => rk (Y.frame H) * (2 * x)) (by fun_prop) 0 0 (by simp)).eventually_le_const (mul_pos τ₀ τ₀)).and
    ((Continuous.tendsto' (f := fun x : ℝ => Y.dim H * x) (by fun_prop) 0 0 (by simp)).eventually_le_const τ₀)).exists_gt
  obtain ⟨κ, _, g, mem, near⟩ := Cover.Lengths.exists_range (t ψ) T.countable (d.mono_left l) (fun _ => T.on_K ..) z
  have := Fintype.ofFinite κ
  wlog off : ∃ S : Set Site, S.Countable ∧ Disjoint U S ∧ ∀ k y, (g () k y).On S generalizing g with h
  · obtain ⟨S, s, o⟩ := Y.exists_sites (mem () · |>.1)
    obtain ⟨π, fix, off⟩ := exists_perm_disjoint T.countable s u d
    have on (k y) : (π • g () k y).On (π '' S) := by simpa using! On.image (o k y) π
    refine h (g.map (π • ·)) (fun _ k => ⟨(mem () k).1.imp fun _ => Y.perm_mem π, fun y => On.compl (on k y) (off.mono_left l)⟩)
      (near.trans_eq' (congrArg _ (funext fun y => ?_))) ⟨_, s.image _, off, on⟩
    rw [← (perm π).dist_eq, On.fixed (T.on_K ..) fix, Cover.Lengths.ev_smul]; simp
  obtain ⟨S, s, off, o⟩ := off
  have on (y) : On S (ev g y).range := HodgeMetricFramesVote.range_row g y ▸ (On S).finsetSup fun k _ => on_range (o k y)
  have old : Y.gauss.mean.IsMeanExchangeable fun y => (ev g y).range := by simpa [Lin.Map.range, Lin.Map.image, Lin.Sub.relImage_top] using! (Y.gauss.base_graph_of_matrix_mem_ring (mem · · |>.1)).map .snd
  obtain ⟨M, le, few, gen⟩ := Cover.Rational.exists_le_rk_span_le_and_gens_le (w := Y.gauss.mean) (Z := fun y => (ev g y).range) (U := lat T.space) (ε := 2 * δ) _ s on .rfl (mul_nonneg T.unit_pos.le ψ.area_nonneg) <|
    ((Y.gauss.mean.mono fun y => by grw [excess_self₃, excess_triangle₄ _ (T.K (pt y) ψ), V.exc_K f, excess_le_dist₂, dist_comm]; simp).trans near).trans_lt (by linarith)
  obtain ⟨m, -, big, below, rank⟩ := (IsRich.out (k := K)).exists_between trivial trivial (show span M ≤ T.space by simpa using le.within.span_le) few (V.exc_K f (pt Y.gauss.mean.nonempty.some) ▸ excess_le_rk₂ ..)
  obtain ⟨W, w, lies⟩ := exists_on m
  obtain ⟨π, fix, far⟩ := exists_perm_disjoint (T.countable.union s) w u (d.union_right off)
  have k := On.compl (On.image lies π) far
  have e := On.fixed (On.inl T.on_space) fix
  refine ⟨perm π m, ((perm π).mono below).trans e.le, k, by simpa, ?_⟩
  have x := Near.of_out (e := (τ, τ)) (lat_within_ball ..) τ₀ one ((out_jets (H := H) mem (On.compl T.on_space (d.mono_left l)) (On.mono k (Set.compl_subset_compl.2 l))).trans
    ((mul_le_mul_of_nonneg_left (le_trans (Y.gauss.mean.mono (fun y => by
      rw [← gens_move π _ (M ⊔ _), Hom.map_sup, move_lat, move_sub, e, On.fixed (On.inr (on y)) fix, ← move_lat]
      gcongr; exact le_lat_iff.2 ⟨big, le.trans (lat_le_ball _)⟩) (.of_mem fun _ => ⟨gens_nonneg .., gens_le_rk ..⟩) (.of_mem fun _ => ⟨gens_nonneg .., gens_le_rk ..⟩)) gen) (rk_nonneg _)).trans small))
  refine (x.trans (((Near.near_of_excess_le₂ (e := (0, τ)) le_rfl ?_).add _).mono (sup_comm ..).le (sup_comm ..).le)).weaken
  grw [Twigs.excess_pow₄, excess_le_dist₂, (Reads.top.image mem).dist_eq r, near]; simpa

theorem End.exists_basis (E : End Y H) (t : Algebraic Y pt T) (f : V.Fits T ψ) (u : U.Countable) (l : E.sites ⊆ U) (d : Disjoint U T.sites) (p : 0 < ε) :
    ∃ m ≤ T.space, On Uᶜ m ∧ rk m = T.unit * ψ.area ∧ Near (ε, ε) (E.M T.space H) (E.M m H ⊔ sub (E.val pt T ψ)) := by
  have le : Y.sites ∪ E.spare ⊆ ⇑E.π⁻¹ '' U := fun s h => ⟨E.π s, l (h.imp (⟨s, ·, rfl⟩) fun h => (E.image_eq E.disjoint).le ⟨s, h, rfl⟩), by simp⟩
  obtain ⟨m, below, o, r, near⟩ := Diagonal.exists_basis (H := H) (algebraic_move t E.π⁻¹) (f.move _) (u.image _) (le_sup_left.trans le) ((Set.disjoint_image_iff E.π⁻¹.injective).2 d) p
  have e {C} (o : On (Y.sites ∪ E.spare)ᶜ C) : move E.π (E.pack.act (lat (Y.gauss.jets H ⊓ C.pow _))) = E.M (perm E.π C) H := by
    have a := On.mono (on_sites_frameSections (D := H) (H := H)) E.sites_subset_compl_spare; have b := On.mono o (Set.compl_subset_compl.2 le_sup_right)
    erw [(E.pack_lat ((On _).inf a ((On _).pow b))).1]; rw [← E.pack_inf a b, move_lat, Hom.map_inf]; rfl
  refine ⟨perm E.π m, by simpa using (perm E.π).mono below, by simpa only [E.π.image_compl, Equiv.Perm.inv_def, E.π.image_symm_image] using On.image o E.π, by simpa, ?_⟩
  refine ((near.act E.pack).move E.π).mono ((e (On.compl (Frame.on_space _) (E.apart (d.mono_left l)))).ge.trans' (by simp)) ?_
  grw [act_sup, Hom.map_sup, e (On.mono o (Set.compl_subset_compl.2 le)), act_sub, image_pow_le (On.indep_compl E.on_pack (E.off_value t (d.mono_left l) ψ)), Twigs.pow_unit, move_sub]; rfl

end SteinbergForms.Crossing.Diagonal

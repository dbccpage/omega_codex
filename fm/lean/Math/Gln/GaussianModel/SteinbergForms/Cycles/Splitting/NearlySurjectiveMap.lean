import Gln.GaussianModel.SteinbergForms.Cycles.Splitting.MergingWithCoefficients
import Gln.GaussianModel.SteinbergForms.Cycles.ScalarSections.UltraproductRanks
import Gln.GaussianModel.SteinbergForms.Cycles.Splitting.ScalarSectionAxioms

noncomputable section
namespace SteinbergForms.Cycle.Split
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset
open Minors.Modules (hang on_hang on_D)

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P ι : Type} [MulAction G P] [Fintype ι] {ε δ η t v : ℝ}
  {U : Set Site} {C C' c c' : Ω.Sub Unit} {S : Variety Ω G P} {F₀ F : S.Ground} {Y : Sheaf Ω G P ι} {M N M' : Tuple Ω G P ι} {cells : Finset (Cell G)}
set_option linter.unusedSectionVars false

structure MergedFrameTriple (F : S.Ground) (U : Set Site) (M N M' : Tuple Ω G P ι) (t : ℝ) : Prop where
  countable : U.Countable
  mem (i) : M.frame i ∈ F.frames ∧ N.frame i ∈ F.frames ∧ M'.frame i ∈ F.frames
  apart : Disjoint U M.sites ∧ Disjoint (U ∪ M.sites) N.sites ∧ Disjoint (U ∪ M.sites ∪ N.sites) M'.sites
  width (i a) : (M.frame i).width a ∈ Set.Icc t⁻¹ t ∧ (N.frame i).width a ∈ Set.Icc t⁻¹ t
  sum (i) : (M'.frame i).width = (N.frame i).width + (M.frame i).width

variable (G ι) in
theorem exists_bare (t : ℝ) : ∃ ρ : ℝ, ∀ {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {P : Type} [MulAction G P] {S : Variety Ω G P} [S.Smooth] {F : S.Ground}
    {U} {M N M' Y : Tuple Ω G P ι} {ψ : ι → Cell G}, MergedFrameTriple F U M N M' t → Y.sites ⊆ U → 
      (∀ i, S.bound • (ψ i).peak ≤ (N.frame i).width ⊓ (M.frame i).width) →
      ∀ cells : Finset (Cell G), ∀ η > 0, ∀ᶠ α in G.thin, ∃ (b c : Ω.Sub Unit) (f : Ω.Map Unit Unit), zone F.const (U ∪ M.sites)ᶜ b ∧
        zone F.const (U ∪ M'.sites)ᶜ c ∧ (zone F.const Uᶜ).HasMap f ∧ b ≤ N.space ∧ 0 < rk c ∧ rk b * M.unit ≤ ρ * (rk c * M'.unit) ∧ f.range ≤ c ⊓ M'.space ∧
        exc (c ⊓ M'.space) (f.image (b ⊓ M.space)) ≤ η * rk c ∧ exc (f.image (hang N M fun _ => α)) ⊥ ≤ η * rk c ∧
        exc (f.image (hang N Y ψ)) (hang M' Y ψ) ≤ η * rk c ∧ exc (f.image (hang M Y ψ)) (hang M' Y ψ) ≤ η * rk c ∧
        ∀ i x, ∀ β ∈ cells, S.Fits (M.frame i) β → exc (f.image ((M.frame i).K x β)) ((M'.frame i).K x β) ≤ η * rk c := by
  obtain ⟨ρ, onto⟩ := exists_onto G t
  refine ⟨ρ ^ Fintype.card ι, fun {Ω _ _ _ P _ S _ F U M N M' Y ψ} h sub fit cells η pos => ?_⟩
  obtain ⟨d₁, d₂, d₃⟩ := h.apart
  let V (i) := (M.frame i).sites ∪ (N.frame i).sites ∪ (M'.frame i).sites
  have cv (i) : (V i).Countable := ((M.frame i).countable.union (N.frame i).countable).union (M'.frame i).countable
  obtain ⟨Z, z, dis⟩ := exists_zones h.countable cv (fun i => by unfold V; sites [M.subset_sites i, N.subset_sites i, M'.subset_sites i]) fun i j n => by
    unfold V; sites [M.subset_sites i, N.subset_sites i, M'.subset_sites i, M.subset_sites j, N.subset_sites j, M'.subset_sites j, M.disjoint n, N.disjoint n, M'.disjoint n]
  obtain ⟨δ, p, small⟩ := exists_pos_mul_lt pos (Fintype.card ι + 1)
  have key (i) : ∀ᶠ α in G.thin, ∃ (b c : Ω.Sub Unit) (f : Ω.Map Unit Unit), zone F.const (Z i \ (M.frame i).sites) b ∧ zone F.const (Z i \ V i) c ∧
      (zone F.const Uᶜ).HasMap f ∧ b ≤ (N.frame i).space ∧ 0 < rk c ∧ rk b * (M.frame i).unit ≤ ρ * (rk c * (M'.frame i).unit) ∧
      f.range ≤ c ⊓ (M'.frame i).space ∧ letI e := δ * rk (c ⊓ (M'.frame i).space)
      exc (c ⊓ (M'.frame i).space) (f.image (b ⊓ (M.frame i).space)) ≤ e ∧ exc (f.image ((N.frame i).D (M.frame i) α)) ⊥ ≤ e ∧
      exc (f.image ((N.frame i).D (Y.frame i) (ψ i))) ((M'.frame i).D (Y.frame i) (ψ i)) ≤ e ∧
      exc (f.image ((M.frame i).D (Y.frame i) (ψ i))) ((M'.frame i).D (Y.frame i) (ψ i)) ≤ e ∧
      ∀ x, ∀ β ∈ cells, S.Fits (M.frame i) β → exc (f.image ((M.frame i).K x β)) ((M'.frame i).K x β) ≤ e := by
    obtain ⟨m, n, m'⟩ := h.mem i; obtain ⟨z₁, z₂, z₃⟩ := z i
    have d := d₂.mono (le_sup_of_le_right (M.subset_sites i)) (N.subset_sites i)
    have := (M.frame i).unit_pos; have := (N.frame i).unit_pos; have := (M'.frame i).unit_pos; have := (M'.frame i).rk_pos
    have join := thin_joins (T := N.frame i) (L := fun _ : Unit => M.frame i) (ε := δ * rk (M'.frame i).space / 2) ((Frames.IsFamily.single (F.subset m)).cons (F.subset n) fun _ => d.symm)
      (Option.forall.2 ⟨n, fun _ => m⟩) m' (by simp [h.sum]) h.countable (cv i) (by simp [Option.forall, V]; constructor <;> sites) (z₃.mono_right (by simp [z₁, Set.subset_union_right.trans z₁]))
      cells (fun _ => Y.frame i) id (fun _ => ψ i) (fun j => ⟨(Y.subset_sites i).trans sub, (fit i).trans (by cases j <;> simp)⟩) (by positivity)
    filter_upwards [(tendsto_pi.2 fun _ : Unit => tendsto_id).eventually join, Cell.thin_ne_zero,
      Cell.tendsto_star_thin.eventually (onto F (δ * rk (M'.frame i).space / 2 / (M'.frame i).unit) (by positivity)),
      Cell.tendsto_area_thin.eventually_le_const (u := (M'.frame i).unit / ((N.frame i).unit * (M.frame i).unit)) (by positivity)] with α join ne onto le
    have := Cell.area_pos.2 ne
    obtain ⟨b, cb, ob, lb, rb, eb⟩ := onto _ m _ n d (h.width i)
    obtain ⟨T, off, ct, ot⟩ := On.exists_countable ob
    obtain ⟨g, fix, into⟩ := exists_perm_into z₂ (cv i) ct z₁
    have om : On (V i) _ := On.inl (On.inl (M.frame i).on_space); have on : On (V i) _ := On.inl (On.inr (N.frame i).on_space)
    obtain ⟨c, zc, rc⟩ := exists_rk_zone (U := Z i \ V i) (t := (N.frame i).unit * ((M.frame i).unit * α.area) / (M'.frame i).unit) F.rich
      (fun h => z₂ ((h.union (cv i)).mono (by simp))) (by positivity) (by field_simp at le ⊢; linarith)
    obtain ⟨f, j, diag⟩ := join ⊤ c (Class.top _) (zone_mono (by clear * - z₃; unfold V; sites) zc) (by rw [rc]; positivity) (by simp [Stars.jets, rc]; field_simp)
    have eq : δ * rk (c ⊓ (M'.frame i).space) = δ * rk (M'.frame i).space / 2 * rk c + δ * rk (M'.frame i).space / 2 * rk c := by
      rw [(On.indep zc.2 (On.inr (M'.frame i).on_space) Set.disjoint_sdiff_left).rk_inf]; ring
    have half := eq.ge.trans' (le_add_of_nonneg_left (by have := rk_nonneg c; positivity))
    refine ⟨perm g b, c, f, ⟨F.const.perm_mem g cb, On.mono (On.image ot g) (Set.subset_sdiff.2 ⟨into, ?_⟩)⟩, zc, j.mem,
      On.fixed on fix ▸ (perm g : Emb Ω Ω).mono lb, by rw [rc]; positivity, by grw [Emb.rk_eq, rb, rc, Cell.area_star]; exact le_of_eq (by field_simp), j.range, ?_,
      by simpa [Stars.starRelations] using j.ties.trans half, (diag none).trans half, (diag (some ())).trans half,
      fun x β a b => (j.kernels (some ()) x β a b).trans half⟩
    · rw [← Site.image_of_fix (S := (M.frame i).sites) fun s h => fix s (.inl (.inl h)), Set.disjoint_image_iff g.injective]
      exact Set.subset_compl_iff_disjoint_right.1 off
    rw [← (perm g : Emb Ω Ω).excess_hom_eq, Hom.map_sup, Hom.map_inf, Hom.map_inf, On.fixed om fix, On.fixed on fix, On.fixed (On.inl (Frame.on_D ..)) fix,
      Frame.D_star] at eb
    have ties : rk (f.image ((N.frame i).D (M.frame i) α)) ≤ δ * rk (M'.frame i).space / 2 * rk c := by simpa [Stars.starRelations] using j.ties
    grw [eq, j.onto, show ⊤ ⊓ ((N.frame i).space ⊓ Stars.spaces fun _ : Unit => M.frame i) = (M.frame i).space ⊓ (N.frame i).space by simp [Stars.spaces, inf_comm],
      excess_triangle₄ _ (f.image ((N.frame i).D (M.frame i) α ⊔ (M.frame i).space ⊓ perm g b)), f.excess_image_le₄, eb, f.image_sup, inf_comm (perm g b), excess_sup_left₄, excess_le_rk₂, ties, rc, Cell.area_star]
    exact le_of_eq (by ring)
  filter_upwards [eventually_all.2 key] with α key
  choose b c θ zb zc zθ le pos ratio range onto ties diag diag' ker using key
  choose T inside ct ot using fun i => On.exists_countable (Class.prod _ (On.mono (zb i).2 Set.sdiff_subset) (On.mono (zc i).2 Set.sdiff_subset))
  have ob (i) : On (T i) (b i) := by simpa using Class.map _ (f := .fst) (ot i)
  have oc (i) : On (T i) (c i) := by simpa using Class.map _ (f := .snd) (ot i)
  have y (i) := (Y.subset_sites i).trans sub
  obtain ⟨f, zf, into, one, all⟩ := exists_product_off (Z := fun i => T i ∪ V i ∪ (Y.frame i).sites) (fun i j n => .mono
    (sup_le_sup_right (sup_le (inside i) (z i).1) _) (sup_le_sup_right (sup_le (inside j) (z j).1) _) <|
      ((dis n).sup_right ((z i).2.2.symm.mono_right (y j))).sup_left (((z j).2.2.mono_left (y i)).sup_right (Y.disjoint n)))
    (fun i => ((ct i).union (cv i)).union (Y.frame i).countable) h.countable (fun i => (zθ i).mono (zone_mono (by simp)))
    (fun i => On.inl (Class.inf _ (On.inl (oc i)) (On.inr (On.inr (M'.frame i).on_space)))) range
  have split (a : ι → Ω.Sub Unit) (M : Tuple Ω G P ι) : (univ.inf fun i => a i ⊓ (M.frame i).space) = univ.inf a ⊓ M.space := inf_inf
  have rb := rk_finset dis (fun i => On.mono (zb i).2 Set.sdiff_subset) univ; have rc := rk_finset dis (fun i => On.mono (zc i).2 Set.sdiff_subset) univ
  have bound {n : ℝ} (a : 0 ≤ n) (l : n ≤ Fintype.card ι + 1) : n * (δ * rk (univ.inf fun i => c i ⊓ (M'.frame i).space)) ≤ η * rk (univ.inf c) := by
    rw [split, ← mul_assoc]; exact mul_le_mul (by nlinarith) (rk_mono inf_le_left) (by simp) (by nlinarith)
  have off {M : Tuple Ω G P ι} (l : ∀ i, (M.frame i).sites ⊆ V i) (i) : Z i \ (M.frame i).sites ⊆ (U ∪ M.sites)ᶜ := by
    rintro s ⟨a, b⟩ (c | ⟨_, ⟨j, rfl⟩, c⟩)
    exacts [Set.disjoint_left.1 (z i).2.2 c a, Set.disjoint_left.1 (dis (by rintro rfl; exact b c)) a ((z j).1 (l j c))]
  have s₁ (i) : (M.frame i).sites ⊆ T i ∪ V i ∪ (Y.frame i).sites := fun _ h => .inl (.inr (.inl (.inl h)))
  have s₂ (i) : (N.frame i).sites ⊆ T i ∪ V i ∪ (Y.frame i).sites := fun _ h => .inl (.inr (.inl (.inr h)))
  have s₃ (i) : (M'.frame i).sites ⊆ T i ∪ V i ∪ (Y.frame i).sites := fun _ h => .inl (.inr (.inr h))
  refine ⟨univ.inf b, univ.inf c, f, Class.finsetInf _ fun i _ => zone_mono (off (fun _ _ h => .inl (.inl h)) i) (zb i),
    Class.finsetInf _ fun i _ => zone_mono ((Set.sdiff_subset_sdiff_right Set.subset_union_right).trans (off (fun _ _ => .inr) i)) (zc i), zf,
    inf_mono_fun fun i _ => le i, rc ▸ prod_pos fun i _ => pos i, ?_, into.trans_eq (split ..), ?_, ?_,
    (quotRank_image_sup_le fun i => one (on_D (s₂ i) (by simp)) (on_D (s₃ i) (by simp)) (diag i)).trans (bound (by simp) (by simp)),
    (quotRank_image_sup_le fun i => one (on_D (s₁ i) (by simp)) (on_D (s₃ i) (by simp)) (diag' i)).trans (bound (by simp) (by simp)),
    fun i x β a b => (one (On.mono (Frame.on_K ..) (s₁ i)) (On.mono (Frame.on_K ..) (s₃ i)) (ker i x β a b)).trans (by simpa using bound zero_le_one (by simp))⟩
  · simpa [rb, rc, Tuple.unit, prod_mul_distrib] using prod_le_prod₀ (s := univ) (fun i _ => mul_nonneg (rk_nonneg _) (M.frame i).unit_pos.le) fun i _ => ratio i
  · simpa only [split] using (all (fun i => Class.inf _ (On.inl (On.inl (ob i))) (On.mono (Frame.on_space _) (s₁ i))) onto).trans (bound (by simp) (by simp))
  · simpa [hang] using (quotRank_image_sup_le fun i => one (on_D (s₂ i) (s₁ i)) (Class.bot _) (ties i)).trans (bound (by simp) (by simp))

end SteinbergForms.Cycle.Split

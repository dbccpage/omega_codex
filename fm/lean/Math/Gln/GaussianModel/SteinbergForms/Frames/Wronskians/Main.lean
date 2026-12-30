import Gln.GaussianModel.SteinbergForms.Frames.Wronskians.BoundedRankMaps
import Gln.GaussianModel.SteinbergForms.Frames.Wronskians.StarDimension.NaturalWidth
import Gln.GaussianModel.SteinbergForms.Frames.Wronskians.LargeScaleLimit
import Gln.GaussianModel.SteinbergForms.Frames.Wronskians.OpenSubgroups

namespace SteinbergForms.Wronskian.Limit
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass RankTwoForms Filter Topology SteinbergForms.Stars SteinbergForms.Lam SteinbergForms.Lam.Wronskian
open SteinbergRankThree (AdicField)

theorem exists_sites (ι : Type) [Countable ι] : ∃ R : ι → Set Site, (∀ a, (R a).Countable ∧ (R a).Infinite) ∧ Pairwise fun a b => Disjoint (R a) (R b) :=
  let ⟨u, i, _⟩ := Site.exists_new (ι × ℕ) Set.countable_empty
  ⟨fun a => .range fun n => u (a, n), fun a => ⟨Set.countable_range _, Set.infinite_range_of_injective (i.comp (Prod.mk_right_injective a))⟩,
    fun a b n => by simp [Set.disjoint_range_iff, i.eq_iff, n]⟩

variable [Datum] {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {P I : Type} [MulAction 𝔾 P] {σ : I → Scale} {K E : I → Lin} [∀ i, Tensor (K i)]
  [∀ i, ValuedField (K i)] [∀ i, AdicField (σ i) (K i)] [∀ i, HasLabels (K i)] [∀ i, Tensor (E i)] [∀ i, Complete (E i)]
  {𝒰 : Ultrafilter I} {S : Variety Ω 𝔾 P} {v : S.Var}
  {X : ∀ i, Variety (K i) 𝔾 Lam.Point} {s : I → Width}

theorem wronskians (L : Limit E 𝒰 v (X · |>.frames) s) (lam : ∀ i, (X i).frames = frames (K i)) (small : ∀ i, S.nhd ⊆ (X i).nhd) (large : ∀ i, 1 ≤ s i) :
    v.Wronskians (rate / (m + 1)) := by
  have pos (i) := Width.pos_one.mono (large i)
  have onto {r : ℝ} (p : 0 < r) : ∃ V ∈ 𝓝 (1 : 𝔾), ∀ T ∈ v.frames, ∀ ψ : Cell 𝔾, ψ.supp ⊆ V → r • ψ.peak ≤ T.width →
      ∀ x ∈ Set.range L.pt, exc T.space (T.K x ψ) = T.unit * ψ.area := (exists_onto p).imp fun V => .imp_right fun h U u ψ a b =>
    Set.forall_mem_range.2 (L.onto u fun i T k w => h T (lam i ▸ k) _ ((Cell.supp_scale_subset ..).trans a) (by rwa [w, Cell.peak_scale (pos i), (pos i).smul_mul_le]))
  have frame {T : ∀ i, Frame (K i) 𝔾 Lam.Point} {w R ρ} (p c r) (h : ∀ i, Sized ρ (s i * w) R (T i)) :=
    L.exists_frame (w := w) (R := R) (ρ := ρ) p c r fun i => ⟨(lam i).ge (h i).mem, (h i).width, (h i).sites, (h i).rank⟩
  refine ⟨fun p => (onto p).imp fun V => .imp_right fun h T k ψ a b => excess_eq_of_values L.dense (v.values_const (v.const_space k)) (v.values_K k ψ) (h T k ψ a b),
    fun {h} a b => ?_, fun {h} a => ?_⟩
  · filter_upwards [eventually_spread (ε := h / 3 ⊓ 1 / 2) a b (by positivity), eventually_gt_atTop 0] with n H n0 t w p q
    obtain ⟨⟨ρ, r, H⟩, R, inf, d⟩ := And.intro (H p q S.nhd_mem) (exists_sites (Option (Fin n)))
    obtain ⟨c, c0, wide⟩ := (eventually_all.2 fun a => eventually_all.2 fun j =>
      ((continuous_mul_const (t j)).tendsto' 0 0 (zero_mul _)).eventually_le_const (q a j)).exists_gt
    obtain ⟨V, nhd, onto⟩ := onto c0
    replace nhd := inter_mem nhd S.nhd_mem
    filter_upwards [H, (plateau_support nhd).and (((plateau_peak p).mono fun _ => le_of_eq).and (plateau_ne_zero p))] with ψ H x
    filter_upwards [H, (Cell.thin_support nhd).and ((Cell.thin_peak_le p).and Cell.thin_ne_zero)] with α H y
    have fit : ∀ a, letI φ := Option.elim' α (fun _ : Fin n => ψ) a; φ.supp ⊆ V ∩ S.nhd ∧ φ.peak ≤ t ∧ φ ≠ 0 := Option.rec y fun _ => x
    choose W T N B f root leaf o k using fun i => H (lam i).ge (small i) (large i) inf d
    obtain ⟨W', l, e, z⟩ := frame (p.smul (mul_pos (by positivity) (sub_pos.2 b))) (inf _).1 r root
    choose U u e' z' using fun a => frame (q a) (inf _).1 r (leaf · a)
    obtain ⟨N, B, f, k, c₁, c₂, c₃⟩ := spread u l (Set.countable_iUnion fun _ => (inf _).1) (z ▸ Set.disjoint_iUnion_right.2 fun _ => d (by simp)) o k
    exact ⟨W', l.mem, e, U, fun a => ⟨(u a).mem, e' a⟩, (k.into L.dense l.mem (u · |>.mem) (by simpa only [z']) (fun a _ m => ((fit a).1 m).2) (fit · |>.2.2)
      (fun a => onto _ (u a).mem _ (fun _ m => ((fit a).1 m).1) (e' a ▸ (smul_le_smul_of_nonneg_left (fit a).2.1 c0.le).trans (wide a))) c₁ c₂ c₃
      (by positivity) inf_le_right).mono ((le_div_iff₀' three_pos).1 inf_le_left)⟩
  filter_upwards [eventually_upper a] with n H t b c p b0 c0
  obtain ⟨⟨V, nhd, full⟩, V', nhd', full'⟩ := And.intro (onto b0) (onto c0)
  obtain ⟨⟨Z, o, one, bounded⟩, R, inf, -⟩ := And.intro (exists_isOpen_mem_isCompact_closure (1 : LeafGroup)) (exists_sites Unit)
  have q : ∀ k, (cond k (b • t) (c • t)).Pos := Bool.rec (p.smul c0) (p.smul b0)
  obtain ⟨ρ, r, sized⟩ := exists_sized q o bounded ⟨1, one⟩
  choose T sized using fun k i => show ∃ T : Framing (K i), Sized ρ _ _ T.frame from
    let ⟨_, _, h⟩ := sized (K i) (large i) (inf ()); let ⟨_, _, h⟩ := h k; ⟨_, h⟩
  choose U u w _ using fun k => frame (q k) (inf ()).1 r (sized k)
  obtain ⟨g, -, d⟩ := Frame.exists_moves Set.countable_empty (Option.elim' (U false) fun _ : Fin n => U true)
  obtain ⟨F, l⟩ : ∃ F : ∀ i, Option (Fin n) → Framing (K i), ∀ a, L.IsFrame (fun i => (F i a).frame) ((Option.elim' (U false) (fun _ => U true) a).move (g a)) :=
    ⟨fun i a => (T a.isSome i).copy (g a), fun a => by simp only [Framing.frame_copy]; cases a <;> exact (u _).move _⟩
  filter_upwards [H p b0 c0, plateau_support nhd, plateau_peak p] with ψ H x peak
  filter_upwards [H, Cell.thin_support nhd', Cell.thin_peak_le p] with α H y thin
  obtain ⟨Y, k, -⟩ := L.exists_is (X := fun i => ⨅ x, kernels (F i · |>.frame) (s i • Option.elim' α (fun _ => ψ) ·) x)
    (Set.countable_iUnion fun a => ((Option.elim' (U false) (fun _ => U true) a).move (g a)).countable) fun i =>
      on_iInf fun x => Class.finsetSup _ fun a _ => On.mono (Frame.on_K ..) (Set.subset_iUnion_of_subset a ((l a).sites i))
  refine ⟨_, (u true).mem, _, (u false).mem, w _, w _, g, d, Y, k.const, excess_eq_zero₂.1 (excess_eq_of_values L.dense (v.values_const k.const) (values_kernels (l · |>.mem) _)
    (Set.forall_mem_range.2 fun x => excess_eq_zero₂.2 (k.le (is_kernels l _ x) fun i => iInf_le _ (x i)))), ?_⟩
  refine (le_of_tendsto_of_tendsto' ((is_spaces l).exc k) ((tendsto_jets l _).const_mul _) fun i =>
    H ⟨F i, fun a b n => (d n).mono ((l a).sites i) ((l b).sites i)⟩ (pos i) fun a => ((l a).width i).trans (congrArg _ (by cases a <;> exact w _))).trans_eq ?_
  rw [excess_kernels_eq_prod d]
  refine congrArg _ (Finset.prod_congr rfl fun a _ => (excess_eq_of_values L.dense (v.values_const (v.const_space (l a).mem)) (v.values_K (l a).mem _) ?_).symm)
  cases a
  exacts [full' _ (l _).mem _ y ((smul_le_smul_of_nonneg_left thin c0.le).trans (w false).ge), full _ (l _).mem _ x (peak ▸ (w true).ge)]

end SteinbergForms.Wronskian.Limit

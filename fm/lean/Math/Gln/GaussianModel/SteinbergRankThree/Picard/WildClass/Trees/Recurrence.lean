import Gln.GaussianModel.SteinbergRankThree.Picard.WildClass.Trees.VanishingSections
import Gln.GaussianModel.SteinbergRankThree.Picard.WildClass.Defs
import Gln.GaussianModel.SteinbergRankThree.Lamination.Main
import Gln.GaussianModel.SteinbergRankThree.Surface.Extension.ConstantChange

noncomputable section

namespace SteinbergRankThree.Picard.Wild

open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Half Lam Bundles Function Finset MeasureTheory Filter Topology
open scoped Pointwise

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {ι : Type} [Fintype ι]

theorem count_spaces {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {T L} {α : ι → Profile G} (s : S.IsStar T L α) (z : ∀ i, α i ≠ 0)
    {W p : ℝ} (hw : T.width + ∑ i, (L i).width = W) (hp : S.bound * ∑ i, (α i).peak ≤ p) :
    |count T L α (fun i => (L i).space) - W ^ 2| ≤ 2 * W * p + p ^ 2 := by
  have pos := mul_pos T.unit_pos (Stars.jets_pos L z)
  have w0 : 0 ≤ W := hw ▸ add_nonneg T.width_pos.le (sum_nonneg fun i _ => (L i).width_pos.le)
  have p0 := mul_nonneg S.bound_pos.le (sum_nonneg fun i (_ : i ∈ univ) => (α i).peak_nonneg)
  have hi : count T L α (fun i => (L i).space) ≤ (W + S.bound * ∑ i, (α i).peak) ^ 2 :=
    (div_le_iff₀ pos).2 ((S.star_le s).trans_eq (by rw [sum_add_distrib, ← mul_sum, ← hw, Stars.jets]; ring))
  have lo : (W - S.bound * ∑ i, (α i).peak) ^ 2 ≤ count T L α fun i => (L i).space := le_of_forall_pos_le_add fun ε e => by
    obtain ⟨n, x, β, -, -, l⟩ := S.exists_list s e
    refine sub_le_iff_le_add.1 ((le_div_iff₀ pos).2 ((l.trans_eq' ?_).trans ?_))
    · rw [sum_sub_distrib, ← mul_sum, ← hw, Stars.jets]; ring
    · gcongr; exact Finset.le_inf fun _ _ => le_sup_left
  grw [← hp, abs_le]; constructor <;> linarith [sq_nonneg (S.bound * ∑ i, (α i).peak)]

section

variable {G : HaarGroup} {P : Type} [MulAction G P] (g h : G) (α : Profile G)

def turned : Profile G := (g • α).about h⁻¹

theorem turned_apply (a) : turned g h α a = α (g⁻¹ * a * h) := by simp [turned, mul_assoc]

@[simp] theorem area_turned : (turned g h α).area = α.area := by simp [turned]

@[simp] theorem peak_turned : (turned g h α).peak = α.peak := by simp [turned]

theorem D_turned {K : Lin} [Tensor K] [Complete K] (j : SitedFieldEmbedding K Ω) (R T : Frame K G P) (u π) :
    ((R.translate h).map j).D ((((T.translate g).map j).translate u).move π) α = j (R.D (T.move π) (turned (g * u) h α)) := by
  rw [← Frame.map_translate, ← Frame.map_move, Frame.D_map, Frame.translate_translate, Frame.move_translate, Frame.D_translate, turned]

theorem scale_thin {α : Profile G} {Z t δ} (t0 : 0 < t) (h : α ≠ 0 ∧ tsupport α ⊆ Z ∧ α.peak ≤ δ) : t • α ≠ 0 ∧ tsupport (t • α : Profile G) ⊆ Z ∧ (t • α).peak ≤ t * δ :=
  ⟨Divisor.area_pos.1 (by have := Divisor.area_pos.2 h.1; rw [Divisor.area_smul]; positivity), (Divisor.tsupport_smul_subset ..).trans h.2.1,
    by grw [Divisor.peak_smul, max_eq_left t0.le, h.2.2]⟩

theorem Pair.Apart.count_top {S : Surface Ω G P} {A : Pair Ω G P} {R} {π : ι → _} (d : A.Apart R π) (m : R ∈ S.frames) (m' : A.T ∈ S.frames) (top : A.T.space = ⊤)
    (u : ι → G) {α : ι → Profile G} {t δ r w : ℝ} (t0 : 0 < t) (h : ∀ i, α i ≠ 0 ∧ tsupport (α i) ⊆ S.nhd ∧ (α i).peak ≤ t * δ) (hr : R.width = t * r)
    (hw : A.T.width = t * w) (lt : Fintype.card ι < r) (a : S.bound * δ ≤ 1) (b : S.bound * δ ≤ w) :
    letI W := t * r + Fintype.card ι * (t * w); letI p := t * (S.bound * δ * Fintype.card ι)
    |count R (fun i => (A.T.translate (u i)).move (π i)) α (fun _ => ⊤) - W ^ 2| ≤ 2 * W * p + p ^ 2 := by
  have peak (i) := (h i).2.2; have := S.bound_pos
  have peaks : S.bound * ∑ i, (α i).peak ≤ t * (S.bound * δ * Fintype.card ι) := by grw [peak, sum_const, nsmul_eq_mul, card_univ]; linarith only
  simpa [top] using count_spaces (S := S) (L := fun i => (A.T.translate (u i)).move (π i))
    ⟨m, by grw [peaks, a, lt.le, one_mul, hr], fun i => ⟨S.move_mem (S.translate_mem m' _) _, (h i).2.1, hw.ge.trans' (by grw [peak, mul_left_comm, b])⟩,
      fun i => (d.root i).mono_right (Set.image_mono A.subset), fun _ _ n => (d.leaves n).mono (Set.image_mono A.subset) (Set.image_mono A.subset)⟩
    (h · |>.1) (W := t * r + Fintype.card ι * (t * w)) (by simp [hr, hw]) peaks

end

theorem tendsto_area_inside [Datum] (ψ : Profile 𝔾) : Tendsto (fun ε => ∫ u, inside ε ψ u ^ 2) (𝓝[>] 0) (𝓝 ψ.area) := by
  refine ((tendsto_integral_sq ψ (φ := fun ε => inside (ε / 2) ψ) (fun _ p => isSimple_inside (half_pos p) _) (fun _ => support_inside _ _)
    fun ε p u => ?_).comp (f := (2 * ·)) ?_).congr fun ε => by simp
  · have a := lower_le_inside (half_pos p) ψ u; have b := inside_le (half_pos p) ψ u
    rw [Divisor.lower_apply] at a; grind
  · simpa using TendstoNhdsWithinIoi.const_mul two_pos (tendsto_id (x := 𝓝[>] (0 : ℝ)))

namespace TestTree

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {𝒯 : TestTree K} {j : SitedFieldEmbedding K Ω} (𝒱 : 𝒯.Values j) {d E ε t p : ℝ}
  {k : Gt → ℝ} {U Z : Set Gt} {F R : Framing K}

variable (𝒯 F) in
theorem exists_places : ∃ g : ℕ → Equiv.Perm Site, Copies ∅ 𝒯.B g ∧ ∀ a, Disjoint F.source.sites (g a '' 𝒯.B) :=
  exists_copies ℕ Set.countable_empty 𝒯.countable F.source.countable (by simp)

@[simps] def pair (top : F.source.space = ⊤) (g : 𝔾) (t : ℝ) (U : Set Gt) : Pair Ω 𝔾 Lam.Point where
  T := (F.frame.translate g).map j
  N s := (range ⌊t * 𝒯.size s⌋₊).inf fun a => value 𝒱 F ((𝒯.exists_places F).choose a) s ((· * g) ⁻¹' U)
  sites := F.source.sites ∪ ⋃ a, (𝒯.exists_places F).choose a '' 𝒯.B
  countable := F.source.countable.union (Set.countable_iUnion fun _ => 𝒯.countable.image _)
  subset := Set.subset_union_left
  le := by simp [top]
  on_N _ := inf_induction (On _).top (fun _ a _ => (On _).inf a) fun a _ =>
    On.mono (on_value ..) (Set.union_subset_union_right _ (Set.subset_iUnion_of_subset a le_rfl))

variable (h : 𝒯.Lattices) (N : 𝒯.Numbers d E k) (cont : Continuous k) (meas : MeasurableSet U) (bdd : IsCompact (closure U)) (sparse : Sparse logSpread U)
include h N cont meas bdd sparse

theorem pair_near (top : F.source.space = ⊤) (top' : R.source.space = ⊤) (t0 : 0 ≤ t) {g g₀ : 𝔾} {π : ι → Equiv.Perm Site} (s : ι → ℤˣ) {u : ι → 𝔾}
    {α : ι → Profile 𝔾} (apart : (pair 𝒱 top g t U).Apart ((R.frame.translate g₀).map j) π) (small : Sparse logSpread Z)
    (thin : ∀ i, α i ≠ 0 ∧ support (α i) ⊆ Z ∧ (α i).peak ≤ p) (wide : 𝒯.C * (1 + Fintype.card ι * (p + 1)) ≤ R.w)
    (wide' : 𝒯.C * (p + 1 + (t * ∑ s, 𝒯.size s + 2)) ≤ F.w)
    (near : ∀ i i', 𝒯.Density U (u i • Z) (u i' • Z) (fun b => k (b.2 * (u i' * (u i)⁻¹) * b.1⁻¹)) ε) :
    letI A := pair 𝒱 top g t U
    letI c := count ((R.frame.translate g₀).map j) (fun i => (A.T.translate (u i)).move (π i)) α
    letI W := R.frame.width + Fintype.card ι * F.frame.width
    |c (fun _ => ⊤) - (∑ e, c fun i => perm (π i) (A.N (e * s i))) / 2 -
      loss d (volume.real U) (Fintype.card ι) t W (∑ i, ∑ i', (s i : ℤ) * (s i' : ℤ) * ∫ b in U ×ˢ U, k (b.2 * (u i' * (u i)⁻¹) * b.1⁻¹))| ≤
        error d (volume.real U) (Fintype.card ι) t W (E * (1 + Fintype.card ι * (p + 1))) (∑ s, 1 / 𝒯.size s) ε := by
  let β (i) : Profile 𝔾 := turned (g * u i) g₀ (α i)
  have supp (η i a) (m : a ∈ support (inside η (β i))) : (g * u i)⁻¹ * a * g₀ ∈ Z := (thin i).2.1 ((turned_apply ..).symm.trans_ne (support_inside _ _ m))
  obtain ⟨⟨-, -, d₁⟩, d₂⟩ := (𝒯.exists_places F).choose_spec
  have s₁ : F.source.sites ⊆ (pair 𝒱 top g t U).sites := Set.subset_union_left
  have s₂ (i a) : ⇑(π i * (𝒯.exists_places F).choose a) '' 𝒯.B ⊆ π i '' (pair 𝒱 top g t U).sites :=
    fun _ ⟨x, m, e⟩ => ⟨_, .inr (Set.mem_iUnion.2 ⟨a, x, m, rfl⟩), e⟩
  have off (i) : Disjoint R.source.sites (F.copy (π i)).source.sites := (apart.root i).mono_right (Set.image_mono s₁)
  let Y (e) := univ.inf fun i => perm (π i) ((pair 𝒱 top g t U).N (e * s i))
  have l₁ := Tendsto.finset_sup_nhds_apply fun i (_ : i ∈ univ) => tendsto_edge (off i) (β i)
  have l₂ := (tendsto_finsetProd univ fun i _ => (tendsto_area_inside (β i)).const_mul F.frame.unit).const_mul R.frame.unit
  have pos : 0 < R.frame.unit * ∏ i, (F.frame.unit * (β i).area) :=
    mul_pos R.frame.unit_pos (prod_pos fun i _ => mul_pos F.frame.unit_pos (by simpa [β, Divisor.area_pos] using (thin i).1))
  have c : Continuous fun X : K.Sub Unit => corank X - (∑ e, exc (Y e) (j X)) / 2 := by unfold corank exc; fun_prop
  refine le_of_tendsto (Tendsto.sub_const ((((c.tendsto _).comp l₁).div l₂ pos.ne').mono_right (congrArg 𝓝 ?_).le) _).abs ?_
  · have e : Stars.starRelations₂ ((R.frame.translate g₀).map j) (fun i => ((pair 𝒱 top g t U).T.translate (u i)).move (π i)) α =
        j (univ.sup fun i => R.frame.D (F.copy (π i)).frame (β i)) := by
      simp [Stars.starRelations₂, D_turned, F.frame_copy, β]
    simp only [count, e, ← sum_div]
    generalize univ.sup (fun i => R.frame.D (F.copy (π i)).frame (β i)) = X
    simp [-pair_N, Stars.jets, β, top', Y, corank, exc]; ring
  filter_upwards [self_mem_nhdsWithin, l₂.eventually_const_lt pos] with η (η0 : 0 < η) pos
  let X : 𝒯.Star ι :=
    { root := R, leaf i := F.copy (π i), α i := inside η (β i), peak _ := p
      isEdge i := ⟨isSimple_inside η0 _, (small.translate _ _).mono le_rfl (supp η i)⟩
      le i a := (inside_le η0 ..).trans ((Divisor.le_peak ..).trans (by simpa [β] using (thin i).2.2))
      root_top := top', leaf_top i := by simp [Framing.copy, top]
      root_apart := off, apart _ _ n := (apart.leaves n).mono (Set.image_mono s₁) (Set.image_mono s₁)
      wide := by simpa [-smul_add] using wide }
  have size := 𝒯.size_pos
  let n := ⌊t * ∑ s, 𝒯.size s⌋₊
  let T : X.Tree (Σ _ : ι, Fin (n + 2)) :=
    { up := Sigma.fst, copy a := π a.1 * (𝒯.exists_places F).choose a.2, S _ := (· * g) ⁻¹' U
      measurable _ := measurable_mul_const _ meas
      bounded _ := ((Homeomorph.mulRight g).isCompact_preimage.2 bdd).closure_of_subset (Set.preimage_mono subset_closure)
      sparse _ := (sparse.translate 1 g).mono le_rfl fun _ => by simp
      root_apart _ := (apart.root _).mono_right (s₂ ..)
      leaf_apart i a := by
        obtain rfl | n := eq_or_ne i a.1
        · rw [Equiv.Perm.coe_mul, Set.image_comp]; exact Set.disjoint_image_of_injective (π _).injective (d₂ _)
        · exact (apart.leaves n).mono (Set.image_mono s₁) (s₂ ..)
      apart := by
        rintro ⟨i, a⟩ ⟨i', b⟩ ne
        obtain rfl | n := eq_or_ne i i'
        · simp only [Equiv.Perm.coe_mul, Set.image_comp]; exact Set.disjoint_image_of_injective (π _).injective (d₁ (by simpa [Fin.ext_iff] using ne))
        · exact (apart.leaves n).mono (s₂ ..) (s₂ ..)
      wide i := wide'.trans' <| by
        have := 𝒯.C_pos
        rw [Nat.card_congr (Equiv.sigmaSubtype i)]; gcongr 2
        simpa [n] using Nat.floor_le (mul_nonneg t0 (sum_nonneg fun s (_ : s ∈ univ) => (size s).le)) }
  let A (s) : Finset (Fin (n + 2)) := (range ⌊t * 𝒯.size s⌋₊).attachFin fun _ m => (mem_range.1 m).trans_le <|
    le_add_right (Nat.floor_mono (mul_le_mul_of_nonneg_left (single_le_sum (fun s _ => (size s).le) (mem_univ s)) t0))
  have l (s) : 1 / 𝒯.size s ≤ ∑ s, 1 / 𝒯.size s := single_le_sum (fun s _ => (one_div_pos.2 (size s)).le) (mem_univ s)
  have := T.count_near 𝒱 h N (t := t) (g₀ := g₀) (B := (u · • Z)) (fun _ => rfl) (fun _ => rfl) meas bdd pos (fun _ _ => by fun_prop)
    (fun i a m => ⟨_, supp η i a m, by simp [mul_assoc]⟩) near A
    (fun s => by grw [← l s, card_attachFin, card_range, sub_le_iff_le_add, ← add_div, le_div_iff₀ (size s), ← Nat.lt_floor_add_one])
    (fun s => by simpa [A, div_le_iff₀ (size s)] using Nat.floor_le (mul_nonneg t0 (size s).le)) l s
  have e (i s) : ((A s).inf fun a => value 𝒱 (X.leaf i) (T.copy ⟨i, a⟩) s ((· * g) ⁻¹' U)) = perm (π i) ((pair 𝒱 top g t U).N s) := by
    rw [pair_N, ← show (A s).image Fin.val = range _ from image_val_attachFin _, inf_image, ← value_copy_one 𝒱 F]
    simp [-value_copy_one, fun b => perm_value 𝒱 (F := F) (π := π i) (a := 1) (a' := π i) (b := b) (b' := π i * b) (fun _ _ => rfl) fun _ _ => rfl, X, T]
  simp only [e] at this
  simp only [Star.width, X, sum_const, card_univ, nsmul_eq_mul, F.frame_copy, Frame.move_width] at this
  exact this

include 𝒱 in
theorem recurs : WideFramesNearlyContain ((·.map j) '' {T ∈ Lam.frames K | T.space = ⊤}) fun u : 𝔾 => (∫ b in U ×ˢ U, k (b.2 * u * b.1⁻¹)) / 4 := by
  obtain ⟨S₀, e₀, -⟩ := 𝒯.W.label.exists_surface (Q := fun _ => True) (by simp)
  obtain ⟨S, ext, -, -, e₁, -⟩ := S₀.exists_map' j
  have mem {T} (m : T ∈ Lam.frames K) : T.map j ∈ S.frames := by simpa only [e₁] using ext.mem (e₀ ▸ m)
  have C0 := 𝒯.C_pos; have r0 := rate_pos; have b0 := S.bound_pos
  have ν0 := sum_nonneg fun s (_ : s ∈ univ) => (𝒯.size_pos s).le
  obtain ⟨w, hw, w0⟩ : ∃ w, w = rate * (𝒯.C * (∑ s, 𝒯.size s + 2)) ∧ 0 < w := ⟨_, rfl, by positivity⟩
  have exist (T : Frame Ω 𝔾 Lam.Point) : ∃ A : Pair Ω 𝔾 Lam.Point, A.T = T ∧ (T ∈ (·.map j) '' {T ∈ Lam.frames K | T.space = ⊤} →
      ∃ (F : Framing K) (top : F.source.space = ⊤) (g : _), A = pair 𝒱 top g (T.width / w) U) := by
    by_cases m : T ∈ (·.map j) '' {T ∈ Lam.frames K | T.space = ⊤}
    · obtain ⟨_, ⟨⟨F, g, rfl⟩, top⟩, rfl⟩ := m; exact ⟨pair 𝒱 top g _ U, rfl, fun _ => ⟨F, top, g, rfl⟩⟩
    · exact ⟨⟨T, fun _ => T.space, _, T.countable, le_rfl, fun _ => le_rfl, fun _ => T.on_space⟩, rfl, m.elim⟩
  choose A same spec using exist
  refine ⟨A, w - d * volume.real U / 2, w, w0, same, fun V ε ε0 => ?_⟩
  obtain ⟨δ, δ0, δ1, δ₂, δ₃, lim⟩ := exists_thickness b0 w0 ε0 (rate * 𝒯.C) d (volume.real U) E (∑ s, 1 / 𝒯.size s)
  obtain ⟨Z, z, small, near⟩ := ((eventually_sparse logSpread).and (V.eventually_all.2 fun u _ => V.eventually_all.2 fun u' _ =>
    eventually_density N cont bdd δ0 u u')).exists_mem_of_smallSets
  refine ⟨{α | α ≠ 0 ∧ tsupport α ⊆ Z ∩ S.nhd ∧ α.peak ≤ δ}, Level.thin_bot (G := 𝔾) ▸ Level.eventually_thin.2 ⟨Z ∩ S.nhd,
    (nhdsSet_singleton (x := 1)).le (inter_mem z S.nhd_mem), δ, δ0, fun _ a _ b c => ⟨a, b, c⟩⟩, fun ι _ r s u α lt thin => ?_⟩
  filter_upwards [lim _ (Nat.cast_nonneg _) r lt, eventually_ge_atTop 3]
  rintro t ⟨big, lim⟩ t3 T inT wT _ ⟨_, ⟨_, ⟨⟨R, g₀, rfl⟩, top'⟩, rfl⟩, π, wR, apart, rfl⟩
  have t0 : 0 < t := by linarith only [t3]
  obtain ⟨F, top, g, e⟩ := spec T inT
  rw [wT, mul_div_cancel_right₀ _ w0.ne'] at e
  rw [← same T] at wT
  rw [e] at wT apart ⊢
  have thick (i) := scale_thin t0 (thin i).2
  have h₂ := apart.count_top (mem ⟨_, _, rfl⟩) (mem ⟨F, g, rfl⟩) (by simp [top]) u t0 (fun i => (thick i).imp_right (.imp_left fun s _ m => (s m).2)) wR wT lt δ₂ δ₃
  change F.frame.width = _ at wT; change R.frame.width = _ at wR
  have h₁ := pair_near 𝒱 h N cont meas bdd sparse top top' t0.le s apart small (fun i => (thick i).imp_right (.imp_left fun s _ m => (s (subset_closure m)).1))
    (le_of_mul_le_mul_left ((mul_assoc ..).ge.trans (big.trans wR.ge)) r0)
    (le_of_mul_le_mul_left (wT.ge.trans' (by grw [δ1, hw]; linarith only [mul_le_mul_of_nonneg_left t3 (mul_pos r0 C0).le])) r0)
    fun i i' => near _ (thin i).1 _ (thin i').1
  rw [wR, wT, sum_comm] at h₁
  simpa only [Metric.mem_closedBall, Real.dist_eq, expected, ← mul_div_assoc, ← sum_div, mul_comm (((s _ : ℤˣ) : ℤ) : ℝ) (((s _ : ℤˣ) : ℤ) : ℝ)] using lim _ _ _ h₂ h₁

end SteinbergRankThree.Picard.Wild.TestTree

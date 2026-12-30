import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Polynomials.Bezout.SectionProduct
import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Basic.CellPackings
import Gln.GaussianModel.MaassForms.RichFields.Cancellation

namespace SteinbergRankThree.Separation.Polynomials
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology MeasureTheory Finset

variable {K : Lin} [Tensor K] {ι I : Type} [Fintype ι] [Fintype I] {n : ℕ} {S : I → Set Site} {α : I → ℝ}
  {O : Fin n → K.Sub Unit} {a b a' b' C t : ℝ}

def HasImages (S : I → Set Site) (α : I → ℝ) (a b : ℝ) (O : Fin n → K.Sub Unit) : Prop := ∃ T ≤ O, (∀ m, (∏ i, α i) * a ≤ rk (T m)) ∧
  rk (univ.sup T) ≤ (∏ i, α i) * b ∧ ∀ m (J : Finset I), ∃ Y, On (⋃ i ∈ J, S i)ᶜ Y ∧ T m ≤ Y ∧ (∏ i ∈ J, α i) * rk Y ≤ ∏ i, α i

theorem HasImages.mono {S'} (h : HasImages S α a b O) (p : ∀ i, 0 ≤ α i) (s : S' ≤ S) (l : a' ≤ a) (k : b ≤ b') : HasImages S' α a' b' O := by
  obtain ⟨T, o, x, y, z⟩ := h
  have : 0 ≤ ∏ i, α i := prod_nonneg fun i _ => p i
  exact ⟨T, o, fun m => by grw [l, x m], by grw [y, k], fun m J => (z m J).imp fun Y =>
    .imp_left (On.mono · (Set.compl_subset_compl.2 (Set.iUnion₂_mono fun i _ => s i)))⟩

variable [Datum]

theorem Product.hasImages [Complete K] [IsRich K] (P : Product K ι I) {c : Fin n → ι → Set Addr} {w : ℝ} (p : 0 < w) (pos : 0 < exc ⊤ (P.null w))
    (cS : ∀ i, (P.sites i).Countable) (o : ∀ m, On P.baseᶜ (O m)) (le : ∀ m, P.out univ (P.box (c m) t) ≤ O m)
    (inj : ∀ m i, ∀ x ∈ P.X i, x ∈ P.box (c m) t → P.M i x = 0 → x = 0) (dis : ∀ m, P.box (c m) t ⊓ P.null w = ⊥)
    (lo : ∀ m, a * exc ⊤ (P.null w) ≤ rk (P.box (c m) t)) (hi : exc ⊤ (P.null (w + ∑ i, P.degree i)) ≤ b * exc ⊤ (P.null w)) :
    HasImages P.sites (fun i => rk (P.X i)) a b O := by
  classical
  obtain ⟨R, cR, r⟩ := exists_on_family O
  obtain ⟨k, d⟩ := exists_cancel (E := ⊤) (S := P.base) (lt_top_iff_ne_top.2 fun e : P.null w = ⊤ => by simp [e] at pos)
    (Set.countable_iUnion fun k => (P.jets k).countable) (P.on_null w) (On _).top (cR.union (Set.countable_iUnion cS))
  rw [Set.disjoint_union_right, Set.disjoint_iUnion_right] at d
  have new {Z} (z : On P.base Z) J : On k.newᶜ (P.out J Z) := P.on_out z k.disjoint.subset_compl_right fun i _ => (d.2 i).subset_compl_left
  have down {Z} (z : On P.base Z) J : rk (k.down (P.out J Z)) = exc (P.out J Z) (P.null w) / exc ⊤ (P.null w) := by
    simp [k.rk_down (new z J), excess_of_ge₂ (le_top (a := P.null w))]
  have rank m J : rk (k.down (P.out J (P.box (c m) t))) = (∏ i ∈ J, rk (P.X i)) * (rk (P.box (c m) t) / exc ⊤ (P.null w)) := by
    rw [down (P.on_box ..), excess_eq_rank_sub_rank_inf₂, le_bot_iff.1 ((inf_le_inf_right _ (P.out_le ..)).trans (dis m).le), P.rk_out (inj m)]
    simp [mul_div_assoc]
  have nn (J : Finset I) : 0 ≤ ∏ i ∈ J, rk (P.X i) := prod_nonneg (by simp)
  refine ⟨fun m => k.down (P.out univ (P.box (c m) t)), fun m => ?_, fun m => ?_, ?_, fun m J =>
    ⟨k.down (P.out Jᶜ (P.box (c m) t)), ?_, k.down_mono (P.out_anti _ _ (subset_univ _)), ?_⟩⟩
  · exact (k.down_mono (le m)).trans (k.down_off (Set.compl_union .. ▸ On.inter (o m) (On.compl (r m) d.1))).le
  · exact rank .. ▸ mul_le_mul_of_nonneg_left ((le_div_iff₀ pos).2 (lo m)) (nn _)
  · refine (rk_mono (Finset.sup_le fun m _ => k.down_mono (Y := P.out univ ⊤) (by unfold out; gcongr; simp))).trans ?_
    have := nn univ
    grw [down (On _).top, div_le_iff₀ pos, P.excess_out_null_le_prod_mul p, hi, mul_assoc]
  · have s : P.base ⊆ (⋃ i ∈ J, P.sites i)ᶜ := by simp [P.base_subset]
    refine k.on_down_of_subset (P.on_out (P.on_box ..) s fun i h => ?_) s (by simp [(d.2 _).subset_compl_right])
    simpa using fun j (m : j ∈ J) => P.sites_subset (notMem_compl.2 m) i h
  · have : rk (P.box (c m) t) ≤ exc ⊤ (P.null w) := le_trans (by simp [excess_eq_rank_sub_rank_inf₂, dis]) (excess_mono₃ (le_top (a := P.box (c m) t)) le_rfl)
    rw [rank, ← mul_assoc, prod_mul_prod_compl]
    exact mul_le_of_le_one_right (nn _) (div_le_one_of_le₀ this pos.le)

theorem Product.out_le_of_thick [Nonempty ι] (P : Product K ι I) {c : ι → Set Addr} {s : I → ℝ} {A : I → K.Sub Unit} (a : ∀ i, On (P.sites i) (A i))
    (h : ∀ i, (P.jets (P.side i)).Takes (P.M i) (c (P.side i)) (s i) ⊤ (A i)) {J : Finset I} (l : Fintype.card ι * t ≤ ∑ i ∈ J, s i) :
    P.out univ (P.box c t) ≤ J.sup A := by
  classical
  obtain ⟨k, -, l⟩ := exists_le_sum_fiber_of_maps_to_of_nsmul_le_sum (s := J) (f := P.side) (w := s) (b := t) (fun _ _ => mem_univ _) univ_nonempty (by simpa)
  refine (P.out_anti c t (subset_univ {i ∈ J | P.side i = k})).trans ((P.out_le_sup (k := k) (s := s) a fun i m => (mem_filter.1 m).2 ▸ h i).trans ?_)
  rw [Jets.sub_of_nonpos _ _ (sub_nonpos.2 l), sup_bot_eq]
  exact sup_mono (filter_subset ..)

theorem hasImages [Complete K] [IsRich K] [Nonempty ι] {l : ι → Filter (Jets K)} (fib : ∀ k, IsFibre C (l k)) {side : I → ι} {A : I → Addr → K.Sub Unit} {w s η : I → ℝ}
    {V : I → Set Addr} (fn : ∀ i, ∀ᶠ 𝒥 in l (side i), 𝒥.IsFunction (w i) (s i) (V i) (η i) (A i)) (hw : ∀ i, 0 < w i) (hs : ∀ i, 0 < s i)
    (hα : ∀ i, 0 ≤ α i) (hη : ∀ i, 0 ≤ η i) (hV : ∀ i, V i ∈ 𝓝 0) (cS : ∀ i, (S i).Countable) (dS : Pairwise fun i j => Disjoint (S i) (S j))
    (onA : ∀ i u, On (S i) (A i u)) (rank : ∀ i u, α i + η i ≤ rk (A i u)) {c W : Set Addr} (sub : c ⊆ unitCell) (op : IsOpen c) (ht : 0 < t)
    (hW : W ∈ 𝓝 0) {u : Fin n → ι → Addr} (carry : ∀ m (v : ι → Addr), (∀ k, v k ∈ c) → ∃ u₀ : I → Addr,
      (∀ i, about W (u m (side i) + v (side i)) ⊆ about (V i) (u₀ i)) ∧
        ∀ Y, (∀ J : Finset I, Fintype.card ι * t ≤ ∑ i ∈ J, s i → Y ≤ J.sup fun i => A i (u₀ i)) → Y ≤ O m) :
    HasImages S α ((volume.real c / C ^ 4) ^ Fintype.card ι) (((1 + (∑ i, 2 * w i) / t) ^ 3) ^ Fintype.card ι) O := by
  classical
  have one := (fib Classical.ofNonempty).one_le
  have p : 0 < C * t := by positivity
  have cpt : IsCompact (closure c) := (isCompact_closedCell 1 1).closure_of_subset fun _ m => ⟨(sub m).1, (sub m).2.le⟩
  have cU k : IsCompact (closure (⋃ m, about c (u m k))) := (isCompact_iUnion fun m => cpt.image (continuous_add_const (u m k))).closure_of_subset <|
    Set.iUnion_mono fun m x h => ⟨_, subset_closure h, by simp⟩
  obtain ⟨R, cR, r⟩ := exists_on_family O
  obtain ⟨G, hG, dG⟩ := exists_disjoint_sites (p := fun k G => ∃ 𝒥 : Jets K, 𝒥.sites = G ∧ 𝒥.HasCutoffs ∧
      (∀ i, side i = k → 𝒥.IsFunction (w i) (s i) (V i) (η i) (A i)) ∧ exc ⊤ (𝒥.null (C * t)) = 𝒥.unit * (C * t) ^ 3 ∧
      ∀ m, 𝒥.sub (about c (u m k)) t ⊓ 𝒥.null (C * t) = ⊥ ∧ 𝒥.unit * volume.real c * t ^ 3 / C ≤ rk (𝒥.sub (about c (u m k)) t))
    (fun k T cT => by
      have f := fib k; have := f.neBot
      have a : ∀ᶠ 𝒥 in l k, ∀ i, side i = k → 𝒥.IsFunction (w i) (s i) (V i) (η i) (A i) :=
        eventually_all.2 fun i => eventually_imp_distrib_left.2 fun e => e ▸ fn i
      have b := eventually_all.2 fun m => f.volume (c := about c (u m k)) (op.preimage (continuous_sub_right _)) ht
      obtain ⟨𝒥, d, cut, a, b, inj, t', e⟩ := ((f.fresh cT).and <| f.cutoffs.and <| a.and <| b.and <| f.inject.and <|
        f.onto isOpen_univ Set.univ_nonempty p).exists
      refine ⟨_, 𝒥.countable, d.symm, 𝒥, rfl, cut, a, le_antisymm (by simpa [excess_eq_rank_sub_rank_inf₂] using 𝒥.rk_null p) (e ▸ excess_mono₃ le_top le_rfl), fun m =>
        ⟨le_bot_iff.1 ((inf_le_inf_right _ (𝒥.sub_mono (Set.preimage_mono (f := (· - u m k)) sub) le_rfl)).trans (inj (u m k) t ht).le), ?_⟩⟩
      have : volume (about c (u m k)) = volume c := (measurePreserving_sub_right volume _).measure_preimage op.nullMeasurableSet
      simpa only [Measure.real, this] using b m)
    (cR.union (Set.countable_iUnion cS))
  simp only [Set.disjoint_union_right, Set.disjoint_iUnion_right] at hG
  choose cG off 𝒥 e cut fn full cell using hG
  obtain rfl := funext e
  obtain ⟨F, hF, dF⟩ := exists_disjoint_sites (fun i T cT => exists_injective (fn _ i rfl) (cut _) (hw i) (hs i) (hα i) (hη i) (rank i) (cS i) (onA i)
    ((off _).2 i).symm (cU (side i)) (hV i) cT) ((Set.countable_iUnion cS).union (Set.countable_iUnion cG))
  simp only [Set.disjoint_union_right, Set.disjoint_iUnion_right] at hF
  choose cF off' M X onM onX rkX sec inj using hF
  have nn i : 0 ≤ 2 * w i := by linarith [hw i]
  let P : Product K ι I := ⟨𝒥, side, fun i => S i ∪ F i, M, X, (2 * w ·), nn, dG,
    fun i j n => ((dS n).union_right ((off' j).1 i).symm).union_left (((off' i).1 j).union_right (dF n)),
    fun i k => ((off k).2 i).symm.union_left ((off' i).2 k), onM, onX, fun i => (sec i).poly⟩
  have top w : exc ⊤ (P.null w) = ∏ k, exc ⊤ ((𝒥 k).null w) := by
    simpa [Product.null, P] using excess_finsetInf_finsetSup_eq_prod dG (fun _ => (On _).top) (fun k => (𝒥 k).on_null w) univ
  have box c : rk (P.box c t) = ∏ k, rk ((𝒥 k).sub (c k) t) := rk_finsetInf_indep fun k _ l _ n => On.indep ((𝒥 k).on_sub ..) ((𝒥 l).on_sub ..) (dG n)
  obtain rfl := funext rkX
  refine (P.hasImages (c := fun m k => about c (u m k)) (t := t) p ?_ (fun i => (cS i).union (cF i))
    (fun m => On.compl (r m) (Set.disjoint_iUnion_left.2 fun k => (off k).1)) (fun m => P.out_le_of_small cpt hW fun v h => ?_)
    (fun m i x a b => inj i t x a ((𝒥 _).sub_mono (Set.subset_iUnion (fun m => about c (u m (side i))) m) le_rfl (mem_finsetInf.1 b _ (mem_univ _))))
    (fun m => ?_) (fun m => ?_) ?_).mono hα (fun _ => Set.subset_union_left) le_rfl le_rfl
  · exact top _ ▸ prod_pos fun k _ => full k ▸ mul_pos (𝒥 k).unit_pos (by positivity)
  · obtain ⟨u₀, a, b⟩ := carry m v h
    exact b _ fun J => P.out_le_of_thick (fun i => On.inl (onA i _)) fun i => ((sec i).takes _).mono (a i) le_rfl le_rfl le_rfl
  · have : exc (P.box (fun k => about c (u m k)) t) (P.null (C * t)) = _ :=
      excess_finsetInf_finsetSup_eq_prod dG (fun k => (𝒥 k).on_sub _ t) (fun k => (𝒥 k).on_null _) univ
    simpa [excess_eq_rank_sub_rank_inf₂, box, (cell _ m).1] using this
  · rw [top, box, ← card_univ, ← prod_const, ← prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun _ _ => mul_nonneg (by positivity) (by simp)) fun k _ => le_trans (le_of_eq ?_) (cell k m).2
    rw [full]; field_simp
  · rw [top, top, ← card_univ, ← prod_const, ← prod_mul_distrib]
    refine Finset.prod_le_prod₀ (by simp) fun k _ => ?_
    have : 0 ≤ ∑ i, 2 * w i := sum_nonneg fun i _ => nn i
    have := (𝒥 k).unit_pos
    calc _ ≤ (𝒥 k).unit * (C * t + 1 * ∑ i, 2 * w i) ^ 3 := by simpa [excess_eq_rank_sub_rank_inf₂] using (𝒥 k).rk_null (w := C * t + ∑ i, 2 * w i) (by positivity)
      _ ≤ (𝒥 k).unit * (C * t + C * ∑ i, 2 * w i) ^ 3 := by gcongr
      _ = _ := by rw [full]; field_simp

end SteinbergRankThree.Separation.Polynomials

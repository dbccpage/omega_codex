import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Polynomials.Functions
import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Basic.CellPackings

namespace SteinbergRankThree.Separation
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology MeasureTheory

variable [Datum] {K : Lin} [Tensor K] {𝒥 : Jets K} {M : K.Map Unit Unit} {V c : Set Addr} {s t w ε η C : ℝ} {A : Addr → K.Sub Unit} {u u' : Addr}

namespace Jets

theorem rk_image_le_of_nhds (k : IsCompact (closure c))
    (h : ∀ x ∈ closure c, ∃ U ∈ 𝓝 x, ∀ c' ⊆ U, rk (M.image (𝒥.sub c' s)) ≤ ε * rk (𝒥.sub c' s)) : rk (M.image (𝒥.sub c s)) ≤ ε * rk (𝒥.sub c s) := by
  refine k.induction_on (p := fun U => ∀ c' ⊆ U, rk (M.image (𝒥.sub c' s)) ≤ ε * rk (𝒥.sub c' s)) (by simp [𝒥.sub_empty])
    (fun _ _ l a c' m => a c' (m.trans l)) (fun U U' a b c' m => ?_) (fun x m => (h x m).imp fun _ => .imp_left mem_nhdsWithin_of_mem_nhds) c subset_closure
  have e := rk_sup_add_inf (𝒥.sub (c' ∩ U) s) (𝒥.sub (c' \ U) s)
  rw [𝒥.sub_inf, show c' ∩ U ∩ (c' \ U) = ∅ by grind, 𝒥.sub_empty, rk_bot, add_zero] at e
  rw [← Set.inter_union_sdiff c' U, 𝒥.sub_union, e, mul_add, M.image_sup]
  exact (rk_sup_le ..).trans (add_le_add (a _ Set.inter_subset_right) (b _ (by grind)))

theorem Takes.sub_le_range (h : 𝒥.Takes (M - 1) c s ⊤ ⊥) (p : 𝒥.IsPoly w M) (hs : 0 < s) (t) : 𝒥.sub c t ≤ M.range := by
  have z : 𝒥.sub c t ⊓ M.ker = ⊥ := le_bot_iff.1 fun x m => mem_bot.2 (h.eq_zero hs mem_top m.1 (by simpa using m.2))
  have e : M.image (𝒥.sub c t) = 𝒥.sub c t :=
    eq_of_le_of_rk_le (Lin.Map.image_le_iff.2 fun x m => by simpa using p.sub m) (by simpa [z] using (M.rk_exact (𝒥.sub c t)).ge)
  exact e.ge.trans (M.image_mono le_top)

theorem IsPoly.rk_ker_le (p : 𝒥.IsPoly w M) (hw : 0 ≤ w) (hs : 0 < s) (o : 𝒥.unit * s ^ 3 ≤ exc M.range (𝒥.null s)) {X} (i : X ⊓ 𝒥.null s = ⊥) :
    rk (X ⊓ M.ker) ≤ 𝒥.unit * ((s + w) ^ 3 - s ^ 3) := by
  have a : X ⊓ M.ker ⊔ 𝒥.null (s + w) ≤ M.preimage (𝒥.null s) :=
    sup_le (inf_le_right.trans (M.preimage_mono bot_le)) fun x m => by simpa using p.null hs m
  have b := rk_sup_add_inf (X ⊓ M.ker) (𝒥.null (s + w))
  rw [le_bot_iff.1 ((inf_le_inf inf_le_left (𝒥.null_anti (le_add_of_nonneg_right hw))).trans i.le), rk_bot] at b
  have := (rk_mono a).trans_eq (M.rk_preimage _)
  rw [Nat.card_unique, Nat.cast_one] at this
  linarith [𝒥.rk_null (add_pos_of_pos_of_nonneg hs hw)]

variable [Complete K] [IsRich K]

theorem IsFunction.exists_square (h : 𝒥.IsFunction w s V η A) (hw : 0 ≤ w) (u') : ∃ (M : _) (Y : K.Sub Unit), On 𝒥.sitesᶜ Y ∧ rk (A u') + rk Y ≤ 1 + η ∧
    𝒥.IsSection w s V (A · ⊔ Y) M ∧ 𝒥.Takes (M - 1) (about V u') s ⊤ ⊥ := by
  obtain ⟨B, -, r, o, M, m, one⟩ := h u'
  obtain ⟨Y, -, y, i⟩ := rich_top.exists_isCompl_off auxiliaryOperator_top 𝒥.countable o
  have e := hasMap_projAlong i o y
  have f := isPoly_const (𝒥 := 𝒥) (.sub .one e)
  refine ⟨M * projAlong i + (1 - projAlong i), Y, y, ?_, .add ((m.mul_const e).mono le_rfl le_rfl subset_rfl fun _ => le_sup_left)
    ⟨f.mono hw, fun _ => f.takes fun x _ => le_sup_right (b := Y) (by simp)⟩, ?_⟩
  · have := rk_sup_add_inf B Y
    simp [i.sup_eq_top, i.inf_eq_bot] at this; linarith
  · convert one.mul (sub_eq_add_neg M 1 ▸ m.poly.add (IsPoly.one.mono hw).neg) ((isPoly_const e).takes (X := ⊤) fun x _ => projAlong_mem i x) using 1
    noncomm_ring

end Jets

theorem isCompact_closure_about (u) : IsCompact (closure (about unitCell u)) :=
  ((isCompact_closedCell 1 1).image (continuous_add_const u)).closure_of_subset fun x m => ⟨x - u, ⟨m.1, m.2.le⟩, by simp⟩

theorem IsFibre.volume_le [Complete K] [IsRich K] {l : Filter (Jets K)} (f : IsFibre C l) (h : ∀ᶠ 𝒥 in l, 𝒥.IsFunction w s V η A) (hw : 0 ≤ w) (hs : 0 < s)
    (v : V ∈ 𝓝 0) {S : Set Site} (cS : S.Countable) (a : ∀ u, On S (A u)) (o : IsOpen c) (sub : c ⊆ about unitCell u) (e : 0 ≤ ε)
    (low : ∀ x ∈ c, rk (A x) + ε + η ≤ rk (A u')) : ε * MeasureTheory.volume.real c ≤ C * ((C + w / s) ^ 3 - C ^ 3) := by
  have := f.neBot
  have hC : 0 < C := one_pos.trans_le f.one_le
  have op (x) : IsOpen (about (interior V) x) := isOpen_interior.preimage (continuous_sub_right x)
  have z := mem_interior_iff_mem_nhds.2 v
  have inn (x) : about (interior V) x ⊆ about V x := Set.preimage_mono (f := (· - x)) interior_subset
  obtain ⟨𝒥, h, d, vol, inj, t, onto⟩ := (h.and <| (f.fresh cS).and <| (f.volume o hs).and <| f.inject.and <|
    f.onto (op u') ⟨u', by simpa⟩ (mul_pos hC hs)).exists
  obtain ⟨M, Y, y, r, m, one⟩ := h.exists_square hw u'
  have hi := m.poly.rk_ker_le hw (mul_pos hC hs) (onto.ge.trans (excess_mono₃ ((𝒥.sub_mono (inn u') le_rfl).trans
    (one.sub_le_range m.poly hs t)) le_rfl)) (X := 𝒥.sub c s) (le_bot_iff.1 ((inf_le_inf_right _ (𝒥.sub_mono sub le_rfl)).trans (inj u s hs).le))
  have lo : rk (M.image (𝒥.sub c s)) ≤ (1 - ε) * rk (𝒥.sub c s) := by
    refine Jets.rk_image_le_of_nhds ((isCompact_closure_about u).closure_of_subset (sub.trans subset_closure)) fun x k => ?_
    obtain ⟨x', n, k⟩ := mem_closure_iff.1 k _ (isOpen_interior.preimage (continuous_sub_left x)) (show x - x ∈ interior V by simpa)
    refine ⟨_, (op x').mem_nhds n, fun c' l => ?_⟩
    have : M.image (𝒥.sub c' s) ≤ 𝒥.sub c' s ⊓ (A x' ⊔ Y) := Lin.Map.image_le_iff.2 fun p q => by
      simpa [𝒥.sub_zero, and_comm] using m.takes x' c' (l.trans (inn x')) s p mem_top q
    grw [this, Indep.rk_inf (On.indep_compl (𝒥.on_sub ..) ((On _).sup (On.compl (a x') d.symm) y)), mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith [rk_sup_le (A x') Y, low x' k]) (rk_nonneg _)
  have k : ε * (𝒥.unit * MeasureTheory.volume.real c * s ^ 3 / C) ≤ 𝒥.unit * ((C * s + w) ^ 3 - (C * s) ^ 3) := by
    grw [vol]; linarith [M.rk_exact (𝒥.sub c s)]
  have := 𝒥.unit_pos
  refine le_of_mul_le_mul_left ?_ (show 0 < 𝒥.unit * s ^ 3 / C by positivity)
  convert k using 1 <;> field_simp

end SteinbergRankThree.Separation

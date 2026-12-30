import Gln.GaussianModel.Ramanujan.HardFields.Basic
import Gln.GaussianModel.Ramanujan.HardFields.Witness.Defs
import Gln.GaussianModel.MaassForms.HardSubspace.SeparatingFlags.Flags.ProjectionsAndCentres

noncomputable section

namespace RamanujanBound.HardFields

open GaussianFoundations Lin.Sub Maass.HardSubspace₂.Scales Filter Topology
open Maass.HardSubspace₂ (Letters Obeys)
open Maass.HardSubspace₂.Copies (ofMatrix)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {T : Letters ι} {p Z W : ℕ} {ε : ℝ}

theorem exists_words (h : T.mass ≤ Z) (W : ℕ) : ∃ s : Finset (Matrix ι ι ℤ × ℕ), s.card ≤ Z * 2 ^ W ∧ ∀ w, w ∈ s ↔ T.Word w.1 w.2 ∧ w.2 ≤ W := by
  let s := {w : Matrix ι ι ℤ × ℕ | T.Word w.1 w.2 ∧ w.2 ≤ W}
  have a : ∑' _ : s, (2⁻¹ : ENNReal) ^ W ≤ Z := le_trans (ENNReal.tsum_le_tsum fun w => pow_le_pow_of_le_one zero_le (by simp) w.2.2)
    ((Letters.weight_mono (A := s) (B := T.words) fun _ m => m.1).trans h)
  rw [ENNReal.tsum_set_const, ← ENNReal.inv_pow, ENNReal.mul_inv_le_iff (by simp) (by simp)] at a
  obtain ⟨f, l⟩ := Set.encard_le_coe_iff_finite_ncard_le.1 (show s.encard ≤ (Z * 2 ^ W : ℕ) from ENat.toENNReal_le.1 (by simpa using a))
  exact ⟨f.toFinset, by rwa [← Set.ncard_eq_toFinset_card s f], fun _ => f.mem_toFinset⟩

theorem exists_flag [Nonempty ι] {_ : DecidableEq (Matrix ι ι ℤ)} {s : Finset (Matrix ι ι ℤ × ℕ)} (hs : ∀ w, w ∈ s ↔ T.Word w.1 w.2 ∧ w.2 ≤ W) (pos : 0 < W)
    (h : HasWitness p ε (s.image Prod.fst)) :
    ∃ (L : Lin) (_ : Ranked L) (_ : Complete L) (_ : HasChar L p) (y : SubspaceFlag₂ L ι), Bounded y ∧ Obeys T y ∧ ε * W ≤ whole y := by
  obtain ⟨L₀, _, _, S₀, S₀', keep, far⟩ := h
  obtain ⟨L, _, _, _, ⟨φ⟩⟩ : ∃ (L : Lin) (_ : Ranked L) (_ : Complete L) (_ : HasChar L p), Nonempty (Emb L₀ L) :=
    ⟨Ultraproduct (hyperfilter ℕ) fun _ => L₀, _, inferInstance, inferInstance, ⟨(ultra _ _).diag⟩⟩
  let V (m : ℤ) : L.Sub ι := if W < m then ⊤ else {w ∈ s | w.2 ≤ m}.sup fun w => (φ S₀).map (ofMatrix w.1)
  have le {w l} (m : ℤ) (h : T.Word w l) (o : l ≤ m) : (φ S₀).map (ofMatrix w) ≤ V m := by
    simp only [V]; split; exact le_top
    exact Finset.le_sup (f := fun w : _ × ℕ => (φ S₀).map (ofMatrix w.1)) (b := (w, l)) (Finset.mem_filter.2 ⟨(hs _).2 ⟨h, by omega⟩, o⟩)
  have step {g : Mat ι ι} {m n : ℤ} (o : m ≤ n) (h : ∀ w l, T.Word w l → l ≤ m → ((φ S₀).map (ofMatrix w)).map g ≤ V n) : V m ≤ (V n).comap g := by
    by_cases k : W < m; simp [V, k.trans_le o]
    exact (ite_eq_right k).trans_le (Finset.sup_le fun w m => map_le_iff.1 (h _ _ ((hs _).1 (Finset.mem_filter.1 m).1).1 (Finset.mem_filter.1 m).2))
  have mono : Monotone V := fun m n o => by simpa using step (g := 1) o fun w l h k => by simpa using le n h (k.trans o)
  have top : V ⌊-(-(W + 1 : ℝ))⌋ = ⊤ := by simp [V]
  have bot : V ⌊-(W + 1 : ℝ)⌋ = ⊥ := by
    rw [show ⌊-(W + 1 : ℝ)⌋ = -(W + 1) from mod_cast Int.floor_intCast (R := ℝ) (-(W + 1))]
    exact (ite_eq_right (by omega)).trans (bot_unique (Finset.sup_le fun w m => by have := (Finset.mem_filter.1 m).2; omega))
  let y : SubspaceFlag₂ L ι := .ofSteps (fun t => V ⌊-t⌋) (.of_bounded (fun _ _ l => mono (by gcongr)) top bot) fun t => tendsto_const_nhds.congr' <| by
    filter_upwards [Ioo_mem_nhdsLT (show -(⌊-t⌋ + 1 : ℝ) < t by linarith [Int.lt_floor_add_one (-t)])] with u m
    rw [(Int.floor_eq_iff (z := ⌊-t⌋) (a := -u)).2 ⟨by linarith [Int.floor_le (-t), m.2], by linarith [m.1]⟩]
  have e t : y t = V ⌊-t⌋ := rfl
  refine ⟨L, _, ‹_›, ‹_›, y, ⟨_, top, bot⟩, fun g m t x k => ?_, ?_⟩
  · rw [e, neg_sub', sub_neg_eq_add, Int.floor_add_natCast]
    simpa using step (g := ofMatrix g.1) (n := ⌊-t⌋ + g.2) (by omega) (fun w l h o => le_trans (by
      rw [Lin.Sub.map_map]; refine le_of_eq (congrArg (Lin.Sub.map · _) (Mat.ext fun x i => ?_))
      simp only [ofMatrix, Mat.comp_app, Mat.of_app, Matrix.mul_apply, Finset.smul_sum, Finset.sum_smul, mul_smul]; exact Finset.sum_comm)
      (le _ (.mul m h) (by omega))) k
  have a : φ S₀ ≤ y 0 := fun x m => le _ .one (by simp) ⟨x, m, by simp [Matrix.one_apply]⟩
  have b : y (-W) ≤ φ S₀' := by
    rw [e, neg_neg, Int.floor_natCast]
    refine (ite_eq_right (lt_irrefl _)).trans_le (Finset.sup_le fun w m => ?_)
    rw [← φ.map_map]; exact φ.mono (map_le_iff.2 fun x k => by simpa using keep _ (Finset.mem_image_of_mem _ (Finset.mem_filter.1 m).1) x k)
  set u := y.map (spread (.prodComm ι ι)); set v := y.map (spread (.refl (ι × ι)))
  have d := Maass.HardSubspace₂.SeparatingFlags₂.Flags.excess_step_le u v (s := -W) (t := 0) (by simpa)
  have k : ε * Fintype.card ι ^ 2 ≤ exc (u 0) (v (-W)) := far.trans <| (φ.excess_hom_eq ..).ge.trans <|
    excess_mono₃ (fun x m => mem_spread.2 fun r => a (mem_right.1 (by simpa using m) r)) fun x m => by rw [φ.map_left]; exact mem_left.2 fun r => b (mem_spread.1 m r)
  have n : (0 : ℝ) < Fintype.card ι := by simp [Fintype.card_pos]
  have q : dist u v ≤ Fintype.card ι * u.d2 v := le_of_sq_le_sq ((GaussianFoundations.Flag.dist_sq_le u v).trans_eq (by simp; ring)) (mul_nonneg n.le (by simp))
  rw [whole, rootMeanSquare_gap, Nat.card_prod, Nat.cast_mul, Real.sqrt_mul_self (by simp), Nat.card_eq_fintype_card, le_div_iff₀ n]
  have := ((le_div_iff₀ (by simpa)).1 (k.trans d)).trans q
  exact le_of_mul_le_mul_left (by linarith) n

end RamanujanBound.HardFields

import Gln.GaussianModel.Foundations.Lines.Space.Main
import Gln.GaussianModel.Foundations.Lines.LatticeModel.Span.FiniteSum

namespace GaussianFoundations.Lines.Ind
open Galois ENNReal NNReal GaussianFoundations.Lines.Span
variable {Ω Ω' : Lin} [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω'] {I J T ι κ : Type} [Finite ι] [Finite κ] {R S : Set Site}

omit [Tensor Ω] [Complete Ω] in
private theorem part_equiv (X : Ind Ω I) (f : ι → I) (e : ι ≃ κ) : X.part (f ∘ e.symm) = (X.part f).reindex e := by
  have := Fintype.ofFinite ι; have := Fintype.ofFinite κ
  ext; simp [place_apply, ← e.sum_comp]

private theorem part_cross_sup {X : Ind Ω I} {Y : Ind Ω J} (o : X.SupportedOnSites₂ Sᶜ) (o' : Y.SupportedOnSites₂ S) {f : ι → I} {g : κ → J} (hf : f.Injective)
    (hg : g.Injective) : (X.cross ⊤ ⊔ cross ⊤ Y).part (Prod.map f g) = (X.part f).left κ ⊔ (Y.part g).right ι := by
  have e := excess_cross (on_of (Class.top _) f) o (on_of (Class.top _) g) o' disjoint_compl_left
  rw [of_cross_of hf hg, excess_of, excess_of, excess_of, ← ofReal_mul (by simp), ofReal_eq_ofReal_iff (by simp) (mul_nonneg (by simp) (by simp)),
    ← excess_tensor₂ (Class.top _) (o.part f) (Class.top _) (by simpa using o'.part g), Lin.Sub.tens_top, Lin.Sub.left_top,
    GaussianFoundations.excess_of_ge₂ le_top, GaussianFoundations.excess_of_ge₂ le_top] at e
  refine (eq_of_le_of_rk_le (sup_le (le_trans ?_ (part_mono le_sup_left _)) (le_trans ?_ (part_mono le_sup_right _))) (by linarith)).symm <;>
    simp [part_cross hf hg]

private def Bound (R S : Set Site) (X : Ind Ω (I × J)) (K : Ind Ω J) (W : Ind Ω I) (η : ℝ≥0) : Prop :=
  ∃ C : ℝ≥0, ∀ {T : Type} {V V' : Ind Ω T} {Z : Ind Ω (I × T)}, V.SupportedOnSites₂ (R ∪ S)ᶜ → V'.SupportedOnSites₂ (R ∪ S)ᶜ → Z.SupportedOnSites₂ Sᶜ → cross ⊤ V' ≤ Z →
    (W.cross V).excess Z ≤ η * V.excess V' + C * (X.cross V).excess ((Z.cross ⊤ ⊔ cross ⊤ K).pull exchange)

private theorem apart : Disjoint R (R ∪ S)ᶜ := disjoint_compl_right.mono_left Set.subset_union_left

private theorem Bound.sup {X : Ind Ω (I × J)} {K W W' η η'} (o : W.SupportedOnSites₂ R) (o' : W'.SupportedOnSites₂ R) :
    Bound R S X K W η → Bound R S X K W' η' → Bound R S X K (W ⊔ W') (η + η') := by
  refine fun ⟨C, h⟩ ⟨D, k⟩ => ⟨C + D, fun {T V V' Z} a b c l => ?_⟩
  have e := iSup_cross (X := fun b => cond b W W') (Bool.rec o' o) a apart
  simp only [iSup_bool_eq, cond] at e
  grw [e, isExcess.sup_le, h a b c l, k a b c l]; push_cast; exact le_of_eq (by ring)

private theorem bound_of {X : Ind Ω (I × J)} {K : Ind Ω J} {f : ι → I} {g : κ → J} (hf : f.Injective) (hg : g.Injective) {W : Ω.Sub ι}
    (o : GaussianFoundations.On R W) (oK : K.SupportedOnSites₂ S) {η : ℝ≥0} {C : ℝ}
    (h : ∀ t : Trial Ω ι R S, GaussianFoundations.exc (W.tens t.V) t.Z ≤ η * GaussianFoundations.exc t.V t.V' + C * t.err (X.part (Prod.map f g)) (K.part g)) :
    Bound R S X K (of f W) η := by
  refine ⟨C.toNNReal, fun {T V V' Z} a b c l => ?_⟩
  conv_lhs => rw [← iSup_of V, cross_iSup (on_of o f) (fun H => on_of (a H) _) apart,
    isExcess.iSup (Monotone.directed_le fun _ _ l => cross_mono le_rfl (monotone_of V l))]
  refine iSup_le fun H => ?_
  have v : (Subtype.val : H → T).Injective := Subtype.val_injective
  rw [of_cross_of hf v, excess_of]
  refine (ofReal_le_ofReal (h ⟨V.on H, V.on H ⊓ V'.on H, Z.part (Prod.map f Subtype.val), a H, Class.inf _ (a H) (b H), c.part _, inf_le_left,
    (Lin.Sub.right_mono inf_le_right).trans (by simpa [part_cross hf v] using part_mono l (Prod.map f (Subtype.val : H → T)))⟩)).trans
    (ofReal_add_le.trans (add_le_add ?_ ?_))
  · rw [ofReal_mul η.coe_nonneg, ofReal_coe_nnreal]; gcongr
    simpa [GaussianFoundations.excess_eq_rank_sub_rank_inf₂] using ofReal_excess_part_le_excess V V' (Subtype.val : H → T)
  · refine (ofReal_mul' (GaussianFoundations.exc_nonneg ..)).trans_le (mul_le_mul' le_rfl (le_trans (le_of_eq ?_)
      (ofReal_excess_part_le_excess _ _ (Prod.map (Prod.map f g) (Subtype.val : H → T) ∘ exchange.symm))))
    rw [part_equiv, part_cross (hf.prodMap hg) v, part_pull]; congr 2
    exact (part_cross_sup c oK (hf.prodMap v) hg).symm

private theorem exists_near {σ : Type} [Nonempty σ] {U : σ → Ind Ω I} (d : Directed (· ≤ ·) U) {W B : Ind Ω I} (l : W ≤ ⨆ s, U s)
    (f : W.excess B ≠ ∞) {η : ℝ≥0∞} (p : η ≠ 0) : ∃ s, W.excess (U s ⊔ B) ≤ η := by
  have e := isExcess.iSup (X := fun s => W ⊓ U s) (d.mono_comp _ fun _ _ => inf_le_inf_left W) B
  rw [← inf_iSup d, inf_eq_left.2 l] at e
  obtain ⟨s, h⟩ : ∃ s, W.excess B < η + (W ⊓ U s).excess B := by
    rw [← lt_iSup_iff, ← ENNReal.add_iSup, ← e, add_comm]; exact lt_add_right f p
  have e := isExcess.sup_eq W (W ⊓ U s) B
  rw [sup_inf_self] at e
  exact ⟨s, (excess_mono le_rfl (sup_le_sup_right inf_le_right B)).trans (lt_of_add_lt_add_right (e.symm.trans_lt h)).le⟩

theorem exists_span (j : SitedFieldEmbedding Ω Ω') {R S : Set Site} (d : Disjoint R S) (u : S.Countable → S = ∅) {X : Ind Ω (I × J)} {K : Ind Ω J}
    (oX : X.SupportedOnSites₂ (R ∪ S)) (oK : K.SupportedOnSites₂ S) : ∃ W : Ind Ω I, W.SupportedOnSites₂ R ∧ X ≤ W.cross ⊤ ⊔ cross ⊤ K ∧
      ∀ W₀ ≤ W, ∀ B : Ind Ω I, W₀.SupportedOnSites₂ R → B.SupportedOnSites₂ R → W₀.excess B ≠ ∞ → ∀ η : ℝ≥0, 0 < η → ∃ C : ℝ≥0,
        ∀ {T : Type} {V V' : Ind Ω' T} {Z : Ind Ω' (I × T)}, V.SupportedOnSites₂ (R ∪ S)ᶜ → V'.SupportedOnSites₂ (R ∪ S)ᶜ → Z.SupportedOnSites₂ Sᶜ →
          (B.map j.toEmb).cross ⊤ ≤ Z → cross ⊤ V' ≤ Z → ((W₀.map j.toEmb).cross V).excess Z ≤ η * V.excess V' +
            C * ((X.map j.toEmb).cross V).excess ((Z.cross ⊤ ⊔ cross ⊤ (K.map j.toEmb)).pull fun p => ((p.1.1, p.2), p.1.2)) := by
  classical
  choose W o le h using fun p : Finset I × Finset J => Span.exists_span j d u (oX.part (Prod.map Subtype.val Subtype.val : p.1 × p.2 → _)) (oK p.2)
  let U (s : Finset (Finset I × Finset J)) := ⨆ p ∈ s, of Subtype.val (W p)
  have oU (s) : (U s).SupportedOnSites₂ R := .iSup fun p => .iSup fun _ => on_of (o p) _
  have bound (s) : ∀ η > 0, Bound R S (X.map j.toEmb) (K.map j.toEmb) ((U s).map j.toEmb) η := by
    induction s using Finset.induction with
    | empty => exact fun _ _ => ⟨0, by simp [U, isExcess.of_le]⟩
    | insert p s _ ih =>
      intro η pos
      obtain ⟨C, h⟩ := h p (η / 2 : ℝ≥0) (by positivity)
      rw [← add_halves η, show U (insert p s) = _ ⊔ U s from Finset.iSup_insert .., map_sup, map_of]
      exact .sup (on_of (j.on (o p)) _) ((on_map j).2 (oU s)) (bound_of (g := (Subtype.val : p.2 → J)) (C := C) Subtype.val_injective
        Subtype.val_injective (j.on (o p)) ((on_map j).2 oK) (by simpa only [part_map] using h)) (ih _ (half_pos pos))
  refine ⟨⨆ s, U s, .iSup oU, le_iff_prod.2 fun F G => (le (F, G)).trans ?_, fun W₀ l B o₀ oB f η p => ?_⟩
  · rw [part_cross_sup ((SupportedOnSites₂.iSup oU).mono d.subset_compl_right) oK Subtype.val_injective Subtype.val_injective]
    exact sup_le_sup_right (Lin.Sub.left_mono (of_le_iff.1 (le_iSup_of_le {(F, G)} (by simp [U])))) _
  obtain ⟨s, near⟩ := exists_near (U := U) (Monotone.directed_le fun _ _ l => biSup_mono l) l f (η := (η / 2 : ℝ≥0)) (by simpa using p.ne')
  obtain ⟨C, h⟩ := bound s _ (half_pos p)
  refine ⟨C, fun {T V V' Z} a b c lB lV => ?_⟩
  have e := excess_cross ((on_map j).2 o₀) ((on_map j).2 ((oU s).sup oB)) a (a.inf b) apart
  have k : ((W₀.map j.toEmb).cross V).excess (((U s).map j.toEmb).cross V ⊔ Z) ≤ (η / 2 : ℝ≥0) * V.excess V' := by
    rw [excess_map, isExcess.inf_right, ← isExcess.inf_right] at e
    grw [← near, ← e]
    refine excess_mono le_rfl ((inf_le_inf_right _ (cross_mono (le_top (a := W₀.map j.toEmb)) (le_refl V))).trans ?_)
    rw [← inf_sup_assoc_of_le _ (cross_mono (le_refl (⊤ : Ind Ω' I)) (inf_le_left : V ⊓ V' ≤ V)), cross_inf_cross, top_inf_eq, inf_top_eq, map_sup,
      _root_.sup_eq_iSup (map _ _), iSup_cross (Bool.rec ((on_map j).2 oB) ((on_map j).2 (oU s))) a apart, iSup_bool_eq, sup_assoc]
    refine sup_le_sup_left (sup_le ?_ ?_) _
    exacts [(cross_mono (le_refl (B.map j.toEmb)) (le_top (a := V))).trans lB, (cross_mono le_rfl (inf_le_right (a := V) (b := V'))).trans lV]
  grw [isExcess.triangle _ (((U s).map j.toEmb).cross V ⊔ Z) Z, k, isExcess.sup_left, h a b c lV, ← add_assoc, ← add_mul, ← ENNReal.coe_add,
    _root_.add_halves]
  rfl

end GaussianFoundations.Lines.Ind

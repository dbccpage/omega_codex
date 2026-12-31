import Gln.GaussianModel.Foundations.CurveSquare.ThinBoxes.ConstantLetters
import Gln.GaussianModel.Foundations.Graphs.Heights.SpanSheaves
import Gln.GaussianModel.Foundations.Graphs.Heights.Defs
import Gln.GaussianModel.Foundations.Graphs.Boxes.SliceFormulas

noncomputable section
namespace GaussianFoundations.Rules.Thin
open Finset Lin.Sub Sheaf Places Graphs Heights Boxes Filter Topology MeasureTheory
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} {U : ℕ → Set Site} {B Y : ℕ → L.Sub Unit} {m j d k : ℕ}
  {θ r a b t ρ ε C : ℝ}

variable (c) in
def terms (B : ℕ → L.Sub Unit) (m j k : ℕ) : L.Sheaf (Fin k) :=
  (pairs m j).sup fun p => letters _ B p.2 ⊓ sheaf (sec c.σ k k (sheaf (p.1.inf B)))

theorem alphabet_value (h : Alphabet c.σ U B) (y : c.Point) : Alphabet c.σ U fun i => y (B i) :=
  ⟨⟨h.disjoint, fun i => y.on (h.on i), fun _ => y.isBundle_point_apply _⟩, h.off, fun _ => c.C.regular_const (y.const _)⟩

theorem exists_square [RegularDivisors L] [MovingDivisors c] (h : Alphabet c.σ U B) (e : ∀ i, c.Expr (B i)) (m j) : ∃ P : Boxes.Square c, Bdl P.B ∧
    (∀ᶠ y : c.Point in c.generic, P.slice y = mixed B (fun i => y (B i)) m j) ∧ ∀ k, (sheaf (P.gens k)).map (out k P.f) ≤ terms c B m j k := by
  have l (S : Finset ℕ) : Letter c (S.inf B) := ⟨c.Expr.finsetInf fun i _ => e i, h.off_inf S⟩
  have s k F : (c.σ.Γ k F).map (out k 1) = sec c.σ k k F := by
    rw [sec, c.σ.Γw_self, reindex_eq_map]; congr 1; ext; simp [out]
  have all (J : Finset (Finset ℕ × Finset ℕ)) : ∃ F', Presents (c := c) (fun y => J.sup fun p => sheaf (y (p.2.inf B)) ⊓ sheaf (p.1.inf B)) F'
      fun k => J.sup fun p => (sheaf (p.2.inf B)).pow _ ⊓ sheaf (sec c.σ k k (sheaf (p.1.inf B))) := by
    induction J using Finset.induction with
    | empty => exact ⟨_, by simpa using Presents.first (Letter c).bot⟩
    | insert p J _ ih =>
      obtain ⟨_, ih⟩ := ih
      simp only [sup_insert, ← s] at ih ⊢
      exact ⟨_, (((Presents.first (l p.2)).sup_inf (.second (l p.1))).2.sup_inf ih).1⟩
  obtain ⟨P, _, b, f, g⟩ := (all (pairs m j)).choose_spec.exists_square
  refine ⟨P, b, ?_, by simpa only [terms, letters_eq h.bdl, sheaf_pow (h.isBundle_finset_inf _)] using g⟩
  filter_upwards [f, eventually_countable_forall.2 fun i => c.eventually_dom (c.alg_of_expr (e i))] with y f d
  have h' := alphabet_value h y
  rw [← f.1, mixed, Heights.words_eq_sup h.disjoint h.on h'.on h.bdl h'.bdl]
  exact sup_congr rfl fun p _ => by rw [sheaf_inf (h.isBundle_finset_inf _) (h'.isBundle_finset_inf _), inf_comm, y.emb.map_finsetInf fun i _ => d i]

theorem lenTo_terms_le (h : Alphabet c.σ U B) (h' : Alphabet c.σ U Y) (cY : ∀ i, c.C (Y i)) {N : L.Sub (Fin k)} (cN : c.C N) (oN : On c.σ.sites N)
    {v : L.Place} (hθ : 0 < θ) (r0 : 0 ≤ r) (hr : ∀ i, cost v θ (B i) (Y i) ≤ r) (p : 0 ≤ a) :
    lenTo (terms c B m (j + d) k ⊔ sheaf N) v a ≤
      (rk (sec c.σ k k (mixed B Y m j) ⊔ N) + Real.exp (3 * r * m - d + θ * a) * sheafCorank (sheaf N)) * a := by
  set V := sec c.σ k k (mixed B Y m j) ⊔ N
  have bV : Bdl V := c.C.bundle_of_constant (c.C.sup (const_sec ..) cN)
  have lV : sheaf N ≤ sheaf V := sheaf_mono bV le_sup_right
  have : rise (terms c B m (j + d) k) (sheaf V) v a ≤ _ := within_words h.disjoint h.on h'.on h.bdl h'.bdl
    (fun i => On.mono oN (Set.subset_compl_comm.1 (h.off i))) (c.C.bundle_of_constant cN) hθ r0 hr (range m) d (pairs m (j + d)) (·.2) _
    (fun p hp => ⟨(mem_pairs.1 hp).2.1, fun i hi => lies_sheaf (On.mono (on_sec c.σ (lies_sheaf (h.on_inf
      (h.subset_compl (disjoint_right.1 (mem_pairs.1 hp).2.2.1 hi))))) (Set.union_subset (Set.subset_compl_comm.1 (h.off i)) le_rfl))⟩) lV
    (fun p hp T hT n => by
      have q : c.C ((p.2 \ T).inf Y) := c.C.finsetInf fun i _ => cY i
      have D := c.σ.dom_sheaf (h.regular_inf p.1) (h.off_inf _)
      rw [letters_eq h'.bdl, ← sheaf_inf (Bdl.pow (h'.isBundle_finset_inf _)) (c.C.bundle_of_constant (const_sec ..)), inf_comm, ← sec_inf_const D q (h'.off_inf _)]
      refine sheaf_mono bV (le_sup_of_le_left (sec_mono (Class.inf _ D (c.σ.dom_const q (h'.off_inf _))) (h.dom_mixed h') ?_))
      rw [mixed, Heights.words_eq_sup h.disjoint h.on h'.on h.bdl h'.bdl, ← sheaf_inf (h.isBundle_finset_inf _) (h'.isBundle_finset_inf _)]
      exact le_sup_of_le (swap_mem_pairs (subset_mem_pairs (S := p.2 \ T) (swap_mem_pairs hp) sdiff_subset
        (by simpa [Finset.inter_eq_right.2 hT] using n))) le_rfl) a p
  rw [rise, lenTo_sheaf bV v p, card_range] at this
  rw [Real.exp_add]; linarith [lenTo_mono (sup_le_sup_left lV (terms c B m (j + d) k)) v (le_refl a)]

variable [MovingDivisors c] [Graphs c]

theorem cost_letter_translate_bound {y : c.Point} (F : y.Fine) {v : L.Place} (u : 0 < y.unit v) (hθ : 0 < θ) (p : 0 < m) (g)
    (l : ∀ h ≥ 0, c.S.γ - c.S.s (y.offset v) h ≤ ε + C * h) :
    cost v (θ * m / y.unit v) (perm g (c.tr (low 1 m) c.B)) (y (perm g (c.tr (low 1 m) c.B))) ≤ ε + C / θ := by
  have b := Invariant.bdl_perm g (c.isBundle_of_expr (c.expr_tr (low 1 m) c.expr_B))
  refine (cost_weightedExcess_le (ε := ε) (C := C * m / y.unit v) b (y.isBundle_point_apply _) (by positivity) fun a ha => ?_).trans_eq (by field_simp)
  have e := F.tail_meet u (low 1 m) (low 1 m) (m / y.unit v * a)
  rw [exp_low 1 p, show y.unit v * (Z.exp 1 / m * (m / y.unit v * a)) = a by simp [field],
    show low 1 m * y.offset v * (low 1 m)⁻¹ = y.offset v by rw [low, one_mul, Z.real_comm]; group] at e
  rw [excAt_eq b (y.isBundle_point_apply _), y.map_perm, ← move_sheaf, ← move_sheaf, ← Hom.map_sup, tail_move, ← Curve.Point.meet, e, Emb.rk_eq,
    y.emb.rk_eq (y.dom_tr _ F.dom_B), (c.tr _).rk_eq (c.alg_of_expr c.expr_B), c.rk_B]
  convert l (m / y.unit v * a) (by positivity) using 1
  exacts [by simp, by ring]

variable [RegularDivisors L]

theorem Λ_eq_zero {φ : Z → ℝ} (p : IsProfile φ) (ht : c.S.t₁ < t) (h1 : t + ρ ≤ 1) (hθ : 0 < θ) (r0 : 0 ≤ ε + C / θ)
    (hρ : 3 * (ε + C / θ) + θ * b < ρ) (hb : ∀ σ, φ σ ≤ b) (l : ∀ σ, φ σ ≠ 0 → ∀ h ≥ 0, c.S.γ - c.S.s σ h ≤ ε + C * h) :
    ∀ᶠ y in c.generic, y.Λ (c.S.bump t) φ (c.S.bump (t + ρ)) = 0 := by
  have ρ0 : 0 ≤ ρ := by linarith [mul_nonneg hθ.le ((p.nonneg 1).trans (hb 1))]
  have ht' : c.S.t₁ < t + ρ := by linarith
  obtain ⟨S, cS, o⟩ := exists_on_family fun m => c.tr (low 1 m) c.B
  obtain ⟨g, cp, off⟩ := exists_copies ℕ Set.countable_empty cS c.σ.countable (by simp)
  let B m i := perm (g i) (c.tr (low 1 m) c.B)
  have e m i : c.Expr (B m i) := c.C.expr_perm _ (c.expr_tr _ c.expr_B)
  have h m : Alphabet c.σ (g · '' S) (B m) := ⟨⟨cp.pairwise, fun _ => On.image (o m) _, fun _ => c.isBundle_of_expr (e m _)⟩,
    fun i => (off i).subset_compl_left, fun _ => c.reg_of_alg (c.alg_of_expr (e m _))⟩
  have cut {y : c.Point} (F : y.Fine) {t} (ht : c.S.t₁ < t) {j : ℕ → ℕ} (hj : Tendsto (fun m => (j m : ℝ) / m) atTop (𝓝 (1 - t))) :
      TendsTo (fun m => mixed (B m) (fun i => y (B m i)) m (j m)) (y.graph (c.S.bump t)) := by
    have := F.cutsOut ht 1 1 id j (fun _ => g) tendsto_id hj
    simp only [Curve.Point.meet, Hom.map_sup, move_sheaf, ← y.map_perm, Z.exp_one, one_mul, inv_one, mul_one] at this
    exact this fun m => ⟨_, fun i _ => (Lies _).sup (lies_sheaf ((h m).on i)) (lies_sheaf (y.on ((h m).on i))), fun _ _ _ l => cp.pairwise l.ne⟩
  obtain ⟨j, hj⟩ : ∃ j : ℕ → ℕ, Tendsto (fun m => (j m : ℝ) / m) atTop (𝓝 (1 - (t + ρ))) := ⟨_, tendsto_level h1⟩
  have hk : Tendsto (fun m => ((j m + ⌈ρ * m⌉₊ : ℕ) : ℝ) / m) atTop (𝓝 (1 - t)) := by
    simpa [add_div, ← sub_sub] using hj.add (tendsto_level (t := 1 - ρ) (by linarith))
  choose P bP slice gens using fun m => exists_square (h m) (e m) m (j m + ⌈ρ * m⌉₊)
  have A : Approach P (c.graph (c.S.bump t)) := by
    filter_upwards [c.fine, eventually_countable_forall.2 slice, Curve.MovingDivIn.coe_of (c.movingDiv_graph (c.S.isProfile_bump ht))] with y F s q
    simp only [s]; exact (cut F ht hk).congr q.symm
  filter_upwards [c.fine, eventually_countable_forall.2 fun m => (P m).excessMod_sections_le (bP m)] with y F sat
  have r' := F.regular p
  have r := F.regular (c.S.isProfile_bump ht')
  have d' := deg_nonneg r'
  refine le_antisymm ?_ (Real.iSup_nonneg fun _ => excMod_nonneg ..)
  simp only [Curve.Point.Λ, F.apply_K (c.S.isProfile_bump ht')]
  have W := (cut F ht' hj).lenMod
  generalize y.graph (c.S.bump (t + ρ)) = J at r W ⊢
  have key {m} (m0 : 0 < m) k : excMod (y.graph φ) ((P m).secs k) (c.σ.van k J) ≤
      (lenMod J (mixed (B m) (fun i => y (B m i)) m (j m)) + Real.exp (m * (3 * (ε + C / θ) + θ * b - ρ)) * ∫ v, J v) * ∫ v, y.graph φ v := by
    have h' := alphabet_value (h m) y
    have bN := c.C.bundle_of_constant (c.σ.vanLaws.const k J)
    have μ : sheafCorank (sheaf (c.σ.van k J)) ≤ ∫ v, J v := by simpa [sheafCorank_sheaf bN, exc] using exc_van_le_integral r (k := k) ⊤
    have x := c.σ.vanLaws.excess_le_lenMod ((h m).dom_mixed (m := m) (j := j m) h') r k
    rw [show ∀ F, c.σ.Γ k F = (sec c.σ k k F).left Unit from fun F => by ext; simp [sec, Unique.forall_iff], excess_left₂, Nat.card_unique, Nat.cast_one, one_mul, exc] at x
    refine (sat m _ r' (.of_forall fun v n => ⟨_, Curve.Point.pure_of_unit ((y.unit_nonneg v).lt_of_ne' (left_ne_zero_of_mul n))⟩) k _ bN).trans ?_
    rw [sub_le_iff_le_add, ← add_mul, ← integral_const_mul]
    refine integral_mono (integrable_lenTo _ r'.integrable) (r'.integrable.const_mul _) fun v => ?_
    by_cases n : y.graph φ v = 0
    · simp [n]
    have u := (y.unit_nonneg v).lt_of_ne' (left_ne_zero_of_mul n)
    have a0 : 0 ≤ y.graph φ v := mul_nonneg u.le (p.nonneg _)
    refine (lenTo_mono (sup_le_sup_right (gens m k) _) v le_rfl).trans ((lenTo_terms_le (h m) h' (fun _ => y.const _) (c.σ.vanLaws.const k J)
      (c.σ.vanLaws.on k J) (by positivity) r0 (fun i => cost_letter_translate_bound F u hθ m0 (g i) (l _ (right_ne_zero_of_mul n))) a0).trans
      (mul_le_mul_of_nonneg_right ?_ a0))
    have : 3 * (ε + C / θ) * m - ⌈ρ * m⌉₊ + θ * m / y.unit v * y.graph φ v ≤ m * (3 * (ε + C / θ) + θ * b - ρ) := by
      grw [← Nat.le_ceil, Curve.Point.graph, hb]; apply le_of_eq; field_simp; ring
    grw [μ, this]; exacts [by linarith, deg_nonneg r]
  have lim := (W.add ((Real.tendsto_exp_atBot.comp (tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg (sub_neg.2 hρ))).mul_const (∫ v, J v))).mul_const
    (∫ v, y.graph φ v)
  simp only [zero_mul, add_zero] at lim
  refine le_of_forall_pos_le_add fun η hη => ge_of_tendsto (lim.add_const η) ?_
  filter_upwards [A.lower r' hη J, eventually_gt_atTop 0] with m low m0
  obtain ⟨k, low⟩ := low.exists
  exact low.trans (add_le_add (key m0 k) le_rfl)

end GaussianFoundations.Rules.Thin

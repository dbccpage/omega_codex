import Gln.GaussianModel.Foundations.Integers.Rigidity.Liouville
import Gln.GaussianModel.Foundations.Integers.CoverAsCurve
import Gln.GaussianModel.Foundations.Galois.GeneralPosition.Main

namespace GaussianFoundations.Integers.Rigid
open Lin.Sub Galois GaussianFoundations.Flow Filter MeasureTheory Places
variable {L L' : Lin} [World L] [HasCopies L] [World L'] [Sheaves L'] [Places L'] {Θ : Theta L} {Z : Flow} {N : Cover Θ Z} (R : Realisation N L')
  {X Y : L.Sub Unit}

theorem complemented (X : L.Sub Unit) : Complemented R.curve (R.ext X) := fun _ p => by
  obtain ⟨C, n, s, f⟩ := SubField.complement (X := X) le_top (hasPackings le_rfl) (.of_hasSwaps HasCopies.swaps) trivial p
  exact ⟨_, R.const n, by rwa [← Hom.map_inf, Emb.rk_eq], by rwa [← Hom.map_sup, ← R.ext.map_top, Emb.excess_hom_eq]⟩

theorem exists_expr (m : N.field X) (o : On R.curve.σ.sitesᶜ X) {ε : ℝ} (p : 0 < ε) :
    ∃ B, N.field B ∧ R.curve.Expr (R.ext B) ∧ On R.curve.σ.sitesᶜ (R.ext B) ∧ dist X B < ε := by
  let P : Class L := N.field.toClass ⊓ ⨅ g, R.curve.Expr.preimage (R.ext.toHom.comp (perm g).toHom)
  obtain ⟨A, a, e⟩ := R.code
  have le : R.curve.Expr ≤ R.ext.above P := R.curve.expr_le
    (fun _ _ _ h => R.ext.neutral_le_above (F := P) (fun _ _ _ n => ⟨N.act.constants_le n, Class.iInf_apply.2 fun g =>
      Class.le_adjoin _ _ (R.const ((neutral_perm g).2 n))⟩) (R.curve.C.neutral h))
    fun g z => by
      rw [e, ← R.ext.map_perm]
      exact R.ext.above_self ⟨by simp [a], Class.iInf_apply.2 fun k => by simpa [R.ext.map_perm, e, perm_mul] using R.curve.expr_copy (k * g) z⟩
  obtain ⟨Y, y, l⟩ := Metric.mem_closure_iff.1 (R.alg m) ε p
  obtain ⟨B, b, -, -, d⟩ := R.ext.exists_near R.keeps R.swaps (le y) X
  obtain ⟨g, fix, off⟩ := exists_perm_off R.curve.σ.countable o B
  exact ⟨_, N.field.perm_mem g b.1, Class.iInf_apply.1 b.2 g, R.ext.toFieldEmbedding.on off, by rwa [← fix, Emb.dist_eq, d]⟩

variable [RegularDivisors L'] [MovingDivisors R.curve] [Graphs R.curve]

theorem rarelyDrops [Fibres R.curve] (x : N.field X) (y : N.field Y) (ox : On R.curve.σ.sitesᶜ X) (oy : On R.curve.σ.sitesᶜ Y) :
    RarelyDrops R.curve (R.ext X) (R.ext Y) := fun δ d => by
  obtain ⟨X', x', ex, ox, dx⟩ := exists_expr R x ox (ε := δ / 8) (by positivity)
  obtain ⟨Y', y', ey, oy, dy⟩ := exists_expr R y oy (ε := δ / 8) (by positivity)
  obtain ⟨r, h⟩ := liouville ex ey ox oy (half_pos d)
  obtain ⟨a, ha⟩ := exists_ht_le ex
  obtain ⟨b, hb⟩ := exists_ht_le ey
  have p : 0 < δ / 2 / 8 := by positivity
  have big := (tendsto_id.const_mul_atTop p).eventually_ge_atTop
  filter_upwards [eventually_ge_atTop r, eventually_ge_atTop 0, big (a + 1), big (b + 1)] with C hr C₀ la lb s l s' l' α v ne
  refine ENNReal.summable.tsum_le_of_sum_le fun I => ?_
  replace h := h (Z.real s) (Z.real s') (by simpa using hr.trans l) (by simpa using hr.trans l')
    (by rw [R.tr_ext x', R.tr_ext y', ← Hom.map_sup]; exact complemented R _) (fun i : I => v i) (ne.comp_of_injective Subtype.val_injective)
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (le_of_mul_le_mul_left (h.trans ?_) p))
  · rw [ENNReal.ofReal_sum_of_nonneg (by simp), ← I.sum_coe_sort]
    refine Finset.sum_le_sum fun i _ => (measure_mono fun z m => ?_).trans_eq
      (ofReal_measureReal (Orbits.isBounded_domain.subset Set.inter_subset_left).measure_lt_top.ne).symm
    have near {X X' : L.Sub Unit} (x : N.field X) (x' : N.field X') u : dist (R.curve.tr u (R.ext X)) (R.curve.tr u (R.ext X')) = dist X X' := by
      simp [R.alg x, R.alg x']
    have four := dist_triangle4 (R.curve.tr (Z.real s) (R.ext X)) (R.curve.tr (Z.real s) (R.ext X'))
      (R.curve.tr (Z.real s') (R.ext Y')) (R.curve.tr (Z.real s') (R.ext Y))
    rw [near x x', near y' y, dist_comm Y'] at four
    refine ⟨m.1, show dist _ _ + _ ≤ _ from ?_⟩
    replace m := m.2.out
    simp only [Curve.tr_tr] at m ⊢
    grw [dist_triangle4 _ (val _ (R.curve.tr (Z.real s * z) (R.ext X))) (val _ (R.curve.tr (Z.real s' * z) (R.ext Y)))]
    linarith [((val (v i).place).dist_le ..).trans_eq (near x' x (Z.real s * z)), dist_comm X X',
      ((val (v i).place).dist_le ..).trans_eq (near y y' (Z.real s' * z))]
  grw [ha, hb, Z.exp_real, Z.exp_real]
  simp only [id] at la lb
  nlinarith [Real.one_le_exp (C₀.trans l), Real.one_le_exp (C₀.trans l')]

end GaussianFoundations.Integers.Rigid

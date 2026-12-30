import Gln.GaussianModel.Ramanujan.BaseChange.KuznetsovComparison.Kuznetsov
import Gln.GaussianModel.Ramanujan.BaseChange.KuznetsovComparison.SplitPlaces
import Gln.GaussianModel.Ramanujan.BaseChange.PoincareSeries.NearlySquareIntegrable

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanBound.Change.Compare
open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp Automorphic.Tate Matrix Filter Topology
open scoped Classical Pointwise
variable {n : ℕ} {E : Type} [Field E] [NumberField E] {u v : Place E} {a : E} {S : Finset (Place E)} {f : GA n E → ℂ} {f' : GL (Fin n) (Loc u) → ℂ}
  {h : Hecke n} {m : ℤ}

theorem compact_hecke (k : HasCompactSupport f) : HasCompactSupport (hecke v h m f) := by
  obtain ⟨s, z, e⟩ := Series.exists_translates v h m
  rw [e, ← Finset.sum_fn]
  exact .finset_sum fun x _ => (k.comp_homeomorph (.mulRight (matrixAt v x))).mul_left

theorem hecke_poincare (c : Continuous f) (k : HasCompactSupport f) : hecke v h m (poincare a f) = poincare a (hecke v h m f) := funext fun g => by
  obtain ⟨s, z, e⟩ := Series.exists_translates v h m
  have sum (g) : Summable fun γ => whittaker a f (global γ * g) := summable_of_hasFiniteSupport <|
    (finite_moves isCompact_singleton (hasCompactSupport_whittaker k)).subset fun _ ne => ⟨g, rfl, subset_tsupport _ ne⟩
  rw [poincare_eq_tsum (Series.continuous_hecke c) (compact_hecke k)]
  simp only [e, poincare_eq_tsum c k, ← tsum_mul_left]
  rw [← Summable.tsum_finsetSum fun x _ => (sum _).mul_left _]
  simp only [whittaker, Finset.sum_mul, ← integral_const_mul, mul_assoc]
  exact tsum_congr fun γ => (integral_finsetSum _ fun x _ => integrable_cell
    (((c.comp (continuous_upper.mul_const _)).mul (continuous_additiveCharacter₆.comp continuous_simple.neg)).const_mul _)).symm

theorem compPart_matrixAt (m : v ∉ S) (x : GL (Fin n) (Loc v)) : compPart S (matrixAt v x) = 1 := by
  ext; simp [matrixAt_apply, toPart_adeleAt m, one_apply]

theorem coe_comp (g : GA n E) : g.1.map (ev v) = (comp v g).1 := rfl

@[simp] theorem comp_long : comp v (long : GA n E) = long := map_long _

theorem graft_eq (c : Continuous f) (b : ∀ p ∉ S, IsBasic p f) (m : u ∉ S) (g) :
    graft f' f g = f' (comp u g) * (away (insert u S) 0 (long * g).1 * f (trunc S g)) := by
  rw [graft, away]
  simp only [map_zero, coe_comp, basic_long, map_mul, comp_long, long_long_mul, Finset.mem_insert, not_or]
  refine congrArg _ ?_
  split_ifs with k
  · rw [← apply_trunc c (fun p m => (b p m).1), one_mul, trunc, trunc, map_mul, map_inv, compPart_matrixAt m, inv_one, mul_one]
    intro p m
    obtain rfl | ne := eq_or_ne p u
    · simp
    · simpa [ne] using k p ⟨ne, m⟩
  · rw [zero_mul]
    exact by_contra fun z => k fun p m => by simpa [m.1] using (b p m.2).mem _ z

theorem kuznetsov_graft (t : IsTest f) (b : ∀ p ∉ S, IsBasic p f) (s : IsStep f') (o : OnCell f') (mu : u ∉ S) (mv : v ∉ insert u S) (x y) :
    whittaker a (hecke v h m (poincare a fun g => graft f' f (spread S x * g))) (spread S y) = ∑' t, total a 0 (fun X =>
      glue S 0 (wide f') (fun X => atOne (v.adicCompletionIntegers E) h m fun g : GL (Fin n) (Loc v) => basic 0 (X * g.1)) X *
        wide (fun g => f (spread S (x * g * y))) (X.map (toPart S))) t := by
  have ⟨ne, m'⟩ : v ≠ u ∧ v ∉ S := by simpa using mv
  have c : Continuous fun g => graft f' f (spread S x * g) := by have := t.1; have := s.1.continuous; unfold graft; fun_prop
  have k : HasCompactSupport fun g => graft f' f (spread S x * g) :=
    (HasCompactSupport.intro (f := graft f' f) (IsCompact.mul t.2 (s.2.image continuous_matrixAt)) fun g => not_imp_comm.1 fun z =>
      ⟨_, subset_closure (right_ne_zero_of_mul z), _, ⟨_, subset_closure (left_ne_zero_of_mul z), rfl⟩, inv_mul_cancel_right ..⟩).comp_homeomorph (.mulLeft _)
  rw [hecke_poincare c k]
  refine .trans ?_ (kuznetsov (u := u) ?_ ((Series.continuous_hecke (v := v) (h := h) (m := m) c).comp (continuous_mul_const (spread S y)))
    ((compact_hecke k).comp_homeomorph (.mulRight _)) fun X z => cell_wide o (left_ne_zero_of_mul (right_ne_zero_of_mul (left_ne_zero_of_mul z))))
  · simp only [whittaker, poincare, series, seed, Function.comp, mul_one, mul_assoc]
  intro g
  obtain ⟨r, z, e, -⟩ := exists_sum h m (v.adicCompletionIntegers E) (Loc v)
  simp only [Function.comp, hecke, glue, e, Finset.sum_mul]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [graft_eq t.1 b mu, away_insert mv, away_congr (Y := g.1) fun p m => ?_, show g.1.map (toPart S) = (compPart S g).1 from rfl]
  · simp only [coe_comp, wide_coe, trunc, map_mul, comp_spread mu, comp_spread m', comp_long, map_long (toPart S), compPart_spread, compPart_matrixAt m',
      comp_matrixAt, comp_matrixAt_ne ne.symm, map_zero, one_mul, mul_one, mul_assoc, long_long_mul]
    rw [Units.val_mul]; ring
  simp only [Finset.mem_insert, not_or] at m
  simp only [coe_comp, map_mul, comp_spread m.2.2, comp_long, comp_matrixAt_ne m.1, one_mul, mul_one, long_long_mul]

end RamanujanBound.Change.Compare

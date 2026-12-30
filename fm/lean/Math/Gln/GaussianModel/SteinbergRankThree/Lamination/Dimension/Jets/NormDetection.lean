import Gln.GaussianModel.SteinbergRankThree.Lamination.Dimension.Jets.Pivots
import Gln.GaussianModel.SteinbergRankThree.Lamination.Dimension.Jets.Ordinary
import Gln.GaussianModel.SteinbergRankThree.Lamination.Dimension.Defs
import Gln.GaussianModel.SteinbergRankThree.Labels.Jets.Multiplication

noncomputable section

namespace SteinbergRankThree.Lam

open Maass Half Filter Topology IsUltrametricDist Submodule
open MvPowerSeries (coeff)
open scoped NNReal

variable [Datum] {σ : Scale} {P : Type} [Leaf P] {𝕜 : Coef} {x z : P} {f : P → Cl} {B : ℝ≥0} {R : ℕ}

namespace Dim

theorem nnnorm_wallProd (m : z ∈ region P 0) (s) : ‖wallProd s z‖₊ = 1 := by
  refine Multiset.prod_induction (‖·‖₊ = 1) _ (by simp +contextual) nnnorm_one (Multiset.forall_mem_map_iff.2 fun a _ => le_antisymm ?_ ?_)
  · obtain ⟨c, n, e⟩ := Leaf.isWall a.1 a.2
    rw [e]
    refine (nnnorm_add_le_max ..).trans (max_le ?_ (nnnorm_sum_le_of_forall_le fun v _ => ?_))
    · rw [nnnorm_algebraMap']; exact (norm_fst_le c).trans n.le
    · rw [nnnorm_smul]; exact mul_le_one' ((norm_le_pi_norm c.2 v).trans ((norm_snd_le c).trans n.le)) (by simpa using m.1 v)
  · simpa [inv_le_one₀ (nnnorm_pos.2 (wall_ne_zero a.2 z))] using m.2 a a.2

theorem monomial_le (m : x ∈ region P R) (k : z ∈ region P R) (d) : ‖monomialAt x d z‖₊ ≤ ∏ v, ((ℓ : ℝ≥0) ^ R) ^ d v := by
  simp only [monomialAt, nnnorm_prod, nnnorm_pow, sub_eq_add_neg]
  gcongr with v; exact (nnnorm_add_le_max ..).trans (max_le (k.1 v) (by simpa using m.1 v))

theorem coeff_le (m : x ∈ region P 0) (h : f ∈ Sec 𝕜 (region P 0) fun _ => B) (d) : ‖coeff d (series x f)‖₊ ≤ B := by
  have : (𝓝[<] (1 : ℝ≥0)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, one_pos⟩
  rw [series_eq h.1]
  refine le_of_tendsto (x := 𝓝[<] 1) (f := fun r => ‖coeff d (taylor x f)‖₊ * r ^ d.degree)
    ((Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall fun r l => ?_)
  have l : r * height x < 1 := mul_lt_of_lt_of_le_one l (by simpa using mem_region_iff_height.1 m)
  exact (h.1.cauchy l).1 (fun y k => h.2 y (by rwa [mem_region_iff_height, height_eq_of_mem_disc l k, ← mem_region_iff_height])) d

def numer (x : P) (s : Multiset (walls (P := P))) (d : Var P →₀ ℕ) : (P → Cl) →ₗ[Cl] Cl := coeff d ∘ₗ series x ∘ₗ .mulRight Cl (wallProd s)

theorem numer_mem (k : 𝕜.Has x) (a : IsFn 𝕜 f) (s d) : numer x s d f ∈ 𝕜 := by
  have a : IsFn 𝕜 (f * wallProd s) := a.mul (isFn_wallProd s).1
  simpa [numer, series_eq a] using a.coeff_mem k d

theorem numer_le (m : x ∈ region P 0) (h : f ∈ Sec 𝕜 (region P 0) fun _ => B) (s d) : ‖numer x s d f‖₊ ≤ B :=
  coeff_le (f := f * wallProd s) m ⟨h.1.mul (isFn_wallProd s).1, fun z m => by simpa [nnnorm_wallProd m] using h.2 z m⟩ d

theorem eventually_expansion (a : IsFn 𝕜 f) (x) : ∀ᶠ s in atTop, ∀ᶠ F : Finset _ in atTop,
    ∀ z, f z * wallProd s z = ∑ d ∈ F, numer x s d f * monomialAt x d z := by
  obtain ⟨p, s, e⟩ := isFn_iff_quotient.1 a
  filter_upwards [eventually_ge_atTop s] with t l
  obtain ⟨p, e⟩ : ∃ p : MvPolynomial (Var P) Cl, ∀ z, f z * wallProd t z = p.eval (coord z) := by
    obtain ⟨u, rfl⟩ := exists_add_of_le l
    choose q k using fun a : walls (P := P) => (Leaf.isWall a.1 a.2).exists_poly
    refine ⟨p.map (algebraMap _ _) * (u.map q).prod, fun z => ?_⟩
    rw [wallProd_add, ← mul_assoc, e]; simp [wallProd, k, map_multiset_prod, MvPolynomial.aeval_def]
  obtain ⟨q, k⟩ : ∃ q : MvPolynomial (Var P) Cl, expandAt (coord x) p = q := ⟨p.aeval fun v => .C (coord x v) + .X v, by
    clear e; unfold expandAt; induction p using MvPolynomial.induction_on <;> simp_all [MvPowerSeries.algebraMap_apply]⟩
  have n : series x (f * wallProd t) = q := by rw [series_eq (f := f * _) (a.mul (isFn_wallProd t).1), ← k, ← taylor_eval]; exact congrArg _ (funext e)
  filter_upwards [eventually_ge_atTop q.support] with F l z
  simpa [numer, n, e, monomialAt, k] using (sums_expandAt (coord x) (coord z) p).unique
    (hasSum_sum_of_ne_finset_zero (s := F) fun d m => by simp [k, MvPolynomial.notMem_support_iff.1 (mt (@l d) m)])

variable {t : Finset (P → Cl)} (m : x ∈ region P 0) (k : 𝕜.Has x) (h : ∀ f ∈ t, IsFn 𝕜 f)
include m k h

theorem exists_denominatorInv : ∃ (s : _) (D : Finset _), D.card ≤ t.card ∧
    ∀ B, ∀ f ∈ span Cl (t : Set (P → Cl)), (∀ d ∈ D, ‖numer x s d f‖₊ ≤ B) → ∀ z ∈ region P 0, ‖f z‖₊ ≤ B := by
  classical
  obtain ⟨s, e⟩ := (t.eventually_all.2 fun f m => eventually_expansion (h f m) x).exists
  obtain ⟨F, e⟩ := (t.eventually_all.2 e).exists
  obtain ⟨D, v, p⟩ := exists_pivots (b := fun f : t => f.1) (.pi fun d : F => numer x s d) fun f _ => numer_mem k (h f f.2) ..
  refine ⟨s, D.map (.subtype _), by simpa using p.card_le, fun B f o l z r => ?_⟩
  have e : f z * wallProd s z = ∑ d ∈ F, numer x s d f * monomialAt x d z := by
    clear l
    induction o using span_induction with
    | mem f m => exact e f m z
    | zero => simp
    | add _ _ _ _ a b => simp [add_mul, a, b, Finset.sum_add_distrib]
    | smul _ _ _ a => simp [mul_assoc, a, Finset.mul_sum]
  rw [← mul_one ‖f z‖₊, ← nnnorm_wallProd r s, ← nnnorm_mul, e]
  refine nnnorm_sum_le_of_forall_le fun d n => (nnnorm_mul ..).trans_le (mul_le_of_le_of_le_one ?_ (by simpa using monomial_le m r d))
  have e := congrFun (p.sum_eq f (by simpa using o)) ⟨d, n⟩
  simp only [LinearMap.pi_apply] at e
  rw [← e, map_sum]
  refine nnnorm_sum_le_of_forall_le fun w _ => ?_
  by_cases c : w ∈ D
  · simpa using mul_le_of_le_of_le_one (l w (Finset.mem_map_of_mem _ c)) (show ‖numer x s d (v w)‖₊ ≤ 1 from p.norm_le w ⟨d, n⟩)
  · simp [p.eq_zero w c]

theorem exists_detector {n : ℕ} (c : t.card ≤ n ^ Fintype.card (Var P)) : ∃ A : (P → Cl) → P → Cl, (∀ 𝕜 : Coef, 𝕜.Has x → IsLinear 𝕜 A) ∧
    (∀ 𝕜, ∀ f ∈ Sec 𝕜 (region P 0) 1, ∀ R, ∀ z ∈ region P R, ‖A f z‖₊ ≤ ℓ ^ (R * n * Fintype.card (Var P))) ∧
    (∃ B : Finset (P → Cl), B.card ≤ t.card ∧ ∀ f, A f ∈ span Cl (B : Set (P → Cl))) ∧
    ∀ B, ∀ f ∈ span 𝕜.int t ⊔ Sec 𝕜 (region P 0) fun _ => B, (∀ z ∈ region P 0, ‖A f z‖₊ ≤ B) → ∀ z ∈ region P 0, ‖f z‖₊ ≤ B := by
  classical
  obtain ⟨s, D, l, p⟩ := exists_denominatorInv m k h
  obtain ⟨e, b⟩ : ∃ e : D ↪ (Var P →₀ ℕ), ∀ d v, e d v ≤ n := by
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := D) (β := Var P → Fin n) (by simpa using l.trans c)
    exact ⟨⟨fun d => Finsupp.equivFunOnFinite.symm (e d ·), fun _ _ h => e.injective (funext fun v => Fin.ext congr($h v))⟩, fun d v => (e d v).2.le⟩
  let A (f) := ∑ d : D, numer x s d f • monomialAt x (e d)
  have lin (𝕜 : Coef) (k : 𝕜.Has x) : IsLinear 𝕜 A :=
    ⟨fun a => mem_Fn.1 (sum_mem fun d _ => mem_Fn.2 ((isFn_const (numer_mem k a s d)).mul (isFn_monomialAt k _))),
      by simp [A, add_smul, Finset.sum_add_distrib], by simp [A, Finset.smul_sum, mul_smul]⟩
  refine ⟨A, lin, fun _ f o R z r => ?_, ⟨Finset.univ.image fun d => monomialAt x (e d), Finset.card_image_le.trans (by simpa using l),
    fun f => sum_mem fun d i => smul_mem _ _ (subset_span (Finset.mem_image_of_mem _ i))⟩, fun B f o u z r => ?_⟩
  · simp only [A, Finset.sum_apply]
    refine nnnorm_sum_le_of_forall_le fun d _ => (nnnorm_mul ..).trans_le (mul_le_of_le_one_of_le (numer_le m o ..) ?_)
    simpa [pow_mul] using (monomial_le (region_mono R.zero_le m) r _).trans
      (Finset.prod_le_pow_card _ _ _ fun v _ => pow_le_pow_right₀ (one_le_pow₀ one_lt_ell.le) (b d v))
  obtain ⟨g, a, g', q, j⟩ := mem_sup.1 o
  have fn : IsFn 𝕜 g := span_induction (p := fun g _ => IsFn 𝕜 g) h (isFn_const (zero_mem _)) (fun _ _ _ _ a b => a.add b)
    (fun c _ _ a => (isFn_const c.2.1).mul a) a
  rw [← j]
  refine (nnnorm_add_le_max ..).trans (max_le (p B g (span_subset_span _ _ _ a) (fun d i => ?_) z r) (q.2 z r))
  rw [eq_add_neg_of_add_eq j, map_add]
  refine (nnnorm_add_le_max ..).trans (max_le ?_ (numer_le m (neg_mem q) ..))
  simpa [A, series_eq (isFn_monomialAt k _), MvPowerSeries.coeff_monomial] using
    coeff_le m ⟨(lin 𝕜 k).isFn (f := f) (j ▸ fn.add q.1), u⟩ (e ⟨d, i⟩)

end Dim

theorem exists_detect [Nonempty (Var P)] (m : x ∈ region P 0) (k : 𝕜.Has x) {t : σ → Finset (P → Cl)} {r : ℝ}
    (h : ∀ᶠ i in σ.𝒰, (∀ f ∈ t i, IsFn 𝕜 f) ∧ (t i).card ≤ r * σ.N i ^ Fintype.card (Var P)) :
    ∃ A : σ → (P → Cl) → P → Cl, IsOper A ∧ RankLe A r ∧ ∀ᶠ i in σ.𝒰, IsLinear 𝕜 (A i) ∧ ∀ B : ℝ≥0,
      ∀ f ∈ span 𝕜.int (t i) ⊔ Sec 𝕜 (region P 0) fun _ => B, (∀ z ∈ region P 0, ‖A i f z‖₊ ≤ B) → ∀ z ∈ region P 0, ‖f z‖₊ ≤ 2 * B := by
  obtain ⟨n, l⟩ := exists_nat_ge r
  obtain ⟨A, p⟩ := Filter.skolem.1 (h.mono fun i h => Dim.exists_detector m k h.1 (n := n * σ.N i) (by
    rw [mul_pow]; grw [← Nat.le_self_pow Fintype.card_ne_zero n]; rify; grw [h.2, l]))
  refine ⟨A, ?_, fun r' l => .of_forall fun _ => ?_, p.mono fun i p => ⟨p.1 𝕜 k, fun B f o u z r =>
    (p.2.2.2 B f o u z r).trans (le_mul_of_one_le_left' one_le_two)⟩⟩
  · refine ⟨⟨𝕜, p.mono fun i p 𝕜 l => p.1 𝕜 fun v => l (k v)⟩, fun R => ⟨0, (R * n * Fintype.card (Var P) : ℕ), ?_⟩⟩
    exact p.mono fun i p _ f o z r => (p.2.1 _ f o R z r).trans_eq (by rw [size_natCast]; ring)
  · filter_upwards [p, h] with i ⟨_, _, ⟨B, c, s⟩, _⟩ h
    exact ⟨B, by grw [c, h.2, l.le], fun f _ => s f⟩

end SteinbergRankThree.Lam

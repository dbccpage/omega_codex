import Gln.GaussianModel.SteinbergRankThree.Lamination.Dimension.Jets.NormDetection
import Gln.GaussianModel.SteinbergRankThree.Lamination.Ordinary.Factors
import Gln.GaussianModel.SteinbergForms.HalfSpace.VertexSections

noncomputable section
namespace SteinbergForms.Lam.Lists
open SteinbergRankThree SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergRankThree.Lam.Dim Filter Finset Function IsUltrametricDist
open Submodule (span)
open scoped NNReal

variable [SteinbergRankThree.Datum] {P Q : Type} [Leaf P] [Leaf Q] {𝕜 : Coef} {x : P} {y : Q} {c : P → Q → Cl} {t : Finset (P → Cl)} {B : ℝ≥0}

inductive Split (𝕜 : Coef) : (P → Q → Cl) → Prop
  | pure {f : P → Cl} {g : Q → Cl} : IsFn 𝕜 f → IsFn 𝕜 g → Split 𝕜 fun x => f x • g
  | add {c c'} : Split 𝕜 c → Split 𝕜 c' → Split 𝕜 (c + c')

omit [Leaf P] [Leaf Q] in
theorem swap_pure (f : P → Cl) (g : Q → Cl) : swap (fun x => f x • g) = fun y => g y • f := funext₂ fun _ _ => mul_comm ..

namespace Split

theorem flip (h : Split 𝕜 c) : Split 𝕜 (swap c) := by
  induction h with
  | pure a b => rw [swap_pure]; exact pure b a
  | add _ _ a b => exact a.add b

theorem isFn (h : Split 𝕜 c) (x) : ∀ᶠ 𝕜' in atTop, IsFn 𝕜' (c x) := by
  filter_upwards [eventually_ge_atTop 𝕜, Coef.eventually_has x] with 𝕜' l k
  induction h with
  | pure a b => exact (isFn_const ((a.mono l).apply_mem k)).mul (b.mono l)
  | add _ _ a b => exact a.add b

theorem comm (h : Split 𝕜 c) (u : (P → Cl) →ₗ[Cl] Cl) (v : (Q → Cl) →ₗ[Cl] Cl) : u (fun x => v (c x)) = v fun y => u (swap c y) := by
  induction h with
  | @pure f g =>
    simp only [swap_pure, map_smul, smul_eq_mul, mul_comm _ (u f), mul_comm _ (v g)]
    exact (u.map_smul _ f).trans ((mul_comm ..).trans (v.map_smul _ g).symm)
  | @add c c' _ _ a b =>
    simp only [show swap (c + c') = swap c + swap c' from rfl, Pi.add_apply, map_add]
    exact (u.map_add ..).trans (congr($a + $b).trans (v.map_add ..).symm)

theorem numer_mem (h : Split 𝕜 c) (m : y ∈ region Q 0) (k : 𝕜.Has y) {Y ρ} (l : ∀ x ∈ Y, ∀ y ∈ region Q 0, ‖c x y‖₊ ≤ ρ x) (s d) :
    (fun x => numer y s d (c x)) ∈ Sec 𝕜 Y ρ := by
  refine ⟨?_, fun x i => (h.isFn x).exists.elim fun _ a => numer_le m ⟨a, l x i⟩ ..⟩
  clear l
  induction h with
  | pure a b => simpa using a.mul (isFn_const (Dim.numer_mem k b s d))
  | add _ _ a b => simpa using a.add b

end Split

theorem le_of_numer {f : P → Cl} (h : IsFn 𝕜 f) (m : x ∈ region P 0) (l : ∀ s d, ‖numer x s d f‖₊ ≤ B) {z} (r : z ∈ region P 0) : ‖f z‖₊ ≤ B := by
  classical
  obtain ⟨s, e⟩ := (eventually_expansion h x).exists
  obtain ⟨F, e⟩ := e.exists
  rw [← mul_one ‖f z‖₊, ← nnnorm_wallProd r s, ← nnnorm_mul, e]
  exact nnnorm_sum_le_of_forall_le fun d _ => by simpa using mul_le_mul' (l s d) (monomial_le m r d)

theorem exists_projection (m : x ∈ region P 0) (k : 𝕜.Has x) (h : ∀ f ∈ t, IsFn 𝕜 f) : ∃ (s : _) (κ : Type) (D : Finset κ) (d : κ → _) (v : κ → P → Cl),
    #D ≤ #t ∧ (∀ w, v w ∈ Sec 𝕜 (region P 0) 1) ∧ ∀ f ∈ span Cl (t : Set (P → Cl)), ∀ z, ∑ w ∈ D, numer x s (d w) f * v w z = f z := by
  classical
  obtain ⟨s, e⟩ := (t.eventually_all.2 fun f m => eventually_expansion (h f m) x).exists
  obtain ⟨F, e⟩ := (t.eventually_all.2 e).exists
  obtain ⟨D, v, p⟩ := exists_pivots (b := fun f : t => f.1) (.pi fun d : F => numer x s d) fun f _ => numer_mem k (h f f.2) ..
  replace e {f} (o : f ∈ span Cl (t : Set (P → Cl))) (z) : f z * wallProd s z = ∑ d ∈ F, numer x s d f * monomialAt x d z := by
    induction o using Submodule.span_induction with
    | mem f m => exact e f m z
    | zero => simp
    | add _ _ _ _ a b => simp [add_mul, a, b, sum_add_distrib]
    | smul _ _ _ a => simp [mul_assoc, a, mul_sum]
  have a (w) : v w ∈ span 𝕜.field (t : Set (P → Cl)) := by simpa using p.mem w
  have b (w) : v w ∈ span Cl (t : Set (P → Cl)) := Submodule.span_subset_span _ _ _ (a w)
  refine ⟨s, F, D, (↑), v, by simpa using p.card_le,
    fun w => ⟨mem_Fn.1 ((Submodule.span_le (p := (Fn 𝕜 P).toSubmodule)).2 (fun f m => mem_Fn.2 (h f m)) (a w)), fun z r => ?_⟩, fun f o z => ?_⟩
  · rw [← mul_one ‖v w z‖₊, ← nnnorm_wallProd r s, ← nnnorm_mul, e (b w)]
    exact nnnorm_sum_le_of_forall_le fun d n => by simpa using mul_le_mul' (show ‖numer x s d (v w)‖₊ ≤ 1 from p.norm_le w ⟨d, n⟩) (monomial_le m r d)
  have := (e (sum_mem fun w (_ : w ∈ univ) => Submodule.smul_mem _ (numer x s w.1 f) (b w)) z).trans <|
    .trans (sum_congr rfl fun d n => congrArg (· * _) (congrFun (p.sum_eq f (by simpa using o)) ⟨d, n⟩)) (e o z).symm
  rw [sum_subset D.subset_univ fun w _ n => by simp [p.eq_zero w n]]; simpa using this

theorem exists_slices (m : x ∈ region P 0) (k : 𝕜.Has x) (m' : y ∈ region Q 0) (h : ∀ f ∈ t, IsFn 𝕜 f) :
    ∃ (s : _) (κ : Type) (D : Finset κ) (d : κ → _) (v : κ → P → Cl), #D ≤ #t ∧ (∀ w, v w ∈ Sec 𝕜 (region P 0) 1) ∧ ∀ B c, Split 𝕜 c →
      (∀ s d, (fun x => numer y s d (c x)) ∈ span 𝕜.int t ⊔ Sec 𝕜 (region P 0) fun _ => B) →
        ∀ z ∈ region P 0, ∀ z' ∈ region Q 0, ‖c z z' - ∑ w ∈ D, numer x s (d w) (swap c z') * v w z‖₊ ≤ B := by
  obtain ⟨s, κ, D, d, v, l, i, e⟩ := exists_projection m k h
  refine ⟨s, κ, D, d, v, l, i, fun B c h b z r z' r' => ?_⟩
  obtain ⟨𝕜', a, u, q⟩ := ((h.isFn z).and ((eventually_ge_atTop 𝕜).and (Coef.eventually_has z))).exists
  refine le_of_eq_of_le (by simp [mul_comm]) (le_of_numer (f := c z - ∑ w ∈ D, v w z • fun y => numer x s (d w) (swap c y))
    (mem_Fn.1 (sub_mem (mem_Fn.2 a) (sum_mem fun w _ => mem_Fn.2 ((isFn_const (((i w).1.mono u).apply_mem q)).mul
      ((h.flip.numer_mem (Y := ∅) (ρ := 0) m k (by simp) ..).1.mono u))))) m' (fun s' d' => ?_) r')
  obtain ⟨f, p, g, q, j⟩ := Submodule.mem_sup.1 (b s' d')
  simp only [map_sub, map_sum, map_smul, ← h.comm, smul_eq_mul, mul_comm (v _ z)]
  rw [← congrFun j z, ← j]
  simp only [map_add, add_mul, sum_add_distrib, e f (Submodule.span_subset_span _ _ _ p), Pi.add_apply, add_sub_add_left_eq_sub]
  rw [sub_eq_add_neg]
  exact (nnnorm_add_le_max ..).trans (max_le (q.2 z r) ((nnnorm_neg _).trans_le
    (nnnorm_sum_le_of_forall_le fun w _ => by simpa using mul_le_mul' (numer_le m q s (d w)) ((i w).2 z r))))

theorem comp_mul_mem {g : P → Cl} (h : g ∈ span 𝕜.int t ⊔ Sec 𝕜 (region P 0) fun _ => B) {u : Q → Cl} (i : u ∈ Sec 𝕜 (region Q 0) 1) {φ : Q → P} (k : IsFn 𝕜 φ)
    (r : Set.MapsTo φ (region Q 0) (region P 0)) {T : Finset (Q → Cl)} (l : ∀ g ∈ t, (fun z => g (φ z) * u z) ∈ T) {C} (b : B ≤ C) :
    (fun z => g (φ z) * u z) ∈ span 𝕜.int T ⊔ Sec 𝕜 (region Q 0) fun _ => C := by
  let Φ : (P → Cl) →ₗ[𝕜.int] Q → Cl := ⟨⟨fun g z => g (φ z) * u z, fun _ _ => funext fun _ => add_mul ..⟩, fun c g => funext fun z => mul_assoc c.1 (g (φ z)) _⟩
  obtain ⟨a, p, c, q, rfl⟩ := Submodule.mem_sup.1 h
  refine Submodule.mem_sup.2 ⟨Φ a, (Φ.map_span_le _ _).2 (fun g m => Submodule.subset_span (l g m)) ⟨a, p, rfl⟩, fun z => c (φ z) * u z, ?_, (Φ.map_add a c).symm⟩
  exact ⟨(q.1.comp k).mul i.1, fun z a => (nnnorm_mul ..).trans_le (mul_le_of_le_of_le_one ((q.2 _ (r a)).trans b) (i.2 z a))⟩

theorem exists_spans {𝔪 : ℕ} {χ : ℝ} (s : Spans 𝔪 χ) : ∃ R C : ℕ, ∀ ε > 0, ∀ᶠ 𝕜 : Coef in atTop, ∃ n₀, ∀ (n k : Fin 2 → ℕ) (μ : ℕ), (∀ e, n₀ ≤ n e) →
    (∀ e, μ ≤ k e) → ∃ T : Finset ((Fin 2 → Hs 𝔪) → Cl), (∀ f ∈ T, IsFn 𝕜 f) ∧ #T ≤ ∏ e, (χ + ε) * (n e + C * k e) ^ 𝔪 ∧ ∀ f ∈ Sec 𝕜 (region _ 0) 1,
      (∀ e, ∀ z ∈ region (Fin 2 → Hs 𝔪) 0, ∀ x ∈ region (Hs 𝔪) R, IsVertex x → ‖f (update z e x)‖₊ ≤ ℓ ^ k e * canon x ^ n e) →
        f ∈ span 𝕜.int T ⊔ Sec 𝕜 (region _ 0) fun _ => (ℓ : ℝ≥0)⁻¹ ^ μ := by
  classical
  obtain ⟨⟨R, C, s⟩, x, m⟩ := And.intro s (exists_vertex (m := 𝔪))
  refine ⟨R + 1, C, fun ε p => (Coef.eventually_has x).mono fun 𝕜 has => (eventually_atTop.1 (s ε p 𝕜)).imp fun n₀ s n k μ big deep => ?_⟩
  choose t i c s using fun e => s _ (big e) (k e)
  obtain ⟨a, κ, D, d, v, l, o, e⟩ := exists_slices m has m fun f m => (i 0 f m).1.1
  replace deep (e) := pow_le_pow_right_of_le_one' (inv_le_one_of_one_le₀ one_lt_ell.le) (deep e)
  refine ⟨image₂ (fun w g z => g (z 1) * v w (z 0)) D (t 1), forall_mem_image₂.2 fun w _ g m => ((i 1 g m).1.1.comp (isFn_apply 1)).mul ((o w).1.comp (isFn_apply 0)),
    ?_, fun f h b => ?_⟩
  · refine le_trans ?_ (prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun e _ => c e)
    rw [Fin.prod_univ_two, ← Nat.cast_mul, Nat.cast_le]; exact (card_image₂_le ..).trans (Nat.mul_le_mul_right _ l)
  have split : Split 𝕜 fun x y => f ![x, y] := by
    refine outer_induction (P := fun _ : Fin 2 => Hs 𝔪) (f := f) h.1 (fun c m f h => ?_) fun _ _ _ _ => .add
    convert Split.pure ((isFn_const m).mul ((h 0).mono bot_le)) ((h 1).mono bot_le) using 3; simp [outer, mul_assoc]
  have pair {x y} (a : x ∈ region (Hs 𝔪) 0) (b : y ∈ region (Hs 𝔪) 0) : ![x, y] ∈ region _ 0 := by simp [a, b]
  replace b (e z) (r : z ∈ region (Fin 2 → Hs 𝔪) 0) (x) (i : x ∈ region _ R) : ‖f (update z e x)‖₊ ≤ ℓ ^ k e * canon x ^ n e := by
    obtain ⟨𝕜', l, p⟩ := ((eventually_ge_atTop 𝕜).and (eventually_all.2 fun e => Coef.eventually_has (z e))).exists
    obtain ⟨y, w, q, u⟩ := exists_isVertex ((h.1.mono l).comp (f := update z e)
      (isFn_pi fun b => by simp only [update_apply]; split_ifs; exacts [isFn_id, isFn_point (p b)])) (n e) x
    simp only [NNReal.rpow_natCast] at u
    exact (div_le_iff₀ (by simp)).1 (u.trans (NNReal.div_le_of_le_mul (b e z r y (mem_region_iff_height.2 ((height_le_spread x y).trans
      ((mul_le_mul' q (mem_region_iff_height.1 i)).trans (pow_succ' ..).ge))) w)))
  replace e := e _ _ split fun _ _ => s 0 ⟨split.numer_mem m has (fun x i y r => le_of_eq_of_le (by congr 2; ext1 e; fin_cases e <;> rfl) (b 0 _ (pair r r) x i)) ..,
    split.numer_mem m has (fun x i y r => h.2 _ (pair i r)) ..⟩
  have u (w) := split.flip.numer_mem (Y := region _ 0) (ρ := 1) m has (fun x i y r => h.2 _ (pair r i)) a (d w)
  rw [← add_sub_cancel (∑ w ∈ D, fun z : Fin 2 → Hs 𝔪 => numer x a (d w) (fun x => f ![x, z 1]) * v w (z 0)) f]
  have o' (w) : (fun z : Fin 2 → Hs 𝔪 => v w (z 0)) ∈ Sec 𝕜 (region _ 0) 1 := ⟨(o w).1.comp (isFn_apply 0), fun z r => (o w).2 _ (mem_region_pi.1 r 0)⟩
  refine add_mem (sum_mem fun w j => ?_) (Submodule.mem_sup_right ?_)
  · exact comp_mul_mem (s 1 ⟨split.flip.numer_mem m has (fun x i y r => le_of_eq_of_le (congrArg (‖f ·‖₊) (by ext1 e; fin_cases e <;> rfl)) (b 1 _ (pair r r) x i)) .., u w⟩)
      (o' w) (isFn_apply 1) (fun z r => mem_region_pi.1 r 1) (fun g m => mem_image₂_of_mem j m) (deep 1)
  rw [sum_fn]
  refine ⟨h.1.sub (.sum fun w _ => ((u w).1.comp (isFn_apply 1)).mul (o' w).1), fun z r => ?_⟩
  have := (e _ (mem_region_pi.1 r 0) _ (mem_region_pi.1 r 1)).trans (deep 0)
  rwa [show ![z 0, z 1] = z from FinVec.etaExpand_eq z] at this

end SteinbergForms.Lam.Lists

import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.ProductOfSurfaces.Existence.Heights

namespace RankTwoForms.Hybrid
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology

section
variable {Ω : Lin} [Tensor Ω] [Complete Ω] (V : Variety Ω (Fin 2)) {a : Fin 2 → ℝ} {X : Sys Ω} {δ ε : ℝ}

omit [Complete Ω] in
theorem exists_pads (p : ∀ i, 0 < a i) : ∃ l : Filter ((Fin 2 → Sys Ω) × ℝ), l.NeBot ∧ (∀ ε > 0, ∀ᶠ q in l, Lasts V q.1 a ε ε ∧ 0 < q.2) ∧
    ∀ {X Λ}, X.Over V.const V.field → 0 ≤ Λ → Tendsto (fun q => ((∏ i, q.1 i) * X).hull V.const (Λ * q.2) / q.2) l (𝓝 (V.hull X a Λ)) := by
  choose! W κ h using fun (q : Finset (Sys Ω × ℝ) × ℝ) (e : 0 < q.2) => V.exists_pad q.1 p e
  let l := (atTop : Filter (Finset (Sys Ω × ℝ))) ×ˢ 𝓝[>] (0 : ℝ)
  have small {ε} (e : 0 < ε) : ∀ᶠ q in l, q.2 ∈ Set.Ioo 0 ε := tendsto_snd.eventually (Ioo_mem_nhdsGT e)
  refine ⟨l.map fun q => (W q, κ q), inferInstance, fun ε e => ?_, fun {X Λ} x L => tendsto_map' (Metric.tendsto_nhds.2 fun ε e => ?_)⟩
  · obtain ⟨δ, d, b⟩ := exists_lasts (fun i => (p i).le) e
    exact eventually_map.2 ((small d).mono fun q s => ⟨by simpa using b (V := V) 1 one_pos (W q) (by simpa using (h q s.1).1.mono s.2.le s.2.le), (h q s.1).2.1⟩)
  · filter_upwards [small e, tendsto_fst.eventually (eventually_finset_mem_atTop (X, Λ))] with q s m using ((h q s.1).2.2 _ m x L).trans_lt s.2

theorem exists_absorbs (x : X.Over V.const V.field) (p : ∀ i, 0 < a i) (d : 0 < δ) (e : 0 < ε) :
    ∃ W, ∃ t > 0, Lasts V W (fun _ => t) ε ε ∧ V.hull (X * ∏ i, W i) a ((1 + δ) * t ^ 2 / δ) < (1 + δ) * t ^ 2 := by
  obtain ⟨B, b⟩ := V.family.exists_box (a := 1) fun _ => zero_le_one
  obtain ⟨T, κ, t, -, f⟩ := Varieties.exists_fits (fun _ : Unit => V.modest x) b p
  obtain ⟨m, m0, h⟩ := ((eventually_gt_atTop 0).and ((f ()).hullAt_le t b (.of_forall fun _ => x) (ε := δ / (1 + δ)) (by positivity))).exists
  obtain ⟨η, z, l⟩ := exists_lasts (a := fun _ => m) (by simp) e
  replace b := Varieties.Stable.box_pow b m
  have lt : (1 + δ / (1 + δ)) * m ^ 2 < (1 + δ) * m ^ 2 := by gcongr; exact div_lt_self d (by simpa)
  obtain ⟨i, ⟨W, w, eq⟩, h⟩ := ((b η z).and ((Slopes.tendsto_hullAt V (.mul (.of_forall fun _ => x) b.even.over) p (by positivity)).eventually_lt_const (h.trans_lt lt))).exists
  exact ⟨W, m, by positivity, by simpa using l (V := V) 1 one_pos W (by simpa using! w), by rwa [eq, mul_comm _ ((m : ℝ) ^ 2), ← div_div_eq_mul_div, mul_comm ((m : ℝ) ^ 2)]⟩

end

namespace Multi
variable (A : Multi) {n : ℕ}

structure IsProduct (V : Variety (MultiSurfaceFunctions n A.k) (Fin n × Fin 2)) : Prop extends A.AreHeights V.height where
  le_hull {X : Fin n → Sys (Fun A.k)} {a} {Λ : Fin n → ℝ} : (∀ j, (X j).Over (A.S j).V.const (A.S j).V.field) → (∀ i, 0 < a i) → (∀ j, 0 ≤ Λ j) →
    ∏ j : Fin n, (A.S j).V.hull (X j) (fun i => a (j, i)) (Λ j) ≤ V.hull (MultiSurfaceFunctions.prod X) a (∏ j, Λ j)

structure AreHulls (a : Fin n × Fin 2 → ℝ) (l : Filter (Fin n → (Fin 2 → Sys (Fun A.k)) × ℝ)) (H : Sys (MultiSurfaceFunctions n A.k) → ℝ → ℝ) : Prop where
  box {ε} : 0 < ε → ∀ᶠ q in l, ∀ j : Fin n, Lasts (A.S j).V (q j).1 (fun i => a (j, i)) ε ε ∧ 0 < (q j).2
  part {j : Fin n} {X Λ} : X.Over (A.S j).V.const (A.S j).V.field → 0 ≤ Λ →
    Tendsto (fun q => ((∏ i, (q j).1 i) * X).hull (A.S j).V.const (Λ * (q j).2) / (q j).2) l (𝓝 ((A.S j).V.hull X (fun i => a (j, i)) Λ))
  lim {X Λ} : X.Over (MultiSurfaceFunctions.const n A.k).range (A.field n) → 0 ≤ Λ →
    Tendsto (fun q => (MultiSurfaceFunctions.prod (fun j => ∏ i, (q j).1 i) * X).hull (MultiSurfaceFunctions.const n A.k).range (Λ * ∏ j, (q j).2) / ∏ j, (q j).2) l (𝓝 (H X Λ))

theorem exists_hulls {a : Fin n × Fin 2 → ℝ} (p : ∀ i, 0 < a i) : ∃ l H, l.NeBot ∧ A.AreHulls a l H := by
  choose l _ box part using fun j : Fin n => exists_pads (A.S j).V fun i => p (j, i)
  obtain ⟨𝒰, le⟩ := Ultrafilter.exists_le (Filter.pi l)
  have t j := (tendsto_eval_pi l j).mono_left le
  replace box {ε} e := eventually_all.2 fun j => (t j).eventually (box j ε e)
  refine ⟨𝒰, fun X Λ => limUnder 𝒰.toFilter fun q => (MultiSurfaceFunctions.prod (fun j => ∏ i, (q j).1 i) * X).hull (MultiSurfaceFunctions.const n A.k).range (Λ * ∏ j, (q j).2) / ∏ j, (q j).2,
    inferInstance, box, fun x L => (part _ x L).comp (t _), fun {X Λ} x L => tendsto_nhds_limUnder ?_⟩
  refine ((isCompact_Icc (a := 0) (b := Λ)).ultrafilter_le_nhds (𝒰.map _) <| le_principal_iff.2 <| (box one_pos).mono fun q b => ?_).imp fun _ => And.right
  have z := Finset.prod_pos (s := .univ) fun j _ => (b j).2
  exact ⟨div_nonneg (Sys.hull_nonneg (mul_nonneg L z.le)) z.le, (div_le_iff₀ z).2 (((over_prod fun j => (b j).1.isOver).mul x).hull_le (mul_nonneg L z.le))⟩

namespace AreHulls
variable {A} {a : Fin n × Fin 2 → ℝ} {l : Filter (Fin n → (Fin 2 → Sys (Fun A.k)) × ℝ)} [l.NeBot] {H : Sys (MultiSurfaceFunctions n A.k) → ℝ → ℝ} (h : A.AreHulls a l H)
  {X : Fin n → Sys (Fun A.k)} {Y Z : Sys (MultiSurfaceFunctions n A.k)} {c : Fin n → ℝ} {Λ L δ : ℝ}
include h

theorem lower (x : ∀ j, (X j).Over (A.S j).V.const (A.S j).V.field) (p : ∀ j, 0 ≤ c j) :
    ∏ j : Fin n, (A.S j).V.hull (X j) (fun i => a (j, i)) (c j) ≤ H (MultiSurfaceFunctions.prod X) (∏ j, c j) := by
  refine le_of_tendsto_of_tendsto (tendsto_finsetProd _ fun j _ => h.part (x j) (p j)) (h.lim (over_prod x) (Finset.prod_nonneg fun j _ => p j)) ((h.box one_pos).mono fun q b => ?_)
  dsimp only
  rw [Finset.prod_div_distrib, MultiSurfaceFunctions.prod_mul, ← Finset.prod_mul_distrib]
  exact div_le_div_of_nonneg_right (prod_hull_le' (fun j => (b j).1.isOver.mul (x j)) fun j => mul_nonneg (p j) (b j).2.le) (Finset.prod_nonneg fun j _ => (b j).2.le)

theorem upper (x : ∀ j, (X j).Over (A.S j).V.const (A.S j).V.field) (z : 0 ≤ Λ) (p : ∀ j, 0 < c j) (d : 0 < δ)
    (lt : ∀ j : Fin n, (A.S j).V.hull (X j) (fun i => a (j, i)) (c j / δ) < c j) : H (MultiSurfaceFunctions.prod X) (Λ * ∏ j, c j) ≤ (1 + n * δ * Λ) * ∏ j, c j := by
  refine le_of_tendsto (h.lim (over_prod x) (mul_nonneg z (Finset.prod_nonneg fun j _ => (p j).le))) ?_
  filter_upwards [h.box one_pos, eventually_all.2 fun j => (h.part (x j) (div_pos (p j) d).le).eventually_le_const (lt j)] with q b le
  rw [div_le_iff₀ (Finset.prod_pos fun j _ => (b j).2), MultiSurfaceFunctions.prod_mul, mul_assoc, mul_assoc (_ + _), ← Finset.prod_mul_distrib]
  exact hull_prod_le (fun j => (b j).1.isOver.mul (x j)) z (fun j => mul_pos (p j) (b j).2) d fun j => by rw [mul_div_right_comm]; exact (div_le_iff₀ (b j).2).1 (le j)

theorem covers (y : Y.Over (MultiSurfaceFunctions.const n A.k).range (A.field n)) (z : Z.Over (MultiSurfaceFunctions.const n A.k).range (A.field n)) (c : Sys.Covers (MultiSurfaceFunctions.const n A.k).range δ Z Y)
    {t : ℝ} (p : t ∈ Set.Icc 0 1) (l0 : 0 ≤ Λ) (le : t * Λ ≤ L) : t * H Y Λ ≤ H Z L + δ * L := by
  have t0 := p.1
  have L0 := (mul_nonneg t0 l0).trans le
  refine le_of_tendsto_of_tendsto ((h.lim y l0).const_mul t) ((h.lim z L0).add_const _) ((h.box one_pos).mono fun q b => ?_)
  have k := Finset.prod_pos (s := .univ) fun j _ => (b j).2
  dsimp only
  grw [← mul_div_assoc, Sys.mul_hull_le (by positivity) t0 p.2, ← mul_assoc, le, mul_comm _ Y, c _ (over_prod fun j => (b j).1.isOver).top _ (by positivity)]
  exact le_of_eq (by rw [mul_comm Z]; field_simp)

theorem one (p : ∀ i, 0 < a i) (z : 0 ≤ Λ) : H 1 Λ = min (∏ i, a i) Λ := by
  have q j := Finset.prod_pos (s := .univ) fun i _ => p (j, i)
  have v := Finset.prod_pos (s := .univ) fun j _ => q j
  have e : MultiSurfaceFunctions.prod (fun _ : Fin n => (1 : Sys (Fun A.k))) = 1 := by simp [MultiSurfaceFunctions.prod]
  have mono {t Λ L} := h.covers (δ := 0) (t := t) (Λ := Λ) (L := L) .one .one fun _ _ _ _ => by simp
  have lo := h.lower (fun _ => .one) fun j => (q j).le
  rw [Finset.prod_congr rfl fun (j : Fin n) _ => ((A.S j).V.hull_one (fun i => p (j, i)) (q j).le).trans (min_self _), e] at lo
  rw [Fintype.prod_prod_type]
  set w := ∏ j, ∏ i, a (j, i)
  refine le_antisymm (le_min (le_of_forall_gt_imp_ge_of_dense fun r lt => ?_) (le_of_tendsto (h.lim .one z) ((h.box one_pos).mono fun q b => ?_))) ?_
  · obtain ⟨δ, d, s⟩ := Slopes.exists_small (Slopes.small (ε := r) (fun δ => (1 + n * δ * (Λ / w)) * ((1 + δ) ^ n * w)) (by simpa))
    have hi := h.upper (c := fun j => (1 + δ) * ∏ i, a (j, i)) (fun _ => .one) (div_nonneg z v.le) (fun j => by have := q j; positivity) d fun j => by
      have := q j
      rw [Variety.hull_one _ (fun i => p (j, i)) (by positivity)]
      exact min_lt_of_left_lt (lt_mul_left this (by simpa))
    rw [Finset.prod_mul_distrib, Fin.prod_const, e] at hi
    linarith [mono (t := 1) (L := Λ / w * ((1 + δ) ^ n * w)) (by simp) z (by grw [← d]; simp [v.ne'])]
  · have k := Finset.prod_pos (s := .univ) fun j _ => (b j).2
    exact (div_le_iff₀ k).2 (((over_prod fun j => (b j).1.isOver).mul .one).hull_le (mul_nonneg z k.le))
  · have := mono (t := min w Λ / w) (L := Λ) ⟨by positivity, (div_le_one v).2 (min_le_left ..)⟩ v.le (by simp [v.ne'])
    grw [← lo] at this
    simpa [v.ne'] using this

theorem absorbs (y : Y.Over (MultiSurfaceFunctions.const n A.k).range (A.field n)) (p : ∀ i, 0 < a i) (L : 0 ≤ Λ) {ε : ℝ} (e : 0 < ε) :
    ∃ (W : Fin n → _) (t : Fin n → ℝ), (∀ j, 0 < t j) ∧ (∀ j : Fin n, Lasts (A.S j).V (W j) (fun _ => t j) ε ε) ∧
      H (Y * MultiSurfaceFunctions.prod fun j => ∏ i, W j i) (Λ * ∏ j, t j ^ 2) ≤ (1 + ε) * ∏ j, t j ^ 2 := by
  obtain ⟨δ, d, s⟩ := Slopes.exists_small (Slopes.small (ε := 1 + ε) (fun δ => (1 + n * δ * Λ + δ * Λ) * (1 + δ) ^ n) (by simpa))
  obtain ⟨Z, z, c⟩ := A.id.exists_covers y d
  rw [show A.id.sys (MultiSurfaceFunctions.prod Z) = MultiSurfaceFunctions.prod Z by obtain ⟨N, C, e⟩ := (MultiSurfaceFunctions.prod Z).exists_rep; rw [← e]; simp] at c
  choose W t t0 b lt using fun j : Fin n => exists_absorbs (A.S j).V (z j) (fun i => p (j, i)) d e
  have w := over_prod fun j => (b j).isOver
  have hi := h.upper (fun j => (z j).mul (b j).isOver) L (fun j => by have := t0 j; positivity) d lt
  rw [Finset.prod_mul_distrib, Fin.prod_const, ← MultiSurfaceFunctions.prod_mul] at hi
  have le := h.covers (δ := δ) (t := 1) (Λ := Λ * ∏ j, t j ^ 2) (L := Λ * ((1 + δ) ^ n * ∏ j, t j ^ 2)) (y.mul w) ((over_prod z).mul w)
    (fun M m => by simpa only [mul_assoc] using c _ (w.top.mul m)) (by simp) (by positivity) (by grw [← d]; simp)
  exact ⟨W, t, t0, b, by linear_combination le + hi + (∏ j, t j ^ 2) * s⟩

end AreHulls

theorem exists_product (n : ℕ) : ∃ V, A.IsProduct (n := n) V := by
  obtain ⟨g, G⟩ := A.exists_heights n
  choose! l H ne h using fun a => A.exists_hulls (n := n) (a := a)
  refine ⟨⟨_, _, le_sup_left, (MultiSurfaceFunctions.const n A.k).rich_range.packings, A.swaps n, g, fun X a => H a X, fun {a _} p => have := ne a p; (h a p).one p,
    fun {a ε} s p e => ?_, fun {X a Λ ε} x p L e => ?_⟩, G, fun {_ a _} x p => have := ne a p; (h a p).lower x⟩ <;> have := ne a p
  · obtain ⟨q, b, near⟩ := (((h a p).box e).and ((eventually_all_finset s).2 fun q _ => eventually_imp_distrib_left.2 fun x => eventually_imp_distrib_left.2 fun L =>
      ((h a p).lim (X := q.1) (Λ := q.2) x L).eventually (Metric.closedBall_mem_nhds _ e))).exists
    exact ⟨_, _, G.isBox fun j => (b j).1, Finset.prod_pos (s := .univ) fun j _ => (b j).2, MultiSurfaceFunctions.prod_prod (fun j => (q j).1) ▸ near⟩
  · obtain ⟨W, t, t0, b, le⟩ := (h a p).absorbs x p L e
    exact ⟨_, _, fun i => t0 i.1, G.isBox b, by simpa only [MultiSurfaceFunctions.prod_prod, Fintype.prod_prod_type (f := fun i : _ × Fin 2 => t i.1), Fin.prod_const] using le⟩

end Multi
end RankTwoForms.Hybrid

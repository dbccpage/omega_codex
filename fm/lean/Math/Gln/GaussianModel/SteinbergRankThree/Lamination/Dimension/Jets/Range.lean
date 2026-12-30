import Gln.GaussianModel.SteinbergRankThree.Lamination.Dimension.Jets.DualBasis
import Gln.GaussianModel.SteinbergRankThree.Lamination.Dimension.Jets.FiniteTests

noncomputable section

namespace SteinbergRankThree.Lam

open GaussianFoundations Maass RankTwoForms Half Filter Topology Matrix MeasureTheory MulOpposite Function

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P H : Type} [Leaf P] {𝕜 : Coef} {A : σ → (P → Cl) → P → Cl} {r : ℝ}

namespace Dim

variable (J : Jets K P)

theorem exists_fixed (a : IsOper A) {g : ∀ i, J.Idx i → P → Cl}
    (h : ∀ R, ∃ t, ∀ᶠ i in σ.𝒰, ∀ v, (g i v ∈ Sec 𝕜 (region P R) fun _ => size t i) ∧ A i (g i v) = g i v) :
    ∃ s : J.Fun, J.app A s = s ∧ ∀ z, s z = ordOp K J.chart (jetMat J g z) := by
  have o := ordinary_jetMat J fun R => (h R).imp fun _ h => h.mono fun _ h v => (h v).1
  have k (R) : ∃ t, J.In (fun i => {f | (f ∈ Sec 𝕜 (region P R) fun _ => size t i) ∧ A i f = f}) fun z => ordOp K J.chart (jetMat J g z) :=
    (h R).imp fun t h => .of_ordinary o (h.mono fun i h v => ⟨_, h v, funext (jet_eq J (h v).1.1 i)⟩)
  refine ⟨.mk _ fun R => (k R).imp fun t h => (h.mono (.of_forall fun _ _ h => h.1)).bdd,
    DFunLike.coe_injective (Jets.Takes.app_eq ⟨𝕜, fun R => (k R).imp fun t h => ?_⟩ a), fun _ => rfl⟩
  convert (h.lies (κ := Fin 2)).mono (.of_forall ?_) using 1
  · ext1 n; fin_cases n <;> rfl
  · rintro i _ ⟨f, m, rfl⟩; exact ⟨f, m.1, funext fun n => by fin_cases n <;> simp [m.2]⟩

variable {S : Finset P} (D : ∀ i, Finset (S × J.Idx i))

def read : J.Fun →ₗ[(Bop K)ᵐᵒᵖ] S → Bop K := .pi fun y => ordOp K J.chart (mask J D y) • J.jetAt y

theorem read_apply (s y) : read J D s y = ordOp K J.chart (mask J D y) * s y := rfl

theorem app_eq_zero (a : IsOper A) {e : ∀ i, S × J.Idx i → P → Cl} {z : P} (o : ∀ y, Ordinary (jetMat J (fun i v => e i (y, v)) z))
    (h : ∀ᶠ i in σ.𝒰, (∀ w ∉ D i, e i w = 0) ∧ ∀ f, IsFn ⊥ f → jet J i z (∑ w, jets J S i (A i f) w • e i w) = jet J i z (A i f))
    {s : J.Fun} (n : read J D (J.app A s) = 0) : J.app A s z = 0 := by
  obtain ⟨t, b⟩ := s.exists_bdd 1
  obtain ⟨𝕜, l, -⟩ := a.eventually.exists
  refine ((IsTest.jet J z).eq (.sum (F := .univ) fun (y : S) _ => ((IsTest.jet J y).mul (ordinary_mask J D y)).mul (o y))
    ((b.lies_app fun _ : Unit => a).apply ()) ?_).trans (by simp [← read_apply, n])
  filter_upwards [h, l]
  rintro i h l _ ⟨_, ⟨f, m, rfl⟩, rfl⟩
  simp only [jet_eq J (l.isFn (m.1.mono bot_le)), jetMat_mulVec]
  rw [← h.2 f m.1, ← map_sum, Fintype.sum_prod_type]
  congr 1
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun v _ => ?_
  by_cases d : (y, v) ∈ D i <;> simp [mask, mulVec_diagonal, jets_apply, d, h.1]

end Dim

namespace Cuts

open Dim

variable [TopologicalSpace H] [MeasureSpace H] (L : Cuts K P H) {Z : Set H} {κ : Type*} [Fintype κ]

private theorem map_read_le {S : Finset P} (D : ∀ i, Finset (S × L.Idx i)) :
    (LinearMap.range (L.only Z * L.app A)).map (Dim.read L.toJets D) ≤ maskedSupportedOperators L Z D := by
  rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
  exact (mem_maskedSupportedOperators L).2 fun y => ⟨L.app A s y, by simp [read_apply, L.only_apply, (L.off_cut Z _).left_comm, mul_assoc]⟩

theorem dim_range (m : MeasurableSet Z) (h : IsProjection A r) :
    dim (LinearMap.range (L.only Z * L.app A)) = .ofReal (L.unit * volume.real (Z ∩ L.window) * r) := by
  classical
  obtain ⟨𝕜, S, D, e, t, b, p⟩ := exists_dual L.toJets h
  obtain ⟨d, k, u⟩ := dim_maskedSupportedOperators L m D
  have o (y) := ordinary_jetMat L.toJets fun R => (b R).imp fun _ h => h.mono fun _ h v => (h (y, v)).1
  rw [tendsto_nhds_unique (t.const_mul _) u, ← k, ← dim_map_eq (f := Dim.read L.toJets D)]
  · refine congrArg dim ((map_read_le L D).antisymm fun x m => ?_)
    choose c k using (mem_maskedSupportedOperators L).1 m
    choose s fix j using fun y => exists_fixed L.toJets h.isOper fun R => (b R).imp fun _ h => h.mono fun _ h v => h (y, v)
    have j (x y : S) : ordOp K L.chart (mask L.toJets D x) * s y x = if x = y then ordOp K L.chart (mask L.toJets D x) else 0 := by
      rw [j, ← ordOp_mul _ (ordinary_mask ..) (o y x), ordOp_congr _ (b := fun i => if x = y then mask L.toJets D x i else 0)]
      · split_ifs <;> simp
      filter_upwards [p] with i p
      ext u v
      rw [mask, diagonal_mul]
      by_cases d : (x, u) ∈ D i
      · rw [jetMat, of_apply, ← jets_apply _ S i _ (x, u), p.2.1 _ _ d]
        obtain rfl | q := eq_or_ne x y
        · simp [diagonal_apply, d]
        · simp [q]
      · split_ifs <;> simp [diagonal_apply, d]
    refine ⟨_, ⟨∑ y, op (c y) • s y, rfl⟩, funext fun y => ?_⟩
    rw [read_apply, Module.End.mul_apply, L.only_apply, (L.off_cut Z _).left_comm, ← k, mul_assoc]; congr 1
    simp [fix, Finset.mul_sum, ← mul_assoc, j]
  · rintro _ ⟨s, rfl⟩ n
    rw [Module.End.mul_apply, L.only_app Z h.isOper] at n ⊢
    exact Jets.Fun.ext fun z => app_eq_zero _ D h.isOper (o · z) (p.mono fun i p => ⟨p.1, fun f a => by rw [p.2.2 f a]⟩) n

theorem rdim_range_of_isProjection (m : MeasurableSet Z) (h : IsProjection A r) :
    realModuleDim₂ (LinearMap.range (L.only Z * L.app A)) = L.unit * volume.real (Z ∩ L.window) * r := by
  rw [realModuleDim₂, L.dim_range m h, ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg L.unit_pos.le measureReal_nonneg) h.nonneg)]

theorem dim_range_le (m : MeasurableSet Z) (a : IsOper A) (h : RankLe A r) :
    dim (LinearMap.range (L.only Z * L.app A)) ≤ .ofReal (L.unit * volume.real (Z ∩ L.window) * r) := by
  classical
  refine ge_of_tendsto (x := 𝓝[>] r) (ENNReal.tendsto_ofReal ((tendsto_id.mono_left nhdsWithin_le_nhds).const_mul _))
    (eventually_nhdsWithin_of_forall fun r' l => ?_)
  rw [dim_eq_iSup_map L.jetAt fun _ _ h => Jets.Fun.ext h]
  refine iSup_le fun S => ?_
  obtain ⟨𝕜, h, k, l, -⟩ := ((h r' l).and ((S.eventually_all.2 fun z _ => Coef.eventually_has z).and a.eventually)).exists
  have : ∀ᶠ i in σ.𝒰, ∃ x : Finset _ × (_ → P → Cl), x.1.card ≤ r' * σ.N i ^ Fintype.card (Var P) ∧
      (∀ w u, jets L.toJets S i (x.2 w) u ∈ 𝕜.int) ∧ (∀ w ∉ x.1, x.2 w = 0) ∧
        ∀ f, IsFn ⊥ f → jets L.toJets S i (∑ w, jets L.toJets S i (A i f) w • x.2 w) = jets L.toJets S i (A i f) := by
    filter_upwards [h, l] with i ⟨B, c, h⟩ l
    obtain ⟨t, s, e, ind⟩ := exists_linearIndependent Cl (A i '' {f | IsFn 𝕜 f})
    obtain ⟨fin, le⟩ := exists_finite_card_le_of_finite_of_linearIndependent_of_span B.finite_toSet ind (s.trans (Set.image_subset_iff.2 h))
    have := fin.fintype
    have fn (f : t) : IsFn 𝕜 f.1 := by obtain ⟨g, a, e⟩ := s f.2; exact e ▸ l.isFn a
    obtain ⟨D, v, p⟩ := exists_pivots (jets L.toJets S i) fun f w => jet_mem L.toJets (fn f) (k _ w.1.2) i w.2
    refine ⟨(D, v), (Nat.cast_le.2 (p.card_le.trans (by simpa using le))).trans c, fun w u => ⟨jet_mem _ ?_ (k _ u.1.2) i _, p.norm_le w u⟩, p.eq_zero,
      fun f a => p.sum_eq _ ?_⟩
    · exact mem_Fn.1 ((Submodule.span_le (p := (Fn 𝕜 P).toSubmodule)).2 (Set.range_subset_iff.2 fun f => mem_Fn.2 (fn f)) (p.mem w))
    · rw [Subtype.range_coe, e]; exact Submodule.subset_span ⟨f, a.mono bot_le, rfl⟩
  obtain ⟨x, p⟩ := Filter.skolem.1 this
  refine ((dim_map_le_dim_map ?_).trans (dim_mono (map_read_le L _))).trans (dim_maskedSupportedOperators_le L m (p.mono fun _ h => h.1))
  rintro _ ⟨s, rfl⟩ n
  rw [Module.End.mul_apply, L.only_app Z a] at n ⊢
  exact funext fun z => app_eq_zero _ _ a (z := z) (e := fun i => (x i).2)
    (fun y => .of_le (r := 1) 𝕜 (p.mono fun i p u v => by rw [one_pow]; exact p.2.1 (y, v) (z, u)))
    (p.mono fun i p => ⟨p.2.2.1, fun f a => funext fun u => congrFun (p.2.2.2 f a) (z, u)⟩) n

theorem dim_iSup_only {Z : κ → Set H} (m : ∀ k, MeasurableSet (Z k)) (d : Pairwise (Disjoint on Z)) (B : κ → L.Sub) :
    dim (⨆ k, (B k).map (L.only (Z k))) = ∑ k, dim ((B k).map (L.only (Z k))) := by
  refine dim_iSup_of_indep fun k => Disjoint.mono_right (c := LinearMap.ker (L.only (Z k))) (iSup₂_le fun n p => ?_) (Submodule.disjoint_def.2 ?_)
  · rintro _ ⟨s, -, rfl⟩; simp [L.only_only (m k) (m n), (d p.symm).inter_eq]
  · rintro _ ⟨s, -, rfl⟩; simp [L.only_only (m k) (m k)]

theorem dim_iSup_range {Z : κ → Set H} (m : ∀ k, MeasurableSet (Z k)) (d : Pairwise (Disjoint on Z)) {A : κ → σ → (P → Cl) → P → Cl} {r : κ → ℝ}
    (h : ∀ k, IsProjection (A k) (r k)) :
    dim (⨆ k, LinearMap.range (L.only (Z k) * L.app (A k))) = .ofReal (∑ k, L.unit * volume.real (Z k ∩ L.window) * r k) := by
  rw [ENNReal.ofReal_sum_of_nonneg fun k _ => mul_nonneg (mul_nonneg L.unit_pos.le measureReal_nonneg) (h k).nonneg]
  simp only [← L.dim_range (m _) (h _), Module.End.mul_eq_comp, LinearMap.range_comp, L.dim_iSup_only m d]

end Cuts

end SteinbergRankThree.Lam

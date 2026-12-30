import Gln.GaussianModel.SteinbergForms.Lifting.AbsoluteField.LatticeSubmodules

noncomputable section

namespace SteinbergForms.Lifting.Field
open Filter Topology Finset CategoryTheory Limits RamanujanBound Degrees Nets IntegralOperators
open GaussianFoundations (Lin Tensor rk exc)
open RankTwoForms (ValuedField)

variable {ι κ I : Type} [Fintype κ] [DecidableEq κ] {n W : ℕ} {A : Nets κ n} {S : ι → A.Parts} {ν : Sides ι κ} {F : Functional S ν W} {l : Filter I} {x y z : ℝ}
  {Λ Λ' : Type*} {L : Filter Λ} {L' : Filter Λ'}

instance instNeBotProdCurry_gaussianModel_2 [L.NeBot] [L'.NeBot] : (L.curry L').NeBot := (frequently_true_iff_neBot _).1 ((frequently_curry_iff _).2 (.of_forall fun _ => .of_forall fun _ => trivial))

theorem tendsto_iff_of_near {f g b : Λ → ℝ} (h : ∀ i, |f i - g i| ≤ b i) (t : Tendsto b L (𝓝 0)) : Tendsto f L (𝓝 x) ↔ Tendsto g L (𝓝 x) :=
  tendsto_iff_of_dist (squeeze_zero (by simp) h t)

theorem tendsto_sum_zero {α : Type*} {s : Finset α} {f : Λ → α → ℝ} (h : ∀ a, Tendsto (f · a) L (𝓝 0)) : Tendsto (fun i => ∑ a ∈ s, f i a) L (𝓝 0) :=
  sum_const_zero (s := s) (M := ℝ) ▸ tendsto_finsetSum s fun a _ => h a

theorem tendsto_curry_of_near [L'.NeBot] {f : Λ × Λ' → ℝ} {g b : Λ → ℝ} (h : ∀ i, ∀ ε > 0, ∀ᶠ j in L', |f (i, j) - g i| ≤ b i + ε) (t : Tendsto b L (𝓝 0)) :
    Tendsto f (L.curry L') (𝓝 x) ↔ Tendsto g L (𝓝 x) := by
  refine (tendsto_iff_of_dist (f₂ := (g ·.1)) (Metric.tendsto_nhds.2 fun ε p => ?_)).trans (by simp [tendsto_iff_eventually, eventually_curry_iff])
  exact (t.eventually_lt_const (half_pos p)).mono fun i a => (h i _ (half_pos p)).mono fun j b => by simp [Real.dist_eq]; linarith

theorem tendsto_curry_iff [L'.NeBot] {f : Λ × Λ' → ℝ} {g : Λ → ℝ} (h : ∀ i, Tendsto (fun j => f (i, j)) L' (𝓝 (g i))) :
    Tendsto f (L.curry L') (𝓝 x) ↔ Tendsto g L (𝓝 x) :=
  tendsto_curry_of_near (b := 0) (fun i ε p => (Metric.tendsto_nhds.1 (h i) ε p).mono fun _ h => by simpa using! h.le) tendsto_const_nhds

section
variable {D : Λ → LenCat ℚ} {M N P : ∀ i, A.Mod (D i)}

variable (F L N) in
structure Tends (x : ℝ) : Prop where
  tors (i : Λ) : Tors S (N i)
  defect (V : ℕ) : Tendsto (fun i => A.defect V (N i)) L (𝓝 0)
  number : Tendsto (fun i => F (N i).ranks) L (𝓝 x)

theorem tends_congr (u : ∀ i, M i ⟶ N i) (h : ∀ a, Tendsto (fun i => isoError ((u i).app a)) L (𝓝 0)) (s : ∀ i, Tors S (M i)) (t : ∀ i, Tors S (N i)) :
    Tends F L M x ↔ Tends F L N x := by
  have d V : Tendsto (fun i => A.defect V (M i)) L (𝓝 0) ↔ Tendsto (fun i => A.defect V (N i)) L (𝓝 0) :=
    tendsto_iff_of_near (b := fun i => ∑ a ∈ window κ V, ∑ k, ∑ I : Finset (Fin n), isoError ((u i).app (a + Pi.single k #I))) (fun i => by
      simp only [defect, ← sum_sub_distrib]; grw [abs_sum_le_sum_abs, abs_sum_le_sum_abs]
      gcongr with a _ k; exact Mod.abs_homology_sub_le (by simpa using! A.grid.isChain a 0 k) _)
      (by iterate 3 apply tendsto_sum_zero; intro
          apply h)
  obtain ⟨V, k⟩ := Functional.nearIso.{0} ι κ n W
  have e (d : Tendsto (fun i => A.defect V (N i)) L (𝓝 0)) := tendsto_iff_of_near (x := x) (L := L) (fun i => k F (u i) (s i) (t i))
    (by simpa using (d.add (tendsto_finsetSum (window κ V) fun a _ => h a)).const_mul (V : ℝ))
  exact ⟨fun h => ⟨t, fun V => (d V).1 (h.2 V), (e ((d V).1 (h.2 V))).1 h.3⟩, fun h => ⟨s, fun V => (d V).2 (h.2 V), (e (h.2 V)).2 h.3⟩⟩

theorem Tends.ext (h : ∀ i, (M i).Ext (N i) (P i)) (t : ∀ i, Tors S (N i)) :
    (Tends F L M x → Tends F L P y → Tends F L N (x + y)) ∧ (Tends F L N (x + y) → (Tends F L M x ↔ Tends F L P y)) := by
  have le V i := (h i).elim fun _ ⟨_, s⟩ => A.defect_short V s
  have sq {f g k : Λ → ℝ} (a : Tendsto g L (𝓝 0)) (b : Tendsto k L (𝓝 0)) (p : ∀ i, 0 ≤ f i) (l : ∀ i, f i ≤ g i + k i) : Tendsto f L (𝓝 0) :=
    squeeze_zero p l (by simpa using a.add b)
  have e (a : Tendsto (fun i => A.defect W (M i)) L (𝓝 0)) (b : Tendsto (fun i => A.defect W (P i)) L (𝓝 0)) :
      Tendsto (fun i => F (N i).ranks - F (M i).ranks - F (P i).ranks) L (𝓝 0) :=
    squeeze_zero_norm (fun i => F.valid.ext (t i) (h i)) (by simpa using (a.add b).const_mul (W : ℝ))
  refine ⟨fun a b => ⟨t, fun V => sq (a.2 V) (b.2 V) (fun _ => defect_nonneg ..) (le V · |>.2.1), ?_⟩, fun c => ⟨fun a => ?_, fun b => ?_⟩⟩
  · convert (e (a.2 W) (b.2 W)).add (a.3.add b.3) using 2 <;> ring
  · have d V := sq (a.2 V) (c.2 V) (fun _ => defect_nonneg ..) (le V · |>.2.2)
    exact ⟨fun i => ((t i).ext (h i)).2, d, by convert (c.3.sub a.3).sub (e (a.2 W) (d W)) using 2 <;> ring⟩
  have d V := sq (c.2 V) (b.2 V) (fun _ => defect_nonneg ..) (le V · |>.1)
  exact ⟨fun i => ((t i).ext (h i)).1, d, by convert (c.3.sub b.3).sub (e (d W) (b.2 W)) using 2 <;> ring⟩

end

variable {K : Lin} [Tensor K] [ValuedField K] {σ : (κ → ℕ) → Type} [∀ a, Fintype (σ a)]

namespace Action

theorem Small.restrict {ρ : Action A.degrees σ (IntegralOperators K)} (h : ρ.Small S) (e) : (ρ.restrict e).Small S := by
  by_cases c : ρ.Cuts e
  · exact fun t => (h t).imp fun _ d i a x y => c.act x y ▸ (d i a x y).mul_right _
  simpa [Action.restrict, c]

variable (F l) in
structure Has (ρ : I → Action A.degrees σ (IntegralOperators K)) (x : ℝ) : Prop where
  small (i : I) : (ρ i).Small S
  defect (V : ℕ) : Tendsto (fun i => (ρ i).defect V) l (𝓝 0)
  number : Tendsto (fun i => F.number (ρ i).depthRanks) l (𝓝 x)

variable [Finite ι] [NeZero n] (q : ℚ →+* IntegralOperators K) (long : F.IsLong) {ρ : I → Action A.degrees σ (IntegralOperators K)}
include q long

theorem has_iff {D : ℝ → LenCat ℚ} {E : ∀ θ, Coef (IntegralOperators K) (D θ)} (deep : Deep atTop E) (s : ∀ i, (ρ i).Small S) :
    Has F l ρ x ↔ Tends F (l.curry atTop) (fun i => (ρ i.1).on (E i.2)) x := by
  have d V := tendsto_curry_iff (L := l) (x := 0) (f := fun i => A.defect V ((ρ i.1).on (E i.2))) fun i => deep.tendsto_defect q (ρ i) V
  obtain ⟨V, k⟩ := exists_eventually σ q long
  have e (d : Tendsto (fun i => (ρ i).defect V) l (𝓝 0)) := tendsto_curry_of_near (L := l) (x := x) (f := fun i => F ((ρ i.1).on (E i.2)).ranks)
    (fun i => k _ (s i) deep) (by simpa using d.const_mul (2 * V : ℝ))
  exact ⟨fun h => ⟨fun _ => (s _).tors (deep.torsion _), fun V => (d V).2 (h.2 V), (e (h.2 V)).2 h.3⟩,
    fun h => ⟨s, fun V => (d V).1 (h.2 V), (e ((d V).1 (h.2 V))).1 h.3⟩⟩

theorem Has.tendsto (h : Has F l ρ x) {p : Λ → I} (lim : Tendsto p L l) {D : Λ → LenCat ℚ} {E : ∀ i, Coef (IntegralOperators K) (D i)} (tors : ∀ i, (E i).Torsion)
    (size : Tendsto (fun i => len (E i).obj) L (𝓝 y)) (deep : ∀ t : I → ℝ, 0 ≤ t → Tendsto (fun i => len (E i).obj - (E i).rk (power K (t (p i)))) L (𝓝 0)) :
    Tendsto (fun i => F ((ρ (p i)).on (E i)).ranks) L (𝓝 (x * y)) := by
  obtain ⟨V, k⟩ := exists_near σ q long
  refine ((h.number.comp lim).mul size).congr_dist (Metric.tendsto_nhds.2 fun ε pos => ?_)
  obtain ⟨δ, z, lt⟩ := exists_pos_mul_lt pos y
  choose t nn k using fun i => k _ (h.small i) δ z
  refine (((((((h.defect V).comp lim).const_mul (2 * V : ℝ)).add_const δ).mul size).add ((deep t nn).const_mul (V : ℝ))).eventually_lt_const
    (u := ε) (by linarith)).mono fun i lt => ?_
  simpa [Real.dist_eq, abs_sub_comm] using (k (p i) _ (tors i)).trans_lt lt

variable {ρ : Action A.degrees σ (IntegralOperators K)} (s : ρ.Small S) {P Q : I → (κ → ℕ) → K.Sub Unit} (h : ∀ i, ρ.Stable (P i)) (k : ∀ i, ρ.Stable (Q i))
include s h

theorem has_restrict {e : I → (κ → ℕ) → IntegralOperators K} (idem : ∀ i a, e i a * e i a = e i a) (r : ∀ i a, (val (e i a)).range = P i a) :
    Has F l (fun i => ρ.restrict (e i)) x ↔ Has F l (fun i => ρ.part (P i)) x := by
  obtain ⟨D, E, deep, -⟩ := exists_deep A σ q
  rw [has_iff q long deep fun _ => s.restrict _, has_iff q long deep fun _ => s.restrict _]
  have e i θ := ((h i).cuts_of (idem i) (r i)).ranks_congr (E θ) (h i).cuts (fun a => (mul_eq_right proj_idem).2 (by rw [r, range_proj]))
    fun a => (mul_eq_right (idem i a)).2 (by rw [r, range_proj])
  constructor <;> exact fun h => ⟨fun _ => (s.restrict _).tors (deep.torsion _), by simpa only [← defectOf_ranks, e] using h.2, by simpa only [e] using h.3⟩

include k

theorem has_congr (le : P ≤ Q) (near : ∀ a, Tendsto (fun i => exc (Q i a) (P i a)) l (𝓝 0)) :
    Has F l (fun i => ρ.part (P i)) x ↔ Has F l (fun i => ρ.part (Q i)) x := by
  obtain ⟨D, E, deep, -⟩ := exists_deep A σ q
  have t P θ := (s.restrict P).tors (deep.torsion θ)
  rw [has_iff q long deep fun _ => s.restrict _, has_iff q long deep fun _ => s.restrict _]
  refine tends_congr (fun i : I × ℝ => (h i.1).incl (k i.1) (E i.2) (le i.1)) (fun a => ?_) (fun _ => t _ _) fun _ => t _ _
  refine squeeze_zero (fun _ => isoError_nonneg _) (fun i => le_trans ?_ ((h i.1).rank_incl (k i.1) (E i.2) (le i.1) a))
    ((tendsto_curry_iff fun i => ((deep.tendsto_rk (proj (Q i a))).sub (deep.tendsto_rk (proj (P i a)))).const_mul _).2 ?_)
  · rw [isoError, len_kernel, len_cokernel, rank_of_mono]; linarith
  simpa only [rk_generic, range_proj, excess_of_le₂ (le _ a), mul_zero] using (near a).const_mul (Fintype.card (σ a) : ℝ)

omit long s [Finite ι] [NeZero n] [Fintype κ] q in
theorem tendsto_join {D : ℝ → LenCat ℚ} {E : ∀ θ, Coef (IntegralOperators K) (D θ)} (deep : Deep atTop E) (a) :
    Tendsto (fun i => len (((ρ.part (P i.1 ⊔ Q i.1)).on (E i.2)).obj a) - rank (((h i.1).join (k i.1) (E i.2)).app a)) (l.curry atTop) (𝓝 0) :=
  squeeze_zero (fun _ => sub_nonneg.2 (rank_le_tgt _)) (fun i => (h i.1).rank_join (k i.1) (E i.2) a) <|
    (tendsto_curry_iff fun i => ((deep.tendsto_rk ((1 - proj (P i a)) * proj ((P i ⊔ Q i) a))).sub
      (deep.tendsto_rk ((1 - proj (P i a)) * proj (Q i a)))).const_mul _).2 (by simp only [rk_compl_mul]; simp [exc, sup_comm, tendsto_const_nhds])

theorem Has.inf_iff_sup (a : Has F l (fun i => ρ.part (P i)) x) (b : Has F l (fun i => ρ.part (Q i)) y) :
    Has F l (fun i => ρ.part (P i ⊓ Q i)) z ↔ Has F l (fun i => ρ.part (P i ⊔ Q i)) (x + y - z) := by
  obtain ⟨D, E, deep, -⟩ := exists_deep A σ q
  have t P θ := (s.restrict P).tors (deep.torsion θ)
  rw [has_iff q long deep fun _ => s.restrict _] at a b ⊢
  rw [has_iff q long deep fun _ => s.restrict _]
  have sum := (Tends.ext (N := fun i : I × ℝ => (ρ.part (P i.1)).on (E i.2) ⊞ (ρ.part (Q i.1)).on (E i.2))
    (fun _ => (Mod.isShort_of (ShortComplex.Splitting.ofHasBinaryBiproduct _ _).shortExact).ext) fun _ => ObjectProperty.prop_biprod _ (t _ _) (t _ _)).1 a b
  rw [← add_sub_cancel z (x + y)] at sum
  have e (i : I × ℝ) := Mod.isShort_of (shortExact_cokernel ((h i.1).split (k i.1) (E i.2)))
  refine ((Tends.ext (fun i => (e i).ext) sum.tors).2 sum).trans (tends_congr (fun i => cokernel.desc _ _ ((h i.1).split_join (k i.1) (E i.2))) (fun d => ?_)
    (fun i => ((sum.tors i).ext (e i).ext).2) fun _ => t _ _)
  have lim := (tendsto_curry_iff (L := l) (x := 0) (f := fun i : I × ℝ => Fintype.card (σ d) *
    ((E i.2).rk ((1 - proj ((P i.1 ⊓ Q i.1) d)) * proj (P i.1 d)) - (E i.2).rk ((1 - proj (Q i.1 d)) * proj (P i.1 d)))) fun i =>
      ((deep.tendsto_rk ((1 - proj ((P i ⊓ Q i) d)) * proj (P i d))).sub (deep.tendsto_rk ((1 - proj (Q i d)) * proj (P i d)))).const_mul _).2
        (by simp only [rk_compl_mul]; simp [GaussianFoundations.excess_eq_rank_sub_rank_inf₂, tendsto_const_nhds])
  refine squeeze_zero (fun _ => isoError_nonneg _) (fun i => ?_) (add_zero (0 : ℝ) ▸ (tendsto_join h k deep d).add lim)
  have u := len_add _ (e i d).2
  have v : rank ((cokernel.desc _ _ ((h i.1).split_join (k i.1) (E i.2))).app d) = rank (((h i.1).join (k i.1) (E i.2)).app d) := by
    rw [← rank_epi_comp ((cokernel.π ((h i.1).split (k i.1) (E i.2))).app d), ← Mod.comp_app, cokernel.π_desc]
  simp only [isoError, len_kernel, len_cokernel] at u ⊢
  linarith [(h i.1).rank_split (k i.1) (E i.2) d]

end Action
end SteinbergForms.Lifting.Field

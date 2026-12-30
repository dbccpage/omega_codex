import Gln.GaussianModel.SteinbergRankThree.Labels.TameFamilies.Bipolar
import Gln.GaussianModel.SteinbergRankThree.Labels.Approximate.Defs
import Gln.GaussianModel.SteinbergRankThree.Labels.Jets.CauchyBounds

noncomputable section

namespace SteinbergRankThree
open GaussianFoundations Maass RankTwoForms Half Filter Matrix MeasureTheory
open scoped Kronecker

variable [Datum] {σ : Scale} {U : σ → Type} [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)] {α P : Type} [Leaf P] {K : Lin} [Tensor K] [ValuedField K]
  [AdicField σ K] {R : Chart fun i => Jet P (σ.N i)} {S T : Set Site} {c c' : P → Bop K}

namespace IsTame

theorem passes (h : IsTame R S c) (R' : Chart U) (d : Disjoint R.sites R'.sites) (d' : Disjoint S R'.sites) {ρ n : ℕ} {z : Fin n → P} {q s}
    (p : Passes ρ z q s) : ‖∑ a, ordOp K (R.tens R' d) (q a) * c (z a) * ordOp K (R.tens R' d) (s a)‖ ≤ 1 := by
  simp only [mul_assoc]
  refine h.spanned R' d z ρ (Λ := fun i => {v | ∀ f ∈ Integral ⊥ (region P ρ), ‖∑ a, (q a i * jetMul (σ.N i) (z a) f ⊗ₖ 1) *ᵥ v a‖ ≤ 1}) d'
    (.of_forall fun i f m v k g m' => ?_) (.of_ordinary p.right (p.norm_le.mono fun i k w f m => ?_)) _ q (fun a _ => p.left a)
    (.of_forall fun i v k => by simpa using k 1 (one_mem _))
  · simpa only [mulVec_mulVec, Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.mul_one, Pi.mul_def, jetMul_mul m'.1 m.1] using k _ (mul_mem m' m)
  · refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun u => le_of_eq_of_le ?_ (k f m u w)
    rw [Matrix.sum_apply, Finset.sum_apply]; rfl

theorem of_passes (one : ordOp K R (fun _ => 1) = 1) (o : ∀ z, (c z).On (S ∪ R.sites))
    (h : ∀ {U : σ → Type} [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)] (R' : Chart U) (d : Disjoint R.sites R'.sites) {ρ n : ℕ} (z : Fin n → P) (q s),
      Disjoint S R'.sites → (∀ a, z a ∈ region P ρ) → Passes ρ z q s →
        ‖∑ a, ordOp K (R.tens R' d) (q a) * c (z a) * ordOp K (R.tens R' d) (s a)‖ ≤ 1) : IsTame R S c := by
  refine ⟨o, fun R' d α z ρ₀ Λ s d' l k A q oq t => ?_⟩
  replace oq (a : A) := oq a a.2
  obtain ⟨ρ, big, m⟩ := ((eventually_ge_atTop ρ₀).and (eventually_all.2 fun a : A => (exists_region (z a)).elim fun ρ m =>
    (eventually_ge_atTop ρ).mono fun _ l => region_mono l m)).exists
  obtain ⟨𝕜, f⟩ := (eventually_all.2 fun a => (oq a).eventually_coef.and (Coef.eventually_has (z a))).exists
  obtain ⟨C, b⟩ := (eventually_all.2 fun a => (oq a).1.eventually).exists
  obtain ⟨D, b'⟩ := IsOrder.exists_pow_le (o := σ.N) (ρ + 1)
  obtain ⟨y, x, oy, n, e, p⟩ := k.exists_eq A 𝕜 (C + D)
  replace e (a : A) : ordOp K (R.tens R' d) (q a) * (c (z a) * s a) = ∑ b, ordOp K (R.tens R' d) (q a) * c (z a) * ordOp K (R.tens R' d) (y a b) * x b := by
    have : Commute (c (z a)) (ordOp K (R.tens R' d) fun _ => 1) := by
      simp only [← one_kronecker_one]; rw [ordOp_kronecker R R' d, one, one_mul]; exact (o _).commute_ordOp R' (by sites) _
    simp only [mul_assoc, ← Finset.mul_sum, ← e]; rw [this.left_comm, ← mul_assoc _ (ordOp ..), ordOp_mul_one]
  rw [← A.sum_coe_sort, Fintype.sum_congr _ _ e, Finset.sum_comm]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ => ?_
  let E := A.equivFin.symm
  grw [← Finset.sum_mul, norm_mul_le, n, mul_one, ← E.sum_comp]
  refine h R' d _ _ _ d' (fun _ => m _) ⟨fun _ => oq _, fun _ => oy _ _, ?_⟩
  filter_upwards [p, t, l, eventually_all.2 (f · |>.1), eventually_all.2 b, b'] with i p t l k b b' g int u w
  have := p (fun a => (q a i * jetMul (σ.N i) (z a) g ⊗ₖ 1 : Matrix _ _ Cl) u) (fun a v => ⟨?_, ?_⟩) (fun v m => ?_) j w
  · rwa [Matrix.sum_apply, ← E.sum_comp] at *
  · exact Entries.mul (k a) (fun _ _ => mul_mem (jetMul_mem (int.1.mono bot_le) (f a).2 ..) (Entries.one ..)) ..
  · rw [add_mul, Real.exp_add]
    refine Adic.norm_dotProduct_le (Real.exp_nonneg _) (Real.exp_nonneg _) (b a u) fun x => ?_
    grw [kroneckerMap_apply, norm_mul, norm_jetMul_integral int (m a), Entries.norm_le (𝕜 := 𝕜) .one, mul_one, b']
  · have := (norm_le_pi_norm _ u).trans (t _ (l g (Integral_anti (region_mono big) int) v m))
    simp only [mulVec_mulVec] at this; rwa [Finset.sum_apply, ← A.sum_coe_sort] at this

theorem apply (h : IsTame R S c) (z : α → P) (ρ : ℕ) {Λ : ∀ i, Set (α → Jet P (σ.N i) → Cl)} {s : α → Bop K}
    (l : ∀ᶠ i in σ.𝒰, ∀ f ∈ Integral ⊥ (region P ρ), ∀ v ∈ Λ i, (fun a => jetMul (σ.N i) (z a) f *ᵥ v a) ∈ Λ i) (k : Spanned R Λ s) :
    Spanned R Λ fun a => c (z a) * s a := fun A q o t => by
  have d : Disjoint R.sites (Chart.unit σ).sites := by simp
  have e {n} (q : Matrix (Jet P n) (Jet P n) Cl) (v : _ × Unit → Cl) : q ⊗ₖ 1 *ᵥ v = fun p : _ × Unit => (q *ᵥ fun u => v (u, ())) p.1 := by
    ext; simp [mulVec, dotProduct, Fintype.sum_prod_type]
  replace k := (k.mono (Λ' := fun i => insert 0 (Λ i)) (by simp)).tens _ d
  have := flip (h.spanned _ d z ρ (by simp)) k (l.mono fun i l f m v k w => ?_) A
    (fun a i => q a i ⊗ₖ 1) (fun a m => (o a m).kronecker .one) (t.mono fun i t v k => ?_)
  · rwa [Finset.sum_congr rfl fun a m => by rw [ordOp_kronecker_one ordMap_unit d (o a m)]] at this
  · simp only [e]; exact (k ()).imp (fun z => funext fun a => by simp [congrFun z a, ← Pi.zero_def]) (l f m _)
  · obtain z | k := k ()
    · simp [e, congrFun z, ← Pi.zero_def]
    · exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun u => by simpa [e] using (norm_le_pi_norm _ u.1).trans (t _ k)

theorem const {x : Bop K} (d : Disjoint S R.sites) (o : x.On S) (n : ‖x‖ ≤ 1) : IsTame R S fun _ => x :=
  ⟨by sites, fun _ _ _ _ _ _ _ _ _ k => k.mul_left n (by sites)⟩

theorem zero : IsTame R S fun _ => (0 : Bop K) := ⟨by simp, by simp [Spanned]⟩

theorem one : IsTame R S fun _ => (1 : Bop K) := ⟨by simp, by simp⟩

theorem add (h : IsTame R S c) (k : IsTame R S c') : IsTame R S fun z => c z + c' z :=
  ⟨fun z => (h.1 z).add (k.1 z), fun R' d _ z ρ _ _ d' l s => by simp only [add_mul]; exact (h.2 R' d z ρ d' l s).add (k.2 R' d z ρ d' l s)⟩

theorem neg (h : IsTame R S c) : IsTame R S fun z => -c z :=
  ⟨fun z => (h.1 z).neg, fun R' d _ z ρ _ _ d' l s => by simp only [neg_mul]; exact (h.2 R' d z ρ d' l s).neg⟩

theorem sub (h : IsTame R S c) (k : IsTame R S c') : IsTame R S fun z => c z - c' z := by simpa only [sub_eq_add_neg] using h.add k.neg

theorem mul (h : IsTame R S c) (k : IsTame R S c') : IsTame R S fun z => c z * c' z :=
  ⟨fun z => (h.1 z).mul (k.1 z), fun R' d _ z ρ _ _ d' l s => by simpa only [mul_assoc] using h.2 R' d z ρ d' l (k.2 R' d z ρ d' l s)⟩

theorem sum {γ : Type*} {F : Finset γ} {c : γ → P → Bop K} (h : ∀ b ∈ F, IsTame R S (c b)) : IsTame R S fun z => ∑ b ∈ F, c b z :=
  Finset.sum_fn F c ▸ Finset.sum_induction c (IsTame R S) (fun _ _ => add) zero h

theorem mono (h : IsTame R S c) (l : S ⊆ T) : IsTame R T c :=
  ⟨fun z => (h.1 z).mono (by gcongr), fun R' d _ z ρ _ _ d' => h.2 R' d z ρ (d'.mono_left l)⟩

theorem perm (h : IsTame R S c) (g : Equiv.Perm Site) : IsTame (R.move g) (g '' S) fun z => g • c z := by
  refine ⟨fun z => by simpa [Set.image_union] using (h.1 z).perm g, fun R' d α z ρ Λ s d' l k => ?_⟩
  have inv {ι : σ → Type} (R : Chart ι) (g : Equiv.Perm Site) : (R.move g).move g⁻¹ = R := by
    cases R; simp [Chart.move, Finset.image_image, Equiv.Perm.inv_def]
  obtain ⟨R', rfl⟩ : ∃ Q : Chart _, Q.move g = R' := ⟨R'.move g⁻¹, by simpa using inv R' g⁻¹⟩
  have d₀ : Disjoint R.sites R'.sites := (Finset.disjoint_image g.injective).1 d
  have e : (R.move g).tens (R'.move g) d = (R.tens R' d₀).move g := by
    simp only [Chart.move, Chart.tens, Finset.image_union, Chart.mk.injEq, heq_eq_eq, true_and]
    funext i u c s; simp [Finset.piecewise, ← Equiv.eq_symm_apply]
  rw [e] at k ⊢
  replace k := k.perm g⁻¹
  rw [inv] at k
  simpa only [smul_mul', smul_inv_smul] using (h.2 R' d₀ z ρ (by simpa [Set.disjoint_image_iff g.injective] using d') l k).perm g

theorem pull (h : IsTame R S c) {φ ψ : P → P} (a : IsFn ⊥ φ) (b : IsFn ⊥ ψ) (e : ∀ z, ψ (φ z) = z) :
    IsTame R S fun z => (ordOp K R fun i => jetPull (σ.N i) φ z) * c (φ z) * ordOp K R fun i => jetPull (σ.N i) ψ (φ z) := by
  refine ⟨fun z => by have := h.1 (φ z); sites, fun R' d α z ρ Λ s d' l k => ?_⟩
  have map {Λ Λ' s} {y : α → _} (k : Spanned (K := K) (R.tens R' d) Λ s) (o : ∀ j, Ordinary (y j))
      (l : ∀ i, ∀ v ∈ Λ i, (fun j => y j i ⊗ₖ 1 *ᵥ v j) ∈ (Λ' i : Set _)) : Spanned (R.tens R' d) Λ' fun j => ordOp K R (y j) * s j := fun A q oq t => by
    rw [Finset.sum_congr rfl fun j m => by rw [← mul_assoc, ordOp_tens_mul_fst d (oq j m) (o j)]]
    exact k A _ (fun j m => (oq j m).mul ((o j).kronecker .one)) (t.mono fun i t v m => by simpa using t _ (l i v m))
  obtain ⟨ρ', m⟩ := exists_mapsTo_region a ρ
  simp only [mul_assoc]
  refine map (Λ := fun i => {v | (fun j => jetPull (σ.N i) φ (z j) ⊗ₖ 1 *ᵥ v j) ∈ Λ i}) (h.2 R' d _ ρ' d' (l.mono fun i l f int v k => ?_)
    (map k (fun _ => ordinary_jetPull b _) ?_)) (fun _ => ordinary_jetPull a _) fun _ _ => id
  · simpa [← mul_kronecker_mul, jetPull_mul_jetMul a int.1] using l (fun y => f (φ y)) ⟨int.1.comp a, fun y k => int.2 _ (m y k)⟩ _ k
  · simp [← mul_kronecker_mul, jetPull_inverse a b e]

end IsTame

namespace Labelling
variable {Γ : Type} [Group Γ] [MulAction Γ P] {H : Type} [MulAction Γ H] [MeasureSpace H] {Z₀ : Set H} (L : Labelling P K Γ Z₀)

@[simps] def copy (g : Equiv.Perm Site) : Labelling P K Γ Z₀ where
  sites := g '' L.sites
  countable := L.countable.image g
  chart := L.chart.move g
  chart_one := by simpa using congr(g • $L.chart_one)
  disjoint := by simpa [Set.disjoint_image_iff g.injective] using L.disjoint
  cut Z := g • L.cut Z
  isCut := ⟨by simp [L.isCut.univ], fun a b => by simp [L.isCut.inter a b], fun a b d => by simp [L.isCut.union a b d], by simpa using @L.isCut.rank_eq⟩
  on_cut Z := (L.on_cut Z).perm g
  norm_cut := by simpa using L.norm_cut
  move γ z := g • L.move γ z
  move_one := by simp [L.move_one]
  move_cut γ z _ m := by simpa using congr(g • $(L.move_cut γ z m))
  move_mul γ δ z := by simpa using congr(g • $(L.move_mul γ δ z))
  tame γ := by simpa using (L.tame γ).perm g

theorem exists_copy (c : S.Countable) : ∃ g, Disjoint S (L.copy g).sites ∧ Disjoint S (L.copy g).chart.sites := by
  obtain ⟨g, -, d⟩ := exists_perm_disjoint Set.countable_empty (L.countable.union L.chart.sites.countable_toSet) c (by simp)
  exact ⟨g, by simpa [Set.image_union] using d⟩

end Labelling
end SteinbergRankThree

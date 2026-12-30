import Gln.GaussianModel.SteinbergForms.Leaf.Hartogs.WeightReduction

namespace SteinbergForms.Leaf.Setting
open GaussianFoundations Maass RankTwoForms MeasureTheory MulOpposite
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Datum (ℓ)
open scoped NNReal Pointwise
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {n : ℕ} [NeZero n] {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L : Setting K n Γ G}

theorem exists_lift (three : 3 ≤ n) {A : Annulus} {W : Finset (Fin 2 × (Fin n → ℚ_[ℓ]))} {c c' : ℝ≥0} {μ : ℝ} (p : 0 < c) (l : c < c') (q : 0 < μ)
    (sides : ∀ k, ∃ l, (k, l) ∈ W) {w} (h : IsPeriod (A.zone 0 W c) w) (pos : ∃ a > 0, ∀ z ∈ A.zone 0 W c, a ≤ w z)
    {Y} (b : Bounded Y) (i : Y ⊆ A.zone μ W c') {ε : ℝ} (e : 0 < ε) : ∃ Ω, Bounded Ω ∧ Y ⊆ Ω ∧ Ω ⊆ A.zone 0 W c ∧
      ∀ φ : L.Fun, φ.Invariant Ω w → φ.LocallyNear Ω w → ∀ θ : ℝ,
        ∃ (x : Bop K) (S : L.Fun), Shrinks x ε ∧ S.IsSection Y θ ∧ (S - op x • φ).IsBoundedByPow .univ Y w := by
  have s := A.steady W c
  obtain ⟨Θ, V, one, g, E, out⟩ := A.exists_edge (W := W) p l q
  choose f F using sides
  obtain ⟨v, ⟨k, o, r⟩, B⟩ := h.exists_rooted s pos (half_pos e)
  obtain ⟨δ, ⟨H, h, C, I⟩, g, r⟩ := ((s.exists_cutoff (l := f) (fun k => ⟨c, p, fun _ m => m.2 _ (F k)⟩) b).and_eventually (g.and r)).exists
  obtain ⟨Ω, u, bd, a, sub, U, H⟩ := L.exists_lowers three s C o r (.mono pos fun z m => (B z m).1) g V one out b fun z m => ⟨E z (i m), I m⟩
  refine ⟨Ω, bd, a, sub, fun φ I N θ => ?_⟩
  obtain ⟨D, d⟩ := r.2
  obtain ⟨T, t⟩ := exists_nat_negPower_le (c := pw θ / max 1 D) (by simp)
  obtain ⟨ρ, ⟨-, H⟩, R⟩ := H (T + 1) (by simp) _ (half_pos e)
  have le (z) (m : z ∈ Ω) := (B z (sub m)).1.trans (U m).ge
  obtain ⟨x, S, X, P, I, N⟩ := H φ (I.mono le_rfl le) (N.mono le_rfl le)
  replace R (z) (m : z ∈ Y) : ρ z ≤ pw (θ + 1) := by
    have : v z ≤ max 1 D := (le_total (v z) 1).elim le_sup_of_le_left fun l => le_sup_of_le_right ((le_self_pow₀ l o).trans (d z (sub (a m))))
    grw [R z m, this, pw_add, t, ← mul_assoc, mul_div_cancel₀ _ (by simp), pw_add]
  have S : S.IsSection Y θ := ⟨fun V l y => (N.mono (l.trans a) fun z m => R z (l m)).near y (by simp), I.mono a fun z m => (R z m).trans (by simp)⟩
  have Z := Shrinks.power (K := K) (half_pos e).le
  refine ⟨_, _, add_halves ε ▸ X.mul Z, S.smul (x := (Bop.power K (ε / 2)).1) (by rw [sub_self, negPower_zero]; exact Z.1), ?_⟩
  rw [op_mul, mul_smul, ← smul_sub]; refine (P.smul _).mono le_top a fun z m => le_trans (le_of_eq ?_) (B z (sub (a m))).2
  rw [U (a m)]; congr 1; ext; simp [pw, Real.rpow_neg, Real.inv_rpow]

theorem Fun.Compact.exists_series {φ : L.Fun} (k : φ.Compact) {Ω} (b : Bounded Ω) :
    ∃ t : Finset Γ, (∑ γ ∈ t, L.act γ φ).Invariant Ω 0 ∧ ∀ γ ∉ t, (L.act γ φ).IsBoundedByPow .univ Ω 0 := by
  classical
  obtain ⟨B, a, k⟩ := k
  obtain ⟨t, T⟩ := L.exists_moves a b
  have := L.topGroup; have := L.borel
  have W (γ) := (L.isOpen_window.smul (L.toG γ)).measurableSet
  have Z (γ) (m : γ ∉ t) : (L.act γ φ).IsBoundedByPow .univ Ω 0 := by
    by_cases! h : ∃ g ∈ L.window, g ∈ L.toG γ • L.window
    · obtain ⟨g, x, y⟩ := h
      exact IsBoundedByPow.of_zero (k.act γ) (by simp) fun z i => Set.smul_set_compl.ge fun j => m (T γ g x z i y j)
    have := act_mul (L := L) γ 1
    rw [act_one, mul_one, mul_one] at this; rw [this]
    exact (le_only (W γ)).2 (IsBoundedByPow.empty_left.mono (v := 0) (fun g m => h g m.2 m.1.2) le_rfl (by simp))
  have S {s} (l : t ⊆ s) : (∑ γ ∈ s, L.act γ φ - ∑ γ ∈ t, L.act γ φ).IsBoundedByPow .univ Ω 0 := by
    rw [← Finset.sum_sdiff_eq_sub l]; exact .sum fun γ m => Z γ (Finset.mem_sdiff.1 m).2
  refine ⟨t, fun γ => ?_, Z⟩
  refine ((map_sub (L.act γ) .. ▸ IsBoundedByPow.of_zero ((S (s := t ∪ γ⁻¹ • t) (by simp)).symm.act γ) (by simp) Set.inter_subset_right).tri ?_).tri
    ((S (s := γ • (t ∪ γ⁻¹ • t)) (by simp [Finset.smul_finset_union])).of_zero le_top Set.inter_subset_left)
  refine ((le_only (Z := .univ) (W γ)).1 ?_).of_zero (by simp) le_rfl
  rw [Finset.smul_finset_def (a := γ), Finset.sum_image (by simp)]; simp only [map_sub, map_sum]
  simp only [← Module.End.mul_apply, act_mul, ← mul_assoc, ← only_inter (W γ) (W γ)]; simpa using IsBoundedByPow.zero

theorem hartogs (three : 3 ≤ n) {A : Annulus} {W : Finset (Fin 2 × (Fin n → ℚ_[ℓ]))} {c c' : ℝ≥0} {μ : ℝ} (p : 0 < c) (l : c < c') (q : 0 < μ)
    (sides : ∀ k, ∃ l, (k, l) ∈ W)    {w} (h : IsPeriod (A.zone 0 W c) w) (pos : ∃ a > 0, ∀ z ∈ A.zone 0 W c, a ≤ w z) {φ : L.Fun} (k : φ.Compact) (a : φ.LocallyNear (A.zone 0 W c) w)
    {Y} (b : Bounded Y) (i : Y ⊆ A.zone μ W c') (θ : ℝ) {ε : ℝ} (e : 0 < ε) :
    ∃ (x : Bop K) (S : L.Fun), Shrinks x ε ∧ S.IsSection Y θ ∧ (op x • φ).HasSeries Y w S := by
  classical
  obtain ⟨Ω, b, i, sub, H⟩ := exists_lift (L := L) three p l q sides h pos b i e
  obtain ⟨t, I, Z⟩ := k.exists_series b
  have s := A.steady W c
  obtain ⟨x, S, X, P, R⟩ := H _ (I.mono le_rfl (by simp)) (.sum fun γ _ => (a.act γ).mono (fun z m => Set.mem_smul_set_iff_inv_smul_mem.2 (s.2 _ z (sub m)))
    fun z m => ((h.approximable s).inv _ (sub m) (s.2 _ z (sub m))).le) θ
  refine ⟨x, S, X, P, (Filter.eventually_ge_atTop t).mono fun u l => (R.tri (.symm ?_))⟩
  simp only [map_smul, ← Finset.smul_sum, ← smul_sub, ← Finset.sum_sdiff_eq_sub l]
  exact .integral (.sum fun γ m => (Z γ (Finset.mem_sdiff.1 m).2).of_zero le_rfl i) X.1

theorem Fun.LocallyNear.exists_cut {φ : L.Fun} {U V V' : Set (Pt n)} {w} (h : φ.LocallyNear (U ∩ V) w) (b : Bounded V) (s : Special V) (s' : Special V')
    (c : U ⊆ V ∪ V') (l : φ.IsBoundedByPow .univ (U ∩ V ∩ V') w) : ∃ ψ : L.Fun, (ψ - φ).IsBoundedByPow .univ V 0 ∧ ψ.IsBoundedByPow .univ Vᶜ 0 ∧ ψ.Compact ∧ ψ.LocallyNear U w := by
  obtain ⟨ψ, x, y⟩ := φ.exists_restrict (s.fixes b).exists.choose_spec
  refine ⟨ψ, x, y, ⟨V, b, y⟩, .cover (s := .univ) (V := ![V, V']) fun z m => ?_⟩
  obtain m | m := c m; · exact ⟨0, by simp, m, s, h.congr (x.of_zero le_rfl Set.inter_subset_right)⟩
  refine ⟨1, by simp, m, s', (IsBoundedByPow.subset (V := U ∩ V') ((sub_add_cancel ψ φ ▸ (x.of_zero (V := U ∩ V ∩ V') le_rfl fun _ m => m.1.2).add l).union (y.of_zero le_rfl le_rfl)) (by grind)).near.locally⟩

end SteinbergForms.Leaf.Setting

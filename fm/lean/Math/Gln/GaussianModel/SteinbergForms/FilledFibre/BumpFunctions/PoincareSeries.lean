import Gln.GaussianModel.SteinbergForms.FilledFibre.BumpFunctions.NarrowFrameFraction

noncomputable section
namespace SteinbergForms.Leaf.Bumps
open GaussianFoundations Maass RankTwoForms Filter Set Topology MeasureTheory MulOpposite Setting
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Half (Cl)
open SteinbergRankThree.Datum (ℓ)
open scoped NNReal Pointwise MatrixGroups
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {n : ℕ} [NeZero n] {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L : Setting K n Γ G} {f : Pt n → Cl} {T S : L.Fun} {Z : Set G} {U V X Y : Set (Pt n)} {k θ : ℝ} {u w : Pt n → ℝ≥0}

theorem special_union (h : Special U) (k : Special V) : Special (U ∪ V) := fun Y y => by
  classical
  obtain ⟨⟨s, a, b⟩, t, c, d⟩ := And.intro (h Y y) (k Y y)
  exact ⟨s ∪ t, by rw [inter_union_distrib_left, Finset.coe_union, sUnion_union]; exact union_subset_union a c, Finset.forall_mem_union.2
    ⟨fun _ m => (b _ m).imp_right (·.trans (by gcongr; simp)), fun _ m => (d _ m).imp_right (·.trans (by gcongr; simp))⟩⟩

structure Cut (V X : Set (Pt n)) (k : ℝ) (w u : Pt n → ℝ≥0) (f : Pt n → Cl) : Prop where
  inside : Special V
  outside : Special X
  union (z) : z ∈ V ∨ z ∈ X
  subset (γ : SL(n, ℚ_[ℓ])) {z} : f (γ • z) ≠ 0 → z ∈ V
  small (γ : SL(n, ℚ_[ℓ])) : ∀ z ∈ V ∩ X, ‖f (γ • z)‖₊ ^ k⁻¹ * w z ≤ u z
  inv (γ : SL(n, ℚ_[ℓ])) : ∀ z ∈ V, γ • z ∈ V ∧ w (γ • z) = w z ∧ u (γ • z) = u z
  cover : ∀ Ω ⊆ V, Affinoid Ω → ∃ t : Finset (Set (Pt n)), Ω ⊆ ⋃₀ t ∧ ∀ Y ∈ t, Affinoid Y ∧ (Analytic Y f ∨ ∀ z ∈ Y ∩ V, ‖f z‖₊ ^ k⁻¹ * w z ≤ u z)

theorem IsFn.le_all (h : IsFn f) (p : 0 < k) (l : T.IsBoundedByPow univ Y w) (s : f.support ⊆ Y) (e : ∀ z ∈ U, f z ≠ 0 → ‖f z‖₊ ^ k⁻¹ * w z ≤ u z) :
    (L.root f k T).IsBoundedByPow Z U u := ((h.le p (l.mono le_top (Y := Y) (inter_subset_right.trans s) fun _ _ => le_rfl) fun z m => e z m.1 m.2).union
      (h.zero p (Y := f.supportᶜ) T (by simp))).subset (by grind)

theorem Cut.locallyNear (c : Cut V X k w u f) (h : IsFn f) (p : 0 < k) (γ : SL(n, ℚ_[ℓ])) {q : ℚ} (int : ∀ z, f (γ • z) ≠ 0 → ‖z.entry‖₊ < pw q)
    (sub : ∀ z ∈ V, ‖z.entry‖₊ ≤ pw q → z ∈ Y) (sec : T.IsSection Y θ) (l : T.IsBoundedByPow univ Y w) (deep : ∀ z ∈ V, ‖f (γ • z)‖₊ ^ k⁻¹ * pw θ ≤ u z) :
    (L.root (fun z => f (γ • z)) k T).LocallyNear U u := by
  classical
  have v : Vertical fun z : Pt n => max (pw (q + 1 : ℚ)) ‖z.entry‖₊ := (Runge.vertical_apart (.torsion Cl 0) (q + 1)).congr fun z _ => by
    rw [show (Shtuka.torsion Cl 0 : Pt n).entry = 0 from funext₂ fun _ _ => zero_smul ℚ_[ℓ] _, sub_zero]
  have sm {U} (e) := ((h.pull γ).le_all (Z := univ) (U := U) (u := u) p l (fun z m => sub z (c.subset γ m) (int z m).le) e).near
  refine .cover (s := .univ) (V := ![V ∩ {z | ‖z.entry‖₊ ≤ pw q}, {z | pw q ≤ ‖z.entry‖₊}, X]) fun z _ => ?_
  obtain x | x := le_total (pw q) ‖z.entry‖₊
  · exact ⟨1, Finset.mem_univ _, x, by simpa [zero_lt_one.not_ge] using (Vertical.pw q).special v, (sm fun z m o => ((int z o).not_ge m.2).elim).locally⟩
  obtain y | y := (c.union z).symm
  · exact ⟨2, Finset.mem_univ _, y, c.outside, (sm fun z m o => c.small γ z ⟨c.subset γ o, m.2⟩).locally⟩
  refine ⟨0, Finset.mem_univ _, ⟨y, x⟩, by simpa [zero_lt_one.not_ge] using c.inside.inter (v.special (.pw q)), fun Ω i aff => ?_⟩
  have iY : Ω ⊆ Y := fun z m => sub z (i m).2.1 (i m).2.2
  obtain ⟨t, cov, H⟩ := c.cover (γ • Ω) (smul_set_subset_iff.2 fun z m => (c.inv γ z (i m).2.1).1) (aff.smul γ)
  refine ⟨t.image (Ω ∩ γ⁻¹ • ·), fun z m => ?_, Finset.forall_mem_image.2 fun B x => ⟨aff.inter ((H B x).1.smul _), ?_⟩⟩
  · obtain ⟨B, a, b⟩ := cov (smul_mem_smul_set m)
    exact ⟨_, Finset.mem_image_of_mem _ a, m, mem_inv_smul_set_iff.2 b⟩
  obtain an | s := (H B x).2; swap
  · exact sm fun z m _ => let ⟨a, b, d⟩ := c.inv γ z (i m.1).2.1; b ▸ d ▸ s _ ⟨mem_inv_smul_set_iff.1 m.2, a⟩
  obtain ⟨χ, A, N⟩ := sec.near Ω iY aff
  exact ⟨_, (h.pull γ).analytic p (A.subset inter_subset_left) (analytic_pull γ (fun _ m => mem_inv_smul_set_iff.1 m.2) an),
    map_sub (L.root _ k) T χ ▸ (h.pull γ).le p (N.subset inter_subset_left) fun z m => deep z (i m.1).2.1⟩

omit [NeZero n] in
variable (L) in
theorem exists_parts (o : IsOpen Z) (c : IsCompact (closure Z)) : ∃ (N : ℕ) (γ : Fin N → Γ) (A : Fin N → Set G), (∀ j, MeasurableSet (A j)) ∧
    (∀ j, A j ⊆ L.toG (γ j) • L.window) ∧ ⋃ j, A j = Z ∧ Pairwise (Function.onFun Disjoint A) := by
  obtain ⟨_, _⟩ := And.intro L.topGroup L.borel
  obtain ⟨_, -, h⟩ := L.cocompact L.isOpen_window L.nonempty_window
  obtain ⟨F, s⟩ := c.elim_finite_subcover (L.toG · • L.window) (fun _ => L.isOpen_window.smul _) fun g _ =>
    let ⟨γ, m, _⟩ := h g 1; mem_iUnion_of_mem γ⁻¹ ⟨_, m, by simp⟩
  let B (j) := Z ∩ L.toG (F.equivFin.symm j) • L.window
  have m (j) : MeasurableSet (B j) := (o.inter (L.isOpen_window.smul _)).measurableSet
  refine ⟨_, (F.equivFin.symm ·), disjointed B, fun j => disjointedRec (fun _ i h => h.diff (m i)) (m j),
    fun j => (disjointed_subset B j).trans inter_subset_right, ?_, disjoint_disjointed B⟩
  rw [iUnion_disjointed, ← inter_iUnion, inter_eq_left]
  exact fun g i => let ⟨γ, a, b⟩ := mem_iUnion₂.1 (s (subset_closure i)); mem_iUnion_of_mem (F.equivFin ⟨γ, a⟩) (by simpa)

variable (L) in
structure Lifts (f : Pt n → Cl) (k : ℝ) (Z : Set G) (Y : Set (Pt n)) (w u : Pt n → ℝ≥0) (T S : L.Fun) : Prop where
  le {A B} {v : Pt n → ℝ≥0} : B ⊆ Y → (∀ z ∈ B, u z ≤ v z) →
    (∀ γ, ∀ g ∈ A, L.toG γ * g ∈ Z → ∀ z ∈ B, ‖f (L.toSL γ • z)‖₊ ^ k⁻¹ * w z ≤ v z) → S.IsBoundedByPow A B v
  near {A B} (γ) : B ⊆ Y → (∀ g ∈ A, L.toG γ * g ∈ Z) → (∀ z ∈ B, f (L.toSL γ • z) ≠ 0) → (S - L.root (fun z => f (L.toSL γ • z)) k T).IsBoundedByPow A B u

omit [NeZero n] in
theorem Lifts.map (h : Lifts L f k Z Y w u T S) (M : L.Fun →+ L.Fun) (l : ∀ {φ A B v}, Fun.IsBoundedByPow φ A B v → (M φ).IsBoundedByPow A B v) {T'}
    (e : ∀ γ : SL(n, ℚ_[ℓ]), M (L.root (fun z => f (γ • z)) k T) = L.root (fun z => f (γ • z)) k T') : Lifts L f k Z Y w u T' (M S) :=
  ⟨fun a b c => l (h.le a b c), fun γ a b c => by simpa only [map_sub, e] using l (h.near γ a b c)⟩

variable (L) in
theorem exists_lifts (three : 3 ≤ n) (h : IsFn f) (p : 0 < k) (supp : Bounded f.support) (o : IsOpen Z) (cp : IsCompact (closure Z))
    (disj : ∀ γ, ∀ g ∈ Z, ∀ z, f z ≠ 0 → L.toG γ * g ∈ Z → f (L.toSL γ • z) ≠ 0 → γ = 1) : ∃ R < 1, ∀ {A : Annulus} {W c c' μ} {V X Y : Set (Pt n)} {w u θ} {T : L.Fun},
      0 < c → c < c' → 0 < μ → (∀ k, ∃ l, (k, l) ∈ W) → IsPeriod (A.zone 0 W c) u → Above (A.zone 0 W c) u → Cut V X k w u f → Bounded Y → Y ⊆ A.zone μ W c' →
      (∀ z ∈ V, ‖z.entry‖ ≤ R → z ∈ Y) → T.IsSection Y θ → T.IsBoundedByPow univ Y w → (∀ y, ∀ z ∈ V, ‖f y‖₊ ^ k⁻¹ * pw θ ≤ u z) → ∀ θ' : ℝ, ∀ ε > 0,
        ∃ (x : Bop K) (S : L.Fun), Shrinks x ε ∧ S.IsSection Y θ' ∧ Lifts L f k Z Y w u (op x • T) S := by
  classical
  obtain ⟨N, γ, B, mB, wB, rfl, dB⟩ := exists_parts L o cp
  obtain ⟨r, l, _, -, bd⟩ := id (supp.compact_smul (finite_range fun j => (L.toSL (γ j))⁻¹).isCompact)
  obtain ⟨q, rq, q1⟩ := exists_negPower_between (Real.toNNReal_lt_one.2 l)
  have mem (j z) (m : f (L.toSL (γ j) • z) ≠ 0) : z ∈ (range fun j => (L.toSL (γ j))⁻¹) • f.support := ⟨_, ⟨j, rfl⟩, _, m, inv_smul_smul ..⟩
  have int (j) (z : Pt n) (m : f (L.toSL (γ j) • z) ≠ 0) : ‖z.entry‖₊ < pw q := lt_of_le_of_lt ((bd z (mem j z m)).1.trans r.le_coe_toNNReal) rq
  refine ⟨pw q, q1, fun {A W c c' μ V X Y w u θ T} c0 cc μ0 sides per ab cut bY iY sub sec le deep θ' ε e => ?_⟩
  have mA (j) := L.measurable_smul (mB j) (L.toG (γ j))⁻¹
  let φ (j) := L.only ((L.toG (γ j))⁻¹ • B j) (L.root (fun z => f (L.toSL (γ j) • z)) k T)
  obtain ⟨x, S, hx, sS, ser⟩ := hartogs (φ := ∑ j, φ j) three c0 cc μ0 sides per ab
    ⟨_, supp.compact_smul (finite_range fun j => (L.toSL (γ j))⁻¹).isCompact, .sum fun j _ => ((h.pull _).zero p T fun z m => not_not.1 (notMem_of_mem_compl m <| mem j z ·)).only (mA j)⟩
    (.sum fun j _ => (cut.locallyNear h p _ (int j) sub sec le fun _ => deep _ _).only (mA j)) bY iY θ' e
  have eq (j δ) : L.act (δ⁻¹ * γ j) (φ j) = L.only ((L.toG δ)⁻¹ • B j) (L.root (fun z => f (L.toSL δ • z)) k (L.act (δ⁻¹ * γ j) T)) := by
    rw [← Module.End.mul_apply, act_only _ (mA j), Module.End.mul_apply, (h.pull _).act p]; simp [smul_smul]
  have term {A U v} (j δ) (H : ∀ g ∈ A, L.toG δ * g ∈ B j → ∀ z ∈ U, f (L.toSL δ • z) ≠ 0 → ‖f (L.toSL δ • z)‖₊ ^ k⁻¹ * w z ≤ v z) :
      (op x • L.act (δ⁻¹ * γ j) (φ j)).IsBoundedByPow A U v := by
    refine .integral ?_ hx.1; rw [eq, Fun.le_only (L.measurable_smul (mB j) _)]
    obtain z | ⟨g, a, b⟩ := (A ∩ (L.toG δ)⁻¹ • B j).eq_empty_or_nonempty; · exact z ▸ .empty_left
    refine (h.pull _).le_all p (by simpa only [smul_set_univ] using le.act (δ⁻¹ * γ j)) (fun z m => ?_) fun z m o => ?_
    · have : f (L.toSL (γ j) • (L.toSL (δ⁻¹ * γ j))⁻¹ • z) ≠ 0 := by simpa [smul_smul] using m
      exact mem_smul_set_iff_inv_smul_mem.2 (sub _ (cut.subset _ this) (int j _ this).le)
    · rw [(cut.inv _ z (cut.subset _ o)).2.1]; exact H g a (mem_inv_smul_set_iff.1 b) z m o
  have S' (a : Fin N × Γ) : ∃ t : Finset (Fin N × Γ), a ∈ t ∧ (S - ∑ a ∈ t, op x • L.act (a.2⁻¹ * γ a.1) (φ a.1)).IsBoundedByPow univ Y u := by
    obtain ⟨t, H, m⟩ := (ser.and (eventually_ge_atTop {a.2⁻¹ * γ a.1})).exists
    refine ⟨(Finset.univ ×ˢ t).map (Equiv.prodCongrRight fun j => (Equiv.inv Γ).trans (.mulLeft (γ j))).toEmbedding,
      Finset.mem_map.2 ⟨(a.1, a.2⁻¹ * γ a.1), by simpa using m, by simp⟩, ?_⟩
    simpa [Finset.sum_product_right, Finset.smul_sum] using H
  refine ⟨x, S, hx, sS, fun {A U v} s uv H => ?_, fun {A U} δ s a b => .cover_left (s := .univ) (V := fun j => A ∩ (L.toG δ)⁻¹ • B j) fun g m _ => ?_⟩
  · obtain ⟨t, l⟩ := ser.exists
    refine sub_add_cancel S _ ▸ (l.mono le_top s uv).add (.sum fun δ _ => ?_)
    simp only [map_smul, map_sum, Finset.smul_sum]
    exact .sum fun j _ => by simpa using term j (γ j * δ⁻¹) fun g a b z m _ => H _ g a (mem_iUnion_of_mem j b) z m
  obtain ⟨j, i⟩ := mem_iUnion.1 (a g m)
  refine ⟨j, Finset.mem_univ j, ⟨m, mem_inv_smul_set_iff.2 i⟩, ?_⟩
  obtain ⟨t, i, l⟩ := S' (j, δ)
  refine (l.mono le_top s fun _ _ => le_rfl).tri ?_
  rw [← t.sum_erase_add _ i, add_sub_assoc, map_smul, ← smul_sub]
  refine .add (.sum fun ⟨j', δ'⟩ ne => term j' δ' fun g m m' z i o => (Finset.ne_of_mem_erase ne ?_).elim) (.integral ?_ hx.1)
  · obtain rfl := mul_inv_eq_one.1 (disj (δ' * δ⁻¹) _ (a g m.1) _ (b z i) (mem_iUnion_of_mem j' (by simpa [mul_assoc])) (by simpa [smul_smul]))
    rw [dB.eq (not_disjoint_iff.2 ⟨_, m', mem_inv_smul_set_iff.1 m.2⟩)]
  have M := L.measurable_smul (mB j) (L.toG δ)⁻¹
  refine .tri (ψ := L.root (fun z => f (L.toSL δ • z)) k (L.act (δ⁻¹ * γ j) T)) (.symm ?_) ?_
  · rw [eq]; generalize L.root _ k _ = ψ
    have := congr($(only_union (L := L) M M.compl disjoint_compl_right) ψ)
    rw [union_compl_self, only_univ] at this
    rw [show ψ - _ = _ from sub_eq_of_eq_add' this, Fun.le_only M.compl, inter_assoc, inter_compl_self, inter_empty]; exact .empty_left
  rw [← map_sub]
  refine (h.pull _).le p ((sec.invariant _).mono (fun g m => ?_) (fun z m => ⟨s m, ?_⟩) fun _ _ => le_rfl) fun z m => deep _ z (cut.subset _ (b z m))
  · rw [map_mul, map_inv, mul_smul]; exact smul_set_mono (wB j) m.1.2
  have : f (L.toSL (γ j) • (L.toSL (δ⁻¹ * γ j))⁻¹ • z) ≠ 0 := by simpa [smul_smul] using b z m
  exact mem_smul_set_iff_inv_smul_mem.2 (sub _ (cut.subset _ this) (int j _ this).le)

end SteinbergForms.Leaf.Bumps

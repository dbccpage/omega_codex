import Gln.GaussianModel.SteinbergForms.Leaf.Hartogs.Main
import Gln.GaussianModel.SteinbergForms.Leaf.Weight.VerticalDivisors

noncomputable section
namespace SteinbergForms.Filling.Stokes
open GaussianFoundations Maass RankTwoForms MeasureTheory MulOpposite Set SteinbergForms.Leaf SteinbergForms.Leaf.Setting
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Half (Cl)
open scoped NNReal Pointwise
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {n : ℕ} [NeZero n] {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L : Setting K n Γ G} {U V Ω : Set (Pt n)} {Z Z' : Set G} {v w : Pt n → ℝ≥0} {lab : Pt n → Set G} {S φ : L.Fun}

theorem exists_patch (h : Affinoid V) (ψ χ : L.Fun) (w) : ∃ φ : L.Fun, (φ - ψ).IsBoundedByPow univ V w ∧ (φ - χ).IsBoundedByPow univ Vᶜ w := by
  obtain ⟨s, f⟩ := h.fixes.exists
  have row {V : Set (Pt n)} (f : s.Fixes (· ∈ V)) : IsRow s fun (_ : σ) (_ : Unit) => V.indicator (1 : Pt n → Cl) :=
    ⟨.of_forall fun _ _ => (Stage.Analytic.of_polys (one_mem _)).indicator_mem f, 1, .of_forall fun _ _ z => by by_cases z ∈ V <;> simp [*]⟩
  have le {V : Set (Pt n)} (f : s.Fixes (· ∈ V)) (φ : L.Fun) : (L.mul (fun _ => V.indicator 1) φ).IsBoundedByPow univ Vᶜ w :=
    let ⟨_, b⟩ := φ.exists_le
    ((b.mono inter_subset_left (subset_univ Vᶜ) fun _ _ => le_rfl).mul (v := 0) (row f) (by simp +contextual)).mono inter_subset_left le_rfl (by simp)
  have g : s.Fixes (· ∈ Vᶜ) := fun _ _ _ c => congrArg Not (f c)
  have e : L.mul (fun _ => V.indicator 1) (ψ - χ) + L.mul (fun _ => Vᶜ.indicator 1) (ψ - χ) = ψ - χ := by
    rw [← LinearMap.add_apply, ← mul_fun_add (row f) (row g), show (fun _ : σ => V.indicator (1 : Pt n → Cl)) + (fun _ => Vᶜ.indicator 1) = 1 from
      funext fun _ => indicator_self_add_compl V (1 : Pt n → Cl)]; simp
  exact ⟨χ + L.mul (fun _ => V.indicator 1) (ψ - χ), by convert (le g (ψ - χ)).neg using 1; exacts [by rw [eq_sub_of_add_eq e]; abel, by simp],
    by simpa using le f (ψ - χ)⟩

omit [NeZero n] in
theorem le_of_cover {t : Finset (Set (Pt n))} (c : Ω ⊆ ⋃₀ t) (h : ∀ V ∈ t, φ.IsBoundedByPow Z (Ω ∩ V) w) : φ.IsBoundedByPow Z Ω w := by
  induction t using Finset.cons_induction generalizing Ω with
  | empty => exact Fun.IsBoundedByPow.empty.mono inter_subset_left (by simpa using c) fun _ _ => le_rfl
  | cons V t _ k =>
    rw [Finset.forall_mem_cons] at h
    exact inter_union_sdiff Ω V ▸ h.1.union (k (by simpa using c) fun U m => (h.2 U m).mono inter_subset_left (by grind) fun _ _ => le_rfl)

variable (lab v w) in
def Keeps (V : Set (Pt n)) (Z : Set G) : Prop := MeasurableSet Z ∧ ∀ z ∈ V, v z ≤ w z ∨ lab z = Z

omit [NeZero n] [Group G] [TopologicalSpace G] in
theorem Keeps.subset (h : Keeps v w lab V Z) (l : U ⊆ V) : Keeps v w lab U Z := ⟨h.1, fun z m => h.2 z (l m)⟩

theorem exists_kept (b : S.IsBoundedByPow univ Ω v) (t : Finset (Set (Pt n))) (h : ∀ V ∈ t, Affinoid V ∧ ∃ Z, Keeps v w lab V Z) :
    ∃ φ : L.Fun, ∀ V ⊆ Ω, V ⊆ ⋃₀ t → ∀ Z, Keeps v w lab V Z → (φ - L.only Z S).IsBoundedByPow univ V w := by
  induction t using Finset.cons_induction with
  | empty => exact ⟨0, fun _ _ c _ _ => Fun.IsBoundedByPow.empty.mono inter_subset_left (by simpa using c) fun _ _ => le_rfl⟩
  | cons U t _ k =>
    obtain ⟨⟨a, Z, z⟩, h⟩ := (Finset.forall_mem_cons ..).1 h
    obtain ⟨χ, k⟩ := k h
    obtain ⟨φ, x, y⟩ := exists_patch a (L.only Z S) χ w
    refine ⟨φ, fun V l c Z' z' => inter_union_sdiff V U ▸ .union ?_ ?_⟩
    · replace x := x.mono inter_subset_left (inter_subset_right (s := V)) fun _ _ => le_rfl
      obtain rfl | e := eq_or_ne Z Z'; · exact x
      replace b : S.IsBoundedByPow univ (V ∩ U) w := b.mono inter_subset_left (inter_subset_left.trans l) fun p m => by grind [z.2 p m.2, z'.2 p m.1]
      simpa using x.add ((b.only z.1).sub (b.only z'.1))
    · simpa using (y.mono inter_subset_left (sdiff_subset_compl V U) fun _ _ => le_rfl).add
        (k _ (sdiff_subset.trans l) (by simpa using c) _ (z'.subset sdiff_subset))

theorem exists_cut {t : Finset (Set (Pt n))} (c : Ω ⊆ ⋃₀ t) (k : ∀ V ∈ t, Affinoid V ∧ ∃ Z, Keeps v w lab V Z)
    (inv : ∀ γ, ∀ z ∈ Ω, v (L.toSL γ • z) = v z ∧ w (L.toSL γ • z) = w z ∧ lab (L.toSL γ • z) = L.toG γ • lab z)
    (b : S.IsBoundedByPow univ Ω v) (i : S.Invariant Ω w) (a : ∀ V ⊆ Ω, Affinoid V → S.Near V w) :
    ∃ φ : L.Fun, φ.Invariant Ω w ∧ φ.LocallyNear Ω w ∧ ∀ V ⊆ Ω, ∀ Z, Keeps v w lab V Z → (φ - L.only Z S).IsBoundedByPow univ V w := by
  obtain ⟨φ, f⟩ := exists_kept b t k
  replace f V (l : V ⊆ Ω) := f V l (l.trans c)
  refine ⟨φ, fun γ => le_of_cover (inter_subset_left.trans c) fun V m => ?_, fun Y y e => ?_, f⟩
  · obtain ⟨Z, z⟩ := (k V m).2
    let X := Ω ∩ L.toSL γ • Ω ∩ V
    have sub : (L.toSL γ)⁻¹ • X ⊆ Ω := subset_smul_set_iff.1 fun _ m => m.1.2
    have x := (f _ sub ((L.toG γ)⁻¹ • Z) ⟨L.measurable_smul z.1 _, fun p m => by
      simpa only [inv γ p (sub m), eq_inv_smul_iff] using z.2 _ (mem_inv_smul_set_iff.1 m).2⟩).act γ
    rw [map_sub, ← Module.End.mul_apply, act_only _ (L.measurable_smul z.1 _), smul_inv_smul, smul_inv_smul] at x
    convert ((x.mono (w := w) (by simp) le_rfl fun p m => by simpa using (inv γ _ (sub (smul_mem_smul_set m))).2.1.ge).add
      (((i γ).only z.1).mono inter_subset_left inter_subset_left fun _ _ => le_rfl)).sub
      ((f X (fun _ m => m.1.1) Z (z.subset inter_subset_right)).mono (subset_univ _) le_rfl fun _ _ => le_rfl) using 1
    simp
  · classical
    refine ⟨t.image (Y ∩ ·), fun z m => let ⟨V, i, j⟩ := c (y m); ⟨_, Finset.mem_image_of_mem _ i, m, j⟩, Finset.forall_mem_image.2 fun V m => ?_⟩
    obtain ⟨o, Z, z⟩ := k V m
    have j := (inter_subset_left (t := V)).trans y
    exact ⟨e.inter o, by simpa using (f _ j Z (z.subset inter_subset_right)).near.add ((a _ j (e.inter o)).only z.1)⟩

end SteinbergForms.Filling.Stokes

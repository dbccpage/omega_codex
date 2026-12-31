import Gln.GaussianModel.SteinbergRankThree.Lamination.PoincareSeries.LineBundleAction
import Gln.GaussianModel.SteinbergRankThree.Lamination.PoincareSeries.SchwarzLemma

noncomputable section

namespace SteinbergRankThree.Lam

open GaussianFoundations Maass RankTwoForms Half Filter MeasureTheory Cuts
open scoped NNReal Pointwise

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P Γ H : Type} [Leaf P] [TopologicalSpace H]
  [MeasureSpace H] {ρ τ : σ → H → P → ℝ≥0} [Group Γ] [MulAction Γ P] [MulAction Γ H] [X : IsLamination P Γ H] {j : Cocycle σ P Γ}

namespace Label

variable {L : Label K P Γ H} {s : L.Fun} {Z : Set H}

theorem le_of_schwarz (h : s ∈ L.sections j) (w : IsSchwarz ρ) (k : j.Keeps ρ) (w' : IsMetric τ) (b : L.Le s (τ * ρ)) {F : Set (H × P)} {R}
    (u : F ⊆ L.window ×ˢ region P R) (c : ∀ g z, ∃ γ : Γ, (γ • g, γ • z) ∈ F) (l : ∀ᶠ i in σ.𝒰, ∀ p ∈ F, τ i p.1 p.2 ≤ 1) : L.Le s ρ := by
  classical
  lamination_instances P Γ H
  refine ⟨b.1, ((w.leOver_inf L.toCuts).and b.eventually).exists.imp fun 𝕜 ⟨inf, b⟩ => .of_regions fun R' ε p => ?_⟩
  have (S : Finset Γ) : ∃ μ, IsMetric μ ∧ L.LeOver 𝕜 s (μ * ρ) ∧ ∀ γ ∈ S, ∀ i g z, γ • g ∈ L.window → μ i g z ≤ τ i (γ • g) (γ • z) := by
    induction S using Finset.induction with
    | empty => exact ⟨τ, w', b, by simp⟩
    | insert γ S _ ih =>
      obtain ⟨μ, m, a, l⟩ := ih
      have o := L.measurable_smul_window γ⁻¹
      have n := IsMetric.ite o (w'.smul γ) w'
      refine ⟨_, m.inf n, inf s μ _ m n a (.of_cover (F := {γ⁻¹ • L.window, (γ⁻¹ • L.window)ᶜ}) (Z := fun Z => Z) (by simp [o]) (by simp [em]) ?_),
        Finset.forall_mem_insert .. |>.2 ⟨fun i g z x => inf_le_of_right_le (by simp [Set.mem_inv_smul_set_iff, x]),
          fun γ x i g z y => inf_le_of_left_le (l γ x i g z y)⟩⟩
      simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq, ← (mem_sections.1 h).2]
      refine ⟨leOver_act b (w'.1.mul w.1) fun _ => (k γ⁻¹).mono fun i k g _ x z _ => ?_, b.only o.compl fun _ => .of_forall (by simp +contextual)⟩
      simp only [Cocycle.translate, Pi.mul_apply, mul_left_comm ‖_‖₊, k]; simp [Set.mem_smul_set_iff_inv_smul_mem.2 x]
  obtain ⟨μ, -, a, m⟩ := this (X.proper (R ⊔ R') L.bounded).toFinset
  refine ⟨_, a, l.mono fun i l g x z r => mul_le_mul_left ?_ _⟩
  obtain ⟨γ, c⟩ := c g z
  exact (m γ ((Set.Finite.mem_toFinset _).2 ⟨⟨g, subset_closure x, subset_closure (u c).1⟩, z, region_mono le_sup_right r,
    region_mono le_sup_left (u c).2⟩) i g z (u c).1).trans ((l _ c).trans (one_le_size.2 p.le))

theorem le_of_fundamental_nef (h : s ∈ L.sections j) (w : IsNef ρ) (k : j.Keeps ρ) (w' : IsMetric τ) (b : L.Le s (τ * ρ)) {F : Set (H × P)} {R}
    (u : F ⊆ L.window ×ˢ region P R) (c : ∀ g z, ∃ γ : Γ, (γ • g, γ • z) ∈ F) (l : ∀ᶠ i in σ.𝒰, ∀ p ∈ F, τ i p.1 p.2 ≤ 1) :
    L.Le s ρ := le_of_schwarz h w.isSchwarz k w' b u c l

theorem le_of_fundamental (h : s ∈ L.sections j) (w : IsMetric ρ) (k : j.Keeps ρ) (w' : IsWeight τ) (b : L.Le s τ) {F : Set (H × P)} {R}
    (u : F ⊆ L.window ×ˢ region P R) (c : ∀ g z, ∃ γ : Γ, (γ • g, γ • z) ∈ F) (l : ∀ᶠ i in σ.𝒰, ∀ p ∈ F, τ i p.1 p.2 ≤ ρ i p.1 p.2) :
    L.Le s ρ := by
  lamination_instances P Γ H
  exact le_of_schwarz h w.isSchwarz k ((IsMetric.const one_pos).sup_right (w'.div w))
    (b.mono fun R => (w.eventually_pos R L.bounded).mono fun i p g x z r => (div_le_iff₀ (p g (subset_closure x) z r)).1 le_sup_right) u c
    (l.mono fun i l p m => sup_le le_rfl (div_le_one_of_le₀ (l p m) zero_le))

theorem mem_T_of_schwarz (h : s ∈ L.sections j) (w : IsSchwarz ρ) (k : j.Keeps ρ) (w' : IsMetric τ) (b : L.Le s (τ * ρ)) : s ∈ L.T j ρ := by
  lamination_instances P Γ H
  obtain ⟨R, c⟩ := X.cocompact L.isOpen_window L.nonempty
  obtain ⟨t, l⟩ := (w'.1.eventually_le R L.bounded).exists
  exact (mem_T w.1).2 ⟨h, t, le_of_schwarz h (w.mul_left (.size t)) (k.mul_left (.const _)) (w'.div (.size t))
    (b.trans fun i g z => by simp [← mul_assoc]) subset_rfl c (l.mono fun i l p m => div_le_one_of_le₀ (l _ (subset_closure m.1) _ m.2) zero_le)⟩

theorem mem_T_of_le (h : s ∈ L.sections j) (w : IsNef ρ) (k : j.Keeps ρ) (w' : IsMetric τ) (b : L.Le s (τ * ρ)) : s ∈ L.T j ρ :=
  mem_T_of_schwarz h w.isSchwarz k w' b

theorem exists_le_of_mem (h : s ∈ L.sections j) (w : IsMetric ρ) (k : j.Keeps ρ) : ∃ t, L.Le s fun i g z => size t i * ρ i g z := by
  lamination_instances P Γ H
  obtain ⟨c, b⟩ := exists_le (mem_sections.1 h).1
  exact ((mem_T w.1).1 (mem_T_of_schwarz h w.isSchwarz k ((isMetric_stair c).div w)
    (b.mono fun R => (w.eventually_pos R L.bounded).mono fun i p g x z r => (div_le_iff₀ (p g (subset_closure x) z r)).1 le_rfl))).2

theorem T_eq_sections (w : IsMetric ρ) (k : j.Keeps ρ) : L.T j ρ = L.sections j :=
  le_antisymm inf_le_left fun _ h => (mem_T w.1).2 ⟨h, exists_le_of_mem h w k⟩

theorem eq_zero_of_only (h : s ∈ L.sections j) (o : IsOpen Z) (n : (Z ∩ L.window).Nonempty) (e : L.only Z s = 0) : s = 0 := by
  lamination_instances P Γ H
  ext1 z
  have o' := o.inter L.isOpen_window
  obtain ⟨R, c⟩ := X.cocompact o' n
  obtain ⟨F, l⟩ := L.bounded.elim_finite_subcover _ (fun γ : Γ => o'.smul γ⁻¹) fun g _ =>
    Set.mem_iUnion.2 ((c g z).imp fun γ h => Set.mem_inv_smul_set_iff.2 h.1)
  congr 1
  refine (Le.of_cover (F := F) (mem_sections.1 h).1 (fun γ _ => (o'.smul γ⁻¹).measurableSet) (fun g x => by simpa using l (subset_closure x))
    fun γ _ => ?_).eq_zero
  rw [← act_only_of_mem h _ o'.measurableSet Set.inter_subset_right, Set.inter_comm, ← only_only L.measurable_window o.measurableSet, e]
  simpa using Le.zero

variable (L) in
theorem exists_region_controls (o : IsOpen Z) (n : (Z ∩ L.window).Nonempty) : ∃ R, ∀ (j : Cocycle σ P Γ) (ρ τ : σ → H → P → ℝ≥0),
    IsMetric ρ → j.Keeps ρ → IsWeight τ → (∀ᶠ i in σ.𝒰, ∀ g ∈ Z ∩ L.window, ∀ z ∈ region P R, τ i g z ≤ ρ i g z) →
      ∀ s ∈ L.sections j, L.Le (L.only Z s) τ → L.Le s ρ := by
  classical
  lamination_instances P Γ H
  refine (X.cocompact (o.inter L.isOpen_window) n).imp fun R c j ρ τ w k w' l s h a => ?_
  obtain ⟨t, b⟩ := exists_le (mem_sections.1 h).1
  have m := o.measurableSet
  refine le_of_fundamental h w k (.ite m w' (isMetric_stair t).1) (.of_cover (F := {Z, Zᶜ}) (Z := fun Z => Z) b.1 (by simp [m]) (by simp [em]) ?_)
    (Set.prod_mono_left Set.inter_subset_right) c (l.mono fun i l p x => by simpa [x.1.1] using l _ x.1 _ x.2)
  simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
  refine ⟨?_, b.only m.compl fun _ => .of_forall (by simp +contextual)⟩
  nth_rw 1 [← Set.inter_self Z, ← only_only m m]
  exact a.only m fun _ => .of_forall (by simp +contextual)

variable (L) in
theorem exists_bdd_controls (w : IsMetric ρ) (k : j.Keeps ρ) (o : IsOpen Z) (n : (Z ∩ L.window).Nonempty) :
    ∃ R C, ∀ s ∈ L.sections j, ∀ t, L.Bdd R t (L.only Z s) → L.Le s fun i g z => size (t + C) i * ρ i g z := by
  lamination_instances P Γ H
  obtain ⟨R, c⟩ := L.exists_region_controls o n
  obtain ⟨a, l⟩ := (w.eventually_ge R L.bounded).exists
  refine ⟨R + 1, -a, fun s h t b => ?_⟩
  choose u b' using (L.only Z s).exists_bdd
  refine c j _ _ ((IsMetric.size _).mul w) (k.mul_left (.const _)) (isMetric_stair fun r => if r ≤ R then t else u (r + 1)).1
    (l.mono fun i l g x z r => ?_) s h ⟨by simp [only_only .univ o.measurableSet], ⊥, leOver_stair fun r => ?_⟩
  · grw [← l g (subset_closure x.2) z r]; simp [stair, level_le, r, ← size_add]
  · split_ifs; exacts [b.mono (by omega) le_rfl, b' _]

variable (L) in
theorem exists_jets_control (w : IsMetric ρ) (k : j.Keeps ρ) (o : IsOpen Z) (n : (Z ∩ L.window).Nonempty) : ∃ (S : Finset P) (C : ℝ),
    ∀ s ∈ L.sections j, ∀ t : ℝ, (∀ z ∈ S, ‖L.cut Z * s z‖ ≤ (ℓ : ℝ) ^ t) → L.Le s fun i g z => size (t + C) i * ρ i g z := by
  lamination_instances P Γ H
  obtain ⟨R, a, c⟩ := L.exists_bdd_controls w k o n
  obtain ⟨R', r⟩ := exists_region (denseRange_coord (P := P)).nonempty.some
  obtain ⟨b, u⟩ := (w.1.eventually_le (R ⊔ R' + 1) L.bounded).exists
  obtain ⟨S, d, -, e⟩ := L.exists_jets (region_mono (le_sup_right (a := R)) r) (a + b + 1)
  refine ⟨S, d - b, fun s h t l => ?_⟩
  obtain ⟨t', x⟩ := exists_le_of_mem h w k
  obtain ⟨m, y⟩ := exists_nat_ge (t' - (t + (d - b)))
  induction m generalizing t' with
  | zero => exact x.trans fun i g z => mul_le_mul_left (size_mono (by simpa using y)) _
  | succ m ih =>
    rcases le_total t' (t + (d - b)) with v | v
    · exact x.trans fun i g z => mul_le_mul_left (size_mono v) _
    refine ih _ (c s h _ ((e _ (t' + b) ((x.only o.measurableSet fun _ => .of_forall fun _ _ _ _ _ => le_rfl).bdd (u.mono fun i u g x z r => ?_))
      fun z m => ?_).mono le_sup_left le_rfl)) (by push_cast at y; linarith)
    · grw [u g (subset_closure x) z r, size_add]
    · rw [only_apply]; exact (l z m).trans (Real.rpow_le_rpow_of_exponent_le (mod_cast one_lt_ell.le) (by linarith))

end Label

end SteinbergRankThree.Lam

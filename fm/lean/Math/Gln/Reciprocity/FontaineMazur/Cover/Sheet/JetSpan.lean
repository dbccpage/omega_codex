import Gln.Reciprocity.FontaineMazur.Cover.Sheet.RationalFamily

noncomputable section

open MeasureTheory Real Set Filter Topology MetricLattice

namespace FontaineMazurTheory.Cover.Sheet

variable {Λ : DepthSpace} {P : PrimeDepths Λ} {E W T : Bundle Λ}

variable {ι : Type*} {s : Finset ι} (t : Tensor E W T)

section

variable {δ : Λ} {R R' : E.Sub} {Z : T.Lat}

theorem SpansMod.relVal_red_left_le {F : ι → W.Sub} {η : ℝ} (span : SpansMod δ s F η) (hδ : 0 ≤ δ) (le : R' ≤ R)
    (hZ : (t.left R').red δ ≤ Z) : relVal ((t.left R).red δ) Z ≤
    (val R - val R') * η + ∑ i ∈ s, relVal ((t.left R ⊓ t.right (F i)).red δ) Z := by
  have ends : -δ +ᵥ W.o ≤ W.o := Bundle.Lat.neg_vadd_le hδ _
  obtain ⟨Y, mem, ge, sum⟩ : ∃ Y ∈ Icc (-δ +ᵥ W.o) W.o, (∀ i ∈ s, (F i).red δ ≤ Y) ∧
      relVal ((t.left R).red δ ⊓ t.lat E.o Y) Z ≤ ∑ i ∈ s, relVal ((t.left R ⊓ t.right (F i)).red δ) Z := by
    clear span
    induction s using Finset.cons_induction with
    | empty =>
      exact ⟨_, ⟨le_rfl, ends⟩, by simp, relVal_nonpos_iff.2 (inf_le_right.trans
        (by simpa using (Bundle.Sub.le_red δ _).trans hZ))⟩
    | cons i s _ ih =>
      obtain ⟨Y, mem, ge, sum⟩ := ih
      have mem' := (F i).red_mem_Icc hδ
      refine ⟨(F i).red δ ⊔ Y, ⟨mem.1.trans le_sup_right, sup_le mem'.2 mem.2⟩,
        (Finset.forall_mem_cons _ _).2 ⟨le_sup_left, fun j hj => (ge j hj).trans le_sup_right⟩, ?_⟩
      rw [Finset.sum_cons, t.lat_sup, (t.distributes_red mem' mem R).inf_sup, t.red_inf hδ, t.red_right]
      have := relVal_inf_add_relVal_sup_le ((t.left R).red δ ⊓ t.lat E.o ((F i).red δ)) Z ((t.left R).red δ ⊓ t.lat E.o Y) Z
      rw [sup_idem] at this
      exact ((le_add_of_nonneg_left (relVal_nonneg _ _)).trans this).trans (add_le_add_right sum _)
  have h := t.relVal_red_inf_lat ⟨ends, le_rfl⟩ mem le
  rw [t.lat_o, inf_eq_left.2 (Bundle.Sub.red_le_o hδ _), ← relVal_inf_eq_of_le le_rfl,
    sup_inf_assoc_of_le _ (Bundle.Sub.red_mono (OrderHomClass.mono t.left le) δ), sup_comm, inf_comm] at h
  refine (relVal_triangle _ _ _).trans (add_le_add (h.trans_le ?_) ((relVal_sup_eq_of_le hZ _).trans_le sum))
  exact mul_le_mul_of_nonneg_left (span Y mem.1 ge) (sub_nonneg.2 (val_mono le))

theorem relVal_slab_le (le : R' ≤ R) (Γ : T.Sub) (F : W.Sub) : relVal (t.left R ⊓ t.right F) (Γ ⊔ t.left R') ≤
    (val R - val R') * val F + relVal (Γ ⊓ t.left R) (t.left R' ⊔ t.right F) -
      (relVal Γ (t.left R') - relVal Γ (t.left R)) := by
  have le' := OrderHomClass.mono t.left le
  have h₁ := val_sub_val (t.left R ⊓ t.right F ⊔ t.left R') (Γ ⊓ t.left R ⊔ t.left R')
  rw [relVal_sup_eq_of_le le_sup_right, relVal_sup_eq_of_le le_sup_right] at h₁
  have h₂ : relVal (Γ ⊓ t.left R) (t.left R ⊓ t.right F ⊔ t.left R') = relVal (Γ ⊓ t.left R) (t.left R' ⊔ t.right F) := by
    rw [inf_sup_assoc_of_le _ le', inf_comm (t.left R), relVal_inf_eq_of_le inf_le_right, sup_comm]
  have h₃ := val_sup_add_val_inf (t.left R ⊓ t.right F) (t.left R')
  have h₄ := val_sup_add_val_inf (Γ ⊓ t.left R) (t.left R')
  rw [inf_right_comm, inf_eq_right.2 le', t.val_inf, t.val_inf] at h₃
  rw [inf_assoc, inf_eq_right.2 le'] at h₄
  have h₅ := relVal_mono (le_refl (t.left R ⊓ t.right F)) (sup_le_sup_right (inf_le_left : Γ ⊓ t.left R ≤ Γ) (t.left R'))
  rw [relVal.eq_1 Γ, relVal.eq_1 Γ]
  linarith

theorem relVal_red_le_of_sup (hδ : 0 ≤ δ) {A B : T.Sub} (hA : A.red δ ≤ Z) (hB : B.red δ ≤ Z) (U : T.Sub) :
    relVal (U.red δ) Z ≤ size δ * relVal U (A ⊔ B) + contact δ A B :=
  (relVal_triangle _ _ _).trans (add_le_add (lengthMod_le hδ U (A ⊔ B))
    ((relVal_mono le_rfl (sup_le hA hB)).trans (relVal_red_sup hδ A B).le))

theorem relVal_le_relVal_sup_add (A B Z : T.Lat) : relVal A Z ≤ relVal A (B ⊔ Z) + relVal B Z :=
  (relVal_triangle A (B ⊔ Z) Z).trans_eq (by rw [relVal_sup_eq_of_le le_rfl])

end

theorem eventually_spans_jets [IsSpace W] {X : Scales ℕ} [X.IsFar] {d ε δ b : ℝ} {p : ℕ} {S : (Pt OneSheet → ℝ) → E.Sub}
    {F : Pt OneSheet → ℝ} {Y : ι → (X.farBundle W).Sub} {fibre : ι → ℝ → W.Sub} {Γ : ι → T.Sub}
    (hS : IsWeakCurve P.line d S) (hF : IsBump F) (hδ : 0 ≤ δ) (hε : 0 < ε)
    (hY : ∀ i ∈ s, NearlyRational X P ε (Y i) (fibre i)) (tight : ∀ i ∈ s, IsTight P (fun D => t.left (S D)) (Γ i))
    (rank : ∀ i ∈ s, X.farRank d S t (Γ i) (Y i) + 4 * ε ≤ b)
    (span : ∀ u v, SpansMod ((δ * exp u) • P p) s (fibre · v) (ε * size ((δ * exp u) • P p))) :
    ∀ η > 0, ∀ᶠ u in atTop, ∀ Z, (∀ i ∈ s, (Γ i).red ((δ * exp u) • P p) ≤ Z) →
      (t.left (S (left (.central u) F))).red ((δ * exp u) • P p) ≤ Z → relVal T.o Z ≤ size ((δ * exp u) • P p) *
        (∑ i ∈ s, ((val (Y i) + b) * (deg F / d) - relVal (Γ i) (t.left (S (left (.central u) F)))) + ε * (deg F / d)) +
        η * exp u := by
  have hd := hS.pos
  apply hF.thin_induction
  · refine fun η pos => .of_forall fun u Z _ le => ?_
    rw [left_zero, hS.map_zero, TopHomClass.map_top] at le ⊢
    rw [Bundle.Sub.red_top (far_prime_nonneg P p hδ u)] at le
    simpa [relVal_eq_zero_iff.2 le, relVal_eq_zero_iff.2 le_top] using (mul_pos pos (exp_pos u)).le
  filter_upwards [thin_isBump, (eventually_all_finset s).2 fun i _ => hS.eventually_relVal_le_farRank t (Γ i) (Y i) hε]
    with ψ hψ lead L x hL _ _ ih η pos
  obtain ⟨η', pos', small⟩ := exists_pos_mul_lt pos (s.card + 1)
  filter_upwards [ih η' pos', (eventually_all_finset s).2 fun i hi =>
    (tight i hi).eventually_contact_le (hS.tensorLeft t) (hL.add (hψ.left x)).isDivisor p hδ pos'] with u ih apart Z hΓ hZ
  have nonneg := far_prime_nonneg P p hδ u
  have span := span u (Pt.central u * x).u
  have lead := fun i hi => lead i hi _ (hL.left (.central u)).isDivisor (.central u * x) _ _ ((hY i hi).specialises _)
  have le := hS.add_le_left (hL.left (.central u)).isDivisor (hψ.left (.central u * x)).isDivisor
  have dim := hS.relVal_add_le (hL.left (.central u)).isDivisor (hψ.left (.central u * x)).isDivisor
  have thick : 0 ≤ deg ψ / d := div_nonneg hψ.isDivisor.deg_nonneg hd.le
  rw [relVal_of_ge le, deg_left, ← le_div_iff₀' hd] at dim
  rw [left_add, left_left] at apart hZ ⊢
  rw [hL.deg_add (hψ.left x), deg_left, add_div]
  generalize (δ * exp u) • P p = Δ at nonneg span ih apart hΓ hZ ⊢
  generalize S (left (.central u) L + left (.central u * x) ψ) = R' at lead le dim apart hZ ⊢
  generalize S (left (.central u) L) = R at lead le dim ih
  generalize (Pt.central u * x).u = v at lead span
  have hΔ := size_nonneg nonneg
  have each : ∀ i ∈ s, relVal ((t.left R ⊓ t.right (fibre i v)).red Δ) Z +
      size Δ * ((val (Y i) + b) * (deg L / d) - relVal (Γ i) (t.left R)) ≤
      size Δ * ((val (Y i) + b) * (deg L / d + deg ψ / d) - relVal (Γ i) (t.left R')) + η' * exp u := fun i hi => by
    linear_combination relVal_red_le_of_sup nonneg (hΓ i hi) hZ (t.left R ⊓ t.right (fibre i v)) + apart i hi +
      size Δ * (relVal_slab_le t le (Γ i) (fibre i v) + lead i hi +
        mul_le_mul_of_nonneg_right dim (CompleteMetricLattice.val_nonneg (fibre i v)) +
        (deg ψ / d) * (rank i hi + (abs_le.1 ((hY i hi).val_sub v)).2))
  have sum := Finset.sum_le_sum each
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at sum
  linear_combination relVal_le_relVal_sup_add T.o ((t.left R).red Δ) Z + span.relVal_red_left_le t nonneg le hZ + sum +
    ih ((t.left R).red Δ ⊔ Z) (fun i hi => (hΓ i hi).trans le_sup_right) le_sup_left + (ε * size Δ) * dim + exp u * small.le

end FontaineMazurTheory.Cover.Sheet

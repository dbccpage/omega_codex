import Gln.GaussianModel.Foundations.Motives.Readings.Defs

noncomputable section
namespace GaussianFoundations.Motives
open Set Function MeasureTheory ProbabilityTheory
variable {I A B α β : Type} {S T : Finset I} {k f g : (I → A) → α} {k' : (I → A) → β} {p q : (I → A) → Prop} {n n' : ℕ} {γ : Gate I A}

theorem restrict_eq_iff_eqOn {x y : I → A} : T.restrict x = T.restrict y ↔ EqOn x y T := by simp [funext_iff, EqOn]
@[simp] theorem restrict_update [DecidableEq I] (x : I → A) (z) : T.restrict (updateFinset x T z) = z := by ext; simp [updateFinset]
@[simp] theorem update_update [DecidableEq I] (x : I → A) (z w) : updateFinset (updateFinset x T z) T w = updateFinset x T w := by
  ext; simp +contextual [updateFinset]

theorem dependsOn_digits (T : Finset I) : DependsOn (T.restrict : (I → A) → _) T := fun _ _ e => restrict_eq_iff_eqOn.2 e

section
variable {S T : Set I}

theorem dependsOn_map (h : DependsOn k S) (F : α → β) : DependsOn (fun x => F (k x)) S := fun _ _ e => congrArg F (h e)
theorem dependsOn_pair (h : DependsOn k S) (h' : DependsOn k' S) : DependsOn (fun x => (k x, k' x)) S := fun _ _ e => Prod.ext (h e) (h' e)

theorem dependsOn_union (h : DependsOn k S) (h' : DependsOn k' T) : DependsOn (fun x => (k x, k' x)) (S ∪ T) :=
  dependsOn_pair (h.mono subset_union_left) (h'.mono subset_union_right)

theorem dependsOn_inter (h : DependsOn k S) (h' : DependsOn k T) : DependsOn k (S ∩ T) := fun x y e => by
  classical
  exact (h (S.piecewise_eqOn x y)).symm.trans (h' fun i m => by by_cases s : i ∈ S <;> simp [s, m, e i])

theorem GateOn.dependsOn {γ} (g : GateOn T γ) (h : DependsOn k T) : DependsOn (fun x => k (γ x)) T := fun _ _ e => h (g.reads e)

theorem GateOn.fix {γ} (g : GateOn T γ) (h : DependsOn k S) (d : Disjoint S T) (x) : k (γ x) = k x :=
  h fun i m => g.writes x i (d.notMem_of_mem_left m)

end

theorem Gate.exists_finset (γ : Gate I A) : ∃ T : Finset I, GateOn T γ.1 := let ⟨_, f, h⟩ := γ.2; ⟨f.toFinset, by simpa⟩

namespace Finitary

theorem const (a : α) : Finitary fun _ : I → A => a := ⟨∅, fun _ _ _ => rfl⟩
theorem digit (i : I) : Finitary fun x : I → A => x i := ⟨{i}, fun _ _ e => e i (by simp)⟩
theorem digits (T : Finset I) : Finitary (T.restrict : (I → A) → _) := ⟨T, dependsOn_digits T⟩
theorem of_factors (h : Finitary k) (e : k'.FactorsThrough k) : Finitary k' := h.imp fun _ d _ _ s => e (d s)
theorem map (h : Finitary k) (F : α → β) : Finitary fun x => F (k x) := h.imp fun _ d => dependsOn_map d F

theorem pair (h : Finitary k) (h' : Finitary k') : Finitary fun x => (k x, k' x) := by
  classical
  obtain ⟨⟨S, s⟩, T, t⟩ := And.intro h h'
  exact ⟨S ∪ T, by simpa using dependsOn_union s t⟩

theorem exists_dependsOn_and_gateOn (h : Finitary k) (γ : Gate I A) : ∃ T : Finset I, DependsOn k T ∧ GateOn T γ.1 := by
  classical
  obtain ⟨⟨S, s⟩, T, t⟩ := And.intro h (Gate.exists_finset γ)
  exact ⟨S ∪ T, s.mono (by simp), t.mono (by simp)⟩

theorem gate (h : Finitary k) (γ : Gate I A) : Finitary fun x => k (γ.1 x) := (h.exists_dependsOn_and_gateOn γ).imp fun _ h => h.2.dependsOn h.1

theorem exists_subset (h : Finitary k) {S : Set I} (s : DependsOn k S) : ∃ T : Finset I, ↑T ⊆ S ∧ DependsOn k T :=
  let ⟨T, t⟩ := h; ⟨(T.finite_toSet.inter_of_left S).toFinset, by simp, by simpa using dependsOn_inter t s⟩

theorem finite_range (h : Finitary k) [Finite A] : (range k).Finite := by
  classical
  obtain ⟨T, t⟩ := h
  obtain _ | ⟨⟨o⟩⟩ := isEmpty_or_nonempty (I → A); · exact toFinite _
  exact (Set.finite_range fun z => k (updateFinset o T z)).subset
    (range_subset_iff.2 fun x => ⟨T.restrict x, t fun i (m : i ∈ T) => by simp [updateFinset, m]⟩)

end Finitary

section
variable [DecidableEq I]

def Gate.ofPerm (T : Finset I) : Equiv.Perm (T → A) →* Gate I A :=
  let F : Equiv.Perm (T → A) →* Function.End (I → A) := ⟨⟨fun σ x => updateFinset x T (σ (T.restrict x)),
    funext fun x => show _ = x by simp⟩, fun σ τ => funext fun x => show _ = updateFinset _ T _ by simp⟩
  F.toHomPerm.codRestrict _ fun σ => ⟨T, T.finite_toSet, fun _ _ m => dite_eq_right m, fun e i m =>
    (dite_eq_left m).trans (.trans (by rw [restrict_eq_iff_eqOn.2 e]) (dite_eq_left m).symm)⟩

theorem Gate.ofPerm_apply (σ) (x : I → A) : (Gate.ofPerm T σ).1 x = updateFinset x T (σ (T.restrict x)) := rfl
@[simp] theorem Gate.restrict_ofPerm (σ) (x : I → A) : T.restrict ((Gate.ofPerm T σ).1 x) = σ (T.restrict x) := by simp [ofPerm_apply]

theorem Gate.ofPerm_on (σ : Equiv.Perm (T → A)) : GateOn T (Gate.ofPerm T σ).1 :=
  ⟨fun _ _ m => dite_eq_right m, by simp [← restrict_eq_iff_eqOn]⟩

theorem GateOn.exists_perm [Finite A] [Nonempty A] (h : GateOn T γ.1) : ∃ σ, Gate.ofPerm T σ = γ := by
  inhabit A
  have i : Injective fun z => T.restrict (γ.1 (updateFinset default T z)) := fun a b e => by
    simpa using restrict_eq_iff_eqOn.2 (h.eqOn.1 (restrict_eq_iff_eqOn.1 e))
  refine ⟨.ofBijective _ i.bijective_of_finite, ?_⟩
  ext x j; by_cases m : j ∈ T
  · exact (dite_eq_left m).trans (h.reads (x := updateFinset default T (T.restrict x)) (y := x) (fun i m => dite_eq_left m) m)
  · exact (dite_eq_right m).trans (h.writes x j m).symm

end

variable [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]

instance : IsProbabilityMeasure (unif : Measure (I → A)) := by unfold unif; infer_instance

theorem Finitary.measurable [MeasurableSpace α] (h : Finitary k) : Measurable k := by
  obtain ⟨T, t⟩ := h
  have : Nonempty α := .map k inferInstance
  obtain ⟨F, e⟩ := (factorsThrough_iff (f := T.restrict) k).1 fun _ _ e => t (restrict_eq_iff_eqOn.1 e)
  exact e ▸ (measurable_of_finite F).comp T.measurable_restrict

theorem Finitary.measurableSet (h : Finitary p) : MeasurableSet {x | p x} := h.measurable.setOf

theorem Finitary.integrable {k : (I → A) → ℝ} (h : Finitary k) : Integrable k unif :=
  let ⟨C, b⟩ := (h.map (‖·‖)).finite_range.bddAbove
  .of_bound h.measurable.aestronglyMeasurable C (.of_forall fun x => b ⟨x, rfl⟩)

theorem unif_eq_card [DecidableEq I] (h : DependsOn p T) (o : I → A) :
    unif.real {x | p x} = Nat.card {z // p (updateFinset o T z)} * (Fintype.card A : ℝ)⁻¹ ^ T.card := by
  classical
  have e : {x | p x} = T.restrict ⁻¹' ↑({z | p (updateFinset o T z)} : Finset _) := by
    ext x; simpa using h (y := updateFinset o T (T.restrict x)) fun i (m : i ∈ T) => by simp [updateFinset, m]
  rw [e, ← map_measureReal_apply T.measurable_restrict .of_discrete, unif, Measure.infinitePi_map_restrict, ← sum_measureReal_singleton]
  simp [measureReal_def, uniformOn_univ, Fintype.card_subtype]

theorem unif_real_comp_gate (h : Finitary p) (γ : Gate I A) : unif.real {x | p (γ.1 x)} = unif.real {x | p x} := by
  classical
  inhabit A
  obtain ⟨T, d, g⟩ := h.exists_dependsOn_and_gateOn γ
  rw [unif_eq_card d default, unif_eq_card (g.dependsOn d) default]
  obtain ⟨σ, rfl⟩ := g.exists_perm
  congr 2; exact Nat.card_congr (σ.subtypeEquiv fun z => by simp [Gate.ofPerm_apply])

theorem exists_gate_of_law_eq (h : DependsOn f T) (h' : DependsOn g T) (e : ∀ a, unif.real {x | f x = a} = unif.real {x | g x = a}) :
    ∃ γ : Gate I A, GateOn T γ.1 ∧ ∀ x, f (γ.1 x) = g x := by
  classical
  inhabit A
  have c a : Nonempty ({z // g (updateFinset default T z) = a} ≃ {z // f (updateFinset default T z) = a}) := by
    have := e a
    rw [unif_eq_card (dependsOn_map h (· = a)) default, unif_eq_card (dependsOn_map h' (· = a)) default] at this
    exact Finite.card_eq.1 (Nat.cast_injective (mul_right_cancel₀ (by positivity) this.symm))
  refine ⟨_, Gate.ofPerm_on (.ofFiberEquiv fun a => (c a).some), fun x => ?_⟩
  refine .trans (h ?_) ((Equiv.ofFiberEquiv_map (fun a => (c a).some) (T.restrict x)).trans (h' fun i m => dite_eq_left m))
  exact restrict_eq_iff_eqOn.1 (by simp)

theorem exists_gateOn_of_exists_gate (h : DependsOn f T) (h' : DependsOn g T) (e : ∀ x, f (γ.1 x) = g x) :
    ∃ γ : Gate I A, GateOn T γ.1 ∧ ∀ x, f (γ.1 x) = g x :=
  exists_gate_of_law_eq h h' fun a => by simp only [← e]; exact (unif_real_comp_gate ⟨T, dependsOn_map h (· = a)⟩ γ).symm

theorem unif_and (h : DependsOn p S) (h' : DependsOn q T) (d : Disjoint S T) :
    unif.real {x | p x ∧ q x} = unif.real {x | p x} * unif.real {x | q x} := by
  obtain ⟨P, rfl⟩ := (factorsThrough_iff (f := S.restrict) p).1 fun _ _ e => h (restrict_eq_iff_eqOn.1 e)
  obtain ⟨Q, rfl⟩ := (factorsThrough_iff (f := T.restrict) q).1 fun _ _ e => h' (restrict_eq_iff_eqOn.1 e)
  have i : iIndepFun (fun i (x : I → A) => x i) unif := iIndepFun_infinitePi (X := fun _ a => a) fun _ => measurable_id
  simp only [measureReal_def, ← ENNReal.toReal_mul]; congr 1
  exact (i.indepFun_finset S T d measurable_pi_apply).measure_inter_preimage_eq_mul {z | P z} {z | Q z} .of_discrete .of_discrete

theorem Finitary.integral_eq (h : Finitary k) {s : Finset α} (m : ∀ x, k x ∈ s) (F : α → ℝ) :
    ∫ x, F (k x) ∂unif = ∑ a ∈ s, unif.real {x | k x = a} * F a := by
  classical
  have M a := (h.map (· = a)).measurableSet
  simp only [← smul_eq_mul, ← integral_indicator_const _ (M _)]
  rw [← integral_finsetSum _ fun a _ => (integrable_const _).indicator (M a)]; simp [indicator_apply, m]

theorem Finitary.sum_unif (h : Finitary k) {s : Finset α} (m : ∀ x, k x ∈ s) : ∑ a ∈ s, unif.real {x | k x = a} = 1 := by
  simpa using (h.integral_eq m fun _ => 1).symm

namespace Reads

omit [Nonempty A] [MeasurableSingletonClass A] in
theorem congr (h : Reads k n) (e : ∀ x y, k' x = k' y ↔ k x = k y) : Reads k' n :=
  ⟨h.finitary.of_factors fun _ _ => (e ..).2, by simpa only [e] using h.fibre⟩

theorem gate (h : Reads k n) (γ : Gate I A) : Reads (fun x => k (γ.1 x)) n :=
  ⟨h.finitary.gate γ, fun x => (unif_real_comp_gate (h.finitary.map (· = k (γ.1 x))) γ).trans (h.fibre _)⟩

theorem digits (T : Finset I) : Reads (T.restrict : (I → A) → _) T.card := ⟨.digits T, fun x => by
  classical
  rw [unif_eq_card (dependsOn_map (dependsOn_digits T) (· = T.restrict x)) x]; simp⟩

theorem of_digits (e : ∀ x y, k x = k y ↔ EqOn x y T) : Reads k T.card := (digits T).congr (by simp [e, restrict_eq_iff_eqOn])

theorem of_iff_gate_eqOn (e : ∀ x y, k x = k y ↔ EqOn (γ.1 x) (γ.1 y) T) : Reads k T.card :=
  ((digits T).gate γ).congr (by simp [e, restrict_eq_iff_eqOn])

theorem pair (h : Reads k n) (h' : Reads k' n') {S : Set I} (s : DependsOn k S) (t : DependsOn k' Sᶜ) :
    Reads (fun x => (k x, k' x)) (n + n') := ⟨h.finitary.pair h'.finitary, fun x => by
  obtain ⟨⟨T, l, d⟩, T', l', d'⟩ := And.intro (h.finitary.exists_subset s) (h'.finitary.exists_subset t)
  simp only [Prod.mk.injEq]
  rw [unif_and (dependsOn_map d (· = k x)) (dependsOn_map d' (· = k' x)) (Finset.disjoint_coe.1 (disjoint_compl_right.mono l l')),
    h.fibre, h'.fibre, pow_add]⟩

theorem card_range (h : Reads k n) : Nat.card (range k) = Fintype.card A ^ n := by
  have e := h.finitary.sum_unif (s := h.finitary.finite_range.toFinset) (by simp)
  rw [Finset.sum_eq_card_nsmul (b := (Fintype.card A : ℝ)⁻¹ ^ n) (by simp [h.fibre]), nsmul_eq_mul, inv_pow, mul_inv_eq_one₀ (by positivity)] at e
  rw [Nat.card_eq_card_finite_toFinset h.finitary.finite_range]; exact_mod_cast e

theorem law [Finite α] (h : Reads k n) (c : Nat.card α = Fintype.card A ^ n) (a) : unif.real {x | k x = a} = (Fintype.card A : ℝ)⁻¹ ^ n := by
  obtain ⟨x, rfl⟩ := range_eq_univ.1 ((eq_univ_iff_ncard (range k)).2 (h.card_range.trans c.symm)) a
  exact h.fibre x

theorem exists_register_labelling (h : Reads k T.card) : ∃ f : (I → A) → T → A, ∀ x y, f x = f y ↔ k x = k y := by
  have := h.finitary.finite_range.to_subtype
  obtain ⟨e⟩ : Nonempty (range k ≃ (T → A)) := Finite.card_eq.1 (h.card_range.trans (by simp [Nat.card_fun]))
  exact ⟨fun x => e ⟨k x, x, rfl⟩, fun _ _ => e.injective.eq_iff.trans Subtype.ext_iff⟩

theorem exists_chart_on (h : Reads k S.card) (d : DependsOn k T) (l : S ⊆ T) :
    ∃ γ : Gate I A, GateOn T γ.1 ∧ ∀ x y, k x = k y ↔ EqOn (γ.1 x) (γ.1 y) S := by
  obtain ⟨f, e⟩ := h.exists_register_labelling
  have c : Nat.card (S → A) = Fintype.card A ^ S.card := by simp [Nat.card_fun]
  obtain ⟨γ, o, E⟩ := exists_gate_of_law_eq (g := f) ((dependsOn_digits S).mono l) (fun _ _ s => (e ..).2 (d s)) fun a => by
    rw [(digits S).law c, (h.congr e).law c]
  exact ⟨γ, o, by simp [← restrict_eq_iff_eqOn, E, e]⟩

theorem exists_chart₂ (h : Reads k S.card) (h' : Reads k' T.card) (H : Reads (fun x => (k x, k' x)) (S.card + T.card)) (d : Disjoint S T) :
    ∃ γ : Gate I A, ∀ x y, (k x = k y ↔ EqOn (γ.1 x) (γ.1 y) S) ∧ (k' x = k' y ↔ EqOn (γ.1 x) (γ.1 y) T) := by
  obtain ⟨⟨f, e⟩, f', e'⟩ := And.intro h.exists_register_labelling h'.exists_register_labelling
  have c : Nat.card ((S → A) × (T → A)) = Fintype.card A ^ (S.card + T.card) := by simp [Nat.card_fun, pow_add]
  have r := H.congr (k' := fun x => (f x, f' x)) (by simp [e, e'])
  have r' := (digits (A := A) S).pair (digits T) (dependsOn_digits S) ((dependsOn_digits T).mono (Finset.disjoint_coe.2 d).subset_compl_left)
  obtain ⟨U, u⟩ := r'.finitary.pair r.finitary
  obtain ⟨γ, -, E⟩ := exists_gate_of_law_eq (dependsOn_map u Prod.fst) (dependsOn_map u Prod.snd) fun a => (r'.law c a).trans (r.law c a).symm
  simp only [Prod.mk.injEq] at E
  exact ⟨γ, by simp [← restrict_eq_iff_eqOn, E, e, e']⟩

variable [Nontrivial A]

theorem le (h : Reads k n) (h' : Reads k' n') (e : k.FactorsThrough k') : n ≤ n' := by
  inhabit A
  have : unif.real {y | k' y = k' default} ≤ unif.real {y | k y = k default} := measureReal_mono fun _ m => e m
  rwa [h.fibre, h'.fibre, pow_le_pow_iff_right_of_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ (mod_cast Fintype.one_lt_card))] at this

theorem le_card (h : Reads k n) (d : DependsOn k T) : n ≤ T.card := h.le (digits T) fun _ _ e => d (restrict_eq_iff_eqOn.1 e)

theorem exists_chart (h : Reads k n) (d : DependsOn k T) :
    ∃ (γ : Gate I A) (S : Finset I), GateOn T γ.1 ∧ S ⊆ T ∧ S.card = n ∧ ∀ x y, k x = k y ↔ EqOn (γ.1 x) (γ.1 y) S := by
  obtain ⟨S, l, rfl⟩ := T.exists_subset_card_eq (h.le_card d)
  obtain ⟨γ, o, e⟩ := h.exists_chart_on d l
  exact ⟨γ, S, o, l, rfl, e⟩

theorem exists_nested (h : Reads k n) (h' : Reads k' n') (f : k.FactorsThrough k') : ∃ (γ : Gate I A) (S T : Finset I), S ⊆ T ∧
    S.card = n ∧ T.card = n' ∧ ∀ x y, (k x = k y ↔ EqOn (γ.1 x) (γ.1 y) S) ∧ (k' x = k' y ↔ EqOn (γ.1 x) (γ.1 y) T) := by
  obtain ⟨γ, T, -, -, c, e⟩ := h'.exists_chart h'.finitary.choose_spec
  obtain ⟨δ, S, o, l, c', e'⟩ := (h.gate γ⁻¹).exists_chart (T := T) fun x y s => f ((e ..).2 (by simpa [EqOn] using s))
  exact ⟨δ * γ, S, T, l, c', c, fun x y => ⟨by simpa using e' (γ.1 x) (γ.1 y), (e x y).trans o.eqOn.symm⟩⟩

end Reads
end GaussianFoundations.Motives

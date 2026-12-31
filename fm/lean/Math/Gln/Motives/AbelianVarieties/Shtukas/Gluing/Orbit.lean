import Gln.Motives.AbelianVarieties.Shtukas.Basic.AnchoredPlaces
import Gln.Motives.AbelianVarieties.Shtukas.Galois.AlgebraicPrimes

noncomputable section
namespace ShtukaTheory.Gluing
open MeasureTheory Finset
open scoped Pointwise

variable (W : HeightedPlaceSystem) {G : Subgroup GalQ} {B : Type} [MulAction G B]

theorem measurableSet_anchor (p : ℕ) {S : Set GalQ} (h : MeasurableSet S) :
    MeasurableSet {ω | W.char ω = p ∧ W.anchor ω ∈ S} := W.law.measurable ((measurableSet_singleton p).prod h)

theorem volume_anchor {p : ℕ} (hp : p.Prime) {S : Set GalQ} (h : MeasurableSet S) :
    volume {ω | W.char ω = p ∧ W.anchor ω ∈ S} = haar S := by
  refine (W.law.measure_preimage ((measurableSet_singleton p).prod h).nullMeasurableSet).trans ?_
  rw [Measure.prod_prod, countPrimes, Measure.restrict_eq_self _ (by simp [hp])]
  simp

theorem volume_mover {v : Spot} (hp : v.p.Prime) {S : Set GalQ} (h : MeasurableSet S) :
    volume {ω | W.char ω = v.p ∧ W.mover v ω ∈ S} = haar S :=
  (volume_anchor W hp (measurable_mul_const v.g⁻¹ h)).trans (measure_preimage_mul_right _ _ _)

def HoldsOnMeasureAtLeast (P : W.Place → Prop) (x : ℝ) : Prop := ∃ E, MeasurableSet E ∧ x ≤ volume.real E ∧ ∀ ω ∈ E, P ω

variable (G) in
def stab (b : B) : Subgroup GalQ := (MulAction.stabilizer G b).map G.subtype

variable (G) in
def into (b : B) (T : Set B) : Set GalQ := {g | ∃ σ : G, σ • b ∈ T ∧ ↑σ = g}

theorem isOpen_into {b : B} (h : IsOpen (stab G b : Set GalQ)) (T : Set B) : IsOpen (into G b T) := by
  refine isOpen_iff_forall_mem_open.2 ?_
  rintro _ ⟨σ, m, rfl⟩
  refine ⟨σ.1 • (stab G b : Set GalQ), ?_, h.smul _, 1, one_mem _, mul_one _⟩
  rintro _ ⟨_, ⟨τ, e, rfl⟩, rfl⟩
  exact ⟨σ * τ, by rwa [mul_smul, show τ • b = b from e], rfl⟩

theorem haar_into_le {b : B} (h : IsOpen (stab G b : Set GalQ)) (T : Finset B) :
    haar.real (into G b T) ≤ T.card * ((stab G b).index : ℝ)⁻¹ := by
  have : into G b T ⊆ ⋃ t ∈ T, into G b {t} := fun g ⟨σ, m, e⟩ => Set.mem_biUnion m ⟨σ, rfl, e⟩
  refine (measureReal_mono this (measure_ne_top _ _)).trans <| (measureReal_biUnion_finset_le _ _).trans ?_
  rw [← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun t _ => ?_
  rcases (into G b {t}).eq_empty_or_nonempty with e | ⟨_, σ, m, -⟩
  · simp [e]
  rw [← haar_subgroup h, measureReal_def _ (stab G b : Set GalQ), ← measure_preimage_mul haar σ.1⁻¹]
  refine measureReal_mono ?_
  rintro _ ⟨τ, m', rfl⟩
  exact ⟨σ⁻¹ * τ, by simpa [mul_smul, inv_smul_eq_iff] using m'.trans m.symm, rfl⟩

theorem exists_weight_bound₂ {κ : Type} {Q : Finset κ} (ne : Q.Nonempty) {v : κ → Spot} {π : κ → B} {A : κ → Set W.Place}
    {Z : Finset B} {h : B → ℝ} {c : ℝ} (op : ∀ b : B, IsOpen (stab G b : Set GalQ))
    (prime : ∀ k ∈ Q, (v k).p.Prime) (inj : Set.InjOn (fun k => (v k).p) Q) (mA : ∀ k ∈ Q, MeasurableSet (A k))
    (sub : ∀ k ∈ Q, ∀ ω ∈ A k, W.char ω = (v k).p ∧ W.mover (v k) ω ∈ G) (big : ∀ k ∈ Q, 2 * c ≤ volume.real (A k))
    (mem : ∀ k ∈ Q, ∀ σ : G, σ • π k ∈ Z) (pos : ∀ b, 0 ≤ h b) (sum : ∑ b ∈ Z, h b ≤ Q.card * c) :
    ∃ k ∈ Q, c ≤ haar.real (into G (π k)
      {b | HoldsOnMeasureAtLeast W (fun ω => ∃ k ∈ Q, ω ∈ A k ∧ W.mover (v k) ω ∈ into G (π k) {b}) (h b)}) := by
  classical
  set H := {b | HoldsOnMeasureAtLeast W (fun ω => ∃ k ∈ Q, ω ∈ A k ∧ W.mover (v k) ω ∈ into G (π k) {b}) (h b)}
  let C (k) (T : Set B) := {ω | W.char ω = (v k).p ∧ W.mover (v k) ω ∈ into G (π k) T}
  have mC (k T) : MeasurableSet (C k T) :=
    measurableSet_anchor W _ (measurable_mul_const (v k).g⁻¹ (isOpen_into (op _) T).measurableSet)
  have vC (k) (hk : k ∈ Q) (T) : volume (C k T) = haar (into G (π k) T) :=
    volume_mover W (prime k hk) (isOpen_into (op _) T).measurableSet
  have fin (k) (hk : k ∈ Q) (T) : volume (C k T) ≠ ⊤ := vC k hk T ▸ measure_ne_top _ _
  have fin' (k) (hk : k ∈ Q) (T) : volume (A k ∩ C k T) ≠ ⊤ := measure_ne_top_of_subset Set.inter_subset_right (fin k hk T)
  have light (b) (hb : b ∉ H) : ∑ k ∈ Q, volume.real (A k ∩ C k {b}) ≤ h b := by
    rw [← measureReal_biUnion_finset ?_ (fun k hk => (mA k hk).inter (mC _ _)) fun k hk => fin' k hk _]
    · refine le_of_not_ge fun le => hb ⟨_, Q.measurableSet_biUnion fun k hk => (mA k hk).inter (mC _ _), le, fun ω m => ?_⟩
      obtain ⟨k, hk, a, b⟩ := Set.mem_iUnion₂.1 m
      exact ⟨k, hk, a, b.2⟩
    · exact fun k hk l hl n => Set.disjoint_left.2 fun ω a b => n (inj hk hl (a.2.1.symm.trans b.2.1))
  obtain ⟨k, hk, le⟩ : ∃ k ∈ Q, ∑ b ∈ Z with b ∉ H, volume.real (A k ∩ C k {b}) ≤ c := by
    refine exists_le_of_sum_le ne ?_
    rw [sum_comm, sum_const, nsmul_eq_mul]
    exact (sum_le_sum fun b hb => light b (mem_filter.1 hb).2).trans <|
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun b _ _ => pos b).trans sum
  refine ⟨k, hk, ?_⟩
  have cover : A k ⊆ C k H ∪ ⋃ b ∈ Z.filter (· ∉ H), A k ∩ C k {b} := fun ω m => by
    obtain ⟨e, g⟩ := sub k hk ω m
    by_cases hb : (⟨_, g⟩ : G) • π k ∈ H
    · exact .inl ⟨e, _, hb, rfl⟩
    · exact .inr (Set.mem_biUnion (mem_filter.2 ⟨mem k hk ⟨_, g⟩, hb⟩) ⟨m, e, ⟨_, g⟩, rfl, rfl⟩)
  have h1 := (measureReal_mono (μ := volume) cover (measure_union_ne_top (fin k hk _)
    (measure_biUnion_ne_top (Finset.finite_toSet _) fun b _ => fin' k hk _))).trans (measureReal_union_le _ _)
  have h2 := measureReal_biUnion_finset_le (μ := volume) (Z.filter (· ∉ H)) fun b => A k ∩ C k {b}
  have h3 : volume.real (C k H) = haar.real (into G (π k) H) := congrArg ENNReal.toReal (vC k hk H)
  linarith [big k hk]

theorem exists_linked {α : ℕ} (hα : α.Prime) {Z₀ : Finset B} {Rel : AlgebraicPrime → B → B → Prop} {b : B}
    (op : ∀ b : B, IsOpen (stab G b : Set GalQ))
    (equi : ∀ (σ : G) v b b₀, Rel v b b₀ → Rel (σ.1 • v) (σ • b) (σ • b₀))
    (ex : ∀ v : AlgebraicPrime, v.p = α → ∃ b₀ ∈ Z₀, Rel v b b₀) :
    ∃ b₀ ∈ Z₀, (∃ v, Rel v b b₀) ∧ ∀ σ : G, HoldsOnMeasureAtLeast W (fun ω => Rel (W.pri ω) (σ • b) (σ • b₀)) (Z₀.card : ℝ)⁻¹ := by
  let S (b₀ : B) := {τ : GalQ | Rel (τ • AlgebraicPrime.base α) b b₀}
  have bp : (AlgebraicPrime.base α).p = α := AlgebraicPrime.base_p (.inr hα)
  have ne : Z₀.Nonempty := let ⟨b₀, m, _⟩ := ex _ bp; ⟨b₀, m⟩
  have pos : (0 : ℝ) < Z₀.card := Nat.cast_pos.2 ne.card_pos
  obtain ⟨b₀, m, le⟩ : ∃ b₀ ∈ Z₀, (Z₀.card : ℝ)⁻¹ ≤ haar.real (S b₀) := by
    refine exists_le_of_sum_le ne (le_trans ?_ (measureReal_biUnion_finset_le _ _))
    rw [Set.eq_univ_of_forall (s := ⋃ b₀ ∈ Z₀, S b₀) fun τ =>
      let ⟨b₀, m, r⟩ := ex (τ • AlgebraicPrime.base α) bp; Set.mem_biUnion m r]
    simp [pos.ne']
  have oS : IsOpen (S b₀) := by
    refine isOpen_iff_forall_mem_open.2 fun τ r => ⟨(· * τ⁻¹) ⁻¹' (stab G b ∩ stab G b₀), ?_,
      ((op b).inter (op b₀)).preimage (by fun_prop), by simp⟩
    rintro g ⟨⟨σ, e, q⟩, σ', e', q'⟩
    obtain rfl : σ = σ' := Subtype.ext (q.trans q'.symm)
    have := equi σ _ _ _ r
    rwa [show σ • b = b from e, show σ • b₀ = b₀ from e', ← mul_smul, show σ.1 = g * τ⁻¹ from q,
      inv_mul_cancel_right] at this
  obtain ⟨τ, r⟩ := nonempty_of_measureReal_ne_zero ((inv_pos.2 pos).trans_le le).ne'
  refine ⟨b₀, m, ⟨_, r⟩, fun σ => ?_⟩
  have mS := measurable_const_mul σ.1⁻¹ oS.measurableSet
  refine ⟨_, measurableSet_anchor W α mS, ?_, fun ω ⟨e, r⟩ => ?_⟩
  · rwa [measureReal_def, volume_anchor W hα mS, measure_preimage_mul]
  · have := equi σ _ _ _ r
    rwa [← mul_smul, mul_inv_cancel_left, ← e] at this

end ShtukaTheory.Gluing

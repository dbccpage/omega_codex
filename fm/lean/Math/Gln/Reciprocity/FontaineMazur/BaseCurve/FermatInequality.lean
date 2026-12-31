import Gln.Reciprocity.FontaineMazur.BaseCurve.SlabDepth

noncomputable section

open MeasureTheory Real Set Filter Topology MetricLattice

namespace FontaineMazurTheory.BaseCurve

open Weil Bundle

variable {Λ : DepthSpace} {E : Bundle Λ} {δ δ₀ ϖ : Λ}

section Chain

variable {X₀ X X' T : E.Sub} {c c' : ℝ}

def spare (δ₀ : Λ) (X T : E.Sub) : ℝ := (X ⊔ T).deg + (X ⊓ T).deg - X.deg - T.deg - contact δ₀ X T

theorem spare_add_contact_le (apart : δ ⊓ δ₀ = 0) (hX : X.FinDeg) (hX' : X'.FinDeg) (hT : T.FinDeg)
    (le : X' ≤ X) (le' : X ≤ X' ⊔ T) : spare δ₀ X T + contact δ X' (X ⊓ T) ≤ spare δ₀ X' T := by
  have h := liouville hX' (hX.inf hT) (add_nonneg (Depth.nonneg_left apart) (Depth.nonneg_right apart))
  have e : X' ⊔ X ⊓ T = X := by rw [inf_comm, ← sup_inf_assoc_of_le _ le, inf_of_le_right le']
  have e' : X ⊔ T = X' ⊔ T := le_antisymm (sup_le le' le_sup_right) (sup_le_sup_right le _)
  rw [contact_add apart, e, ← inf_assoc, inf_of_le_left le] at h
  rw [spare, spare, e']
  linarith [contact_le_add_inf (Depth.nonneg_right apart) le T]

def Spares (δ₀ : Λ) (X₀ T X : E.Sub) (c : ℝ) : Prop :=
  (X, c) ∈ closure {q : E.Sub × ℝ | q.1.FinDeg ∧ X₀ ≤ q.1 ∧ q.1 ≤ X₀ ⊔ T ∧ q.2 ≤ spare δ₀ q.1 T}

theorem spares_start (hδ : 0 ≤ δ₀) (h₀ : X₀.FinDeg) (hT : T.FinDeg) : Spares δ₀ X₀ T (X₀ ⊔ T) 0 :=
  subset_closure ⟨h₀.sup hT, le_sup_left, le_rfl, by unfold spare; linarith [liouville (h₀.sup hT) hT hδ]⟩

theorem Spares.le (h : Spares δ₀ X₀ T X c) (hδ : 0 ≤ δ₀) (h₀ : X₀.FinDeg) (hT : T.FinDeg) : c ≤ spare δ₀ X₀ T := by
  refine closure_minimal (t := {q : E.Sub × ℝ | q.2 ≤ spare δ₀ X₀ T}) ?_ (isClosed_le continuous_snd continuous_const) h
  refine fun q ⟨fin, l, l', hq⟩ => hq.trans ?_
  simpa using spare_add_contact_le (inf_of_le_left hδ) fin h₀ hT l l'

theorem Spares.step (h : Spares δ₀ X₀ T X c) (apart : δ ⊓ δ₀ = 0) (h₀ : X₀.FinDeg) (hT : T.FinDeg)
    (l : X₀ ≤ X') (l' : X' ≤ X) (hc : c' ≤ c + contact δ X' (X ⊓ T)) : Spares δ₀ X₀ T X' c' := by
  let f (q : E.Sub × ℝ) (Z : E.Sub) : E.Sub × ℝ :=
    (Z ⊓ q.1 ⊔ X₀, q.2 + contact δ (Z ⊓ q.1 ⊔ X₀) (q.1 ⊓ T) - (c + contact δ X' (X ⊓ T) - c'))
  have e : (X', c') = f (X, c) X' := by simp [f, inf_of_le_left l', sup_of_le_left l]
  rw [Spares, e]
  refine map_mem_closure₂ (by unfold f Function.uncurry; fun_prop) h (E.dense_finDeg X') ?_
  rintro q ⟨fin, q₁, q₂, hq⟩ Z (hZ : Z.FinDeg)
  have le : Z ⊓ q.1 ⊔ X₀ ≤ q.1 := sup_le inf_le_right q₁
  refine ⟨(hZ.inf fin).sup h₀, le_sup_right, le.trans q₂, ?_⟩
  dsimp only [f]
  linarith [spare_add_contact_le apart fin ((hZ.inf fin).sup h₀) hT le (q₂.trans (sup_le_sup_right le_sup_right _))]

end Chain

variable {S : (ℝ → ℝ) → E.Sub} {G A B g ψ : ℝ → ℝ} {K : Set ℝ}

theorem IsSlab.integrable_mul {x η : ℝ} (h : IsSlab x η ψ) (hg : Continuous g) : Integrable fun u => g u * ψ u := by
  refine (h.1.2.integrableOn.continuousOn_mul hg.continuousOn (isCompact_closedBall x η)).integrable_of_forall_notMem_eq_zero
    fun u hu => ?_
  rw [le_antisymm (not_lt.1 (mt (h.near u) hu)) (h.1.apply_nonneg u), mul_zero]

theorem disjoint_of_le {A' : ℝ → ℝ} (disj : ∀ u, A u = 0 ∨ B u = 0) (h : 0 ≤ A') (le : A' ≤ A) (u : ℝ) :
    A' u = 0 ∨ B u = 0 := (disj u).imp_left fun e => le_antisymm (e ▸ le u) (h u)

variable (roch : RochBelow S (G + A + B)) (hG : IsDivisor G) (hA : IsDivisor A) (hB : IsDivisor B)
  (disj : ∀ u, A u = 0 ∨ B u = 0) (hd : deg (G + A + B) ≤ E.dim) (finA : (S (G + A)).FinDeg)
  (finB : (S (G + B)).FinDeg) {C : ℝ} (hC : ∀ u, A u ≤ C)

include roch hG hA hB disj hd finA finB hC

theorem integral_le_spare (hδ₀ : 0 ≤ δ₀) (hK : IsCompact K) (hg : Continuous g)
    (forces : ∀ x ∈ K, ∃ δ, δ ⊓ δ₀ = 0 ∧ g x < size δ ∧ Forces S (G + A) B x δ) :
    ∫ u in K, g u * A u ≤ spare δ₀ (S (G + A)) (S (G + B)) := by
  have key := slab_induction (Good := fun ψ => (Integrable fun u => g u * ψ u) ∧ ∀ A' c, IsDivisor A' → A' + ψ ≤ A →
      Spares δ₀ (S (G + A)) (S (G + B)) (S (G + A')) c →
      Spares δ₀ (S (G + A)) (S (G + B)) (S (G + (A' + ψ))) (c + ∫ u, g u * ψ u)) hK (by simp) ?_ ?_ hA hC
  · have start := spares_start hδ₀ finA finB
    rw [roch.sup_of_disjoint hG hA hB disj le_rfl hd] at start
    have := (key.2 0 0 .zero (by simpa using indicator_le_self' fun u _ => hA.apply_nonneg u) (by simpa)).le hδ₀ finA finB
    simpa only [zero_add, ← indicator_mul_right, integral_indicator hK.measurableSet] using this
  · rintro ψ ψ' hψ hψ' ⟨i, h⟩ ⟨i', h'⟩
    simp only [Pi.add_apply, mul_add]
    refine ⟨i.add i', fun A' c hA' le sp => ?_⟩
    rw [← add_assoc] at le
    rw [integral_add i i', ← add_assoc c, ← add_assoc A']
    exact h' _ _ (hA'.add hψ) le (h _ _ hA' (hψ'.le_add_right.trans le) sp)
  intro x hx
  obtain ⟨δ, apart, lt, f⟩ := forces x hx
  obtain ⟨r, hr, near⟩ := Metric.eventually_nhds_iff.1 (hg.continuousAt.eventually_lt_const lt)
  obtain ⟨η, f, hη, ηr⟩ := (Eventually.and f (Ioo_mem_nhdsGT hr)).exists
  refine ⟨η, hη, fun ψ hψ => ⟨hψ.integrable_mul hg, fun A' c hA' le sp => ?_⟩⟩
  have le' : A' ≤ A := hψ.1.le_add_right.trans le
  have h₁ := hG.add hA'
  have h₂ := h₁.add hψ.1
  have l₂ : G + A' + ψ ≤ G + A := by rw [add_assoc]; gcongr
  have v : ∀ {D}, IsDivisor D → D ≤ G + A → val (S (D + B)) = E.dim - (deg D + deg B) := fun hD l => by
    rw [← hD.deg_add hB]
    exact roch.val_of_le (hD.add hB) (by gcongr) (((hD.add hB).deg_mono ((hG.add hA).add hB) (by gcongr)).trans hd)
  rw [← add_assoc]
  refine sp.step apart finA finB (roch.anti h₂ (hG.add hA) l₂ hB.le_add_right)
    (roch.anti h₁ h₂ hψ.1.le_add_right (l₂.trans hB.le_add_right)) ?_
  rw [roch.inf_of_disjoint hG hA' hB (disjoint_of_le disj hA'.1 le') (by gcongr), contact_comm (Depth.nonneg_left apart),
    contact_of_red_le (f _ ψ h₁ hψ l₂), relVal, inf_comm,
    roch.inf_of_disjoint h₁ hψ.1 hB (disjoint_of_le disj hψ.1.1 (hA'.le_add_left.trans le)) (add_le_add l₂ le_rfl),
    v h₁ (by gcongr), v h₂ l₂, h₁.deg_add hψ.1]
  have : ∫ u, g u * ψ u ≤ size δ * deg ψ := by
    rw [deg, ← integral_const_mul]
    refine integral_mono (hψ.integrable_mul hg) (hψ.1.2.const_mul _) fun u => ?_
    rcases (hψ.1.apply_nonneg u).eq_or_lt with e | pos
    · simp [← e]
    · exact mul_le_mul_of_nonneg_right (near ((hψ.near u pos).trans_lt ηr)).le pos.le
  linarith

theorem fermat_inequality (apart : ϖ ⊓ δ₀ = 0) (hK : IsCompact K) (hg : Continuous g)
    (reach : ∀ x ∈ K, Reach S ϖ (G + A) B x (g x)) :
    (S (G + A)).deg + (S (G + B)).deg + contact δ₀ (S (G + A)) (S (G + B)) + ∫ u in K, g u * A u ≤
      (S G).deg + (S (G + A + B)).deg := by
  have h₀ := Depth.nonneg_right apart
  have : ∫ u in K, g u * A u ≤ spare δ₀ (S (G + A)) (S (G + B)) := by
    have lim : Tendsto (fun ε => (∫ u in K, g u * A u) - ε * ∫ u in K, A u) (𝓝[>] 0) (𝓝 (∫ u in K, g u * A u)) :=
      tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))
    refine le_of_tendsto lim (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) => ?_)
    rw [← integral_const_mul, ← integral_sub (hA.2.integrableOn.continuousOn_mul hg.continuousOn hK)
      (hA.2.integrableOn.const_mul _)]
    simp only [← sub_mul]
    refine integral_le_spare roch hG hA hB disj hd finA finB hC h₀ hK (by fun_prop) fun x hx => ?_
    obtain ⟨δ, C, hC, hδ, le, lt, f⟩ := reach x hx (g x - ε) (by linarith)
    exact ⟨δ, Depth.inf_eq_zero_of_le (Depth.smul_inf_smul_eq_zero apart hC zero_le_one) hδ h₀ le (by simp), lt, f⟩
  rw [spare, roch.sup_of_disjoint hG hA hB disj le_rfl hd, roch.inf_of_disjoint hG hA hB disj le_rfl] at this
  linarith

theorem fermat_inequality_primes {P : PrimeDepths Λ} {b : ℝ} (hb : 0 < b) (rA : Regular A) (rB : Regular B)
    (cont : Continuous B) {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime ∧ FermatBelow (b • P p) p S (G + A + B)) :
    (S (G + A)).deg + (S (G + B)).deg + b * ∑ p ∈ s, primeForm p B A ≤ (S G).deg + (S (G + A + B)).deg := by
  have apart := (P.apart s).smul (f := fun _ => b) fun _ _ => hb.le
  have int := fun p hp => (integrable_primeTerm_mul rB rA (hs p hp).1.two_le).const_mul b
  have lim := (aecover_Icc (μ := volume) (l := atTop) tendsto_neg_atTop_atBot (tendsto_id (α := ℝ))).integral_tendsto_of_countably_generated
    (integrable_finset_sum s int)
  rw [integral_finset_sum s int] at lim
  simp only [integral_const_mul] at lim
  rw [Finset.mul_sum]
  refine le_of_tendsto' (lim.const_add _) fun R => ?_
  have := fermat_inequality roch hG hA hB disj hd finA finB hC (inf_of_le_right apart.sum_nonneg)
    (isCompact_Icc (a := -R) (b := R))
    (continuous_finset_sum s fun p hp => (rB.continuous_primeTerm cont (hs p hp).1.two_le).const_mul b)
    fun x _ => Reach.sum apart fun p hp => (hs p hp).2.reach_primeTerm (hs p hp).1 hb roch rB hB.1 cont
  simpa only [contact_zero, add_zero, Finset.sum_mul, mul_assoc, id] using this

end FontaineMazurTheory.BaseCurve

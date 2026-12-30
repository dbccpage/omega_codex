import Gln.Reciprocity.FontaineMazur.Local.Transport.AlmostEveryPlace
import Gln.Reciprocity.FontaineMazur.Local.Transport.Generic
import Gln.Reciprocity.FontaineMazur.Local.Transport.Comparison
import Gln.Reciprocity.FontaineMazur.Local.Transport.Solutions

noncomputable section

open MeasureTheory Set Real Filter Topology Function NumberField FontaineMazurTheory.Fine
open scoped NNReal

namespace FontaineMazurTheory.Local.Tower

variable {K : Type} [Group K] [TowerGroup K] {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω]
  {Λ : DepthSpace} {G : Ground Λ} [Registers G] {T : Tower K Ω G} {q : ℕ} {v : T.Place} {𝔔 : Ideal (𝓞 Ω)}
  {C A R₀ R : ℕ → Type} [∀ k, AddCommGroup (C k)] [∀ k, Finite (C k)] [∀ k, AddCommGroup (A k)] [∀ k, Finite (A k)]
  [∀ k, AddCommGroup (R₀ k)] [∀ k, Finite (R₀ k)] [∀ k, AddCommGroup (R k)] [∀ k, Finite (R k)]
  [∀ s : Situation T.toSites q, s.scale.Moderate C] [∀ s : Situation T.toSites q, s.scale.Moderate A]
  [∀ s : Situation T.toSites q, s.scale.Moderate R₀] [∀ s : Situation T.toSites q, s.scale.Moderate R]
  {N : ℕ → Level Ω} {M : ℕ → ℝ≥0} {P : Situation T.toSites q → Prop} {ρ : ∀ k, Gal(Ω/ℚ) → A k →+ A k}
  {y : ∀ k, Pt K → G.points.Point (C k × A k)} {B : ∀ k, Pt K → G.points.Point (A k × R₀ k)}
  {Z : ∀ k, Pt K → G.points.Point (A k × R k)}

open Transport

set_option synthInstance.maxSize 4000

omit [∀ s : Situation T.toSites q, s.scale.Moderate C] [∀ s : Situation T.toSites q, s.scale.Moderate R] in
theorem IsPeriod.twisted {s : Situation T.toSites q} (period : T.IsPeriod s ρ 𝔔 y) (box : T.IsBoxFamily s ρ Z)
    (bij : ∀ k γ, Bijective (ρ k γ)) (E : s.Model G) (x : ℕ → Pt K) (le : ∀ k, s.u k ≤ (x k).u) (g : ℕ → T.adicInertia 𝔔) :
    (s.scale.IsCrudeSubgroup₂ fun k => y k (x k * ⟨0, g k⟩)) ∧ (s.scale.IsCrudeSubgroup₂ fun k => Z k (x k * ⟨0, g k⟩)) ∧
    Twisted E (E.group fun k => y k (x k)) (E.group fun k => Z k (x k)) (E.group fun k => y k (x k * ⟨0, g k⟩))
      (E.group fun k => Z k (x k * ⟨0, g k⟩)) :=
  ⟨period.isCrudePeriod _ (by simpa), box.isCrudeBox _ (by simpa), fun k => ρ k (T.gal (g k)),
    ⟨E.map_injective fun _ => (bij ..).1, E.map_surjective fun _ => (bij ..).2⟩,
    period.equivariant x le _ (fun k => (g k).2.2) E, box.equivariant x le _ (fun k => (g k).2.1) E⟩

variable (y B) in
def boxPeriodDim (k : ℕ) (x : ℝ × Λ) : ℝ :=
  max 0 (min (log (Nat.card ((C k × A k) × A k × R₀ k)))
    ((G.pairingAt x.2).pair (G.points.noise (glue (C k) (A k) (R₀ k))) (G.points.sum (y k (.central x.1)) (B k (.central x.1)))))

theorem value_boxPeriodDim {s : Situation T.toSites q} [s.scale.IsCrudeSubgroup₂ fun k => y k (s.point k)]
    [s.scale.IsCrudeSubgroup₂ fun k => B k (s.point k)] (E : s.Model G) : (E.value fun k => boxPeriodDim y B k (s.u k, s.depth k)) =
      E.dim (inBox E (E.group fun k => y k (s.point k)) (E.group fun k => B k (s.point k))) := by
  let f k := (s.pairing G k).pair (G.points.noise (glue (C k) (A k) (R₀ k))) (G.points.sum (y k (s.point k)) (B k (s.point k)))
  have eq (E : s.Model G) : E.value f = E.dim (inBox E (E.group fun k => y k (s.point k)) (E.group fun k => B k (s.point k))) := by
    rw [inBox, ← E.group_sum, E.dim_group_inf_ker]
  have low : s.scale.Small fun k => -f k := Scale.small_of_elements (s.pairing G) fun E => by
    rw [E.value_neg, eq, neg_nonpos]; exact E.dim_nonneg _
  have high : s.scale.Small fun k => f k - log (Nat.card ((C k × A k) × A k × R₀ k)) :=
    Scale.small_of_elements (s.pairing G) fun E => by rw [E.value_sub, eq, sub_nonpos]; exact E.dim_le _
  have clamp (a b : ℝ) : |max 0 (min b a) - a| ≤ max (max (-a) (a - b)) 0 := by grind
  exact (E.value_eq ((low.max high).max (s.scale.small_const 0)) fun k => clamp ..).trans (eq E)

theorem IsCentre.transport' (centre : T.IsCentre q v 𝔔) (conductor : T.rank = 0 ∧ M = 1 ∨ T.LogConductor)
    (bij : ∀ k γ, Bijective (ρ k γ)) (one_le : ∀ k, 1 ≤ M k)
    (hy : T.IsRegularFamily N 1 y) (hB : T.IsRegularFamily N 1 B) (hZ : T.IsRegularFamily N M Z)
    (φ : Fin 2 → ℕ → Pt K) (mem : ∀ i k, φ i k ∈ localSet (T.kernel v)) (nonneg : ∀ i k, 0 ≤ (φ i k).u)
    (far : ∀ i, ∀ᶠ k in atTop, (M k : ℝ) ^ T.rank ^ 2 ≤ (φ i k).freq)
    (period : ∀ s, P s → T.IsPeriod s ρ 𝔔 y) (coarse : ∀ s, P s → T.IsBoxFamily s ρ B)
    (fine : ∀ s, P s → T.IsBoxFamily s ρ Z)
    (lift : ∀ s, P s → ∀ (E : s.Model G) m w₀, (E.pair m w₀ ∈ E.group fun k => B k (s.point k)) →
      ∃ w, E.pair m w ∈ E.group fun k => Z k (s.point k))
    (unique : ∀ s, P s → ∀ (E : s.Model G) i m w, (E.pair 0 m ∈ E.group fun k => y k (s.point k * φ i k)) →
      (E.pair m w ∈ E.group fun k => Z k (s.point k * φ i k)) → m = 0 ∧ w = 0) :
    ∀ᶠ s in T.stable v N P, ∀ (E : s.Model G) (c : E.El C) (m : E.El A) (w₀ : E.El R₀),
      (E.pair c m ∈ E.group fun k => y k (s.point k)) →
      (E.pair m w₀ ∈ E.group fun k => B k (s.point k)) → ∃ w : E.El R, ∀ i, ∃ m' : E.El A,
        (E.pair c m' ∈ E.group fun k => y k (s.point k * φ i k)) ∧
        E.pair m' w ∈ E.group fun k => Z k (s.point k * φ i k) := by
  let test k := G.points.noise (equations (C k) (A k) (R₀ k) (R k))
  obtain ⟨c, compares⟩ := centre.compares conductor one_le (hy.sum hB) ((hy.mono (fun _ => le_rfl) one_le).sum hZ) φ mem nonneg far test
  refine ⟨boxPeriodDim y B, _, fun k _ => ⟨le_max_left .., max_le (log_natCast_nonneg _) (min_le_left ..)⟩,
    fun s => Scale.Moderate.bounded (A := fun k => (C k × A k) × A k × R₀ k), _, compares, fun s s' hs hs' same rel => ?_⟩
  obtain ⟨g, rel⟩ := rel.choice
  obtain ⟨g', rel⟩ := rel.choice
  let system := triple (fun k x => G.points.sum (y k x) (B k x)) fun k x => G.points.sum (y k x) (Z k x)
  let source k := (s'.pairing G k).pair (test k) (system k (s'.u k) 1 1 (g' k 0) (g' k 1) (g' k 2))
  let target k := (s.pairing G k).pair (test k) (system k (s.u k) (φ 0 k) (φ 1 k) (g k 0) (g k 1) (g k 2))
  have principle : s.scale.Small fun k => source k - target k := by
    have : s.scale.Bounded fun k => ‖test k‖ ^ 2 := Scale.Moderate.bounded.mono fun k =>
      (G.points.norm_noise_sq (Traces.isUniform_addMonoidHom (equations (C k) (A k) (R₀ k) (R k)))).trans_le
        (sub_le_self _ (log_natCast_nonneg _))
    exact s.small_of_eventually ((s.scale.short_const c).mul this) (rel.mono fun _ => sub_le_iff_le_add'.2)
  have below : s.scale.Small fun k => boxPeriodDim y B k (s'.u k, s'.depth k) - source k := by
    rw [s.small_iff, ← same, ← s'.small_iff]
    refine Scale.small_of_elements (s'.pairing G) fun E => ?_
    have := (period s' hs').isCrudePeriod s'.point fun _ => le_rfl
    have := (coarse s' hs').isCrudeBox s'.point fun _ => le_rfl
    obtain ⟨_, _, t₀⟩ := (period s' hs').twisted (coarse s' hs') bij E s'.point (fun _ => le_rfl) (g' · 0)
    obtain ⟨_, _, t₁⟩ := (period s' hs').twisted (fine s' hs') bij E s'.point (fun _ => le_rfl) (g' · 1)
    obtain ⟨_, _, t₂⟩ := (period s' hs').twisted (fine s' hs') bij E s'.point (fun _ => le_rfl) (g' · 2)
    rw [E.value_sub, sub_nonpos, value_boxPeriodDim]
    refine (dim_le_solutions t₀ t₁ t₂ (lift s' hs' E)).trans_eq ?_
    rw [solutions, ← E.group_sum, ← E.group_sum, ← E.group_sum, ← E.group_sum, ← E.group_sum, E.dim_group_inf_ker]
    simp only [source, system, triple, mul_one, test]
  have above (E : s.Model G) : E.value target ≤ (E.value fun k => boxPeriodDim y B k (s.u k, s.depth k)) ∧
      ((E.value fun k => boxPeriodDim y B k (s.u k, s.depth k)) ≤ E.value target →
      ∀ (c : E.El C) (m : E.El A) (w₀ : E.El R₀), (E.pair c m ∈ E.group fun k => y k (s.point k)) →
        (E.pair m w₀ ∈ E.group fun k => B k (s.point k)) → ∃ w : E.El R, ∀ i, ∃ m' : E.El A,
        (E.pair c m' ∈ E.group fun k => y k (s.point k * φ i k)) ∧ E.pair m' w ∈ E.group fun k => Z k (s.point k * φ i k)) := by
    have := (period s hs).isCrudePeriod s.point fun _ => le_rfl
    have := (coarse s hs).isCrudeBox s.point fun _ => le_rfl
    have t i := (period s hs).twisted (fine s hs) bij E (fun k => s.point k * φ i k) (by simpa using nonneg i)
    obtain ⟨_, _, t₀⟩ := (period s hs).twisted (coarse s hs) bij E s.point (fun _ => le_rfl) (g · 0)
    obtain ⟨⟨_, _, t₁⟩, _, _, t₂⟩ := t 0 (g · 1), t 1 (g · 2)
    have h := dim_solutions_le t₀ t₁ t₂ (unique s hs E 0) (unique s hs E 1)
    rw [← value_boxPeriodDim, solutions, ← E.group_sum, ← E.group_sum, ← E.group_sum, ← E.group_sum, ← E.group_sum,
      E.dim_group_inf_ker] at h
    simp only [Fin.forall_fin_two]
    exact h
  have chain := below.add principle
  simp only [sub_add_sub_cancel] at chain
  refine ⟨Scale.small_of_elements (s.pairing G) fun E => ?_, fun stable E => (above E).2 ((E.value_le stable).trans (E.value_le chain))⟩
  rw [E.value_sub, sub_nonpos]
  exact (E.value_le chain).trans (above E).1

theorem IsCentre.transport (centre : T.IsCentre q v 𝔔) (conductor : T.LogConductor) :
    type_of% (centre.transport' (N := N) (M := M) (P := P) (ρ := ρ) (y := y) (B := B) (Z := Z) (.inr conductor)) :=
  centre.transport' (.inr conductor)

theorem IsCentre.transport_coarse (centre : T.IsCentre q v 𝔔) (conductor : T.rank = 0 ∨ T.LogConductor)
    (bij : ∀ k γ, Bijective (ρ k γ))
    (hy : T.IsRegularFamily N 1 y) (hB : T.IsRegularFamily N 1 B)
    (φ : ℕ → Pt K) (mem : ∀ k, φ k ∈ localSet (T.kernel v)) (nonneg : ∀ k, 0 ≤ (φ k).u)
    (period : ∀ s, P s → T.IsPeriod s ρ 𝔔 y) (coarse : ∀ s, P s → T.IsBoxFamily s ρ B)
    (unique : ∀ s, P s → ∀ (E : s.Model G) m w, (E.pair 0 m ∈ E.group fun k => y k (s.point k * φ k)) →
      (E.pair m w ∈ E.group fun k => B k (s.point k * φ k)) → m = 0 ∧ w = 0) :
    ∀ᶠ s in T.stable v N P, ∀ (E : s.Model G) (c : E.El C) (m : E.El A) (w₀ : E.El R₀),
      (E.pair c m ∈ E.group fun k => y k (s.point k)) →
      (E.pair m w₀ ∈ E.group fun k => B k (s.point k)) → ∃ (w : E.El R₀) (m' : E.El A),
        (E.pair c m' ∈ E.group fun k => y k (s.point k * φ k)) ∧
        E.pair m' w ∈ E.group fun k => B k (s.point k * φ k) :=
  (centre.transport' (M := 1) (conductor.imp_left (⟨·, rfl⟩)) bij (fun _ => le_rfl) hy hB hB (fun _ => φ) (fun _ => mem) (fun _ => nonneg)
    (fun _ => .of_forall fun k => by simpa [Pt.freq] using nonneg k) period coarse coarse
    (fun _ _ _ _ w h => ⟨w, h⟩) fun s hs E _ => unique s hs E).mono
    fun _ h E c m w₀ a b => (h E c m w₀ a b).imp fun _ h => h 0

end FontaineMazurTheory.Local.Tower

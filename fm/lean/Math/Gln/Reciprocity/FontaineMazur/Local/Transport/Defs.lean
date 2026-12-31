import Gln.Reciprocity.FontaineMazur.Local.Transport.Hypotheses
import Gln.Reciprocity.FontaineMazur.Local.WeilGroups.FinitePlaces
import Gln.Reciprocity.FontaineMazur.Local.Fibres.RegularFamily

noncomputable section

open MeasureTheory Set Real Filter Topology Function NumberField FontaineMazurTheory.Fine
open scoped NNReal

namespace FontaineMazurTheory.Local.Tower

variable {K : Type} [Group K] [TowerGroup K] {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω]
  {Λ : DepthSpace} {G : Ground Λ} (T : Tower K Ω G) {q : ℕ} {N N' : ℕ → Level Ω}

variable (q) in
structure IsCentre (v : T.Place) (𝔔 : Ideal (𝓞 Ω)) : Prop where
  isPrimeKernel : IsPrimeKernel q (T.kernel v)
  isMaximal : 𝔔.IsMaximal
  mem : (q : 𝓞 Ω) ∈ 𝔔
  isFrobeniusPow : ∀ φ ∈ localSet (T.kernel v), ∀ j : ℕ, φ.u = j * log q → IsFrobeniusPow 𝔔 q j (T.gal φ.sheet)

theorem ae_exists_isCentre [IsAlgClosed Ω] (hq : q.Prime) : ∀ᵐ v, T.prime v = q → ∃ 𝔔, T.IsCentre q v 𝔔 := by
  filter_upwards [T.ae_isPrimeKernel hq, T.ae_exists_prime hq] with v h k e
  exact (k e).imp fun _ k => ⟨h e, k.1, k.2.1, k.2.2⟩

def nontrivialOnLevelPoints (N : Level Ω) : Set (Pt K) := {φ | φ.u = 0 ∧ T.gal φ.sheet ∉ N}

theorem measurableSet_nontrivialOnLevelPoints (N : Level Ω) : MeasurableSet (T.nontrivialOnLevelPoints N) :=
  ((isClosed_eq (f := fun φ : Pt K => φ.u) (by fun_prop) continuous_const).inter
    (N.isOpen.isClosed_compl.preimage (T.continuous_gal.comp (f := fun φ : Pt K => φ.sheet) (by fun_prop)))).measurableSet

theorem measurable_nontrivialOnLevelPoints (N : Level Ω) : Measurable fun v => T.kernel v (T.nontrivialOnLevelPoints N) :=
  (Measure.measurable_coe (T.measurableSet_nontrivialOnLevelPoints N)).comp T.measurable_kernel

variable (q N) in
def IsMild : Prop :=
  ∃ C : ℕ, ∀ᶠ k : ℕ in atTop, ∫⁻ v in {v | T.prime v = q}, T.kernel v (T.nontrivialOnLevelPoints (N k)) ≤ .ofReal (k ^ C)

theorem isMild_of_le (c : ℝ) (C : ℕ) (h : ∀ᶠ k : ℕ in atTop,
    ∫⁻ v in {v | T.prime v = q}, T.kernel v (T.nontrivialOnLevelPoints (N k)) ≤ .ofReal (c * k ^ C)) : T.IsMild q N :=
  ⟨C + 1, by
    filter_upwards [h, tendsto_natCast_atTop_atTop.eventually_ge_atTop c] with k h le
    grw [h, le, pow_succ']⟩

theorem isMild_of_logRootDiscr (c : ℝ) (C : ℕ) (h : ∀ᶠ k : ℕ in atTop, logRootDiscr (N k).Fixed ≤ c * k ^ C) :
    T.IsMild q N :=
  T.isMild_of_le c C <| h.mono fun k h =>
    (setLIntegral_le_lintegral _ _).trans ((T.lintegral_ramification_le (N k)).trans (ENNReal.ofReal_le_ofReal h))

theorem isMild_of_exponent [IsAlgClosed Ω] (hq : q.Prime) (c : ℝ) (C : ℕ) (h : ∀ᶠ k : ℕ in atTop,
    ((discr (N k).Fixed).natAbs.factorization q / Module.finrank ℚ (N k).Fixed : ℝ) ≤ c * k ^ C) : T.IsMild q N :=
  T.isMild_of_le (c * log q) C <| h.mono fun k h =>
    (T.setLIntegral_ramification_le hq (N k)).trans (by grw [h, mul_right_comm])

variable {T} in
theorem IsMild.inf : T.IsMild q N → T.IsMild q N' → T.IsMild q fun k => N k ⊓ N' k := fun ⟨C, h⟩ ⟨C', h'⟩ =>
  T.isMild_of_le 2 (C + C') <| by
    filter_upwards [h, h', tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 : ℝ)] with k h h' one
    have sub : T.nontrivialOnLevelPoints (N k ⊓ N' k) ⊆ T.nontrivialOnLevelPoints (N k) ∪ T.nontrivialOnLevelPoints (N' k) := fun φ h =>
      (not_and_or.1 h.2).imp (⟨h.1, ·⟩) (⟨h.1, ·⟩)
    refine (lintegral_mono fun v => (measure_mono sub).trans (measure_union_le _ _)).trans ?_
    grw [lintegral_add_left (T.measurable_nontrivialOnLevelPoints _), h, h', ← ENNReal.ofReal_add (by positivity) (by positivity), two_mul]
    gcongr <;> omega

variable [Registers G] {V C A R : ℕ → Type} [∀ k, Finite (V k)] [∀ k, Nonempty (V k)] [∀ k, AddCommGroup (C k)]
  [∀ k, Finite (C k)] [∀ k, AddCommGroup (A k)] [∀ k, Finite (A k)] [∀ k, AddCommGroup (R k)] [∀ k, Finite (R k)]

variable (N) in
def IsRegularFamily (M : ℕ → ℝ≥0) (y : ∀ k, Pt K → G.points.Point (V k)) : Prop :=
  ∃ (ε : ℝ) (C : ℕ), ∀ᶠ k : ℕ in atTop,
    T.IsRegular (T.gauge (N k) (M k)) ε (k ^ C) fun x => Registers.Point.filt (y k x)

variable (s : Situation T.toSites q) (ρ : ∀ k, Gal(Ω/ℚ) → A k →+ A k)

structure IsBoxFamily (Z : ∀ k, Pt K → G.points.Point (A k × R k)) : Prop where
  isCrudeBox : ∀ x : ℕ → Pt K, (∀ k, s.u k ≤ (x k).u) → s.scale.IsCrudeSubgroup₂ fun k => Z k (x k)
  equivariant : ∀ x : ℕ → Pt K, (∀ k, s.u k ≤ (x k).u) → ∀ g : ℕ → K, (∀ k, T.rep (g k) = 1) →
    ∀ (E : s.Model G) m w, (E.pair m w ∈ E.group fun k => Z k (x k * ⟨0, g k⟩)) ↔
      E.pair (E.map (fun k => ρ k (T.gal (g k))) m) w ∈ E.group fun k => Z k (x k)

structure IsPeriod (𝔔 : Ideal (𝓞 Ω)) (y : ∀ k, Pt K → G.points.Point (C k × A k)) : Prop where
  isCrudePeriod : ∀ x : ℕ → Pt K, (∀ k, s.u k ≤ (x k).u) → s.scale.IsCrudeSubgroup₂ fun k => y k (x k)
  equivariant : ∀ x : ℕ → Pt K, (∀ k, s.u k ≤ (x k).u) → ∀ g : ℕ → K, (∀ k, T.gal (g k) ∈ 𝔔.inertia Gal(Ω/ℚ)) →
    ∀ (E : s.Model G) c m, (E.pair c m ∈ E.group fun k => y k (x k * ⟨0, g k⟩)) ↔
      E.pair c (E.map (fun k => ρ k (T.gal (g k))) m) ∈ E.group fun k => y k (x k)

variable {𝒪 : Type} [CommRing 𝒪] [∀ k, Module 𝒪 (C k)] [∀ k, Module 𝒪 (A k)]

structure IsFrobeniusPeriod (𝔔 : Ideal (𝓞 Ω)) (Φ : ∀ k, Module.End 𝒪 (C k))
    (y : ∀ k, Pt K → G.points.Point (C k × A k)) : Prop extends T.IsPeriod s ρ 𝔔 y where
  exists_map : ∀ E : s.Model G, ∃ ω : E.El C →+ E.El A, E.IsDefHom ω ∧ Injective ω ∧
    (∀ (a : ℕ → 𝒪) c, ω (E.map (fun k => DistribSMul.toAddMonoidHom (C k) (a k)) c) =
      E.map (fun k => DistribSMul.toAddMonoidHom (A k) (a k)) (ω c)) ∧
    ∀ (j : ℕ → ℕ) (φ : ℕ → Pt K), (∀ᶠ k in atTop, j k ≤ k) → (∀ k, (φ k).u = j k * log q) →
      (∀ k, IsFrobeniusPow 𝔔 q (j k) (T.gal (φ k).sheet)) → ∀ c m,
      (E.pair c m ∈ E.group fun k => y k (s.point k * φ k)) ↔
        E.map (fun k => ρ k (T.gal (φ k).sheet)) m = ω (E.map (fun k => (Φ k ^ j k).toAddMonoidHom) c)

end FontaineMazurTheory.Local.Tower

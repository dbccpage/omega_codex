import Gln.Reciprocity.FontaineMazur.Local.Towers.Lifting
import Gln.Reciprocity.FontaineMazur.Local.Towers.CompactGroups
import Gln.Reciprocity.FontaineMazur.Marks.FrobeniusLaw
import Gln.Reciprocity.FontaineMazur.Character.Galois.Inertia

noncomputable section

open MeasureTheory Set FontaineMazurTheory.Primes
open scoped Classical

namespace FontaineMazurTheory.Local

variable {Λ : DepthSpace} {Ω : Type} [Field Ω] [CharZero Ω] {p : ℕ}

namespace Lifting

section

variable {P : PrimeDepths Λ} (L : Lifting P) {K : Type} [Fintype K] {bad : Finset ℕ} {law : ℕ → K → ℝ}
  (W : PlaceDepths P bad law) {v : L.Place}

theorem place_mem (p : ℕ) (g : K) : W p g ∈ L.dom := L.mem_of_le (L.prime_mem p) (W.nonneg p g) (W.le_primeDepth p g)

theorem ev_place_of_ne (hp : p.Prime) (ne : L.prime v ≠ p) (g : K) : L.ev (W p g) v = 0 :=
  le_antisymm ((L.ev_mono (L.place_mem W p g) (L.prime_mem p) (W.le_primeDepth p g) v).trans (by simp [L.ev_prime hp, ne]))
    (L.ev_nonneg (L.place_mem W p g) (W.nonneg p g) v)

theorem exists_ev_place (hp : p.Prime) (good : p ∉ bad) (eq : L.prime v = p) :
    ∃ k, 0 < law p k ∧ ∀ g, L.ev (W p g) v = if k = g then 1 else 0 := by
  have sum : ∑ g, L.ev (W p g) v = 1 := by
    rw [← Finset.sum_apply, ← map_sum, W.sum_eq good, L.ev_prime hp]; simp [eq]
  obtain ⟨k, -, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (sum.trans_ne one_ne_zero)
  have zero g (h : g ≠ k) : L.ev (W p g) v = 0 := by
    have := L.ev_inf (L.place_mem W p g) (L.place_mem W p k) v
    rw [W.disjoint p h, map_zero, Pi.zero_apply] at this
    grind
  rw [Fintype.sum_eq_single k zero] at sum
  refine ⟨k, ?_, fun g => by grind⟩
  have := size_pos ((W.nonneg p k).lt_of_ne' fun h => ne (by simp [h]))
  rw [W.size_eq hp good] at this
  exact pos_of_mul_pos_right this (Real.log_natCast_nonneg p)

end

variable {V : Places Λ} (L : Lifting V.primes) (emb : Ω →+* AlgebraicClosure ℚ)
  (F : Type) [Field F] [NumberField F] [IsGalois ℚ F] [Algebra F Ω]

def Carries (p : ℕ) (v : L.Place) (σ : Gal(Ω/ℚ)) : Prop :=
  ∀ g, L.ev ((V.field (emb.comp (algebraMap F Ω))).galois p g) v = if AlgEquiv.restrictNormalHom F σ = g then 1 else 0

structure IsFrobeniusMap [IsGalois ℚ Ω] (s : L.Place → Gal(Ω/ℚ)) : Prop where
  conj : ∀ v, (L.prime v).Prime → ∃ τ, τ * frob Ω (L.prime v) * τ⁻¹ = s v
  carries : ∀ (F : Type) [Field F] [NumberField F] [IsGalois ℚ F] [Algebra F Ω] v, (L.prime v).Prime →
    L.prime v ∉ ramified F → L.Carries emb F (L.prime v) v (s v)

variable {L emb F} in
theorem Carries.comp {F' : Type} [Field F'] [NumberField F'] [IsGalois ℚ F'] [Algebra F' Ω] {v σ}
    (h : L.Carries emb F' p v σ) (good : p ∉ ramified F') (i : F →+* F')
    (hi : ∀ x, algebraMap F' Ω (i x) = algebraMap F Ω x) : L.Carries emb F p v σ := fun g => by
  let := i.toAlgebra
  have : IsScalarTower F F' Ω := .of_algebraMap_eq fun x => (hi x).symm
  rw [IsScalarTower.algebraMap_eq F F' Ω, ← RingHom.comp_assoc, V.galois_comp _ good, map_sum, Finset.sum_apply]
  simp [h _, ← IsScalarTower.AlgEquiv.restrictNormalHom_comp_apply]

variable [IsGalois ℚ Ω]

theorem ramified_subset_iff (N : Level Ω) {bad : Finset ℕ} :
    ramified N.Fixed ⊆ bad ↔ Character.inertiaOutside Ω bad ≤ N.toSubgroup := by
  rw [← N.ker_res]; exact (Character.inertiaOutside_le_ker_iff N.Fixed).symm

theorem ramified_inf (N M : Level Ω) : ramified (N ⊓ M).Fixed ⊆ ramified N.Fixed ∪ ramified M.Fixed :=
  (ramified_subset_iff _).2 <| le_inf ((ramified_subset_iff N).1 Finset.subset_union_left)
    ((ramified_subset_iff M).1 Finset.subset_union_right)

variable {L emb} in
theorem IsFrobeniusMap.isFrobenius {s} (h : L.IsFrobeniusMap emb s) (v) (hp : (L.prime v).Prime) : IsFrobenius (L.prime v) (s v) :=
  have ⟨τ, e⟩ := h.conj v hp
  e ▸ (isFrobenius_frob Ω hp).conj τ

variable [MeasurableSpace Gal(Ω/ℚ)] [BorelSpace Gal(Ω/ℚ)]

theorem exists_carries (hp : p.Prime) : ∃ s : L.Place → Gal(Ω/ℚ), Measurable s ∧ (∀ v, ∃ τ, τ * frob Ω p * τ⁻¹ = s v) ∧
    ∀ v, L.prime v = p → ∀ N : Level Ω, p ∉ ramified N.Fixed → L.Carries emb N.Fixed p v (s v) := by
  let ι := {N : Level Ω // p ∉ ramified N.Fixed}
  have : Nonempty ι := ⟨default, fun h => Finset.notMem_empty p ((ramified_subset_iff _).2 le_top h)⟩
  let c (τ : Gal(Ω/ℚ)) := τ * frob Ω p * τ⁻¹
  have cc : Continuous c := by fun_prop
  let q τ (N : ι) (g : Gal(N.1.Fixed/ℚ)) : ℝ := if N.1.res (c τ) = g then 1 else 0
  let t v (N : ι) g := L.ev ((V.field (emb.comp (algebraMap N.1.Fixed Ω))).galois p g) v
  have cq N : Continuous (q · N) := (continuous_of_discreteTopology
    (f := fun k g : Gal(N.1.Fixed/ℚ) => if k = g then (1 : ℝ) else 0)).comp (N.1.continuous_res.comp cc)
  obtain ⟨s, meas, sec⟩ := exists_borel_section (continuous_pi cq)
  refine ⟨fun v => c (s (t v)), cc.measurable.comp <| meas.comp <| measurable_pi_iff.2 fun _ =>
    measurable_pi_iff.2 fun _ => L.measurable _, fun _ => ⟨_, rfl⟩, fun v eq N good g => ?_⟩
  suffices t v ∈ range q from (congrFun₂ (sec _ this) ⟨N, good⟩ g).symm
  have closed N : IsClosed {τ | t v N = q τ N} := isClosed_eq continuous_const (cq N)
  have mono {N M : ι} (le : N.1 ≤ M.1) : {τ | t v N = q τ N} ⊆ {τ | t v M = q τ M} := fun τ h =>
    funext <| Carries.comp (F := M.1.Fixed) (F' := N.1.Fixed) (congrFun h) N.2
      (IntermediateField.inclusion (IntermediateField.fixedField_le (show N.1.toSubgroup ≤ M.1.toSubgroup from le))).toRingHom fun _ => rfl
  obtain ⟨τ, h⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed (fun N => {τ | t v N = q τ N})
    (fun N M => ⟨⟨N.1 ⊓ M.1, fun h => (Finset.mem_union.1 (ramified_inf _ _ h)).elim N.2 M.2⟩,
      mono inf_le_left, mono inf_le_right⟩)
    (fun N => by
      obtain ⟨k, pos, e⟩ := L.exists_ev_place (V.field (emb.comp (algebraMap N.1.Fixed Ω))).galois hp N.2 eq
      obtain ⟨τ, rfl⟩ := (isFrobenius_frob Ω hp).exists_conj_eq N.2 pos
      exact ⟨τ, funext e⟩)
    (fun N => (closed N).isCompact) closed
  exact ⟨τ, funext fun N => (mem_iInter.1 h N).symm⟩

theorem exists_isFrobeniusMap : ∃ s, Measurable s ∧ L.IsFrobeniusMap emb s := by
  choose! s meas fr h using fun p (hp : Nat.Prime p) => L.exists_carries emb hp
  refine ⟨fun v => if (L.prime v).Prime then s (L.prime v) v else 1, ?_, fun v hp => by simpa [hp] using fr _ hp v,
    fun F _ _ _ _ v hp good => ?_⟩
  · refine (measurable_from_prod_countable_left (f := fun z : L.Place × ℕ => if z.2.Prime then s z.2 z.1 else 1)
      fun p => ?_).comp (measurable_id.prodMk L.measurable_prime)
    by_cases hp : p.Prime <;> simp [hp, meas]
  obtain ⟨e, he⟩ := Level.exists_equiv Ω F
  have good' := mt (@ramified_subset _ _ _ _ _ _ e.symm.toRingHom _) good
  rw [if_pos hp]
  exact (h _ hp v rfl _ good').comp good' e.toRingHom he

omit [MeasurableSpace Gal(Ω/ℚ)] [BorelSpace Gal(Ω/ℚ)] in
variable {L emb} in
theorem IsFrobeniusMap.chart_eq {s} (h : L.IsFrobeniusMap emb s) (hp : p.Prime) (good : p ∉ ramified F) (f : Gal(F/ℚ) → ℝ) :
    ∑ g, f g • (V.field (emb.comp (algebraMap F Ω))).galois p g =
      L.chart ({v | L.prime v = p}.indicator fun v => f (AlgEquiv.restrictNormalHom F (s v))) := by
  refine (L.chart_ev (sum_mem fun g _ => L.dom.smul_mem _ (L.place_mem _ p g))).symm.trans (congrArg _ (funext fun v => ?_))
  by_cases e : L.prime v = p
  · subst e; simp [h.carries F v hp good _]
  · simp [e, L.ev_place_of_ne _ hp e]

end Lifting

end FontaineMazurTheory.Local

import Gln.Reciprocity.FontaineMazur.Local.HodgeTate.Defs
import Gln.Reciprocity.FontaineMazur.Local.HodgeTate.WedgeMatrix

namespace FontaineMazurTheory.Local.Hodge

open Character Wedge

section

variable {G L : Type} [Group G] [Field L] [CharZero L] [IsAlgClosed L] {τ : G → L}

theorem exterior_eq_trace {r : ℕ} (ρ : G →* Matrix (Fin r) (Fin r) L) (eq : ∀ g, τ g = (ρ g).trace) (k : ℕ) (g : G) :
    exterior k τ g = (wedge k (ρ g)).trace := by
  rw [trace_wedge, exterior, eigenvalues_eq fun i => by rw [eq, map_pow, Linear.trace_pow]]

theorem isTrace_exterior (h : IsTrace ⊤ τ) (k : ℕ) : IsTrace ⊤ (exterior k τ) := by
  obtain ⟨_, ρ, eq⟩ := h.exists_rep
  refine ⟨by simp, _, (wedge k).comp ρ, fun g => ?_⟩
  rw [MonoidHom.comp_apply, trace_wedge, exterior, eigenvalues_eq_roots ρ eq]

theorem eigenvalues_exterior (h : IsTrace ⊤ τ) (k : ℕ) (g : G) :
    eigenvalues (exterior k τ) g = ((eigenvalues τ g).powersetCard k).map Multiset.prod := eigenvalues_eq fun i => by
  rw [exterior, eigenvalues_eq (Z := (eigenvalues τ g).map (· ^ i)) fun j => by rw [← pow_mul, h.apply_pow trivial]; simp [pow_mul]]
  simp [Multiset.esymm, Multiset.powersetCard_map, Multiset.prod_map_pow]

open Finset in
theorem exterior_eq_sum (h : IsTrace ⊤ τ) {k : ℕ} (ne : k ≠ 0) (g : G) : exterior k τ g =
    (k : L)⁻¹ * ((-1) ^ (k + 1) * ∑ a ∈ antidiagonal k with a.1 < k, (-1) ^ a.1 * exterior a.1 τ g * τ (g ^ a.2)) := by
  simp only [exterior, h.apply_pow (Subgroup.mem_top g), ← mul_esymm, inv_mul_cancel_left₀ (Nat.cast_ne_zero (R := L).2 ne)]

omit [CharZero L] [IsAlgClosed L] in
theorem exterior_zero : exterior 0 τ = 1 := funext fun g => by simp [exterior, Multiset.esymm]

theorem exterior_mem (h : IsTrace ⊤ τ) (E : Subfield L) {g : G} (mem : ∀ i : ℕ, τ (g ^ i) ∈ E) (k : ℕ) : exterior k τ g ∈ E := by
  induction k using Nat.strong_induction_on with | _ k ih
  obtain rfl | ne := eq_or_ne k 0
  · simp [exterior_zero]
  have sign (n : ℕ) := pow_mem (neg_mem E.one_mem) n
  rw [exterior_eq_sum h ne]
  exact mul_mem (inv_mem (natCast_mem ..)) (mul_mem (sign _) (sum_mem fun a m =>
    mul_mem (mul_mem (sign _) (ih _ (Finset.mem_filter.1 m).2)) (mem _)))

end

theorem continuous_exterior {G L : Type} [Group G] [TopologicalSpace G] [ContinuousMul G] [NormedField L] [CharZero L] [IsAlgClosed L]
    {τ : G → L} (h : IsTrace ⊤ τ) (cont : Continuous τ) (k : ℕ) : Continuous (exterior k τ) := by
  induction k using Nat.strong_induction_on with | _ k ih
  obtain rfl | ne := eq_or_ne k 0
  · rw [exterior_zero]; exact continuous_const
  rw [funext (exterior_eq_sum h ne)]
  exact continuous_const.mul <| continuous_const.mul <| continuous_finset_sum _ fun a m =>
    (continuous_const.mul (ih _ (Finset.mem_filter.1 m).2)).mul (cont.comp (continuous_pow _))

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {ℓ : ℕ} [Fact ℓ.Prime] {τ : Gal(Ω/ℚ) → PadicAlgCl ℓ}

theorem isArithmetic_exterior {bad w} (h : IsArithmetic bad ⊤ w τ) (k : ℕ) : IsArithmetic bad ⊤ (k * w) (exterior k τ) where
  ell_mem := h.ell_mem
  isOpen := h.isOpen
  inertia_le := le_top
  isTrace := isTrace_exterior h.isTrace k
  continuous := continuous_exterior h.isTrace h.continuous k
  unramified s hs g := by
    have eq (i : ℕ) : τ ((g * s) ^ i) = τ (g ^ i) := by
      simpa using h.unramified ((g ^ i)⁻¹ * (g * s) ^ i)
        (by rw [← QuotientGroup.eq, QuotientGroup.mk_pow, QuotientGroup.mk_pow, QuotientGroup.mk_mul_of_mem _ hs]) (g ^ i)
    simp only [exterior, eigenvalues, eq]
  pure {p φ} good i _ := by
    rw [eigenvalues_exterior h.isTrace, Multiset.forall_mem_map_iff]
    intro s m
    obtain ⟨le, rfl⟩ := Multiset.mem_powersetCard.1 m
    have each α (m : α ∈ s) := h.pure good i trivial α (Multiset.mem_of_le le m)
    clear m le
    induction s using Multiset.induction with
    | empty => exact ⟨isIntegral_one, by simp⟩
    | cons α s ih =>
      rw [Multiset.forall_mem_cons] at each
      convert each.1.mul (ih each.2) using 1 <;> simp
      ring
  rational := h.rational.imp fun E => .imp_right fun mem p φ good i =>
    exterior_mem h.isTrace E.toSubfield (fun j => by rw [← pow_mul]; exact mem good _) k

theorem IsPolygon.unique {h h'} (a : IsPolygon τ h) (b : IsPolygon τ h') : h = h' := by
  let g (h : Multiset ℕ) (c : ℕ) := (h.map (c - ·)).sum
  have le {h h'} (a : IsPolygon τ h) (b : IsPolygon τ h') c : g h c ≤ g h' c := by
    obtain ⟨s, sub, eq⟩ : ∃ s ≤ h, g h c + s.sum = s.card * c := by
      refine ⟨h.filter (· ≤ c), Multiset.filter_le .., h.induction (by simp [g]) fun x h ih => ?_⟩
      by_cases k : x ≤ c <;> simp [g, k, add_mul] at ih ⊢ <;> omega
    have low (s : Multiset ℕ) : s.card * c ≤ g s c + s.sum := s.induction (by simp) fun x s ih => by simp [g, add_mul] at ih ⊢; omega
    by_contra! lt
    refine (Nat.lt_irrefl _) ((a.2 s.card (s.sum + 1)).1 ((b.2 ..).2 fun s' m => ?_) s (Multiset.mem_powersetCard.2 ⟨sub, rfl⟩))
    obtain ⟨sub', card⟩ := Multiset.mem_powersetCard.1 m
    obtain ⟨u, rfl⟩ := Multiset.le_iff_exists_add.1 sub'
    have := card ▸ low s'
    have : g (s' + u) c = g s' c + g u c := by simp [g]
    omega
  have count (h : Multiset ℕ) c : h.count c + 2 * g h c = g h (c + 1) + g h (c - 1) :=
    h.induction (by simp [g]) fun x h ih => by simp [g, Multiset.count_cons] at ih ⊢; split_ifs <;> omega
  ext c
  have := count h c
  simp only [fun c => (le a b c).antisymm (le b a c), ← count] at this
  omega

end FontaineMazurTheory.Local.Hodge

import Gln.Reciprocity.FontaineMazur.Local.HodgeTate.ExteriorPowerTraces
import Gln.Reciprocity.FontaineMazur.Local.HodgeTate.FrobeniusDivisibility

noncomputable section

namespace FontaineMazurTheory.Weights

open Character Local.Hodge

section

variable {G L : Type} [Group G] {H : Subgroup G} {τ : G → L} {k : ℕ}

def conjugateBy (γ : G) (τ : G → L) (g : G) : L := τ (γ⁻¹ * g * γ)

theorem conjugateBy_mul (γ δ : G) : conjugateBy (γ * δ) τ = conjugateBy γ (conjugateBy δ τ) :=
  funext fun g => congrArg τ (by group)

theorem conjugateBy_one : conjugateBy 1 τ = τ := funext fun g => congrArg τ (by group)

theorem conj_mem_iff [n : H.Normal] (γ g : G) : γ⁻¹ * g * γ ∈ H ↔ g ∈ H := by rw [n.mem_comm_iff, mul_inv_cancel_left]

variable [Field L]

def exteriorOn (H : Subgroup G) (k : ℕ) (τ : G → L) : G → L := res H (exterior k τ)

theorem conjugateBy_res [H.Normal] (γ : G) : conjugateBy γ (res H τ) = res H (conjugateBy γ τ) := funext fun g => by
  classical
  simp only [conjugateBy, res, Set.indicator_apply, SetLike.mem_coe, conj_mem_iff]

theorem conjugateBy_exteriorOn [H.Normal] (γ : G) : conjugateBy γ (exteriorOn H k τ) = exteriorOn H k (conjugateBy γ τ) := by
  have pow (x : G) (i : ℕ) : (γ⁻¹ * x * γ) ^ i = γ⁻¹ * x ^ i * γ := by simpa using conj_pow (i := i) (a := γ⁻¹) (b := x)
  exact (conjugateBy_res γ).trans (congrArg _ (funext fun g => by simp only [conjugateBy, exterior, eigenvalues, pow]))

theorem conjugateBy_out (h : IsTrace H τ) (γ : G) : conjugateBy (γ : G ⧸ H).out τ = conjugateBy γ τ := by
  obtain ⟨δ, eq⟩ := QuotientGroup.mk_out_eq_mul H γ
  rw [eq, conjugateBy_mul, show conjugateBy δ.1 τ = τ from funext (h.conj δ δ.2)]

theorem isTrace_subtype (h : IsTrace H τ) : IsTrace ⊤ fun g : H => τ g := H.subgroupOf_self ▸ h.comp H.subtype

variable [CharZero L] [IsAlgClosed L]

theorem isTrace_exteriorOn (h : IsTrace H τ) (k : ℕ) : IsTrace H (exteriorOn H k τ) :=
  have ⟨_, ρ, eq⟩ := h.exists_rep
  ⟨fun _ => res_of_notMem, _, (Wedge.wedge k).comp ρ, fun g => (res_of_mem g.2).trans (exterior_eq_trace (τ := fun g : H => τ g) ρ eq k g)⟩

theorem eigenvalues_exteriorOn (h : IsTrace H τ) (k : ℕ) {g : G} (mem : g ∈ H) :
    eigenvalues (exteriorOn H k τ) g = ((eigenvalues τ g).powersetCard k).map Multiset.prod :=
  (eigenvalues_res mem).trans (eigenvalues_exterior (isTrace_subtype h) k ⟨g, mem⟩)

end

theorem continuous_exteriorOn {G L : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [NormedField L] [CharZero L] [IsAlgClosed L]
    {H : Subgroup G} {τ : G → L} (h : IsTrace H τ) (isOpen : IsOpen (H : Set G)) (cont : Continuous τ) (k : ℕ) : Continuous (exteriorOn H k τ) := by
  have closed := H.isClosed_of_isOpen isOpen
  refine continuous_indicator (by simp [IsClopen.frontier_eq ⟨closed, isOpen⟩]) ?_
  rw [closed.closure_eq, continuousOn_iff_continuous_restrict]
  exact continuous_exterior (isTrace_subtype h) (cont.comp continuous_subtype_val) k

variable {Ω : Type} [Field Ω] [CharZero Ω] {ℓ w : ℕ} [Fact ℓ.Prime] {H : Subgroup Gal(Ω/ℚ)} {τ : Gal(Ω/ℚ) → PadicAlgCl ℓ}

theorem arith_conjugateBy [H.Normal] (h : Arith H w τ) (γ : Gal(Ω/ℚ)) : Arith H w (conjugateBy γ τ) := h.imp fun _ h => by
  have := h.conjugate γ
  rwa [show H.comap (MulAut.conj γ⁻¹).toMonoidHom = H from SetLike.ext (conj_mem_iff γ)] at this

theorem arith_exteriorOn [IsGalois ℚ Ω] (h : Arith H w τ) (k : ℕ) : Arith H (k * w) (exteriorOn H k τ) := by
  classical
  obtain ⟨bad, h⟩ := h
  refine ⟨bad, ⟨h.ell_mem, h.isOpen, h.inertia_le, isTrace_exteriorOn h.isTrace k, continuous_exteriorOn h.isTrace h.isOpen h.continuous k,
    fun s hs g => ?_, fun {p φ} good i mem => ?_⟩, h.rational.imp fun E => .imp_right fun values p φ good i => ?_⟩
  · have eq (i : ℕ) : τ ((g * s) ^ i) = τ (g ^ i) :=
      h.apply_eq_of_coe_eq (by rw [QuotientGroup.mk_pow, QuotientGroup.mk_pow, QuotientGroup.mk_mul_of_mem _ hs])
    simp only [exteriorOn, res, Set.indicator_apply, SetLike.mem_coe, H.mul_mem_cancel_right (h.inertia_le hs), exterior, eigenvalues, eq]
  · rw [eigenvalues_exteriorOn h.isTrace k mem, Multiset.forall_mem_map_iff]
    intro s m
    obtain ⟨le, rfl⟩ := Multiset.mem_powersetCard.1 m
    have each α (m : α ∈ s) := h.pure good i mem α (Multiset.mem_of_le le m)
    clear m le
    induction s using Multiset.induction with
    | empty => exact ⟨isIntegral_one, by simp⟩
    | cons α s ih =>
      rw [Multiset.forall_mem_cons] at each
      convert each.1.mul (ih each.2) using 1 <;> simp
      ring
  by_cases mem : φ ^ i ∈ H
  · rw [exteriorOn, res_of_mem mem]
    exact exterior_mem (isTrace_subtype h.isTrace) E.toSubfield (g := ⟨_, mem⟩) (fun j => by simpa [pow_mul] using values good (i * j)) k
  · rw [exteriorOn, res_of_notMem mem]
    exact zero_mem E

end FontaineMazurTheory.Weights

import Gln.Reciprocity.FontaineMazur.FineMarks.PureTraceLattice
import Gln.Reciprocity.FontaineMazur.FineMarks.Mark.WeilPolynomials
import Gln.Reciprocity.FontaineMazur.FineMarks.Mark.LatticeVectors

open NumberField FontaineMazurTheory.Boxes FontaineMazurTheory.Character

namespace FontaineMazurTheory.Fine

variable {Ω : Type} [Field Ω] [CharZero Ω] {ℓ : ℕ} [Fact ℓ.Prime] {B : Base} {W : FrobeniusSetting Gal(Ω/ℚ)}

structure Member.IsLatticeOf (T : Member B W) (bad : Finset ℕ) (H : Subgroup Gal(Ω/ℚ)) (w : ℕ)
    (τ : Gal(Ω/ℚ) → PadicAlgCl ℓ) (σ : PadicAlgCl ℓ →+* ℂ) (ι : InfinitePlace B.E) (κ : ℂ) : Prop where
  ne_zero : κ ≠ 0
  w_eq : T.w = w
  rank_eq : T.rank = Module.finrank (PadicAlgCl ℓ) (translates τ)
  emb_trace : ∀ {p φ}, W.IsFrob p φ → ∀ i : ℕ, B.emb (T.trace (φ ^ i)) ι = κ * σ (τ (φ ^ i))
  coarse_le : T.coarse ≤ H
  trace_conj : ∀ k ∈ H, ∀ g, T.trace (k⁻¹ * g * k) = T.trace g
  exists_level : ∀ n : ℕ, ∃ N : Subgroup Gal(Ω/ℚ), N.Normal ∧ IsOpen (N : Set Gal(Ω/ℚ)) ∧ inertiaOutside Ω bad ≤ N ∧
    ∀ m ≤ n, N ≤ T.kernel m ∧ ∀ k ∈ N, B.gen ^ m ∣ T.χ k - 1
  exists_weil : ∃ r : ℕ, ind H τ 1 = r ∧ ∀ p, ∃ P, ∀ φ, W.IsFrob p φ → IsWeil r (√p ^ w) P ∧
    applyPoly (T.ρ φ⁻¹) T.vec P = 0 ∧ (rootsAt (B.embedding ι) P).sum = σ (ind H τ φ)

namespace Member.IsLatticeOf

variable {T : Member B W} {bad H w} {τ : Gal(Ω/ℚ) → PadicAlgCl ℓ} {σ ι κ} (h : T.IsLatticeOf bad H w τ σ ι κ)
include h

theorem isOpen_kernel (n : ℕ) : IsOpen (T.kernel n : Set Gal(Ω/ℚ)) :=
  let ⟨_, _, isOpen, _, le⟩ := h.exists_level n
  Subgroup.isOpen_mono (le n le_rfl).1 isOpen

theorem inertia_le_kernel (n : ℕ) : inertiaOutside Ω bad ≤ T.kernel n :=
  let ⟨_, _, _, inertia, le⟩ := h.exists_level n
  inertia.trans (le n le_rfl).1

theorem isOpen_coarse : IsOpen (T.coarse : Set Gal(Ω/ℚ)) := Subgroup.isOpen_mono inf_le_left (h.isOpen_kernel 0)

theorem inertia_le_coarse : inertiaOutside Ω bad ≤ T.coarse := (h.inertia_le_kernel 0).trans inf_le_left

theorem exists_sees (X : ℝ) : ∃ N : Subgroup Gal(Ω/ℚ), N.Normal ∧ IsOpen (N : Set Gal(Ω/ℚ)) ∧
    inertiaOutside Ω bad ≤ N ∧ ∀ S : W.Stage, S.level ≤ N → T.Sees S X :=
  let ⟨N, normal, isOpen, inertia, le⟩ := h.exists_level ⌊X⌋₊
  ⟨N, normal, isOpen, inertia, fun _ hS => ⟨hS.trans ((le _ le_rfl).1.trans inf_le_left),
    fun n hn => hS.trans (le n (Nat.le_floor hn)).1, fun n hn k hk => (le n (Nat.le_floor hn)).2 k (hS hk)⟩⟩

end Member.IsLatticeOf

end FontaineMazurTheory.Fine

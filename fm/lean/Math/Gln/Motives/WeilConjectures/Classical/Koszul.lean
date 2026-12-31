import Mathlib

open Finset Module Classical

noncomputable section
namespace Weil
variable {K M σ τ : Type} [Field K] [AddCommGroup M] [Module K M]

def sign (v w : σ) : ℤˣ := if WellOrderingRel w v then -1 else 1

@[simp] theorem sign_self (v : σ) : sign v v = 1 := if_neg (irrefl v)

theorem sign_swap (v w : σ) (ne : v ≠ w) : sign w v = -sign v w := by
  obtain h | rfl | h := trichotomous_of WellOrderingRel v w <;> simp_all [sign, asymm]

theorem exists_sign_map (e : τ ↪ σ) (t : τ → ℤˣ) : ∃ s : Finset τ → ℤˣ, ∀ I, ∀ v ∈ I,
    s I * ((∏ w ∈ I, sign (e v) (e w)) * t v) = (∏ w ∈ I, sign v w) * s (I.erase v) := by
  let u v w := sign (e v) (e w) * sign v w
  have symm (v w) : u v w = u w v := by
    by_cases v = w <;> simp [u, sign_swap v, sign_swap (e v), *]
  use fun I ↦ (∏ v ∈ I, t v) * ∏ p ∈ I.sym2, Sym2.lift ⟨u, symm⟩ p
  intro I v hv
  have pairs : I.sym2 = I.image (s(v, ·)) ∪ (I.erase v).sym2 := by
    simpa [hv] using sym2_insert v (I.erase v)
  rw [← eq_mul_inv_iff_mul_eq]
  simp [pairs, prod_union, disjoint_left, ← mul_prod_erase I t hv, u, prod_mul_distrib, mul_assoc,
    mul_left_comm, mul_comm]

variable {γ c : σ → End K M} {W : Submodule K M} {b : Finset σ → M}
  {I : Finset σ}

variable (W) in
abbrev inDegree (n : ℤ) := Submodule.pi {I : Finset σ | #I = n} fun _ ↦ W

variable (γ) in
def koszul : End K (Finset σ → M) :=
  .pi fun I ↦ ∑ v ∈ I, (∏ w ∈ I, sign v w) • γ v ∘ₗ .proj (I.erase v)

variable [DecidableEq σ]

theorem koszul_apply :
    koszul γ b I = ∑ v ∈ I, (∏ w ∈ I, sign v w) • γ v (b (I.erase v)) := by
  simp [koszul]
  congr!

theorem koszul_mem (h : ∀ v ∈ I, γ v (b (I.erase v)) ∈ W) : koszul γ b I ∈ W := by
  simp +contextual [koszul_apply, sum_mem, h]

theorem koszul_koszul (comm : ∀ v w, Commute (γ v) (γ w)) : koszul γ (koszul γ b) = 0 := by
  ext I
  simp only [koszul_apply, map_sum, smul_sum, sum_sigma']
  refine sum_involution (fun p _ ↦ ⟨p.2, p.1⟩) (fun ⟨v, w⟩ h ↦ ?_) (by grind) (by grind) (by simp)
  have ne : w ≠ v := by grind
  simp_all [← End.mul_apply, (comm v w).eq, erase_right_comm (a := v), sign_swap w v ne,
    smul_smul, div_eq_mul_inv, mul_left_comm]

@[simps!] def twist (q : K) (Φ : End K M) : End K (Finset σ → M) := .piMap fun I ↦ q ^ #I • Φ

theorem koszul_twist {q : K} {Φ : End K M} (h : ∀ v I, γ v (Φ (b I)) = q • Φ (c v (b I))) :
    koszul γ (twist q Φ b) = twist q Φ (koszul c b) := by
  ext I
  simp +contextual [koszul_apply, smul_sum, smul_smul, smul_comm (_ : ℤˣ), h, ← pow_succ,
    card_erase_add_one, -card_erase_of_mem]

variable [Fintype σ]

variable (c) in
def contract : End K (Finset σ → M) :=
  .pi fun I ↦ ∑ v ∈ Iᶜ, (∏ w ∈ I, sign v w) • c v ∘ₗ .proj (insert v I)

theorem contract_mem (h : ∀ v ∉ I, c v (b (insert v I)) ∈ W) : contract c b I ∈ W := by
  simp +contextual [contract, sum_mem, h]

theorem koszul_contract (comm : ∀ v w, Commute (γ v) (c w)) :
    koszul γ * contract c + contract c * koszul γ = (∑ v, γ v * c v).compLeft _ := by
  refine LinearMap.ext fun b ↦ funext fun I ↦ ?_
  simp +contextual [koszul_apply, contract, smul_smul, smul_sum, sum_add_distrib, mem_compl.1,
    add_assoc, add_left_comm, ← sum_add_sum_compl I, ← End.mul_apply (c _), ← (comm ..).eq]
  simp_rw [sum_comm (s := Iᶜ), ← sum_add_distrib]
  refine sum_eq_zero fun v hv ↦ sum_eq_zero fun w hw ↦ ?_
  have ne : v ≠ w := by grind [mem_compl]
  simp [erase_insert_of_ne ne.symm, sign_swap v w ne, div_eq_mul_inv, mul_comm, mul_left_comm]

variable (β : LinearMap.BilinForm K M)

def pairing : LinearMap.BilinForm K (Finset σ → M) :=
  ∑ I, (∏ v ∈ I, -∏ w, sign v w) • β.compl₁₂ (.proj Iᶜ) (.proj I)

theorem pairing_twist (q : K) [NeZero q] {Φ Ψ b'}
    (adjoint : ∀ I J, β (Φ (b I)) (b' J) = β (b I) (Ψ (b' J))) :
    pairing β (twist q Φ b) b' = q ^ Fintype.card σ * pairing β b (twist q⁻¹ Ψ b') := by
  simp [pairing, mul_sum, adjoint, mul_assoc, mul_smul_comm, card_compl, pow_sub₀, card_le_univ,
    NeZero.ne]

theorem pairing_koszul {b'} (adjoint : ∀ v I J, β (b I) (c v (b' J)) = -β (γ v (b I)) (b' J)) :
    pairing β (koszul γ b) b' = pairing β b (koszul c b') := by
  simp only [pairing, koszul_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.compl₁₂_apply, LinearMap.proj_apply, map_sum, smul_sum, sum_sigma']
  apply sum_nbij' (fun p ↦ ⟨insert p.2 p.1, p.2⟩) (fun p ↦ ⟨p.1.erase p.2, p.2⟩) <;>
    simp +contextual [adjoint, smul_smul, compl_eq_univ_sdiff, sdiff_insert, div_eq_mul_inv,
      mul_assoc, mul_left_comm]

end Weil

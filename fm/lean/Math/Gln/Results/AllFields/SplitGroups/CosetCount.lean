import Gln.Results.AllFields.SplitGroups.LocalStructure
import Gln.Results.AllFields.SplitGroups.Unimodularity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace SectionsAndComplements.Close.SplitReductiveGroups
open ArthurParameters NumberField IsDedekindDomain Matrix
variable {ι κ n m E : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  [Field E] [NumberField E] {C : Cartan ι} {D : Datum C κ} (G : Split D n) (F : Chevalley C m) (v : HeightOneSpectrum (𝓞 E))

local notation "K" => HeightOneSpectrum.adicCompletion E v
local notation "O" => HeightOneSpectrum.adicCompletionIntegers E v

def cellSet (μ : κ → ℤ) : Set (G.points K ⧸ G.integral v) := (fun k => ↑(k * tr G v μ)) '' (borelUnipotentImage G F v ⊓ G.integral v : Subgroup _)

theorem finite_cellSet (μ : κ → ℤ) : (cellSet G F v μ).Finite := by
  refine (Spectrum.finite_cosets _ (isCompact_integral G v) (isOpen_integral G v) (tr G v μ : _ ⧸ G.integral v)).subset ?_
  rintro _ ⟨k, h, rfl⟩
  exact ⟨⟨k, h.2⟩, rfl⟩

theorem ncard_cellSet (μ : κ → ℤ) : (cellSet G F v μ).ncard = idx (borelUnipotentImage G F v) (G.integral v) (tr G v μ) := Chevalley.ncard_orbit _ _ _

theorem conj_entry (μ : κ → ℤ) (u : G.points K) (a b : n) :
    (tr G v μ * u * (tr G v μ)⁻¹).1.1 a b = (Spectrum.disc v).τ.1 ^ ((G.wt a - G.wt b) ⬝ᵥ μ) * u.1.1 a b := by
  rw [← tr_neg]
  simp only [tr, Subgroup.coe_mul, Units.val_mul, Split.coe_tor, Split.coe_torus, Chevalley.char_zpow, diagonal_mul, mul_diagonal,
    Units.val_zpow_eq_zpow_val, dotProduct_neg, sub_eq_add_neg, add_dotProduct, neg_dotProduct, zpow_add₀ (Spectrum.disc v).τ.ne_zero]
  ring

theorem conj_entry_mem {μ : κ → ℤ} (dom : ∀ i, 0 ≤ D.root i ⬝ᵥ μ) {u : G.points K} (p : u ∈ borelUnipotentImage G F v) (q : u ∈ G.integral v) (a b : n) :
    (tr G v μ * u * (tr G v μ)⁻¹).1.1 a b ∈ O := by
  rw [conj_entry]
  obtain e | h := Ramified.Tempered.entry_cases (isUnipotent_of_mem G F v p).2 a b
  · rw [e, mul_zero]
    exact zero_mem _
  have pos {χ} (h : χ ∈ AddSubmonoid.closure (Set.range D.root)) : 0 ≤ χ ⬝ᵥ μ := by
    induction h using AddSubmonoid.closure_induction with
    | mem _ h => obtain ⟨i, rfl⟩ := h; exact dom i
    | zero => simp
    | add _ _ _ _ p q => rw [add_dotProduct]; exact add_nonneg p q
  obtain ⟨k, e⟩ := Int.eq_ofNat_of_zero_le (pos h)
  rw [e, zpow_natCast]
  have : (Spectrum.disc v).τ.1 ∈ O := (Spectrum.valued_disc v).trans_le (WithZero.exp_le_exp (b := 0) |>.2 (by simp))
  exact mul_mem (pow_mem this k) (((mem_integral_iff G v).1 q).1 a b)

theorem contracts {μ : κ → ℤ} (dom : ∀ i, 0 ≤ D.root i ⬝ᵥ μ) : Contracts (borelUnipotentImage G F v) (G.integral v) (tr G v μ) where
  up := unip_conj G F v μ
  down u h := by simpa only [tr_neg, inv_inv] using unip_conj G F v (-μ) u h
  into u p q := (mem_integral_iff G v).2 ⟨conj_entry_mem G F v dom p q, by
    rw [show (tr G v μ * u * (tr G v μ)⁻¹)⁻¹ = tr G v μ * u⁻¹ * (tr G v μ)⁻¹ by group]
    exact conj_entry_mem G F v dom (inv_mem p) (inv_mem q)⟩

theorem idx_coroots {z : ι → ℤ} (dom : C.IsDominant z) :
    idx (borelUnipotentImage G F v) (G.integral v) (tr G v (∑ i, z i • D.coroot i)) = v.asIdeal.absNorm ^ (2 * ∑ i, z i).toNat := by
  have := Nat.finite_of_card_ne_zero ((Spectrum.Induce.card_residues v).trans_ne (Spectrum.absNorm_ne_zero v))
  let V := ((G.cover F).U K C.reg ⊓ (G.cover F).hyper (Spectrum.disc v)).subgroupOf ((G.cover F).points K)
  have e₁ : borelUnipotentImage G F v ⊓ G.integral v = V.map (G.proj F) := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨⟨x, p, rfl⟩, q⟩
      exact ⟨x, ⟨p, ((G.cover F).mem_integral_hyper v).1 ((G.proj_mem_integral F v).1 q)⟩, rfl⟩
    · rintro _ ⟨x, ⟨p, q⟩, rfl⟩
      exact ⟨⟨x, p, rfl⟩, (G.proj_mem_integral F v).2 (((G.cover F).mem_integral_hyper v).2 q)⟩
  have e₂ : (G.cover F).U K C.reg ⊓ (G.cover F).hyper (Spectrum.disc v) = V.map (Subgroup.subtype _) :=
    (Subgroup.map_subgroupOf_eq_of_le (inf_le_left.trans ((G.cover F).U_le_points _))).symm
  have t : tr G v (∑ i, z i • D.coroot i) = G.proj F ((G.cover F).transl v z) := (G.proj_cochar F z _).symm
  rw [← Spectrum.Induce.card_residues, ← (G.cover F).card_orbit z (Spectrum.disc v) dom, Chevalley.ncard_orbit, idx, e₁, e₂,
    ← Subgroup.relIndex_comap, ← Subgroup.relIndex_comap, t]
  congr 1
  ext x
  change (G.proj F _)⁻¹ * G.proj F x * (G.proj F _)⁻¹⁻¹ ∈ G.integral v ↔ _
  rw [← map_inv, ← map_inv, ← map_mul, ← map_mul, G.proj_mem_integral F v, (G.cover F).mem_integral_hyper v]
  rfl

theorem card_cellSet {μ : κ → ℤ} (ρ : ι → ℝ) (one : ∀ j, ∑ i, ρ i * C.A i j = 1) (dom : ∀ i, 0 ≤ D.root i ⬝ᵥ μ) :
    ((cellSet G F v μ).ncard : ℝ) = ((v.asIdeal.absNorm : ℝ) ^ ∑ i, ρ i * (D.root i ⬝ᵥ μ : ℤ)) ^ 2 := by
  obtain ⟨N, ne, z, ζ, zero, e⟩ := exists_multiple D μ
  have dot (i) : C.A i ⬝ᵥ z = N * (D.root i ⬝ᵥ μ) := by
    have := congrArg (D.root i ⬝ᵥ ·) e
    simp only [dotProduct_add, zero, add_zero, root_dot_coroots, dotProduct_smul] at this
    rw [← this, nsmul_eq_mul]
  have domz : C.IsDominant z := fun i => dot i ▸ mul_nonneg (by simp) (dom i)
  obtain ⟨M, sum⟩ : ∃ M : ℕ, 2 * ∑ i, z i = M := Int.eq_ofNat_of_zero_le <| by
    rw [Finset.mul_sum]
    change 0 ≤ (2 : ι → ℤ) ⬝ᵥ z
    rw [← C.sum_pos_roots, sum_dotProduct]
    exact Finset.sum_nonneg fun α m => domz.nonneg (Finset.mem_filter.1 m).2.mem_cone
  have count : (cellSet G F v μ).ncard ^ N = v.asIdeal.absNorm ^ M := by
    rw [ncard_cellSet, ← ((contracts G F v dom).pow N).2, show tr G v μ ^ N = tr G v (N • μ) from (tor_nsmul G _ μ N).symm, e, tr_add,
      idx_central (h := tr G v ζ) (commute_central G zero _), idx_coroots G F v domz, sum, Int.toNat_natCast]
  have expo : (∑ i, ρ i * (D.root i ⬝ᵥ μ : ℤ)) * (2 * N : ℕ) = (M : ℝ) := by
    have p : ∑ i, ρ i * (C.A i ⬝ᵥ z : ℤ) = ∑ i, (z i : ℝ) := by
      simp only [dotProduct, Int.cast_sum, Int.cast_mul, Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      simp [← Finset.sum_mul, one]
    have q : 2 * ∑ i, (z i : ℝ) = M := by exact_mod_cast sum
    rw [← q, ← p, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dot]
    push_cast
    ring
  refine (pow_left_inj₀ (by positivity) (by positivity) ne).1 ?_
  rw [← pow_mul, ← Real.rpow_mul_natCast (by positivity), expo, Real.rpow_natCast]
  exact_mod_cast count

end SectionsAndComplements.Close.SplitReductiveGroups

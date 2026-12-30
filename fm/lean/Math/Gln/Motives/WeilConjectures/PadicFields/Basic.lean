import Mathlib

namespace Weil

open Cardinal UniformSpace in
theorem exists_isAlgClosed_completeSpace (Q : Type) [NontriviallyNormedField Q]
    [IsUltrametricDist Q] [CharZero Q] (card_le : #Q ≤ 𝔠) :
    ∃ (K : Type) (_ : NontriviallyNormedField K) (_ : NormedAlgebra Q K),
      CompleteSpace K ∧ IsAlgClosed K ∧ #K = 𝔠 := by
  let normed (L : Type) [NormedField L] [NormedSpace Q L] : NontriviallyNormedField L :=
    ⟨NormedSpace.exists_lt_norm Q L 1⟩
  have card_completion {L : Type} [NormedField L] (le : #L ≤ 𝔠) : #(Completion L) ≤ 𝔠 := by
    choose s mem lim using
      fun y : Completion L ↦ mem_closure_iff_seq_limit.1 (Completion.denseRange_coe y)
    choose x hx using mem
    have inj : x.Injective := fun y y' eq ↦
      tendsto_nhds_unique (lim y) ((lim y').congr (by simp [← hx, eq]))
    grw [mk_le_of_injective inj, ← power_def, power_le_power_right le]
    simp
  let C := Completion Q
  let A := AlgebraicClosure C
  have : IsUltrametricDist C := .of_normedAlgebra Q
  let := spectralNorm.normedField C A
  let := spectralNorm.normedAlgebra C A
  let := NormedAlgebra.restrictScalars Q C A
  let K := Completion A
  have : IsUltrametricDist K := .of_normedAlgebra Q
  have := Algebra.charZero_of_charZero Q K
  refine ⟨K, inferInstance, inferInstance, inferInstance, .of_denseRange Completion.denseRange_coe,
    (card_completion ?_).antisymm (continuum_le_cardinal_of_nontriviallyNormedField _)⟩
  grw [Algebra.IsAlgebraic.cardinalMk_le_max C, card_completion card_le, aleph0_le_continuum,
    max_self]

open IsLocalRing Polynomial NormedField Valued in
theorem exists_teichmuller (K F k : Type*) [NormedField K] [IsUltrametricDist K]
    [IsAlgClosed K] [Field F] [Finite F] [Field k] [Algebra k F] [Algebra k 𝓀[K]] :
    ∃ (ι : F →ₐ[k] 𝓀[K]) (τ : MulChar F 𝒪[K]), ∀ x, residue _ (τ x) = ι x := by
  classical
  cases nonempty_fintype F
  let f : 𝒪[K][X] := X ^ Fintype.card Fˣ - C 1
  have monic : f.Monic := monic_X_pow_sub_C 1 Fintype.card_ne_zero
  have splits : f.Splits :=
    .of_splits_map_of_injective 𝒪[K].subtype_injective (IsAlgClosed.splits _) fun _ root ↦
      IsIntegrallyClosed.algebraMap_eq_of_integral (roots_mem_integralClosure monic root)
  have ι : F →ₐ[k] 𝓀[K] := IsSplittingField.lift F (X ^ Fintype.card F - X) <| by
    simpa [f, Fintype.card_eq_card_units_add_one F, pow_succ, sub_mul]
      using (splits.map (residue _)).mul .X
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  obtain ⟨ζ, hζ, eq⟩ : ∃ ζ ∈ nthRoots (Fintype.card Fˣ) (1 : 𝒪[K]), residue _ ζ = ι g := by
    have ne := (monic.map (residue _)).ne_zero
    rw [← Multiset.mem_map, nthRoots, ← splits.roots_map_of_ne_zero ne]
    simpa [f, ← map_pow, ← Units.val_pow_eq_pow_val] using ne
  let τ := MulChar.ofRootOfUnity
    (rootsOfUnity.mkOfPowEq _ ((mem_nthRoots Fintype.card_pos).1 hζ)).2 hg
  have residue_τ : τ.ringHomComp (residue _) = ⟨ι, by simp⟩ := by
    simpa [MulChar.eq_iff hg, τ, MulChar.ofRootOfUnity_spec] using! eq
  exact ⟨ι, τ, DFunLike.congr_fun residue_τ⟩

def dworkCoeff (p β : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => dworkCoeff p β k + β * k.descFactorial (p - 1) * dworkCoeff p β (k - (p - 1))

theorem pow_dvd_dworkCoeff {p n k : ℕ} [hp : Fact p.Prime] (hk : p * 2 * n ≤ k) :
    p ^ n ∣ dworkCoeff p 1 k := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
  have pos := hp.out.pos
  let w (m j : ℕ) : ZMod p := (dworkCoeff p 1 (p * (2 * n + m) + j) / p ^ n :)
  have step (m j) : w (m + 1) (j + 1) = w (m + 1) j + j.descFactorial (p - 1) * w m (j + 1) := by
    unfold w
    rw [← add_assoc, dworkCoeff]
    simp (disch := grind) [Nat.add_div_of_dvd_right, Nat.mul_div_assoc,
      ← descPochhammer_eval_eq_descFactorial]
    grind
  have block {m j} (hj : j < p) : w (m + 1) j = w m p := by
    induction j with
    | zero => rfl
    | succ j ih => simp (disch := omega) [step, ih, Nat.descFactorial_of_lt]
  have last (m) : w (m + 1) p = 0 := by
    simpa [Nat.sub_add_cancel pos, Nat.descFactorial_self, block, pos, ZMod.wilsons_lemma]
      using step m (p - 1)
  rw [pow_succ, ← Nat.dvd_div_iff_mul_dvd (ih (by grind)), ← ZMod.natCast_eq_zero_iff]
  obtain ⟨k, rfl⟩ := Nat.le.dest hk
  calc _ = w (k / p + 2) (k % p) := by grind [Nat.div_add_mod]
    _ = 0 := (block (k.mod_lt pos)).trans (last _)

end Weil

import Gln.Reciprocity.RegularWeight.Statements.WeightChange.LocalFamily
section

namespace ChangeOfWeight
namespace LoAn
open Finset

theorem sum_lb {r : ℕ} (c d : Fin r → ℤ) (X B : ℤ) (hc0 : ∀ i, 0 ≤ c i) (hcX : ∀ i, c i ≤ X)
    (hd : ∀ i, -B ≤ d i) (hB : 0 ≤ B) : -((r : ℤ) * (X * B)) ≤ ∑ i, c i * d i := by
  have hs : ∀ i ∈ (univ : Finset (Fin r)), -(X * B) ≤ c i * d i := by
    intro i _
    have h1 := hc0 i
    have h2 := hcX i
    have h3 := hd i
    nlinarith
  have := Finset.sum_le_sum hs
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  linarith

theorem add_one_le_wtN_sub_wtN {Em : Type} {m r' : ℕ} (h : ℕ) (ν₀ : Em → Fin m → ℤ) (δ : Fin (r' + 1) → Em → Fin m → ℤ)
    (c : Fin (r' + 1) → ℕ) (e : Em) (k k' : Fin m) (X B : ℕ) (hν : ν₀ e k' ≤ ν₀ e k)
    (hl : δ (Fin.last r') e k' < δ (Fin.last r') e k) (hc : ∀ i : Fin r', c i.castSucc ≤ X)
    (hd : ∀ i : Fin r', -(B : ℤ) ≤ δ i.castSucc e k - δ i.castSucc e k')
    (hy : h + 1 + r' * (X * B) ≤ c (Fin.last r')) :
    (h + 1 : ℤ) ≤ wtN ν₀ δ c e k - wtN ν₀ δ c e k' := by
  unfold wtN
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  have s := sum_lb (fun i => (c i.castSucc : ℤ)) (fun i => δ i.castSucc e k - δ i.castSucc e k') X B
    (fun i => Int.natCast_nonneg _) (fun i => by exact_mod_cast hc i) hd (Int.natCast_nonneg _)
  have e1 : ∑ i : Fin r', (c i.castSucc : ℤ) * δ i.castSucc e k - ∑ i : Fin r', (c i.castSucc : ℤ) * δ i.castSucc e k'
      = ∑ i : Fin r', (c i.castSucc : ℤ) * (δ i.castSucc e k - δ i.castSucc e k') := by
    rw [← sum_sub_distrib]
    simp only [mul_sub]
  have hcl : (c (Fin.last r') : ℤ) ≤ (c (Fin.last r') : ℤ) * (δ (Fin.last r') e k - δ (Fin.last r') e k') := by
    have : (1 : ℤ) ≤ δ (Fin.last r') e k - δ (Fin.last r') e k' := by omega
    nlinarith [Int.natCast_nonneg (c (Fin.last r'))]
  have hy' : ((h + 1 + r' * (X * B) : ℕ) : ℤ) ≤ (c (Fin.last r') : ℤ) := by exact_mod_cast hy
  push_cast at hy'
  nlinarith

end LoAn
end ChangeOfWeight
end
section

namespace ChangeOfWeight
namespace LoAn
open Finset

theorem nat_big (p h r' Z B P : ℕ) (hp : 2 ≤ p) (hP : 1 ≤ P) :
    h + 1 + r' * ((Z + P) * (2 * B)) ≤ P * p ^ (h + 1 + r' * ((Z + 1) * (2 * B))) := by
  have h1 : h + 1 + r' * ((Z + 1) * (2 * B)) < 2 ^ (h + 1 + r' * ((Z + 1) * (2 * B))) := Nat.lt_two_pow_self
  have h2 := Nat.pow_le_pow_left hp (h + 1 + r' * ((Z + 1) * (2 * B)))
  have h3 : P * (h + 1 + r' * ((Z + 1) * (2 * B))) ≤ P * p ^ (h + 1 + r' * ((Z + 1) * (2 * B))) :=
    Nat.mul_le_mul_left P (by omega)
  have h5 : Z + P ≤ P * (Z + 1) := by nlinarith
  have h6 : r' * ((Z + P) * (2 * B)) ≤ P * (r' * ((Z + 1) * (2 * B))) := by
    calc r' * ((Z + P) * (2 * B)) ≤ r' * ((P * (Z + 1)) * (2 * B)) := by gcongr
      _ = P * (r' * ((Z + 1) * (2 * B))) := by ring
  have h7 : h + 1 ≤ P * (h + 1) := by nlinarith
  rw [mul_add] at h3
  omega

theorem antitone_of_gap {m : ℕ} (f : Fin m → ℤ)
    (hf : ∀ (k : ℕ) (hk : k + 1 < m), f ⟨k + 1, hk⟩ ≤ f ⟨k, by omega⟩) : Antitone f := by
  cases m with
  | zero => exact fun a => a.elim0
  | succ m' => exact Fin.antitone_iff_succ_le.2 fun i => hf i (by omega)

theorem bigG_wtN_of_le_last {Em : Type} {m r' : ℕ} (h : ℕ) (S : Finset Em) (ν₀ : Em → Fin m → ℤ)
    (δ : Fin (r' + 1) → Em → Fin m → ℤ) (c : Fin (r' + 1) → ℕ) (X B : ℕ)
    (hν : ∀ e, Antitone (ν₀ e)) (hδ0 : ∀ i, ∀ e ∉ S, δ i e = 0)
    (hlast : ∀ e ∈ S, StrictAnti (δ (Fin.last r') e)) (hB : ∀ i e k, (δ i e k).natAbs ≤ B)
    (hci : ∀ i : Fin r', c i.castSucc ≤ X) (hy : h + 1 + r' * (X * (2 * B)) ≤ c (Fin.last r')) :
    IsDominantWithGaps S h (wtN ν₀ δ c) := by
  have gapS : ∀ e ∈ S, ∀ (k : ℕ) (hk : k + 1 < m),
      (h + 1 : ℤ) ≤ wtN ν₀ δ c e ⟨k, by omega⟩ - wtN ν₀ δ c e ⟨k + 1, hk⟩ := by
    intro e he k hk
    refine add_one_le_wtN_sub_wtN h ν₀ δ c e _ _ X (2 * B) (hν e (Fin.mk_le_mk.2 (by omega)))
      ((hlast e he) (Fin.mk_lt_mk.2 (by omega))) hci (fun i => ?_) hy
    have := hB i.castSucc e ⟨k, by omega⟩
    have := hB i.castSucc e ⟨k + 1, hk⟩
    push_cast
    omega
  refine ⟨fun e => ?_, fun e he k hk => ?_⟩
  · by_cases he : e ∈ S
    · exact antitone_of_gap _ fun k hk => by have := gapS e he k hk; omega
    · have : wtN ν₀ δ c e = ν₀ e := by
        funext j
        simp [wtN, hδ0 _ e he]
      rw [this]
      exact hν e
  · have := gapS e he k hk
    simp only [Fin.eta] at this
    unfold MinorMonomialLattice.wMult
    rw [dif_pos hk]
    omega

end LoAn

theorem accNHolds : ChangeOfWeight.T.ClassicalIndexAccumulation := by
  intro Em _ m r p h S ν₀ δ n₀ hp hν hδ0 hlast
  cases r with
  | zero => exact ⟨fun _ _ => 0, fun i => i.elim0, fun t n ht => absurd ht (Nat.not_lt_zero _)⟩
  | succ r' =>
    classical
    have hB : ∀ i e k, (δ i e k).natAbs ≤ ∑ x : Fin (r' + 1) × Em × Fin m, (δ x.1 x.2.1 x.2.2).natAbs :=
      fun i e k => Finset.single_le_sum (f := fun x : Fin (r' + 1) × Em × Fin m => (δ x.1 x.2.1 x.2.2).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ (i, e, k))
    have hZ : ∀ i, n₀ i ≤ ∑ j, n₀ j := fun i =>
      Finset.single_le_sum (f := n₀) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have hM : ∀ (n : Fin (r' + 1) → ℕ) i, n i ≤ ∑ j, n j := fun n i =>
      Finset.single_le_sum (f := n) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have hp2 := hp.two_le
    refine ⟨fun i n => if i = Fin.last r' then n₀ i + p ^ ((∑ j, n j) + (h + 1 + r' * (((∑ j, n₀ j) + 1) *
      (2 * ∑ x : Fin (r' + 1) × Em × Fin m, (δ x.1 x.2.1 x.2.2).natAbs)))) else n₀ i + p ^ (n i), ?_, ?_⟩
    · intro i n
      by_cases hi : i = Fin.last r'
      · refine ⟨_, ?_, if_pos hi⟩
        exact le_trans (hM n i) (Nat.le_add_right _ _)
      · exact ⟨n i, le_rfl, if_neg hi⟩
    · intro t n ht
      have hP : 1 ≤ p ^ (∑ j, n j) := Nat.one_le_pow _ _ (by omega)
      refine LoAn.bigG_wtN_of_le_last h S ν₀ δ _ ((∑ j, n₀ j) + p ^ (∑ j, n j)) _ hν hδ0
        (fun e he => hlast (Fin.last r') (by simp) e he) hB (fun i => ?_) ?_
      · have h1 := hZ i.castSucc
        have h2 : p ^ (n i.castSucc) ≤ p ^ (∑ j, n j) := Nat.pow_le_pow_right (by omega) (hM n _)
        have h3 : i.castSucc ≠ Fin.last r' := (Fin.castSucc_lt_last i).ne
        dsimp only
        rw [if_neg h3]
        split_ifs <;> omega
      · have hl : ¬ ((Fin.last r' : Fin (r' + 1)) : ℕ) < t := by simp; omega
        dsimp only
        rw [if_neg hl, if_pos rfl, pow_add]
        exact le_trans (LoAn.nat_big p h r' _ _ _ hp2 hP) (Nat.le_add_left _ _)

end ChangeOfWeight
end
section

noncomputable section
namespace ChangeOfWeight
namespace LocalLengthIsomorphism

variable {T : Type} [CommRing T]

theorem localLength_eq_of_linearEquiv (P : Ideal T) [P.IsPrime] {M N : Type} [AddCommGroup M] [Module T M] [AddCommGroup N]
    [Module T N] (e : M ≃ₗ[T] N) : lgP P M = lgP P N := by
  unfold lgP
  have hl : ∀ y, LocalizedModule.map P.primeCompl (e.symm : N →ₗ[T] M)
      (LocalizedModule.map P.primeCompl (e : M →ₗ[T] N) y) = y := by
    intro y
    induction y using LocalizedModule.induction_on with
    | h x s => simp [LocalizedModule.map_mk]
  have hr : ∀ y, LocalizedModule.map P.primeCompl (e : M →ₗ[T] N)
      (LocalizedModule.map P.primeCompl (e.symm : N →ₗ[T] M) y) = y := by
    intro y
    induction y using LocalizedModule.induction_on with
    | h x s => simp [LocalizedModule.map_mk]
  have hb : Function.Bijective (LocalizedModule.map P.primeCompl (e : M →ₗ[T] N)) :=
    ⟨Function.LeftInverse.injective hl, Function.RightInverse.surjective hr⟩
  exact (LinearEquiv.ofBijective _ hb).length_eq

theorem subKill {M : Type} [AddCommGroup M] [Module T M] (u : T) (hu : IsUnit u)
    (h : ∀ v : M, u • v = 0) : Subsingleton M := by
  obtain ⟨w, rfl⟩ := hu
  have key : ∀ a : M, a = 0 := fun a => by
    calc a = ((w⁻¹ : Tˣ) : T) • ((w : T) • a) := by rw [smul_smul, Units.inv_mul, one_smul]
      _ = 0 := by rw [h a, smul_zero]
  exact ⟨fun a b => by rw [key a, key b]⟩

theorem longExact_bijective_of_subsingleton (L : LongExactSequence₂ T) (j : ℕ) (h2 : ∀ i, Subsingleton (L.X (3 * i + 2))) :
    Function.Bijective (L.f (3 * j)) := by
  constructor
  · rcases j with _ | i
    · exact L.inj
    · rw [show 3 * (i + 1) = 3 * i + 2 + 1 by ring]
      rw [← LinearMap.ker_eq_bot, ← L.ex (3 * i + 2)]
      have := h2 i
      rw [eq_bot_iff]
      rintro _ ⟨y, rfl⟩
      rw [Subsingleton.elim y 0, map_zero]
      exact Submodule.zero_mem _
  · rw [← LinearMap.range_eq_top, L.ex, LinearMap.ker_eq_top]
    have := h2 j
    ext v
    exact Subsingleton.elim (α := L.X (3 * j + 2)) _ _

end LocalLengthIsomorphism
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace LocalLengthIsomorphism

theorem finChiEq {T : Type} [CommRing T] {Ob : Type 1} (K : DeltaFunctor T Ob) (a b : Ob)
    (hl : ∀ (P : Ideal T) [P.IsPrime] (j : ℕ), lgP P (K.K j a) = lgP P (K.K j b))
    (P : Ideal T) [P.IsPrime] : (K.Fin P a ↔ K.Fin P b) ∧ K.chi P a = K.chi P b := by
  refine ⟨?_, ?_⟩
  · unfold DeltaFunctor.Fin
    simp only [hl P]
  · unfold DeltaFunctor.chi alternatingLength
    simp only [hl P]

theorem goodIff {T : Type} [CommRing T] {Ob : Type 1} (K : DeltaFunctor T Ob) (a b : Ob)
    (hl : ∀ (P : Ideal T) [P.IsPrime] (j : ℕ), lgP P (K.K j a) = lgP P (K.K j b))
    (m : Ideal T) (d : ℕ) : Good K a m d ↔ Good K b m d := by
  constructor
  · rintro ⟨ξ, hξ, h1, h2, h3, h4⟩
    have hc := finChiEq K a b hl ξ
    exact ⟨ξ, hξ, h1, h2, hc.1.1 h3, hc.2 ▸ h4⟩
  · rintro ⟨ξ, hξ, h1, h2, h3, h4⟩
    have hc := finChiEq K a b hl ξ
    exact ⟨ξ, hξ, h1, h2, hc.1.2 h3, hc.2.symm ▸ h4⟩

end LocalLengthIsomorphism

theorem latIsoHolds : ChangeOfWeight.T.LatIso := by
  intro A Δ T _ _ _ α p K M V hp hS hK hL
  obtain ⟨C, c, hs, hc⟩ := hL
  have hu : IsUnit (α (((p : ℕ) : A) ^ c)) := by
    rw [map_pow, map_natCast]
    exact hp.pow c
  have hz : ∀ j, Subsingleton (K.K j C) := fun j => LocalLengthIsomorphism.subKill _ hu (hK _ C hc j)
  obtain ⟨L, hLe⟩ := K.existsLongExactSequence M V C (hS _ _ _ hs)
  have h2 : ∀ i, Subsingleton (L.X (3 * i + 2)) := fun i => by
    have := hz i
    exact (hLe i).2.2.some.toEquiv.subsingleton
  have iso : ∀ j, Nonempty (K.K j M ≃ₗ[T] K.K j V) := fun j =>
    ⟨((hLe j).1.some.symm.trans (LinearEquiv.ofBijective _ (LocalLengthIsomorphism.longExact_bijective_of_subsingleton L j h2))).trans (hLe j).2.1.some⟩
  refine ⟨iso, fun m d => LocalLengthIsomorphism.goodIff K M V (fun P _ j => LocalLengthIsomorphism.localLength_eq_of_linearEquiv P (iso j).some) m d⟩

end ChangeOfWeight
end
end

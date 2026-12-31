import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.CharacterSums
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamilyAllRanks.JacobiAndGaussSums
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
section

open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.TorusJacobiSums
open DworkFamily DworkFamily.M

def fq (P : Ideal Zb) (Q : ℕ) : Finset (Zb ⧸ P) :=
  if h : {x : Zb ⧸ P | x ^ Q = x}.Finite then h.toFinset else ∅
def residueFieldNonzeroElements (P : Ideal Zb) (Q : ℕ) : Finset (Zb ⧸ P) := (fq P Q).filter (· ≠ 0)
def torusPointCount {s : ℕ} (m : ℕ) (P : Ideal Zb) (F : (Fin s → Zb ⧸ P) → Zb ⧸ P) (H : Set (Fin s → Zb ⧸ P))
    (a : Fin s → ℕ) (Q : ℕ) : Qb :=
  ((Nat.card H : Qb) * ((Q : Qb) - 1))⁻¹ * ∑ᶠ (ξ : Fin s → Zb ⧸ P) (_ : ξ ∈ H),
    (∏ i, tch m P (ξ i) ^ a i)⁻¹ *
      (Nat.card {x : Fin s → Zb ⧸ P // (∀ i, x i ≠ 0) ∧ F x = 0 ∧ ∀ i, x i ^ Q = ξ i * x i} : Qb)
def tor (N n u : ℕ) (P : Ideal Zb) (c τ : Zb ⧸ P) (Q : ℕ) : Qb :=
  torusPointCount N P (dw N c τ) {ξ | (∀ k, ξ k ^ N = 1) ∧ ∏ k, ξ k = 1} (labelNat N n u) Q
def TorusJacobiSum₃ (N : ℕ) (P : Ideal Zb) (Q : ℕ) (b : Fin N → ZMod N) : Qb :=
  ∑ y ∈ (Fintype.piFinset fun _ : Fin N => residueFieldNonzeroElements P Q).filter (fun y => ∑ k, y k = 0),
    ∏ k, chr N P Q (y k) ^ (b k).val
def bj (N n u : ℕ) (j : ZMod N) : Fin N → ZMod N := fun k => j - lab N n u (k.val : ZMod N)

def SkFin : Prop := ∀ (N : ℕ) (P : Ideal Zb) (Q : ℕ), Std N P Q →
  (∀ x, x ∈ fq P Q ↔ x ^ Q = x) ∧ (fq P Q).card = Q
def SkStd : Prop := ∀ (N : ℕ) (P : Ideal Zb), 0 < N → P.IsMaximal → (N : Zb) ∉ P →
  (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P).Prime → Std N P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P)
def SkConj : Prop := ∀ N : ℕ, 0 < N → ∃ g : G, ∀ z : Qb, z ^ N = 1 → g z = z⁻¹
def SkMove : Prop := ∀ (N : ℕ) (g : G) (P : Ideal Zb), P.IsMaximal → (g • P).IsMaximal ∧
  GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) (g • P) = GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P ∧ ∀ x : ℕ, (x : Zb) ∉ P → (x : Zb) ∉ g • P
def SkSplit : Prop := ∀ (N n u : ℕ) (P : Ideal Zb) (Q : ℕ) (c : Zb ⧸ P), IsDworkParameterAnyRank N n u → Std N P Q →
  c ∈ FQx P Q → ∃ bd : Qb, (∀ τ : Zb ⧸ P, τ ^ Q = τ → cnt N n u P c τ Q = tor N n u P c τ Q + bd) ∧
    ∑ τ ∈ fq P Q, tor N n u P c τ Q = 0
def SkFour : Prop := ∀ (N n u : ℕ) (P : Ideal Zb) (Q : ℕ) (i : ZMod N), IsDworkParameterAnyRank N n u → Std N P Q →
  TorusJacobiSum₃ N P Q (bj N n u i) = ∑ c ∈ residueFieldNonzeroElements P Q, chr N P Q c ^ i.val * tor N n u P c 0 Q
def SkNorm : Prop := ∀ (N n u : ℕ) (P : Ideal Zb) (Q : ℕ) (j : ZMod N), IsDworkParameterAnyRank N n u → Q.Prime → Std N P Q → j ≠ 0 →
  TorusJacobiSum₃ N P Q (bj N n u j) * TorusJacobiSum₃ N P Q (-bj N n u j) =
    ((Q : Qb) - 1) ^ 2 * (Q : Qb) ^ (if MemPowersMod N n u j then N - 2 else N - 3)
def SkGal : Prop := ∀ (N : ℕ) (P : Ideal Zb) (Q : ℕ) (g : G) (b : Fin N → ZMod N), Std N P Q →
  (∀ z : Qb, z ^ N = 1 → g z = z⁻¹) → TorusJacobiSum₃ N (g • P) Q b = TorusJacobiSum₃ N P Q (-b)
def SkInt : Prop := ∀ (N n u : ℕ) (P : Ideal Zb) (Q : ℕ), IsDworkParameterAnyRank N n u → Std N P Q →
  (∀ c τ : Zb ⧸ P, ∃ z : Zb, (N : Qb) ^ (N - 1) * ((Q : Qb) - 1) * cnt N n u P c τ Q = z) ∧
  (∀ b, ∃ z : Zb, TorusJacobiSum₃ N P Q b = z) ∧ (∀ c, ∃ z : Zb, chr N P Q c = z) ∧
  ∀ c : Zb ⧸ P, c ^ ((Q - 1) / N) = 1 → chr N P Q c = 1

end DeRhamReciprocity.MonodromyResidualImage.TorusJacobiSums
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.TorusCharacterSums
open DworkFamily DworkFamily.M DeRhamReciprocity.MonodromyResidualImage.TorusJacobiSums

def DworkGroup (N : ℕ) (P : Ideal Zb) : Set (Fin N → Zb ⧸ P) := {ξ | (∀ k, ξ k ^ N = 1) ∧ ∏ k, ξ k = 1}
def TorusNormalisingFactor (N : ℕ) (P : Ideal Zb) (Q : ℕ) : Qb := ((Nat.card (DworkGroup N P) : Qb) * ((Q : Qb) - 1))⁻¹
def TT (N : ℕ) (P : Ideal Zb) (Q : ℕ) : Finset (Fin N → Zb ⧸ P) :=
  Fintype.piFinset fun _ => residueFieldNonzeroElements P ((Q - 1) * N + 1)
def chi (N n u : ℕ) (P : Ideal Zb) (Q : ℕ) (x : Fin N → Zb ⧸ P) : Qb :=
  ∏ i, tch N P (x i ^ (Q - 1)) ^ labelNat N n u i

def TorusCountInCoordinates : Prop := ∀ (N n u : ℕ) (P : Ideal Zb) (Q : ℕ) (c τ : Zb ⧸ P), IsDworkParameterAnyRank N n u → Std N P Q →
  tor N n u P c τ Q = TorusNormalisingFactor N P Q * ∑ x ∈ TT N P Q,
    if dw N c τ x = 0 ∧ ∏ i, x i ^ (Q - 1) = 1 then (chi N n u P Q x)⁻¹ else 0
def Bd : Prop := ∀ (N n u : ℕ) (P : Ideal Zb) (Q : ℕ) (c : Zb ⧸ P), IsDworkParameterAnyRank N n u → Std N P Q →
  ∃ bd : Qb, ∀ τ : Zb ⧸ P, cnt N n u P c τ Q = tor N n u P c τ Q + bd
def Fib : Prop := ∀ (N n u : ℕ) (P : Ideal Zb) (Q : ℕ) (c : Zb ⧸ P) (x : Fin N → Zb ⧸ P),
  IsDworkParameterAnyRank N n u → Std N P Q → c ∈ FQx P Q → x ∈ TT N P Q → ∏ i, x i ^ (Q - 1) = 1 →
  ((fq P Q).filter (fun τ => dw N c τ x = 0)).card = 1
def TorusCharacterSumVanishes : Prop := ∀ (N n u : ℕ) (P : Ideal Zb) (Q : ℕ), IsDworkParameterAnyRank N n u → Std N P Q →
  ∑ x ∈ TT N P Q, (if ∏ i, x i ^ (Q - 1) = 1 then (chi N n u P Q x)⁻¹ else 0) = 0
def RootsOfUnityProductOneCard : Prop := ∀ (N : ℕ) (P : Ideal Zb) (Q : ℕ), 0 < N → Std N P Q → Nat.card (DworkGroup N P) = N ^ (N - 1)
def TorusCountAtZeroAsPowerSum : Prop := ∀ (N n u : ℕ) (P : Ideal Zb) (Q : ℕ) (c : Zb ⧸ P), IsDworkParameterAnyRank N n u → Std N P Q →
  tor N n u P c 0 Q = (N : Qb) * ((Q : Qb) - 1)⁻¹ * ∑ y ∈ Fintype.piFinset (fun _ : Fin N => residueFieldNonzeroElements P Q),
    if (∑ k : Fin N, (if k.val = 0 then c else 1) * y k = 0 ∧ ∏ k, chr N P Q (y k) = 1) then
      (∏ k, chr N P Q (y k) ^ labelNat N n u k)⁻¹ else 0
def ChrMu : Prop := ∀ (N : ℕ) (P : Ideal Zb) (Q : ℕ) (c : Zb ⧸ P), 0 < N → Std N P Q → c ∈ residueFieldNonzeroElements P Q →
  chr N P Q c ^ N = 1
def Orth : Prop := ∀ (N : ℕ) (P : Ideal Zb) (Q : ℕ) (m : ℕ), 0 < N → Std N P Q →
  ∑ c ∈ residueFieldNonzeroElements P Q, chr N P Q c ^ m = if N ∣ m then (Q : Qb) - 1 else 0
def Sub : Prop := ∀ (N : ℕ) (P : Ideal Zb) (Q : ℕ) (c : Zb ⧸ P) (e : Fin N → ℕ), 0 < N → Std N P Q →
  c ∈ residueFieldNonzeroElements P Q →
  ∑ y ∈ Fintype.piFinset (fun _ : Fin N => residueFieldNonzeroElements P Q),
    (if ∑ k : Fin N, (if k.val = 0 then c else 1) * y k = 0 then ∏ k, chr N P Q (y k) ^ e k else 0) =
  (∏ k : Fin N, if k.val = 0 then (chr N P Q c ^ e k)⁻¹ else 1) *
    ∑ y ∈ (Fintype.piFinset fun _ : Fin N => residueFieldNonzeroElements P Q).filter (fun y => ∑ k, y k = 0), ∏ k, chr N P Q (y k) ^ e k

end DeRhamReciprocity.MonodromyResidualImage.TorusCharacterSums
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.PointCountFourierSplit
open DworkFamily DworkFamily.M DeRhamReciprocity.MonodromyResidualImage.TorusJacobiSums DeRhamReciprocity.MonodromyResidualImage.TorusCharacterSums

theorem skSplit_of (hTX : TorusCountInCoordinates) (hBd : Bd) (hFib : Fib) (hChi : TorusCharacterSumVanishes) : SkSplit := by
  intro N n u P Q c hpar hstd hc
  obtain ⟨bd, hbd⟩ := hBd N n u P Q c hpar hstd
  refine ⟨bd, fun τ _ => hbd τ, ?_⟩
  simp_rw [hTX N n u P Q c _ hpar hstd]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have key : ∀ x ∈ TT N P Q, ∑ τ ∈ fq P Q,
      (if dw N c τ x = 0 ∧ ∏ i, x i ^ (Q - 1) = 1 then (chi N n u P Q x)⁻¹ else 0)
      = if ∏ i, x i ^ (Q - 1) = 1 then (chi N n u P Q x)⁻¹ else 0 := by
    intro x hx
    by_cases hA : ∏ i, x i ^ (Q - 1) = 1
    · simp only [hA, and_true, if_true]
      rw [← Finset.sum_filter, Finset.sum_const, hFib N n u P Q c x hpar hstd hc hx hA, one_smul]
    · simp [hA]
  rw [Finset.sum_congr rfl key, hChi N n u P Q hpar hstd, mul_zero]

theorem pow_val_sub_eq_mul_inv {N : ℕ} [NeZero N] {w : Qb} (hw : w ^ N = 1) (a b : ZMod N) :
    w ^ (a - b).val = w ^ a.val * (w ^ b.val)⁻¹ := by
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [zero_pow (NeZero.ne N)] at hw
    exact zero_ne_one hw
  have h1 : w ^ a.val = w ^ ((a - b).val + b.val) := by
    rw [pow_eq_pow_mod a.val hw, pow_eq_pow_mod ((a - b).val + b.val) hw, ← ZMod.val_add, sub_add_cancel,
      Nat.mod_eq_of_lt (ZMod.val_lt a)]
  rw [h1, pow_add, mul_inv_cancel_right₀ (pow_ne_zero _ hw0)]

theorem geo {N : ℕ} {z : Qb} (hz : z ^ N = 1) :
    ∑ j ∈ Finset.range N, z ^ j = if z = 1 then (N : Qb) else 0 := by
  split_ifs with h
  · simp [h]
  · rw [geom_sum_eq h, hz, sub_self, zero_div]

theorem ind_step (N n u : ℕ) (P : Ideal Zb) (Q : ℕ) (hN : 0 < N) (y : Fin N → Zb ⧸ P)
    (hy : ∀ k, chr N P Q (y k) ^ N = 1) (A : Prop) :
    (if A ∧ ∏ k, chr N P Q (y k) = 1 then (∏ k, chr N P Q (y k) ^ labelNat N n u k)⁻¹ else 0) =
      (N : Qb)⁻¹ * ∑ j ∈ Finset.range N,
        (if A then ∏ k, chr N P Q (y k) ^ (bj N n u (j : ZMod N) k).val else 0) := by
  have : NeZero N := ⟨hN.ne'⟩
  have hz : (∏ k, chr N P Q (y k)) ^ N = 1 := by
    rw [← Finset.prod_pow]
    exact Finset.prod_eq_one (fun k _ => hy k)
  have hterm : ∀ j ∈ Finset.range N, ∏ k, chr N P Q (y k) ^ (bj N n u (j : ZMod N) k).val =
      (∏ k, chr N P Q (y k)) ^ j * (∏ k, chr N P Q (y k) ^ labelNat N n u k)⁻¹ := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [← Finset.prod_pow, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun k _ => ?_)
    simp only [bj, labelNat]
    rw [pow_val_sub_eq_mul_inv (hy k), ZMod.val_cast_of_lt hj]
  have hN0 : (N : Qb) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  by_cases hA : A
  · simp only [hA, true_and, if_true]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, geo hz]
    split_ifs with h1
    · rw [inv_mul_cancel_left₀ hN0]
    · simp
  · simp [hA]

theorem skFour_of (hYf : TorusCountAtZeroAsPowerSum) (hMu : ChrMu) (hOrth : Orth) (hSub : Sub) : SkFour := by
  intro N n u P Q i hpar hstd
  have hN : 0 < N := by have := hpar.three; omega
  have : NeZero N := ⟨hN.ne'⟩
  have hQ1 : ((Q : Qb) - 1) ≠ 0 := by
    obtain ⟨-, -, hQ, -⟩ := hstd
    rw [sub_ne_zero]
    exact_mod_cast (ne_of_gt hQ)
  have hN0 : (N : Qb) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have htor : ∀ c ∈ residueFieldNonzeroElements P Q, tor N n u P c 0 Q = ((Q : Qb) - 1)⁻¹ * ∑ j ∈ Finset.range N,
      (chr N P Q c ^ ((j : ZMod N)).val)⁻¹ * TorusJacobiSum₃ N P Q (bj N n u (j : ZMod N)) := by
    intro c hc
    rw [hYf N n u P Q c hpar hstd]
    rw [Finset.sum_congr rfl (fun y hy => ind_step N n u P Q hN y
      (fun k => hMu N P Q (y k) hN hstd (Fintype.mem_piFinset.1 hy k)) _), ← Finset.mul_sum,
      Finset.sum_comm]
    have hj : ∀ j ∈ Finset.range N, ∑ y ∈ Fintype.piFinset (fun _ : Fin N => residueFieldNonzeroElements P Q),
        (if ∑ k : Fin N, (if k.val = 0 then c else 1) * y k = 0 then
          ∏ k, chr N P Q (y k) ^ (bj N n u (j : ZMod N) k).val else 0) =
        (chr N P Q c ^ ((j : ZMod N)).val)⁻¹ * TorusJacobiSum₃ N P Q (bj N n u (j : ZMod N)) := by
      intro j _
      rw [hSub N P Q c (fun k => (bj N n u (j : ZMod N) k).val) hN hstd hc, TorusJacobiSum₃]
      congr 1
      rw [Finset.prod_eq_single (⟨0, hN⟩ : Fin N)]
      · simp [bj, lab]
      · intro b _ hb
        rw [if_neg]
        intro h
        exact hb (Fin.ext h)
      · simp
    rw [Finset.sum_congr rfl hj]
    field_simp
  have hstep : ∀ c ∈ residueFieldNonzeroElements P Q, chr N P Q c ^ i.val * tor N n u P c 0 Q = ∑ j ∈ Finset.range N,
      ((Q : Qb) - 1)⁻¹ * TorusJacobiSum₃ N P Q (bj N n u (j : ZMod N)) * chr N P Q c ^ (i - (j : ZMod N)).val := by
    intro c hc
    rw [htor c hc, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [pow_val_sub_eq_mul_inv (hMu N P Q c hN hstd hc)]
    ring
  rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun j _ => (Finset.mul_sum _ _ _).symm)]
  simp_rw [hOrth N P Q _ hN hstd]
  rw [Finset.sum_eq_single i.val]
  · rw [ZMod.natCast_zmod_val, sub_self, ZMod.val_zero, if_pos (dvd_zero N)]
    field_simp
  · intro j hj hne
    rw [if_neg, mul_zero]
    intro hd
    apply hne
    have h0 : ((i - (j : ZMod N)).val : ZMod N) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hd
    rw [ZMod.natCast_zmod_val, sub_eq_zero] at h0
    rw [h0, ZMod.val_cast_of_lt (Finset.mem_range.1 hj)]
  · intro h
    exact absurd (Finset.mem_range.2 (ZMod.val_lt i)) h

end DeRhamReciprocity.MonodromyResidualImage.PointCountFourierSplit
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.FiniteFieldTorusPoints
open DworkFamily DworkFamily.M DeRhamReciprocity.MonodromyResidualImage.TorusJacobiSums DeRhamReciprocity.MonodromyResidualImage.TorusCharacterSums

theorem pow_one_iff (P : Ideal Zb) [P.IsMaximal] {M : ℕ} (hM : 2 ≤ M) (x : Zb ⧸ P) :
    (x ^ M = x ∧ x ≠ 0) ↔ x ^ (M - 1) = 1 := by
  have hM' : M = (M - 1) + 1 := by omega
  constructor
  · rintro ⟨h, h0⟩
    rw [hM', pow_succ] at h
    exact mul_right_cancel₀ h0 (h.trans (one_mul x).symm)
  · intro h
    refine ⟨by rw [hM', pow_succ, h, one_mul], ?_⟩
    rintro rfl
    rw [zero_pow (by omega)] at h
    exact zero_ne_one h

theorem finite_setOf_pow_eq_self₄ (P : Ideal Zb) [P.IsMaximal] {M : ℕ} (hM : 2 ≤ M) : {x : Zb ⧸ P | x ^ M = x}.Finite := by
  refine ((Polynomial.nthRootsFinset (M - 1) (1 : Zb ⧸ P)) ∪ {0} : Finset _).finite_toSet.subset ?_
  intro x hx
  have hx' : x ^ M = x := hx
  by_cases h0 : x = 0
  · simp [h0]
  · have := (pow_one_iff P hM x).1 ⟨hx', h0⟩
    simp [Polynomial.mem_nthRootsFinset (by omega : 0 < M - 1), this]

theorem mem_fq_iff_pow_eq (P : Ideal Zb) [P.IsMaximal] {M : ℕ} (hM : 2 ≤ M) (x : Zb ⧸ P) : x ∈ fq P M ↔ x ^ M = x := by
  rw [fq, dif_pos (finite_setOf_pow_eq_self₄ P hM), Set.Finite.mem_toFinset]
  rfl

theorem mem_residueFieldNonzeroElements_iff (P : Ideal Zb) [P.IsMaximal] {M : ℕ} (hM : 2 ≤ M) (x : Zb ⧸ P) :
    x ∈ residueFieldNonzeroElements P M ↔ x ^ M = x ∧ x ≠ 0 := by
  rw [residueFieldNonzeroElements, Finset.mem_filter, mem_fq_iff_pow_eq P hM]

theorem mem_TT (N : ℕ) (P : Ideal Zb) [P.IsMaximal] (Q : ℕ) (hQ : 1 < Q) (hN : 0 < N)
    (x : Fin N → Zb ⧸ P) : x ∈ TT N P Q ↔ ∀ i, x i ^ ((Q - 1) * N) = 1 := by
  have h1 : 1 ≤ (Q - 1) * N := Nat.mul_le_mul (show 1 ≤ Q - 1 by omega) (show 1 ≤ N by omega)
  have hM : 2 ≤ (Q - 1) * N + 1 := by omega
  simp only [TT, Fintype.mem_piFinset]
  refine forall_congr' (fun i => ?_)
  rw [mem_residueFieldNonzeroElements_iff P hM, pow_one_iff P hM, Nat.add_sub_cancel]

theorem pow_sub_one_eq_of_pow_eq_mul₃ (P : Ideal Zb) [P.IsMaximal] {Q : ℕ} (hQ : 1 ≤ Q) {x ξ : Zb ⧸ P} (hx : x ≠ 0)
    (h : x ^ Q = ξ * x) : x ^ (Q - 1) = ξ := by
  rw [← Nat.sub_add_cancel hQ, pow_succ] at h
  exact mul_right_cancel₀ hx h

theorem ne_of_TT (N : ℕ) (P : Ideal Zb) [P.IsMaximal] (Q : ℕ) (hQ : 1 < Q) (hN : 0 < N)
    {x : Fin N → Zb ⧸ P} (hx : x ∈ TT N P Q) (i : Fin N) : x i ≠ 0 := by
  intro h0
  have := (mem_TT N P Q hQ hN x).1 hx i
  have h1 : 1 ≤ (Q - 1) * N := Nat.mul_le_mul (show 1 ≤ Q - 1 by omega) (show 1 ≤ N by omega)
  rw [h0, zero_pow (by omega)] at this
  exact zero_ne_one this

end DeRhamReciprocity.MonodromyResidualImage.FiniteFieldTorusPoints
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.TorusCountInnerSum
open DworkFamily DworkFamily.M DeRhamReciprocity.MonodromyResidualImage.TorusJacobiSums DeRhamReciprocity.MonodromyResidualImage.TorusCharacterSums DeRhamReciprocity.MonodromyResidualImage.FiniteFieldTorusPoints

def RootsOfUnityProductFinset (N : ℕ) (P : Ideal Zb) [P.IsMaximal] : Finset (Fin N → Zb ⧸ P) :=
  (Fintype.piFinset fun _ : Fin N => Polynomial.nthRootsFinset N (1 : Zb ⧸ P)).filter (fun ξ => ∏ k, ξ k = 1)

theorem mem_HF (N : ℕ) (P : Ideal Zb) [P.IsMaximal] (hN : 0 < N) (ξ : Fin N → Zb ⧸ P) :
    ξ ∈ RootsOfUnityProductFinset N P ↔ (∀ k, ξ k ^ N = 1) ∧ ∏ k, ξ k = 1 := by
  simp [RootsOfUnityProductFinset, Fintype.mem_piFinset, Polynomial.mem_nthRootsFinset hN]

theorem setOf_eq_coe_rootsOfUnityProductFinset (N : ℕ) (P : Ideal Zb) [P.IsMaximal] (hN : 0 < N) :
    {ξ : Fin N → Zb ⧸ P | (∀ k, ξ k ^ N = 1) ∧ ∏ k, ξ k = 1} = ↑(RootsOfUnityProductFinset N P) := by
  ext ξ
  rw [Finset.mem_coe, mem_HF N P hN]
  rfl

theorem count (N : ℕ) (P : Ideal Zb) [P.IsMaximal] (Q : ℕ) (hQ : 1 < Q) (hN : 0 < N)
    (F : (Fin N → Zb ⧸ P) → Zb ⧸ P) (ξ : Fin N → Zb ⧸ P) (hξ : ∀ i, ξ i ^ N = 1) :
    Nat.card {x : Fin N → Zb ⧸ P // (∀ i, x i ≠ 0) ∧ F x = 0 ∧ ∀ i, x i ^ Q = ξ i * x i} =
      ∑ x ∈ TT N P Q, if (F x = 0 ∧ ∀ i, x i ^ Q = ξ i * x i) then 1 else 0 := by
  rw [← Finset.card_filter]
  apply Nat.subtype_card
  intro x
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨hx, hF0, hxq⟩
    exact ⟨ne_of_TT N P Q hQ hN hx, hF0, hxq⟩
  · rintro ⟨hx0, hF0, hxq⟩
    refine ⟨(mem_TT N P Q hQ hN x).2 (fun i => ?_), hF0, hxq⟩
    rw [pow_mul, pow_sub_one_eq_of_pow_eq_mul₃ P hQ.le (hx0 i) (hxq i), hξ i]

theorem inner (N n u : ℕ) (P : Ideal Zb) [P.IsMaximal] (Q : ℕ) (hQ : 1 < Q) (hN : 0 < N)
    (F : (Fin N → Zb ⧸ P) → Zb ⧸ P) (x : Fin N → Zb ⧸ P) (hx : x ∈ TT N P Q) :
    ∑ ξ ∈ RootsOfUnityProductFinset N P, (∏ i, tch N P (ξ i) ^ labelNat N n u i)⁻¹ *
      (((if (F x = 0 ∧ ∀ i, x i ^ Q = ξ i * x i) then 1 else 0 : ℕ)) : Qb) =
      if F x = 0 ∧ ∏ i, x i ^ (Q - 1) = 1 then (chi N n u P Q x)⁻¹ else 0 := by
  have hx0 := ne_of_TT N P Q hQ hN hx
  have hxN := (mem_TT N P Q hQ hN x).1 hx
  set ξx : Fin N → Zb ⧸ P := fun i => x i ^ (Q - 1) with hξx
  have hiff : ∀ ξ : Fin N → Zb ⧸ P, (∀ i, x i ^ Q = ξ i * x i) ↔ ξx = ξ := by
    intro ξ
    constructor
    · intro h
      funext i
      exact pow_sub_one_eq_of_pow_eq_mul₃ P hQ.le (hx0 i) (h i)
    · rintro rfl i
      simp only [ξx]
      rw [← pow_succ, Nat.sub_add_cancel hQ.le]
  have hsum : ∀ ξ ∈ RootsOfUnityProductFinset N P, (∏ i, tch N P (ξ i) ^ labelNat N n u i)⁻¹ *
      (((if (F x = 0 ∧ ∀ i, x i ^ Q = ξ i * x i) then 1 else 0 : ℕ)) : Qb) =
      if ξx = ξ then (if F x = 0 then (∏ i, tch N P (ξ i) ^ labelNat N n u i)⁻¹ else 0) else 0 := by
    intro ξ _
    simp only [hiff ξ]
    by_cases h1 : ξx = ξ <;> by_cases h2 : F x = 0 <;> simp [h1, h2]
  rw [Finset.sum_congr rfl hsum, Finset.sum_ite_eq]
  have hmem : ξx ∈ RootsOfUnityProductFinset N P ↔ ∏ i, x i ^ (Q - 1) = 1 := by
    rw [mem_HF N P hN]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨fun i => ?_, h⟩
      simp only [ξx]
      rw [← pow_mul]
      exact hxN i
  by_cases h3 : ∏ i, x i ^ (Q - 1) = 1 <;> by_cases h2 : F x = 0 <;> simp [hmem, h3, h2, chi, ξx]

theorem torusSum_statement_holds : TorusCountInCoordinates := by
  intro N n u P Q c τ hpar hstd
  obtain ⟨hPm, hNP, hQ1, hQN, p, f, hp, hpP, hQ⟩ := hstd
  haveI := hPm
  have hN : 0 < N := by have := hpar.three; omega
  have hH : DworkGroup N P = ↑(RootsOfUnityProductFinset N P) := setOf_eq_coe_rootsOfUnityProductFinset N P hN
  simp only [tor, torusPointCount, TorusNormalisingFactor]
  rw [setOf_eq_coe_rootsOfUnityProductFinset N P hN, hH, finsum_mem_coe_finset]
  congr 1
  rw [Finset.sum_congr rfl (fun ξ hξ => by
    rw [count N P Q hQ1 hN _ ξ ((mem_HF N P hN ξ).1 hξ).1, Nat.cast_sum, Finset.mul_sum]), Finset.sum_comm]
  exact Finset.sum_congr rfl (fun x hx => inner N n u P Q hQ1 hN _ x hx)

end DeRhamReciprocity.MonodromyResidualImage.TorusCountInnerSum
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.DworkBoundaryCount
open DworkFamily DworkFamily.M DeRhamReciprocity.MonodromyResidualImage.TorusJacobiSums DeRhamReciprocity.MonodromyResidualImage.TorusCharacterSums DeRhamReciprocity.MonodromyResidualImage.FiniteFieldTorusPoints DeRhamReciprocity.MonodromyResidualImage.TorusCountInnerSum

theorem dw_eq_dw_zero_of_exists_eq_zero {R : Type} [CommRing R] (N : ℕ) (c τ : R) (x : Fin N → R) (h : ∃ i, x i = 0) :
    dw N c τ x = dw N c 0 x := by
  obtain ⟨i, hi⟩ := h
  simp only [dw, Finset.prod_eq_zero (Finset.mem_univ i) hi, mul_zero]

theorem card_subtype_eq_sum_piFinset (N : ℕ) (P : Ideal Zb) [P.IsMaximal] (Q : ℕ) (hQ : 1 < Q) (hN : 0 < N)
    (ξ : Fin N → Zb ⧸ P) (hξ : ∀ i, ξ i ^ N = 1) (R : (Fin N → Zb ⧸ P) → Prop)
    (hR : ∀ x, R x → ∀ i, x i ^ Q = ξ i * x i) :
    Nat.card {x : Fin N → Zb ⧸ P // R x} =
      ∑ x ∈ Fintype.piFinset (fun _ : Fin N => fq P ((Q - 1) * N + 1)), if R x then 1 else 0 := by
  have h1 : 1 ≤ (Q - 1) * N := Nat.mul_le_mul (show 1 ≤ Q - 1 by omega) (show 1 ≤ N by omega)
  have hM : 2 ≤ (Q - 1) * N + 1 := by omega
  rw [← Finset.card_filter]
  apply Nat.subtype_card
  intro x
  rw [Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h => h.2, fun h => ⟨fun i => ?_, h⟩⟩
  rw [mem_fq_iff_pow_eq P hM]
  by_cases h0 : x i = 0
  · rw [h0, zero_pow (by omega)]
  · rw [pow_succ, pow_mul, pow_sub_one_eq_of_pow_eq_mul₃ P hQ.le h0 (hR x h i), hξ i, one_mul]

theorem bd_holds : Bd := by
  intro N n u P Q c hpar hstd
  obtain ⟨hPm, hNP, hQ1, hQN, p, f, hp, hpP, hQ⟩ := hstd
  have := hPm
  have hN : 0 < N := by have := hpar.three; omega
  refine ⟨TorusNormalisingFactor N P Q * ∑ ξ ∈ RootsOfUnityProductFinset N P, (∏ i, tch N P (ξ i) ^ labelNat N n u i)⁻¹ *
      (Nat.card {x : Fin N → Zb ⧸ P // x ≠ 0 ∧ (∃ i, x i = 0) ∧ dw N c 0 x = 0 ∧
        ∀ i, x i ^ Q = ξ i * x i} : Qb), fun τ => ?_⟩
  have hH : DworkGroup N P = ↑(RootsOfUnityProductFinset N P) := setOf_eq_coe_rootsOfUnityProductFinset N P hN
  simp only [cnt, twistedPointCount, tor, torusPointCount, TorusNormalisingFactor]
  rw [setOf_eq_coe_rootsOfUnityProductFinset N P hN, hH, finsum_mem_coe_finset, finsum_mem_coe_finset, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl (fun ξ hξ => ?_)
  rw [← mul_add]
  congr 1
  have hξ' := ((mem_HF N P hN ξ).1 hξ).1
  rw [card_subtype_eq_sum_piFinset N P Q hQ1 hN ξ hξ' _ (fun x h => h.2.2), card_subtype_eq_sum_piFinset N P Q hQ1 hN ξ hξ' _ (fun x h => h.2.2),
    card_subtype_eq_sum_piFinset N P Q hQ1 hN ξ hξ' _ (fun x h => h.2.2.2)]
  push_cast
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  by_cases hall : ∀ i, x i ≠ 0
  · have hx0 : x ≠ 0 := fun h => hall ⟨0, hN⟩ (by rw [h]; rfl)
    have hex : ¬ ∃ i, x i = 0 := fun ⟨i, hi⟩ => hall i hi
    simp [hall, hx0]
  · have hex : ∃ i, x i = 0 := by
      by_contra hne
      exact hall (fun i hi => hne ⟨i, hi⟩)
    rw [dw_eq_dw_zero_of_exists_eq_zero N c τ x hex]
    simp [hall, hex]

end DeRhamReciprocity.MonodromyResidualImage.DworkBoundaryCount
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.TeichmullerMultiplicativity
open DworkFamily DworkFamily.M DeRhamReciprocity.MonodromyResidualImage.TorusJacobiSums DeRhamReciprocity.MonodromyResidualImage.TorusCharacterSums

theorem fin_set {K : Type*} [Field K] {M : ℕ} (hM : 1 < M) : {x : K | x ^ M = x}.Finite := by
  have h0 : (X ^ M - X : K[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero K hM
  refine ((X ^ M - X : K[X]).roots.toFinset.finite_toSet).subset ?_
  intro x hx
  simp only [Set.mem_setOf_eq] at hx
  simp [Multiset.mem_toFinset, mem_roots h0, hx]

theorem mem_finiteSubfield_iff_pow_eq_self (P : Ideal Zb) [P.IsMaximal] {M : ℕ} (hM : 1 < M) (x : Zb ⧸ P) :
    x ∈ fq P M ↔ x ^ M = x := by
  letI := Ideal.Quotient.field P
  unfold fq
  rw [dif_pos (fin_set hM)]
  simp

theorem mem_finiteFieldUnits (P : Ideal Zb) [P.IsMaximal] {M : ℕ} (hM : 1 < M) (x : Zb ⧸ P) :
    x ∈ residueFieldNonzeroElements P M ↔ x ^ M = x ∧ x ≠ 0 := by
  unfold residueFieldNonzeroElements
  rw [Finset.mem_filter, mem_finiteSubfield_iff_pow_eq_self P hM]

theorem mem_TT (N : ℕ) (P : Ideal Zb) [P.IsMaximal] (Q : ℕ) (hM : 1 < (Q - 1) * N + 1)
    (x : Fin N → Zb ⧸ P) :
    x ∈ TT N P Q ↔ ∀ i, x i ^ ((Q - 1) * N + 1) = x i ∧ x i ≠ 0 := by
  unfold TT
  rw [Fintype.mem_piFinset]
  simp only [mem_finiteFieldUnits P hM]

theorem pow_eq_one {K : Type*} [Field K] {x : K} {L : ℕ} (h : x ^ (L + 1) = x) (h0 : x ≠ 0) :
    x ^ L = 1 := by
  rw [pow_succ] at h
  have := mul_right_cancel₀ h0 (h.trans (one_mul x).symm)
  exact this

theorem frob {N : ℕ} {P : Ideal Zb} {Q : ℕ} (hs : Std N P Q) :
    ∃ F : (Zb ⧸ P) →+* (Zb ⧸ P), ∀ x, F x = x ^ Q := by
  obtain ⟨hP, -, -, -, p, f, hp, hpP, rfl⟩ := hs
  letI := Ideal.Quotient.field P
  haveI : Fact p.Prime := ⟨hp⟩
  have hp0 : ((p : ℕ) : Zb ⧸ P) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk P), Ideal.Quotient.eq_zero_iff_mem]
    exact hpP
  haveI : CharP (Zb ⧸ P) p := (CharP.charP_iff_prime_eq_zero hp).2 hp0
  haveI : ExpChar (Zb ⧸ P) p := ExpChar.prime hp
  exact ⟨iterateFrobenius (Zb ⧸ P) p f, fun x => iterateFrobenius_def (R := Zb ⧸ P) p f x⟩

theorem tch_one_eq_one {N : ℕ} {P : Ideal Zb} (hN : (N : Zb) ∉ P) : tch N P 1 = 1 := by
  have := DworkFamily.M.FiniteSubfieldCharSum.teichmuller_mk_eq P hN (z := 1) (one_pow N)
  simpa using this

theorem teichmuller_mul {N : ℕ} {P : Ideal Zb} [P.IsMaximal] (hN : (N : Zb) ∉ P) {a b : Zb ⧸ P}
    (ha : a ^ N = 1) (hb : b ^ N = 1) : tch N P (a * b) = tch N P a * tch N P b := by
  obtain ⟨z, hz, rfl⟩ := DworkFamily.M.FiniteSubfieldCharSum.lift P hN ha
  obtain ⟨w, hw, rfl⟩ := DworkFamily.M.FiniteSubfieldCharSum.lift P hN hb
  rw [← map_mul, DworkFamily.M.FiniteSubfieldCharSum.teichmuller_mk_eq P hN hz, DworkFamily.M.FiniteSubfieldCharSum.teichmuller_mk_eq P hN hw,
    DworkFamily.M.FiniteSubfieldCharSum.teichmuller_mk_eq P hN (by rw [mul_pow, hz, hw, one_mul])]
  push_cast
  rfl

end DeRhamReciprocity.MonodromyResidualImage.TeichmullerMultiplicativity
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.TorusFibreCount
open DworkFamily DworkFamily.M DeRhamReciprocity.MonodromyResidualImage.TorusJacobiSums DeRhamReciprocity.MonodromyResidualImage.TorusCharacterSums DeRhamReciprocity.MonodromyResidualImage.TeichmullerMultiplicativity

theorem fib_main (N n u : ℕ) (P : Ideal Zb) (Q : ℕ) (c : Zb ⧸ P) (x : Fin N → Zb ⧸ P)
    (hX : IsDworkParameterAnyRank N n u) (hs : Std N P Q) (hc : c ∈ FQx P Q) (hx : x ∈ TT N P Q)
    (hp : ∏ i, x i ^ (Q - 1) = 1) :
    ((fq P Q).filter (fun τ => dw N c τ x = 0)).card = 1 := by
  have hP : P.IsMaximal := hs.1
  letI := Ideal.Quotient.field P
  have hQ : 1 < Q := hs.2.2.1
  have hN3 : 3 ≤ N := hX.three
  have hM : 1 < (Q - 1) * N + 1 := by
    have : 1 ≤ (Q - 1) * N := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
    omega
  have hx' := (mem_TT N P Q hM x).1 hx
  have hx0 : ∀ i, x i ≠ 0 := fun i => (hx' i).2
  have hx1 : ∀ i, x i ^ ((Q - 1) * N) = 1 := fun i => pow_eq_one (hx' i).1 (hx0 i)
  have hNK : (N : Zb ⧸ P) ≠ 0 := by
    rw [← map_natCast (Ideal.Quotient.mk P), Ne, Ideal.Quotient.eq_zero_iff_mem]
    exact hs.2.1
  set D : Zb ⧸ P := (N : Zb ⧸ P) * ∏ k, x k with hD
  have hD0 : D ≠ 0 := mul_ne_zero hNK (Finset.prod_ne_zero_iff.2 fun k _ => hx0 k)
  set S : Zb ⧸ P := ∑ k : Fin N, (if k.val = 0 then c else 1) * x k ^ N with hS
  have hdw : ∀ τ, dw N c τ x = S - τ * D := by
    intro τ
    rw [hS, hD]
    unfold dw
    ring
  obtain ⟨F, hF⟩ := frob hs
  have e : ∀ k, x k ^ Q = x k ^ (Q - 1) * x k := fun k => by
    rw [← pow_succ, Nat.sub_add_cancel hQ.le]
  have hFS : F S = S := by
    rw [hS, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_pow, hF (x k), ← pow_mul,
      show Q * N = (Q - 1) * N + N by
        rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left N (by omega))],
      pow_add, hx1, one_mul]
    congr 1
    split_ifs
    · rw [hF]; exact hc.1
    · exact map_one F
  have hFD : F D = D := by
    rw [hD, map_mul, map_natCast, map_prod]
    congr 1
    simp only [hF, e]
    rw [Finset.prod_mul_distrib, hp, one_mul]
  have hτ : (S / D) ^ Q = S / D := by
    rw [← hF, map_div₀, hFS, hFD]
  rw [Finset.card_eq_one]
  refine ⟨S / D, ?_⟩
  ext τ
  simp only [Finset.mem_filter, Finset.mem_singleton, mem_finiteSubfield_iff_pow_eq_self P hQ, hdw]
  constructor
  · rintro ⟨-, h⟩
    exact (eq_div_iff hD0).2 (sub_eq_zero.1 h).symm
  · rintro rfl
    exact ⟨hτ, by rw [div_mul_cancel₀ S hD0, sub_self]⟩

end DeRhamReciprocity.MonodromyResidualImage.TorusFibreCount
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.DiagonalGroupCardinality
open DworkFamily DworkFamily.M DeRhamReciprocity.MonodromyResidualImage.TorusJacobiSums DeRhamReciprocity.MonodromyResidualImage.TorusCharacterSums DeRhamReciprocity.MonodromyResidualImage.TeichmullerMultiplicativity DworkFamily.M.FiniteSubfieldCharSum

theorem mem_rootsOfUnityProductOne_iff {N : ℕ} {P : Ideal Zb} (ξ : Fin N → Zb ⧸ P) :
    ξ ∈ DworkGroup N P ↔ (∀ k, ξ k ^ N = 1) ∧ ∏ k, ξ k = 1 := Iff.rfl

theorem card_main (N : ℕ) (P : Ideal Zb) (Q : ℕ) (hN : 0 < N) (hs : Std N P Q) :
    Nat.card (DworkGroup N P) = N ^ (N - 1) := by
  have hP : P.IsMaximal := hs.1
  letI := Ideal.Quotient.field P
  haveI := DworkFamily.M.FiniteSubfieldCharSum.algClosed P
  have hNK : (N : Zb ⧸ P) ≠ 0 := by
    rw [← map_natCast (Ideal.Quotient.mk P), Ne, Ideal.Quotient.eq_zero_iff_mem]
    exact hs.2.1
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  have hcard : (rt (Zb ⧸ P) (m + 1)).card = m + 1 := card_rootsFinset hNK
  have hm : 0 < m + 1 := Nat.succ_pos m
  set T : Finset (Fin m → Zb ⧸ P) := Fintype.piFinset fun _ => rt (Zb ⧸ P) (m + 1) with hTdef
  have hT : T.card = (m + 1) ^ m := by
    rw [hTdef, Fintype.card_piFinset, Finset.prod_const, hcard, Finset.card_univ, Fintype.card_fin]
  have memT : ∀ η : Fin m → Zb ⧸ P, η ∈ T ↔ ∀ i, η i ^ (m + 1) = 1 := fun η => by
    rw [hTdef, Fintype.mem_piFinset]
    simp only [mem_rootsFinset hm]
  have ne0 : ∀ y : Zb ⧸ P, y ^ (m + 1) = 1 → y ≠ 0 := fun y hy h0 => by
    rw [h0, zero_pow hm.ne'] at hy
    exact zero_ne_one hy
  have e : DworkGroup (m + 1) P ≃ T :=
    { toFun := fun ξ => ⟨fun i => ξ.1 i.succ, (memT _).2 fun i => ((mem_rootsOfUnityProductOne_iff _).1 ξ.2).1 i.succ⟩
      invFun := fun η => ⟨Fin.cons (∏ i, η.1 i)⁻¹ η.1, by
        have hη := (memT _).1 η.2
        refine (mem_rootsOfUnityProductOne_iff _).2 ⟨fun k => ?_, ?_⟩
        · refine Fin.cases ?_ (fun i => ?_) k
          · rw [Fin.cons_zero, inv_pow, ← Finset.prod_pow, Finset.prod_eq_one fun i _ => hη i, inv_one]
          · rw [Fin.cons_succ]; exact hη i
        · rw [Fin.prod_univ_succ, Fin.cons_zero]
          simp only [Fin.cons_succ]
          exact inv_mul_cancel₀ (Finset.prod_ne_zero_iff.2 fun i _ => ne0 _ (hη i))⟩
      left_inv := fun ξ => by
        obtain ⟨h1, h2⟩ := (mem_rootsOfUnityProductOne_iff _).1 ξ.2
        rw [Fin.prod_univ_succ] at h2
        apply Subtype.ext
        funext k
        refine Fin.cases ?_ (fun i => ?_) k
        · simp only [Fin.cons_zero]
          exact (eq_inv_of_mul_eq_one_left h2).symm
        · simp only [Fin.cons_succ]
      right_inv := fun η => by
        apply Subtype.ext
        funext i
        simp only [Fin.cons_succ] }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, hT, Nat.add_sub_cancel]

end DeRhamReciprocity.MonodromyResidualImage.DiagonalGroupCardinality
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.LabelCharacters
open DworkFamily DworkFamily.M DeRhamReciprocity.MonodromyResidualImage.TorusJacobiSums DeRhamReciprocity.MonodromyResidualImage.TorusCharacterSums DeRhamReciprocity.MonodromyResidualImage.TeichmullerMultiplicativity

theorem chi_mul {N n u : ℕ} {P : Ideal Zb} [P.IsMaximal] {Q : ℕ} (hN : (N : Zb) ∉ P)
    (x y : Fin N → Zb ⧸ P) (hx : ∀ i, x i ^ ((Q - 1) * N) = 1) (hy : ∀ i, y i ^ ((Q - 1) * N) = 1) :
    TorusCharacterSums.chi N n u P Q (y * x) = TorusCharacterSums.chi N n u P Q y * TorusCharacterSums.chi N n u P Q x := by
  unfold TorusCharacterSums.chi
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.mul_apply, mul_pow, teichmuller_mul hN (by rw [← pow_mul]; exact hy i) (by rw [← pow_mul]; exact hx i),
    mul_pow]

theorem labF_zero_eq_zero {N n u : ℕ} (h : 0 < N) : labelNat N n u ⟨0, h⟩ = 0 := by
  show (lab N n u ((0 : ℕ) : ZMod N)).val = 0
  unfold lab
  simp

theorem labF_last_eq_pred {N n u : ℕ} (hX : IsDworkParameterAnyRank N n u) (h : N - 1 < N) : labelNat N n u ⟨N - 1, h⟩ = N - 1 := by
  have h3 := hX.three
  have hneg := hX.neg
  show (lab N n u ((N - 1 : ℕ) : ZMod N)).val = N - 1
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  haveI : Fact (1 < m + 1) := ⟨by omega⟩
  have e : ((m + 1 - 1 : ℕ) : ZMod (m + 1)) = -1 := by
    rw [Nat.add_sub_cancel, eq_neg_iff_add_eq_zero]
    exact_mod_cast ZMod.natCast_self (m + 1)
  unfold lab
  rw [e, if_neg]
  · rw [Nat.add_sub_cancel]
    exact ZMod.val_neg_one m
  · rintro (h0 | h0)
    · exact neg_ne_zero.2 one_ne_zero h0
    · exact hneg h0

theorem tch_pow_pred_ne_one {N : ℕ} {P : Ideal Zb} [P.IsMaximal] (hN : (N : Zb) ∉ P) (hN1 : 1 ≤ N) {ξ : Zb ⧸ P}
    (hξ : ξ ^ N = 1) (hξ1 : ξ ≠ 1) : tch N P ξ ^ (N - 1) ≠ 1 := by
  obtain ⟨z, hz, hzeq⟩ := DworkFamily.M.FiniteSubfieldCharSum.lift P hN hξ
  rw [← hzeq, DworkFamily.M.FiniteSubfieldCharSum.teichmuller_mk_eq P hN hz]
  intro h1
  have hN' : ((z : Zb) : Qb) ^ N = 1 := by exact_mod_cast congrArg (fun t : Zb => (t : Qb)) hz
  have ht : ((z : Zb) : Qb) = 1 := by
    rw [← Nat.sub_add_cancel hN1, pow_succ, h1, one_mul] at hN'
    exact hN'
  have hz1 : z = 1 := NumberField.RingOfIntegers.coe_injective (by rw [map_one]; exact ht)
  apply hξ1
  rw [← hzeq, hz1, map_one]

end DeRhamReciprocity.MonodromyResidualImage.LabelCharacters
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.CharacterSumVanishing
open DworkFamily DworkFamily.M DeRhamReciprocity.MonodromyResidualImage.TorusJacobiSums DeRhamReciprocity.MonodromyResidualImage.TorusCharacterSums DeRhamReciprocity.MonodromyResidualImage.TeichmullerMultiplicativity DeRhamReciprocity.MonodromyResidualImage.LabelCharacters

theorem eq_zero_of_fix {s c : Qb} (h : s = c * s) (hc : c ≠ 1) : s = 0 := by
  by_contra hs
  exact hc (mul_right_cancel₀ hs (h.symm.trans (one_mul s).symm))

theorem normPowCharacter_main (N n u : ℕ) (P : Ideal Zb) (Q : ℕ) (hX : IsDworkParameterAnyRank N n u) (hs : Std N P Q) :
    ∑ x ∈ TT N P Q, (if ∏ i, x i ^ (Q - 1) = 1 then (TorusCharacterSums.chi N n u P Q x)⁻¹ else 0) = 0 := by
  have hP : P.IsMaximal := hs.1
  letI := Ideal.Quotient.field P
  haveI := DworkFamily.M.FiniteSubfieldCharSum.algClosed P
  have hQ : 1 < Q := hs.2.2.1
  have hN3 : 3 ≤ N := hX.three
  have hN : (N : Zb) ∉ P := hs.2.1
  have hL : 0 < (Q - 1) * N := Nat.mul_pos (by omega) (by omega)
  have hM : 1 < (Q - 1) * N + 1 := by omega
  have hNK : (N : Zb ⧸ P) ≠ 0 := by
    rw [← map_natCast (Ideal.Quotient.mk P), Ne, Ideal.Quotient.eq_zero_iff_mem]
    exact hN
  have hcard : (DworkFamily.M.FiniteSubfieldCharSum.rt (Zb ⧸ P) N).card = N := DworkFamily.M.FiniteSubfieldCharSum.card_rootsFinset hNK
  obtain ⟨ζ, hζr, hζ1⟩ : ∃ ζ ∈ DworkFamily.M.FiniteSubfieldCharSum.rt (Zb ⧸ P) N, ζ ≠ 1 := by
    by_contra h
    push Not at h
    have hsub : DworkFamily.M.FiniteSubfieldCharSum.rt (Zb ⧸ P) N ⊆ {1} := fun z hz => Finset.mem_singleton.2 (h z hz)
    have := Finset.card_le_card hsub
    rw [hcard, Finset.card_singleton] at this
    omega
  have hζ : ζ ^ N = 1 := (DworkFamily.M.FiniteSubfieldCharSum.mem_rootsFinset (by omega)).1 hζr
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq ζ (show 0 < Q - 1 by omega)
  have hwL : w ^ ((Q - 1) * N) = 1 := by rw [pow_mul, hw, hζ]
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [zero_pow hL.ne'] at hwL
    exact zero_ne_one hwL
  set i0 : Fin N := ⟨0, by omega⟩ with hi0
  set i1 : Fin N := ⟨N - 1, by omega⟩ with hi1
  set a : Fin N → Zb ⧸ P := Pi.mulSingle i0 w with ha_def
  set b : Fin N → Zb ⧸ P := Pi.mulSingle i1 w⁻¹ with hb_def
  have ha : ∀ i, a i ^ ((Q - 1) * N) = 1 := fun i => by
    rw [ha_def, Pi.mulSingle_apply]
    split_ifs
    · exact hwL
    · exact one_pow _
  have hb : ∀ i, b i ^ ((Q - 1) * N) = 1 := fun i => by
    rw [hb_def, Pi.mulSingle_apply]
    split_ifs
    · rw [inv_pow, hwL, inv_one]
    · exact one_pow _
  set y : Fin N → Zb ⧸ P := a * b with hy_def
  have hy : ∀ i, y i ^ ((Q - 1) * N) = 1 := fun i => by
    rw [hy_def, Pi.mul_apply, mul_pow, ha, hb, one_mul]
  have ne0 : ∀ t : Zb ⧸ P, t ^ ((Q - 1) * N) = 1 → t ≠ 0 := fun t ht h0 => by
    rw [h0, zero_pow hL.ne'] at ht
    exact zero_ne_one ht
  have hyp : ∏ i, y i ^ (Q - 1) = 1 := by
    rw [Finset.prod_pow, hy_def]
    simp only [Pi.mul_apply, Finset.prod_mul_distrib, ha_def, hb_def, Pi.mulSingle_apply,
      Finset.prod_ite_eq', Finset.mem_univ, if_true]
    rw [mul_inv_cancel₀ hw0, one_pow]
  have hca : TorusCharacterSums.chi N n u P Q a = 1 := by
    unfold TorusCharacterSums.chi
    refine Finset.prod_eq_one fun i _ => ?_
    by_cases h : i = i0
    · rw [h, hi0, labF_zero_eq_zero, pow_zero]
    · rw [ha_def, Pi.mulSingle_apply, if_neg h, one_pow, tch_one_eq_one hN, one_pow]
  have hcb : TorusCharacterSums.chi N n u P Q b = tch N P ζ⁻¹ ^ (N - 1) := by
    unfold TorusCharacterSums.chi
    rw [Finset.prod_eq_single i1]
    · rw [hb_def, Pi.mulSingle_eq_same, inv_pow, hw, hi1, labF_last_eq_pred hX]
    · intro i _ h
      rw [hb_def, Pi.mulSingle_apply, if_neg h, one_pow, tch_one_eq_one hN, one_pow]
    · intro h
      exact absurd (Finset.mem_univ i1) h
  have hcy : TorusCharacterSums.chi N n u P Q y ≠ 1 := by
    rw [hy_def, mul_comm a b, chi_mul hN a b ha hb, hca, mul_one, hcb]
    exact tch_pow_pred_ne_one hN (by omega) (by rw [inv_pow, hζ, inv_one]) (inv_ne_one.2 hζ1)
  have hyT : ∀ i, y i ^ ((Q - 1) * N + 1) = y i ∧ y i ≠ 0 := fun i =>
    ⟨by rw [pow_succ, hy i, one_mul], ne0 _ (hy i)⟩
  have memT := mem_TT N P Q hM
  set g : (Fin N → Zb ⧸ P) → Qb := fun x =>
    if ∏ i, x i ^ (Q - 1) = 1 then (TorusCharacterSums.chi N n u P Q x)⁻¹ else 0 with hg
  have hgy : ∀ x ∈ TT N P Q, g (y * x) = (TorusCharacterSums.chi N n u P Q y)⁻¹ * g x := by
    intro x hx
    have hx' := (memT x).1 hx
    have hxL : ∀ i, x i ^ ((Q - 1) * N) = 1 := fun i => pow_eq_one (hx' i).1 (hx' i).2
    have hp : ∏ i, (y * x) i ^ (Q - 1) = ∏ i, x i ^ (Q - 1) := by
      simp only [Pi.mul_apply, mul_pow, Finset.prod_mul_distrib, hyp, one_mul]
    simp only [hg]
    simp only [hp]
    rw [chi_mul hN x y hxL hy, mul_inv]
    split_ifs <;> simp
  have hsum : ∑ x ∈ TT N P Q, g (y * x) = ∑ x ∈ TT N P Q, g x := by
    refine Finset.sum_nbij' (fun x => y * x) (fun x => y⁻¹ * x) ?_ ?_ ?_ ?_ (fun x _ => rfl)
    · intro x hx
      have hx' := (memT x).1 hx
      refine (memT _).2 fun i => ?_
      rw [Pi.mul_apply, mul_pow, (hx' i).1, (hyT i).1]
      exact ⟨rfl, mul_ne_zero (hyT i).2 (hx' i).2⟩
    · intro x hx
      have hx' := (memT x).1 hx
      refine (memT _).2 fun i => ?_
      rw [Pi.mul_apply, Pi.inv_apply, mul_pow, inv_pow, (hx' i).1, (hyT i).1]
      exact ⟨rfl, mul_ne_zero (inv_ne_zero (hyT i).2) (hx' i).2⟩
    · intro x _
      funext i
      simp only [Pi.mul_apply, Pi.inv_apply]
      exact inv_mul_cancel_left₀ (hyT i).2 _
    · intro x _
      funext i
      simp only [Pi.mul_apply, Pi.inv_apply]
      exact mul_inv_cancel_left₀ (hyT i).2 _
  have hfix : ∑ x ∈ TT N P Q, g x = (TorusCharacterSums.chi N n u P Q y)⁻¹ * ∑ x ∈ TT N P Q, g x := by
    calc ∑ x ∈ TT N P Q, g x = ∑ x ∈ TT N P Q, g (y * x) := hsum.symm
      _ = ∑ x ∈ TT N P Q, (TorusCharacterSums.chi N n u P Q y)⁻¹ * g x := Finset.sum_congr rfl hgy
      _ = _ := (Finset.mul_sum _ _ _).symm
  exact eq_zero_of_fix hfix (fun h => hcy (inv_eq_one.1 h))

end DeRhamReciprocity.MonodromyResidualImage.CharacterSumVanishing
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.TorusCharacterSums

theorem fib_holds : Fib := fun N n u P Q c x hX hs hc hx hp =>
  DeRhamReciprocity.MonodromyResidualImage.TorusFibreCount.fib_main N n u P Q c x hX hs hc hx hp

theorem torusCharacterSumVanishes_holds : TorusCharacterSumVanishes := fun N n u P Q hX hs => DeRhamReciprocity.MonodromyResidualImage.CharacterSumVanishing.normPowCharacter_main N n u P Q hX hs

theorem cardH_holds : RootsOfUnityProductOneCard := fun N P Q hN hs => DeRhamReciprocity.MonodromyResidualImage.DiagonalGroupCardinality.card_main N P Q hN hs

end DeRhamReciprocity.MonodromyResidualImage.TorusCharacterSums

end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.TorusCharacterSums.CharacterOrthogonality
open DworkFamily DworkFamily.M DeRhamReciprocity.MonodromyResidualImage.TorusJacobiSums

lemma mem_finiteSubfield_iff_of_nonempty {P : Ideal Zb} {Q : ℕ} (hne : (fq P Q).Nonempty) (x : Zb ⧸ P) :
    x ∈ fq P Q ↔ x ^ Q = x := by
  unfold fq at hne ⊢
  split_ifs at hne ⊢ with h
  · simp
  · simp at hne

lemma mem_finiteFieldUnits {P : Ideal Zb} {Q : ℕ} (hne : (fq P Q).Nonempty) (x : Zb ⧸ P) :
    x ∈ residueFieldNonzeroElements P Q ↔ x ^ Q = x ∧ x ≠ 0 := by
  simp [residueFieldNonzeroElements, Finset.mem_filter, mem_finiteSubfield_iff_of_nonempty hne]

lemma pw1 {P : Ideal Zb} {Q : ℕ} (hP : P.IsMaximal) (hQ : 1 < Q) {x : Zb ⧸ P} (h : x ^ Q = x)
    (h0 : x ≠ 0) : x ^ (Q - 1) = 1 := by
  haveI := hP
  letI := Ideal.Quotient.field P
  refine mul_left_cancel₀ h0 ?_
  rw [← pow_succ', Nat.sub_add_cancel hQ.le, mul_one]
  exact h

lemma chr_lift {N : ℕ} {P : Ideal Zb} {Q : ℕ} (hs : Std N P Q) {x : Zb ⧸ P} (h : x ^ Q = x)
    (h0 : x ≠ 0) :
    ∃ z : Zb, z ^ N = 1 ∧ Ideal.Quotient.mk P z = x ^ ((Q - 1) / N) ∧ chr N P Q x = (z : Qb) := by
  obtain ⟨hP, hm, hQ, hmod, -⟩ := hs
  haveI := hP
  have hd : N ∣ Q - 1 := (Nat.modEq_iff_dvd' hQ.le).1 hmod.symm
  have h1 : (x ^ ((Q - 1) / N)) ^ N = 1 := by
    rw [← pow_mul, Nat.div_mul_cancel hd]; exact pw1 hP hQ h h0
  obtain ⟨z, hz, hzx⟩ := FiniteSubfieldCharSum.lift P hm h1
  exact ⟨z, hz, hzx, by rw [chr, ← hzx, FiniteSubfieldCharSum.teichmuller_mk_eq P hm hz]⟩

lemma chr_pow {N : ℕ} {P : Ideal Zb} {Q : ℕ} (hs : Std N P Q) {x : Zb ⧸ P} (h : x ^ Q = x)
    (h0 : x ≠ 0) : chr N P Q x ^ N = 1 := by
  obtain ⟨z, hz, -, e⟩ := chr_lift hs h h0
  rw [e]
  have := congrArg (algebraMap Zb Qb) hz
  simpa using this

lemma chr_ne {N : ℕ} {P : Ideal Zb} {Q : ℕ} (hs : Std N P Q) {x : Zb ⧸ P} (h : x ^ Q = x)
    (h0 : x ≠ 0) : chr N P Q x ≠ 0 := by
  intro e
  have h1 := chr_pow hs h h0
  have hN : N ≠ 0 := by
    rintro rfl
    exact hs.2.1 (by simp)
  rw [e, zero_pow hN] at h1
  exact zero_ne_one h1

lemma chr_mul {N : ℕ} {P : Ideal Zb} {Q : ℕ} (hs : Std N P Q) {x y : Zb ⧸ P} (hx : x ^ Q = x)
    (hx0 : x ≠ 0) (hy : y ^ Q = y) (hy0 : y ≠ 0) :
    chr N P Q (x * y) = chr N P Q x * chr N P Q y := by
  obtain ⟨z, hz, hzx, h⟩ := chr_lift hs hx hx0
  obtain ⟨w, hw, hwy, h'⟩ := chr_lift hs hy hy0
  have hm := hs.2.1
  rw [chr, mul_pow, ← hzx, ← hwy, ← map_mul, FiniteSubfieldCharSum.teichmuller_mk_eq P hm (by rw [mul_pow, hz, hw, one_mul]), h, h']
  exact map_mul (algebraMap Zb Qb) z w

theorem orth (hF : SkFin) : Orth := by
  intro N P Q m hN hs
  obtain ⟨hmem, hcard⟩ := hF N P Q hs
  have hQ := hs.2.2.1
  have mx : ∀ x, x ∈ residueFieldNonzeroElements P Q ↔ x ^ Q = x ∧ x ≠ 0 := fun x => by simp [residueFieldNonzeroElements, hmem]
  split_ifs with hd
  · obtain ⟨t, rfl⟩ := hd
    have e1 : ∀ c ∈ residueFieldNonzeroElements P Q, chr N P Q c ^ (N * t) = 1 := fun c hc => by
      rw [pow_mul, chr_pow hs ((mx c).1 hc).1 ((mx c).1 hc).2, one_pow]
    rw [Finset.sum_congr rfl e1, Finset.sum_const, nsmul_eq_mul, mul_one]
    have h0 : (0 : Zb ⧸ P) ∈ fq P Q := (hmem 0).2 (zero_pow (by omega))
    have h1 : ((fq P Q).filter (fun x => ¬ x ≠ 0)) = {0} := by
      ext x
      simp only [Finset.mem_filter, not_not, Finset.mem_singleton]
      constructor
      · exact fun h => h.2
      · rintro rfl
        exact ⟨h0, rfl⟩
    have h2 := Finset.card_filter_add_card_filter_not (s := fq P Q) (p := fun x => x ≠ 0)
    rw [h1, Finset.card_singleton, hcard] at h2
    have hc : (residueFieldNonzeroElements P Q).card = Q - 1 := by
      show ((fq P Q).filter (fun x => x ≠ 0)).card = Q - 1
      omega
    rw [hc, Nat.cast_sub hQ.le, Nat.cast_one]
  · have hN1 : 1 < N := by
      rcases Nat.lt_or_ge 1 N with h | h
      · exact h
      · interval_cases N
        exact absurd (one_dvd m) hd
    haveI := hs.1
    letI := Ideal.Quotient.field P
    have D := FiniteSubfieldCharSum.dat P hN1 hs
    have ha0 : 0 < m % N := Nat.pos_of_ne_zero (fun h => hd (Nat.dvd_of_mod_eq_zero h))
    have haN : m % N < N := Nat.mod_lt _ (by omega)
    have e1 : residueFieldNonzeroElements P Q = FiniteSubfieldCharSum.rt (Zb ⧸ P) (Q - 1) := by
      ext x
      rw [mx, FiniteSubfieldCharSum.mem_rootsFinset D.Q0]
      constructor
      · rintro ⟨h1, h2⟩
        exact (FiniteSubfieldCharSum.mem_rootsFinset D.Q0).1 (D.S_of h1 h2)
      · intro h
        have hx : x ∈ FiniteSubfieldCharSum.rt (Zb ⧸ P) (Q - 1) := (FiniteSubfieldCharSum.mem_rootsFinset D.Q0).2 h
        exact ⟨D.S_Q hx, FiniteSubfieldCharSum.ne_zero_of_mem_rootsFinset D.Q0 hx⟩
    have e2 : ∀ c ∈ residueFieldNonzeroElements P Q, chr N P Q c ^ m = chr N P Q c ^ (m % N) := fun c hc => by
      conv_lhs => rw [← Nat.div_add_mod m N, pow_add, pow_mul,
        chr_pow hs ((mx c).1 hc).1 ((mx c).1 hc).2, one_pow, one_mul]
    rw [Finset.sum_congr rfl e2, e1]
    exact D.sum_chi ha0 haN

end DeRhamReciprocity.MonodromyResidualImage.TorusCharacterSums.CharacterOrthogonality
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.TorusCharacterSums.TorusSubstitution
open DworkFamily DworkFamily.M DeRhamReciprocity.MonodromyResidualImage.TorusJacobiSums DeRhamReciprocity.MonodromyResidualImage.TorusCharacterSums.CharacterOrthogonality

theorem sub : Sub := by
  intro N P Q c e hN hs hc
  haveI := hs.1
  letI := Ideal.Quotient.field P
  have hne : (fq P Q).Nonempty := ⟨c, (Finset.mem_filter.1 hc).1⟩
  have mx := mem_finiteFieldUnits hne
  obtain ⟨hcQ, hc0⟩ := (mx c).1 hc
  have hch : chr N P Q c ≠ 0 := chr_ne hs hcQ hc0
  let φ : (Fin N → Zb ⧸ P) → (Fin N → Zb ⧸ P) := fun y k => if k.val = 0 then c * y k else y k
  let ψ : (Fin N → Zb ⧸ P) → (Fin N → Zb ⧸ P) := fun y k => if k.val = 0 then c⁻¹ * y k else y k
  rw [Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_nbij' φ ψ ?_ ?_ ?_ ?_ ?_
  · intro y hy
    rw [Fintype.mem_piFinset] at hy ⊢
    intro k
    obtain ⟨h1, h2⟩ := (mx (y k)).1 (hy k)
    simp only [φ]
    split_ifs
    · exact (mx _).2 ⟨by rw [mul_pow, hcQ, h1], mul_ne_zero hc0 h2⟩
    · exact hy k
  · intro y hy
    rw [Fintype.mem_piFinset] at hy ⊢
    intro k
    obtain ⟨h1, h2⟩ := (mx (y k)).1 (hy k)
    simp only [ψ]
    split_ifs
    · exact (mx _).2 ⟨by rw [mul_pow, inv_pow, hcQ, h1], mul_ne_zero (inv_ne_zero hc0) h2⟩
    · exact hy k
  · intro y _
    funext k
    simp only [φ, ψ]
    split_ifs
    · rw [inv_mul_cancel_left₀ hc0]
    · rfl
  · intro y _
    funext k
    simp only [φ, ψ]
    split_ifs
    · rw [mul_inv_cancel_left₀ hc0]
    · rfl
  · intro y hy
    rw [Fintype.mem_piFinset] at hy
    have e1 : ∑ k : Fin N, (if k.val = 0 then c else 1) * y k = ∑ k, φ y k :=
      Finset.sum_congr rfl (fun k _ => by simp only [φ]; split_ifs <;> simp)
    have e2 : ∏ k, chr N P Q (y k) ^ e k =
        (∏ k : Fin N, if k.val = 0 then (chr N P Q c ^ e k)⁻¹ else 1) * ∏ k, chr N P Q (φ y k) ^ e k := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun k _ => ?_)
      obtain ⟨h1, h2⟩ := (mx (y k)).1 (hy k)
      simp only [φ]
      split_ifs
      · rw [chr_mul hs hcQ hc0 h1 h2, mul_pow, inv_mul_cancel_left₀ (pow_ne_zero _ hch)]
      · rw [one_mul]
    rw [e1, e2]
    split_ifs <;> simp

end DeRhamReciprocity.MonodromyResidualImage.TorusCharacterSums.TorusSubstitution
end
end
section

open scoped Classical

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.TorusCharacterSums

theorem orth_holds (hF : DeRhamReciprocity.MonodromyResidualImage.TorusJacobiSums.SkFin) : Orth := CharacterOrthogonality.orth hF

theorem sub_holds : Sub := TorusSubstitution.sub

end DeRhamReciprocity.MonodromyResidualImage.TorusCharacterSums

end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.FiniteSubfieldAndRootInversion
open DeRhamReciprocity.MonodromyResidualImage.TorusJacobiSums

theorem fin_of (N : ℕ) (P : Ideal Zb) (Q : ℕ) (hs : DworkFamily.M.Std N P Q) :
    (∀ x, x ∈ fq P Q ↔ x ^ Q = x) ∧ (fq P Q).card = Q := by
  obtain ⟨hP, -, hQ, -, p, f, hp, hpP, hQp⟩ := hs
  have := hP
  let _ : Field (Zb ⧸ P) := Ideal.Quotient.field P
  have : IsAlgClosed (Zb ⧸ P) := DworkFamily.M.FiniteSubfieldCharSum.algClosed P
  have hp0 : ((p : ℕ) : Zb ⧸ P) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk P)]
    exact Ideal.Quotient.eq_zero_iff_mem.2 hpP
  have f0 : f ≠ 0 := by
    rintro rfl
    simp at hQp
    omega
  have hQ0 : ((Q : ℕ) : Zb ⧸ P) = 0 := by
    rw [hQp, Nat.cast_pow, hp0, zero_pow f0]
  set F : Polynomial (Zb ⧸ P) := X ^ Q - X with hF
  have hdeg : F.natDegree = Q := FiniteField.X_pow_card_sub_X_natDegree_eq _ hQ
  have hF0 : F ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero _ hQ
  have hmem : ∀ x, x ∈ F.roots ↔ x ^ Q = x := fun x => by
    rw [Polynomial.mem_roots hF0, Polynomial.IsRoot, hF, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, sub_eq_zero]
  have hfin : {x : Zb ⧸ P | x ^ Q = x}.Finite :=
    F.roots.toFinset.finite_toSet.subset fun x hx => by
      simpa [Multiset.mem_toFinset, hmem] using hx
  have hfq : fq P Q = F.roots.toFinset := by
    unfold fq
    rw [dif_pos hfin]
    ext x
    simp [hmem]
  have hsep : F.Separable := by
    rw [Polynomial.separable_def, hF, Polynomial.derivative_sub, Polynomial.derivative_X_pow,
      Polynomial.derivative_X, hQ0, map_zero, zero_mul, zero_sub]
    exact (isCoprime_one_right).neg_right
  refine ⟨fun x => by rw [hfq, Multiset.mem_toFinset, hmem], ?_⟩
  rw [hfq, Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep)]
  have h := splits_iff_card_roots.1 (IsAlgClosed.splits F)
  rw [hdeg] at h
  exact h

theorem conj_of (N : ℕ) (hN : 0 < N) : ∃ g : G, ∀ z : Qb, z ^ N = 1 → g z = z⁻¹ := by
  set φ : Qb →+* ℂ := (IsAlgClosed.lift (R := ℚ) (M := ℂ) (S := Qb)).toRingHom with hφ
  obtain ⟨c, hc⟩ := CharactersWithLocalConditions.exists_conj φ
  refine ⟨c, fun z hz => ?_⟩
  apply φ.injective
  rw [hc, map_inv₀]
  have h1 : (φ z) ^ N = 1 := by rw [← map_pow, hz, map_one]
  have h2 : ‖φ z‖ = 1 := by
    have := congrArg norm h1
    rw [norm_pow, norm_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hN.ne').1 this
  have h3 : Complex.normSq (φ z) = 1 := by rw [Complex.normSq_eq_norm_sq, h2, one_pow]
  rw [Complex.inv_def, h3]
  simp

end DeRhamReciprocity.MonodromyResidualImage.FiniteSubfieldAndRootInversion
end
end

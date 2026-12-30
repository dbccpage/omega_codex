import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableLattices.TensorWithLattice
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TriangularPaths.MonodromyCocycle
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.DiagonalPoint
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.LefschetzShift
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableLattices.DiagonalCurves
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableLattices.LatticeDatum
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableFamilies.PeriodMatrixLaws
section

open PadicHodge

namespace SemistableCompatibility
namespace InitialSegmentEigenvalues
variable {m : ℕ}

theorem mem_initialSegmentSubset_iff (i : ℕ) (hi : i ≤ m) (l : Fin m) : l ∈ (initialSegmentSubset m i hi).1 ↔ l.val < i := by
  simp only [initialSegmentSubset, Finset.mem_map, Finset.mem_univ, true_and, Fin.castLEEmb_apply]
  constructor
  · rintro ⟨a, rfl⟩; simp
  · intro h; exact ⟨⟨l.val, h⟩, by ext; simp⟩

theorem blk_sum (blk lev : Fin m → ℕ) (hmono : ∀ j j', blk j = blk j' → j < j' → lev j < lev j') (i : ℕ)
    (D1 D2 : Finset (Fin m)) (a : ℕ) (h1 : ∀ x ∈ D1, blk x = a ∧ i ≤ x.val) (h2 : ∀ y ∈ D2, blk y = a ∧ y.val < i)
    (hc : D1.card = D2.card) : ∑ y ∈ D2, lev y ≤ ∑ x ∈ D1, lev x ∧ (D1.Nonempty → ∑ y ∈ D2, lev y < ∑ x ∈ D1, lev x) := by
  rcases D2.eq_empty_or_nonempty with h | h
  · have : D1 = ∅ := Finset.card_eq_zero.1 (by rw [hc, h, Finset.card_empty])
    subst h; subst this; simp
  obtain ⟨y0, hy0, hmax⟩ := Finset.exists_max_image D2 lev h
  have hlt : ∀ x ∈ D1, lev y0 + 1 ≤ lev x := fun x hx => by
    have := hmono y0 x ((h2 y0 hy0).1.trans (h1 x hx).1.symm) (by
      rw [Fin.lt_def]; exact lt_of_lt_of_le (h2 y0 hy0).2 (h1 x hx).2)
    omega
  have e1 : D1.card • (lev y0 + 1) ≤ ∑ x ∈ D1, lev x := Finset.card_nsmul_le_sum _ _ _ hlt
  have e2 : ∑ y ∈ D2, lev y ≤ D2.card • lev y0 := Finset.sum_le_card_nsmul _ _ _ hmax
  rw [hc] at e1
  have hpos : 0 < D2.card := Finset.card_pos.2 h
  simp only [smul_eq_mul] at e1 e2
  constructor
  · nlinarith
  · intro _; nlinarith
end InitialSegmentEigenvalues
end SemistableCompatibility

namespace SemistableCompatibility
namespace InitialSegmentEigenvalues
variable {m : ℕ}

theorem filt_sd (P : Fin m → Prop) [DecidablePred P] (S T : Finset (Fin m)) :
    (S \ T).filter P = S.filter P \ T.filter P := by
  ext x; simp only [Finset.mem_filter, Finset.mem_sdiff]; tauto

theorem same_sub (blk lev : Fin m → ℕ) (hmono : ∀ j j', blk j = blk j' → j < j' → lev j < lev j') (i : ℕ)
    (S T : Finset (Fin m)) (hT : ∀ l, l ∈ T ↔ l.val < i) (hcard : S.card = T.card)
    (hc : ∀ a, (S.filter (fun l => blk l = a)).card = (T.filter (fun l => blk l = a)).card)
    (hs : ∑ l ∈ S, lev l = ∑ l ∈ T, lev l) : S = T := by
  have hsum : ∀ a, ∑ y ∈ (T \ S).filter (fun l => blk l = a), lev y ≤
      ∑ x ∈ (S \ T).filter (fun l => blk l = a), lev x ∧ (((S \ T).filter (fun l => blk l = a)).Nonempty →
      ∑ y ∈ (T \ S).filter (fun l => blk l = a), lev y < ∑ x ∈ (S \ T).filter (fun l => blk l = a), lev x) := by
    intro a
    refine blk_sum blk lev hmono i _ _ a (fun x hx => ?_) (fun y hy => ?_) ?_
    · simp only [Finset.mem_filter, Finset.mem_sdiff, hT] at hx; exact ⟨hx.2, by omega⟩
    · simp only [Finset.mem_filter, Finset.mem_sdiff, hT] at hy; exact ⟨hy.2, hy.1.1⟩
    · have e1 := Finset.card_sdiff_add_card_inter (S.filter (fun l => blk l = a)) (T.filter (fun l => blk l = a))
      have e2 := Finset.card_sdiff_add_card_inter (T.filter (fun l => blk l = a)) (S.filter (fun l => blk l = a))
      rw [Finset.inter_comm] at e2
      rw [filt_sd, filt_sd]
      have := hc a
      omega
  have hD1 : ∑ x ∈ S \ T, lev x = ∑ a ∈ Finset.univ.image blk, ∑ x ∈ (S \ T).filter (fun l => blk l = a), lev x :=
    (Finset.sum_fiberwise_of_maps_to (fun x _ => Finset.mem_image_of_mem blk (Finset.mem_univ x)) _).symm
  have hD2 : ∑ x ∈ T \ S, lev x = ∑ a ∈ Finset.univ.image blk, ∑ x ∈ (T \ S).filter (fun l => blk l = a), lev x :=
    (Finset.sum_fiberwise_of_maps_to (fun x _ => Finset.mem_image_of_mem blk (Finset.mem_univ x)) _).symm
  have eS := Finset.sum_inter_add_sum_sdiff S T lev
  have eT := Finset.sum_inter_add_sum_sdiff T S lev
  rw [Finset.inter_comm] at eT
  have hsub : S \ T = ∅ := by
    by_contra hne
    obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.2 hne
    have hlt : ∑ x ∈ T \ S, lev x < ∑ x ∈ S \ T, lev x := by
      rw [hD1, hD2]
      refine Finset.sum_lt_sum (fun a _ => (hsum a).1) ⟨blk x, Finset.mem_image_of_mem blk (Finset.mem_univ x),
        (hsum (blk x)).2 ⟨x, Finset.mem_filter.2 ⟨hx, rfl⟩⟩⟩
    omega
  exact Finset.eq_of_subset_of_card_le (Finset.sdiff_eq_empty_iff_subset.1 hsub) (by omega)
end InitialSegmentEigenvalues
end SemistableCompatibility

namespace SemistableCompatibility
namespace InitialSegmentEigenvalues
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

noncomputable def blkCnt (blk : Fin m → ℕ) (S : Finset (Fin m)) : ℕ →₀ ℤ := ∑ l ∈ S, Finsupp.single (blk l) 1

theorem blkCnt_apply (blk : Fin m → ℕ) (S : Finset (Fin m)) (a : ℕ) :
    blkCnt blk S a = ((S.filter (fun l => blk l = a)).card : ℤ) := by
  simp only [blkCnt, Finsupp.finsetSum_apply, Finsupp.single_apply]
  rw [Finset.sum_boole]

theorem finsupp_prod_zpow_add (β : ℕ → Qp p) (hβ : ∀ a, β a ≠ 0) (g h : ℕ →₀ ℤ) :
    (g + h).prod (fun a z => β a ^ z) = g.prod (fun a z => β a ^ z) * h.prod (fun a z => β a ^ z) :=
  Finsupp.prod_add_index' (fun a => zpow_zero _) (fun a x y => zpow_add₀ (hβ a) x y)

theorem prod_zpow_blockCount (β : ℕ → Qp p) (hβ : ∀ a, β a ≠ 0) (blk : Fin m → ℕ) (S : Finset (Fin m)) :
    (blkCnt blk S).prod (fun a z => β a ^ z) = ∏ l ∈ S, β (blk l) := by
  rw [blkCnt, ← Finsupp.prod_finsetSum_index (fun a => zpow_zero _) (fun a x y => zpow_add₀ (hβ a) x y)]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [Finsupp.prod_single_index (zpow_zero _), zpow_one]

theorem pow_inj {a b : ℕ} (h : (p : Qp p) ^ a = (p : Qp p) ^ b) : a = b := by
  have h' : (((p ^ a : ℕ) : Qp p)) = ((p ^ b : ℕ) : Qp p) := by push_cast; exact h
  exact Nat.pow_right_injective (Fact.out : p.Prime).two_le (Nat.cast_injective h')

theorem eig_eq {E : PadicCoeffField p} {F : ℕ} [NeZero F] (α : ZMod F → Fin m → OE E) (blk lev : Fin m → ℕ) (β : ℕ → Qp p)
    (hprod : ∀ l, ((∏ ψ, α ψ l : OE E) : Qp p) = β (blk l) * (p : Qp p) ^ (F * lev l)) (hβ : ∀ a, β a ≠ 0)
    (hind : ∀ (e : ℕ →₀ ℤ) (k : ℕ) (j : ℤ), 0 < k → ∏ a ∈ e.support, β a ^ (e a * k) = (p : Qp p) ^ j → e = 0)
    (hmono : ∀ j j', blk j = blk j' → j < j' → lev j < lev j') (i : ℕ) (hi : i ≤ m) (s : FinSubsetsOfCard m i)
    (h : ∏ ψ, ∏ l ∈ s.1, α ψ l = ∏ ψ, ∏ l ∈ (initialSegmentSubset m i hi).1, α ψ l) : s = initialSegmentSubset m i hi := by
  have hq : ∀ S : Finset (Fin m), ((∏ ψ, ∏ l ∈ S, α ψ l : OE E) : Qp p) =
      (∏ l ∈ S, β (blk l)) * (p : Qp p) ^ (F * ∑ l ∈ S, lev l) := by
    intro S
    rw [Finset.prod_comm]
    have hp' : ∀ l, ∏ ψ, ((α ψ l : OE E) : Qp p) = β (blk l) * (p : Qp p) ^ (F * lev l) := fun l => by
      have := hprod l; push_cast at this; exact this
    push_cast
    rw [Finset.prod_congr rfl (fun l _ => hp' l), Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      Finset.mul_sum]
  set T := (initialSegmentSubset m i hi).1
  have hB : ∀ S : Finset (Fin m), ∏ l ∈ S, β (blk l) ≠ 0 := fun S => Finset.prod_ne_zero_iff.2 fun l _ => hβ _
  have hpz : (p : Qp p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have e0 := congrArg (fun x : OE E => (x : Qp p)) h
  rw [hq, hq] at e0
  set e := blkCnt blk s.1 - blkCnt blk T
  have hsplit : blkCnt blk s.1 = e + blkCnt blk T := by simp [e]
  have hpe : e.prod (fun a z => β a ^ z) = (p : Qp p) ^ (((F * ∑ l ∈ T, lev l : ℕ) : ℤ) - ((F * ∑ l ∈ s.1, lev l : ℕ) : ℤ)) := by
    rw [zpow_sub₀ hpz, zpow_natCast, zpow_natCast, eq_div_iff (pow_ne_zero _ hpz)]
    have := e0
    rw [← prod_zpow_blockCount β hβ blk s.1, hsplit, finsupp_prod_zpow_add β hβ, prod_zpow_blockCount β hβ blk T, mul_assoc, mul_comm] at this
    rw [mul_comm] at this
    exact mul_left_cancel₀ (hB T) (by rw [← this]; ring)
  have he : e = 0 := hind e 1 _ one_pos (by simpa [Finsupp.prod] using hpe)
  have hc : blkCnt blk s.1 = blkCnt blk T := by rw [hsplit, he, zero_add]
  have hb : ∏ l ∈ s.1, β (blk l) = ∏ l ∈ T, β (blk l) := by rw [← prod_zpow_blockCount β hβ, hc, prod_zpow_blockCount β hβ]
  rw [hb] at e0
  have hl := pow_inj (mul_left_cancel₀ (hB T) e0)
  have hF : 0 < F := Nat.pos_of_ne_zero (NeZero.ne F)
  have hl' : ∑ l ∈ s.1, lev l = ∑ l ∈ T, lev l := Nat.eq_of_mul_eq_mul_left hF hl
  apply Subtype.ext
  refine same_sub blk lev hmono i s.1 T (mem_initialSegmentSubset_iff i hi) (s.2.trans (initialSegmentSubset m i hi).2.symm) (fun a => ?_) hl'
  have := congrArg (fun g => g a) hc
  simp only [blkCnt_apply] at this
  exact_mod_cast this
end InitialSegmentEigenvalues
end SemistableCompatibility

open scoped Matrix

namespace SemistableCompatibility
namespace InitialSegmentEigenvalues
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

theorem coord_eq_zero_of_ne_initialSegmentSubset {E : PadicCoeffField p} {F : ℕ} [NeZero F] (α : ZMod F → Fin m → OE E) (ν : Matrix (Fin m) (Fin m) (OE E))
    (blk lev : Fin m → ℕ) (β : ℕ → Qp p)
    (hprod : ∀ l, ((∏ ψ, α ψ l : OE E) : Qp p) = β (blk l) * (p : Qp p) ^ (F * lev l)) (hβ : ∀ a, β a ≠ 0)
    (hind : ∀ (e : ℕ →₀ ℤ) (k : ℕ) (j : ℤ), 0 < k → ∏ a ∈ e.support, β a ^ (e a * k) = (p : Qp p) ^ j → e = 0)
    (hmono : ∀ j j', blk j = blk j' → j < j' → lev j < lev j') :
    ∀ (i : ℕ) (hi : i ≤ m) (x : FinSubsetsOfCard m i → OE E),
      (∀ s, x s ≠ 0 → ∏ ψ, ∏ l ∈ s.1, α ψ l = ∏ ψ, ∏ l ∈ (initialSegmentSubset m i hi).1, α ψ l) →
      cmpDer i ν *ᵥ x = 0 → ∀ s, s ≠ initialSegmentSubset m i hi → x s = 0 :=
  fun i hi x hx _ s hs => by_contra fun h => hs (eig_eq α blk lev β hprod hβ hind hmono i hi s (hx s h))
end InitialSegmentEigenvalues
end SemistableCompatibility
end
section

open PadicHodge

namespace SemistableCompatibility
namespace TriangularBlockEquality
open InitialSegmentEigenvalues
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

theorem blk_eq (β : ℕ → Qp p) (hβ : ∀ a, β a ≠ 0)
    (hind : ∀ (e : ℕ →₀ ℤ) (k : ℕ) (j : ℤ), 0 < k → ∏ a ∈ e.support, β a ^ (e a * k) = (p : Qp p) ^ j → e = 0)
    (k : ℕ) (hk : 0 < k) (x y u v : ℕ) (h : β x ^ k * (p : Qp p) ^ u = β y ^ k * (p : Qp p) ^ v) : x = y ∧ u = v := by
  have hpz : (p : Qp p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  set β' : ℕ → Qp p := fun a => β a ^ k
  have hβ' : ∀ a, β' a ≠ 0 := fun a => pow_ne_zero _ (hβ a)
  set e : ℕ →₀ ℤ := Finsupp.single x 1 - Finsupp.single y 1
  have hs : Finsupp.single x 1 = e + Finsupp.single y 1 := by simp [e]
  have hpr : ∀ a, (Finsupp.single a (1 : ℤ)).prod (fun a z => β' a ^ z) = β' a := fun a => by
    rw [Finsupp.prod_single_index (zpow_zero _), zpow_one]
  have he1 : e.prod (fun a z => β' a ^ z) * β' y = β' x := by
    rw [← hpr y, ← finsupp_prod_zpow_add β' hβ', ← hs, hpr]
  have he2 : e.prod (fun a z => β' a ^ z) = (p : Qp p) ^ ((v : ℤ) - u) := by
    rw [zpow_sub₀ hpz, zpow_natCast, zpow_natCast, eq_div_iff (pow_ne_zero _ hpz)]
    refine mul_right_cancel₀ (hβ' y) ?_
    rw [mul_right_comm, he1]; simp only [β']; rw [h]; ring
  have he : e = 0 := hind e k _ hk (by
    rw [← he2, Finsupp.prod]
    refine Finset.prod_congr rfl fun a _ => ?_
    simp only [β']
    rw [← zpow_natCast, ← zpow_mul, mul_comm])
  have hxy : x = y := by
    by_contra hne
    have := congrArg (fun g => g x) he
    simp [e, Finsupp.single_apply, Ne.symm hne] at this
  subst hxy
  refine ⟨rfl, pow_inj (mul_left_cancel₀ (hβ' x) h)⟩
end TriangularBlockEquality
end SemistableCompatibility

namespace SemistableCompatibility
namespace TriangularBlockEquality
open InitialSegmentEigenvalues
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

theorem eq_zero_of_commute_monodromy {E : PadicCoeffField p} {F : ℕ} [NeZero F] (α : ZMod F → Fin m → OE E) (ν : Matrix (Fin m) (Fin m) (OE E))
    (blk lev : Fin m → ℕ) (β : ℕ → Qp p)
    (hprod : ∀ l, ((∏ ψ, α ψ l : OE E) : Qp p) = β (blk l) * (p : Qp p) ^ (F * lev l)) (hβ : ∀ a, β a ≠ 0)
    (hind : ∀ (e : ℕ →₀ ℤ) (k : ℕ) (j : ℤ), 0 < k → ∏ a ∈ e.support, β a ^ (e a * k) = (p : Qp p) ^ j → e = 0)
    (hch : ∀ a b, ν a b ≠ 0 ↔ blk a = blk b ∧ lev a + 1 = lev b)
    (hmono : ∀ j j', blk j = blk j' → j < j' → lev j < lev j') :
    ∀ (k : ℕ) (Y : Matrix (Fin m) (Fin m) (Qp p)), 0 < k →
      Y * (Matrix.diagonal fun l => ((∏ ψ, α ψ l : OE E) : Qp p)) ^ k =
        ((p : Qp p) ^ (F * k))⁻¹ • ((Matrix.diagonal fun l => ((∏ ψ, α ψ l : OE E) : Qp p)) ^ k * Y) →
      Y * ν.map (fun x : OE E => (x : Qp p)) = ν.map (fun x : OE E => (x : Qp p)) * Y → Y = 0 := by
  intro k Y hk hY hN
  have hpz : (p : Qp p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hinj : ∀ a b, blk a = blk b → lev a = lev b → a = b := fun a b h1 h2 => by
    rcases lt_trichotomy a b with h | h | h
    · exact absurd (hmono a b h1 h) (by omega)
    · exact h
    · exact absurd (hmono b a h1.symm h) (by omega)
  have hsup : ∀ a b, Y a b ≠ 0 → blk a = blk b ∧ lev a = lev b + 1 := by
    intro a b hab
    have e := congrArg (fun M => M a b) hY
    simp only [Matrix.diagonal_pow, Matrix.mul_diagonal, Matrix.smul_apply, Matrix.diagonal_mul, smul_eq_mul,
      Pi.pow_apply] at e
    rw [hprod, hprod] at e
    have e2 : β (blk b) ^ k * (p : Qp p) ^ (F * k * (lev b + 1)) = β (blk a) ^ k * (p : Qp p) ^ (F * k * lev a) := by
      have := congrArg (fun z => z * (p : Qp p) ^ (F * k)) e
      rw [mul_comm ((p : Qp p) ^ (F * k))⁻¹, mul_assoc _ ((p : Qp p) ^ (F * k))⁻¹, inv_mul_cancel₀ (pow_ne_zero _ hpz),
        mul_one] at this
      refine mul_left_cancel₀ hab ?_
      calc Y a b * (β (blk b) ^ k * (p : Qp p) ^ (F * k * (lev b + 1)))
          = Y a b * (β (blk b) * (p : Qp p) ^ (F * lev b)) ^ k * (p : Qp p) ^ (F * k) := by ring
        _ = Y a b * (β (blk a) ^ k * (p : Qp p) ^ (F * k * lev a)) := by rw [this]; ring
    obtain ⟨h1, h2⟩ := blk_eq β hβ hind k hk _ _ _ _ e2
    have hF : 0 < F * k := Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne F)) hk
    exact ⟨h1.symm, (Nat.eq_of_mul_eq_mul_left hF h2).symm⟩
  have hν : ∀ a b, ((ν a b : OE E) : Qp p) ≠ 0 ↔ blk a = blk b ∧ lev a + 1 = lev b := fun a b => by
    rw [← hch]; exact not_congr (by simp)
  have key : ∀ n, ∀ a b, lev b = n → Y a b = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro a b hb
      by_contra hab
      obtain ⟨h1, h2⟩ := hsup a b hab
      have e := congrArg (fun M => M b b) hN
      simp only [Matrix.mul_apply, Matrix.map_apply] at e
      have l0 : ∑ c, Y b c * (ν c b : Qp p) = 0 := Finset.sum_eq_zero fun c _ => by
        by_cases hc : Y b c = 0
        · rw [hc, zero_mul]
        · obtain ⟨-, h3⟩ := hsup b c hc
          rw [ih (lev c) (by omega) b c rfl, zero_mul]
      have l1 : ∑ c, (ν b c : Qp p) * Y c b = (ν b a : Qp p) * Y a b := Finset.sum_eq_single a (fun c _ hca => by
        by_cases hc : Y c b = 0
        · rw [hc, mul_zero]
        · by_cases hv : (ν b c : Qp p) = 0
          · rw [hv, zero_mul]
          · obtain ⟨h4, h5⟩ := hsup c b hc
            exact absurd (hinj c a (h4.trans h1.symm) (by omega)) hca) (by simp)
      rw [l0, l1] at e
      exact mul_ne_zero ((hν b a).2 ⟨h1.symm, by omega⟩) hab e.symm
  ext a b
  exact key _ a b rfl
end TriangularBlockEquality
end SemistableCompatibility
end
section

open scoped Matrix Nat
open PadicHodge PadicHodge.Z BreuilKisin SemistableCompatibility.MonodromyExponentialCocycle SemistableCompatibility.GaloisFrobeniusMatrixMaps SemistableCompatibility.NilpotentExponentialDensity

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
namespace SemistableCompatibility
namespace TriangularDatumDensity
noncomputable section
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A] {n : ℕ}
  {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {lam : Sg E → Fin n → ℕ} {o : OE E →ₐ[ℤ_[p]] A}

theorem dense_with_integral_perturbation (hA : Coef p A) (hE : T.NilpotentExpLaws p) (hL : T.LogCocycleLaws p) (δ : Dat lam o)
    {N : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)} (hN : IsMon δ N) (κ m : ℕ) :
    ∃ (Y : Matrix (Fin n) (Fin n) (BdRPlusWithCoefficients p A)) (l : BdRPlus p) (M : ℕ) (U : Subgroup (Γ p)), IsOpen (U : Set (Γ p)) ∧
      aD p (xi p) ∣ l ∧ ∀ C : Matrix (Fin n) (Fin n) ℕ,
      TwFix N U (nilpotentExp ((-jD p A l) • N.map (iota p A)) * (Y + (p : BdRPlusWithCoefficients p A) ^ M • C.map (Nat.cast : ℕ → BdRPlusWithCoefficients p A))) ∧
      ∀ i j, IsSmallInDeRham p A κ m ((nilpotentExp ((-jD p A l) • N.map (iota p A)) *
        (Y + (p : BdRPlusWithCoefficients p A) ^ M • C.map (Nat.cast : ℕ → BdRPlusWithCoefficients p A)) - δ.γ.val) i j) := by
  have hD := drs A hA
  have hf : ∀ i : ℕ, IsUnit ((i ! : ℕ) : BdRPlusWithCoefficients p A) := fun i => (hE.facB A i).2 hA
  have hfB : ∀ i : ℕ, IsUnit ((i ! : ℕ) : BmaxPlusWithCoefficients p A) := fun i => (hE.facB A i).1
  obtain ⟨l, hlx, hl⟩ := hL.ell
  have hNi : N.map (iota p A) = N.map (ιH hD) := by rw [ιH_eq hD]
  have hN' : IsNilpotent (N.map (ιH hD)) := nilM _ hN.nil
  have hBX : nilpotentExp ((-jD p A l) • N.map (ιH hD)) * (nilpotentExp (jD p A l • N.map (ιH hD)) * δ.γ.val) = δ.γ.val := by
    rw [← Matrix.mul_assoc, nexp_smul_mul_nexp_smul hE hf hN', neg_add_cancel, zero_smul, hE.zero, Matrix.one_mul]
  choose e he using fun x : Fin n × Fin n =>
    exists_mem_GD_neg hD κ (nilpotentExp ((-jD p A l) • N.map (ιH hD)) x.1 x.2)
  obtain ⟨e0, he0⟩ := (Set.finite_range e).bddAbove
  choose Y hY1 hY2 using fun i j => (deRham_component_decomposition (p := p)).dens A hA
    ((nilpotentExp (jD p A l • N.map (ιH hD)) * δ.γ.val) i j) κ (m + e0)
  obtain ⟨U1, u1, hU1⟩ := smoothM _ (Matrix.of Y) fun i j => hY1 i j
  obtain ⟨U2, u2, hU2⟩ := smoothM _ _ hN.sm
  refine ⟨Matrix.of Y, l, m + e0, U1 ⊓ U2, u1.inter u2, hlx, fun C => ⟨fun g hg => ?_, fun i j => ?_⟩⟩
  · have g2 : (N.map (ιH hD)).map (gD A g) = N.map (ιH hD) := by
      rw [← map_galois_map_deRhamEmbedding]; exact congrArg (·.map (ιH hD)) (hU2 g hg.2)
    have y1 : (Matrix.of Y + (p : BdRPlusWithCoefficients p A) ^ (m + e0) • C.map (Nat.cast : ℕ → BdRPlusWithCoefficients p A)).map (gD A g) =
        Matrix.of Y + (p : BdRPlusWithCoefficients p A) ^ (m + e0) • C.map (Nat.cast : ℕ → BdRPlusWithCoefficients p A) := by
      ext a b
      have := congrFun (congrFun (hU1 g hg.1) a) b
      simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_mul, map_pow,
        map_natCast] at this ⊢
      rw [this]
    rw [hNi, ← ιH_eq hD, rexp, nexp_smul_map hE (ιH hD) hfB hN.nil, Matrix.map_mul, nexp_smul_map hE (gD A g) hf hN', g2,
      y1, ← Matrix.mul_assoc, nexp_smul_mul_nexp_smul hE hf hN']
    rw [show ιH hD (logKummerCocycle A g) + gD A g (-jD p A l) = -jD p A l by rw [map_neg, hl A hA g, ιH_eq]; ring]
  · rw [hNi]
    have e1 : nilpotentExp ((-jD p A l) • N.map (ιH hD)) * (Matrix.of Y + (p : BdRPlusWithCoefficients p A) ^ (m + e0) • C.map (Nat.cast : ℕ → BdRPlusWithCoefficients p A))
        - δ.γ.val = nilpotentExp ((-jD p A l) • N.map (ιH hD)) * (Matrix.of Y - nilpotentExp (jD p A l • N.map (ιH hD)) * δ.γ.val) +
        nilpotentExp ((-jD p A l) • N.map (ιH hD)) * ((p : BdRPlusWithCoefficients p A) ^ (m + e0) • C.map (Nat.cast : ℕ → BdRPlusWithCoefficients p A)) := by
      rw [Matrix.mul_sub, hBX, Matrix.mul_add]; abel
    rw [e1, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, ← mem_GD_natCast_iff_SmD hD]
    refine add_mem (sum_mem fun k _ => GD_le_GD_of_le_of_le hD le_rfl ?_ (mul_mem_deRhamLattice hD (he (i, k)) ((mem_GD_natCast_iff_SmD hD _ _ _).2 (hY2 k j))))
      (sum_mem fun k _ => GD_le_GD_of_le_of_le hD le_rfl ?_ (mul_mem_deRhamLattice hD (he (i, k)) ((mem_GD_natCast_iff_SmD hD κ (m + e0) _).2 ⟨(C k j : AinfWithCoefficients p A), 0, ?_⟩)))
    · have := he0 ⟨(i, k), rfl⟩
      push_cast; omega
    · have := he0 ⟨(i, k), rfl⟩
      push_cast; omega
    · simp [Matrix.smul_apply]
end
end TriangularDatumDensity
end SemistableCompatibility
end
section

open scoped Matrix Nat
open PadicHodge PadicHodge.Z BreuilKisin SemistableCompatibility.MonodromyExponentialCocycle SemistableCompatibility.GaloisFrobeniusMatrixMaps SemistableCompatibility.NilpotentExponentialDensity

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
namespace SemistableCompatibility
namespace EmbeddingPermutationComplement
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E]

def piSig (σ : Sg E) : BdRPlusWithCoefficients p (OE E) →+* ℂ_[p] := (thD p).comp (cS (bas p).C σ)

theorem piSig_e (σ : Sg E) : piSig σ (eS E σ) = 1 := by
  rw [piSig, RingHom.comp_apply, ← cmp_single (bas p).C σ, cS_cmp]; simp

theorem piSig_jD_eq_theta (σ : Sg E) (b : BdRPlus p) : piSig σ (jD p (OE E) b) = thD p b := by
  rw [piSig, RingHom.comp_apply, ← cmp_const (bas p).C b, cS_cmp]

theorem theta_eq_zero_of_xi_dvd {b : BdRPlus p} (h : aD p (xi p) ∣ b) : thD p b = 0 := by
  have : b ∈ RingHom.ker (thD p) := by
    rw [(bdRPlusProperties_holds p).ker]; exact Ideal.mem_span_singleton.2 h
  exact this

theorem piSig_xi (σ : Sg E) : piSig σ (xiD p (OE E)) = 0 := by
  rw [show xiD p (OE E) = jD p (OE E) (aD p (xi p)) from (jD_aD_eq_rD_iR (A := OE E) (xi p)).symm, piSig_jD_eq_theta, theta_eq_zero_of_xi_dvd dvd_rfl]

theorem nexp_neg_smul_map_piSig_eq_one (hE : T.NilpotentExpLaws p) (hA : Coef p (OE E)) {m : ℕ} (σ : Sg E) {l : BdRPlus p} (hl : aD p (xi p) ∣ l)
    (N : Matrix (Fin m) (Fin m) (BdRPlusWithCoefficients p (OE E))) (hN : IsNilpotent N) :
    (nilpotentExp ((-jD p (OE E) l) • N)).map (piSig σ) = 1 := by
  have hf : ∀ i : ℕ, IsUnit ((i ! : ℕ) : BdRPlusWithCoefficients p (OE E)) := fun i => (hE.facB _ i).2 hA
  rw [hE.map _ _ (piSig σ) m _ hf (hN.smul _)]
  have : ((-jD p (OE E) l) • N).map (piSig σ) = 0 := by
    ext a b; simp [Matrix.map_apply, Matrix.smul_apply, piSig_jD_eq_theta, theta_eq_zero_of_xi_dvd hl]
  rw [this, hE.zero]
end
end EmbeddingPermutationComplement
end SemistableCompatibility

namespace SemistableCompatibility
namespace EmbeddingPermutationComplement
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E]

theorem compl_card {m i : ℕ} (s : FinSubsetsOfCard m i) : (s.1ᶜ).card = m - i := by
  rw [Finset.card_compl, Fintype.card_fin, s.2]

theorem range_or {m i : ℕ} (s : FinSubsetsOfCard m i) (a : Fin m) :
    (∃ x, s.1.orderEmbOfFin s.2 x = a) ∨ (∃ y, (s.1ᶜ).orderEmbOfFin (compl_card s) y = a) := by
  by_cases ha : a ∈ s.1
  · left
    have : a ∈ Set.range (s.1.orderEmbOfFin s.2) := by rw [Finset.range_orderEmbOfFin]; exact ha
    exact this
  · right
    have : a ∈ Set.range ((s.1ᶜ).orderEmbOfFin (compl_card s)) := by
      rw [Finset.range_orderEmbOfFin]; exact Finset.mem_compl.2 ha
    exact this

theorem ne_compl {m i : ℕ} (s : FinSubsetsOfCard m i) (x : Fin i) (y : Fin (m - i)) :
    s.1.orderEmbOfFin s.2 x ≠ (s.1ᶜ).orderEmbOfFin (compl_card s) y := fun e =>
  Finset.mem_compl.1 (e ▸ Finset.orderEmbOfFin_mem (s.1ᶜ) (compl_card s) y) (Finset.orderEmbOfFin_mem s.1 s.2 x)

theorem exists_close_datum_flag_opposite_hodge (hG : T.TwistedDatumGaloisAction p) (hE : T.NilpotentExpLaws p) (hL : T.LogCocycleLaws p) {m : ℕ} {lam : Sg E → Fin m → ℕ}
    (δ : Dat lam (inc (le_refl E))) {N : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p (OE E))} (hN : IsMon δ N)
    (cs : Sg E → ∀ i : ℕ, i ≤ m → FinSubsetsOfCard m i) (κ μ : ℕ) :
    ∃ (δh : Dat lam (inc (le_refl E))) (H : Subgroup (Γ p)) (ρ : Γ p → GL (Fin m) (OE E)),
      δh.A0 = δ.A0 ∧ (∀ i j, IsSmallInDeRham p _ κ μ ((δh.γ.val - δ.γ.val) i j)) ∧ GalN δh N H ρ ∧
      ∀ σ (i : ℕ) (hi : i ≤ m), ∀ d : BdRPlusWithCoefficients p (OE E), eS E σ *
        (δh.γ⁻¹.val.submatrix (fun a => (cs σ i hi).1.orderEmbOfFin (cs σ i hi).2 a)
          (fun a => (initialSegmentSubset m i hi).1.orderEmbOfFin (initialSegmentSubset m i hi).2 a)).det ≠ eS E σ * (xiD p _ * d) := by
  classical
  have hA : Coef p (OE E) := ((bas p).N.fin E inferInstance).1
  have hD := drs (OE E) hA
  obtain ⟨κ₀, m₀, hnear⟩ := ((bas p).L _ E m lam _ δ hA).near
  obtain ⟨Y, l, M, U, hU, hlx, hC⟩ := TriangularDatumDensity.dense_with_integral_perturbation hA hE hL δ hN (max κ κ₀) (max μ m₀)
  have hle : ∀ t : Sg E × Fin (m + 1), t.2.val ≤ m := fun t => Nat.lt_succ_iff.1 t.2.2
  have hp0 : ((p : ℂ_[p]) ^ M) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  obtain ⟨C, hCg⟩ := GenericMinorPerturbation.gen_pert (K := ℂ_[p]) (Finset.univ : Finset (Sg E × Fin (m + 1)))
    (fun t => m - t.2.val) (fun t => Y.map (piSig t.1))
    (fun t a => ((initialSegmentSubset m t.2.val (hle t)).1ᶜ).orderEmbOfFin (compl_card _) a)
    (fun t a => ((cs t.1 t.2.val (hle t)).1ᶜ).orderEmbOfFin (compl_card _) a)
    (fun t => (Finset.orderEmbOfFin _ _).injective) (fun t => (Finset.orderEmbOfFin _ _).injective) _ hp0
  obtain ⟨htw, hcl⟩ := hC C
  obtain ⟨δh, e1, e2⟩ := hnear _ fun i j => (hcl i j).mono hD (le_max_right _ _) (le_max_right _ _)
  obtain ⟨H, ρ, hg⟩ := (hG _ E m lam _ δh N hA (GaloisMonodromyMonotone.isMon_congr e1 hN)).1 ⟨U, hU, e2 ▸ htw⟩
  refine ⟨δh, H, ρ, e1, fun i j => e2 ▸ (hcl i j).mono hD (le_max_left _ _) (le_max_left _ _), hg, ?_⟩
  intro σ i hi d hd
  have h0 := congrArg (piSig σ) hd
  rw [map_mul, map_mul, map_mul, piSig_e, piSig_xi, one_mul, one_mul, zero_mul, RingHom.map_det] at h0
  set Mσ := δh.γ.val.map (piSig σ) with hMσdef
  have h1 : δh.γ⁻¹.val * δh.γ.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have h2 : δh.γ.val * δh.γ⁻¹.val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hMinv : δh.γ⁻¹.val.map (piSig σ) = Mσ⁻¹ := by
    have := congrArg (fun X => X.map (piSig σ)) h1
    simp only [Matrix.map_mul, Matrix.map_one (piSig σ) (map_zero _) (map_one _)] at this
    exact (Matrix.inv_eq_left_inv this).symm
  have hMu : IsUnit Mσ.det := by
    have := congrArg (fun X => X.map (piSig σ)) h2
    simp only [Matrix.map_mul, Matrix.map_one (piSig σ) (map_zero _) (map_one _)] at this
    exact Matrix.isUnit_det_of_right_inverse this
  have hNn : IsNilpotent (N.map (iota p (OE E))) := by rw [← ιH_eq hD]; exact nilM _ hN.nil
  have hMσ : Mσ = Y.map (piSig σ) + (p : ℂ_[p]) ^ M • C.map (Nat.cast : ℕ → ℂ_[p]) := by
    rw [hMσdef, e2, Matrix.map_mul, nexp_neg_smul_map_piSig_eq_one hE hA σ hlx _ hNn, Matrix.one_mul]
    ext a b
    simp [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply]
  have hmin := GenericMinorPerturbation.inv_minor Mσ hMu (fun a => (cs σ i hi).1.orderEmbOfFin (cs σ i hi).2 a)
    (fun a => (initialSegmentSubset m i hi).1.orderEmbOfFin (initialSegmentSubset m i hi).2 a)
    (fun a => ((cs σ i hi).1ᶜ).orderEmbOfFin (compl_card _) a)
    (fun a => ((initialSegmentSubset m i hi).1ᶜ).orderEmbOfFin (compl_card _) a)
    (Finset.orderEmbOfFin _ _).injective (Finset.orderEmbOfFin _ _).injective (range_or _) (ne_compl _)
    (by rw [hMσ]; exact hCg (σ, ⟨i, Nat.lt_succ_of_le hi⟩) (Finset.mem_univ _))
  apply hmin
  rw [← hMinv]
  exact h0
end
end EmbeddingPermutationComplement
end SemistableCompatibility
end
section

open scoped Matrix
open PadicHodge PadicHodge.Z BreuilKisin

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
namespace SemistableCompatibility
namespace TriangularBasePointAssembly
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def csOf {m : ℕ} (G : ℕ) (w : Fin m → ℕ) (hw : Finset.univ.val.map w = Finset.univ.val.map fun i : Fin m => i.val * G)
    (hG : 0 < G) (i : ℕ) (hi : i ≤ m) : FinSubsetsOfCard m i :=
  ⟨Finset.univ.filter (fun l => w l < i * G), by
    have e1 : (Finset.univ.filter (fun l => w l < i * G)).card =
        Multiset.card ((Finset.univ.val.map w).filter (· < i * G)) := by
      rw [Multiset.filter_map, Multiset.card_map]; rfl
    have e2 : Multiset.card ((Finset.univ.val.map fun j : Fin m => j.val * G).filter (· < i * G)) =
        (Finset.univ.filter (fun j : Fin m => j.val * G < i * G)).card := by
      rw [Multiset.filter_map, Multiset.card_map]; rfl
    have e3 : Finset.univ.filter (fun j : Fin m => j.val * G < i * G) = (initialSegmentSubset m i hi).1 := by
      ext j; rw [InitialSegmentEigenvalues.mem_initialSegmentSubset_iff, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and]
      exact Nat.mul_lt_mul_right hG
    rw [e1, hw, e2, e3, (initialSegmentSubset m i hi).2]⟩

theorem smallDeRham_neg {A : Type} [CommRing A] [Algebra ℤ_[p] A] {κ μ : ℕ} {y : BdRPlusWithCoefficients p A} (h : IsSmallInDeRham p A κ μ y) :
    IsSmallInDeRham p A κ μ (-y) := by
  obtain ⟨r, d, e⟩ := h
  exact ⟨-r, -d, by rw [e, map_neg]; ring⟩
end
end TriangularBasePointAssembly

variable {p : ℕ} [Fact p.Prime]
open TriangularBasePointAssembly in
theorem triHub (hTC : T.ExistsCurvesFromDiagonalDatum p) (hG : T.TwistedDatumGaloisAction p) (hE : T.NilpotentExpLaws p) (hL : T.LogCocycleLaws p) : T.ExistsCommonModuleCurves p := by
  intro E _ m J ι _ A₀ N hm hJ hA hN hrel hty
  obtain ⟨E', hE', le, G₀, hG₀⟩ := hTC E m J ι A₀ N hm hJ hA hN hrel hty
  refine ⟨E', hE', le, max G₀ 1, fun G hG1 hev => ?_⟩
  obtain ⟨lam, δs, Nh, F, hF, ε, α, ν, blk, lev, β, hlam, hty', heps, hA0, hNh, hmon, hup, hprod, hβ, hind, hch,
    hmono, hmon2, -, cv, hcv⟩ := hG₀ G (le_of_max_le_left hG1) hev
  have hGp : 0 < G := lt_of_lt_of_le one_pos (le_of_max_le_right hG1)
  refine ⟨lam, δs.A0, Nh, hlam, hty', cv, fun s => (hcv s).1, fun κ μ => ?_⟩
  let cs : Sg E' → ∀ i : ℕ, i ≤ m → FinSubsetsOfCard m i := fun σ i hi => csOf G (lam σ) (hlam σ) hGp i hi
  obtain ⟨δh, H, ρ, e1, hcl, hg, hg3⟩ := EmbeddingPermutationComplement.exists_close_datum_flag_opposite_hodge hG hE hL δs hmon cs κ μ
  refine ⟨δh, F, hF, ε, α, ν, cs, blk, lev, β, e1, ⟨heps, by rw [e1]; exact hA0, hNh, GaloisMonodromyMonotone.isMon_congr e1 hmon, hup,
    InitialSegmentEigenvalues.coord_eq_zero_of_ne_initialSegmentSubset α (ν 0) blk lev β hprod hβ hind hmono,
    TriangularBlockEquality.eq_zero_of_commute_monodromy α (ν 0) blk lev β hprod hβ hind hch hmono, hg3⟩,
    fun σ i hi l hl l' hl' => ?_, ⟨H, ρ, hg⟩, hprod, hβ, hind, hch, hmono, hmon2, fun s i j => ?_⟩
  · simp only [cs, csOf, Finset.mem_filter, Finset.mem_univ, true_and] at hl hl'
    omega
  · have e := (hcv s).2
    rw [CurveOfData.Same] at e
    rw [e]
    simp only [Matrix.sub_apply, Matrix.map_apply]
    rw [← map_sub, show δs.γ.val i j - δh.γ.val i j = -((δh.γ.val - δs.γ.val) i j) by simp, map_neg]
    exact smallDeRham_neg ((hcl i j).map _)
end SemistableCompatibility
end
section

open scoped Matrix
open PadicHodge PadicHodge.Z BreuilKisin

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
namespace SemistableCompatibility
noncomputable section
variable {p : ℕ} [Fact p.Prime]
namespace FibreCardDatumExtension

section cast
variable {F f : ℕ} [NeZero F] [NeZero f] (hFf : F ∣ f)

theorem card_fib (ψ : ZMod F) :
    (Finset.univ.filter fun j : ZMod f => ZMod.castHom hFf (ZMod F) j = ψ).card = f / F := by
  set c := ZMod.castHom hFf (ZMod F)
  set K := Finset.univ.filter fun j : ZMod f => c j = 0
  have exists_place_above₆ : ∀ ψ : ZMod F, (Finset.univ.filter fun j : ZMod f => c j = ψ).card = K.card := fun ψ => by
    have e : (Finset.univ.filter fun j : ZMod f => c j = ψ) = K.image (· + (ψ.val : ZMod f)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, K]
      constructor
      · intro hj
        refine ⟨j - (ψ.val : ZMod f), ?_, sub_add_cancel _ _⟩
        rw [map_sub, hj, map_natCast, ZMod.natCast_zmod_val, sub_self]
      · rintro ⟨a, ha, rfl⟩
        rw [map_add, ha, zero_add, map_natCast, ZMod.natCast_zmod_val]
    rw [e, Finset.card_image_of_injective _ (add_left_injective _)]
  have hsum : f = F * K.card := by
    have := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (ZMod f)))
      (t := (Finset.univ : Finset (ZMod F))) (f := c) (fun _ _ => Finset.mem_univ _)
    simp only [Finset.card_univ, ZMod.card] at this
    refine this.trans ?_
    rw [Finset.sum_congr rfl fun ψ _ => exists_place_above₆ ψ, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
  rw [exists_place_above₆]
  exact (Nat.div_eq_of_eq_mul_left (Nat.pos_of_ne_zero (NeZero.ne F)) (hsum.trans (mul_comm _ _))).symm

theorem prod_cast {M : Type} [CommMonoid M] (g : ZMod F → M) :
    ∏ j : ZMod f, g (ZMod.castHom hFf (ZMod F) j) = (∏ ψ, g ψ) ^ (f / F) := by
  rw [← Finset.prod_fiberwise (s := Finset.univ) (g := ZMod.castHom hFf (ZMod F)), ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun ψ _ => ?_
  rw [Finset.prod_congr rfl fun j hj => by rw [(Finset.mem_filter.1 hj).2], Finset.prod_const, card_fib]

theorem sum_cast {R M : Type} [Semiring R] [AddCommMonoid M] [Module R M] (a : ZMod f → R) (B : ZMod F → M) :
    ∑ ψ, (∑ j, if ZMod.castHom hFf (ZMod F) j = ψ then a j else 0) • B ψ =
      ∑ j, a j • B (ZMod.castHom hFf (ZMod F) j) := by
  simp only [Finset.sum_smul, ite_smul, zero_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_ite_eq]
  simp

include hFf in
theorem div_pos' : 0 < f / F :=
  Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne f)) hFf) (Nat.pos_of_ne_zero (NeZero.ne F))

include hFf in
theorem mul_div' : F * (f / F) = f := Nat.mul_div_cancel' hFf
end cast

section dat
variable {E₀ E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E₀] [FiniteDimensional ℚ_[p] E] (h : E₀ ≤ E)

theorem map_sum_smul_coefficient_change {A A' : Type} [CommRing A] [Algebra ℤ_[p] A] [CommRing A'] [Algebra ℤ_[p] A']
    (x : A →ₐ[ℤ_[p]] A') {ι : Type} [Fintype ι] {m : ℕ} (e : ι → AinfWithCoefficients p A)
    (M : ι → Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p A)) :
    (∑ i, rB p _ (e i) • M i).map (mx x).B = ∑ i, rB p _ ((mx x).R (e i)) • (M i).map (mx x).B := by
  ext a b
  simp [Matrix.sum_apply, Mor.morphism_map_toBmax]

theorem coefficient_change_aB {A A' : Type} [CommRing A] [Algebra ℤ_[p] A] [CommRing A'] [Algebra ℤ_[p] A']
    (x : A →ₐ[ℤ_[p]] A') (a : A) : (mx x).B (aB A a) = aB A' (x a) :=
  BreuilKisin.GaloisInvariantsOfPeriods.B_a (mx x) a

theorem embeddingIdempotent_mul_eq_of_proj_eq {E₀ : PadicCoeffField p} [FiniteDimensional ℚ_[p] E₀] (σ₀ : Sg E₀) {x y : BdRPlusWithCoefficients p (OE E₀)}
    (hx : PadicHodge.G.piD σ₀ x = PadicHodge.G.piD σ₀ y) : eS E₀ σ₀ * x = eS E₀ σ₀ * y :=
  PadicHodge.G.deRhamProj_ext fun τ => by
    rw [map_mul, map_mul, PadicHodge.G.deRhamProj_embeddingIdempotent]
    split_ifs with hτ
    · rw [one_mul, one_mul, hτ, hx]
    · rw [zero_mul, zero_mul]

theorem det_map_sub {m i : ℕ} (γ₀ : GL (Fin m) (BdRPlusWithCoefficients p (OE E₀))) (γ₁ : GL (Fin m) (BdRPlusWithCoefficients p (OE E)))
    (hγ : γ₁.val = γ₀.val.map (xD (inc h))) (r c : Fin i → Fin m) :
    (γ₁⁻¹.val.submatrix r c).det = xD (inc h) (γ₀⁻¹.val.submatrix r c).det := by
  have e0 : γ₁ = Matrix.GeneralLinearGroup.map (xD (inc h)) γ₀ := Units.ext hγ
  have e1 : γ₁⁻¹.val = γ₀⁻¹.val.map (xD (inc h)) := by
    rw [e0, ← map_inv]; rfl
  rw [e1, Matrix.submatrix_map]
  exact (RingHom.map_det _ _).symm

theorem flag_opposite_hodge_extend_scalars {m : ℕ} (γ₀ : GL (Fin m) (BdRPlusWithCoefficients p (OE E₀))) (γ₁ : GL (Fin m) (BdRPlusWithCoefficients p (OE E)))
    (hγ : γ₁.val = γ₀.val.map (xD (inc h))) (cs : Sg E₀ → ∀ i : ℕ, i ≤ m → FinSubsetsOfCard m i)
    (hg3 : ∀ σ (i : ℕ) (hi : i ≤ m), ∀ d : BdRPlusWithCoefficients p (OE E₀), eS E₀ σ *
      (γ₀⁻¹.val.submatrix (fun a => (cs σ i hi).1.orderEmbOfFin (cs σ i hi).2 a)
        (fun a => (initialSegmentSubset m i hi).1.orderEmbOfFin (initialSegmentSubset m i hi).2 a)).det ≠ eS E₀ σ * (xiD p _ * d)) :
    ∀ σ (i : ℕ) (hi : i ≤ m), ∀ d : BdRPlusWithCoefficients p (OE E), eS E σ *
      (γ₁⁻¹.val.submatrix
        (fun a => (cs (σ.comp (IntermediateField.inclusion h)) i hi).1.orderEmbOfFin
          (cs (σ.comp (IntermediateField.inclusion h)) i hi).2 a)
        (fun a => (initialSegmentSubset m i hi).1.orderEmbOfFin (initialSegmentSubset m i hi).2 a)).det ≠ eS E σ * (xiD p _ * d) := by
  intro σ i hi d heq
  rw [det_map_sub h γ₀ γ₁ hγ] at heq
  have key := congrArg (PadicHodge.G.piD σ) heq
  simp only [map_mul, PadicHodge.G.deRhamProj_embeddingIdempotent, PadicHodge.G.deRhamProj_coeffInclusion, PadicHodge.G.deRhamProj_xi, ↓reduceIte, one_mul] at key
  exact hg3 (σ.comp (IntermediateField.inclusion h)) i hi (jD p _ (PadicHodge.G.piD σ d))
    (embeddingIdempotent_mul_eq_of_proj_eq _ (key.trans (by rw [map_mul, PadicHodge.G.deRhamProj_xi, PadicHodge.G.deRhamProj_inclusion])))

set_option maxHeartbeats 1600000 in
theorem trans_dat {m : ℕ} {lam : Sg E₀ → Fin m → ℕ} {δ : Dat lam (inc (le_refl E₀))}
    {N : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p (OE E₀))} {F f : ℕ} [NeZero F] [NeZero f] (hFf : F ∣ f)
    {ε : ZMod F → AinfWithCoefficients p (OE E₀)} {α : ZMod F → Fin m → OE E₀} {ν : ZMod F → Matrix (Fin m) (Fin m) (OE E₀)}
    (hA : δ.A0.val = ∑ ψ, rB p (OE E₀) (ε ψ) • Matrix.diagonal (fun l => aB (OE E₀) (α ψ l)))
    (hN : N = ∑ ψ, rB p (OE E₀) (ε ψ) • (ν ψ).map (aB (OE E₀)))
    {ε' : ZMod f → AinfWithCoefficients p (OE E)}
    (hε : ∀ ψ, (mx (inc h)).R (ε ψ) = ∑ j, if ZMod.castHom hFf (ZMod F) j = ψ then ε' j else 0)
    {H : Subgroup (Γ p)} {ρ : Γ p → GL (Fin m) (OE E₀)} (hgal : GalN δ N H ρ)
    (hfix : ∀ g ∈ H, ∀ (σ : Sg E) a, g (σ a) = σ a) (J : Matrix (Fin m) (Fin m) ℤ) (hJ : TyN J N)
    (cs : Sg E₀ → ∀ i : ℕ, i ≤ m → FinSubsetsOfCard m i)
    (hg3 : ∀ σ (i : ℕ) (hi : i ≤ m), ∀ d : BdRPlusWithCoefficients p (OE E₀), eS E₀ σ *
      (δ.γ⁻¹.val.submatrix (fun a => (cs σ i hi).1.orderEmbOfFin (cs σ i hi).2 a)
        (fun a => (initialSegmentSubset m i hi).1.orderEmbOfFin (initialSegmentSubset m i hi).2 a)).det ≠ eS E₀ σ * (xiD p _ * d)) :
    ∃ δ' : Dat (fun σ : Sg E => lam (σ.comp (IntermediateField.inclusion h))) (inc (le_refl E)),
      δ'.A0.val = ∑ j, rB p (OE E) (ε' j) •
        Matrix.diagonal (fun l => aB (OE E) (inc h (α (ZMod.castHom hFf (ZMod F) j) l))) ∧
      N.map (mx (inc h)).B = ∑ j, rB p (OE E) (ε' j) • ((ν (ZMod.castHom hFf (ZMod F) j)).map (inc h)).map (aB (OE E)) ∧
      TyN J (N.map (mx (inc h)).B) ∧
      GalN δ' (N.map (mx (inc h)).B) H (fun g => Matrix.GeneralLinearGroup.map (inc h).toRingHom (ρ g)) ∧
      ∀ σ (i : ℕ) (hi : i ≤ m), ∀ d : BdRPlusWithCoefficients p (OE E), eS E σ *
        (δ'.γ⁻¹.val.submatrix (fun a => (cs (σ.comp (IntermediateField.inclusion h)) i hi).1.orderEmbOfFin
          (cs (σ.comp (IntermediateField.inclusion h)) i hi).2 a)
          (fun a => (initialSegmentSubset m i hi).1.orderEmbOfFin (initialSegmentSubset m i hi).2 a)).det ≠ eS E σ * (xiD p _ * d) := by
  have hA0 : Coef p (OE E₀) := (PadicHodge.nat_fin E₀ inferInstance).1
  have hA1 : Coef p (OE E) := (PadicHodge.nat_fin E inferInstance).1
  have hM : T.MonodromyTypeBasicLaws p := CopiesMonodromyType.monodromyTypeBasicLaws_of (A.exponentialLaws_holds p) (A.weilDeligneLaws_holds p)
  obtain ⟨δ₁, hov⟩ := DatumOnCurveAndPoint.toPt h δ
  have hr : ∀ ψ, rB p (OE E) (∑ j, if ZMod.castHom hFf (ZMod F) j = ψ then ε' j else 0) =
      ∑ j, if ZMod.castHom hFf (ZMod F) j = ψ then rB p (OE E) (ε' j) else 0 := fun ψ => by
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
  have hg1 := GaloisMonodromyMonotone.galN_map_coefficients (A.exponentialLaws_holds p) (A.logCocycleLaws_holds p) hM PadicHodge.nat hA0 hA1 (inc h) hov hgal
  refine ⟨SemistableLatticeDatum.reindexWeights (h := h) (h' := le_refl E) δ₁, ?_, ?_, hM.tymap _ _ _ (inc h) J N hJ,
    ⟨⟨hg1.mon.nil, hg1.mon.sm, hg1.mon.rel⟩, hg1.op, hg1.hom, hg1.one, hg1.cont, hg1.inv, hg1.fixN, hg1.fixγ,
      hfix⟩, flag_opposite_hodge_extend_scalars h δ.γ δ₁.γ hov.2.2 cs hg3⟩
  · change δ₁.A0.val = _
    rw [hov.2.1, hA, map_sum_smul_coefficient_change]
    simp only [hε, hr]
    rw [sum_cast hFf (fun j => rB p (OE E) (ε' j))]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    rw [Matrix.diagonal_map (map_zero _)]
    simp only [coefficient_change_aB]
  · rw [hN, map_sum_smul_coefficient_change]
    simp only [hε, hr]
    rw [sum_cast hFf (fun j => rB p (OE E) (ε' j))]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    rw [Matrix.map_map, Matrix.map_map]
    congr 1
    funext y
    exact coefficient_change_aB _ y

end dat

end FibreCardDatumExtension
end
end SemistableCompatibility
end

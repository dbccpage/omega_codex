import Gln.Reciprocity.FontaineMazur.DeRham.Algebraic.Register.Multipliers
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.FontaineMazur.DeRham.Algebraic.SmallTraceModel.Defs

noncomputable section

open Real Set MvPolynomial FontaineMazurTheory.Traces FontaineMazurTheory.Traces.Size
open scoped Pointwise

namespace FontaineMazurTheory.DeRham.Algebraic.Register

variable {d D D' w w' h c : ℕ} {f g : Poly d}

variable (d) in
def box (D w : ℕ) : Set (Poly d) :=
  {f | f.degreeOf 0 ≤ D ∧ (∀ i : Fin d, f.degreeOf i.succ ≤ w) ∧ ∀ n, |f.coeff n| ≤ 2 ^ w}

@[simp] theorem zero_mem_box : 0 ∈ box d D w := by simp [box]

theorem box_mono (hD : D ≤ D') (hw : w ≤ w') : box d D w ⊆ box d D' w' := fun _ h =>
  ⟨h.1.trans hD, fun i => (h.2.1 i).trans hw, fun n => (h.2.2 n).trans (pow_le_pow_right₀ one_le_two hw)⟩

theorem neg_mem_box (hf : f ∈ box d D w) : -f ∈ box d D w := by simpa [box] using hf

theorem sum_mem_box {ι : Type} [Fintype ι] {f : ι → Poly d} (hf : ∀ i, f i ∈ box d D w)
    (card : Fintype.card ι ≤ 2 ^ c) : ∑ i, f i ∈ box d D (w + c) := by
  refine ⟨(degreeOf_sum_le ..).trans (Finset.sup_le fun i _ => (hf i).1),
    fun j => (degreeOf_sum_le ..).trans (Finset.sup_le fun i _ => le_add_right ((hf i).2.1 j)), fun n => ?_⟩
  grw [CompatibilityTheory.MvPolynomial.coeff_sum, Finset.abs_sum_le_sum_abs, Finset.sum_le_card_nsmul _ _ _ fun i _ => (hf i).2.2 n,
    nsmul_eq_mul, Finset.card_univ, card]
  simp [pow_add, mul_comm]

theorem add_mem_box (hf : f ∈ box d D w) (hg : g ∈ box d D w) : f + g ∈ box d D (w + 1) := by
  simpa using sum_mem_box (f := ![f, g]) (D := D) (w := w) (c := 1) (by simp [Fin.forall_fin_two, hf, hg]) le_rfl

theorem sub_mem_box (hf : f ∈ box d D w) (hg : g ∈ box d D w) : f - g ∈ box d D (w + 1) :=
  sub_eq_add_neg f g ▸ add_mem_box hf (neg_mem_box hg)

theorem mul_mem_box (hg : Bounded g h h) (deg : g.degreeOf 0 ≤ c) (hf : f ∈ box d D w) :
    g * f ∈ box d (D + c) (w + h) := by
  refine ⟨by grw [degreeOf_mul_le, deg, hf.1, add_comm], fun i => by grw [degreeOf_mul_le, hg.1, hf.2.1 i, add_comm],
    fun n => ?_⟩
  have each k : |(monomial k (g.coeff k) * f).coeff n| ≤ |g.coeff k| * 2 ^ w := by
    rw [CompatibilityTheory.MvPolynomial.coeff_monomial_mul']
    split_ifs
    · grw [abs_mul, hf.2.2]
    · simp
  have : ∑ k ∈ g.support, |g.coeff k| ≤ 2 ^ h := by simpa [length] using Int.ofNat_le.2 hg.2
  rw [g.as_sum, Finset.sum_mul, CompatibilityTheory.MvPolynomial.coeff_sum]
  grw [Finset.abs_sum_le_sum_abs, Finset.sum_le_sum fun k _ => each k, ← Finset.sum_mul, this, pow_add, mul_comm]

variable (d D w) in
def monomials : Finset (Fin (d + 1) →₀ ℕ) :=
  (Fintype.piFinset (Fin.cons (Finset.Iic D) fun _ => Finset.Iic w : Fin (d + 1) → Finset ℕ)).map
    Finsupp.equivFunOnFinite.symm.toEmbedding

theorem card_monomials : (monomials d D w).card = (D + 1) * (w + 1) ^ d := by
  simp [monomials, Fin.prod_univ_succ]

theorem mem_box_iff : f ∈ box d D w ↔ f.support ⊆ monomials d D w ∧ ∀ n, |f.coeff n| ≤ 2 ^ w := by
  have this n : n ∈ monomials d D w ↔ n 0 ≤ D ∧ ∀ i : Fin d, n i.succ ≤ w := by simp [monomials, Fin.forall_fin_succ]
  simp only [box, mem_setOf, degreeOf_le_iff, Finset.subset_iff, this]
  grind

theorem bounded_of_mem_box (hf : f ∈ box d D w) (le : D ≤ w) : Bounded f ((d + 2) * w) ((d + 2) * w) := by
  refine Bounded.mono ⟨Fin.cases (hf.1.trans le) hf.2.1, ?_⟩ (by nlinarith) le_rfl
  have : w + 1 ≤ 2 ^ w := Nat.lt_two_pow_self
  grw [length_eq_sum (mem_box_iff.1 hf).1, Finset.sum_le_card_nsmul _ _ (2 ^ w) fun n _ => by zify; exact hf.2.2 n,
    card_monomials, smul_eq_mul, le, this]
  exact le_of_eq (by ring)

variable (d D w) in
theorem exists_box_eq : ∃ F : (monomials d D w → ℤ) →+ Poly d, Function.Injective F ∧
    box d D w = F '' univ.pi fun _ => Icc (-2 ^ w) (2 ^ w) := by
  let F : (monomials d D w → ℤ) →+ Poly d := .mk' (fun c => ∑ n, monomial n.1 (c n)) (by simp [Finset.sum_add_distrib])
  have e c n : (F c).coeff n = if h : n ∈ monomials d D w then c ⟨n, h⟩ else 0 := by
    change coeff n (∑ k : monomials d D w, monomial k.1 (c k)) = _
    simp only [CompatibilityTheory.MvPolynomial.coeff_sum, CompatibilityTheory.MvPolynomial.coeff_monomial]
    split_ifs with h
    · rw [Fintype.sum_eq_single ⟨n, h⟩ fun x hx => if_neg fun e => hx (Subtype.ext e), if_pos rfl]
    · exact Finset.sum_eq_zero fun x _ => if_neg (by rintro rfl; exact h x.2)
  refine ⟨F, fun c c' h => funext fun n => by simpa [e] using congr(coeff n.1 $h), Set.ext fun f => ?_⟩
  rw [mem_box_iff]
  constructor
  · refine fun h => ⟨fun n => f.coeff n, fun n _ => abs_le.1 (h.2 n), CompatibilityTheory.MvPolynomial.ext _ _ fun n => ?_⟩
    rw [e]; split_ifs with hn
    exacts [rfl, (CompatibilityTheory.MvPolynomial.notMem_support_iff.1 fun k => hn (h.1 k)).symm]
  · rintro ⟨c, hc, rfl⟩
    refine ⟨fun n hn => by by_contra h; simp [e, h] at hn, fun n => ?_⟩
    rw [e]; split_ifs
    exacts [abs_le.2 (hc _ trivial), by simp]

theorem ncard_box : (box d D w).ncard = (2 ^ (w + 1) + 1) ^ ((D + 1) * (w + 1) ^ d) := by
  obtain ⟨F, inj, e⟩ := exists_box_eq d D w
  rw [e, ncard_image_of_injective _ inj, ncard_univ_pi, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
    card_monomials, ← Finset.coe_Icc, ncard_coe_finset, Int.card_Icc]
  congr 1
  rw [← Int.toNat_natCast (2 ^ (w + 1) + 1)]; congr 1; push_cast; ring

theorem doubling_box : Doubling ((D + 1) * (w + 1) ^ d : ℕ) (box d D w) := by
  obtain ⟨F, -, e⟩ := exists_box_eq d D w
  rw [e]
  exact doubling_mono (doubling_image (doubling_pi fun _ => doubling_Icc (by positivity)) F) (by simp [card_monomials])

variable {ℓ : ℕ} [Fact ℓ.Prime] (O : FreeOrder ℓ d) {t t' : Finset O.ι} {x y : ℤ_[ℓ]}

def part (t : Finset O.ι) (D w : ℕ) : Set ℤ_[ℓ] := O.order.val '' univ.pi fun i => if i ∈ t then box d D w else {0}

variable {O}

theorem mem_part : x ∈ part O .univ D w ↔ ∃ v : O.ι → Poly d, (∀ i, v i ∈ box d D w) ∧ O.order.val v = x := by
  simp [part]

theorem part_one : part O {O.one} D w = O.θ '' box d D w := by
  have e f : O.order.val (Pi.single O.one f) = O.θ f := (O.order.val_single _ f).trans (by simp [O.e_one])
  ext x; constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨v O.one, by simpa using hv O.one trivial, (e _).symm.trans (congrArg _ (funext fun i => ?_))⟩
    obtain rfl | ne := eq_or_ne i O.one
    · simp
    · simpa [ne, eq_comm] using hv i trivial
  · rintro ⟨f, hf, rfl⟩
    exact ⟨_, fun i _ => by obtain rfl | ne := eq_or_ne i O.one <;> simp [*], e f⟩

theorem part_mono (hD : D ≤ D') (hw : w ≤ w') : part O t D w ⊆ part O .univ D' w' :=
  image_mono (pi_mono fun i _ => by
    rw [if_pos (Finset.mem_univ _)]
    split_ifs
    exacts [box_mono hD hw, singleton_subset_iff.2 zero_mem_box])

theorem ncard_part : (part O t D w).ncard = (2 ^ (w + 1) + 1) ^ (t.card * (D + 1) * (w + 1) ^ d) := by
  rw [part, ncard_image_of_injective _ O.order.val_injective, ncard_univ_pi]
  trans (box d D w).ncard ^ t.card
  · simp [apply_ite Set.ncard]
  · rw [ncard_box]; ring

theorem finite_part : (part O t D w).Finite := finite_of_ncard_pos (by rw [ncard_part]; positivity)

theorem le_ncard_part : 2 ^ (t.card * (D + 1) * (w + 1) ^ (d + 1)) ≤ (part O t D w).ncard := by
  grw [ncard_part, ← Nat.le_add_right (2 ^ (w + 1)) 1, ← pow_mul]
  exact le_of_eq (by congr 1; ring)

theorem ncard_part_le : (part O t D w).ncard ≤ 2 ^ (t.card * (D + 1) * (w + 2) ^ (d + 1)) := by
  grw [ncard_part, show 2 ^ (w + 1) + 1 ≤ 2 ^ (w + 2) from Nat.pow_lt_pow_right one_lt_two (by omega), ← pow_mul]
  refine Nat.pow_le_pow_right two_pos ?_
  grw [show w + 1 ≤ w + 2 by omega]
  exact le_of_eq (by ring)

theorem doubling_part : Doubling (Fintype.card O.ι * ((D + 1) * (w + 1) ^ d) : ℕ) (part O t D w) := by
  rw [Nat.cast_mul]
  exact doubling_image (doubling_pi fun i => by split_ifs; exacts [doubling_box, doubling_zero (by positivity)]) _

theorem zero_mem_part : 0 ∈ part O t D w := doubling_part.1

theorem exists_of_mem_part (hx : x ∈ part O t D w) : ∃ v : O.ι → Poly d, (∀ i, v i ∈ box d D w) ∧ O.order.val v = x :=
  mem_part.1 (part_mono le_rfl le_rfl hx)

theorem add_mem_part (hx : x ∈ part O t D w) (hy : y ∈ part O t' D w) : x + y ∈ part O .univ D (w + 1) := by
  obtain ⟨u, hu, rfl⟩ := exists_of_mem_part hx
  obtain ⟨v, hv, rfl⟩ := exists_of_mem_part hy
  exact mem_part.2 ⟨u + v, fun i => add_mem_box (hu i) (hv i), map_add ..⟩

theorem part_sub_part : part O t D w - part O t D w ⊆ part O .univ D (w + 1) := by
  rintro _ ⟨x, hx, y, hy, rfl⟩
  obtain ⟨u, hu, rfl⟩ := exists_of_mem_part hx
  obtain ⟨v, hv, rfl⟩ := exists_of_mem_part hy
  exact mem_part.2 ⟨u - v, fun i => sub_mem_box (hu i) (hv i), map_sub ..⟩

theorem θ_mul_mem_part (hg : Bounded g h h) (deg : g.degreeOf 0 ≤ c) (hx : x ∈ part O t D w) :
    O.θ g * x ∈ part O .univ (D + c) (w + h) := by
  obtain ⟨v, hv, rfl⟩ := exists_of_mem_part hx
  exact mem_part.2 ⟨g • v, fun i => mul_mem_box hg deg (hv i), O.order.val_smul ..⟩

theorem holds_of_mem_part (hx : x ∈ part O t D w) (le : D ≤ w) : O.order.Holds x ((d + 2) * w) ((d + 2) * w) :=
  (exists_of_mem_part hx).imp fun _ h => ⟨h.2, fun i => bounded_of_mem_box (h.1 i) le⟩

theorem mul_mem_part {R : Rep} {ω : ℕ} (s : Stage R d ω) {t x y} (hy : s.order.Holds y h h)
    (hx : x ∈ part s.toFreeOrder t D w) : y * x ∈ part s.toFreeOrder .univ (D + (h + s.S)) (w + (h + 2 * s.S) + s.S) := by
  obtain ⟨v, hv, rfl⟩ := exists_of_mem_part hx
  choose u e hu using fun i => hy.mul_of_basis (s.holds_mul i)
  have card := s.card_le
  refine mem_part.2 ⟨∑ i, v i • u i, fun j => ?_, ?_⟩
  · rw [Finset.sum_apply]
    refine sum_mem_box (fun i => ?_) (card.trans Nat.lt_two_pow_self.le)
    rw [Pi.smul_apply, smul_eq_mul, mul_comm (v i)]
    exact mul_mem_box ((hu i j).mono (by omega) (by change _ + Fintype.card s.ι ≤ _; omega)) ((hu i j).1 0) (hv i)
  · rw [map_sum, s.order.val_apply v, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [s.order.val_smul, e]; ring

end FontaineMazurTheory.DeRham.Algebraic.Register

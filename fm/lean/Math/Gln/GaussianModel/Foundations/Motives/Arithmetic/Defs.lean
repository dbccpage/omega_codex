import Gln.GaussianModel.Foundations.Motives.Arithmetic.Basis
import Gln.GaussianModel.Foundations.Motives.Arithmetic.Angles

noncomputable section
namespace GaussianFoundations.Motives
open Function Finset
variable {ℓ r : ℕ} [hℓ : Fact ℓ.Prime]

theorem Arithmetic.cast_ne_zero (K : Type*) [AddMonoidWithOne K] [CharZero K] : (ℓ : K) ≠ 0 := Nat.cast_ne_zero.2 hℓ.out.ne_zero

theorem frac_div (a : ℤ) (n : ℕ) : frac (a / ℓ ^ n : ℚ_[ℓ]) = (a / ℓ ^ n : ℝ) := by
  simp only [div_eq_mul_inv, ← zsmul_eq_mul, map_zsmul, frac_inv_pow, AddCircle.coe_zsmul]

def Arithmetic.numeral (d : ℕ → Fin ℓ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => ℓ * numeral d j + d j

theorem Arithmetic.numeral_modEq (d e : ℕ → Fin ℓ) (j m : ℕ) :
    numeral d (j + m) ≡ numeral e (j + m) [MOD ℓ ^ m] ↔ ∀ k < m, d (j + k) = e (j + k) := by
  induction m with
  | zero => simp [Nat.modEq_one]
  | succ m ih =>
    rw [Nat.forall_lt_succ_right, ← ih, ← add_assoc, numeral, numeral, pow_succ', ← Nat.ModEq.mul_left_cancel_iff' hℓ.out.ne_zero (m := ℓ ^ m)]
    refine ⟨fun h => ?_, fun h => h.1.add (by rw [h.2])⟩
    have : d (j + m) = e (j + m) := Fin.ext (by simpa [Nat.ModEq, Nat.mod_eq_of_lt] using h.of_mul_right _)
    exact ⟨.add_right_cancel (by rw [this]) h, this⟩

namespace System
open Arithmetic
variable (S : System ℓ r) (N : ℕ) {i j n p : ℕ} {σ : GalQ}

def cls : (GalQ → ℚ_[ℓ]) →ₗ[ℤ_[ℓ]] S.Coef N := (S.M N).mkQ

def term (i : ℕ) : ℚ →+ S.Coef N := .mk' (fun c => S.cls N ((c : ℚ_[ℓ]) • S.f i)) (by simp [add_smul])

def vec (a : Fin (S.rank N)) : ℚ →+ S.Coef N := (DistribSMul.toAddMonoidHom _ (S.translateBasisElement N a)).comp (S.term N (S.basisDeg N a))

def ofIntCoords (j : ℕ) : (Fin (S.rank N) → ℤ) →+ S.Coef N := .mk' (fun x => ∑ a, S.vec N a (x a / ℓ ^ j)) (by simp [add_div, sum_add_distrib])

def ofDigits (j : ℕ) (d : Fin (S.rank N) → ℕ → Fin ℓ) : S.Coef N := ∑ a, ∑ k ∈ range j, S.vec N a (d a k / ℓ ^ (k + 1))

variable {S N} {v : S.Coef N}

theorem cls_surjective : Surjective (S.cls N) := (S.M N).mkQ_surjective
theorem cls_eq_zero {x} : S.cls N x = 0 ↔ x ∈ S.M N := Submodule.Quotient.mk_eq_zero _
theorem smul_cls (g : GalQ) (x) : g • S.cls N x = S.cls N (translate g x) := rfl
theorem value_cls (σ x) : value σ (S.cls N x) = frac (x σ) := rfl

theorem _root_.GaussianFoundations.Motives.value_smul (σ g : GalQ) (v : S.Coef N) : value σ (g • v) = value (σ * g) v := by
  obtain ⟨x, rfl⟩ := cls_surjective v; rfl

theorem mem_V : v ∈ S.V N j ↔ ℓ ^ j • v = 0 := .rfl

@[simp] theorem V_zero : S.V N 0 = ⊥ := by ext; simp [mem_V]

theorem pow_smul_mem_V : ℓ ^ n • v ∈ S.V N j ↔ v ∈ S.V N (j + n) := by simp only [mem_V, pow_add, mul_smul]

theorem V_mono : Monotone (S.V N) := monotone_nat_of_le_succ fun _ _ h => pow_smul_mem_V.1 (nsmul_mem h _)

@[simp] theorem smul_mem_V (g : GalQ) : g • v ∈ S.V N j ↔ v ∈ S.V N j := by rw [mem_V, smul_comm, smul_eq_zero_iff_eq, mem_V]

instance : SMul GalQ (S.V N j) := ⟨fun g v => ⟨g • v.1, (smul_mem_V g).2 v.2⟩⟩
instance : DistribMulAction GalQ (S.V N j) := Injective.distribMulAction (S.V N j).subtype Subtype.val_injective fun _ _ => rfl

@[simp] theorem coe_smul_V (g : GalQ) (v : S.V N j) : (g • v).1 = g • v.1 := rfl

theorem term_apply (c : ℚ) : S.term N i c = S.cls N ((c : ℚ_[ℓ]) • S.f i) := rfl

theorem term_intCast (l : i ≤ N) (a : ℤ) : S.term N i a = 0 :=
  cls_eq_zero.2 (by rw [Rat.cast_intCast, Int.cast_smul_eq_zsmul]; exact zsmul_mem (f_mem l) a)

theorem term_mem (l : i ≤ N) (a : ℤ) (j : ℕ) : S.term N i (a / ℓ ^ j) ∈ S.V N j := by
  rw [mem_V, ← map_nsmul, ← term_intCast l a]; simp [mul_div_cancel₀, hℓ.out.ne_zero]

theorem value_term (σ) (c : ℚ) : value σ (S.term N i c) = frac ((c : ℚ_[ℓ]) * S.f i σ) := rfl

theorem value_term_zero (σ) (a : ℤ) (n : ℕ) : value σ (S.term N 0 (a / ℓ ^ n)) = (a / ℓ ^ n : ℝ) := by simp [value_term, f, frac_div]

theorem Good.f_pow (h : S.Good p) (m : IsFrobMod p σ) (i k : ℕ) : S.f i (σ ^ k) = S.intTrace p k ^ i := by rw [f, h.trace_pow m]

theorem Good.value_term (h : S.Good p) (m : IsFrobMod p σ) (k : ℕ) (a : ℤ) (n : ℕ) :
    value (σ ^ k) (S.term N i (a / ℓ ^ n)) = (a / ℓ ^ n * S.intTrace p k ^ i : ℝ) := by
  simpa [System.value_term, h.f_pow m, div_mul_eq_mul_div] using frac_div (ℓ := ℓ) (a * S.intTrace p k ^ i) n

theorem vec_apply (a c) : S.vec N a c = S.translateBasisElement N a • S.term N (S.basisDeg N a) c := rfl
theorem vec_eq_cls (a) (c : ℚ) : S.vec N a c = S.cls N ((c : ℚ_[ℓ]) • S.basis N a) := rfl
theorem ofInts_apply (x) : S.ofIntCoords N j x = ∑ a, S.vec N a (x a / ℓ ^ j) := rfl

theorem vec_intCast (a) (x : ℤ) : S.vec N a x = 0 := by rw [vec_apply, term_intCast (S.basisDeg_le N a), smul_zero]

theorem vec_mem (a) (x : ℤ) (j : ℕ) : S.vec N a (x / ℓ ^ j) ∈ S.V N j := (smul_mem_V _).2 (term_mem (S.basisDeg_le N a) x j)

theorem ofIntCoords_mem (j x) : S.ofIntCoords N j x ∈ S.V N j := (S.V N j).sum_mem (t := univ) fun a _ => vec_mem a (x a) j

theorem ofIntCoords_single (a x) : S.ofIntCoords N j (Pi.single a x) = S.vec N a (x / ℓ ^ j) := by
  rw [ofInts_apply, Fintype.sum_eq_single a] <;> simp +contextual

theorem ofIntCoords_eq_zero {x} : S.ofIntCoords N j x = 0 ↔ ∀ a, (ℓ : ℤ) ^ j ∣ x a := by
  simp only [ofInts_apply, vec_eq_cls, ← map_sum, cls_eq_zero, sum_basis_mem, ← Padic.norm_int_le_pow_iff_dvd]
  refine forall_congr' fun a => ?_
  push_cast
  rw [norm_div, div_le_one (norm_pos_iff.2 (pow_ne_zero _ (cast_ne_zero _))), Padic.norm_p_pow]

theorem ofIntCoords_inj {x y} : S.ofIntCoords N j x = S.ofIntCoords N j y ↔ ∀ a, (x a : ZMod (ℓ ^ j)) = y a := by
  rw [eq_comm, ← sub_eq_zero, ← map_sub, ofIntCoords_eq_zero]; simp [ZMod.intCast_eq_intCast_iff_dvd_sub]

theorem pow_smul_ofIntCoords (j n : ℕ) (x) : ℓ ^ j • S.ofIntCoords N (j + n) x = S.ofIntCoords N n x := by
  simp only [ofInts_apply, smul_sum, ← map_nsmul]
  congr! 2
  simp [pow_add, ← mul_div_assoc, mul_div_mul_left, hℓ.out.ne_zero]

theorem ofIntCoords_mem_iff {x} : S.ofIntCoords N (j + n) x ∈ S.V N j ↔ ∀ a, (ℓ : ℤ) ^ n ∣ x a := by rw [mem_V, pow_smul_ofIntCoords, ofIntCoords_eq_zero]

theorem exists_ofIntCoords (h : v ∈ S.V N j) : ∃ x, S.ofIntCoords N j x = v := by
  obtain ⟨y, rfl⟩ := cls_surjective v
  rw [mem_V, ← map_nsmul, cls_eq_zero, ← span_basis, Submodule.mem_span_range_iff_exists_fun] at h
  obtain ⟨c, e⟩ := h
  have l := pow_ne_zero j (cast_ne_zero (ℓ := ℓ) ℚ_[ℓ])
  obtain rfl : ∑ a, ((c a).1 / ℓ ^ j) • S.basis N a = y := by
    simp only [div_eq_inv_mul, mul_smul, ← smul_sum, inv_smul_eq_iff₀ l]
    exact e.trans (by rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul])
  refine ⟨fun a => (c a).appr j, (sub_eq_zero.1 ?_).symm⟩
  simp only [ofInts_apply, vec_eq_cls, ← map_sum, ← map_sub, ← sum_sub_distrib, ← sub_smul, cls_eq_zero, sum_basis_mem]
  intro a
  obtain ⟨z, k⟩ := Ideal.mem_span_singleton.1 (PadicInt.appr_spec j (c a))
  have := congrArg ((↑) : _ → ℚ_[ℓ]) k
  push_cast at this ⊢
  rw [← sub_div, this, mul_div_cancel_left₀ _ l]; exact z.2

variable (S N) in
def coord (j : ℕ) : S.V N j ≃+ (Fin (S.rank N) → ZMod (ℓ ^ j)) := .symm <|
  .ofBijective (AddMonoidHom.mk' (fun x : Fin (S.rank N) → ZMod (ℓ ^ j) => (⟨S.ofIntCoords N j fun a => (x a).val, ofIntCoords_mem ..⟩ : S.V N j))
    fun x y => Subtype.ext <| (ofIntCoords_inj.2 (by simp)).trans (map_add ..))
    ⟨fun x y h => funext (by simpa using ofIntCoords_inj.1 (congrArg Subtype.val h)), fun v =>
      let ⟨x, e⟩ := exists_ofIntCoords v.2
      ⟨(x ·), Subtype.ext <| (ofIntCoords_inj.2 (by simp)).trans e⟩⟩

theorem coe_coord_symm (x) : ((S.coord N j).symm x).1 = S.ofIntCoords N j fun a => (x a).val := rfl

theorem coord_eq_iff {v : S.V N j} {x : Fin (S.rank N) → ℤ} : S.coord N j v = (fun a => (x a : ZMod (ℓ ^ j))) ↔ v.1 = S.ofIntCoords N j x := by
  rw [← AddEquiv.eq_symm_apply, Subtype.ext_iff, coe_coord_symm, (ofIntCoords_inj (y := x)).2 (by simp)]

@[simp] theorem coord_ofIntCoords (x h a) : S.coord N j ⟨S.ofIntCoords N j x, h⟩ a = x a := congrFun (coord_eq_iff.2 rfl) a

instance : Fintype (S.V N j) := .ofEquiv _ (S.coord N j).toEquiv.symm

theorem card_V : Fintype.card (S.V N j) = ℓ ^ (j * S.rank N) := by simp [Fintype.card_congr (S.coord N j).toEquiv, pow_mul]

theorem ofDigits_eq (j d) : S.ofDigits N j d = S.ofIntCoords N j fun a => numeral (d a) j := by
  simp only [ofDigits, ofInts_apply, ← map_sum]
  congr! 2 with a
  have := cast_ne_zero (ℓ := ℓ) ℚ
  induction j with
  | zero => simp [numeral]
  | succ j ih => rw [sum_range_succ, ih, numeral]; push_cast; field_simp; ring

theorem ofDigits_mem (j d) : S.ofDigits N j d ∈ S.V N j := ofDigits_eq j d ▸ ofIntCoords_mem ..

theorem ofDigits_congr {d e} (h : ∀ a, ∀ k < j, d a k = e a k) : S.ofDigits N j d = S.ofDigits N j e :=
  sum_congr rfl fun a _ => sum_congr rfl fun k m => by rw [h a k (mem_range.1 m)]

theorem ofDigits_split (l : j ≤ n) (d) : S.ofDigits N n d = S.ofDigits N j d + ∑ a, ∑ k ∈ Ico j n, S.vec N a (d a k / ℓ ^ (k + 1)) := by
  simp only [ofDigits, ← sum_add_distrib, sum_range_add_sum_Ico _ l]

theorem ofDigits_sub_mem {d e} : S.ofDigits N n d - S.ofDigits N n e ∈ S.V N j ↔ ∀ a k, j ≤ k → k < n → d a k = e a k := by
  obtain l | l := le_total n j
  · exact iff_of_true (V_mono l (sub_mem (ofDigits_mem ..) (ofDigits_mem ..))) fun _ _ _ _ => by omega
  obtain ⟨m, rfl⟩ := exists_add_of_le l
  rw [sub_mem_comm_iff, ofDigits_eq, ofDigits_eq, ← map_sub, ofIntCoords_mem_iff]
  refine forall_congr' fun a => ?_
  rw [← Nat.cast_pow, Pi.sub_apply, ← Nat.modEq_iff_dvd, numeral_modEq]
  exact ⟨fun h k l _ => Nat.add_sub_cancel' l ▸ h (k - j) (by omega), fun h k _ => h _ (by omega) (by omega)⟩

theorem ofDigits_inj {d e} : S.ofDigits N n d = S.ofDigits N n e ↔ ∀ a, ∀ k < n, d a k = e a k := by
  simpa [sub_eq_zero] using ofDigits_sub_mem (j := 0) (n := n) (d := d) (e := e)

variable (S N) in
def digits (j : ℕ) : S.V N j ≃ (Fin (S.rank N) → Fin j → Fin ℓ) := .symm <|
  .ofBijective (fun d => ⟨S.ofDigits N j fun a k => if h : k < j then d a ⟨k, h⟩ else 0, ofDigits_mem ..⟩) <|
    (Fintype.bijective_iff_injective_and_card _).2
      ⟨fun d e h => funext₂ fun a k => by simpa using ofDigits_inj.1 (congrArg Subtype.val h) a k k.2, by simp [card_V, pow_mul]⟩

theorem digits_eq_iff {v : S.V N j} {d : Fin (S.rank N) → ℕ → Fin ℓ} : S.digits N j v = (fun a k => d a k.1) ↔ v.1 = S.ofDigits N j d := by
  rw [← Equiv.eq_symm_apply, Subtype.ext_iff]
  exact Eq.congr_right (ofDigits_congr fun a k l => by simp [l])

@[simp] theorem digits_ofDigits (d h a k) : S.digits N j ⟨S.ofDigits N j d, h⟩ a k = d a k := congrFun₂ (digits_eq_iff.2 rfl) a k

theorem coe_digits_symm (d) : ((S.digits N j).symm d).1 = ∑ a, ∑ k : Fin j, S.vec N a (d a k / ℓ ^ (k.1 + 1)) :=
  show S.ofDigits N j _ = _ by simp [ofDigits, sum_range]

theorem exists_ofDigits (h : v ∈ S.V N j) : ∃ d, S.ofDigits N j d = v := ⟨_, congrArg Subtype.val ((S.digits N j).symm_apply_apply ⟨v, h⟩)⟩

end System
end GaussianFoundations.Motives

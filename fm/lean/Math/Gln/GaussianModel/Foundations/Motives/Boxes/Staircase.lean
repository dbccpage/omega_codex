import Gln.GaussianModel.Foundations.Motives.Boxes.Registers
import Gln.GaussianModel.Foundations.Motives.Readings.Basic
import Gln.GaussianModel.Foundations.Motives.FlagGeometry.Symmetry
import Gln.GaussianModel.Foundations.Motives.Arithmetic.KernelFields

noncomputable section
namespace GaussianFoundations.Motives.Boxes
open Set Function Arithmetic
variable {L : Lin} [World L] {ℓ r : ℕ} {R : Charts L ℓ Digit} {γ : Gate Digit (Fin ℓ)}

theorem gate_smul_neg_ones {T : Finset Digit} (h : ∀ x y, EqOn x y (↑T)ᶜ ↔ EqOn (γ.1 x) (γ.1 y) (↑T)ᶜ) : R.gate γ • R.q (-ones T) = R.q (-ones T) := by
  refine R.gate_q fun τ x y => ?_
  rw [show {i | τ ≤ (-ones T) i} = if τ ≤ -1 then univ else if τ ≤ 0 then (↑T)ᶜ else ∅ by ext; simp only [Finsupp.neg_apply, ones_apply]; grind]
  split_ifs; exacts [by simp, h x y, by simp]

def spares (m : ℕ) : Finset Digit := (Finset.range m).image .spare

@[simp] theorem mem_spares {m i} : i ∈ spares m ↔ ∃ k < m, .spare k = i := by simp [spares]
@[simp] theorem card_spares (m) : (spares m).card = m := by simp [spares, Finset.card_image_of_injective _ fun _ _ => Digit.spare.inj]

variable (s j m : ℕ) (ε : ℕ → ℕ) (ε' : ℕ)

def stairs : Digit → ℕ
  | .v b a k => if b = true ∧ a < s ∧ j ≤ k ∧ k < j + m then 2 * (k - j) + 1 + ε a else 0
  | .spare k => if k < m then 2 * k + 1 + ε' else 0
  | .u _ => 0

def stair : Digit →₀ ℝ := .onFinset (block s true j (j + m) ∪ spares m) (stairs s j m ε ε' ·) fun i => by
  cases i <;> simp only [ne_eq, Nat.cast_eq_zero] <;> simp [stairs]

theorem stair_apply (i) : stair s j m ε ε' i = stairs s j m ε ε' i := rfl

theorem stair_spare : stair s j m ε 0 = stair s j m ε 1 + -ones (spares m) := by
  ext i; cases i <;> simp [stair_apply, stairs, ones_apply]; split_ifs <;> simp

theorem sum_stair : ones (block s true j (j + m)) + ∑ b : Fin s, stair s j m (update 1 b 0) 0 = (s : ℝ) • stair s j m 1 0 := by
  ext i
  have (b : ℕ) : stair s j m (update 1 b 0) 0 i = stair s j m 1 0 i - match i with
      | .v _ a _ => if a = b then ones (block s true j (j + m)) i else 0
      | _ => 0 := by cases i <;> simp [stair_apply, stairs, ones_apply, update_apply]; split_ifs <;> simp
  simp only [Finsupp.add_apply, Finsupp.finsetSum_apply, Fin.sum_univ_eq_sum_range fun b => stair s j m (update 1 b 0) 0 i]
  simp only [this, Finset.sum_sub_distrib]
  cases i <;> simp
  split_ifs <;> simp [*]

variable {ε} in
theorem sum_stair_sq (h : ε ≤ 1) : (stair s j m ε 0).sum (fun _ a => a ^ 2) ≤ (s * m + m) * (2 * m) ^ 2 := by
  rw [stair, Finsupp.onFinset_sum _ (by simp)]; norm_cast
  refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => Nat.pow_le_pow_left (m := 2 * m) ?_ 2).trans
    (Nat.mul_le_mul_right _ ((Finset.card_union_le ..).trans (by simp)))
  have h : ∀ a, ε a ≤ 1 := h
  cases i <;> grind [stairs]

variable {s j m ε ε'} in
theorem gate_smul_staircase {η η'} (h : ∀ t x y, EqOn x y {i | t < stairs s j m ε ε' i} ↔ EqOn (γ.1 x) (γ.1 y) {i | t < stairs s j m η η' i}) :
    R.gate γ • R.q (stair s j m ε ε') = R.q (stair s j m η η') := R.gate_q fun τ x y => by
  simp only [stair_apply, ← Nat.ceil_le]
  cases ⌈τ⌉₊; exacts [by simp, h ..]

def spare (x : Digit → Fin ℓ) : ℕ := numeral (fun k => x (.spare k)) m

def coordinate (n : ℕ) (x : Digit → Fin ℓ) (a : ℕ) : ℤ := numeral (fun k => x (.v true a k)) n

variable [hℓ : Fact ℓ.Prime] {S : System ℓ r} {N n : ℕ}

theorem dvd_numeral_sub (d e : ℕ → Fin ℓ) {i : ℕ} (l : i ≤ n) :
    (ℓ : ℤ) ^ i ∣ numeral e n - numeral d n ↔ ∀ k, n ≤ k + i → k < n → d k = e k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' l
  rw [← Nat.cast_pow, ← Nat.modEq_iff_dvd, numeral_modEq]
  exact ⟨fun h k l _ => Nat.add_sub_cancel' (show j ≤ k by omega) ▸ h (k - j) (by omega), fun h k _ => h _ (by omega) (by omega)⟩

theorem eqOn_stairs (t : ℕ) (x y : Digit → Fin ℓ) : EqOn x y {i | t < stairs s j m ε ε' i} ↔
    (∀ a : Fin s, (ℓ : ℤ) ^ (m - (t + 1 - ε a) / 2) ∣ coordinate (j + m) y a - coordinate (j + m) x a) ∧
      (ℓ : ℤ) ^ (m - (t + 1 - ε') / 2) ∣ spare m y - spare m x := by
  simp (disch := omega) only [coordinate, spare, dvd_numeral_sub]
  refine ⟨fun h => ⟨fun a k _ _ => h ?_, fun k _ _ => h ?_⟩, fun h i (l : t < _) => ?_⟩
  iterate 2 grind [stairs]
  cases i with
  | u k => cases l
  | spare k => apply h.2 <;> grind [stairs]
  | v b a k =>
    obtain ⟨rfl, e⟩ : b = true ∧ a < s := by grind [stairs]
    apply h.1 ⟨a, e⟩ <;> grind [stairs]

variable (ℓ) in
def spareRegister : Register Digit (Fin ℓ) (ZMod (ℓ ^ m)) where
  digits := spares m
  read x := spare m x
  read_eq x y := by simp [ZMod.natCast_eq_natCast_iff', spare, Nat.mod_eq_of_lt, numeral_lt, numeral_inj, EqOn]
  surjective v := let ⟨d, e⟩ := exists_numeral v.val_lt; ⟨fun | .spare k => d k | _ => 0, by simp [spare, e]⟩

theorem coefs_off_spare : (coefs S N true n).Off (spare m) := ⟨spares m, by simp, fun x y h => numeral_inj.2 (by simpa using h)⟩

variable (S N n) in
def test : AddChar (S.V N n) (Gate Digit (Fin ℓ)) := (coefs S N true n).push (coefs_off_spare m)

theorem read_eq_ofInts (x) : ((coefs S N true n).read x).1 = S.ofIntCoords N n (coordinate n x ·) := S.ofDigits_eq ..

variable {ε} in
theorem act_stair {g : GalQ} (l : ε ≤ 1) (h : ε = 1 ∨ g ∈ S.kernel N 1) :
    R.gate ((coefs S N true (j + m)).act GalQ g) • R.q (stair (S.rank N) j m ε 0) = R.q (stair (S.rank N) j m ε 0) := by
  refine gate_smul_staircase fun t => ?_
  set T := {i | t < stairs (S.rank N) j m ε 0 i}
  set G := (coefs S N true (j + m)).act GalQ
  suffices k : ∀ g, ε = 1 ∨ g ∈ S.kernel N 1 → ∀ x y, EqOn x y T → EqOn ((G g).1 x) ((G g).1 y) T from
    fun x y => ⟨k g h x y, fun e => by simpa using k g⁻¹ (h.imp_right inv_mem) _ _ e⟩
  intro g h x y
  simp only [T, eqOn_stairs, G, (coefs_off_spare m).act]
  refine And.imp_left fun d a => ?_
  have mem (X) := S.ofIntCoords_mem_iff (N := N) (j := j + m - (m - t / 2)) (n := m - t / 2) (x := X)
  rw [Nat.sub_add_cancel (by omega)] at mem
  let C (x : Digit → Fin ℓ) (a : Fin (S.rank N)) := coordinate (j + m) x a
  let X := C y - C x
  have : g • S.ofIntCoords N (j + m) X - S.ofIntCoords N (j + m) X ∈ S.V N (j + m - (m - t / 2)) := by
    obtain rfl | h := h
    · exact sub_mem ((S.smul_mem_V g).2 ((mem X).2 d)) ((mem X).2 d)
    have := (mem (ℓ • X)).2 fun a => (pow_dvd_pow _ (show _ ≤ m - (t + 1 - ε a) / 2 + 1 by omega)).trans
      (by rw [pow_succ', Pi.smul_apply, nsmul_eq_mul]; exact mul_dvd_mul_left _ (d a))
    rw [S.mem_V, smul_sub, smul_comm, sub_eq_zero]
    exact (S.mem_kernel N 1).1 h _ (by rwa [S.mem_V, pow_one, smul_comm, ← map_nsmul])
  have := (mem (C ((G g).1 y) - C ((G g).1 x) - X)).1
    (by simpa only [X, C, G, map_sub, ← read_eq_ofInts, Register.read_act, smul_sub, System.coe_smul_V] using this) a
  exact (dvd_sub_left (d a)).1 ((pow_dvd_pow _ (by have : ε a ≤ 1 := l a; omega)).trans this)

theorem stair_add_test (b : Fin (S.rank N)) {c : ℤ} (unit : ¬(ℓ : ℤ) ∣ c) {e : S.V N (j + m)} (he : e.1 = S.vec N b (c / ℓ ^ (j + m))) :
    R.q (stair (S.rank N) j m 1 0) + R.gate (test m S N (j + m) e) • R.q (-ones (spares m)) = R.q (stair (S.rank N) j m (update 1 b 0) 0) := by
  obtain ⟨w, d, inv⟩ := ((Nat.prime_iff_prime_int.1 hℓ.out).irreducible.coprime_iff_not_dvd.2 unit).pow_left (m := m)
  have off (a : Fin (S.rank N)) : (spareRegister ℓ m).Off (coordinate (j + m) · a) := ⟨block (S.rank N) true 0 (j + m),
    fun i => by cases i <;> simp [spareRegister], fun x y h => congrArg Nat.cast (numeral_inj.2 fun k l => h _ (by simp [l]))⟩
  obtain ⟨h, out, same, read⟩ : ∃ h : Gate Digit (Fin ℓ), (∀ x, ∀ i ∉ spares m, h.1 x i = x i) ∧
      (∀ x (a : Fin (S.rank N)), coordinate (j + m) (h.1 x) a = coordinate (j + m) x a) ∧
      ∀ x, (spare m (h.1 x) : ZMod (ℓ ^ m)) = spare m x + (d * coordinate (j + m) x b : ℤ) :=
    have o := (off b).comp fun x => ((d * x : ℤ) : ZMod (ℓ ^ m))
    ⟨_, fun x _ => (spareRegister ℓ m).add_apply _ o x, fun x a => (off a).add _ o x, (spareRegister ℓ m).read_add _ o⟩
  have keep (x) : spare m ((test m S N (j + m) e).1 x) = spare m x := (coefs_off_spare m).push ..
  have move (x) := congrArg Subtype.val ((coefs S N true (j + m)).read_push (coefs_off_spare m) e x)
  rw [← test] at move
  generalize test m S N (j + m) e = g at *
  have mul (x) : (g * h).1 x = g.1 (h.1 x) := rfl
  have fix : R.gate h • R.q (-ones (spares m)) = R.q (-ones (spares m)) := gate_smul_neg_ones fun x y => forall₂_congr fun i n => by rw [out x i n, out y i n]
  have A (x) : (ℓ : ℤ) ^ m ∣ spare m ((g * h).1 x) - (spare m x + d * coordinate (j + m) x b) := by
    rw [← Nat.cast_pow, ← ZMod.intCast_eq_intCast_iff_dvd_sub, mul, keep]; simp [read]
  have B (x) (a : Fin (S.rank N)) :
      (ℓ : ℤ) ^ m ∣ coordinate (j + m) ((g * h).1 x) a - (coordinate (j + m) x a - spare m ((g * h).1 x) * if a = b then c else 0) := by
    let C (x : Digit → Fin ℓ) (a : Fin (S.rank N)) := coordinate (j + m) x a
    have : S.ofIntCoords N (j + m) (C (g.1 (h.1 x)) - (C (h.1 x) - spare m (h.1 x) • Pi.single b c)) = 0 := by
      simp only [C, map_sub, map_nsmul, ← read_eq_ofInts, S.ofIntCoords_single, ← he, move]; simp
    simpa [C, keep, same, Pi.single_apply] using (pow_dvd_pow _ (m.le_add_left j)).trans (S.ofIntCoords_eq_zero.1 this a)
  have key (k) : R.gate (g * h) • R.q (stair (S.rank N) j m (update 1 b 0) k) = R.q (stair (S.rank N) j m (update 1 b k) 0) := by
    refine gate_smul_staircase fun t x y => ?_
    generalize (g * h).1 = γ at A B
    have A := dvd_sub (A y) (A x)
    have B (a) := dvd_sub (B y a) (B x a)
    have split (P : Fin (S.rank N) → Prop) (Q) : (∀ a, P a) ∧ Q ↔ (∀ a ≠ b, P a) ∧ P b ∧ Q := by clear * -; grind
    rw [eqOn_stairs, eqOn_stairs, split, Iff.comm, split, Iff.comm]
    refine and_congr (forall₂_congr fun a n => ?_) ?_
    · simp only [update_of_ne (Fin.val_injective.ne n)]
      refine (dvd_iff_dvd_of_dvd_sub ((pow_dvd_pow _ (Nat.sub_le ..)).trans ?_)).symm
      convert B a using 1; simp only [n, ↓reduceIte]; ring
    specialize B b
    simp only [update_self, ↓reduceIte] at B ⊢
    obtain ⟨P, p⟩ := pow_dvd_pow (ℓ : ℤ) (show m - (t + 1 - 0) / 2 ≤ m - (t + 1 - k) / 2 by omega)
    obtain ⟨Q, q⟩ := pow_dvd_pow (ℓ : ℤ) (m.sub_le ((t + 1 - k) / 2))
    rw [q] at A B inv; rw [p] at A B inv ⊢
    obtain ⟨α, A⟩ := A; obtain ⟨β, B⟩ := B
    generalize (ℓ : ℤ) ^ (m - (t + 1 - 0) / 2) = O at *
    constructor <;> rintro ⟨⟨u, U⟩, v, V⟩
    · exact ⟨⟨Q * (β - c * α + w * (coordinate (j + m) y b - coordinate (j + m) x b)) - c * v,
        by linear_combination B - c * A - c * V - (coordinate (j + m) y b - coordinate (j + m) x b) * inv⟩,
        P * Q * α + P * v + d * u, by linear_combination A + V + d * U⟩
    · exact ⟨⟨P * u + c * v - P * Q * β, by linear_combination U + c * V - B⟩, Q * (d * β - α + w * (spare m (γ y) - spare m (γ x))) - d * u,
        by linear_combination d * B - A - d * U - (spare m (γ y) - spare m (γ x) : ℤ) * inv⟩
  rw [← key 0, stair_spare _ _ _ (update 1 _ 0), R.q_add, Flag.aut_add, key 1, map_mul, mul_smul, fix, show update (1 : ℕ → ℕ) b 1 = 1 from update_eq_self ..]

end GaussianFoundations.Motives.Boxes

import Gln.GaussianModel.RankTwo.SecondReduction.Jensen.TwoDivisors
import Gln.GaussianModel.RankTwo.Foundations.TensorProducts.Multiplication
import Gln.GaussianModel.RankTwo.Lattices.DegreeOnePrimes

noncomputable section
namespace RankTwoForms.Integers.Jensen
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Finset

instance : Countable Fld := Finsupp.Countable.of_moduleFinite (R := ℚ)

variable (p : RayPrime) (j : ℕ)

def Cong (a b : Fld) : Prop := p.abv (a - b) < ((p : ℝ) ^ j)⁻¹
deriving Decidable

def close (a b : Fld) : ℝ := ∑ i ∈ range j, if Cong p i a b then 1 else 0

def Potential (v : ℝ) (U : Fld → ℝ) : Prop := ∃ (α : Type) (s : Finset α) (b : α → Fld) (μ : α → ℝ) (l : α → ℕ) (c : ℝ),
  (∀ k ∈ s, p.abv (b k) ≤ 1 ∧ 0 ≤ μ k ∧ l k ≤ j) ∧ ∑ k ∈ s, μ k ≤ v ∧ ∀ a, U a = c + ∑ k ∈ s, μ k * close p (l k) a (b k)

variable {K : Lin} [Tensor K] [ValuedField K] {ι κ P : Type} [Finite ι] [Finite κ] (S : Set Site)

def Interpolates (ε v : ℝ) (L : K.Mod ι) (X : K.Sub ι) (V : Fld → K.Sub ι) : Prop :=
  ∀ j a (B : Finset Fld) w U, p.abv a ≤ 1 → (∀ b ∈ B, p.abv b ≤ 1 ∧ ¬Cong p j a b) → Potential p j w U → w + (#B + 2) * ε ≤ v →
    ∃ H, Lies S H ∧ H ≤ sub X ∧ (∀ b ∈ B, H ≤ sub (V b)) ∧ L ≤ H ⊔ sub (V a) ∧
      ∀ c, p.abv c ≤ 1 → H ≤ twist (U c - U a + ε * (∑ b ∈ B, (close p j c b - close p j a b) - 3 * (j + 1))) L ⊔ sub (V c)

inductive Family (v : ℝ) (a : P → Fld) : (P → K.Mod Unit) → Prop
  | base {U M} : Potential p j v U → Lies Sᶜ M → Family v a fun z => twist (U (a z)) M
  | sup {M M'} : Family v a M → Family v a M' → Family v a fun z => M z ⊔ M' z

variable {p j S} {j' : ℕ} {a b c : Fld} {v w ε e : ℝ} {U U' : Fld → ℝ}

theorem Potential.const (c) (h : 0 ≤ v) : Potential p j v fun _ => c := ⟨Unit, ∅, 0, 0, 0, c, by simpa⟩

theorem Potential.mono (l : j ≤ j') (l' : v ≤ w) : Potential p j v U → Potential p j' w U
  | ⟨α, s, b, μ, k, c, h, le, e⟩ => ⟨α, s, b, μ, k, c, fun k m => ⟨(h k m).1, (h k m).2.1, (h k m).2.2.trans l⟩, le.trans l', e⟩

theorem Potential.add : Potential p j v U → Potential p j w U' → Potential p j (v + w) fun a => U a + U' a
  | ⟨_, s, b, μ, l, c, h, le, e⟩, ⟨_, s', b', μ', l', c', h', le', e'⟩ =>
    ⟨_, s.disjSum s', Sum.elim b b', Sum.elim μ μ', Sum.elim l l', c + c', by simpa using ⟨h, h'⟩, by simpa using add_le_add le le',
      fun a => by simp [e, e']; ring⟩

theorem close_nonneg : 0 ≤ close p j a b := by unfold close; positivity
theorem close_le : close p j a b ≤ j := by simpa [close] using card_filter_le (range j) _

theorem Cong.symm (h : Cong p j a b) : Cong p j b a := by rwa [Cong, p.abv.map_sub]

section

@[simp] theorem Cong.rfl : Cong p j a a := by simpa [Cong] using pow_pos (Nat.cast_pos.2 p.2.pos) j

theorem Cong.trans (h : Cong p j a b) (h' : Cong p j b c) : Cong p j a c := by
  simpa [Cong] using (p.isNonarchimedean_abv ..).trans_lt (max_lt h h')

theorem Cong.iff (h : Cong p j a b) : Cong p j a c ↔ Cong p j b c := ⟨h.symm.trans, h.trans⟩

theorem Cong.mono {i} (h : Cong p j a b) (l : i ≤ j) : Cong p i a b :=
  have : (1 : ℝ) ≤ p := mod_cast p.2.one_le
  lt_of_lt_of_le h (by gcongr)

theorem cong_iff : Cong p j a b ↔ p.abv (a - b) ≤ ((p : ℝ) ^ (j + 1))⁻¹ := by
  have := Padic.norm_le_pow_iff_norm_lt_pow_add_one (p.toPadic (a - b)) (-(j + 1 : ℕ))
  rw [← p.abv_apply, zpow_neg, zpow_natCast] at this
  simpa [Cong] using this.symm

@[simp] theorem close_self : close p j a a = j := by simp [close]

end

namespace Family
variable {a : P → Fld} {M : P → K.Mod Unit}

theorem lies (f : Family p j S v a M) (z) : Lies Sᶜ (M z) := by
  induction f with
  | base _ l => simpa
  | sup _ _ h h' => exact Class.sup _ h h'

theorem mono (f : Family p j S v a M) (l : j ≤ j') (l' : v ≤ w) : Family p j' S w a M := by
  induction f with
  | base u m => exact base (u.mono l l') m
  | sup _ _ h h' => exact h.sup h'

theorem anti {T} (f : Family p j T v a M) (l : S ⊆ T) : Family p j S v a M := by
  induction f with
  | base u m => exact base u (Lies.mono m (by simpa))
  | sup _ _ h h' => exact h.sup h'

theorem const {M : K.Mod Unit} (l : Lies Sᶜ M) (h : 0 ≤ v) : Family p j S v a fun _ => M := by simpa using base (a := a) (.const (p := p) (j := j) 0 h) l

theorem finsetSup {α : Type*} {s : Finset α} {M : α → P → K.Mod Unit} (f : ∀ i ∈ s, Family p j S v a (M i)) (h : 0 ≤ v) :
    Family p j S v a fun z => s.sup (M · z) := by
  induction s using Finset.cons_induction with
  | empty => exact const (Class.bot _) h
  | cons i s _ ih => simpa only [sup_cons] using (f i (by simp)).sup (ih (by grind))

theorem free {L : K.Mod ι} {X V} {Z : P → K.Sub ι} {A B : Finset P} {t : P → ℝ} (f : Family p j S w a M) (i : Interpolates p S ε v L X V)
    (pos : 0 ≤ ε) (int : ∀ z, p.abv (a z) ≤ 1) (lL : Lies S L) (on : ∀ a, On S (V a)) (le : ∀ z, V (a z) ≤ Z z)
    (d : ∀ z ∈ B, ∀ y ∈ B, Cong p j (a z) (a y) → z = y) (deg : w + (#B + 2) * ε ≤ v) (near : ∀ z, |ε * ∑ y ∈ B, close p j (a z) (a y) - t z| ≤ e) (c : ℝ) :
    Free X A Z (2 * e + 3 * ε * (j + 1)) B fun z => twist (t z + c) (M z • L) := by
  classical
  induction f with
  | sup f f' h h' =>
    convert h.sup h' using 2 with z
    rw [sup_smul_eq (Apart.symm ⟨S, lL, f.lies z⟩) (Apart.symm ⟨S, lL, f'.lies z⟩), Hom.map_sup]
  | @base U M u lM =>
    intro z m
    obtain ⟨H, lH, x, zero, one, small⟩ := i j (a z) ((B.erase z).image a) w U (int z) (by grind) u
      (le_trans (by gcongr; exact card_image_le.trans card_erase_le) deg)
    have mul {Y Y' : K.Mod ι} (z) (l : Lies S Y) (l' : Lies S Y') (h : Y ≤ Y' ⊔ sub (V (a z))) (s) : twist s (M • Y) ≤ twist s (M • Y') ⊔ sub (Z z) := by
      have := on (a z)
      rw [← twist_sub s, ← Hom.map_sup, twist_le_twist_iff]
      exact (smul_le_right h).trans (le_of_eq_of_le smul_sup_eq (sup_le_sup_left (by simpa using inf_le_of_left_le (sub_le_sub_iff_le.2 (le z))) _))
    have inside {X} (h : H ≤ sub X) : M • H ≤ sub X := (smul_le_span ..).trans (sub_le_sub_iff_le.2 (span_le_iff.2 h))
    refine ⟨twist (t z + c + U (a z)) (M • H), le_inf (by simpa using inside x) (Finset.le_inf fun y _ => ?_),
      fun y k n => twist_le_sub.2 ((inside (zero _ (by grind))).trans (sub_le_sub_iff_le.2 (le y))), by simpa only [twist_smul, twist_twist] using mul z lL lH one _⟩
    rw [twist_twist]
    refine (mul y lH (Lies.twist lL _) (small _ (int y)) _).trans (sup_le_sup_right ?_ _)
    simp only [smul_twist, twist_smul, twist_twist]
    refine twist_le_twist ?_ le_rfl
    rw [sum_image (g := a) fun x h x' h' e => d x (mem_of_mem_erase h) x' (mem_of_mem_erase h') (e ▸ .rfl), sum_erase_eq_sub m, sum_sub_distrib, close_self]
    nlinarith [abs_le.1 (near y), abs_le.1 (near z), close_le (p := p) (j := j) (a := a y) (b := a z)]

end Family
end RankTwoForms.Integers.Jensen

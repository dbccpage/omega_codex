import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.LongBoxTests
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Skoda

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer
open RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes Grand.Limit
open FormsAsCovers.Tests (Cox)

variable {P' A' : Type} [Divisors P'] [Ring A'] {d : ℕ} (F : Tests.Filtration (convex P') d A') (w w' : P' → ℝ)

def eqns : AddSubmonoid ((ℝ × ℝ) × (P' → ℝ) × Additive (Subring.center A')ˣ) where
  carrier := {E | (0 ≤ E.1 ∧ 0 ≤ E.2.1) ∧ E.2.1 - plane w w' E.1 ∈ units P' ∧ E.2.2.toMul.1.1 ∈ F.sec (plane w w' E.1 - E.2.1) ∧
    E.2.2.toMul⁻¹.1.1 ∈ F.sec (E.2.1 - plane w w' E.1)}
  zero_mem' := by simp [F.one le_rfl]
  add_mem' a b := ⟨⟨add_nonneg a.1.1 b.1.1, add_nonneg a.1.2 b.1.2⟩, by convert add_mem a.2.1 b.2.1 using 1; simp only [Prod.fst_add, Prod.snd_add, map_add]; abel,
    sec_congr (F.mul a.2.2.1 b.2.2.1) (by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel), sec_congr (F.mul b.2.2.2 a.2.2.2) (by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel)⟩

variable {F w w'}

def degrees : eqns F w w' →+ ℝ × ℝ := .comp (.fst ..) (AddSubmonoid.subtype _)
def zeros : eqns F w w' →+ P' → ℝ := .comp (.comp (.fst ..) (.snd ..)) (AddSubmonoid.subtype _)

theorem degrees_nonneg (E : eqns F w w') : 0 ≤ degrees E := E.2.1.1
theorem zeros_nonneg (E : eqns F w w') : 0 ≤ zeros E := E.2.1.2

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} [Module ℝ G] {P : Type}

variable (F w w') in
structure Acts (O : Over 𝒜) (K : Cox 𝔸 P) (z z' : G) where
  zero : F.X = 0
  nef {g : ℝ × ℝ} : 0 ≤ g → IsConvex (plane w w' g) ∧ 0 ≤ plane w w' g
  of : ℝ × ℝ → A' → O.B'
  mem (g s) : of g s ∈ O.deg (plane z z' g)
  add {g s t} : 0 ≤ g → s ∈ F.sec (plane w w' g) → t ∈ F.sec (plane w w' g) → of g (s + t) = of g s + of g t
  mul {g h s t} : 0 ≤ g → 0 ≤ h → s ∈ F.sec (plane w w' g) → t ∈ F.sec (plane w w' h) → of (g + h) (s * t) = of g s * of h t
  one {g} : 0 ≤ g → of g 1 = ((O.cox K).form (plane z z' g)).x
  commute {g s} : 0 ≤ g → s ∈ F.sec (plane w w' g) → ∀ x, Commute (of g s) (O.hom x)
  central {g s} : 0 ≤ g → s ∈ F.sec (plane w w' g) → (∀ t, Commute s t) → ∀ x, Commute (of g s) x

namespace Acts
variable {O : Over 𝒜} {K : Cox 𝔸 P} {z z' : G} (α : Acts F w w' O K z z') {W Φ Ψ J : eqns F w w'} {g : ℝ × ℝ}

theorem mem_sec (E : eqns F w w') : E.1.2.2.toMul.1.1 ∈ F.sec (plane w w' (degrees E)) := sec_mono E.2.2.2.1 (sub_le_self _ E.2.1.2)

def form : AddChar (eqns F w w') (Axes.Form O.deg) where
  toFun E := ⟨_, _, α.mem .., α.central E.2.1.1 (mem_sec E) fun t => (Subring.mem_center_iff.1 (Subtype.prop _) t).symm⟩
  map_zero_eq_one' := form_ext (map_zero (plane z z')) ((α.one le_rfl).trans (by rw [map_zero, Cox.form_zero]))
  map_add_eq_mul' E E' := form_ext (map_add (plane z z') ..) (α.mul E.2.1.1 E'.2.1.1 (mem_sec E) (mem_sec E'))

theorem form_g : (α.form W).g = plane z z' (degrees W) := rfl

theorem slow (E) : Slow z z' (α.form E).g (degrees E).2 := ⟨E.2.1.1.2, _, rfl⟩

theorem exists_pole (pos : 0 ≤ g) : ∃ E, degrees E = g ∧ zeros E = plane w w' g ∧ α.form E = (O.cox K).form (plane z z' g) :=
  ⟨⟨(g, plane w w' g, 0), ⟨pos, (α.nef pos).2⟩, by simp [F.one le_rfl]⟩, rfl, rfl, form_ext rfl (α.one pos)⟩

include α in
theorem isConvex {c : ℝ} (l : c • degrees Φ ≤ degrees W) : IsConvex (zeros W - c • zeros Φ) := by
  convert (α.nef (sub_nonneg.2 l)).1.plus (Divisors.unit_mem (sub_mem W.2.2.1 (Submodule.smul_mem _ c Φ.2.2.1))) using 1
  simp only [map_sub, map_smul]; dsimp [zeros, degrees]; module

theorem relation {a b} (l : degrees Φ ≤ degrees W) (l' : degrees J ≤ degrees W) (x : a ∈ F.sec (zeros W - zeros Φ)) (y : b ∈ F.sec (zeros W - zeros J)) (e : a + b = 1) :
    ∃ a ∈ O.deg ((α.form W).g - (α.form Φ).g), ∃ b ∈ O.deg ((α.form W).g - (α.form J).g), (∀ x, Commute a (O.hom x) ∧ Commute b (O.hom x)) ∧ Commute a b ∧
      (α.form W).x = a * (α.form Φ).x + b * (α.form J).x := by
  let q (Φ : eqns F w w') := (W.1.2.2.toMul * Φ.1.2.2.toMul⁻¹).1
  have key {Φ a} (l : degrees Φ ≤ degrees W) (x : a ∈ F.sec (zeros W - zeros Φ)) : a * q Φ ∈ F.sec (plane w w' (degrees W - degrees Φ)) ∧
      a * W.1.2.2.toMul.1.1 ∈ F.sec (plane w w' (degrees W)) ∧ α.of (degrees W) (a * W.1.2.2.toMul.1.1) = α.of (degrees W - degrees Φ) (a * q Φ) * (α.form Φ).x := by
    have m : a * q Φ ∈ F.sec (plane w w' (degrees W - degrees Φ)) := sec_congr (F.mul x (F.mul W.2.2.2.1 Φ.2.2.2.2)) (by simp only [map_sub, map_smul]; dsimp [zeros, degrees]; module)
    have e : a * q Φ * Φ.1.2.2.toMul.1.1 = a * W.1.2.2.toMul.1.1 := (mul_assoc ..).trans congr(a * $(inv_mul_cancel_right W.1.2.2.toMul Φ.1.2.2.toMul).1.1)
    exact ⟨m, e ▸ sec_congr (F.mul m (mem_sec Φ)) (by rw [← map_add, sub_add_cancel]), by
      simpa only [e, sub_add_cancel] using! α.mul (sub_nonneg.2 l) (degrees_nonneg Φ) m (mem_sec Φ)⟩
  obtain ⟨⟨m, k, p⟩, m', k', p'⟩ := And.intro (key l x) (key l' y)
  rw [← sub_nonneg] at l l'
  simp only [form_g, ← map_sub]
  refine ⟨_, α.mem .., _, α.mem .., fun x => ⟨α.commute l m x, α.commute l' m' x⟩, ?_, by rw [← p, ← p', ← α.add (degrees_nonneg W) k k', ← add_mul, e, one_mul]; rfl⟩
  have c (Φ t) : Commute t (q Φ).1 := Subring.mem_center_iff.1 (q Φ).2 t
  have ab : Commute a b := eq_sub_of_add_eq' e ▸ (Commute.one_right a).sub_right rfl
  rw [commute_iff_eq, ← α.mul l l' m m', ← α.mul l' l m' m, add_comm, (ab.mul_left (c ..).symm).mul_right (c ..)]

theorem mem_span (l : degrees Φ ≤ degrees W) (l' : degrees J ≤ degrees W) (le : zeros Φ ⊓ zeros J ≤ zeros W) :
    (α.form W ^ (d + 1)).x ∈ Ideal.span {(α.form Φ).x, (α.form J).x} := by
  have top : d • (zeros W - zeros Φ ⊓ zeros J) ≤ d • zeros W := nsmul_le_nsmul_right (sub_le_self _ (le_inf Φ.2.1.2 J.2.1.2)) _
  have := skoda_one (s := 1) α.zero (Divisors.unit_mem (zero_mem _)) (α.isConvex ((one_smul ..).trans_le l)) (α.isConvex ((one_smul ..).trans_le l'))
  simp only [one_smul, zero_add, ← sub_inf] at this
  obtain ⟨a, x, b, y, e⟩ := this (F.one (nsmul_nonneg (sub_nonneg.2 le) _))
  have big : degrees W ≤ degrees ((d + 1) • W) := map_nsmul degrees _ W ▸ le_self_nsmul W.2.1.1 d.succ_ne_zero
  obtain ⟨a, -, b, -, -, -, e⟩ := α.relation (l.trans big) (l'.trans big) (sec_mono x (by grw [top, map_nsmul, succ_nsmul', sub_add_eq_add_sub]))
    (sec_mono y (by grw [top, map_nsmul, succ_nsmul', sub_add_eq_add_sub])) e
  exact α.form.map_nsmul_eq_pow .. ▸ Ideal.mem_span_pair.2 ⟨a, b, e.symm⟩

theorem exists_lead {c : ℝ} {Z : eqns F w w'} (j : ℕ) (pos : 0 < c) (l : degrees Φ ≤ degrees (Ψ + Z)) (l' : c • degrees J ≤ degrees Z) (le : c • zeros J ⊓ zeros Φ ≤ zeros Ψ) :
    letI Φ' := α.form Φ * α.form Φ; letI Ψ' := α.form Φ * α.form (Ψ + Z)
    ∃ k : ℕ, ∀ n : ℕ, ∃ a ∈ O.deg ((Ψ' ^ k).g + n • (Ψ'.g - Φ'.g)), ∃ b ∈ O.deg ((Ψ' ^ k * Ψ' ^ n).g - (α.form J ^ j).g),
      (∀ x, Commute a (O.hom x) ∧ Commute b (O.hom x)) ∧ Commute a b ∧ (Ψ' ^ k * Ψ' ^ n).x = a * (Φ' ^ n).x + b * (α.form J ^ j).x := by
  obtain ⟨k, big⟩ := exists_lt_nsmul pos j
  refine ⟨k + d, fun n => ?_⟩
  have := skoda (s := 1) α.zero (Divisors.unit_mem (zero_mem _)) (α.isConvex ((one_smul ..).trans_le l))
    (α.isConvex (W := Φ + Z) (l'.trans (le_add_of_nonneg_left Φ.2.1.1))) n k
  generalize e : (zeros (Ψ + Z) - (1 : ℝ) • zeros Φ) ⊔ (zeros (Φ + Z) - c • zeros J) = M at this
  have pts (p) : 0 ≤ zeros Φ p ∧ 0 ≤ zeros Ψ p ∧ 0 ≤ zeros Z p ∧ 0 ≤ zeros J p := ⟨Φ.2.1.2 p, Ψ.2.1.2 p, Z.2.1.2 p, J.2.1.2 p⟩
  have mem (p) : 0 ≤ M p ∧ M p ≤ zeros Φ p + zeros Ψ p + zeros Z p := by
    have := pts p; have := mul_nonneg pos.le this.2.2.2; have := le p
    subst e; simp only [map_add, one_smul]; dsimp at *; grind
  obtain ⟨a, x, b, y, e⟩ := this (F.one (by rw [zero_add]; exact nsmul_nonneg (mem · |>.1) _))
  rw [nsmul_eq_mul] at big
  have p := degrees_nonneg Φ; have q := degrees_nonneg Ψ; have s := degrees_nonneg (Φ + (Ψ + Z))
  have := α.relation (W := (k + d) • (Φ + (Ψ + Z)) + n • (Φ + (Ψ + Z))) (Φ := n • (Φ + Φ)) (J := j • J) ?_ ?_ (sec_mono x fun p => ?_) (sec_mono y fun p => ?_) e
  · generalize Ψ + Z = Ψ at this
    simp only [AddChar.map_add_eq_mul, AddChar.map_nsmul_eq_pow] at this
    exact this.imp fun a => .imp_left fun m => by convert m using 2; simp only [mul_g, pow_g]; module
  · rw [map_add, map_nsmul, map_nsmul, map_nsmul]; exact le_add_of_nonneg_of_le (nsmul_nonneg s _) (nsmul_le_nsmul_right (add_le_add le_rfl l) n)
  · rw [← add_smul, map_nsmul, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ]
    refine (smul_le_smul_of_nonneg_right big.le J.2.1.1).trans (.trans ?_ (nsmul_le_nsmul_left s (by omega : k ≤ _)))
    rw [mul_smul, Nat.cast_smul_eq_nsmul]
    exact nsmul_le_nsmul_right (le_add_of_nonneg_of_le p (le_add_of_nonneg_of_le q l')) k
  · simp only [map_add, map_nsmul]; simp; grw [(mem p).2]; linarith
  · simp only [map_add, map_nsmul]; simp; grw [(mem p).2]; nlinarith [pts p, k.cast_nonneg (α := ℝ)]

theorem of_mem {s} (l : degrees Φ ≤ g) (m : s ∈ F.sec (plane w w' g - zeros Φ)) : α.of g s ∈ Ideal.span {(α.form Φ).x} := by
  have := α.mul (sub_nonneg.2 l) Φ.2.1.1 (sec_congr (F.mul m Φ.2.2.2.2) (by rw [map_sub]; exact sub_add_sub_cancel ..)) (mem_sec Φ)
  rw [mul_assoc, ← Subring.coe_mul, Units.inv_mul, Subring.coe_one, mul_one] at this
  exact Ideal.mem_span_singleton'.2 ⟨_, this.symm.trans (congrArg (α.of · s) (sub_add_cancel ..))⟩

theorem mem_three (zero : zeros Φ ⊓ zeros Ψ ⊓ zeros J = 0) (l : (4 * d + 2) • (degrees Φ + degrees Ψ) + 2 • degrees J ≤ degrees W) :
    (α.form W).x ∈ Ideal.span {(α.form Φ).x, (α.form Ψ).x, (α.form J).x} := by
  have pos (E : eqns F w w') : 0 ≤ degrees E ∧ 0 ≤ zeros E := E.2.1
  have convex {E : eqns F w w'} {g} {c : ℝ} (p : 0 ≤ g) : IsConvex (plane w w' g + c • (plane w w' (degrees E) - zeros E)) :=
    IsConvex.plus (α.nef p).1 (Divisors.unit_mem (Submodule.smul_mem _ _ (sub_mem_comm_iff.1 E.2.2.1)))
  obtain ⟨c, c0, e⟩ : ∃ c > (0 : ℝ), (2 * d + 1) * c = 1 := ⟨_, by positivity, mul_inv_cancel₀ (by positivity)⟩
  have j := smul_nonneg c0.le (pos J).1
  obtain ⟨T, t⟩ : ∃ T, T = plane w w' (degrees Φ + degrees Ψ + c • degrees J) := ⟨_, rfl⟩
  have x : IsConvex (T - zeros Φ) := by convert convex (E := Φ) (c := 1) (add_nonneg (pos Ψ).1 j) using 1; simp only [t, map_add]; module
  have y : IsConvex (T - zeros Ψ) := by convert convex (E := Ψ) (c := 1) (add_nonneg (pos Φ).1 j) using 1; simp only [t, map_add]; module
  have z : IsConvex (T - c • zeros J) := by convert convex (E := J) (c := c) (add_nonneg (pos Φ).1 (pos Ψ).1) using 1; simp only [t, map_add, map_smul]; module
  have xy : IsConvex (T - zeros Φ ⊓ zeros Ψ) := sub_inf (zeros Φ) _ T ▸ Divisors.sup_mem x y
  have top : (T - zeros Φ ⊓ zeros Ψ) ⊔ (T - c • zeros J) = T := by
    rw [← sub_inf, sub_eq_self]; funext p
    obtain ⟨z, k⟩ | ⟨z, k⟩ := min_eq_iff.1 (congrFun zero p) <;> rw [Pi.inf_apply, Pi.smul_apply, z] <;> rw [z] at k
    exacts [min_eq_left (mul_nonneg c0.le k), by simpa using k]
  obtain ⟨Q, q, sum⟩ : ∃ Q, IsConvex Q ∧ Q + (4 * d + 2) • T = plane w w' (degrees W) := ⟨_, (α.nef (sub_nonneg.2 l)).1, by
    simp only [t, map_sub, map_add, map_smul, map_nsmul]; linear_combination (norm := module) (2 * e) • plane w w' (degrees J)⟩
  have first := skoda (s := W.1.2.2.toMul.1.1) α.zero q xy z (d + 1) (2 * d + 1)
  rw [top] at first
  obtain ⟨s, m, v, k, e₁⟩ := first (sec_congr (mem_sec W) (by rw [← sum]; module))
  have second := skoda_one (s := s) α.zero (IsConvex.plus q (IsConvex.nsmul' (top ▸ Divisors.sup_mem xy z :) (3 * d + 1))) x y
  rw [← sub_inf] at second
  obtain ⟨a, ma, b, mb, rfl⟩ := second (sec_congr m (by module))
  have le : T - zeros Φ ⊓ zeros Ψ ≤ T := sub_le_self _ (le_inf (pos Φ).2 (pos Ψ).2)
  replace ma : a ∈ F.sec (plane w w' (degrees W) - zeros Φ) := sec_mono ma (by grw [le, ← sum]; exact le_of_eq (by module))
  replace mb : b ∈ F.sec (plane w w' (degrees W) - zeros Ψ) := sec_mono mb (by grw [le, ← sum]; exact le_of_eq (by module))
  replace k : v ∈ F.sec (plane w w' (degrees W) - zeros J) := sec_congr k (by linear_combination (norm := module) sum - e • zeros J)
  have up {E s} (m : s ∈ F.sec (plane w w' (degrees W) - zeros E)) := sec_mono m (sub_le_self _ (pos E).2)
  replace l := (add_le_add (le_self_nsmul (add_nonneg (pos Φ).1 (pos Ψ).1) (by simp)) (le_self_nsmul (pos J).1 two_ne_zero)).trans l
  have both := le_of_add_le_of_nonneg_left l (pos J).1
  rw [show (α.form W).x = α.of (degrees W) (a + b + v) from congrArg _ e₁.symm, α.add (pos W).1 (add_mem (up ma) (up mb)) (up k), α.add (pos W).1 (up ma) (up mb)]
  exact add_mem (add_mem (Ideal.span_mono (by simp) (α.of_mem (le_of_add_le_of_nonneg_left both (pos Ψ).1) ma))
    (Ideal.span_mono (by simp) (α.of_mem (le_of_add_le_of_nonneg_right both (pos Φ).1) mb)))
      (Ideal.span_mono (by simp) (α.of_mem (le_of_add_le_of_nonneg_right l (add_nonneg (pos Φ).1 (pos Ψ).1)) k))

end Acts
end FormsAsCovers.Summit.Fibres.Finer

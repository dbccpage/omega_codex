import Gln.GaussianModel.FormsAsCovers.SheafTests.HeckeRecurrence.Defs
import Gln.GaussianModel.Ramanujan.Stability.Mass

noncomputable section
namespace FormsAsCovers.Tests
open CategoryTheory Limits RamanujanBound Real Sheaves MeasureTheory
open Stability (arch)
variable {P : Type} (T : Sheaves P) (S : P → ℝ) {𝒟 : Type*} [Category 𝒟] [Preadditive 𝒟] [HasZeroObject 𝒟] [HasShift 𝒟 ℤ]
  [∀ n : ℤ, (shiftFunctor 𝒟 n).Additive] [Pretriangulated 𝒟] (σ : Stability 𝒟)

def HasImage (q : 𝒟 → T.Ob) (θ : ℝ) (D D' : P → ℝ) (X : 𝒟) : Prop :=
  ∃ I Q K X' C, q X' = T.twist (-D) (q X) ∧ q C = T.cone D (q X) ∧ IsExt I X Q ∧ IsExt X' I K ∧ σ.Cuts θ K C Q ∧ T.Kills D (q Q) ∧ T.Kills D' (q I)

structure Angles where
  q : 𝒟 → T.Ob
  range {M} : T.LiesOn S M ↔ ∃ X, q X = M
  ext_iff {A B C} : T.Ext (q A) (q B) (q C) ↔ IsExt A B C
  c : ℝ
  pos : 0 < c
  mass_le (X) : T.mass (q X) ≤ c * σ.mass X
  le_mass (X) : σ.mass X ≤ c * T.mass (q X)
  turn {u X X'} : T.Flat S u → q X' = T.twist u (q X) → ∀ θ, (σ.below θ X → σ.below θ X') ∧ (σ.above θ X → σ.above θ X')
  retract {D X C} : T.Eff D → T.Kills D (q X) → q C = T.cone D (q X) → Nonempty (Retract X C)
  kills_lo {D X} : T.Flat S D → 0 ≤ D → T.Kills D (q X) → ∀ θ, T.Kills D (q (σ.lo θ X))

variable {T S σ} {u D D' V : P → ℝ} {X X' A B C : 𝒟} {θ φ a b : ℝ}

namespace Angles
variable (𝒜 : Angles T S σ)

class HasImages : Prop where
  image {D D' : P → ℝ} {X : 𝒟} {θ : ℝ} : T.Flat S D → T.Flat S D' → 0 ≤ D → 0 ≤ D' → σ.Between θ (θ + π) X → T.Kills (D + D') (𝒜.q X) → HasImage T σ 𝒜.q θ D D' X
  kills_sub {D : P → ℝ} {A B C : 𝒟} {θ : ℝ} : T.Flat S D → 0 ≤ D → IsExt A B C → σ.below (θ + π) A → σ.above θ C → T.Kills D (𝒜.q B) → T.Kills D (𝒜.q A)

structure Splits (D D' : P → ℝ) : Prop where
  cuts {X : 𝒟} : T.Kills (D + D') (𝒜.q X) → ∀ θ, T.Kills (D + D') (𝒜.q (σ.lo θ X)) ∧ T.Kills (D + D') (𝒜.q (σ.hi θ X))
  image {X : 𝒟} {θ : ℝ} : σ.Between (θ - π / 2) θ X → T.Kills (D + D') (𝒜.q X) → ∃ φ, HasImage T σ 𝒜.q φ D D' X

theorem liesOn (X) : T.LiesOn S (𝒜.q X) := 𝒜.range.2 ⟨X, rfl⟩

def tw (u : P → ℝ) (X : 𝒟) : 𝒟 := @Function.invFun _ _ ⟨X⟩ 𝒜.q (T.twist u (𝒜.q X))

def cn (D : P → ℝ) (X : 𝒟) : 𝒟 := @Function.invFun _ _ ⟨X⟩ 𝒜.q (T.cone D (𝒜.q X))

@[simp] theorem q_tw : 𝒜.q (𝒜.tw u X) = T.twist u (𝒜.q X) :=
  @Function.invFun_eq _ _ ⟨X⟩ _ _ (𝒜.range.1 ((thick_liesOn S).twist u (𝒜.liesOn X)))

theorem q_cn_eq_cone (e : T.Eff D) : 𝒜.q (𝒜.cn D X) = T.cone D (𝒜.q X) :=
  @Function.invFun_eq _ _ ⟨X⟩ _ _ (𝒜.range.1 ((thick_liesOn S).cone e (𝒜.liesOn X)))

theorem ext_tw (t : IsExt A B C) (u) : IsExt (𝒜.tw u A) (𝒜.tw u B) (𝒜.tw u C) := 𝒜.ext_iff.1 (by simpa using T.ext_twist u (𝒜.ext_iff.2 t))

theorem isExt_cn (e : T.Eff D) (t : IsExt A B C) : IsExt (𝒜.cn D A) (𝒜.cn D B) (𝒜.cn D C) :=
  𝒜.ext_iff.1 (by simpa only [𝒜.q_cn_eq_cone e] using T.cone_ext e (𝒜.ext_iff.2 t))

theorem isExt_tw_neg_cn (e : T.Eff D) (X) : IsExt (𝒜.tw (-D) X) X (𝒜.cn D X) := 𝒜.ext_iff.1 (by simpa [𝒜.q_cn_eq_cone e] using T.ext_cone e _)

theorem additive {t} (h : T.Additive (T.LiesOn S) t) (e : IsExt A B C) : t (𝒜.q B) = t (𝒜.q A) + t (𝒜.q C) :=
  h (𝒜.ext_iff.2 e) (𝒜.liesOn _) (𝒜.liesOn _) (𝒜.liesOn _)

theorem below_tw (f : T.Flat S u) : σ.below θ X → σ.below θ (𝒜.tw u X) := (𝒜.turn f 𝒜.q_tw θ).1

theorem above_tw (f : T.Flat S u) : σ.above θ X → σ.above θ (𝒜.tw u X) := (𝒜.turn f 𝒜.q_tw θ).2

variable [IsTriangulated 𝒟]

open ZeroObject in
def iso (e : 𝒜.q X = 𝒜.q X') : X ≅ X' :=
  ((𝒜.ext_iff.1 ((T.ext_zero ((T.mass_nonneg _).antisymm' (by simpa [σ.mass_zero (isZero_zero 𝒟)] using 𝒜.mass_le 0))).2 e)).nonempty_iso₁₂
    (isZero_zero 𝒟)).some

theorem proj_tw (f : T.Flat S u) : σ.proj θ (𝒜.tw u X) = σ.proj θ X := by
  have : Nonempty 𝒟 := ⟨X⟩
  have e (X) : σ.proj θ (Function.invFun 𝒜.q (𝒜.q X)) = σ.proj θ X := (σ.proj_additive θ).iso (𝒜.iso (Function.invFun_eq ⟨X, rfl⟩))
  rw [← e, ← e X, q_tw]
  refine f.test_twist (χ := fun M => σ.proj θ (Function.invFun 𝒜.q M)) ⟨fun _ _ _ t => ?_, 𝒜.pos.le, fun m => ?_⟩ (𝒜.liesOn X)
  · simp only [𝒜.range]
    rintro ⟨A, rfl⟩ ⟨B, rfl⟩ ⟨C, rfl⟩
    simpa only [e] using σ.proj_additive θ (𝒜.ext_iff.1 t)
  · obtain ⟨X, rfl⟩ := 𝒜.range.1 m
    grw [e, σ.abs_proj_le, σ.norm_Z_le, 𝒜.le_mass]

theorem rk_tw (f : T.Flat S u) : σ.rk θ (𝒜.tw u X) = σ.rk θ X := by
  have this (a) : σ.proj θ (σ.lo a (𝒜.tw u X)) = σ.proj θ (σ.lo a X) := ((σ.proj_additive θ).iso
    (Slicing.Cuts.loIso ⟨𝒜.ext_tw (σ.isExt a X) u, 𝒜.below_tw f (σ.below_lo ..), 𝒜.above_tw f (σ.above_hi ..)⟩)).trans (𝒜.proj_tw f)
  simp only [σ.rk_eq_sub, this]

variable (σ) in
theorem mass_le_rk (p : σ.above (θ - 3 * π / 2) C) (q : σ.below θ C) :
    σ.mass C ≤ σ.rk θ C + σ.rk (θ - π / 2) C + σ.rk (θ - π) C + σ.rk (θ - π / 2 - π) C := by
  simp only [Stability.rk]
  rw [← integral_add, ← integral_add, ← integral_add, ← mul_one (σ.mass C)]
  any_goals exact σ.integrable (by fun_prop) _
  refine σ.mass_mul_le_integral (σ.integrable (by fun_prop) _) ?_
  filter_upwards [σ.ae_of_above p, σ.ae_of_below q] with t p q
  have k (x y) (e : y = x + π / 2) (p : x ≤ 0) (q : 0 ≤ y) : 1 ≤ arch x + arch y := by
    have a := Stability.arch_nonneg x; have b := Stability.arch_nonneg y
    rw [Stability.arch_of_le (abs_le.2 ⟨by angles, by angles⟩)] at a b
    rw [Stability.arch_of_le (abs_le.2 ⟨by angles, by angles⟩), Stability.arch_of_le (abs_le.2 ⟨by angles, by angles⟩)]
    rw [e, cos_add_pi_div_two] at b ⊢
    nlinarith [sin_sq_add_cos_sq x, mul_nonneg a b]
  have n (x) := Stability.arch_nonneg (t - x)
  have := n θ; have := n (θ - π / 2); have := n (θ - π); have := n (θ - π / 2 - π)
  obtain h | h := le_total (θ - π / 2) t
  · linarith [k (t - θ) (t - (θ - π / 2)) (by ring) (by angles) (by angles)]
  obtain h | h := le_total (θ - π) t
  · linarith [k (t - (θ - π / 2)) (t - (θ - π)) (by ring) (by angles) (by angles)]
  · linarith [k (t - (θ - π)) (t - (θ - π / 2 - π)) (by ring) (by angles) (by angles)]

variable (f : T.Flat S V) (p : 0 ≤ V)
include f p

omit [IsTriangulated 𝒟] in
theorem below_cone₂ (h : σ.below θ X) : σ.below θ (𝒜.cn V X) := (𝒜.isExt_tw_neg_cn ⟨f.div, p⟩ X).below₃ (𝒜.below_tw f.neg h) h

omit [IsTriangulated 𝒟] in
theorem above_cone₂ (h : σ.above θ X) : σ.above (θ - π) (𝒜.cn V X) := (𝒜.isExt_tw_neg_cn ⟨f.div, p⟩ X).above₃ (𝒜.above_tw f.neg h) h.mono

theorem rk_ker (a : σ.above (θ - π / 2) X) (b : σ.below (θ + π / 2) X) : σ.rk (θ - π) (𝒜.cn V X) = σ.rk θ (𝒜.cn V X) := by
  obtain ⟨r, h⟩ := σ.rk_exact (𝒜.isExt_tw_neg_cn ⟨f.div, p⟩ X)
  simp only [𝒜.rk_tw f.neg] at h
  have x := (h (θ - π - π)).2.2.1; have y := (h θ).2.2.1
  rw [σ.rk_of_above a] at x
  rw [σ.rk_of_below b] at y
  linarith [(h θ).1, (h (θ - π - π)).1, (h θ).2.2.2, (h (θ - π)).2.2.2]

theorem slices {Q : 𝒟 → Prop} {g : 𝒟 → ℝ} (pos : 0 ≤ a) (cut : ∀ {X}, Q X → ∀ θ, Q (σ.lo θ X) ∧ Q (σ.hi θ X))
    (sub : ∀ {A B C}, IsExt A B C → g B ≤ g A + g C) (thin : ∀ θ X, σ.Between (θ - π / 2) θ X → Q X → g X ≤ a * σ.mass (𝒜.cn V X))
    (q : Q B) (ab : σ.above (θ - π / 2) B) (le : ∀ φ ≥ θ - π, σ.rk φ (𝒜.cn V B) ≤ σ.rk φ C) : g B ≤ 8 * a * σ.mass C := by
  have e : T.Eff V := ⟨f.div, p⟩
  let G (θ) := σ.mass (σ.hi θ C)
  have rk (φ) : σ.rk φ C ≤ G (φ - π / 2) - G (φ + π / 2) := by
    grw [σ.rk_eq_slice, σ.proj_le, σ.norm_Z_le]
    linarith [σ.mass_cuts (σ.cuts_hi (a := φ - π / 2) (b := φ + π / 2) (by angles) C)]
  let Φ (θ) := G (θ - 3 * π / 2) + 2 * G (θ - π) + G (θ - π / 2)
  suffices g B ≤ 2 * a * Φ θ by
    grw [this]
    simp only [Φ, G]
    grw [σ.mass_hi_le, σ.mass_hi_le, σ.mass_hi_le]
    linarith
  obtain ⟨n, b⟩ : ∃ n : ℕ, σ.below (θ - π / 2 + n * (π / 2)) B := by
    obtain ⟨φ, b⟩ := σ.exists_below B
    obtain ⟨n, l⟩ := Archimedean.arch (φ - θ + π) pi_div_two_pos
    exact ⟨n, b.mono (by rw [nsmul_eq_mul] at l; angles)⟩
  induction n generalizing B θ with
  | zero =>
    have z : IsZero B := Slicing.Between.isZero ⟨ab, b⟩ (by simp)
    have := thin θ B (.zero z) q
    rw [σ.mass_zero (Slicing.Between.isZero ⟨𝒜.above_cone₂ f p ab, 𝒜.below_cone₂ f p (Slicing.Between.zero (a := 0) z).2⟩ le_rfl), mul_zero] at this
    exact this.trans (mul_nonneg (by positivity) (add_nonneg (add_nonneg (σ.mass_nonneg _) (mul_nonneg two_pos.le (σ.mass_nonneg _))) (σ.mass_nonneg _)))
  | succ n ih =>
    have t := 𝒜.isExt_cn e (σ.isExt θ B)
    have s := ab.between_lo θ
    have lo := 𝒜.below_cone₂ f p s.2
    have hi := 𝒜.above_cone₂ f p (σ.above_hi θ B)
    have x := ih (θ := θ + π / 2) (cut q θ).2 ((σ.above_hi θ B).mono) (fun φ l => by
      linarith [σ.rk_le₃ t φ, σ.rk_of_below (θ := φ + π) lo, le φ (by angles)]) ((b.between_hi θ).2.mono (by push_cast; angles))
    have y : σ.mass (𝒜.cn V (σ.lo θ B)) ≤ 2 * (Φ θ - Φ (θ + π / 2)) := by
      have this (φ) (l : θ - π ≤ φ) (l' : φ ≤ θ - π / 2) : σ.rk φ (𝒜.cn V (σ.lo θ B)) ≤ G (φ - π / 2) - G (φ + π / 2) := by
        linarith [σ.rk_le₁ t φ, σ.rk_of_above (θ := φ - π) hi, le φ l, rk φ]
      grw [mass_le_rk σ (𝒜.above_cone₂ f p s.1).mono lo, ← 𝒜.rk_ker f p s.1 s.2.mono, 𝒜.rk_ker (θ := θ - π / 2) f p s.1.mono s.2.mono,
        this (θ - π) le_rfl (by angles), this (θ - π / 2) (by angles) le_rfl]
      exact le_of_eq (by simp only [Φ]; ring_nf)
    grw [sub (σ.isExt θ B), x, thin θ _ s (cut q θ).1, y]
    linarith

theorem mass_cn_le_of_cuts (t : σ.Cuts θ A X B) : σ.mass (𝒜.cn V B) ≤ 8 * σ.mass (𝒜.cn V X) := by
  have e : T.Eff V := ⟨f.div, p⟩
  simpa using 𝒜.slices f p (Q := fun _ => True) (g := fun X => σ.mass (𝒜.cn V X)) (θ := θ + π / 2) (C := 𝒜.cn V X) zero_le_one (by simp)
    (fun t => σ.isNorm.le_add (𝒜.isExt_cn e t)) (by simp) trivial t.3.mono fun φ l => by
      linarith [σ.rk_le₃ (𝒜.isExt_cn e t.1) φ, σ.rk_of_below (θ := φ + π) (𝒜.below_cone₂ f p t.2)]

theorem Splits.exists_le {𝒜 : Angles T S σ} (s : 𝒜.Splits D D') (d : T.Eff D) {t} (add : T.Additive (T.LiesOn S) t) (pos : 0 ≤ a)
    (h : ∀ M, T.LiesOn S M → T.Kills D M ∨ T.Kills D' M → |t M| ≤ a * T.mass (T.cone V M)) :
    ∃ c ≥ 0, ∀ M, T.LiesOn S M → T.Kills (D + D') M → |t M| ≤ c * T.mass (T.cone V M) := by
  have e : T.Eff V := ⟨f.div, p⟩
  obtain ⟨b, _, r⟩ := exists_mass_cone d
  have := 𝒜.pos
  refine ⟨8 * (a * 𝒜.c * (1 + 16 * 𝒜.c ^ 2 * b)) * 𝒜.c, by positivity, fun M m k => ?_⟩
  obtain ⟨X, rfl⟩ := 𝒜.range.1 m
  obtain ⟨θ, ab⟩ := σ.exists_above X
  grw [mul_assoc, ← 𝒜.q_cn_eq_cone e, ← 𝒜.le_mass]
  refine 𝒜.slices f p (Q := fun X => T.Kills (D + D') (𝒜.q X)) (g := fun X => |t (𝒜.q X)|) (θ := θ) (by positivity) s.cuts
    (fun t => 𝒜.additive add t ▸ abs_add_le ..) (fun θ X w k => ?_) k ab.mono fun _ _ => le_rfl
  obtain ⟨φ, I, Q, K, -, C, -, hC, x, -, c, kQ, kI⟩ := s.image w k
  have l : σ.mass (𝒜.cn V Q) ≤ 8 * (𝒜.c * (b * (𝒜.c * σ.mass (𝒜.cn V X)))) := by
    grw [𝒜.mass_cn_le_of_cuts f p c, 𝒜.le_mass (𝒜.cn V C), 𝒜.q_cn_eq_cone e, hC, T.cone_comm e d, r, ← 𝒜.q_cn_eq_cone e, 𝒜.mass_le]
  grw [𝒜.additive add x, abs_add_le, h _ (𝒜.liesOn I) (.inr kI), h _ (𝒜.liesOn Q) (.inl kQ), ← 𝒜.q_cn_eq_cone e, ← 𝒜.q_cn_eq_cone e, 𝒜.mass_le, 𝒜.mass_le,
    σ.isNorm.le₁ (𝒜.isExt_cn e x), l]
  linarith

end Angles

variable (T S) in
def Sheaves.HasAngles : Prop := ∀ D D', T.Eff D → T.Eff D' → ∃ (𝒟 : Type 1) (_ : Category.{1} 𝒟) (_ : Preadditive 𝒟) (_ : HasZeroObject 𝒟)
  (_ : HasShift 𝒟 ℤ) (_ : ∀ n : ℤ, (shiftFunctor 𝒟 n).Additive) (_ : Pretriangulated 𝒟) (_ : IsTriangulated 𝒟) (σ : Stability 𝒟) (𝒜 : Angles T S σ), 𝒜.Splits D D'

theorem Sheaves.HasAngles.keeps (h : T.HasAngles S) (f : T.Flat S V) (p : 0 ≤ V) : T.Keeps S V where
  eff := ⟨f.div, p⟩
  retract := by
    obtain ⟨𝒟, _, _, _, _, _, _, _, σ, 𝒜, -⟩ := h V V ⟨f.div, p⟩ ⟨f.div, p⟩
    have := 𝒜.pos
    refine ⟨𝒜.c * 𝒜.c, by positivity, fun D M e m k => ?_⟩
    obtain ⟨X, rfl⟩ := 𝒜.range.1 m
    grw [𝒜.mass_le, σ.mass_retract (𝒜.retract e k (𝒜.q_cn_eq_cone e)).some, 𝒜.le_mass, 𝒜.q_cn_eq_cone e, mul_assoc]
  add {D D' t} e e' add s s' n := by
    obtain ⟨𝒟, _, _, _, _, _, _, _, σ, 𝒜, k⟩ := h _ _ (eff_smul e n.cast_nonneg) (eff_smul e' n.cast_nonneg)
    obtain ⟨a, x, s⟩ := s n
    obtain ⟨b, y, s'⟩ := s' n
    refine smul_add (n : ℝ) D D' ▸ k.exists_le f p (eff_smul e n.cast_nonneg) add (add_nonneg x y) fun M m k => ?_
    have := T.mass_nonneg (T.cone V M)
    obtain k | k := k
    exacts [(s M m k).trans (by nlinarith), (s' M m k).trans (by nlinarith)]

end FormsAsCovers.Tests

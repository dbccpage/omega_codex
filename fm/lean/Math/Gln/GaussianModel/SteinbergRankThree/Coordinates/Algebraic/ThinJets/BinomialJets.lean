import Gln.GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.PointTests
import Gln.GaussianModel.SteinbergRankThree.Coordinates.SlowVariation.Substitution
import Gln.GaussianModel.SteinbergRankThree.Labels.SlowlyVaryingFunctions
import Gln.GaussianModel.SteinbergRankThree.Lamination.Ordinary.Exponent

noncomputable section

namespace SteinbergRankThree.Coordinates.Theta
open Filter Topology GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Half

variable [Datum] {σ : Scale} {J : Type} {𝕜 : Coef} {z : Hs} {w η : ℝ}

variable (σ) in
def thinJetTests (z : Hs) (η : ℝ) (m : ℕ) (w : ℝ) (A : J → Addr → ℝ) :
    Many.Tests J (fun i : σ => Jet Hs (Lam.expo η i) × Many.Rows σ i) fun i => Jet Hs (Lam.expo η i) × Idx (fun _ => m) w i :=
  fun a => actOn (fun i => jetMul (Lam.expo η i) z) fun y => Many.point y.vec (fun _ => m) w A a

variable (σ) in
def jetTestsAlong (z : Hs) (η : ℝ) (Z : Hs → Hs) (m : ℕ) (w : ℝ) (A : J → Addr → ℝ) :
    Many.Tests J (fun i : σ => Jet Hs (Lam.expo η i) × Many.Rows σ i) fun i => Jet Hs (Lam.expo η i) × Idx (fun _ => m) w i :=
  fun a => actOn (fun i => jetMul (Lam.expo η i) z) fun y => Many.point (Z y).vec (fun _ => m) w A a

variable {Z : Hs → Hs}

theorem isFn_origin : IsFn 𝕜 fun _ : Hs => (0 : Fin 3 → Cl) := isFn_point fun _ => zero_mem _

open Classical in
theorem jetTestsAlong_apply (m) (A : J → Addr → ℝ) (a i r u) : jetTestsAlong σ z η Z m w A a i r u =
    if r.2 ∈ jetsOf m (σ.N i) (A a) then jetMul _ z (fun y => jetsAt (Z y).vec 0 m (matL r.2.1) r.2.2 fun j => u.2 j) r.1 u.1 else 0 := by
  simp only [jetTestsAlong, actOn, Many.point_apply, Matrix.of_apply, jetsAt, add_zero]
  split <;> simp

theorem jetTestsAlong_const (m) (A : J → Addr → ℝ) :
    jetTestsAlong σ z η (fun _ => z) m w A = Many.copies (fun i => Jet Hs (Lam.expo η i)) (Many.point z.vec (fun _ => m) w A) := by
  ext; simp [jetTestsAlong, actOn, Many.copies, Matrix.one_apply]

theorem eventually_exists_cube (p : 0 < w) (m : ℕ) :
    ∀ᶠ i in σ.𝒰, ∃ d : ℕ, m + d ≤ 2 * w * σ.N i ∧ ⌈w * unitDeg (fun _ => m) i⌉₊ ≤ d * ℓ ^ (3 * m) := by
  filter_upwards [(σ.tendsto_cast.const_mul_atTop p).eventually_ge_atTop (m + 1)] with i l
  refine ⟨⌈w * σ.N i⌉₊, by linarith [Nat.ceil_lt_add_one (a := w * σ.N i) (by positivity)], Nat.ceil_le.2 ?_⟩
  push_cast [unitDeg]; grw [← Nat.le_ceil, mul_assoc]

theorem poly_card_thin (η : ℝ) : σ.Poly fun i => Fintype.card (Jet Hs (Lam.expo η i)) := poly_card_jet (h := ⟨Lam.IsCount.expo η⟩)

theorem nonempty_thin (e : 0 < η) : ∀ᶠ i : σ in σ.𝒰, Nonempty (Jet Hs (Lam.expo η i)) := (Lam.scaledExponent_pos e).mono fun _ => nonempty_jet

variable (σ) in
theorem exists_atMost_jetTestsAlong (f : IsFn 𝕜 Z) (ρ : ℕ) : ∃ C > 0, ∀ z ∈ region Hs ρ, ∀ η > 0, ∀ w > 0, ∀ (m) {J} (A : J → Addr → ℝ),
    Many.AtMost (jetTestsAlong σ z η Z m w A) (C * (w + η)) := by
  obtain ⟨C, c, h⟩ := exists_jetsAt_le f isFn_origin ρ
  have L := Real.log_natCast_nonneg ℓ
  refine ⟨2 * (C + (ρ + 1) * Real.log ℓ) + 1, by positivity, fun z ρz η e w p m J A => ?_⟩
  filter_upwards [eventually_exists_cube p m, Lam.eventually_exponent_lt_mul (mul_pos two_pos e) (lt_two_mul_self e)] with i ⟨d, l, k⟩ n a r u
  rw [jetTestsAlong_apply]
  split_ifs with j
  swap; · simpa using Real.exp_nonneg _
  grw [norm_jetMul_le (isFn_jetsAt f isFn_origin _ _ _ _) (fun y s => h y s m d _ _ j.1 _ (mem_cube.2 fun j => (u.2 j).2.trans_le k)) ρz,
    ← Real.rpow_natCast, Real.rpow_def_of_pos (mod_cast ell_pos), ← Real.exp_add, Real.exp_le_exp, Nat.cast_mul, n, l]
  rw [← sub_nonneg]; push_cast; ring_nf; positivity

theorem over_jetTestsAlong (f : IsFn 𝕜 Z) (k : 𝕜.Has z) (e : 0 < η) (p : 0 < w) (m) (A : J → Addr → ℝ) : Many.Over 𝕜 (jetTestsAlong σ z η Z m w A) := by
  obtain ⟨ρ, r⟩ := exists_region z
  obtain ⟨C, -, h⟩ := exists_atMost_jetTestsAlong σ f ρ
  have s := (HasSize.self (poly_card_thin η) (nonempty_thin e)).prod (hasSize_idx (σ := σ) (m := fun _ => m) (.const _) p.le)
  refine ⟨s.poly, s.nonempty (by positivity), ⟨_, h z r η e w p m A⟩, .of_forall fun i a r u => ?_⟩
  rw [jetTestsAlong_apply]; split
  exacts [jetMul_mem (isFn_jetsAt f isFn_origin _ _ _ _) k _ _, zero_mem _]

variable (σ) in
theorem exists_atMost_thinJetTests (ρ : ℕ) : ∃ C > 0, ∀ z ∈ region Hs ρ, ∀ η > 0, ∀ w > 0, ∀ (m) {J} (A : J → Addr → ℝ),
    Many.AtMost (thinJetTests σ z η m w A) (C * (w + η)) := exists_atMost_jetTestsAlong σ (𝕜 := Classical.arbitrary _) (Z := fun y => y) (by fun_prop) ρ

theorem over_thinJetTests (k : 𝕜.Has z) (e : 0 < η) (p : 0 < w) (m) (A : J → Addr → ℝ) : Many.Over 𝕜 (thinJetTests σ z η m w A) :=
  over_jetTestsAlong (Z := fun y => y) (by fun_prop) k e p m A

end SteinbergRankThree.Coordinates.Theta

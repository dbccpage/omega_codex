import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.GeometricSide.Volume
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.ShearAverage

noncomputable section
namespace AutomorphicGLn.Family.GeometricSide₂
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic NumberField MeasureTheory Filter Matrix Module

variable {k : Type} [Field k] [NumberField k] {n r s m : ℕ}

def weight (r : ℕ) (g : G k n) : ℂ := (absDet g ^ (-(r / 2) : ℝ) : ℝ)

theorem continuous_weight (r : ℕ) : Continuous (weight r : G k n → ℂ) :=
  Complex.continuous_ofReal.comp (continuous_absDet.rpow_const fun g => .inl (absDet_pos g).ne')

theorem weight_add (r t : ℕ) (g : G k n) : weight (r + t) g = weight r g * weight t g := by
  rw [weight, weight, weight, ← Complex.ofReal_mul, ← Real.rpow_add (absDet_pos g), Nat.cast_add, add_div, neg_add]

theorem weight_block (t : ℕ) (e : r + s = n) (h : G k r) (x) (g : G k s) : weight t (block e h x g) = weight t h * weight t g := by
  rw [weight, absDet_block, Real.mul_rpow (absDet_pos h).le (absDet_pos g).le, Complex.ofReal_mul]
  rfl

theorem norm_weight_le {X : ℝ} (hX : 0 < X) {g : G k n} (h : (X ^ 2)⁻¹ ≤ absDet g) : ‖weight r g‖ ≤ X ^ r := by
  rw [weight, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (absDet_pos g).le _)]
  refine (Real.rpow_le_rpow_of_nonpos (by positivity) h (neg_nonpos.2 (by positivity))).trans_eq ?_
  rw [Real.rpow_neg_eq_inv_rpow, inv_inv, ← Real.rpow_natCast_mul hX.le, ← Real.rpow_natCast]
  congr 1
  push_cast
  ring

theorem block_block {t u : ℕ} (e : r + s = n) (e' : t + u = s) (e'' : r + t + u = n) (h : G k r) (x) (h' : G k t) (x') :
    ∃ y z, ∀ g, block e h x (block e' h' x' g) = block e'' (block rfl h y h') z g := by
  refine ⟨.of fun i => x (split e' (.inl i)), .of fun i j => Sum.elim (x (split e' (.inr i))) (x' i) ((split rfl).symm j), fun g => ?_⟩
  have cases (i : Fin n) : (∃ a, i = split e (.inl a) ∧ i = split e'' (.inl (split rfl (.inl a)))) ∨
      (∃ a, i = split e (.inr (split e' (.inl a))) ∧ i = split e'' (.inl (split rfl (.inr a)))) ∨
      ∃ a, i = split e (.inr (split e' (.inr a))) ∧ i = split e'' (.inr a) := by
    revert i
    refine (forall_split e).2 ⟨fun a => .inl ⟨a, rfl, ?_⟩, (forall_split e').2
      ⟨fun a => .inr (.inl ⟨a, rfl, ?_⟩), fun a => .inr (.inr ⟨a, rfl, ?_⟩)⟩⟩ <;> ext <;> simp [add_assoc]
  refine Units.ext (Matrix.ext fun i j => ?_)
  rcases cases i with ⟨a, h₁, h₂⟩ | ⟨a, h₁, h₂⟩ | ⟨a, h₁, h₂⟩ <;> rcases cases j with ⟨b, h₃, h₄⟩ | ⟨b, h₃, h₄⟩ | ⟨b, h₃, h₄⟩
  all_goals
    conv_lhs => rw [h₁, h₃]
    conv_rhs => rw [h₂, h₄]
    simp

theorem rationalGL_mem_global_inf_mirabolic {γ : GL (Fin n) ℚ} (h : lastVec ℚ n ᵥ* γ.1 = lastVec ℚ n) : rationalGL₂ k γ ∈ global k n ⊓ MirabolicSubgroup₄ k n := by
  refine ⟨mem_global_iff.2 fun i j => ⟨_, rfl⟩, fun i j hi => ?_⟩
  rw [show lastVec ℚ n = Pi.single i 1 from funext fun l => by rw [Pi.single_apply]; exact if_congr (by omega) rfl rfl] at h
  have : γ i j = _ := (congrFun (single_one_vecMul i γ.1) j).symm.trans (congrFun h j)
  change principal k (algebraMap ℚ k (γ i j)) = _
  by_cases e : i = j <;> simp [this, Pi.single_apply, one_apply, eq_comm (a := j)]

theorem mem_box_quotient {X : ℝ} (hX : 1 ≤ X) (e : r + (m + 1) = n) {h : G k r} {x g} (le : absDet h ≤ X)
    (H : block e h x g ∈ box k n X) : g ∈ box k (m + 1) (X ^ 2) := by
  have sq : X ≤ X ^ 2 := le_self_pow₀ hX two_ne_zero
  refine ⟨fun j => ?_, top_unique ((shortSpan_quotient_eq_top e H.2.1).ge.trans (shortSpan_mono sq g)), ?_⟩
  · have := (H.1 (split e (.inr j))).mono sq
    rw [vec_of_lastVec (i := split e (.inr (.last m))) _ (by simp; omega), block_apply] at this
    rwa [vec_of_lastVec (i := .last m) _ rfl]
  · have := H.2.2
    have pos := (absDet_pos g).le
    grw [absDet_block, le] at this
    rwa [_root_.sq, _root_.mul_inv, inv_mul_le_iff₀ (by linarith)]

structure Setting (p₀ : ℕ) (ψ : AddChar (Adele k) Circle) (K : ℕ) (f : G k n → ℂ) (ℓ : ℕ → ℝ) (M X ε : ℝ) : Prop where
  test : ∃ y, IsTest p₀ ψ y f
  two_le : 2 ≤ M
  le : M ≤ X
  factorial : (n.factorial : ℝ) ^ 2 ≤ X
  nonneg : 0 ≤ ε
  mono : Monotone ℓ
  pos : 0 < ℓ 0
  le_one (i) : M * ℓ i ≤ 1
  ladder (r : ℕ) : 1 ≤ r → r ≤ K → M * ℓ (r - 1) ≤ ℓ r
  bounded : ∃ A, ∀ g, ‖orbitSum (MirabolicSubgroup₄ k n) f g‖ ≤ A
  support (g) : orbitSum (MirabolicSubgroup₄ k n) f g ≠ 0 → g ∈ box k n X
  inside (i g) : lastVec k n ∈ shortSpan (M * ℓ i) g → ‖orbitSum (MirabolicSubgroup₄ k n) f g‖ ≤ ε
  rank (i g) : orbitSum (MirabolicSubgroup₄ k n) f g ≠ 0 → finrank k (shortSpan (M * ℓ i) g) ≤ K
  shear (r m : ℕ) (e : r + (m + 1) = n) : 1 ≤ r → r ≤ K → ∀ h, shortSpan (M * ℓ (r - 1)) h = ⊤ →
    ∀ g ∈ real k (m + 1), g ∈ long k (m + 1) (ℓ r) → ∀ x y,
    ‖orbitSum (MirabolicSubgroup₄ k n) f (shear e y * block e h x g) - orbitSum (MirabolicSubgroup₄ k n) f (block e h x g)‖ ≤ ε
  period (r m : ℕ) (e : r + (m + 1) = n) : 1 ≤ r → r ≤ K → ∀ h, shortSpan (M * ℓ (r - 1)) h = ⊤ →
    ∀ z, ‖flickerIntegral₂ (reduced e f z h)‖ ≤ ε

def Truncated (f : G k n → ℂ) (ℓ : ℕ → ℝ) (M : ℝ) (e : r + (m + 1) = n) (A : ℝ) : Prop :=
  ∀ h, shortSpan (M * ℓ (r - 1)) h = ⊤ → ∀ x,
    ‖∫ g in long k (m + 1) (ℓ r), orbitSum (MirabolicSubgroup₄ k n) f (block e h x g) * weight r g ∂mirabolicQuotMeasure k (m + 1)‖ ≤ A

theorem eventually_splittings {α : Type} {l : Filter α} {P : ∀ r m, r + (m + 1) = n → α → Prop}
    (h : ∀ r m e, ∀ᶠ a in l, P r m e a) : ∀ᶠ a in l, ∀ r m e, P r m e a := by
  have : ∀ᶠ a in l, ∀ (r m : Fin n) e, P r m e a := by simpa only [eventually_all] using fun r m : Fin n => h r m
  exact this.mono fun a H r m e => H ⟨r, by omega⟩ ⟨m, by omega⟩ e

theorem top_mono {ρ ρ' : ℝ} {g : G k n} (h : shortSpan ρ g = ⊤) (le : ρ ≤ ρ') : shortSpan ρ' g = ⊤ :=
  top_unique (h.ge.trans (shortSpan_mono le g))

namespace Setting
variable {p₀ K i : ℕ} {ψ : AddChar (Adele k) Circle} {f : G k n → ℂ} {ℓ : ℕ → ℝ} {M X ε : ℝ} (S : Setting p₀ ψ K f ℓ M X ε)
include S

theorem two_le_X : 2 ≤ X := S.two_le.trans S.le
theorem one_le_X : 1 ≤ X := one_le_two.trans S.two_le_X
theorem X_pos : 0 < X := one_pos.trans_le S.one_le_X
theorem M_pos : 0 < M := two_pos.trans_le S.two_le
theorem ℓ_pos (i) : 0 < ℓ i := S.pos.trans_le (S.mono (Nat.zero_le i))
theorem two_le_pow {a : ℕ} (h : a ≠ 0) : 2 ≤ X ^ a := S.two_le_X.trans (le_self_pow₀ S.one_le_X h)
theorem ℓ_le (i) : ℓ i ≤ M * ℓ i := le_mul_of_one_le_left (S.ℓ_pos i).le (one_le_two.trans S.two_le)

variable [IsImaginaryQuadratic k]

theorem quotient (e : r + (m + 1) = n) {h : G k r} (top : shortSpan (M * ℓ i) h = ⊤) {x g}
    (ne : orbitSum (MirabolicSubgroup₄ k n) f (block e h x g) ≠ 0) : g ∈ box k (m + 1) (X ^ 2) := by
  refine mem_box_quotient S.one_le_X e (le_trans ?_ S.factorial) (S.support _ ne)
  grw [absDet_le zero_le_one le_rfl (top_mono top (S.le_one i)) (Nat.zero_le _)]
  simp only [one_pow, mul_one]
  gcongr
  omega

theorem le_absDet {t u : ℕ} (e : t + u = s) (le : s ≤ n) {h : G k t} {x g} (H : block e h x g ∈ box k s (X ^ 2)) :
    ((X ^ (2 * n + 2)) ^ 2)⁻¹ ≤ absDet h := by
  have := S.X_pos
  have := (absDet_pos h).le
  have up : absDet g ≤ X ^ 2 * ((X ^ 2) ^ n) ^ 2 := by
    grw [absDet_le (sq_nonneg X) le_rfl (shortSpan_quotient_eq_top e H.2.1) (Nat.zero_le _)]
    rw [pow_zero, one_mul, mul_pow, Nat.sub_zero]
    gcongr ?_ * ?_ ^ 2
    · refine le_trans ?_ (S.factorial.trans (le_self_pow₀ S.one_le_X two_ne_zero))
      gcongr
      omega
    · exact pow_le_pow_right₀ (one_le_pow₀ S.one_le_X) (by omega)
  have low := H.2.2
  grw [absDet_block, up] at low
  refine le_trans (le_of_eq ?_) ((div_le_iff₀ (by positivity)).2 low)
  field_simp
  ring

theorem integrable_box (A : ℝ) : Integrable ((box k (m + 1) (X ^ 2)).indicator fun _ => A) (mirabolicQuotMeasure k (m + 1)) := by
  obtain ⟨C, hC⟩ := exists_volume_box k (m + 1) (by omega)
  exact (integrable_indicator_iff (measurableSet_box _)).2
    (integrableOn_const (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hC _ (S.two_le_pow two_ne_zero))))

omit [IsImaginaryQuadratic k] in
theorem le_indicator {g : G k s} {w : ℂ} {A : ℝ} (mem : w ≠ 0 → g ∈ box k s (X ^ 2)) (le : ‖w‖ ≤ A) :
    ‖w * weight r g‖ ≤ (box k s (X ^ 2)).indicator (fun _ => A * X ^ r) g := by
  by_cases h : g ∈ box k s (X ^ 2)
  · rw [Set.indicator_of_mem h]
    exact norm_mul_le_of_le le (norm_weight_le S.X_pos h.2.2)
  · simp [h, not_not.1 (mt mem h)]

theorem continuous : Continuous (orbitSum (MirabolicSubgroup₄ k n) f) :=
  S.test.elim fun _ hf => continuous_orbitSum _ hf.compactMod hf.compactWhittaker.continuous

theorem integrable (e : r + (m + 1) = n) {h : G k r} (top : shortSpan (M * ℓ i) h = ⊤) (x) :
    Integrable (fun g => orbitSum (MirabolicSubgroup₄ k n) f (block e h x g) * weight r g) (mirabolicQuotMeasure k (m + 1)) := by
  obtain ⟨A, hA⟩ := S.bounded
  exact (S.integrable_box _).mono' ((S.continuous.comp (by fun_prop)).mul (continuous_weight r)).aestronglyMeasurable
    (.of_forall fun g => S.le_indicator (S.quotient e top) (hA _))

end Setting
end AutomorphicGLn.Family.GeometricSide₂

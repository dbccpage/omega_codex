import Gln.GaussianModel.TensorProducts.Crossing.VonMangoldt
import Gln.GaussianModel.TensorProducts.Cycles.Lattices
import Gln.GaussianModel.TensorProducts.Cycles.Rules
import Gln.GaussianModel.TensorProducts.CutsAndConvexity.Rules

noncomputable section
namespace GaussianTensorProducts.Cross
open Grand Grand.Limit Finset Theory _root_.GaussianTensorProducts.Cycle

theorem duration_le {n τ} {c : Chain n} {h : GL (Fin n) 𝔸} (o : Obeys c τ) (s : Stays (h⁻¹ • c)) : duration (h⁻¹ • c) ≤ τ (position h) :=
  let ⟨_, l⟩ := (o h s).le; l.trans' (le_add_of_le_of_nonneg (le_add_of_nonneg_right (s.age_nonneg _)) (s.mirror.age_nonneg _))

variable {I P ι : Type} {r : I → ℕ} [Fintype I] [Setting I r P] {R B α : ι → ℝ} {𝒯 : Theory R P} {Z ϑ U W W' x E : ι → P → ℝ} {C X X' T : ι → Loc P} {t : ι → ℂ} {n : ℕ}
  {w : ι → P → ℂ} {S : ι → Set P} {c : ι → P → Chain n} {F : ι → GL (Fin n) 𝔸 → ℂ}

theorem lower_test (h : 𝒯.IsTest U X) (s : 𝒯.Slim ϑ) (l : ∀ i, ∀ p ∈ 𝒯.good i, ϑ i p ≤ U i p) : 𝒯.IsTest ϑ X := by have := h.step; apply h.mono s <;> assumption

theorem lower_null (h : 𝒯.Null fun i => cut (U i) * X i) (s : 𝒯.Slim ϑ) (l : ∀ i, ∀ p ∈ 𝒯.good i, ϑ i p ≤ U i p) (k : ∀ i, Step (X i) := by tame) :
    𝒯.Null fun i => cut (ϑ i) * X i := by apply h.lower s <;> assumption

theorem lives_label (l : 𝒯.Label E w) : 𝒯.Lives (fun i => {p | w i p ≠ 0}) fun i => cut (E i) * lab (w i) := .of_tame l.tame (by simp +contextual)

theorem good_label (l : 𝒯.Label E w) (s : 𝒯.Slim U) (le : ∀ i, ∀ p ∈ 𝒯.good i, U i p ≤ E i p) : 𝒯.GoodComplex fun i p => w i p * U i p :=
  l.good s.1 (.const 1) fun i p m => by simpa [abs_of_nonneg (s.3 i p m)] using le i p m

theorem exchange_label (l : 𝒯.Label E w) (s : 𝒯.Slim U) (le : ∀ i, ∀ p ∈ 𝒯.good i, U i p ≤ E i p) :
    𝒯.Null fun i => cut (E i) * (lab (w i) * dv (U i) - divisorCondition fun p => w i p * U i p) :=
  l.exchange s.1 (.const 1) fun i p m => by simpa [abs_of_nonneg (s.3 i p m)] using le i p m

theorem HasNum.null (h : HasNum 𝒯 Z X W t) (x : 𝒯.IsTest ϑ X') (l : 𝒯.Below W ϑ) (e : 𝒯.Null fun i => cut (ϑ i) * (X i - X' i)) : HasNum 𝒯 Z X' W t :=
  h.imp fun _ => .imp_left (·.null x.slim e l x.step)

namespace Site
variable {σ : Site 𝒯 Z ϑ} {A : ι → Type} [∀ i, Fintype (A i)]

variable (σ) in
def times (h : 𝒯.IsTest ϑ T) : Site 𝒯 Z ϑ :=
  { σ with Y := _, test := h.mul σ.test, lives := (σ.mul h (.of_tame (S := fun _ => .univ) h.tame (by simp))).lives.mono fun _ _ _ => And.left }

theorem Small.times (h : σ.Small W) (x : 𝒯.IsTest ϑ T) : (σ.times x).Small W := ⟨h.1, h.2⟩

theorem Val.of_times {x : 𝒯.IsTest ϑ T} (h : (σ.times x).Val W X t) : σ.Val W (fun i => X i * T i) t :=
  ⟨⟨h.1.1, h.1.2⟩, h.2.mul x, fun g l e => (h.num g l e).congr fun _ => (mul_assoc ..).symm⟩

theorem Val.move (h : σ.Val W X t) (k : σ.Small W') (l : 𝒯.Lives S fun i => cut (ϑ i) * X i) (e : ∀ i, ∀ p ∈ σ.S i, p ∈ S i → W' i p = W i p) : σ.Val W' X t := by
  simpa using h.add_left <| (k.sub h.1).null_on h.2 (.abs (k.sub h.1).1 (σ.vertical (k.sub h.1).1)) (.of_le fun _ _ _ => le_rfl) <|
    (((σ.mul h.2 l).lives.mul (.cut (.abs (k.sub h.1).1 (σ.vertical (k.sub h.1).1)))).null fun i p _ m => abs_pos.1 m.2 (sub_eq_zero.2 (e i p m.1.1 m.1.2))).congr
      fun _ => by simp only [mul]; ring

theorem Val.total {W t} (x : 𝒯.IsTest ϑ X) (b : Bounded R fun i => (Fintype.card (A i) : ℝ)) (h : (σ.comp (Sigma.fst (β := A))).Val W (fun a => X a.1) t) :
    σ.Val (fun i p => ∑ a, W ⟨i, a⟩ p) X fun i => ∑ a, t ⟨i, a⟩ := .sum_left x b (h.comp fun a : Σ i, (univ : Finset (A i)) => ⟨a.1, a.2⟩)

theorem Small.total {X t} (k : σ.Small W) (b : Bounded R fun i => (Fintype.card (A i) : ℝ)) (h : (σ.comp (Sigma.fst (β := A))).Val (fun a => W a.1) X t) :
    σ.Val W (fun i => ∑ a, X ⟨i, a⟩) fun i => ∑ a, t ⟨i, a⟩ := k.sum_right b (h.comp fun a : Σ i, (univ : Finset (A i)) => ⟨a.1, a.2⟩)

theorem Small.kills_label (h : σ.Small W) (x : 𝒯.IsTest ϑ X) (l : 𝒯.Label E w) (u : 𝒯.Slim U) (le : ∀ i, ∀ p ∈ 𝒯.good i, U i p ≤ E i p) (b : Bounded R B)
    (e : ∀ i, ∀ p ∈ σ.S i, w i p ≠ 0 → W i p = Z i p ∧ U i p ≤ B i * Z i p) : σ.Val W (fun i => divisorCondition (fun p => w i p * U i p) * X i) fun _ => 0 := by
  obtain ⟨Q, bQ, k⟩ := l.bounded
  have key {v} (g : 𝒯.Good v) (o : ∀ i p, |v i p| ≤ ‖w i p * U i p‖) : σ.Val W (fun i => dv (v i) * X i) fun _ => 0 := by
    refine ((h.const_mul (bQ.mul b)).of_le g fun i p m => (o i p).trans ?_).kills h x fun i p m z => (e i p m fun e => z (by simpa [e] using o i p)).1
    obtain z | z := (u.3 i p (σ.good m)).eq_or_lt'; · simp only [z, Complex.ofReal_zero, mul_zero, norm_zero, abs_nonneg]
    by_cases ne : w i p = 0; · simp only [ne, zero_mul, norm_zero, abs_nonneg]
    have := k i p (σ.good m) (z.trans_le (le i p (σ.good m)))
    rw [(e i p m ne).1, mul_assoc]
    exact (norm_mul_le_of_le this ((Complex.norm_of_nonneg z.le).trans_le (e i p m ne).2)).trans (le_abs_self _)
  have g := good_label l u le
  exact ((key g.re fun _ _ => Complex.abs_re_le_norm _).add ((key g.im fun _ _ => Complex.abs_im_le_norm _).smul (.const Complex.I))).congr
    (fun i => by rw [dvc_eq_dv_re_add_I_smul_dv_im, add_mul, smul_mul_assoc]) (by simp)

theorem Small.prod_beside {J : Type} {X X' : J → ι → Loc P} (k : σ.Small W) (d : 𝒯.IsTest ϑ T) (a : ∀ j, 𝒯.IsTest ϑ (X j)) (b : ∀ j, 𝒯.IsTest ϑ (X' j))
    (h : ∀ j, σ.Eqv W (fun i => T i * X j i) fun i => T i * X' j i) (s : Finset J) : σ.Eqv W (fun i => T i * ∏ j ∈ s, X j i) fun i => T i * ∏ j ∈ s, X' j i := by
  induction s using cons_induction with
  | empty => exact k.refl (d.mul (.one σ.isCuttingDivisor_theta))
  | cons j s _ ih =>
    exact ((((h j).mul (k.refl (.prod (s := s) σ.isCuttingDivisor_theta fun j _ => a j))).congr (fun _ => by rw [prod_cons, mul_assoc]) fun _ => mul_right_comm ..).trans
      (ih.mul (k.refl (b j)))).congr (fun _ => rfl) fun _ => by rw [prod_cons]; ring

end Site

variable (n) in
def first (w : P → ℂ) (x E : P → ℝ) : Loc P := cut E * lab w * theta (dv x) (dv x - dv E) n

theorem conj_first (w : P → ℂ) (x E) : Loc.conj (first n w x E) = first n (fun p => starRingEnd ℂ (w p)) x E := by
  have h (n) : Loc.conj (theta (dv x) (dv x - dv E) n) = theta (dv x) (dv x - dv E) n := by induction n <;> simp [theta, *]
  simp [first, h]

theorem lives_first (l : 𝒯.Label E w) (g : 𝒯.Good x) (n) : 𝒯.Lives (fun i => {p | w i p ≠ 0}) fun i => first n (w i) (x i) (E i) :=
  (lives_label l).mul_right (tame_theta (.dv g) (.sub (.dv g) (.dv l.slim.1)) n)

theorem test_first (h : 𝒯.IsTest ϑ fun i => test n (w i) (x i) (E i)) (l : 𝒯.Label E w) (g : 𝒯.Good x) : 𝒯.IsTest ϑ fun i => first n (w i) (x i) (E i) :=
  (h.sub (.mul (.divisorCondition h.slim (good_label l l.slim fun _ _ _ => le_rfl)) (test_rest (.dv h.slim g) (.sub (.dv h.slim g) (.dv h.slim l.slim.1)) n))).congr fun _ => add_sub_cancel_right ..

theorem weighs_comp {κ : Type} (h : 𝒯.Weighs c B α x E F) (e : κ → ι) : (𝒯.comp e).Weighs (c <| e ·) (B <| e ·) (α <| e ·) (x <| e ·) (E <| e ·) (F <| e ·) :=
  ⟨⟨h.bounded.comp e, h.isCut.comp e, h.slim.comp e, (h.eq <| e ·)⟩, let ⟨_, b, k⟩ := h.weights.out; ⟨⟨_, b.comp e, (k <| e ·)⟩, h.weights.short⟩, (h.height <| e ·)⟩

theorem exists_lattice (h : 𝒯.Weighs c B α x E F) {i p} (m : p ∈ 𝒯.good i) (z : weight (F i) (c i p) ≠ 0) : ∃ g, F i g ≠ 0 ∧ At (c i p) g ∧ Reaches (B i) (c i p) (position g) ∧
    ∀ τ, Obeys (c i p) τ → 0 < E i p ∧ E i p ≤ τ (position g) := by
  obtain ⟨⟨g, a, z⟩, q, pos⟩ := And.intro (exists_of_weight_ne_zero z) (h.isCut.sharp.pos i p m)
  have r := (h.height i).reaches pos a z
  refine ⟨g, z, a, r, fun τ o => ?_⟩
  rw [(h.eq i p m _ (by linarith [h.weights.short z]) r).2, a.dwell_eq pos]; exact ⟨a.stays.duration_pos, duration_le o a.stays⟩

theorem weight_at (h : 𝒯.Weighs c B α x E F) {i p g} (m : p ∈ 𝒯.good i) (a : At (c i p) g) (l : |position g - α i| ≤ 1 / 3) : weight (F i) (c i p) = F i g := by
  obtain ⟨⟨_, -, k⟩, q, pos⟩ := And.intro h.weights.out (h.isCut.sharp.pos i p m)
  obtain ⟨_, o, -, k⟩ := k i
  rw [weight_eq pos (fun z => by linarith [h.weights.short z]) (a.dwell_pos pos).ne' l, a.valueAt_eq pos k.right k.level ⟨o.1, o.2 p m⟩]

theorem wall (h : 𝒯.Weighs c B α x E F) (o : ∀ i, ∀ p ∈ 𝒯.good i, Obeys (c i p) (tau p)) (u : 𝒯.Slim U) (l : 𝒯.Lives S C)
    (le : ∀ i, ∀ p ∈ 𝒯.good i, p ∈ S i → ∀ g, F i g ≠ 0 → tau p (position g) ≠ 0 → U i p ≤ tau p (position g)) :
    𝒯.Null fun i => C i * cut (fun p => max (U i p - E i p) 0) * first n (fun p => weight (F i) (c i p)) (x i) (E i) := by
  refine (h.null_wall ((Slim.posPart (u.1.sub h.slim.1) (u.2.sub h.slim.2)).min h.slim) (l.mul (lives_label h.label)) fun i p m s z => ⟨min_le_right .., ?_⟩).congr fun i => ?_
  · obtain ⟨g, a, -, r, k⟩ := exists_lattice h m s.2
    replace k := k _ (o i p m)
    have := le i p m s.1 g a (k.1.trans_le k.2).ne'
    exact ⟨_, _, by linarith [h.weights.short a], r, o i p m, by clear * - this z; grind⟩
  rw [cut_min, first]; conv_rhs => rw [← cut_mul_self (E i)]
  ring

end GaussianTensorProducts.Cross

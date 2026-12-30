import Gln.GaussianModel.TensorProducts.LocalCalculus.Presentations
import Gln.GaussianModel.TensorProducts.LocalCalculus.NormalForms

noncomputable section
namespace GaussianTensorProducts.Calculus
open Grand.Limit Finset Theory NNReal

variable {I P : Type} {n : I → ℕ} [Fintype I] [Setting I n P] {ι κ : Type} {R : ι → ℝ}

variable (P) in
abbrev Fun : Type := (Bool → P → ℝ≥0) → Cls P

inductive Product (𝒯 : Theory R P) : (ι → P → ℝ → ℝ → ℝ) → (ι → Fun P) → Prop
  | formula {φ} : 𝒯.Formula φ → Product 𝒯 (fun i p s s' => |φ i p s s'|) fun i x => cl fun p => φ i p (x true p) (x false p)
  | mul {μ ν F G} : Product 𝒯 μ F → Product 𝒯 ν G → Product 𝒯 (fun i p s s' => min (μ i p s s') (ν i p s s')) fun i x => F i x * G i x
  | pos {μ F u} : Product 𝒯 μ F → 𝒯.Actual u → (∀ i p, 0 ≤ u i p) → Product 𝒯 (fun i p s s' => min (μ i p s s') (u i p)) fun i x => F i x * cl (u i)
  | fixed {μ F u} : Product 𝒯 μ F → 𝒯.Actual u → Product 𝒯 μ fun i x => F i x * cl (u i)
  | smul {μ F} {c : ι → ℂ} : Product 𝒯 μ F → Bounded R c → Product 𝒯 μ fun i x => c i • F i x

def Small (𝒯 : Theory R P) (ϑ m : ι → P → ℝ) (S : ι → Set P) (μ : ι → P → ℝ → ℝ → ℝ) : Prop :=
  ∃ a, 𝒯.Below a m ∧ ∀ i, ∀ p ∈ 𝒯.good i, p ∉ S i → ∀ s ∈ Set.Icc 0 (ϑ i p), ∀ s' ∈ Set.Icc 0 (ϑ i p), μ i p s s' ≤ a i p

def Cores (𝒯 : Theory R P) (ϑ m : ι → P → ℝ) (S : ι → Set P) : Pred ι (Fun P) := fun _ e F =>
  ∃ μ, Product (𝒯.comp e) μ F ∧ Small (𝒯.comp e) (fun k => ϑ (e k)) (fun k => m (e k)) (fun k => S (e k)) μ

def Core (𝒯 : Theory R P) (ϑ m : ι → P → ℝ) (S : ι → Set P) (F : ι → Fun P) : Prop := Hull R (Cores 𝒯 ϑ m S) (fun i => i) F

def Certified (𝒯 : Theory R P) (ϑ : ι → P → ℝ) (S : ι → Set P) (F : ι → Fun P) : Prop :=
  𝒯.Cert S ϑ fun i W W' => F i fun b p => (bif b then W p else W' p).toNNReal

variable {𝒯 : Theory R P} {ϑ m m' u v : ι → P → ℝ} {S T : ι → Set P} {F G : ι → Fun P} {μ ν φ : ι → P → ℝ → ℝ → ℝ} {c : ι → ℂ}

theorem formula_comp (h : 𝒯.Formula φ) (e : κ → ι) : (𝒯.comp e).Formula fun k => φ (e k) := by
  induction h generalizing κ with
  | left => exact .left
  | right => exact .right
  | min_left a v z => exact .min_left (a.comp e) (v.comp e) fun _ => z _
  | min_right a v z => exact .min_right (a.comp e) (v.comp e) fun _ => z _
  | add _ _ a b => exact (a e).add (b e)
  | const_mul _ b a => exact (a e).const_mul (b.comp e)
  | @sum_finset _ _ _ _ s f b _ a => exact .sum_finset (φ := fun k => f (e k)) (b.comp e) (a fun x : Σ k, s (e k) => ⟨e x.1, x.2⟩)

theorem IsBoundedMinCombination.formula {f} (h : IsBoundedMinCombination 𝒯 f) (σ : Bool) (b : Bounded R c) : 𝒯.Formula fun i p s s' => (c i * f i p (bif σ then s else s')).re := by
  induction h with
  | id => cases σ; simpa using Formula.right.const_mul (b.mono fun _ => Complex.abs_re_le_norm _); simpa using Formula.left.const_mul (b.mono fun _ => Complex.abs_re_le_norm _)
  | min a v z =>
    cases σ
    · simpa using (Formula.min_right a v z).const_mul (b.mono fun _ => Complex.abs_re_le_norm _)
    simpa using (Formula.min_left a v z).const_mul (b.mono fun _ => Complex.abs_re_le_norm _)
  | add _ _ x y => simpa only [Pi.add_apply, mul_add, Complex.add_re] using (x b).add (y b)
  | smul _ a x => simpa only [Pi.smul_apply, smul_eq_mul, mul_assoc] using x (b.mul a)
  | sum f a _ x => simp only [Finset.sum_apply, mul_sum, Complex.re_sum]; exact .sum_finset a (x (b.comp _))

namespace Product

theorem comp (h : Product 𝒯 μ F) (e : κ → ι) : Product (𝒯.comp e) (fun k => μ (e k)) fun k => F (e k) := by
  induction h with
  | formula a => exact .formula (formula_comp a e)
  | mul _ _ a b => exact a.mul b
  | pos _ g z a => exact a.pos (g.comp e) fun _ => z _
  | fixed _ g a => exact a.fixed (g.comp e)
  | smul _ b a => exact a.smul (b.comp e)

theorem expand (h : Product 𝒯 μ F) (S ϑ) : ∃ (k l : ℕ) (φ : Fin (k + 1) → _) (u : Fin l → _) (y : ι → Cls P), (∀ j, 𝒯.Formula (φ j)) ∧
    (∀ j, 𝒯.Actual (u j) ∧ ∀ i p, 0 ≤ u j i p) ∧ (∀ G, 𝒯.Cert S ϑ G → 𝒯.Cert S ϑ fun i W W' => G i W W' * y i) ∧
    (∀ i p s s' a, μ i p s s' ≤ a → (∃ j, |φ j i p s s'| ≤ a) ∨ ∃ j, u j i p ≤ a) ∧
    ∀ i x, F i x = (∏ j, cl fun p => φ j i p (x true p) (x false p)) * (∏ j, cl (u j i)) * y i := by
  induction h with
  | @formula φ a => exact ⟨0, 0, fun _ => φ, 0, 1, fun _ => a, by simp⟩
  | mul _ _ a b =>
    obtain ⟨⟨k, l, φ, u, y, a, b, c, d, e⟩, k', l', φ', u', y', a', b', c', d', e'⟩ := And.intro a b
    refine ⟨k + 1 + k', _, Fin.append (m := k + 1) (n := k' + 1) φ φ', Fin.append u u', y * y', Fin.addCases (m := k + 1) (n := k' + 1) (by simpa) (by simpa), Fin.addCases (by simpa) (by simpa),
      fun G g => by simpa [mul_assoc] using c' _ (c _ g), fun i p s s' a h => ?_, fun i x => ?_⟩
    · obtain h | h := min_le_iff.1 h
      · exact (d _ _ _ _ _ h).imp (fun ⟨j, h⟩ => ⟨j.castAdd (k' + 1), by simpa⟩) fun ⟨j, h⟩ => ⟨j.castAdd l', by simpa⟩
      exact (d' _ _ _ _ _ h).imp (fun ⟨j, h⟩ => ⟨j.natAdd (k + 1), by simpa⟩) fun ⟨j, h⟩ => ⟨j.natAdd l, by simpa⟩
    erw [Fin.prod_univ_add (a := k + 1) (b := k' + 1), Fin.prod_univ_add (a := l)]
    simp only [e, e', Fin.append_left, Fin.append_right, Pi.mul_apply]; ring
  | @pos _ _ v _ g z a =>
    obtain ⟨k, l, φ, u, y, a, b, c, d, e⟩ := a
    refine ⟨k, l + 1, φ, Fin.cons v u, y, a, Fin.cases ⟨g, z⟩ b, c, fun i p s s' a h => ?_, fun i x => ?_⟩
    · exact (min_le_iff.1 h).elim (fun h => (d _ _ _ _ _ h).imp_right fun ⟨j, h⟩ => ⟨j.succ, h⟩) fun h => .inr ⟨0, h⟩
    simp only [e, Fin.prod_univ_succ (n := l), Fin.cons_zero, Fin.cons_succ]; ring
  | @fixed _ _ v _ g a =>
    obtain ⟨k, l, φ, u, y, a, b, c, d, e⟩ := a
    exact ⟨k, l, φ, u, fun i => y i * cl (v i), a, b, fun G h => by simpa only [mul_assoc] using (c G h).mul g, d, by simp [e, mul_assoc]⟩
  | @smul _ _ z _ g a =>
    obtain ⟨k, l, φ, u, y, a, b, c, d, e⟩ := a
    exact ⟨k, l, φ, u, fun i => z i • y i, a, b, fun G h => by simpa using (c G h).smul g, d, by simp [e]⟩

end Product

theorem Small.inf (a : Small 𝒯 ϑ m S μ) (b : Small 𝒯 ϑ m T ν) : Small 𝒯 ϑ m (fun i => S i ∩ T i) fun i p s s' => min (μ i p s s') (ν i p s s') :=
  let ⟨_, a, x⟩ := a; let ⟨_, b, y⟩ := b
  ⟨_, a.max b, fun i p g h s k s' k' => (not_and_or.1 h).elim (fun h => min_le_of_left_le (le_max_of_le_left (x i p g h s k s' k')))
    fun h => min_le_of_right_le (le_max_of_le_right (y i p g h s k s' k'))⟩

theorem Small.comp (e : κ → ι) : Small 𝒯 ϑ m S μ → Small (𝒯.comp e) (fun k => ϑ (e k)) (fun k => m (e k)) (fun k => S (e k)) fun k => μ (e k)
  | ⟨_, a, x⟩ => ⟨_, a.comp e, fun _ => x _⟩

theorem stable_cores : Stable (Cores 𝒯 ϑ m S) := fun _ _ _ _ g ⟨_, a, b⟩ => ⟨_, a.comp g, b.comp g⟩

namespace Certified
theorem closed : Closed R fun _ e => Certified (𝒯.comp e) (fun k => ϑ (e k)) fun k => S (e k) :=
  ⟨Cert.add, fun _ b a => by simp only [Certified, Finset.sum_apply]; exact .sum_finset b a⟩
theorem add (a : Certified 𝒯 ϑ S F) (b : Certified 𝒯 ϑ S G) : Certified 𝒯 ϑ S fun i x => F i x + G i x := Cert.add a b
theorem congr (a : Certified 𝒯 ϑ S F) (e : ∀ i x, F i x = G i x) : Certified 𝒯 ϑ S G := funext₂ e ▸ a
theorem cert {G : ι → (P → ℝ) → (P → ℝ) → Cls P} (a : Certified 𝒯 ϑ S fun i x => G i (x true ·) (x false ·)) : 𝒯.Cert S ϑ G :=
  Cert.congr a fun _ _ _ a b => by simp [show ∀ p, (0 : ℝ) ≤ _ from a, show ∀ p, (0 : ℝ) ≤ _ from b]
end Certified

namespace Core

theorem congr (a : Core 𝒯 ϑ m S F) (e : ∀ i x, F i x = G i x) : Core 𝒯 ϑ m S G := funext₂ e ▸ a
theorem add (a : Core 𝒯 ϑ m S F) (b : Core 𝒯 ϑ m S G) : Core 𝒯 ϑ m S fun i x => F i x + G i x := Hull.closed.add a b

theorem map (a : Core 𝒯 ϑ m S F) (f : ι → Cls P →+ Cls P) (l : ∀ ⦃κ⦄ (e : κ → ι) F, Cores 𝒯 ϑ m S e F → Cores 𝒯 ϑ m T e fun k x => f (e k) (F k x)) :
    Core 𝒯 ϑ m T fun i x => f i (F i x) := a _ (Hull.closed.comap fun i => (f i).compLeft _) fun _ _ _ h => Hull.base (l _ _ h)

theorem smul (a : Core 𝒯 ϑ m S F) (b : Bounded R c) : Core 𝒯 ϑ m S fun i x => c i • F i x :=
  a.map (fun i => DistribSMul.toAddMonoidHom _ (c i)) fun _ e _ ⟨_, a, s⟩ => ⟨_, a.smul (b.comp e), s⟩

theorem sub (a : Core 𝒯 ϑ m S F) (b : Core 𝒯 ϑ m S G) : Core 𝒯 ϑ m S fun i x => F i x - G i x :=
  (a.add (b.smul (.const (-1)))).congr fun _ _ => by module

theorem mono (a : Core 𝒯 ϑ m S F) (l : ∀ i, ∀ p ∈ 𝒯.good i, p ∈ S i → p ∈ T i) : Core 𝒯 ϑ m T F :=
  Hull.imp a fun _ _ _ ⟨_, a, _, b, x⟩ => ⟨_, a, _, b, fun i p g h => x i p g (mt (l _ p g) h)⟩

theorem below (a : Core 𝒯 ϑ m S F) (l : 𝒯.Below m m') : Core 𝒯 ϑ m' S F := Hull.imp a fun _ e _ ⟨_, a, _, b, x⟩ => ⟨_, a, _, b.trans (l.comp e), x⟩

theorem mul (a : Core 𝒯 ϑ m S F) (b : Core 𝒯 ϑ m T G) : Core 𝒯 ϑ m (fun i => S i ∩ T i) fun i x => F i x * G i x :=
  Hull.mul a b .mul stable_cores stable_cores fun _ _ _ _ ⟨_, a, x⟩ ⟨_, b, y⟩ => ⟨_, a.mul b, x.inf y⟩

theorem fixed (a : Core 𝒯 ϑ m S F) (b : 𝒯.Actual u) : Core 𝒯 ϑ m S fun i x => F i x * cl (u i) :=
  a.map (fun i => .mulRight (cl (u i))) fun _ e _ ⟨_, a, s⟩ => ⟨_, a.fixed (b.comp e), s⟩

theorem pos (a : Core 𝒯 ϑ m S F) (b : 𝒯.Actual v) (e : 𝒯.Near u v) (z : ∀ i, ∀ p ∈ 𝒯.good i, 0 ≤ u i p) :
    Core 𝒯 ϑ m (fun i => S i ∩ {p | |m i p| < u i p}) fun i x => F i x * cl (v i) := by
  have key {w} (b : 𝒯.Actual w) (o : ∀ i p, 0 ≤ w i p) (l : ∀ i p, w i p ≤ |v i p|) : Core 𝒯 ϑ m (fun i => S i ∩ {p | |m i p| < u i p}) fun i x => F i x * cl (w i) :=
    have : Small 𝒯 ϑ m (fun i => {p | |m i p| < u i p}) fun i p _ _ => w i p :=
      ⟨_, Below.refl.abs.add (.below_of_isNegligibleAtGoodPlaces (IsNegligibleAtGoodPlaces.abs e)), fun i p g (h : ¬|m i p| < u i p) _ _ _ _ => (l i p).trans (by have := z i p g; grind)⟩
    a.map (fun i => .mulRight (cl (w i))) fun _ e _ ⟨_, a, s⟩ => ⟨_, a.pos (b.comp e) fun _ => o _, s.inf (this.comp e)⟩
  have μ := b.min .zero (.below_of_isNegligibleAtGoodPlaces (IsNegligibleAtGoodPlaces.of_le e fun i p g => by have := z i p g; grind))
  exact ((key (b.sub μ) (by simp) (by grind)).sub (key μ.neg (by simp) (by grind))).congr fun _ _ => by simp only [cl_sub, cl_neg]; ring

theorem idle (a : Core 𝒯 ϑ m S F) (b : 𝒯.Actual v) (e : 𝒯.IsNegligibleAtGoodPlaces v) : Core 𝒯 ϑ m T fun i x => F i x * cl (v i) :=
  (a.pos b (IsNegligibleAtGoodPlaces.zero.sub e) fun _ _ _ => le_rfl).mono fun i p _ h => ((abs_nonneg (m i p)).not_gt h.2).elim

theorem core_of_isBoundedMinCombination {f} {a : ι → P → ℝ} (h : IsBoundedMinCombination 𝒯 f) (b : 𝒯.Below a m) (l : ∀ i, ∀ p ∈ 𝒯.good i, p ∉ S i → ∀ s ∈ Set.Icc 0 (ϑ i p), ‖f i p s‖ ≤ a i p) (σ) :
    Core 𝒯 ϑ m S fun i x => complexFunctionClass fun p => f i p (x σ p) := by
  have key (c : ℂ) (e : ‖c‖ = 1) : Core 𝒯 ϑ m S _ := Hull.base ⟨_, .formula (h.formula σ (.const c)), a, b, fun i p g k s x s' y =>
    (Complex.abs_re_le_norm _).trans (by rw [norm_mul, e, one_mul]; exact l i p g k _ (by cases σ <;> assumption))⟩
  exact ((key 1 (by simp)).add ((key (-.I) (by simp)).smul (.const .I))).congr fun _ _ => by cases σ <;> simp [complexClass_apply]

theorem kills {e} (a : Core 𝒯 ϑ m S F) (k : 𝒯.Kills m e) : Certified 𝒯 ϑ S fun i x => F i x * e i := by
  refine a _ (Certified.closed.comap fun i => .mulRight fun _ => e i) ?_
  rintro κ g F ⟨μ, h, a, ⟨Q, δ, q, d, le⟩, small⟩
  obtain ⟨_, _, φ, u, y, a, b, c, min, eq⟩ := h.expand (fun k => S (g k)) fun k => ϑ (g k)
  refine (c _ (.term (A := fun k => m (g k)) (e := fun k => e (g k)) a (b · |>.1) (b · |>.2) ?_ q d
    fun i p m h s x s' y => min _ _ _ _ _ ((small i p m h s x s' y).trans (le_of_abs_le (le i p m))))).congr fun i W W' a b => ?_
  · obtain ⟨rfl, rfl⟩ | ⟨_, f, rfl⟩ := k; exacts [.inl ⟨rfl, rfl⟩, .inr ⟨_, f.comp g, rfl⟩]
  simp [eq, show ∀ p, (0 : ℝ) ≤ _ from a, show ∀ p, (0 : ℝ) ≤ _ from b, mul_right_comm _ (y i)]

theorem certified (a : Core 𝒯 ϑ m S F) (k : 𝒯.IsNegligibleAtGoodPlaces m) : Certified 𝒯 ϑ S F := ((a.below (.below_of_isNegligibleAtGoodPlaces k)).kills (.inl ⟨rfl, rfl⟩)).congr (by simp)

theorem forget (a : Core 𝒯 ϑ m S F) : Core 𝒯 ϑ m' (fun _ => .univ) F := Hull.imp a fun _ _ _ ⟨_, a, _⟩ => ⟨_, a, _, .zero, by simp⟩

end Core
end GaussianTensorProducts.Calculus

import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.ThetaKoszul.Defs

noncomputable section
namespace SteinbergRankThree.Lam
open GaussianFoundations Maass RankTwoForms Half Bundles Filter MeasureTheory MulOpposite IsUltrametricDist
open scoped NNReal

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P Q : Type} [Leaf P] [Leaf Q] {𝕜 𝕜' : Coef} {F G : σ → P → Cl}

theorem IsNull.sub_add {f g : σ → P → Cl} (a : IsNull fun i z => F i z - f i z) (b : IsNull fun i z => G i z - g i z) :
    IsNull fun i z => F i z + G i z - (f i z + g i z) := by simpa only [add_sub_add_comm] using a.add b

theorem IsNull.sub_mul {f g : σ → P → Cl} (a : IsNull fun i z => F i z - f i z) (b : IsNull fun i z => G i z - g i z) (h : IsMult f) (k : IsMult g) :
    IsNull fun i z => F i z * G i z - f i z * g i z := by
  have : IsNull fun i z => (F i z - f i z) * (G i z - g i z) := fun R t => by
    filter_upwards [a R t, b R 0] with i a b z m
    simpa using mul_le_mul' (a z m) (b z m)
  convert (this.add (a.mul_right k)).add (b.mul_left h) using 3; ring

theorem IsMult.near (h : IsMult F) : IsNearMult F := ⟨F, h, by simpa using .zero⟩

namespace IsNearMult

theorem add : IsNearMult F → IsNearMult G → IsNearMult fun i z => F i z + G i z := fun ⟨_, h, a⟩ ⟨_, k, b⟩ => ⟨_, h.add k, a.sub_add b⟩
theorem mul : IsNearMult F → IsNearMult G → IsNearMult fun i z => F i z * G i z := fun ⟨_, h, a⟩ ⟨_, k, b⟩ => ⟨_, h.mul k, a.sub_mul b h k⟩
theorem comp (h : IsNearMult F) {φ : Q → P} (k : IsFn 𝕜 φ) : IsNearMult fun i z => F i (φ z) := let ⟨_, h, a⟩ := h; ⟨_, h.comp k, a.comp k⟩

end IsNearMult

namespace Jets
variable {J : Jets K P}

theorem times_eq {f} (h : IsMult f) (e : IsNull fun i z => F i z - f i z) : J.times F = J.mul f := by
  have n : IsNearMult F := ⟨f, h, e⟩
  rw [times, dite_eq_left n]
  exact mul_eq_of_null n.choose_spec.1 h (by simpa [Pi.sub_def] using e.sub n.choose_spec.2)

theorem times_of_isMult (h : IsMult F) : J.times F = J.mul F := times_eq h (by simpa using .zero)

theorem times_add : IsNearMult F → IsNearMult G → J.times (fun i z => F i z + G i z) = J.times F + J.times G := fun ⟨_, h, a⟩ ⟨_, k, b⟩ => by
  rw [times_eq (h.add k) (a.sub_add b), times_eq h a, times_eq k b]; exact mul_add' h k

theorem times_mul : IsNearMult F → IsNearMult G → J.times (fun i z => F i z * G i z) = J.times F * J.times G := fun ⟨_, h, a⟩ ⟨_, k, b⟩ => by
  rw [times_eq (h.mul k) (a.sub_mul b h k), times_eq h a, times_eq k b]; exact mul_mul h k

theorem commute_times {Φ : J.End} (h : ∀ θ, IsMult θ → Commute Φ (J.mul θ)) (F) : Commute Φ (J.times F) := by
  rw [times]; split_ifs with n
  exacts [h _ n.choose_spec.1, .zero_right _]

theorem continuous_times (F) : Continuous (J.times F) := by
  rw [times]; split_ifs with n
  exacts [continuous_mul n.choose_spec.1, continuous_const]

end Jets

omit [Datum] in
theorem eventually_sqrtN_sq : ∀ᶠ i : σ in σ.𝒰, sqrtN i ^ 2 = expo 1 i := eventually_isSquare_exponent_one.mono fun i ⟨r, e⟩ => by rw [sqrtN, e, Nat.sqrt_eq, sq]

omit [Datum] in
theorem eventually_dvd_sqrtN {m : ℕ} (h : m ≠ 0) : ∀ᶠ i : σ in σ.𝒰, m ∣ sqrtN i := by
  filter_upwards [eventually_sqrtN_sq, eventually_dvd_exponent 1 (pow_ne_zero 2 h)] with i e d
  rwa [← e, Nat.pow_dvd_pow_iff two_ne_zero] at d

omit [Datum] in
theorem eventually_sqrtN_pos : ∀ᶠ i : σ in σ.𝒰, 0 < sqrtN i := (scaledExponent_pos one_pos).mono fun _ => Nat.sqrt_pos.2

instance : IsTorus Clˣ where
  isFn_pow n := isFn_units.2 ⟨by simpa using Torus.isFn_val.pow n, by simpa using Torus.isFn_inv.pow n⟩
  pow_mem n h := by rw [Torus.mem_region] at h ⊢; grw [Torus.val_pow, abs_mul, h]; simp
  finite := (Set.finite_range _).union ((Set.finite_singleton _).image _)

instance {B : Type} [Fintype B] : IsTorus (B → Clˣ) where
  isFn_pow n := isFn_pi (f := fun (y : B → Clˣ) b => y b ^ n) fun b => (IsTorus.isFn_pow n).comp (isFn_apply b)
  pow_mem n h := mem_region_pi.2 fun b => IsTorus.pow_mem n (mem_region_pi.1 h b)
  finite := (Set.finite_range _).union ((Set.finite_iUnion fun _ => (Set.finite_singleton _).image _).image _)

end SteinbergRankThree.Lam

namespace SteinbergRankThree.Bundles
open GaussianFoundations Maass RankTwoForms Half Lam Filter MeasureTheory MulOpposite IsUltrametricDist
open scoped NNReal

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P Q : Type} [Leaf P] [Leaf Q] {𝕜 𝕜' : Coef} {f g : Q → Cl}

theorem nnnorm_le_of_near {a b : Cl} {B} (h : ‖a - b‖₊ ≤ B) : ‖a‖₊ ≤ B ↔ ‖b‖₊ ≤ B :=
  ⟨fun k => by simpa using nnnorm_sub_le_of_le k h, fun k => by simpa using nnnorm_add_le_of_le h k⟩

theorem _root_.SteinbergRankThree.Half.IsFn.isEntire (h : IsFn 𝕜 f) : IsEntire 𝕜 f := fun _ _ _ => ⟨f, h, by simp⟩

namespace IsEntire

theorem mono (h : IsEntire 𝕜 f) (l : 𝕜 ≤ 𝕜') : IsEntire 𝕜' f := fun R ε p => (h R ε p).imp fun _ h => ⟨h.1.mono l, h.2⟩

theorem exists_le (h : IsEntire 𝕜 f) (R) : ∃ n : ℕ, ∀ z ∈ region Q R, ‖f z‖₊ ≤ ℓ ^ n := by
  obtain ⟨g, k, e⟩ := h R 1 one_pos
  obtain ⟨n, l⟩ := k.exists_bound
  exact ⟨_, fun z m => (nnnorm_le_of_near ((e z m).trans (one_le_pow₀ one_lt_ell.le))).2 (l R z m)⟩

theorem add (a : IsEntire 𝕜 f) (b : IsEntire 𝕜 g) : IsEntire 𝕜 (f + g) := fun R ε p =>
  let ⟨_, h, a⟩ := a R ε p
  let ⟨_, k, b⟩ := b R ε p
  ⟨_, h.add k, fun z m => by rw [Pi.add_apply, add_sub_add_comm]; exact nnnorm_add_le_of_le (a z m) (b z m)⟩

theorem mul (a : IsEntire 𝕜 f) (b : IsEntire 𝕜 g) : IsEntire 𝕜 (f * g) := fun R ε p => by
  have o (n : ℕ) := pow_pos ell_pos n
  obtain ⟨n, l⟩ := b.exists_le R
  obtain ⟨f', h, a⟩ := a R _ (div_pos p (o n))
  obtain ⟨n', l'⟩ := h.isEntire.exists_le R
  obtain ⟨g', k, b⟩ := b R _ (div_pos p (o n'))
  refine ⟨_, h.mul k, fun z m => ?_⟩
  rw [show (f * g) z - f' z * g' z = (f z - f' z) * g z + (g z - g' z) * f' z by rw [Pi.mul_apply]; ring]
  apply nnnorm_add_le_of_le
  · grw [nnnorm_mul, a z m, l z m, div_mul_cancel₀ _ (o n).ne']
  · grw [nnnorm_mul, b z m, l' z m, div_mul_cancel₀ _ (o n').ne']

theorem comp (a : IsEntire 𝕜 f) {φ : P → Q} (h : IsFn 𝕜 φ) : IsEntire 𝕜 fun z => f (φ z) := fun R ε p =>
  let ⟨R', r⟩ := h.exists_mapsTo R
  let ⟨_, k, a⟩ := a R' ε p
  ⟨_, k.comp h, fun _ m => a _ (r m)⟩

end IsEntire

theorem _root_.SteinbergRankThree.Half.IsFn.isGaussian (h : IsFn 𝕜 f) : IsGaussian f := ⟨⟨𝕜, h.isEntire⟩, h.exists_bound.imp fun _ l R z m =>
  (l R z m).trans (pow_le_pow_right₀ one_lt_ell.le (by gcongr; exact Nat.le_self_pow two_ne_zero _))⟩

namespace IsGaussian

theorem const (c : Cl) : IsGaussian fun _ : Q => c := (Coef.eventually_mem c).exists.elim fun _ h => (isFn_const h).isGaussian

theorem add : IsGaussian f → IsGaussian g → IsGaussian (f + g) := fun ⟨⟨_, a⟩, C, l⟩ ⟨⟨_, b⟩, D, k⟩ =>
  ⟨⟨_, (a.mono le_sup_left).add (b.mono le_sup_right)⟩, C + D, fun R z m => nnnorm_add_le_of_le
    ((l R z m).trans (pow_le_pow_right₀ one_lt_ell.le (by simp))) ((k R z m).trans (pow_le_pow_right₀ one_lt_ell.le (by simp)))⟩

theorem mul : IsGaussian f → IsGaussian g → IsGaussian (f * g) := fun ⟨⟨_, a⟩, C, l⟩ ⟨⟨_, b⟩, D, k⟩ =>
  ⟨⟨_, (a.mono le_sup_left).mul (b.mono le_sup_right)⟩, C + D, fun R z m => by grw [Pi.mul_apply, nnnorm_mul, l R z m, k R z m, add_mul, pow_add]⟩

variable [Monoid Q] [IsTorus Q] {u : P → Q}

theorem comp (a : IsGaussian f) {φ : P → Q} (h : IsFn 𝕜 φ) : IsGaussian fun z => f (φ z) := by
  obtain ⟨⟨_, a⟩, C, l⟩ := a
  have : ∀ᶠ n in atTop, ∀ g ∈ generators Q, ∀ R, ∀ z ∈ region P R, ‖g (φ z)‖₊ ≤ ℓ ^ (n * (R + 1)) :=
    (eventually_all_finite IsTorus.finite).2 fun g m => (mem_Fn.1 (h g m)).exists_bound.elim fun n l =>
      (eventually_ge_atTop n).mono fun _ k R z m => (l R z m).trans (pow_le_pow_right₀ one_lt_ell.le (by gcongr))
  obtain ⟨n, k⟩ := this.exists
  refine ⟨⟨_, (a.mono le_sup_left).comp (h.mono le_sup_right)⟩, C * (n + 1) ^ 2, fun R z m =>
    (l _ _ (mem_region.2 fun g o => k g o R z m)).trans (pow_le_pow_right₀ one_lt_ell.le ?_)⟩
  rw [mul_assoc, ← mul_pow, add_one_mul]; gcongr; omega

theorem isMult_of_le {g : σ → Q → Cl} {C : ℕ} (h : ∀ i, IsFn 𝕜 (g i))
    (l : ∀ i, ∀ R ≤ sqrtN i * σ.N i, ∀ z ∈ region Q R, ‖g i z‖₊ ≤ ℓ ^ (C * (R + 1) ^ 2)) : IsMult fun i z => g i (z ^ sqrtN i) := by
  refine ⟨⟨𝕜, .of_forall fun i => (h i).comp ((IsTorus.isFn_pow _).mono bot_le)⟩, fun R => ?_⟩
  refine (((IsCount.expo (σ := σ) 1).const_mul (C * (R + 1) ^ 2)).pow_le_size ℓ).imp fun t k => ?_
  filter_upwards [k, eventually_sqrtN_sq, eventually_sqrtN_pos, σ.tendsto_N.eventually_ge_atTop R] with i k e p r z m
  refine (l i _ (Nat.mul_le_mul_left _ r) _ (IsTorus.pow_mem _ m)).trans ((pow_le_pow_right₀ one_lt_ell.le ?_).trans k)
  rw [← e, mul_assoc, ← mul_pow, add_one_mul, mul_comm R]; gcongr; exact p

theorem near (h : IsGaussian f) (k : IsFn 𝕜 u) : IsNearMult fun (i : σ) z => f (u z ^ sqrtN i) := by
  obtain ⟨⟨_, a⟩, C, l⟩ := h
  choose g h e using fun i : σ => a (sqrtN i * σ.N i) _ (size_pos (-σ.N i) i)
  refine IsNearMult.comp (F := fun (i : σ) y => f (y ^ sqrtN i)) ⟨_, isMult_of_le (C := C) h fun i R r z m => ?_, fun R t => ?_⟩ k
  · exact (nnnorm_le_of_near ((e i z (region_mono r m)).trans ((size_le_one.2 (by simp)).trans (one_le_pow₀ one_lt_ell.le)))).1 (l R z m)
  filter_upwards [σ.tendsto_N.eventually_ge_atTop R, σ.tendsto_N.eventually_ge_atTop ⌈-t⌉₊] with i r o z m
  exact (e i _ (IsTorus.pow_mem _ (region_mono r m))).trans (size_mono (neg_le.1 (Nat.ceil_le.1 o)))

end IsGaussian

variable (Q) in
def _root_.SteinbergRankThree.Lam.gaussians : Subalgebra Cl (Q → Cl) where
  carrier := {f | IsGaussian f}
  mul_mem' := IsGaussian.mul
  add_mem' := IsGaussian.add
  algebraMap_mem' := IsGaussian.const

end SteinbergRankThree.Bundles

namespace SteinbergRankThree.Lam.Jets
open GaussianFoundations Maass RankTwoForms Half Bundles Filter MeasureTheory MulOpposite

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P Q Q' Γ H : Type} [Leaf P] [Monoid Q] [Monoid Q'] {𝕜 : Coef}
  {f g : Q → Cl} {J : Jets K P} {u : P → Q}

@[simp] theorem fine_one : J.fineMul u 1 = 1 := (times_of_isMult (.const 1)).trans mul_one'

theorem fine_const (c : Cl) (s : J.Fun) : J.fineMul u (fun _ => c) s = op (scalarOp K fun _ => c) • s := by
  rw [fineMul, times_of_isMult (.const c), mul_const (.const c)]

theorem fine_comp (φ : Q →* Q') (f : Q' → Cl) : J.fineMul u (fun y => f (φ y)) = J.fineMul (fun z => φ (u z)) f := by simp only [fineMul, map_pow]

theorem commute_fine {Φ : J.End} (h : ∀ θ, IsMult θ → Commute Φ (J.mul θ)) (u : P → Q) (f) : Commute Φ (J.fineMul u f) := commute_times h _

theorem commute_fine_fine (v : P → Q') (g) (u : P → Q) (f) : Commute (J.fineMul v g) (J.fineMul u f) :=
  commute_times (fun _ h => (commute_times (fun _ k => commute_mul h k) _).symm) _

theorem Off.commute_fine {a} (o : J.Off a) (u : P → Q) (f) : Commute (J.left a) (J.fineMul u f) := commute_times (fun _ h => o.commute_app h.isOper) _

theorem _root_.SteinbergRankThree.Bundles.Sect.commute_fine [TopologicalSpace H] [MeasureSpace H] [Group Γ] [MulAction Γ P] [MulAction Γ H] [IsFoliation P Γ H]
    (s : Sect P Γ H) {L : Cuts K P H} {w} (h : 0 < w) (u : P → Q) (f) : Commute (s.scalar L w) (L.fineMul u f) := by
  lamination_instances P Γ H
  exact commute_times (fun _ => (s.isScalar h).commute_mul) _

variable [Leaf Q] [IsTorus Q]

theorem fine_add (k : IsFn 𝕜 u) (a : IsGaussian f) (b : IsGaussian g) : J.fineMul u (f + g) = J.fineMul u f + J.fineMul u g := times_add (a.near k) (b.near k)
theorem fine_mul (k : IsFn 𝕜 u) (a : IsGaussian f) (b : IsGaussian g) : J.fineMul u (f * g) = J.fineMul u f * J.fineMul u g := times_mul (a.near k) (b.near k)

variable (J) in
@[simps!] def fineHom (k : IsFn 𝕜 u) : gaussians Q →+* J.End :=
  .mk' ⟨⟨fun f => J.fineMul u f.1, fine_one⟩, fun f g => fine_mul k f.2 g.2⟩ fun f g => fine_add k f.2 g.2

end SteinbergRankThree.Lam.Jets

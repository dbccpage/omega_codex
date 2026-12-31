import Gln.GaussianModel.SteinbergForms.FactorTheorem.Rotation.HermiteInterpolation
import Gln.GaussianModel.SteinbergForms.Lamination.NormalCrossings

namespace SteinbergForms.Rotation
open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergRankThree.Lam.Cuts SteinbergForms.Lam SteinbergForms.Lam.Lists Filter Finset Function IsUltrametricDist
open SteinbergRankThree (ℓ AdicField monomialAt)
open scoped NNReal

noncomputable section
variable [SteinbergRankThree.Datum] {σ : Scale} {m : ℕ} {P X Y V : Type} [Leaf P] {p : σ → X → Prop} {q r : σ → X → P → Cl} {n : σ → ℕ}

def Mild (p : σ → X → Prop) (q : σ → X → P → Cl) : Prop := ∀ᶠ 𝕜 in atTop, ∀ R, ∃ t, ∀ᶠ i in σ.𝒰, ∀ x, p i x → q i x ∈ Sec 𝕜 (region P R) fun _ => size t i

namespace Mild

theorem const {c : σ → X → ℚ} {K} (k : IsCount n) (h : ∀ᶠ i in σ.𝒰, ∀ x, p i x → ‖(c i x : Cl)‖₊ ≤ K ^ n i) : Mild p fun i x (_ : P) => c i x :=
  .of_forall fun _ _ => (k.pow_le_size K).imp fun _ l => (h.and l).mono fun _ h x a => ⟨isFn_const (SubfieldClass.ratCast_mem ..), fun _ _ => (h.1 x a).trans h.2⟩

theorem pow {g} {k : σ → X → ℕ} (r : g ∈ Reg P) (c : IsCount n) (l : ∀ i x, p i x → k i x ≤ n i) : Mild p fun i x z => g z ^ k i x :=
  Eventually.mono r fun _ f R => let ⟨N, b⟩ := f.exists_bound; (c.pow_le_size (ℓ ^ (N * (R + 1)))).imp fun _ h => h.mono fun i h x a =>
    ⟨f.pow _, fun z v => (nnnorm_pow ..).trans_le ((pow_le_pow (b R z v) (one_le_pow₀ one_lt_ell.le) (l i x a)).trans h)⟩

theorem mul (a : Mild p q) (b : Mild p r) : Mild p fun i x z => q i x z * r i x z := (Eventually.and a b).mono fun _ h R =>
  let ⟨s, a⟩ := h.1 R; let ⟨t, b⟩ := h.2 R; ⟨s + t, (a.and b).mono fun i h x k => by rw [size_add]; exact mul_mem_Sec (h.1 x k) (h.2 x k)⟩

theorem comp {Q : Type} [Leaf Q] {φ : Q → P} (h : Mild p q) (k : IsFn ⊥ φ) : Mild p fun i x z => q i x (φ z) := Eventually.mono h fun _ h R =>
  let ⟨R', l⟩ := k.exists_mapsTo R; (h R').imp fun _ h => h.mono fun _ h x a => ⟨(h x a).1.comp (k.mono bot_le), fun _ v => (h x a).2 _ (l v)⟩

theorem sum {B : σ → Finset Y} {q : σ → X → Y → P → Cl} (h : Mild (fun i (x : X × Y) => p i x.1 ∧ x.2 ∈ B i) fun i x => q i x.1 x.2) :
    Mild p fun i x z => ∑ y ∈ B i, q i x y z :=
  Eventually.mono h fun _ h R => (h R).imp fun _ h => h.mono fun _ h x k => by simp only [← sum_fn]; exact sum_mem fun y b => h (x, y) ⟨k, b⟩

theorem monomial {g : Fin m → P → Cl} {e : σ → X → Fin m →₀ ℕ} (r : ∀ v, g v ∈ Reg P) (c : IsCount n) (l : ∀ i x, p i x → (e i x).degree < n i) :
    Mild p fun i x z => ∏ v, g v z ^ e i x v := by
  induction (univ : Finset (Fin m)) using cons_induction with
  | empty => simpa using pow (p := p) (k := 0) (one_mem (Reg P)) c (by simp)
  | cons v _ _ h => simpa only [prod_cons] using (pow (r v) c fun i x k => ((e i x).le_degree v).trans (l i x k).le).mul h

end Mild

variable [Fintype V] [DecidableEq V]

def slot (a : V) (j : Fin 2) : Slot (V → Fin 2 → Hs m) (Hs m) := (Slot.pi a).comp (.pi j)

@[simp] theorem slot_get (a : V) (j z) : (slot (m := m) a j).get z = z a j := rfl
theorem slot_set (a : V) (j z y) : (slot (m := m) a j).set z y = update z a (update (z a) j y) := rfl

def centredCoordinate (c : Fin 2 → Hs m) (a : V) (j : Fin 2) (z : V → Fin 2 → Hs m) (v : Fin m) : Cl := coord (z a j) v - coord (c j) v

def part (c : Fin 2 → Hs m) (a : V) (j : Fin 2) (e : Fin m →₀ ℕ) (f : (V → Fin 2 → Hs m) → Cl) (z : V → Fin 2 → Hs m) : Cl :=
  (taylor (c j) fun y => f ((slot a j).set z y)).coeff e

def mix (c : Fin 2 → Hs m) (a : V) (j : Fin 2) (D : ℕ) (q : (Fin m →₀ ℕ) → (V → Fin 2 → Hs m) → Cl) (f : (V → Fin 2 → Hs m) → Cl) (z : V → Fin 2 → Hs m) : Cl :=
  ∑ e ∈ low m D, part c a j e f z * q e z

def shear (c : Fin 2 → Hs m) (a : V) (j : Fin 2) (D : ℕ) (u : (V → Fin 2 → Hs m) → Fin m → Cl) := mix c a j D fun e z => ∏ v, (centredCoordinate c a j z v + u z v) ^ e v

variable {c : Fin 2 → Hs m} {a : V} {j : Fin 2} {D : ℝ} {f : (V → Fin 2 → Hs m) → Cl} {𝕜 : Coef}

theorem disp_mem_reg (v) : (centredCoordinate c a j · v) ∈ Reg _ := (Reg _).sub_mem (co (P := V → Fin 2 → Hs m) (Sigma.mk a ⟨j, v⟩)).2 (const_mem _)
@[simp] theorem part_set (e z y) : part c a j e f ((slot a j).set z y) = part c a j e f z := by simp [part, slot_set]

theorem isFn_part (h : IsFn 𝕜 f) (k : 𝕜.Has (c j)) (e) : IsFn 𝕜 (part c a j e f) :=
  isFn_coeff_taylor (F := fun z y => f ((slot a j).set z y)) (h.comp ((slot a j).isFn_set.mono bot_le)) (isFn_point k) e

theorem poly_eq_mix (D) : (slot a j).poly D (fun _ => c j) = mix c a j D fun e z => ∏ v, centredCoordinate c a j z v ^ e v := by
  ext; rw [Slot.poly, ← expand_low]; rfl

theorem part_shear {u} (h : ∀ z y, u ((slot a j).set z y) = u z) (D d z) :
    part c a j d (shear c a j D u f) z = ∑ e ∈ low m D, part c a j e f z * binom (u z) d e := by
  have := taylor_eval (c j) (∑ e ∈ low m D, part c a j e f z • ∏ v : Fin m, (.X v - .C (coord (c j) v) + .C (u z v)) ^ e v)
  rw [part]; simp only [shear, mix, part_set, h]
  convert congrArg (MvPowerSeries.coeff d) this using 1
  · simp [centredCoordinate, slot_set]
  simp only [map_sum, map_smul, ← coeff_binom, ← MvPolynomial.coeff_coe, smul_eq_mul, ← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_prod, map_pow]
  simp [expandAt, MvPowerSeries.algebraMap_apply]

theorem mix_shear {u} (h : ∀ z y, u ((slot a j).set z y) = u z) (b D q) :
    mix c a j b q (shear c a j D u f) = mix c a j D (fun e z => ∑ d ∈ low m b, binom (u z) d e * q d z) f := by
  ext; simp only [mix, part_shear h, sum_mul, mul_sum, mul_assoc]; exact sum_comm

theorem shear_neg {u} (h : ∀ z y, u ((slot a j).set z y) = u z) (D) : shear c a j D u (shear c a j D (-u) f) = (slot a j).poly D (fun _ => c j) f := by
  rw [shear, mix_shear (by simp [h]), poly_eq_mix]
  exact funext fun z => sum_congr rfl fun e k => by simp [sum_binom _ _ (mem_low.1 k)]

theorem isAxis_slot : (slot a j).IsAxis (fun _ => c j) fun z => gap (c j) (z a j) :=
  let ⟨_, h⟩ := (Coef.eventually_has (c j)).exists; (slot a j).isAxis_gap (isFn_point h) fun _ _ => rfl

theorem mild_shear {u : (V → Fin 2 → Hs m) → Fin m → Cl} (h : ∀ v, (u · v) ∈ Reg _) :
    Mild (fun (i : σ) (e : Fin m →₀ ℕ) => e.degree < expo D i) fun _ e z => ∏ v, (centredCoordinate c a j z v + u z v) ^ e v :=
  .monomial (fun v => (Reg _).add_mem (disp_mem_reg v) (h v)) (.expo D) fun _ _ => id

namespace Mild
variable {q : σ → (Fin m →₀ ℕ) → (V → Fin 2 → Hs m) → Cl} (h : Mild (fun i e => e.degree < expo D i) q) (c a j)
include h

theorem mix_le (R) : ∃ R' ≥ R, ∃ t, ∀ᶠ i in σ.𝒰, ∀ 𝕜 f B, IsFn 𝕜 f → ∀ z ∈ region _ R, (∀ y ∈ region _ R', ‖f ((slot a j).set z y)‖₊ ≤ B) →
    ‖mix c a j (expo D i) (q i) f z‖₊ ≤ size t i * B := by
  obtain ⟨R', v⟩ := exists_region (c j)
  obtain ⟨t, h⟩ := (Eventually.exists h).choose_spec R
  obtain ⟨s, k⟩ := (IsCount.expo (σ := σ) D).pow_le_size (ℓ ^ (R ⊔ R' + 1))
  refine ⟨R ⊔ R', le_sup_left, s + t, (h.and k).mono fun i ⟨h, k⟩ 𝕜 f B r z w l => nnnorm_sum_le_of_forall_le fun e d => ?_⟩
  obtain ⟨_, r⟩ := ((slot a j).eventually_slice r z).exists
  replace v := region_mono (le_sup_right (a := R)) v
  have small := inv_pow_mul_height_lt v (Nat.lt_add_one _)
  have := (r.cauchy small).1 (fun y k => l y (disc_subset_region v small k)) e
  have pos := ell_pos
  rw [inv_pow, inv_pow, mul_inv_le_iff₀ (by positivity)] at this
  replace this : ‖part c a j e f z‖₊ ≤ B * size s i :=
    this.trans (mul_le_mul_right ((pow_le_pow_right₀ (one_le_pow₀ one_lt_ell.le) (mem_low.1 d).le).trans k) _)
  grw [nnnorm_mul, this, (h e (mem_low.1 d)).2 z w, size_add, mul_rotate]

theorem isOper : IsOper fun i => mix c a j (expo D i) (q i) := by
  refine ⟨?_, fun R => ?_⟩
  · obtain ⟨𝕜₀, h, has⟩ := (Eventually.and h (Coef.eventually_has (c j))).exists
    refine ⟨𝕜₀, (h 0).choose_spec.mono fun i h 𝕜 l => ⟨fun f => .sum fun e d => (isFn_part f (fun v => l (has v)) e).mul ((h e (mem_low.1 d)).1.mono l),
      fun u v => funext fun z => ?_, fun _ u => funext fun z => ?_⟩⟩
    · obtain ⟨_, u, v⟩ := (((slot a j).eventually_slice u z).and ((slot a j).eventually_slice v z)).exists
      simp [mix, part, u.taylor_fun_add v, add_mul, sum_add_distrib]
    · obtain ⟨_, u⟩ := ((slot a j).eventually_slice u z).exists
      simp [mix, part, u.taylor_const_mul, mul_sum, mul_assoc]
  obtain ⟨R', l, t, h⟩ := h.mix_le c a j R
  exact ⟨R', t, h.mono fun i h 𝕜 f k z v => by simpa using h 𝕜 f 1 k.1 z v fun y w => k.2 _ ((slot a j).set_mem (region_mono l v) w)⟩

variable {c a j} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {H : Type} [TopologicalSpace H] [MeasureTheory.MeasureSpace H] [OpensMeasurableSpace H]
  {L : Cuts K (V → Fin 2 → Hs m) H} {s : L.Fun}

theorem app_mem {θ u} (k : s ∈ L.vanishTo θ u) (b : ∀ z, θ z ≤ 1) (e : ∀ z y, θ ((slot a j).set z y) = θ z) :
    L.app (fun i => mix c a j (expo D i) (q i)) s ∈ L.vanishTo θ u := by
  obtain ⟨τ, w, k⟩ := k
  choose R' le t l using h.mix_le c a j
  choose t' l' using fun R => (w.eventually_le (R' R) L.bounded).exists
  refine ⟨_, (isMetric_stair (t + t')).1, k.app (w.mul (isWeight_of_le_one fun _ z => pow_le_one' (b z) _)) (h.isOper c a j) (.of_forall fun 𝕜 R ε p => ?_)⟩
  refine ⟨(Iic R).sup R', ((eventually_all_finset (Iic R)).2 fun R _ => (l R).and (l' R)).mono fun i l g x f k z v => ?_⟩
  have o := mem_Iic.2 (SteinbergRankThree.Lam.level_le.2 v)
  replace v := SteinbergRankThree.Lam.level_le.1 (le_refl (SteinbergRankThree.Lam.level z))
  refine le_mul_of_one_le_of_le (one_le_size.2 p.le) ?_
  rw [stair, Pi.add_apply, size_add, mul_assoc]
  refine (l _ o).1 𝕜 f _ k.1 z v fun y r => ?_
  have := (slot a j).set_mem (region_mono (le _) v) r
  exact (k.2 _ (region_mono (le_sup o) this)).trans (mul_le_mul' ((l _ o).2 g (subset_closure x) _ this) (by simp only [e, le_rfl]))

theorem app_eq_zero (k : s ∈ L.vanishTo (fun z => gap (c j) (z a j)) D) : L.app (fun i => mix c a j (expo D i) (q i)) s = 0 := by
  have o := (isAxis_slot (c := c) (a := a) (j := j)).isOper (σ := σ) D
  rw [Jets.app_congr (h.isOper c a j) ((h.isOper c a j).comp o) (.of_forall fun i f _ => funext fun z => sum_congr rfl fun e d => ?_),
    Jets.app_comp (h.isOper c a j) o, Module.End.mul_apply, ← Slot.along, isAxis_slot.along_eq_zero k le_rfl, map_zero]
  refine congrArg (· * _) (((coeff_taylorPoly _ (c j) _ e).trans (ite_eq_left (mem_low.1 d))).symm.trans ?_)
  simp [part, Slot.poly, slot_set]

end Mild

variable (c a j) {n : ℕ} {s t b : ℝ}

def linear (ξ : Fin m → Fin n) (z : V → Fin 2 → Hs m) : Cl := ∑ v, centredCoordinate c a j z v * (ξ v).1

theorem linear_mem (ξ : Fin m → Fin n) : linear c a j ξ ∈ Reg _ := by
  unfold linear; rw [← sum_fn]; exact sum_mem fun v _ => (Reg _).mul_mem (disp_mem_reg v) (const_mem _)

theorem exists_divide (p : 0 ≤ s) (l : s < t) (le : t ≤ D) (z : 0 < n) (big : (m + 1) * D ≤ n * (t - s)) : ∃ q : (Fin m → Fin n) → σ → _,
    (∀ ξ, Mild (fun i (e : Fin m →₀ ℕ) => e.degree < expo D i) (q ξ)) ∧ ∀ᶠ i in σ.𝒰, ∀ f y, ∑ ξ, linear c a j ξ y ^ expo s i * mix c a j (expo D i) (q ξ i) f y =
      (slot a j).poly (expo D i) (fun _ => c j) f y - (slot a j).poly (expo t i) (fun _ => c j) f y := by
  obtain ⟨K, H, h⟩ := exists_hermite (σ := σ) (sub_pos.2 l) z big
  refine ⟨fun ξ i e y => ∑ d ∈ low m (expo (t - s) i), ((if expo t i ≤ e.degree then H i e ξ d * (e.degree.choose d.degree * d.multinomial : ℕ) / e.multinomial else 0 : ℚ) : Cl) *
    linear c a j ξ y ^ (e.degree - d.degree - expo s i) * ∏ v, centredCoordinate c a j y v ^ d v, fun ξ => .sum (.mul (.mul (.const (K := K ⊔ ℓ) ((IsCount.expo (t - s)).add (.expo D)) ?_)
      (.pow (linear_mem c a j ξ) (.expo D) fun _ _ k => by omega)) (.monomial disp_mem_reg (.expo (t - s)) fun _ _ k => mem_low.1 k.2)), ?_⟩
  · refine h.mono fun i h x k => ?_
    split; swap; · simp
    rw [Rat.cast_div, Rat.cast_mul, Rat.cast_natCast, Rat.cast_natCast, nnnorm_div, nnnorm_mul, div_eq_mul_inv, pow_add]
    exact mul_le_mul' (mul_le_of_le_of_le_one ((h.2 _ _ _).trans (pow_le_pow_left' le_sup_left _)) (nnnorm_natCast_le_one Cl _))
      ((inv_multinomial_le _).trans (pow_le_pow le_sup_right (le_sup_of_le_right one_lt_ell.le) k.1.le))
  filter_upwards [h, eventually_exponent_eq_add_sub p l.le, scaledExponent_mono le] with i h eq le f y
  simp only [poly_eq_mix, mix]
  rw [show low m (expo t i) = {e ∈ low m (expo D i) | e.degree < expo t i} by ext; simp; omega, sum_filter, ← sum_sub_distrib]
  simp only [mul_sum (low m (expo D i))]; rw [sum_comm]
  refine sum_congr rfl fun e k => ?_
  obtain q | q := le_or_gt (expo t i) e.degree
  · simp only [q, q.not_gt, ite_true, ite_false, sub_zero, mul_left_comm _ (part c a j e f y), ← mul_sum]
    exact congrArg _ (h.1.powers (mem_low.1 k) (by omega) (centredCoordinate c a j y))
  · simp [q, q.not_ge]

theorem exists_apply_shear_eq_pow_mul_poly {l} (r : l ∈ Reg (V → Fin 2 → Hs m)) (e : ∀ z y, l ((slot a j).set z y) = l z) (p : 0 < b) (le : s ≤ D) (z : 0 < n) (big : (m + 1) * D ≤ n * b) :
    ∃ q : (Fin m → Fin n) → σ → _, (∀ ζ, Mild (fun i (e : Fin m →₀ ℕ) => e.degree < expo b i) (q ζ)) ∧ ∀ᶠ i in σ.𝒰, ∀ f y,
      ∑ ζ, mix c a j (expo b i) (q ζ i) (shear c a j (expo D i) (fun y v => l y * (ζ v).1) f) y = l y ^ expo s i * (slot a j).poly (expo s i) (fun _ => c j) f y := by
  obtain ⟨K, H, h⟩ := exists_hermite (σ := σ) p z big
  refine ⟨fun ζ i k y => ∑ d ∈ low m (expo s i), (H i d ζ k : Cl) * l y ^ (expo s i - d.degree + k.degree) * ∏ v, centredCoordinate c a j y v ^ d v,
    fun ζ => .sum (.mul (.mul (.const (.expo b) (h.mono fun _ h _ _ => h.2 _ _ _)) (.pow r ((IsCount.expo s).add (.expo b)) fun _ _ k => by omega))
      (.monomial disp_mem_reg (.expo s) fun _ _ k => mem_low.1 k.2)), ?_⟩
  filter_upwards [h, scaledExponent_mono le] with i h le f y
  have eq (ζ : Fin m → Fin n) := mix_shear (c := c) (f := f) (a := a) (j := j) (u := fun y v => l y * (ζ v).1) (by simp [e])
  simp only [eq, poly_eq_mix]; simp only [mix]
  conv_rhs => rw [show low m (expo s i) = {e ∈ low m (expo D i) | e.degree < expo s i} by ext; simp; omega, sum_filter, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun e k => ?_
  rw [← mul_sum, h.1.rod (mem_low.1 k)]; split <;> ring

end
end SteinbergForms.Rotation

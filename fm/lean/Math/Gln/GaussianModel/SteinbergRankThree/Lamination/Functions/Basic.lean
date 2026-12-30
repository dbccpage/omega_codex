import Gln.GaussianModel.SteinbergRankThree.Lamination.Functions.Defs
import Gln.GaussianModel.SteinbergRankThree.Lamination.Functions.GaloisDescent
import Gln.GaussianModel.SteinbergRankThree.Lamination.Functions.HahnBanach
import Gln.GaussianModel.SteinbergRankThree.Labels.Jets.CauchyBounds

noncomputable section

namespace SteinbergRankThree.Lam

open GaussianFoundations Maass RankTwoForms Half Filter Topology MulOpposite Matrix
open scoped NNReal

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P H κ κ' : Type} [Leaf P] {α : Type*} {𝕜 𝕜' : Coef}
  {R R' : ℕ} {t u : ℝ} {a b : Bop K} {z : P}

variable (K) in
def dilate (t : ℝ) : Bop K := scalarOp K fun i => (ℓ : Cl) ^ expo (-t) i / (ℓ : Cl) ^ expo t i

theorem ell_ne_zero : (ℓ : Cl) ≠ 0 := by exact_mod_cast ell_pos.ne'

theorem ordScalar_pow_exponent (c : Cl) (t : ℝ) : OrdScalar fun i : σ => c ^ expo t i := by
  simpa using OrdScalar.zpow c (n := fun i : σ => expo t i) (|t| + 1)
    ((eventually_exponent_lt_mul (by positivity) ((le_abs_self t).trans_lt (lt_add_one _))).mono fun _ h => by simpa using h.le)

private theorem ordScalar_dilate (t : ℝ) : OrdScalar fun i : σ => (ℓ : Cl) ^ expo (-t) i / (ℓ : Cl) ^ expo t i := by
  simpa [div_eq_mul_inv] using (ordScalar_pow_exponent (σ := σ) ℓ (-t)).mul (ordScalar_pow_exponent (ℓ : Cl)⁻¹ t)

@[simp] theorem dilate_zero : dilate K 0 = 1 := by simp [dilate]

omit [Datum] in
private theorem exponent_sup_zero (t : ℝ) (i : σ) : expo (t ⊔ 0) i = expo t i := by obtain h | h := le_total t 0 <;> simp [h, exponent_eq_zero_of_nonpos]

theorem dilate_add (t u : ℝ) : dilate K (t + u) = dilate K t * dilate K u := by
  refine (scalarOp_congr ?_).trans (scalarOp_mul (ordScalar_dilate t) (ordScalar_dilate u))
  have e (a b c : ℝ) : ∀ᶠ i : σ in σ.𝒰, expo a i + (expo b i + expo c i) = expo ((a ⊔ 0) + ((b ⊔ 0) + (c ⊔ 0))) i := by
    filter_upwards [scaledExponent_add (s := a ⊔ 0) (t := (b ⊔ 0) + (c ⊔ 0)) le_sup_right (by positivity), scaledExponent_add (s := b ⊔ 0) (t := c ⊔ 0) le_sup_right le_sup_right]
    simp +contextual only [exponent_sup_zero, implies_true]
  filter_upwards [e (-(t + u)) t u, e (t + u) (-t) (-u)] with i h k
  have := ell_ne_zero
  rw [div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity)]
  simp only [← pow_add]; rw [h, add_comm _ (expo (t + u) i), k]; congr 2; grind

theorem commute_dilate (t : ℝ) (a : Bop K) : Commute (dilate K t) a := commute_scalarOp ..

@[simp] theorem norm_dilate (t : ℝ) : ‖dilate K t‖ = (ℓ : ℝ) ^ t := by
  have := ell_ne_zero
  refine (norm_scalarOp (t := -t) (.of_forall fun _ => by positivity) ?_ (ordScalar_dilate t)).trans (by simp)
  convert (tendsto_exponent_div (σ := σ) (t := t ⊔ 0) le_sup_right).sub (tendsto_exponent_div (t := -t ⊔ 0) le_sup_right) using 2 with i
  · have := ell_pos_real
    rw [norm_div, Real.logb_div (by simp [this.ne']) (by simp [this.ne'])]
    simp [exponent_sup_zero, Real.logb_pow, Real.logb_self_eq_one one_lt_ell_real]; ring
  · grind

@[simp] theorem norm_mul_dilate (a : Bop K) (t : ℝ) : ‖a * dilate K t‖ = ‖a‖ * (ℓ : ℝ) ^ t := by
  rw [← (commute_dilate t a).eq, mul_comm ‖a‖, ← norm_dilate (K := K)]; exact norm_scalarOp_mul ..

theorem exists_linear {W : Type*} [AddCommGroup W] [Module Cl W] {A : (P → Cl) → W}
    (h : ∀ᶠ 𝕜 in atTop, ∀ f, IsFn 𝕜 f → (∀ g, IsFn 𝕜 g → A (f + g) = A f + A g) ∧ ∀ c ∈ 𝕜, A (c • f) = c • A f) :
    ∃ B : (P → Cl) →ₗ[Cl] W, ∀ 𝕜 f, IsFn 𝕜 f → B f = A f := by
  let V : Submodule Cl (P → Cl) :=
    { carrier := {f | ∀ᶠ 𝕜 in atTop, IsFn 𝕜 f}
      zero_mem' := .of_forall fun _ => isFn_zero
      add_mem' a b := (a.and b).mono fun _ h => h.1.add h.2
      smul_mem' c _ a := (a.and (Coef.eventually_mem c)).mono fun _ h => (isFn_const h.2).mul h.1 }
  obtain ⟨B, e⟩ := LinearMap.exists_extend (p := V) (V' := W)
    { toFun f := A f
      map_add' f g := let ⟨_, h, a, b⟩ := (h.and (Eventually.and f.2 g.2)).exists; (h _ a).1 _ b
      map_smul' c f := let ⟨_, h, a, b⟩ := (h.and ((Coef.eventually_mem c).and f.2)).exists; (h _ b).2 _ a }
  exact ⟨B, fun 𝕜 f a => congr($e ⟨f, (eventually_ge_atTop 𝕜).mono fun _ => a.mono⟩)⟩

theorem sec_enlarge {Y : Set P} {ρ f} (h : f ∈ Sec 𝕜 Y ρ) (l : 𝕜 ≤ 𝕜') : f ∈ Sec 𝕜' Y ρ := ⟨h.1.mono l, h.2⟩

theorem linear_le {W : Type*} [NormedAddCommGroup W] [NormedSpace Cl W] (φ : (P → Cl) →ₗ[Cl] W) {Y : Set P} {ρ f B r} (p : 0 < r)
    (h : ∀ f ∈ Sec 𝕜 Y ρ, ‖φ f‖₊ ≤ B) (m : f ∈ Sec 𝕜 Y fun z => r * ρ z) : ‖φ f‖₊ ≤ B * ℓ * r := by
  obtain ⟨c, k, -, l, l'⟩ := exists_norm_near (inv_pos.2 p)
  have := h (c • f) ⟨(isFn_const (k 𝕜)).mul m.1, fun z y => by grw [Pi.smul_apply, nnnorm_smul, l, m.2 z y, inv_mul_cancel_left₀ p.ne']⟩
  grw [← this, ← mul_inv_le_iff₀ p, l', map_smul, nnnorm_smul]; exact le_of_eq (by ring)

namespace Jets

variable (J : Jets K P) {i : σ} {f : P → Cl}

theorem exists_jetMap (i : σ) (z : P) : ∃ B : (P → Cl) →ₗ[Cl] J.Idx i → Cl, ∀ 𝕜 f, IsFn 𝕜 f → B f = J.jet i z f :=
  exists_linear <| .of_forall fun _ f a => ⟨fun g b => by ext; simp [jet, a.taylor_add b], fun c m => by
    have : taylor z (c • f) = _ := (isFn_const m).taylor_mul a z
    ext; simp [jet, this]⟩

def jetMap (i : σ) (z : P) : (P → Cl) →ₗ[Cl] J.Idx i → Cl := (J.exists_jetMap i z).choose

theorem jetMap_eq (h : IsFn 𝕜 f) (i z) : J.jetMap i z f = J.jet i z f := (J.exists_jetMap i z).choose_spec _ _ h

theorem jet_eq (h : IsFn 𝕜 f) (i z) : J.jet i z f = J.jetMap i z f := (J.jetMap_eq h i z).symm

@[simp] theorem jet_zero (i z) : J.jet i z 0 = 0 := (J.jet_eq (𝕜 := ⊥) isFn_zero i z).trans (map_zero _)

theorem jet_le {B} (h : f ∈ Sec 𝕜 (region P R) fun _ => B) (m : z ∈ region P R) : ‖J.jet i z f‖₊ ≤ B * size (Fintype.card (Var P) * (R + 1)) i := by
  refine pi_nnnorm_le_iff.2 fun u => le_trans (α := ℝ) (Jet.norm_coeff_le h.1 (B := B) h.2 m _) ?_
  have : (J.deg i u).degree ≤ Fintype.card (Var P) * σ.N i := by
    rw [Finsupp.degree_eq_sum]; exact Finset.sum_le_card_nsmul _ _ _ fun v _ => (J.deg_lt i u v).le
  change _ ≤ (B : ℝ) * size _ i
  rw [coe_size, ← Real.rpow_natCast]; gcongr
  · exact one_lt_ell_real.le
  · grw [this]; exact le_of_eq (by push_cast; ring)

def test (S : Finset P) (q : P → ∀ i, Matrix (J.Idx i) (J.Idx i) Cl) (i : σ) : (P → Cl) →ₗ[Cl] J.Idx i → Cl :=
  ∑ z ∈ S, (q z i).mulVecLin ∘ₗ J.jetMap i z

theorem test_eq (h : IsFn 𝕜 f) (S q i) : J.test S q i f = ∑ z ∈ S, q z i *ᵥ J.jet i z f := by simp [test, J.jetMap_eq h]

variable {J} {S : Finset P} {q : P → ∀ i, Matrix (J.Idx i) (J.Idx i) Cl} {Y : Set P} {ρ τ : σ → P → ℝ≥0}

theorem Off.of_on {S : Set Site} (h : a.On S) (d : Disjoint S J.chart.sites) : J.Off a := fun q => (h.commute_ordOp _ d q).symm

theorem Off.mul_test (o : J.Off a) (s : P → Bop K) : ∑ z ∈ S, ordOp K J.chart (q z) * (a * s z) = a * ∑ z ∈ S, ordOp K J.chart (q z) * s z := by
  simp only [(o _).left_comm, Finset.mul_sum]

section

variable {s s' : P → Bop K}

theorem In.mono {Λ Λ' : σ → Set (P → Cl)} (h : J.In Λ s) (l : ∀ᶠ i in σ.𝒰, Λ i ⊆ Λ' i) : J.In Λ' s :=
  Spanned.mono h (l.mono fun _ => Set.image_mono)

theorem Lies.mono {Λ Λ' : σ → Set (κ → P → Cl)} {s} (h : J.Lies Λ s) (l : ∀ᶠ i in σ.𝒰, Λ i ⊆ Λ' i) : J.Lies Λ' s :=
  Spanned.mono h (l.mono fun _ => Set.image_mono)

theorem Lies.comp {Λ : σ → Set (κ → P → Cl)} {s} (h : J.Lies Λ s) (e : κ' → κ) : J.Lies (fun i => (· ∘ e) '' Λ i) (s ∘ e) :=
  Spanned.comp h (Prod.map e id) (.of_forall fun _ => Set.forall_mem_image.2 fun f m => ⟨_, ⟨f, m, rfl⟩, rfl⟩)

theorem Lies.apply {Λ : σ → Set (κ → P → Cl)} {s} (h : J.Lies Λ s) (k) : J.In (fun i => (· k) '' Λ i) (s k) :=
  Spanned.comp h (k, ·) (.of_forall fun _ => Set.forall_mem_image.2 fun f m => ⟨_, ⟨f, m, rfl⟩, rfl⟩)

theorem In.lies {Λ : σ → Set (P → Cl)} (h : J.In Λ s) : J.Lies (fun i => (fun f (_ : κ) => f) '' Λ i) fun _ => s :=
  Spanned.comp h Prod.snd (.of_forall fun _ => Set.forall_mem_image.2 fun f m => ⟨_, ⟨f, m, rfl⟩, rfl⟩)

theorem In.size_le {Λ} (h : J.In Λ s) (o : ∀ z ∈ S, Ordinary (q z)) (C : ℝ≥0)
    (l : ∀ᶠ i in σ.𝒰, ∀ f ∈ Λ i, ‖∑ z ∈ S, q z i *ᵥ J.jet i z f‖₊ ≤ C * size t i) : ‖∑ z ∈ S, ordOp K J.chart (q z) * s z‖ ≤ (ℓ : ℝ) ^ t :=
  Spanned.size_le h o C (l.mono fun _ l => Set.forall_mem_image.2 l)

theorem Lies.pi {Λ : κ → σ → Set (P → Cl)} {s} (h : ∀ k, J.In (Λ k) (s k)) (z : ∀ k i, 0 ∈ Λ k i) : J.Lies (fun i => {f | ∀ k, f k ∈ Λ k i}) s := by
  classical
  intro A q o l
  have e {W : Type _} [AddCommMonoid W] (f : κ × P → W) := Finset.sum_finset_product A (A.image (·.1))
    (fun k => (A.image (·.2)).filter fun z => (k, z) ∈ A) (by aesop) (f := f)
  rw [e]; refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun k m => h k _ (q ⟨k, ·⟩) (fun z m => o _ (Finset.mem_filter.1 m).2) ?_
  refine l.mono fun i l => Set.forall_mem_image.2 fun f n => ?_
  have := l _ ⟨Pi.single k f, fun j => by by_cases j = k <;> simp [*], rfl⟩
  rw [e, Finset.sum_eq_single_of_mem k m (by simp +contextual)] at this; simpa using this

theorem In.test_le (h : J.In (fun i => Sec 𝕜 Y (ρ i)) s) (l : ∀ᶠ i in σ.𝒰, ∀ z ∈ Y, ρ i z ≤ size t i * τ i z) (o : ∀ z ∈ S, Ordinary (q z))
    (k : ∀ᶠ i in σ.𝒰, ∀ v ∈ (fun f z => J.jet i z f) '' Sec 𝕜 Y (τ i), ‖∑ z ∈ S, q z i *ᵥ v z‖ ≤ 1) :
    ‖∑ z ∈ S, ordOp K J.chart (q z) * s z‖ ≤ (ℓ : ℝ) ^ t := h.size_le o (1 * ℓ) <| by
  filter_upwards [l, k] with i l k f m
  rw [← J.test_eq m.1]; exact linear_le _ (size_pos ..) (fun f m => J.test_eq m.1 .. ▸ k _ ⟨f, m, rfl⟩) (Sec_mono le_rfl l m)

theorem In.mul_right (h : J.In (fun i => Sec 𝕜 Y (ρ i)) s) (n : ‖a‖ ≤ (ℓ : ℝ) ^ t) (l : ∀ᶠ i in σ.𝒰, ∀ z ∈ Y, ρ i z ≤ size (-t) i * τ i z) :
    J.In (fun i => Sec 𝕜 Y (τ i)) fun z => s z * a := fun S q o k => by
  simp only [← mul_assoc]; grw [← Finset.sum_mul, norm_mul_le, n, h.test_le l o k, ← Real.rpow_add ell_pos_real]; simp

theorem In.mul_left (h : J.In (fun i => Sec 𝕜 Y (ρ i)) s) (c : J.Off a) (n : ‖a‖ ≤ (ℓ : ℝ) ^ t)
    (l : ∀ᶠ i in σ.𝒰, ∀ z ∈ Y, ρ i z ≤ size (-t) i * τ i z) : J.In (fun i => Sec 𝕜 Y (τ i)) fun z => a * s z := fun S q o k => by
  grw [c.mul_test, norm_mul_le, n, h.test_le l o k, ← Real.rpow_add ell_pos_real]; simp

theorem In.left {Λ} (h : J.In Λ s) (c : J.Off a) (n : ‖a‖ ≤ 1) : J.In Λ fun z => a * s z := fun S q o k => by
  grw [c.mul_test, norm_mul_le, n, h S q o k, one_mul]

theorem In.of_forall_pos (h : ∀ ε > 0, J.In (fun i => Sec 𝕜 Y fun z => size ε i * ρ i z) s) : J.In (fun i => Sec 𝕜 Y (ρ i)) s := fun _ _ o k =>
  (le_rpow_of_forall fun ε p => (h ε p).test_le (.of_forall fun _ _ _ => le_rfl) o k).trans_eq (Real.rpow_zero _)

theorem In.descend (h : J.In (fun i => Sec 𝕜' (region P R) (ρ i)) s) (c : ∀ᶠ i in σ.𝒰, ∀ y, ∀ z ∈ region P R, Conjugate 𝕜 y z → ρ i y ≤ ρ i z) :
    J.In (fun i => Sec 𝕜 (region P R) (ρ i)) s := fun S q o k => by
  obtain ⟨n, e, d⟩ := exists_descends P 𝕜 𝕜'
  refine (h.size_le o (∑ j, ‖e j‖₊) ?_).trans_eq (Real.rpow_zero _)
  filter_upwards [k, c] with i k c f m
  obtain ⟨f, a, rfl⟩ := d.of_sec c m
  grw [← J.test_eq m.1, map_sum, nnnorm_sum_le, size_zero, mul_one]; gcongr with j
  rw [map_smul, nnnorm_smul, J.test_eq (a j).1]; exact mul_le_of_le_one_right' (k _ ⟨_, a j, rfl⟩)

theorem In.bdd (h : J.In (fun i => Sec 𝕜 (region P R) fun _ => size t i) s) : J.Bdd R t s := h.descend (by simp)

theorem mem_analytic : s ∈ J.analytic ↔ ∀ R, ∃ t, J.Bdd R t s := ⟨fun ⟨_, h⟩ R => (h R).imp fun _ => In.bdd, fun h => ⟨⊥, h⟩⟩

namespace Bdd

theorem enlarge (h : J.Bdd R t s) (𝕜) : J.In (fun i => Sec 𝕜 (region P R) fun _ => size t i) s :=
  In.mono h (.of_forall fun _ _ m => sec_enlarge m bot_le)

theorem mono (h : J.Bdd R t s) (l : R' ≤ R) (m : t ≤ u) : J.Bdd R' u s :=
  In.mono h (.of_forall fun _ => Sec_mono (region_mono l) fun _ _ => size_mono m)

theorem zero : J.Bdd R t 0 := Spanned.zero
theorem add (h : J.Bdd R t s) (k : J.Bdd R t s') : J.Bdd R t (s + s') := Spanned.add h k
theorem neg (h : J.Bdd R t s) : J.Bdd R t (-s) := Spanned.neg h
theorem sub (h : J.Bdd R t s) (k : J.Bdd R t s') : J.Bdd R t (s - s') := Spanned.sub h k

theorem sum {F : Finset α} {s : α → P → Bop K} (h : ∀ n ∈ F, J.Bdd R t (s n)) : J.Bdd R t (∑ n ∈ F, s n) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

theorem mul_right (h : J.Bdd R t s) (l : ‖a‖ ≤ (ℓ : ℝ) ^ u) : J.Bdd R (t + u) fun z => s z * a := In.mul_right h l (by simp [← size_add])

theorem mul_left (h : J.Bdd R t s) (o : J.Off a) (l : ‖a‖ ≤ (ℓ : ℝ) ^ u) : J.Bdd R (t + u) fun z => a * s z :=
  In.mul_left h o l (by simp [← size_add])

theorem of_forall_gt (h : ∀ u > t, J.Bdd R u s) : J.Bdd R t s := In.of_forall_pos fun ε p => by
  simpa only [Bdd, size_add] using h (ε + t) (by simpa)

theorem isClosed : IsClosed {s | J.Bdd R t s} := Spanned.isClosed

theorem norm_le (h : J.Bdd R t s) (m : z ∈ region P R) : ‖s z‖ ≤ (ℓ : ℝ) ^ (t + Fintype.card (Var P) * (R + 1)) := by
  simpa [J.chart_one] using In.size_le h (S := {z}) (q := fun _ _ => 1) (t := t + Fintype.card (Var P) * (R + 1)) (by simp) 1
    (.of_forall fun i f k => by simpa [size_add] using J.jet_le k m)

end Bdd

end

variable {s s' : J.Fun}

@[ext] theorem Fun.ext (h : ∀ z, s z = s' z) : s = s' := DFunLike.ext _ _ h
@[simp] theorem coe_zero : ⇑(0 : J.Fun) = 0 := rfl
@[simp] theorem coe_add (s s' : J.Fun) : ⇑(s + s') = s + s' := rfl
@[simp] theorem coe_neg (s : J.Fun) : ⇑(-s) = -s := rfl
@[simp] theorem coe_sub (s s' : J.Fun) : ⇑(s - s') = s - s' := rfl

@[simp] theorem coe_sum (F : Finset α) (s : α → J.Fun) : ⇑(∑ n ∈ F, s n) = ∑ n ∈ F, ⇑(s n) :=
  map_sum (AddMonoidHom.mk' (fun s : J.Fun => ⇑s) coe_add) s F

@[simp] theorem smul_apply (a : (Bop K)ᵐᵒᵖ) (s : J.Fun) (z) : (a • s) z = s z * a.unop := rfl

def Fun.mk (s : P → Bop K) (h : ∀ R, ∃ t, J.Bdd R t s) : J.Fun := ⟨s, mem_analytic.2 h⟩

@[simp] theorem Fun.coe_mk (s : P → Bop K) (h : ∀ R, ∃ t, J.Bdd R t s) : ⇑(Fun.mk s h) = s := rfl
theorem Fun.exists_bdd (s : J.Fun) (R) : ∃ t, J.Bdd R t s := mem_analytic.1 s.2 R

theorem exists_norm_le_rpow (a : Bop K) : ∃ t : ℝ, ‖a‖ ≤ (ℓ : ℝ) ^ t := let ⟨_, h⟩ := a.exists_divisible; ⟨_, Bop.norm_le_iff.2 h⟩

theorem Off.left_apply (o : J.Off a) (s : J.Fun) (z) : J.left a s z = a * s z := by
  obtain ⟨u, l⟩ := exists_norm_le_rpow a
  revert s z; rw [left]
  exact Classical.epsilon_spec (p := fun Φ : J.End => ∀ s z, Φ s z = a * s z)
    ⟨⟨⟨fun s => .mk _ fun R => let ⟨_, h⟩ := s.exists_bdd R; ⟨_, h.mul_left o l⟩, fun _ _ => Fun.ext fun _ => mul_add ..⟩,
      fun _ _ => Fun.ext fun _ => (mul_assoc ..).symm⟩, fun _ _ => rfl⟩

protected theorem Off.one : J.Off 1 := fun _ => .one_right _
protected theorem Off.zero : J.Off 0 := fun _ => .zero_right _
protected theorem Off.mul (o : J.Off a) (p : J.Off b) : J.Off (a * b) := fun q => (o q).mul_right (p q)
protected theorem Off.add (o : J.Off a) (p : J.Off b) : J.Off (a + b) := fun q => (o q).add_right (p q)

theorem Off.left_mul (o : J.Off a) (p : J.Off b) : J.left (a * b) = J.left a * J.left b := by
  ext : 2; simp [(o.mul p).left_apply, o.left_apply, p.left_apply, mul_assoc]

theorem Off.left_add (o : J.Off a) (p : J.Off b) : J.left (a + b) = J.left a + J.left b := by
  ext : 2; simp [(o.add p).left_apply, o.left_apply, p.left_apply, add_mul]

@[simp] theorem left_one : J.left 1 = 1 := by ext : 2; simp [Off.one.left_apply]
@[simp] theorem left_zero : J.left 0 = 0 := by ext : 2; simp [Off.zero.left_apply]

end Jets

end SteinbergRankThree.Lam

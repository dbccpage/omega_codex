import Gln.GaussianModel.SteinbergRankThree.Lamination.FrameRank.DecayingInterpolation
import Gln.GaussianModel.SteinbergRankThree.Lamination.PoincareSeries.Lemmas
import Gln.GaussianModel.SteinbergRankThree.Lamination.Ordinary.CanonicalBundle
import Gln.GaussianModel.SteinbergRankThree.Lamination.Ordinary.Product

noncomputable section

namespace SteinbergRankThree.Lam.Lists

open GaussianFoundations Maass RankTwoForms Half Function Filter Topology Finset
open scoped NNReal

variable [Datum] {σ : Scale} {I : Type} [Fintype I]

theorem isOper_slash (w : ℝ) (m) : IsOper fun i : σ => slash (expo w i) m :=
  (IsOper.mul_left (IsOper.id.subst (𝕜 := ⊥) (φ := fun z : Hs => m • z) (by is_fn)) (IsFn.isMult_pow (𝕜 := ⊥) (by is_fn) (.expo w)))

theorem slash_inv (n m f) : slash n m (slash n m⁻¹ f) = f := by rw [← slash_mul]; ext; simp [slash]

def pull (w : I → ℝ) (δ : I → Dˣ) (i : σ) (f : (I → Hs) → Cl) (z : I → Hs) : Cl :=
  (∏ b, slash (expo (w b) i) (unitMat (δ b)) 1 (z b)) * f fun b => unitMat (δ b) • z b

def gauge (w : I → ℝ) (i : σ) (z : I → Hs) : ℝ≥0 := ∏ b, canon (z b) ^ expo (w b) i

variable {w : I → ℝ} {i : σ} {𝕜 : Coef} {f : (I → Hs) → Cl}

theorem gauge_pos (z) : 0 < gauge w i z := prod_pos fun _ _ => pow_pos (canon_pos _) _

theorem isFn_pull (h : IsFn 𝕜 f) (δ) : IsFn 𝕜 (pull w δ i f) :=
  (IsFn.prod fun b _ => (isFn_one.slash _ _).comp (isFn_apply b)).mul (h.comp (by is_fn))

theorem nnnorm_pull (δ z) :
    ‖pull w δ i f z‖₊ = ‖f fun b => unitMat (δ b) • z b‖₊ / (gauge w i fun b => unitMat (δ b) • z b) * gauge w i z := by
  simp only [pull, gauge, nnnorm_mul, nnnorm_prod, nnnorm_slash, prod_mul_distrib, prod_div_distrib, Pi.one_apply, nnnorm_one, prod_const_one]; ring

theorem pull_inv (δ) : pull w δ i (pull w δ⁻¹ i f) = f := by
  ext z
  have e (b : I) := congrFun (slash_inv (expo (w b) i) (unitMat (δ b)) 1) (z b)
  simp only [slash, Pi.one_apply, mul_one] at e
  simp only [pull, slash, Pi.one_apply, mul_one, Pi.inv_apply, map_inv, ← mul_assoc, ← prod_mul_distrib, e, prod_const_one, one_mul, inv_smul_smul]

theorem pull_zero (δ) : pull w δ i 0 = 0 := by ext; simp [pull]

theorem pull_mem {δ : I → Dˣ} (h : f ∈ Sec 𝕜 {z | (fun b => (unitMat (δ b))⁻¹ • z b) ∈ region _ 0} (gauge w i)) : pull w δ i f ∈ Integral 𝕜 (region _ 0) := by
  refine ⟨isFn_pull h.1 δ, fun z m => ?_⟩
  rw [nnnorm_pull]
  exact mul_le_one' (div_le_one_of_le₀ (h.2 _ (by simpa using m)) zero_le) (by simp [gauge, canon_of_mem_region (mem_region_pi.1 m _)])

variable [DecidableEq I]

theorem pull_eq (δ) : pull w δ i = onFactors fun b => slash (expo (w b) i) (unitMat (δ b)) :=
  funext fun f => .trans (by ext; simp [pull, slash, outer]) (onFactors_subst _ _ f).symm

theorem isOper_pull (w : I → ℝ) (δ) : IsOper (pull (σ := σ) w δ) := by
  simpa only [← pull_eq] using IsOper.onFactors fun b => isOper_slash (σ := σ) (w b) (unitMat (δ b))

def boxJet (a : I → ℝ) (p : Hs) (i : σ) : ((I → Hs) → Cl) → (I → Hs) → Cl := onFactors fun b => taylorPoly (expo (a b) i) p

theorem isOper_boxJet (a : I → ℝ) (p) : IsOper (boxJet (σ := σ) a p) := .onFactors fun _ => isOper_taylorPoly (.expo _) p

theorem boxJet_zero (a : I → ℝ) (p) : boxJet a p i 0 = 0 :=
  List.foldr_fixed' (b := 0) (f := fun b => onFactor (P := fun _ => Hs) b (taylorPoly (expo (a b) i) p)) (fun b => funext fun z => congrFun (taylorPoly_eq_zero (f := 0).2 (by simp)) _) _

variable {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] (L : Label K (I → Hs) (I → Γ) (I → G)) {κ : Type} [Finite κ]

theorem Interpolates.onto {S : Finset Hs} {A : I → ℝ} (h : Interpolates σ S w A) {δ : κ → I → Dˣ} {Z : κ → Set (I → G)} {a : κ → I → ℝ}
    (m : ∀ k, MeasurableSet (Z k)) (s : ∀ k, Z k ⊆ L.window) (l : ∀ k, a k ≤ A)
    (d : ∀ k k' (γ : I → Γ), (∃ g ∈ Z k, γ • g ∈ Z k') → (∀ b, (δ k b)⁻¹ * (γ b).1⁻¹ * δ k' b ∈ vertexGroup) → k = k' ∧ γ = 1) (u : κ × S → L.Fun) :
    ∃ s ∈ L.sections (.pi fun b => canonical (w b)), ∀ k, L.only (Z k.1) (L.app (boxJet (a k.1) k.2) (L.app (pull w (δ k.1)) s)) =
      L.only (Z k.1) (L.app (boxJet (a k.1) k.2) (u k)) := by
  classical
  obtain ⟨reg, c, p, h⟩ := h
  let B (k) (z : I → Hs) (b) := (unitMat (δ k b))⁻¹ • z b
  let τ (k) (i : σ) (z : I → Hs) := (∏ b, (height (B k z b))⁻¹ ^ expo c i) * gauge w i z
  have keeps := Cocycle.Keeps.pi (H := fun _ : I => G) fun b => keeps_metric (σ := σ) (w b)
  have weight : IsWeight fun (i : σ) (_ : I → G) => gauge w i := IsWeight.pi (H := fun _ : I => G) fun b => (isMetric_metric (w b)).1
  have far : ∀ᶠ i in σ.𝒰, ∀ k z b (R : ℕ), ℓ ^ R ≤ height (B k z b) → τ k i z ≤ size (R * -(c / 2)) i * gauge w i z := by
    filter_upwards [inv_pow_exponent_le_size (s := c) (t := -(c / 2)) (by linarith)] with i e k z b R l
    refine mul_le_mul_left ?_ _
    grw [Fintype.prod_eq_mul_prod_compl b, prod_le_one fun _ _ => pow_le_one' (inv_le_one_of_one_le₀ (one_le_height _)) _, mul_one,
      inv_anti₀ (pow_pos ell_pos R) l, ← size_pow, ← e, ← inv_pow, pow_right_comm]
  have other {k k' z b} (γ : I → Γ) (y : B k' z b ∈ region Hs 0) (n : (δ k b)⁻¹ * (γ b).1⁻¹ * δ k' b ∉ vertexGroup) :
      ℓ ^ 1 ≤ height (B k (γ⁻¹ • z) b) := by
    have e (γ : Γ) (z : Hs) : γ • z = unitMat γ • z := congrArg (· • z) (Units.ext rfl : (Γ.toSL γ).toGL = unitMat γ)
    simpa [B, mul_smul, e] using ell_le_height y n
  have P : (Cocycle.pi fun b => canonical (w b)).Patches (fun k : κ × S => Z k.1) (fun k => {z | B k.1 z ∈ region _ 0}) (fun _ => gauge w)
      (τ ·.1) (c / 2) := by
    have r (k R) : ∃ R', ∀ z, B k z ∈ region _ R → z ∈ region _ R' :=
      (IsFn.exists_mapsTo (𝕜 := ⊥) (φ := fun (z : I → Hs) b => unitMat (δ k b) • z b) (by is_fn) R).imp fun _ h z m => by simpa [B] using h m
    refine ⟨by positivity, fun _ => m _, fun _ => r _ 0, fun k => ?_, fun k => keeps.decays_of_ratio weight ?_ fun t => ?_, fun {γ} k k' n g => ?_⟩
    · obtain ⟨R, r⟩ := r k.1 0
      exact ((IsMetric.pi (H := fun _ : I => G) fun b => isMetric_metric (σ := σ) (w b)).ge R 1).imp fun _ h => h.mono fun _ h z m => h z (r z m)
    · exact .mul (.prod fun b _ => .power ((IsMetric.height (H := I → G) (P := Hs)).inv.comp continuous_id measurable_id (𝕜 := ⊥)
        (φ := (B k.1 · b)) (by is_fn)).1 (.expo c)) weight
    · obtain ⟨R, l⟩ := exists_nat_ge (-t / (c / 2))
      refine (r k.1 R).imp fun _ r _ => far.mono fun i far g z m => ?_
      obtain ⟨b, n⟩ := not_forall.1 (mt (r z ∘ mem_region_pi.2) m.2)
      refine (far _ z b R (le_of_not_ge (mt mem_region_iff_height.2 n))).trans (mul_le_mul_left (size_mono ?_) _)
      linarith [(div_le_iff₀ (half_pos p)).1 l]
    · obtain ⟨b, v⟩ := not_forall.1 fun v => n (d _ _ γ g v).2
      filter_upwards [far, keeps γ] with i far e z y
      grw [far _ _ b 1 (other γ (mem_region_pi.1 y b) v), mul_left_comm, Nat.cast_one, one_mul]
      exact mul_le_mul_right (e 1 z).le _
  have o (k : κ × S) := isOper_boxJet (σ := σ) (a k.1) k.2
  refine (P.onto_of_errors (A := fun k i f => boxJet (a k.1) k.2 i (pull w (δ k.1) i f)) (fun _ => s _) (fun k => (o k).comp (isOper_pull ..))
    (fun k => ?_) (fun k => ?_) fun k => L.app (pull w (δ k.1)⁻¹) (u k)).imp fun s e => ⟨e.1, fun k => ?_⟩
  · exact (Coef.eventually_has _).mono fun 𝕜 m R => (onFactors_le (fun b => .expo (a k.1 b)) _ (mem_region_pi.2 fun _ => reg _ k.2.2) m R).imp
      fun _ h => h.mono fun _ h _ m => h _ (pull_mem m)
  · filter_upwards [h] with 𝕜 h R
    filter_upwards [h, far, eventually_all.2 fun k : κ × S => Flat.onFactors (σ := σ) (fun b => .expo (a k.1 b)) fun _ => k.2.1,
      eventually_all.2 fun k => eventually_all.2 fun b => scaledExponent_mono (σ := σ) (l k b)] with i h far flat l g y
    have : pull w (δ k.1) i g ∈ Integral 𝕜 (region _ 0) := pull_mem y
    obtain ⟨f, b, e⟩ := h fun p => if p = k.2 then ⟨_, this⟩ else 0
    have F (z) : ‖pull w (δ k.1)⁻¹ i f z‖₊ ≤ τ k.1 i z := by
      rw [nnnorm_pull]; refine mul_le_mul_left ((div_le_iff₀' (gauge_pos _)).2 ((b.2 _ trivial).trans ?_)) _
      simp [B, gauge]
    refine ⟨_, ⟨isFn_pull b.1 _, fun z _ => F z⟩, ⟨0, zero_mem _, ?_⟩, fun k' n ⟨g, x, x'⟩ => ?_⟩
    · rw [pull_inv, pull_zero, boxJet_zero, add_zero]
      exact flat k 𝕜 _ _ this.1 (by simpa using (e _ k.2.2).mono (l k.1))
    by_cases! v : ∃ b, (δ k.1 b)⁻¹ * ((1 : I → Γ) b).1⁻¹ * δ k'.1 b ∉ vertexGroup
    · obtain ⟨j, v⟩ := v
      refine ⟨_, ⟨isFn_pull b.1 _, fun z y => (F z).trans ?_⟩, rfl⟩
      simpa using far _ _ j 1 (other 1 (mem_region_pi.1 y j) v)
    · have q := (d _ _ 1 ⟨g, x, by simpa⟩ v).1
      have : k'.2 ≠ k.2 := fun e => n (Prod.ext q.symm e)
      refine ⟨0, zero_mem _, ?_⟩
      rw [q, pull_inv, pull_zero]
      exact flat k' 𝕜 _ 0 isFn_zero (by simpa [this] using (e _ k'.2.2).mono (l k'.1))
  · have x := e.2 k
    have y := L.app_comp (isOper_pull w (δ k.1)) (isOper_pull w (δ k.1)⁻¹)
    simp only [pull_inv, Jets.app_id] at y
    rwa [L.app_comp (o k) (isOper_pull ..), ← Module.End.mul_apply _ (L.app _), mul_assoc, ← y] at x

end SteinbergRankThree.Lam.Lists

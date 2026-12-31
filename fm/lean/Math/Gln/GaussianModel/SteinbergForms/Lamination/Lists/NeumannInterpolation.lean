import Gln.GaussianModel.SteinbergForms.Lamination.Lists.JetInterpolation
import Gln.GaussianModel.SteinbergForms.Lamination.Lists.FundamentalDomain
import Gln.GaussianModel.SteinbergRankThree.Lamination.PoincareSeries.Lemmas

noncomputable section

namespace SteinbergForms.Lam.Lists

open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam Function Filter Topology Finset
open SteinbergRankThree (AdicField)
open scoped NNReal

variable [Datum] {σ : Scale} {I : Type} [Fintype I]

def pullBy (w : I → Width) (δ : I → D'ˣ) (i : σ) : ((I → Hs₂) → Cl) → (I → Hs₂) → Cl := pull (widthExponents w i) (unitMat ∘ δ)

def gauge (w : I → Width) (i : σ) : (I → Hs₂) → ℝ≥0 := wt (widthExponents w i)

variable {w : I → Width} {i : σ} {𝕜 : Coef} {f : (I → Hs₂) → Cl}

theorem gauge_pos (z) : 0 < gauge w i z := wt_pos ..

theorem nnnorm_pull (δ z) : ‖pullBy w δ i f z‖₊ = ‖f fun b => unitMat (δ b) • z b‖₊ / (gauge w i fun b => unitMat (δ b) • z b) * gauge w i z := by
  rw [div_mul_eq_mul_div, eq_div_iff (gauge_pos _).ne', gauge, ← nnnorm_fac _ (unitMat ∘ δ) z, pullBy, pull, nnnorm_mul, mul_left_comm, mul_assoc]; rfl

theorem pull_inv (δ) : pullBy w δ i (pullBy w δ⁻¹ i f) = f := by
  rw [pullBy, pullBy, pull_pull, show unitMat ∘ δ⁻¹ * unitMat ∘ δ = 1 from funext fun _ => by simp, pull_one]

theorem pullBy_zero (δ) : pullBy w δ i 0 = 0 := pull_zero

def back (δ : I → D'ˣ) (z : I → Hs₂) (b : I) : Hs₂ := (unitMat (δ b))⁻¹ • z b

omit [Fintype I] in
theorem back_smul (δ : I → D'ˣ) (z : I → Hs₂) : back δ (fun b => unitMat (δ b) • z b) = z := funext fun b => by rw [back, inv_smul_smul]

theorem pull_mem {δ : I → D'ˣ} (h : f ∈ Sec 𝕜 (back δ ⁻¹' region _ 0) (gauge w i)) : pullBy w δ i f ∈ Sec 𝕜 (region _ 0) 1 := by
  refine ⟨isFn_pull h.1 _ _, fun z m => ?_⟩
  rw [nnnorm_pull]
  exact mul_le_one' (div_le_one_of_le₀ (h.2 _ (by rwa [Set.mem_preimage, back_smul])) zero_le) (wt_eq_one m).le

def vertexDecayWeight (w : I → Width) (c : ℝ) (δ : I → D'ˣ) (i : σ) (z : I → Hs₂) : ℝ≥0 := (∏ b, (height (back δ z b))⁻¹ ^ expo c i) * gauge w i z

variable (σ w) in
theorem vertexDecayWeight_le {c : ℝ} (p : 0 < c) : ∀ᶠ i : σ in σ.𝒰, ∀ δ z b (R : ℕ), ℓ ^ R ≤ height (back δ z b) → vertexDecayWeight w c δ i z ≤ size (R * -(c / 2)) i * gauge w i z := by
  classical
  filter_upwards [inv_pow_exponent_le_size (s := c) (t := -(c / 2)) (by linarith)] with i e k z b R l
  refine mul_le_mul_left ?_ _
  grw [Fintype.prod_eq_mul_prod_compl b, prod_le_one fun _ _ => pow_le_one' (inv_le_one_of_one_le₀ (one_le_height _)) _, mul_one,
    inv_anti₀ (pow_pos ell_pos R) l, ← size_pow, ← e, ← inv_pow, pow_right_comm]

theorem le_height_back {δ δ' : I → D'ˣ} {z b} (γ : I → Γ) (y : z ∈ back δ' ⁻¹' region _ 0) (n : (δ b)⁻¹ * (γ b).1⁻¹ * δ' b ∉ vertexGroup) :
    ℓ ^ 1 ≤ height (back δ (γ⁻¹ • z) b) := by
  refine (pow_one _).trans_le ((ell_le_height (mem_region_pi.1 (Set.mem_preimage.1 y) b) n).trans_eq (congrArg _ ?_))
  rw [back, back, map_mul, map_mul, mul_smul, mul_smul, smul_inv_smul, map_inv, Pi.smul_apply', smul_eq_unitMat]; rfl

theorem patches (w : I → Width) {c : ℝ} (p : 0 < c) {κ : Type} {δ : κ → I → D'ˣ} {Z : κ → Set (I → LeafGroup)} (m : ∀ k, MeasurableSet (Z k))
    (d : ∀ k k' (γ : I → Γ), (∃ g ∈ Z k, γ • g ∈ Z k') → (∀ b, (δ k b)⁻¹ * (γ b).1⁻¹ * δ k' b ∈ vertexGroup) → γ = 1) :
    (Cocycle.pi fun b => canonical (σ := σ) (w b)).Patches Z (fun k => back (δ k) ⁻¹' region _ 0) (fun _ => gauge w) (fun k => vertexDecayWeight w c (δ k)) (c / 2) := by
  have keeps := Cocycle.Keeps.pi (H := fun _ : I => LeafGroup) fun b => keeps_metric (σ := σ) (w b)
  have weight : IsMetric fun (i : σ) (_ : I → LeafGroup) => gauge w i := IsMetric.pi (H := fun _ : I => LeafGroup) fun b => isMetric_metric (w b)
  have r (k R) : ∃ R', ∀ z, back (δ k) z ∈ region _ R → z ∈ region _ R' := ((isFn_pi_smul (𝕜 := ⊥) fun b => unitMat (δ k b)).exists_mapsTo R).imp
    fun _ h z m => Set.mem_of_eq_of_mem (funext fun b => by beta_reduce; rw [Pi.smul_apply', back, smul_inv_smul]) (h m)
  refine ⟨by positivity, m, fun k => (r k 0).imp fun _ h z y => h z (Set.mem_preimage.1 y), fun k => ?_,
    fun k => keeps.decays_of_ratio weight.1 ?_ fun t => ?_, fun {γ} k k' n g => ?_⟩
  · obtain ⟨R, r⟩ := r k 0
    exact (weight.ge R 1).imp fun _ h => h.mono fun _ h z m => h z (r z (Set.mem_preimage.1 m))
  · exact .mul (.prod fun b _ => .power ((IsMetric.height (H := I → LeafGroup) (P := Hs₂)).inv.comp continuous_id measurable_id (𝕜 := ⊥)
      (φ := (back (δ k) · b)) (by unfold back; is_fn)).1 (.expo c)) weight.1
  · obtain ⟨R, l⟩ := exists_nat_ge (-t / (c / 2))
    refine (r k R).imp fun _ r _ => (vertexDecayWeight_le σ w p).mono fun i far g z m => ?_
    obtain ⟨b, n⟩ := not_forall.1 (mt (r z ∘ mem_region_pi.2) m.2)
    refine (far _ z b R (le_of_not_ge (mt mem_region_iff_height.2 n))).trans (mul_le_mul_left (size_mono ?_) _)
    linarith [(div_le_iff₀ (half_pos p)).1 l]
  · obtain ⟨b, v⟩ := not_forall.1 fun v => n (d _ _ γ g v)
    filter_upwards [vertexDecayWeight_le σ w p, keeps γ] with i far e z y
    grw [far _ _ b 1 (le_height_back γ y v), mul_left_comm, Nat.cast_one, one_mul]
    exact mul_le_mul_right (e 1 z).le _

theorem isOper_pullBy (w : I → Width) (δ) : IsOper (pullBy (σ := σ) w δ) := isOper_pull ..

variable [DecidableEq I]

def boxJet (a : I → Finset Width) (p : Hs₂) (i : σ) : ((I → Hs₂) → Cl) → (I → Hs₂) → Cl := expand (piJets fun b => staircaseJets m (a b) i) fun _ => p

theorem isProjection_boxJet (a : I → Finset Width) (p) : IsProjection (boxJet (σ := σ) a p) (∏ b, mass 𝔾 (a b) / m.factorial ^ 2) :=
  (IsShape.pi fun b => isShape_stair 𝔾 (a b)).isProjection _

theorem isOper_boxJet (a : I → Finset Width) (p) : IsOper (boxJet (σ := σ) a p) := (isProjection_boxJet a p).isOper

variable {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] (L : Label K (I → Hs₂) (I → Γ) (I → LeafGroup)) {κ : Type} [Finite κ]

theorem Interpolates.solve {S : Finset Hs₂} {A : I → Width} (h : Interpolates σ S w A) {a : κ → I → Finset Width} (l : ∀ k b, ∀ t ∈ a k b, t ≤ A b) :
    ∃ c > 0, ∀ q ∈ S, ∀ᶠ 𝕜 : Coef in atTop, ∀ᶠ i : σ in σ.𝒰, ∀ δ, ∀ g ∈ Sec 𝕜 (region (I → Hs₂) 0) 1, ∃ f ∈ Sec 𝕜 .univ (vertexDecayWeight w c δ i), ∀ k,
      boxJet (a k) q i (pullBy w δ i f) = boxJet (a k) q i g ∧ ∀ p ∈ S, p ≠ q → boxJet (a k) p i (pullBy w δ i f) = boxJet (a k) p i 0 := by
  classical
  obtain ⟨reg, c, p, h⟩ := h
  refine ⟨c, p, fun q k => ?_⟩
  filter_upwards [h, Coef.eventually_has fun _ : I => q] with 𝕜 h has
  filter_upwards [h, eventually_all.2 fun k => eventually_all.2 fun b => Below.jets (σ := σ) (fun t h => ⟨_, mem_singleton_self _, l k b t h⟩) m] with i h l δ g y
  obtain ⟨f, b, e⟩ := h fun p d => if p = q then ⟨_, y.1.coeff_mem has d, coeff_le_of_zero (B := 1) (mem_region_pi.2 fun _ => reg q k) y d⟩ else 0
  replace e (k p x d) (h : d ∈ piJets fun b => staircaseJets m (a k b) i) := e p x d fun b => by
    simpa only [mem_singleton, exists_eq_left] using mem_staircaseJets.1 (l k b (mem_piJets.1 h b))
  refine ⟨pullBy w δ⁻¹ i f, ⟨isFn_pull b.1 _ _, fun z _ => ?_⟩, fun j => ?_⟩
  · rw [nnnorm_pull]; refine mul_le_mul_left ((div_le_iff₀' (gauge_pos _)).2 ((b.2 _ trivial).trans ?_)) _
    simp [back, gauge]
  rw [pull_inv]
  exact ⟨expand_eq_iff.2 fun d h => by rw [e j q k d h, ite_eq_left rfl], fun p x n => expand_eq_iff.2 fun d h => by simp [e j p x d h, n]⟩

theorem Interpolates.onto {S : Finset Hs₂} {A : I → Width} (h : Interpolates σ S w A) {δ : κ → I → D'ˣ} {Z : κ → Set (I → LeafGroup)} {a : κ → I → Finset Width}
    (m : ∀ k, MeasurableSet (Z k)) (s : ∀ k, Z k ⊆ L.window) (l : ∀ k b, ∀ t ∈ a k b, t ≤ A b)
    (d : ∀ k k' (γ : I → Γ), (∃ g ∈ Z k, γ • g ∈ Z k') → (∀ b, (δ k b)⁻¹ * (γ b).1⁻¹ * δ k' b ∈ vertexGroup) → k = k' ∧ γ = 1) (u : κ × S → L.Fun) :
    ∃ s ∈ L.sections (.pi fun b => canonical (w b)), ∀ k, L.only (Z k.1) (L.app (boxJet (a k.1) k.2) (L.app (pullBy w (δ k.1)) s)) =
      L.only (Z k.1) (L.app (boxJet (a k.1) k.2) (u k)) := by
  have reg := h.1
  obtain ⟨c, p, h⟩ := h.solve l
  have P := patches (σ := σ) w p (δ := fun k : κ × S => δ k.1) (fun k => m k.1) fun _ _ γ g v => (d _ _ γ g v).2
  have o (k : κ × S) := isOper_boxJet (σ := σ) (a k.1) k.2
  refine (P.onto_of_errors (A := fun (k : κ × S) i f => boxJet (a k.1) k.2 i (pullBy w (δ k.1) i f)) (fun _ => s _) (fun k => (o k).comp (isOper_pullBy w (δ k.1)))
    (fun k => ?_) (fun k => ?_) fun k => L.app (pullBy w (δ k.1)⁻¹) (u k)).imp fun s e => ⟨e.1, fun k => ?_⟩
  · exact .of_forall fun 𝕜 R => ((IsShape.pi fun b => isShape_stair (σ := σ) 𝔾 (a k.1 b)).1.le 0 R).imp
      fun _ h => h.mono fun _ h _ m => h _ (mem_region_pi.2 fun _ => reg _ k.2.2) _ _ (pull_mem m)
  · filter_upwards [h _ k.2.2] with 𝕜 h R
    filter_upwards [h, vertexDecayWeight_le σ w p] with i h far g y
    obtain ⟨f, b, e⟩ := h (δ k.1) _ (pull_mem (δ := δ k.1) y)
    refine ⟨f, ⟨b.1, fun z _ => b.2 z trivial⟩, ⟨0, zero_mem _, ?_⟩, fun k' n ⟨g, x, x'⟩ => ?_⟩
    · rw [(e k.1).1, pullBy_zero, boxJet, expand_zero, add_zero]
    obtain v | v := forall_or_exists_not fun b => (δ k.1 b)⁻¹ * ((1 : I → Γ) b).1⁻¹ * δ k'.1 b ∈ vertexGroup
    · have q := (d _ _ 1 ⟨g, x, by rwa [one_smul]⟩ v).1
      exact ⟨0, zero_mem _, by rw [← q, pullBy_zero, (e k.1).2 _ k'.2.2 fun e => n (Prod.ext q.symm (Subtype.ext e))]⟩
    obtain ⟨j, v⟩ := v
    exact ⟨f, ⟨b.1, fun z y => (b.2 z trivial).trans ((far _ _ j 1 (by have := le_height_back 1 y v; rwa [inv_one, one_smul] at this)).trans_eq
      (by rw [Nat.cast_one, one_mul]; rfl))⟩, rfl⟩
  · have x := e.2 k
    have y := L.app_comp (isOper_pullBy w (δ k.1)) (isOper_pullBy w (δ k.1)⁻¹)
    simp only [pull_inv, Jets.app_id] at y
    rwa [L.app_comp (o k) (isOper_pullBy ..), ← Module.End.mul_apply _ (L.app _), mul_assoc, ← y] at x

end SteinbergForms.Lam.Lists

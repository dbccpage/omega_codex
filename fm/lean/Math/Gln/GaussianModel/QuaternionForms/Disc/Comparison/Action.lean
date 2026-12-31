import Gln.GaussianModel.QuaternionForms.Disc.Comparison.ClosedSubmodules

noncomputable section
namespace QuaternionForms.DiscComparison
open GaussianFoundations.Laurent Set Function Filter MulOpposite
open scoped PowerSeries Pointwise

variable {R R' F : Type} [Ring R] [Ring R'] [VField F]

def lower (M : ℕ → ℕ → R) : Row R := ⟨⟨⟨apply M, fun _ _ => by ext; simp [apply, mul_add, Finset.sum_add_distrib]⟩,
    fun _ _ => by ext; simp [apply, Finset.sum_mul, mul_assoc]⟩,
  fun m => (eventually_ge_atTop m).mono fun N l φ h => mem_tail.2 fun i p =>
    Finset.sum_eq_zero (s := .range (i + 1)) (f := fun n => M i n * φ n) fun n q => by rw [mem_tail.1 h n (by grind), mul_zero]⟩

theorem lower_apply (M : ℕ → ℕ → R) : ⇑(lower M) = apply M := rfl
theorem entry_lower (M : ℕ → ℕ → R) (m n) : (lower M).entry m n = if n ≤ m then M m n else 0 := by simp [Row.entry, lower_apply, apply, unit_apply]

theorem lower_mem (M : ℕ → ℕ → R) {φ N} (h : φ ∈ tail N) : lower M φ ∈ tail N :=
  mem_tail.2 fun i p => Finset.sum_eq_zero (s := .range (i + 1)) (f := fun n => M i n * φ n) fun n q => by rw [mem_tail.1 h n (by grind), mul_zero]

namespace Space

variable (U : Space F) {a b : 𝒪 F} {g h g' h' p : 𝔖} {φ : ℕ → 𝒪 F}

def row (a : 𝒪 F) : Row (Const F) := lower (U.act a)

theorem row_add (h : a ⫫ U.sites) (k : b ⫫ U.sites) : U.row (a + b) = U.row a + U.row b := DFunLike.ext _ _ fun _ => funext fun _ => by
  simp [row, lower_apply, apply, U.act_add h k, add_mul, Finset.sum_add_distrib]

theorem row_mul (h : a ⫫ U.sites) (k : b ⫫ U.sites) : U.row (a * b) = U.row a * U.row b := DFunLike.ext _ _ (U.act_mul h k)

theorem row_const {a : Const F} (h : a ⫫ U.sites) : U.row (𝒪.ofConst F a) = toeplitzHom (.C a) :=
  DFunLike.ext _ _ fun _ => funext fun _ => (U.act_const h ..).trans toeplitz_C.symm

theorem row_one : U.row 1 = 1 := by simpa using U.row_const one_apart

theorem row_pow (h : a ⫫ U.sites) (n : ℕ) : U.row (a ^ n) = U.row a ^ n := by
  induction n <;> simp [row_one, pow_succ, U.row_mul (pow_apart h) h, *]

theorem row_copy (h : a ⫫ U.sites) (e : g • U.sites = U.sites) : U.row (g • a) = g • U.row a :=
  Row.ext fun _ _ => by simp [row, entry_lower, U.act_copy h e]

theorem on_eq : U.on a φ = Row.map (𝒪.ofConst F).toRingHom (U.row a) φ :=
  DFunLike.congr_fun (f := lower _) (Row.ext fun _ _ => by simp [row, entry_lower, apply_ite (𝒪.ofConst F)]) φ

theorem on_const {a : Const F} (h : a ⫫ U.sites) (φ m) : U.on (𝒪.ofConst F a) φ m = 𝒪.ofConst F a * φ m := by simp [on_eq, U.row_const h]

theorem on_sum {ι} (s : Finset ι) {a b : ι → 𝒪 F} (h : ∀ i, a i ⫫ U.sites) (k : ∀ i, b i ⫫ U.sites) :
    U.on (∑ i ∈ s, a i * b i) φ = ∑ i ∈ s, U.on (a i) (U.on (b i) φ) := by
  have l i := mul_apart (h i) (k i)
  simp only [on_eq]
  induction s using Finset.cons_induction with
  | empty => simp [show U.row 0 = 0 by simpa using U.row_add zero_apart zero_apart]
  | cons i s m e => simp [U.row_add (l i) (sum_apart fun i _ => l i), U.row_mul (h i) (k i), e]

theorem _root_.QuaternionForms.DiscComparison.inv_smul_apart {α β : Type*} [MulAction 𝔖 α] [MulAction 𝔖 β] {x : α} {y : β} (h : x ⫫ g • y) : g⁻¹ • x ⫫ y := by
  simpa using h.smul g⁻¹

theorem onCopy_sum {ι} (s : Finset ι) {a b : ι → 𝒪 F} (p : ∀ i, a i ⫫ h • U.sites) (k : ∀ i, b i ⫫ h • U.sites) :
    U.onCopy h (∑ i ∈ s, a i * b i) φ = ∑ i ∈ s, U.onCopy h (a i) (U.onCopy h (b i) φ) := by
  simp [onCopy, Finset.smul_sum, U.on_sum s (fun i => inv_smul_apart (p i)) fun i => inv_smul_apart (k i)]

variable {U} {X Y : Set (ℕ → 𝒪 F)}

theorem smul_onCopy (e : p • h • U.sites = h' • U.sites) (k : a ⫫ h • U.sites) : p • U.onCopy h a φ = U.onCopy h' (p • a) (p • φ) := by
  have := U.row_copy (g := h'⁻¹ * p * h) (inv_smul_apart k) (by simp [mul_smul, e])
  simp only [mul_smul, smul_inv_smul] at this
  simp only [onCopy, on_eq, this, ← Row.smul_map, Row.smul_apply, inv_inv, smul_inv_smul, inv_smul_smul]

theorem smul_mem_smul (l : Lies (range U.sites) X) (e : p • g • U.sites = g' • U.sites) (m : φ ∈ g • X) : p • φ ∈ g' • X := by
  rw [← l.congr (g := p * g) (forall_mem_range.2 (Frame.smul_eq_iff.1 e)), mul_smul]; exact smul_mem_smul_set m

theorem smul_subst (l : Lies (range U.sites) X) (e : p • g • U.sites = g' • U.sites) (f : p • h • U.sites = h' • U.sites) :
    p • U.subst g h X = U.subst g' h' X := by
  have k {p g h g' h' : 𝔖} (e : p • g • U.sites = g' • U.sites) (f : p • h • U.sites = h' • U.sites) : p • U.subst g h X ⊆ U.subst g' h' X := by
    rintro _ ⟨_, ⟨φ, m, ψ, a, rfl⟩, rfl⟩
    exact ⟨p • φ, smul_mem_smul l e m, p • ψ, f ▸ a.smul p, funext fun m => smul_onCopy f (a.apply m)⟩
  exact (k e f).antisymm (subset_smul_set_iff.2 (k (by simp [← e]) (by simp [← f])))

theorem smul_tensor (l : Lies (range U.sites) X) (l' : Lies (range U.sites) Y) (e : p • g • U.sites = g' • U.sites)
    (f : p • h • U.sites = h' • U.sites) : p • U.tensor g h X Y = U.tensor g' h' X Y := by
  have k {p g h g' h' : 𝔖} (e : p • g • U.sites = g' • U.sites) (f : p • h • U.sites = h' • U.sites) : p • U.tensor g h X Y ⊆ U.tensor g' h' X Y := by
    rintro _ ⟨_, ⟨φ, m, ψ, n, a, rfl⟩, rfl⟩
    exact ⟨p • φ, smul_mem_smul l e m, p • ψ, smul_mem_smul l' f n, e ▸ f ▸ a.smul p, funext₂ fun m n => smul_mul' p (φ m) (ψ n)⟩
  exact (k e f).antisymm (subset_smul_set_iff.2 (k (by simp [← e]) (by simp [← f])))

end Space

theorem smul_flip (g : 𝔖) (X : Set (ℕ → ℕ → 𝒪 F)) : g • flip '' X = flip '' (g • X) := image_comm fun _ => rfl

theorem Jets.lies {U : Space F} (J : Jets U) : Lies (range U.sites) J.ker := U.sites.lies.of fun g e =>
  (smul_set_subset_iff.2 (J.ker_copy e)).antisymm (subset_smul_set_iff.2 (smul_set_subset_iff.2 (J.ker_copy (inv_smul_eq_iff.2 e.symm))))

end QuaternionForms.DiscComparison

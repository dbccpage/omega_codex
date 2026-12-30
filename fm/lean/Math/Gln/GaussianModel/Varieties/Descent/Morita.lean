import Gln.GaussianModel.Varieties.Descent.Realisation
import Gln.GaussianModel.Varieties.Descent.Acyclic
import Gln.GaussianModel.Varieties.MarkedSpace.Basic
noncomputable section
namespace GaussianVarieties.Descent
open GaussianCohomology Formula GaussianFoundations.Laurent TensorProduct Jets Submodule
open GaussianFoundations (Site)
open scoped Finset
variable {R A V V' ν α σ : Type}

section
variable [Ring R] [LinearOrder σ] (y : σ → R)

def kosMat : Matrix (Finset σ) (Finset σ) R := .of fun T U => ∑ j ∈ U, if U.erase j = T then RamanujanBound.Koszul.sign j U • y j else 0

theorem map_kosMat {N : Type} [Ring N] (φ : R →+* N) (T U) : φ (kosMat y T U) = kosMat (φ <| y ·) T U := by simp [kosMat, apply_ite φ]

theorem kosMat_mem {B : Subring R} (h : ∀ j, y j ∈ B) (T U) : kosMat y T U ∈ B := B.sum_mem fun j _ => by split; exacts [zsmul_mem (h j) _, zero_mem _]

variable [Fintype σ]

theorem kos_eq (c U) : kos (act <| y ·) c U = ∑ T, c T * kosMat y T U := by
  simp only [kos_apply, kosMat, Matrix.of_apply, Finset.mul_sum]
  rw [Finset.sum_comm]; simp [-zsmul_eq_mul]

variable [Norm R] [Neumann R] [AddCommGroup V] [Module R V]

def homology (z : σ → Module.End R V) (X Y : ℕ → Submodule R V) : ℝ :=
  ∑ T : Finset σ, Marked.exc (X #T) (Y #T) - 2 * Marked.exc ((pi .univ (X #·)).map (kos z)) (pi .univ (Y #·))

theorem excess_marked (X Y : Submodule R R) : Marked.exc X Y = exc X Y := relDim_eq_sub_inf.symm

theorem homology_congr {z : σ → Module.End R V} {X Y X' Y' : ℕ → Submodule R V} (h : ∀ k ≤ Fintype.card σ, X k = X' k ∧ Y k = Y' k) : homology z X Y = homology z X' Y' := by
  simp only [homology, h _ (Finset.card_le_univ _)]

theorem homology_bot (z : σ → Module.End R V) (X : ℕ → Submodule R V) [∀ k, FinDim R (X k)] :
    homology z X ⊥ = rdim R (pi .univ fun T : Finset σ => X #T) - 2 * rdim R ((pi .univ (X #·)).map (kos z)) := by
  simp [homology, Marked.excess_of_ge₃, Marked.rdim_submodule_pi_eq_sum]

theorem homology_eq (p q : ℕ → R) : homology (act <| y ·) (R ∙ p ·) (pre ⊥ <| q ·) =
    ∑ T : Finset σ, ‖p #T * q #T‖ - 2 * mrank (.of fun T U => p #T * kosMat y T U * q #U) := by
  refine congrArg₂ (· - 2 * ·) (by simp only [excess_marked, ← relDim_img_eq_relDim_pre, img_span, relDim_bot, realDim_span_singleton]) ?_
  rw [show pi .univ (fun T : Finset σ => pre ⊥ (q #T)) = (LinearMap.piMap fun T => act (q #T)).ker by ext; simp [funext_iff], Marked.exc_ker_eq_rdim_map,
    show pi .univ (fun T : Finset σ => R ∙ p #T) = (LinearMap.piMap fun T => act (M := R) (p #T)).range by ext; simp [funext_iff, Ideal.mem_span_singleton', Classical.skolem],
    ← LinearMap.range_comp, ← LinearMap.range_comp]
  exact congrArg linearMapRealRank (LinearMap.ext fun c => funext fun U => by simp [kos_eq, Matrix.vecMul, dotProduct, Finset.sum_mul, mul_assoc])

theorem acyclic_iff_homology {D : ℕ → Submodule R R} [∀ k, Module.Finite R (D k)] (c : ∀ i j, Commute (y i) (y j)) (r : ∀ j k, ∀ m ∈ D k, m * y j ∈ D (k + 1)) :
    Acyclic (act <| y ·) D ↔ homology (act <| y ·) D ⊥ ≤ 0 := by
  let P : Axial σ R R := ⟨fun | .ofNat k => D k | .negSucc _ => ⊥, (act <| y ·), by rintro j (k | k); exacts [r j k _, by simp +contextual], fun i j => commute_act (c i j)⟩
  have (g : ℤ) : Module.Finite R (P.deg g) := by cases g; exacts [‹∀ k, Module.Finite R (D k)› _, inferInstanceAs (Module.Finite R (⊥ : Submodule R R))]
  have := acyclic_iff P 0
  simp only [Axial.defect, zero_add] at this
  rw [show P.chains 0 = pi .univ (D #·) by simp only [Axial.chains, zero_add]; rfl] at this
  rwa [homology_bot]
end

variable [OpField R] [AddCommGroup V] [Module R V] [AddCommGroup V'] [Module R V']

variable (V) in
structure Unfolds (e : R) (N : ℕ) where
  {ν : Type}
  [fintype : Fintype ν]
  card : Fintype.card ν = N
  Θ : (ν → R) →ₗ[R] V
  eq_zero {x} : (∀ k, x k ∈ R ∙ e) → Θ x = 0 → x = 0

namespace Unfolds
attribute [instance] fintype
variable {e : R} {N : ℕ} (h : Unfolds V e N) {X Y : Submodule R R}

abbrev trans (f : V ≃ₗ[R] V') : Unfolds V' e N := ⟨h.card, f.toLinearMap ∘ₗ h.Θ, fun m z => h.eq_zero m (by simpa using z)⟩

def push (X : Submodule R R) : Submodule R V := (pi .univ fun _ => X).map h.Θ

instance : FinDim R (h.push X) := by unfold push; infer_instance

theorem mem_push {v} : v ∈ h.push X ↔ ∃ x, (∀ k, x k ∈ X) ∧ h.Θ x = v := by simp [push]
theorem push_trans (f : V ≃ₗ[R] V') : (h.trans f).push X = (h.push X).map f.toLinearMap := map_comp ..
@[simp] theorem push_bot : h.push ⊥ = ⊥ := by simp [push]
theorem push_mono (l : X ≤ Y) : h.push X ≤ h.push Y := map_mono (pi_mono fun _ _ => l)

theorem apply_mem (l : X ≤ R ∙ e) {x} (m : ∀ k, x k ∈ R ∙ e) : h.Θ x ∈ h.push X ↔ ∀ k, x k ∈ X := h.mem_push.trans
  ⟨fun ⟨y, a, b⟩ => sub_eq_zero.1 (h.eq_zero (x := y - x) (fun k => sub_mem (l (a k)) (m k)) (by simp [b])) ▸ a, fun a => ⟨x, a, rfl⟩⟩

theorem push_inf (a : X ≤ R ∙ e) (b : Y ≤ R ∙ e) : h.push (X ⊓ Y) = h.push X ⊓ h.push Y := le_antisymm (le_inf (h.push_mono inf_le_left) (h.push_mono inf_le_right)) <| by
  rintro _ ⟨⟨x, m, rfl⟩, k⟩
  exact h.mem_push.2 ⟨x, fun i => ⟨m i trivial, (h.apply_mem b fun i => a (m i trivial)).1 k i⟩, rfl⟩

theorem push_sup : h.push (X ⊔ Y) = h.push X ⊔ h.push Y := le_antisymm (by
  rintro _ ⟨x, m, rfl⟩
  choose a ma b mb e using fun k => mem_sup.1 (m k trivial)
  exact mem_sup.2 ⟨_, h.mem_push.2 ⟨a, ma, rfl⟩, _, h.mem_push.2 ⟨b, mb, rfl⟩, (map_add ..).symm.trans (congrArg _ (funext e))⟩)
  (sup_le (h.push_mono le_sup_left) (h.push_mono le_sup_right))

theorem rdim_push_eq_mul (l : X ≤ R ∙ e) : rdim R (h.push X) = N * rdim R X := by
  rw [push, Marked.realDim_map_eq₂ (A := pi .univ fun _ => X) fun x m => h.eq_zero fun k => l (m k trivial), Marked.rdim_submodule_pi_eq_sum]; simp [h.card]

theorem excess_push₂ (a : X ≤ R ∙ e) (b : Y ≤ R ∙ e) : Marked.exc (h.push X) (h.push Y) = N * exc X Y := by
  rw [Marked.exc, ← h.push_inf a b, h.rdim_push_eq_mul a, h.rdim_push_eq_mul (inf_le_left.trans a), relDim_eq_sub_inf, mul_sub]

theorem homology_push [LinearOrder σ] [Fintype σ] {X Y : ℕ → Submodule R R} (a : ∀ k, X k ≤ R ∙ e) (b : ∀ k, Y k ≤ R ∙ e) {y : σ → R} {z : σ → Module.End R V}
    (top : ∀ j, y j ∈ keeping (R ∙ e)) (same : ∀ j, ∀ n < Fintype.card σ, ∀ x, (∀ k, x k ∈ X n) → z j (h.Θ x) = h.Θ (x · * y j)) :
    homology z (h.push <| X ·) (h.push <| Y ·) = N * homology (act <| y ·) X Y := by
  suffices Marked.exc ((pi .univ (h.push <| X #·)).map (kos z)) (pi .univ (h.push <| Y #·)) = N * Marked.exc ((pi .univ (X #·)).map (kos (act <| y ·))) (pi .univ (Y #·)) by
    simp only [homology, this, h.excess_push₂ (a _) (b _), excess_marked, ← Finset.mul_sum]; ring
  let Θ : (h.ν → Finset σ → R) →ₗ[R] Finset σ → V := .pi fun T => h.Θ ∘ₗ (LinearMap.proj T).compLeft _
  rw [show pi .univ (h.push <| X #·) = (pi .univ fun _ => pi .univ (X #·)).map Θ by
    ext; simp [mem_push, Θ, funext_iff, Classical.skolem, (Equiv.piComm fun (_ : Finset σ) (_ : h.ν) => R).exists_congr_left, forall_and, forall_comm (α := h.ν)]; rfl]
  simp only [Marked.excess_map_eq_excess_comap, ← h.card, ← Marked.excess_pi₂]
  refine congrArg (fun Z : Submodule R _ => _ - rdim R Z) (Submodule.ext fun x => and_congr_right fun m => ?_)
  have e U : kos z (Θ x) U = h.Θ fun k => kos (act <| y ·) (x k) U := by
    simp only [kos_apply, ← Finset.sum_fn, map_sum]
    exact Finset.sum_congr rfl fun j k => (congrArg _ (same j _ ((U.card_erase_lt_of_mem k).trans_le U.card_le_univ) _ (m · trivial _ trivial))).trans (map_zsmul ..).symm
  change (∀ U ∈ Set.univ, kos z (Θ x) U ∈ h.push (Y #U)) ↔ ∀ k ∈ Set.univ, ∀ U ∈ Set.univ, kos (act <| y ·) (x k) U ∈ Y #U
  simp only [e, fun U => h.apply_mem (b #U) (x := fun k => kos (act <| y ·) (x k) U) fun k => by
    rw [kos_apply]; exact sum_mem fun j _ => zsmul_mem (top j _ (a _ (m k trivial _ trivial))) _]
  exact ⟨fun H k _ U m => H U m k, fun H U m k => H k trivial U m⟩
end Unfolds

namespace Real
variable [Algebra Qbar R] [AddCommGroup A] [Module Qbar A] {T : Set Site} {Γ : Submodule Qbar A} {N : ℕ} (r : Real R T Γ N) {c x : R}

def right (c : R) : Module.End R (R ⊗[Qbar] A) := AlgebraTensorModule.map (.mulRight R c) .id

@[simp] theorem right_tmul (a : A) : right c (x ⊗ₜ a) = (x * c) ⊗ₜ a := rfl
@[simp] theorem right_right (t : R ⊗[Qbar] A) : right c (right x t) = right (x * c) t := by induction t <;> simp [*, mul_assoc]

theorem right_mem {t} (m : t ∈ Γ.baseChange R) : right c t ∈ Γ.baseChange R := by
  obtain ⟨t, rfl⟩ := m
  induction t with
  | tmul x a => exact tmul_mem_baseChange_of_mem _ a.2
  | add _ _ a b => simpa only [map_add] using add_mem a b

theorem vector_off (l : Lies Tᶜ c) : r.vector (x * c) = right c (r.vector x) := by simp [vector_apply, fun p => (commute_lies l (r.copies.2 p)).right_comm]

theorem vector_map {f : A →ₗ[Qbar] A} {y} (h : ∀ l, r.slice l y = f (r.slice l x)) : r.vector y = f.baseChange R (r.vector x) :=
  (equivFinsuppOfBasisLeft (Module.Free.chooseBasis Qbar R)).injective <| Finsupp.ext fun i => by
    simpa [vector_apply, slice] using h ((Module.Free.chooseBasis Qbar R).coord i)

private theorem component (x : r.ν → R) (k) : right (r.v k) (∑ j, right (r.u j) (r.vector (x j))) = r.vector (x k) := by
  simp [vector_apply, mul_assoc, r.units.mul, r.copies.absorb, ite_tmul]

abbrev unfolds : Unfolds (R ⊗[Qbar] A) r.top N := ⟨r.card, ∑ k, right (r.u k) ∘ₗ r.vector ∘ₗ .proj k, fun {x} m z => funext fun k => by
  have : x k ∈ r.cond ⊥ := by simp at z; rw [cond_eq, mem_comap, ← component, z]; simp
  exact r.ext ((projects_span r.top_idem).mul (m k)) (zero_mul _) fun l => (r.mem_cond.1 this l).trans (by simp [slice])⟩

theorem unfolds_apply (x : r.ν → R) : r.unfolds.Θ x = ∑ k, right (r.u k) (r.vector (x k)) := LinearMap.sum_apply ..

theorem unfolds_off (l : Lies Tᶜ c) (x : r.ν → R) : r.unfolds.Θ (x · * c) = right c (r.unfolds.Θ x) := by
  rw [r.unfolds_apply, r.unfolds_apply]; simp [r.vector_off l, fun k => (commute_lies l (r.units.1 k)).eq]

theorem unfolds_map {f : A →ₗ[Qbar] A} {x y : r.ν → R} (h : ∀ k l, r.slice l (y k) = f (r.slice l (x k))) : r.unfolds.Θ y = f.baseChange R (r.unfolds.Θ x) := by
  rw [r.unfolds_apply, r.unfolds_apply]; simp only [r.vector_map (h _)]; simp [vector_apply]

theorem push_comap {Y : Submodule R (R ⊗[Qbar] A)} (h : ∀ c, Lies T c → ∀ t ∈ Y, right c t ∈ Y) : r.unfolds.push ((R ∙ r.top) ⊓ Y.comap r.vector) = Γ.baseChange R ⊓ Y := by
  refine le_antisymm ?_ fun t ⟨m, k⟩ => ?_
  · rintro _ ⟨x, m, rfl⟩
    exact r.unfolds_apply x ▸ sum_mem fun k _ => ⟨right_mem (r.vector_apply ▸ sum_mem fun p _ => tmul_mem_baseChange_of_mem _ (r.mem p)), h _ (r.units.1 k) _ (m k trivial).2⟩
  rw [SetLike.mem_coe, ← r.span, baseChange_span, ← Set.range_comp, mem_span_range_iff_exists_fun] at m
  obtain ⟨c, e⟩ := m
  have v j : r.vector ((∑ p, c p * r.v j * r.σ p) * r.top) = right (r.v j) t := by
    simp [← e, vector_apply, mul_assoc, Finset.sum_mul, r.copies.mul, r.units.absorb, smul_tmul', -map_sum, map_sum (right _)]
  refine r.unfolds.mem_push.2 ⟨fun j : r.ν => (∑ p, c p * r.v j * r.σ p) * r.top, fun j => ⟨Ideal.mem_span_singleton'.2 ⟨_, rfl⟩, mem_comap.2 (v j ▸ h _ (r.units.2 j) t k)⟩, ?_⟩
  rw [r.unfolds_apply]; simp only [v, right_right]
  clear * -; induction t <;> simp [*, Finset.sum_add_distrib, ← sum_tmul, ← Finset.mul_sum, r.sum]
end Real
end GaussianVarieties.Descent

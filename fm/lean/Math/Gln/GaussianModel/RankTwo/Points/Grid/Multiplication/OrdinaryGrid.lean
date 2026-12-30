import Gln.GaussianModel.RankTwo.Points.Grid.Multiplication.TaylorProduct
import Mathlib.RingTheory.Nakayama

noncomputable section
namespace RankTwoForms.Points.Grid
open TensorProduct Function Submodule
open Module (finrank End)

scoped notation:70 X:70 " ⊠ " Y:71 => Submodule.map₂ (TensorProduct.mk _ _ _) X Y

variable {n e k : ℕ} {p : RayPrime} {a b : Side n} {V U : Type} [AddCommGroup V] [Module (LocalRingAtPrime p) V] {Z : Fin n → Fin n → Submodule (LocalRingAtPrime p) V}
  [CommRing U] [Algebra (LocalRingAtPrime p) U] {υ ξ : U}

structure IsTimes (k : ℕ) (π : End (LocalRingAtPrime p) (V ⊗[LocalRingAtPrime p] V)) (U Z : Submodule (LocalRingAtPrime p) V) : Prop where
  left : (Z ⊠ ⊤).map π ≤ Z ⊠ ⊤
  right : ∃ γ : End (LocalRingAtPrime p) V, (⊤ ⊠ Z).map π ≤ U.map γ ⊠ U ⊔ Z ⊠ ⊤
  onto : ∃ β : End (LocalRingAtPrime p) V, (((p : ℕ) : LocalRingAtPrime p) ^ k • 1 : End (LocalRingAtPrime p) V).range ⊠ U ≤ (⊤ ⊠ U.map β).map π ⊔ Z ⊠ ⊤

theorem eq_top_of_translates {T : Type} [CommRing T] [Algebra (LocalRingAtPrime p) T] [Module.Finite (LocalRingAtPrime p) U] {d : ℕ} {u ν : T} {M : Submodule T (T ⊗[LocalRingAtPrime p] U)}
    (gen : ∀ X : Submodule (LocalRingAtPrime p) U, (∀ i < k, ∀ j < d, υ ^ i * ξ ^ j ∈ X) → ∀ w, w ∈ X) (nil : IsNilpotent ν)
    (h : ∀ i < k, ∀ j < d, ∃ g ∈ M, algebraMap T _ ν ∣ (algebraMap T _ u + 1 ⊗ₜ υ) ^ i * (1 ⊗ₜ ξ) ^ j - g) : M = ⊤ := by
  refine top_unique <| le_of_le_smul_of_le_jacobson_bot (I := .span {ν}) Module.Finite.fg_top
    ((Ideal.span_singleton_le_iff_mem _).2 (Ideal.radical_le_jacobson nil)) ?_
  set X := M ⊔ Ideal.span {ν} • ⊤
  have one : ∀ w, (1 : T) ⊗ₜ w ∈ X := gen ((X.restrictScalars (LocalRingAtPrime p)).comap (TensorProduct.mk _ T U 1)) fun i l j l' => by
    change (1 : T) ⊗ₜ _ ∈ X
    rw [show (1 : T) ⊗ₜ[LocalRingAtPrime p] (υ ^ i * ξ ^ j) = (algebraMap T _ u + 1 ⊗ₜ υ + algebraMap T _ (-u)) ^ i * (1 ⊗ₜ ξ) ^ j by
      rw [map_neg, add_neg_cancel_comm]; simp, add_pow, Finset.sum_mul]
    refine sum_mem fun m hm => ?_
    obtain ⟨g, mem, f, eq⟩ := h m (by grind) j l'
    convert X.smul_mem ((-u) ^ (i - m) * i.choose m) (add_mem_sup mem (smul_mem_smul (Ideal.mem_span_singleton_self ν) (mem_top (x := f)))) using 1
    simp only [Algebra.smul_def, ← eq, _root_.map_mul, _root_.map_pow, map_natCast]; ring
  rintro g -
  induction g with
  | tmul f w => exact tmul_eq_smul_one_tmul (R := LocalRingAtPrime p) f w ▸ X.smul_mem f (one w)
  | add _ _ h k => exact add_mem h k

namespace Net
variable [Module.Free (LocalRingAtPrime p) V] (N : Net e p a b Z) (c : Fin n)
include N

theorem exists_times_of (basis : Module.Basis (Fin k × Fin b.d) (LocalRingAtPrime p) U) (h : υ ^ k = 0) (h' : (ξ - algebraMap (LocalRingAtPrime p) U (b.pt c)) ^ b.d = 0) (lt : k < a.d)
    (gen : ∀ X : Submodule (LocalRingAtPrime p) U, (∀ i < k, ∀ j < b.d, υ ^ i * ξ ^ j ∈ X) → ∀ w, w ∈ X) {s : U →ₗ[LocalRingAtPrime p] V} {σ : V →ₗ[LocalRingAtPrime p] U} (inv : LeftInverse σ s) :
    ∃ π : End (LocalRingAtPrime p) (V ⊗[LocalRingAtPrime p] V), π.range ≤ ⊤ ⊠ s.range ∧ ∀ r, IsTimes (5 * e) π s.range (Z r c) := by
  have := Module.Finite.of_basis basis
  obtain ⟨π, hπ⟩ := N.exists_taylor c (ξ := ξ) h (by simpa using h') lt.le
  have cover (f : ℕ → ℕ → V) : ∃ β : End (LocalRingAtPrime p) V, ∀ i < k, ∀ j < b.d, f i j ∈ s.range.map β :=
    ⟨basis.constr (LocalRingAtPrime p) (fun x => f x.1 x.2) ∘ₗ σ, fun i l j l' => ⟨_, ⟨basis (⟨i, l⟩, ⟨j, l'⟩), rfl⟩, by rw [LinearMap.comp_apply, inv, basis.constr_basis]⟩⟩
  refine ⟨s.lTensor V ∘ₗ π, (LinearMap.range_comp_le_range ..).trans (by simp [LinearMap.lTensor, range_map]), fun r => ?_⟩
  obtain ⟨G, hπ, ker, pow⟩ := hπ r
  let ev := (N.eval r c).rTensor U
  let values (X : Submodule (LocalRingAtPrime p) (V ⊗[LocalRingAtPrime p] V)) := (X.comap (s.lTensor V)).map ev
  have lift {X z} (h : ev z ∈ values X) : s.lTensor V z ∈ X ⊔ Z r c ⊠ ⊤ := by
    obtain ⟨z', m, h⟩ := h
    obtain ⟨w, h⟩ := (rTensor_exact U (N.eval r c).exact_subtype_ker_map (N.surjective r c) (z - z')).1 (by rw [map_sub, sub_eq_zero]; exact h.symm)
    refine mem_sup.2 ⟨_, m, s.lTensor V (z - z'), ?_, by simp⟩
    rw [← h, ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor]
    exact map₂_le_map₂ (by simp [N.ker_eval]) le_top ((range_map _ s).le ⟨w, rfl⟩)
  refine ⟨?_, ?_, ?_⟩
  · refine map_le_iff_le_comap.2 (map₂_le.2 fun v m v' _ => (bot_sup_eq (Z r c ⊠ ⊤)).le (lift ?_))
    rw [mk_apply, hπ, (N.ker_eval r c).ge m]; simp
  · set w := N.u r c - a.pt r
    choose f hf using fun i j => N.surjective r c (w ^ (a.d - k + i) * N.x r c ^ j)
    refine (cover f).imp fun γ hγ => map_le_iff_le_comap.2 (map₂_le.2 fun v _ v' m => lift ?_)
    let X := (s.range.map γ).map (N.eval r c)
    have mem (g) : w ^ (a.d - k) * g ∈ X := by
      obtain ⟨g, rfl⟩ := (N.iso r c).surjective g
      refine Jet.tensor_mem (U := X.comap (.mulLeft _ (w ^ (a.d - k)))) (N.iso r c).toAlgHom (fun i _ j l => ?_) g
      change _ * (N.iso r c _ ^ i * N.iso r c _ ^ j) ∈ X
      rw [N.iso_u, N.iso_x, show N.u r c = w + a.pt r by simp [w], add_pow, Finset.sum_mul, Finset.mul_sum]
      refine sum_mem fun m _ => ?_
      have : w ^ (a.d - k + m) * N.x r c ^ j ∈ X := (lt_or_ge m k).elim (fun h => ⟨_, hγ m h j l, hf ..⟩) fun h => by
        rw [pow_eq_zero_of_le (by omega) (N.u_pow r c)]; simp
      convert nsmul_mem this (a.pt r ^ (i - m) * i.choose m) using 1; simp only [nsmul_eq_mul, pow_add]; push_cast; ring
    obtain ⟨g, h⟩ := ker v' m
    rw [mk_apply, hπ, h, ← Algebra.smul_def, smul_comm]
    induction ((p : ℕ) ^ (4 * e) * N.t r c ^ e * N.eval r c v) • g with
    | tmul g y => obtain ⟨v, m, h⟩ := mem g; exact ⟨v ⊗ₜ y, apply_mem_map₂ (TensorProduct.mk _ V V) m ⟨y, rfl⟩, congrArg (· ⊗ₜ y) h⟩
    | add _ _ h k => rw [smul_add]; exact add_mem h k
  · choose f hf using pow
    refine (cover f).imp fun β hβ => map₂_le.2 ?_
    rintro _ ⟨v, rfl⟩ _ ⟨w, rfl⟩
    have top := eq_top_of_translates (u := N.u r c) (M := span (N.T r c) (G '' s.range.map β)) gen (IsNilpotent.pow_of_pos ⟨_, N.u_pow r c⟩ (n := a.d - k) (by omega))
      fun i l j l' => ⟨_, subset_span ⟨_, hβ i l j l', rfl⟩, hf i j⟩
    have mem (g) (m : g ∈ span (N.T r c) (G '' s.range.map β)) (f : N.T r c) :
        ((p : ℕ) ^ (4 * e) * N.t r c ^ e * f) • g ∈ values ((⊤ ⊠ s.range.map β).map (s.lTensor V ∘ₗ π)) := by
      induction m using span_induction generalizing f with
      | mem _ m =>
        obtain ⟨v', m, rfl⟩ := m; obtain ⟨v, rfl⟩ := N.surjective r c f
        exact ⟨_, ⟨v ⊗ₜ v', apply_mem_map₂ (TensorProduct.mk _ V V) trivial m, rfl⟩, hπ ..⟩
      | zero => simp
      | add _ _ _ _ h k => rw [smul_add]; exact add_mem (h f) (k f)
      | smul _ _ _ h => rw [smul_smul, mul_assoc]; exact h _
    refine lift (z := (((p : ℕ) : LocalRingAtPrime p) ^ (5 * e) • v) ⊗ₜ w) ?_
    convert mem (N.eval r c v ⊗ₜ w) (top.ge trivial) ((N.u r c ^ a.ℓ - N.x r c ^ b.ℓ) ^ e) using 1
    rw [mul_assoc, ← mul_pow, N.t_mul, smul_tmul', LinearMap.rTensor_tmul, map_smul, Algebra.smul_def]; congr 1; simp; ring

theorem exists_times (lt : k < a.d) : ∃ q : {q : End (LocalRingAtPrime p) V // q * q = q}, finrank (LocalRingAtPrime p) q.1.range = k * b.d ∧
    ∃ π : End (LocalRingAtPrime p) (V ⊗[LocalRingAtPrime p] V), π.range ≤ ⊤ ⊠ q.1.range ∧ ∀ r, IsTimes (5 * e) π q.1.range (Z r c) := by
  obtain ⟨σ, o⟩ := exists_surjective (R := LocalRingAtPrime p) (V := N.T c c) (T := Jet p 0 k ⊗[LocalRingAtPrime p] Jet p (b.pt c) b.d) (by simpa using Nat.mul_le_mul_right _ lt.le)
  obtain ⟨s, inv : LeftInverse (σ ∘ₗ N.eval c c) s⟩ := exists_factor (a := .id) (b := σ ∘ₗ N.eval c c) fun w _ => o.comp (N.surjective c c) w
  refine ⟨⟨s ∘ₗ σ ∘ₗ N.eval c c, LinearMap.ext fun _ => congrArg s (inv _)⟩, ?_⟩
  rw [LinearMap.range_comp_of_range_eq_top s (f := σ ∘ₗ N.eval c c) (LinearMap.range_eq_top.2 (o.comp (N.surjective c c))), LinearMap.finrank_range_of_inj inv.injective]
  exact ⟨by simp, N.exists_times_of c (υ := Jet.var .. ⊗ₜ 1) (ξ := Algebra.TensorProduct.includeRight (Jet.var ..))
    (.tensorProduct (Module.finBasisOfFinrankEq _ _ Jet.finrank_eq) (Module.finBasisOfFinrankEq _ _ Jet.finrank_eq))
    (by simp [show Jet.var p 0 k ^ k = 0 by simpa using Jet.var_pow (p := p) (c := 0)]) (Jet.map_var_pow _) lt
    (fun _ => Jet.tensor_mem (.id ..)) inv⟩

end Net
end RankTwoForms.Points.Grid

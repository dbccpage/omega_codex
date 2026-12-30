import Gln.Results.Clauses.EtaleCohomology.SmoothProper.DirectSummandSteps
import Mathlib.Order.KonigLemma

set_option autoImplicit false

noncomputable section

open Function MainClauses.ArithmeticGeometry.Mixed

namespace MainClauses.ArithmeticGeometry.Proper

namespace Limit

theorem map_smul {ℓ : ℕ} [Fact ℓ.Prime] {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module ℤ_[ℓ] M] [Module ℤ_[ℓ] N] [Finite M]
    (r : M →+ N) (a : ℤ_[ℓ]) (y : M) : r (a • y) = a • r y := by
  have hc : (Nat.card M : ℤ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  obtain ⟨n, hn⟩ := PadicInt.ideal_eq_span_pow_p (Ideal.span_singleton_eq_bot.not.2 hc)
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 (hn ▸ PadicInt.appr_spec n a)
  rw [eq_sub_iff_add_eq.1 hb |>.symm]
  simp only [add_smul, mul_smul, Nat.cast_smul_eq_nsmul, ← map_nsmul, card_nsmul_eq_zero', smul_zero, map_zero, zero_add]

theorem finite_hom {R M N : Type} [CommRing R] [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N] [Module.Finite R M] [Finite N] :
    Finite (M →ₗ[R] N) := by
  obtain ⟨k, v, hv⟩ := Module.Finite.exists_fin (R := R) (M := M)
  exact Finite.of_injective (fun s i => s (v i)) fun s s' h => LinearMap.ext_on_range hv (congrFun h)

theorem mem_lim {G : Type} {ℓ : ℕ} [Fact ℓ.Prime] {A : Tower G ℓ} {x : ∀ n, A.M n} : x ∈ A.lim ↔ ∀ n m (h : m ≤ n), A.red h (x n) = x m := by
  simp only [Tower.lim, Submodule.mem_iInf]
  rfl

end Limit

theorem limit (T : TowerLimitLaws) : St_Limit := fun G ℓ _ A B u hu hB _ hr => by
  choose r hr hg using hr
  let P := fun n (s : B.lim →ₗ[ℤ_[ℓ]] A.M n) =>
    (∀ x, s (A.limMap B u x) = x.1 n) ∧ ∀ g y, s (B.limMap B (B.act g) y) = A.act g n (s y)
  have : ∀ n, Finite {s // P n s} := fun n => by
    have := hB n
    have : Finite (A.M n) := Finite.of_injective _ (LeftInverse.injective (hr n))
    have := Limit.finite_hom (R := ℤ_[ℓ]) (M := B.lim) (N := A.M n)
    infer_instance
  have : ∀ n, Nonempty {s // P n s} := fun n =>
    have := hB n
    ⟨⟨⟨⟨fun y => r n (y.1 n), fun _ _ => map_add (r n) _ _⟩, fun a y => Limit.map_smul (r n) a (y.1 n)⟩,
      fun x => (congrArg (r n) ((T G ℓ).apply hu x n)).trans (hr n _),
      fun g y => (congrArg (r n) ((T G ℓ).act hu.right g y n)).trans (hg n g _)⟩⟩
  obtain ⟨s, hs⟩ := exists_seq_forall_proj_of_forall_finite (α := fun n => {s // P n s})
    (fun {i j} h s => ⟨A.red h ∘ₗ s.1, fun x => (congrArg (A.red h) (s.2.1 x)).trans (Limit.mem_lim.1 x.2 j i h),
      fun g y => (congrArg (A.red h) (s.2.2 g y)).trans (hu.left.act g h _)⟩)
    (fun i s => Subtype.ext (LinearMap.ext fun y => hu.left.refl i _))
    (fun i j k h h' s => Subtype.ext (LinearMap.ext fun y => hu.left.trans h' h _)) fun _ _ => Set.toFinite _
  let t : B.lim →ₗ[ℤ_[ℓ]] A.lim := (LinearMap.pi fun n => (s n).1).codRestrict A.lim fun y =>
    Limit.mem_lim.2 fun n m h => LinearMap.congr_fun (congrArg Subtype.val (hs h)) y
  refine ⟨t.baseChange ℚ_[ℓ], fun g x => ?_, ?_⟩
  · have h : t ∘ₗ B.limMap B (B.act g) = A.limMap A (A.act g) ∘ₗ t :=
      LinearMap.ext fun y => Subtype.ext (funext fun n => ((s n).2.2 g y).trans ((T G ℓ).act hu.left g (t y) n).symm)
    have h' := congrArg (LinearMap.baseChange ℚ_[ℓ]) h
    rw [LinearMap.baseChange_comp, LinearMap.baseChange_comp] at h'
    exact LinearMap.congr_fun h' x
  · have h : t ∘ₗ A.limMap B u = .id := LinearMap.ext fun x => Subtype.ext (funext fun n => (s n).2.1 x)
    have h' := congrArg (LinearMap.baseChange ℚ_[ℓ]) h
    rw [LinearMap.baseChange_comp, LinearMap.baseChange_id] at h'
    exact h'

end MainClauses.ArithmeticGeometry.Proper

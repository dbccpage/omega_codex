import Gln.GaussianModel.Ramanujan.FormalSchemes.Defs
import Gln.GaussianModel.Ramanujan.FormalSchemes.Periodic.TameFrobenius

namespace RamanujanBound.Formal
open TensorProduct

namespace Periodic

variable {R O : Type} [Ring R] [CommRing O] {p d : ℕ} [pr : Fact p.Prime] [CharP O p] {y : Fin d → O}

theorem exists_components (hy : IsPBasis p y) : ∃ κ : (Fin d → Fin p) → O →+ O, (∀ c, ∑ α, κ α c ^ p * ∏ i, y i ^ (α i : ℕ) = c) ∧
    ∀ α f c, κ α (f ^ p * c) = f * κ α c := by
  unfold IsPBasis at hy
  let e : ((Fin d → Fin p) → O) ≃+ O := ⟨.ofBijective _ hy, by simp [add_pow_char, add_mul, Finset.sum_add_distrib]⟩
  refine ⟨fun α => .mk' (e.symm · α) (by simp), e.apply_symm_apply, fun α f => e.surjective.forall.2 fun c => ?_⟩
  have : f ^ p * e c = e (f • c) := by simp [e, Finset.mul_sum, mul_pow, mul_assoc]
  simp [this]

theorem component_mul {κ : O →+ O} (h : ∀ f c, κ (f ^ p * c) = f * κ c) (w x : R ⊗[ℤ] O) :
    κ.toIntLinearMap.lTensor R (frob p R O w * x) = w * κ.toIntLinearMap.lTensor R x ∧
      κ.toIntLinearMap.lTensor R (x * frob p R O w) = κ.toIntLinearMap.lTensor R x * w := by
  induction w with
  | add _ _ a b => simp only [map_add, mul_add, add_mul, a, b, and_self]
  | tmul r f => induction x with
    | add _ _ a b => simp only [map_add, mul_add, add_mul, a, b, and_self]
    | tmul s c => simp [mul_comm c, h, mul_comm f]

theorem exists_inner [IsRankRing R] [IsDomain O] [IsNoetherianRing O] (hy : IsPBasis p y) (hp : (p : R) = 0) {w a b : R ⊗[ℤ] O}
    (h : w = b * frob p R O w * a) : ∃ x, w * x * w = w := by
  obtain ⟨K, _, φ, inj, den⟩ : ∃ (K : Type) (_ : Field K) (φ : O →+* K), Function.Injective φ ∧ ∀ f, ∃ c n, φ c ≠ 0 ∧ φ c * f = φ n :=
    ⟨FractionRing O, inferInstance, algebraMap _ _, IsFractionRing.injective _ _, fun f =>
      let ⟨⟨n, c⟩, e⟩ := IsLocalization.surj (nonZeroDivisors O) f; ⟨c, n, by simp, by rwa [mul_comm]⟩⟩
  have : CharP K p := charP_of_injective_ringHom inj p
  obtain ⟨X, e⟩ := tame K hp (lift R φ w) (lift R φ a) (lift R φ b) (by simpa only [map_mul, lift_frob] using congrArg (lift R φ) h)
  rw [← lift_frob] at e
  generalize hW : frob p R O w = W at e h
  have e' (z) := congrArg (· * z) e
  simp only [mul_assoc] at e e'
  have iff (c x) : w * x * w = scalar R c * w ↔ W * (a * x * b) * W = scalar R c * W := by
    refine ⟨fun k => lift_injective R p inj ?_, fun k => ?_⟩
    · have := congrArg (fun z => lift R φ (W * a) * X * lift R φ z * X * lift R φ (b * W)) k
      simpa only [h, map_mul, lift_scalar, mul_assoc, e, e', (commute_scalar (R := R) (φ c) _).left_comm] using this
    · simpa only [h, mul_assoc, (commute_scalar (R := R) c _).left_comm] using congrArg (b * · * a) k
  let I : Ideal O :=
    { carrier := {c | ∃ x, w * x * w = scalar R c * w}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := fun ⟨x, e⟩ ⟨x', e'⟩ => ⟨x + x', by simp only [map_add, mul_add, add_mul, e, e']⟩
      smul_mem' := fun f c ⟨x, e⟩ => ⟨scalar R f * x, by rw [(commute_scalar f _).left_comm, mul_assoc, e]; simp [mul_assoc]⟩ }
  obtain ⟨κ, sum, lin⟩ := exists_components hy
  have idem : I * I = I := le_antisymm Ideal.mul_le_left fun c ⟨x, k⟩ => sum c ▸ sum_mem fun α _ => by
    have m : κ α c ∈ I := ⟨(κ α).toIntLinearMap.lTensor R (a * x * b), by
      have := congrArg ((κ α).toIntLinearMap.lTensor R) ((iff c x).1 k)
      rwa [← hW, (component_mul (lin α) ..).2, (component_mul (lin α) ..).2, (component_mul (lin α) ..).1] at this⟩
    exact Ideal.mul_mem_right _ _ (sq I ▸ Ideal.pow_le_pow_right pr.out.two_le (Ideal.pow_mem_pow m p))
  obtain z | t := (I.isIdempotentElem_iff_eq_bot_or_top (IsNoetherian.noetherian I)).1 idem
  · obtain ⟨c, x, n, k⟩ := exists_denominator φ den X
    have : c ∈ I := ⟨x, (iff c x).2 (lift_injective R p inj (by
      simp only [map_mul, k, lift_scalar, mul_assoc, (commute_scalar (R := R) (φ c) _).left_comm, e]))⟩
    exact (n (by rw [Ideal.mem_bot.1 (z.le this), map_zero])).elim
  · obtain ⟨x, k⟩ := I.eq_top_iff_one.1 t
    exact ⟨x, by simpa using k⟩

end Periodic

theorem exists_inner_inverse (k : Type) {R O ι κ : Type} [Field k] {p d : ℕ} [Fact p.Prime] [CharP k p] [IsLocallyFinite k p] [Ring R] [IsRankRing R]
    [CommRing O] [IsDomain O] [CharP O p] [Algebra k O] [Algebra.FiniteType k O] {y : Fin d → O} (hy : IsPBasis p y) (hp : (p : R) = 0)
    [Fintype ι] [Fintype κ] {w : Matrix ι κ (R ⊗[ℤ] O)} {b : Matrix ι ι (R ⊗[ℤ] O)} {a : Matrix κ κ (R ⊗[ℤ] O)}
    (h : w = b * w.map (frob p R O) * a) : ∃ x : Matrix κ ι (R ⊗[ℤ] O), w * x * w = w := by
  classical
  have := Algebra.FiniteType.isNoetherianRing k O
  obtain ⟨S, _, _, hp, e, c⟩ := Periodic.exists_element O (ι ⊕ κ) hp
  obtain ⟨x, k⟩ := Periodic.exists_inner hy hp (w := e (.fromBlocks 0 w 0 0)) (a := e (.fromBlocks 0 0 0 a)) (b := e (.fromBlocks b 0 0 0))
    (by simp [← c, ← map_mul, Matrix.fromBlocks_map, Matrix.fromBlocks_multiply, ← h])
  obtain ⟨x, rfl⟩ := e.surjective x
  rw [← map_mul, ← map_mul, e.injective.eq_iff, ← x.fromBlocks_toBlocks] at k
  exact ⟨x.toBlocks₂₁, by simpa [Matrix.fromBlocks_multiply] using k⟩

end RamanujanBound.Formal

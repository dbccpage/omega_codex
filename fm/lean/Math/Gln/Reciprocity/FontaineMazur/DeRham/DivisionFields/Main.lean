import Gln.Reciprocity.FontaineMazur.DeRham.DivisionFields.Defs
import Gln.Reciprocity.FontaineMazur.DeRham.Kummer.Weights
import Gln.Reciprocity.FontaineMazur.DeRham.DivisionFields.Cyclotomic
import Gln.Reciprocity.FontaineMazur.DeRham.Loss.Global
import Gln.Reciprocity.FontaineMazur.DeRham.Noise.CostProperties

open FontaineMazurTheory.Traces.Galois

namespace FontaineMazurTheory.DeRham

theorem exists_setting {Ω m : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω] [Fintype m] [DecidableEq m]
    {ℓ r first w : ℕ} [Fact ℓ.Prime] {ρ : Gal(Ω/ℚ) →* Matrix (Fin r) (Fin r) ℤ_[ℓ]} {τ : Gal(Ω/ℚ) →* Matrix m m ℤ_[ℓ]}
    (hρ : Continuous ρ) (unramified : UnramifiedFrom first ρ.ker) (lt : ℓ < first) (hτ : Continuous τ) (hw : 0 < w)
    (weights : Kummer.WeightsIn w τ) (ι : Type) [Fintype ι] : ∃ c, ∀ n, Nonempty (Setting ρ τ ι first w c n) := by
  have prime : ℓ.Prime := Fact.out
  obtain ⟨k, a, C, hk, ha, compares⟩ := exists_compares hτ hw weights
  obtain ⟨C₂, -, fields⟩ := exists_divisionField hρ unramified
  choose F _ _ _ _ ker ramified different level using fields
  obtain ⟨Λ, G, V, _, models, all, loss, lines, losses⟩ := Cyclotomic.exists_ground prime F
  obtain ⟨C₁, tate⟩ := losses.exists_hasTate ι w
  refine ⟨⟨k, a, hk, ha, C₁, Real.log ℓ * (k ^ 2 + |C|), C₂⟩, fun n => ?_⟩
  obtain ⟨σ, D⟩ := all n
  refine ⟨{ F := F n, ker_le := (ker n).le, ramified_lt := ramified n, 𝔡 := Transfer.discrExponent (F n) ℓ, Δ := _,
            different_nonneg := Transfer.discrExponent_nonneg _ ℓ, discr_le_different := different n, discr_le_level := level n,
            Λ, G, P := V.primes, V := (V.field σ).galois, Q := D.Q, L := D.L, curves := D.curves, cyclotomic := loss,
            hasTate := tate, compares := ?_ }⟩
  intro A _ _ act f onto killed equivariant
  have lift : Function.Surjective (restrict Ω (F n)) := AlgEquiv.restrictNormalHom_surjective Ω
  have one : ∀ v, act 1 v = v := onto.forall.2 fun v => by simpa only [map_one, Matrix.one_mulVec] using equivariant 1 v
  have mul : ∀ g h v, act (g * h) v = act g (act h v) := lift.forall₂.2 fun g h => onto.forall.2 fun v => by
    rw [← map_mul, equivariant, equivariant, equivariant, map_mul, Matrix.mulVec_mulVec]
  have add : ∀ g u v, act g (u + v) = act g u + act g v := lift.forall.2 fun g => onto.forall₂.2 fun u v => by
    rw [← map_add, equivariant, equivariant, equivariant, Matrix.mulVec_add, map_add]
  let _ : DistribMulAction Gal((F n)/ℚ) A :=
    { smul g := act g, one_smul := one, mul_smul := mul, smul_add := add, smul_zero g := (AddMonoidHom.mk' (act g) (add g)).map_zero }
  have e : act = MulAction.toPermHom Gal((F n)/ℚ) A := funext fun g => Equiv.ext fun _ => rfl
  have := TruncatedTateFiltrationsNoise.compares_of_loss (V := A) (N := ℓ ^ (n + a)) (w := w) (k := k) (C := C) (loss := loss) D.L fun M _ cop => by
    obtain ⟨F', _, _, _, _, σ', D', eq⟩ := losses (ℓ ^ (n + a) * M)
    rw [eq]
    exact compares lines D D' ((Nat.coprime_pow_left_iff (by omega) _ _).1 cop) f onto killed equivariant
  rwa [← e, V.primes.size_eq prime] at this

end FontaineMazurTheory.DeRham

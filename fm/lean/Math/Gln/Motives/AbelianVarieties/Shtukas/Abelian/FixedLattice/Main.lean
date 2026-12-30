import Gln.Motives.AbelianVarieties.Shtukas.Abelian.FixedLattice.Vectors
import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Statement

noncomputable section
namespace ShtukaTheory.Abelian.Fixed
open Filter Shtuka TensorProduct Matrix Reference

theorem exists_character {ℓ : ℕ} [Fact ℓ.Prime] (V : WeightOne ℓ) (g : ℕ) :
    ∃ (n : ℕ) (ι : V.O ⊗[ℤ_[ℓ]] Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ_[ℓ] →ₐ[ℤ_[ℓ]] Matrix (Fin n) (Fin n) ℚ_[ℓ]),
      ∀ x, (ι x).trace = V.tr ((change V.O (1 : GL (HomologyBasisIndex g) ℤ_[ℓ])).symm x).trace := by
  refine ⟨_, ((compAlgEquiv (HomologyBasisIndex g) (Fin V.d) ℚ_[ℓ] ℤ_[ℓ]).trans (reindexAlgEquiv _ _ (Fintype.equivFin _))).toAlgHom.comp <|
    V.toMatrices.mapMatrix.comp (change V.O 1).symm.toAlgHom, fun x => ?_⟩
  obtain ⟨x, rfl⟩ := (change V.O (1 : GL (HomologyBasisIndex g) ℤ_[ℓ])).surjective x
  rw [V.coe_tr, Matrix.trace, ← (Fintype.equivFin _).sum_comp, Fintype.sum_prod_type, Matrix.trace.eq_1 (AlgEquiv.symm _ _),
    map_sum, trace_sum]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by simp; rfl

variable [Chebotarev] {M : Moduli 2} {V : WeightOne 2} {e : Qbar →+* ℂ} (D : Data M V e)

def motive (a : D.primes) : Positive.Motive where
  O := V.O ⊗[ℤ_[2]] Matrix (HomologyBasisIndex (8 * D.h)) (HomologyBasisIndex (8 * D.h)) ℤ_[2]
  V := (D.A a).rep
  tr := Reference.trace V _
  small _ := (D.along (fun _ => a) (.const _)).rep.small
  character := by
    obtain ⟨n, ι, h⟩ := exists_character V (8 * D.h)
    exact ⟨n, ι, fun x => by rw [h, ← trace_change 1, AlgEquiv.apply_symm_apply]⟩
  d := dagger V _
  d_d := dagger_dagger
  d_mul := dagger_mul
  tr_d := trace_dagger
  scalar _ h := ⟨_, mul_dagger _ h⟩
  frob v p n m := by
    rw [mul_dagger _ m, cyc_frob (AlgebraicPrime.isFrob_frob p) (V.lt_p₀.trans_le ((D.A a).large n).2.2).ne',
      ← Algebra.algebraMap_eq_smul_one, map_pow, map_natCast]
  traces := by
    obtain ⟨C, h⟩ := (D.along (I := naturals) (fun _ => a) (.const _)).rep.frob
    obtain ⟨_, h⟩ := h.exists
    exact ⟨C, fun v p l n m => (h v p l n m).2.imp fun u k => ⟨k.1, by simpa using k.2⟩⟩

omit [Chebotarev] in
theorem positiveAt {W : HeightedPlaceSystem} {m : Positive.Motive} (h : m.IsPositive W) {v : AlgebraicPrime} (p : v.p.Prime) (n : v.p ∉ m.V.S)
    (f : v.frob ∈ m.V.G) : PositiveAt W m.tr m.d m.V v := fun I x q c vec s e => by
  have s₁ := AlgebraicPrime.isFrob_frob p
  have s₂ : v.IsFrob (Spot.of v).frob := by simpa only [Spot.prime_of₂] using (Spot.of v).isFrob p
  refine h I (.of v) x q ⟨p, n, (m.V.isFrob_mem n s₁ s₂).1 f, m.V.isFrob_eq n s₁ s₂ f ▸ c, ?_, s, e⟩
  filter_upwards [HeightedPlaceSystem.nearly_anchored (W := W) (I := I) (H := fun _ => m.V.G) (.of_forall fun _ => m.V.isOpen_G)
    fun _ => .of v] with ω k
  exact vec ⟨⟨.of_forall fun _ => p, .of_forall fun _ => n, .const _⟩, .of_forall fun _ => f, k.mono fun _ => And.right,
    k.mono fun i k => by rw [Preworld.prime_eq_mover_smul k.1, Spot.prime_of₂]⟩ (.const 0)

theorem fixed [StateTheory] [ElementFunctorNoiseTheory] [HeightAverageLaws] {W : HeightedPlaceSystem} [W.HasShtukas] [W.HasSpeed] (hM : M.Pairing)
    (pos : ∀ m : Positive.Motive, m.IsPositive W) {I : Index} {a : I → D.primes} (ha : I.HasSize (fun i => (D.v (a i)).p) 1)
    (t : D.Traces W a) : D.Fixed W a :=
  fixed_of_positiveAt D hM (fun a => positiveAt (pos (motive D a)) (D.isPrime a) (D.good a) (D.frob a)) ha t

end ShtukaTheory.Abelian.Fixed

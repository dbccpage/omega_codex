import Gln.GaussianModel.Foundations.Motives.Arithmetic.Angles

noncomputable section
namespace GaussianFoundations.Motives
open Polynomial Filter
open scoped Kronecker

namespace Arithmetic

theorem eq_of_power_sums {K : Type*} [Field K] [CharZero K] {s t : Multiset K} (h : ∀ k : ℕ, (s.map (· ^ k)).sum = (t.map (· ^ k)).sum) : s = t := by
  classical
  have e (P : K[X]) : (s.map (P.eval ·)).sum = (t.map (P.eval ·)).sum := by
    induction P using Polynomial.induction_on' <;> simp_all [Multiset.sum_map_mul_left]
  ext a
  let P := ∏ b ∈ (s + t).toFinset.erase a, (X - C b)
  have c (u) (l : u ≤ s + t) : (u.map (P.eval ·)).sum = u.count a • P.eval a := Multiset.sum_map_eq_nsmul_single a fun b n m =>
    (eval_prod ..).trans (Finset.prod_eq_zero (Finset.mem_erase.2 ⟨n, Multiset.mem_toFinset.2 (Multiset.mem_of_le l m)⟩) (by simp))
  have n : P.eval a ≠ 0 := (eval_prod ..).trans_ne (Finset.prod_ne_zero_iff.2 fun b m => by simpa [sub_eq_zero] using (Finset.ne_of_mem_erase m).symm)
  simpa [c, n] using e P

variable {R : Type*} [CommRing R] {n r : ℕ}

def tensor : Matrix (Fin n) (Fin n) R × Matrix (Fin r) (Fin r) R →* Matrix (Fin (n * r)) (Fin (n * r)) R where
  toFun A := (A.1 ⊗ₖ A.2).reindex finProdFinEquiv finProdFinEquiv
  map_one' := by simp
  map_mul' A B := by simp [Matrix.mul_kronecker_mul]

theorem trace_tensor (A : Matrix (Fin n) (Fin n) R) (B : Matrix (Fin r) (Fin r) R) (k : ℕ) : (tensor (A, B) ^ k).trace = (A ^ k).trace * (B ^ k).trace := by
  rw [← map_pow, ← Matrix.trace_kronecker]; exact finProdFinEquiv.symm.sum_comp ((A ^ k) ⊗ₖ (B ^ k)).diag

theorem exists_regular (G : Type) [Group G] [Finite G] : ∃ n > 0, ∃ π : G →* Matrix (Fin n) (Fin n) ℤ, ∀ g ≠ 1, (π g).trace = 0 := by
  classical
  let b := (MonoidAlgebra.basis G ℤ).reindex (Finite.equivFin G)
  refine ⟨_, Nat.card_pos, (Algebra.leftMulMatrix b).toMonoidHom.comp (MonoidAlgebra.of ℤ G), fun g n => ?_⟩
  simp [Matrix.trace, Algebra.leftMulMatrix_eq_repr_mul, b]
  simp [MonoidAlgebra.basis, n]

end Arithmetic

namespace System
open Arithmetic
variable {ℓ r n : ℕ} [Fact ℓ.Prime] (S : System ℓ r)

theorem exists_tensor (E : IntermediateField ℚ Qbar) [NumberField E] [IsGalois ℚ E] (π : Gal(E/ℚ) →* Matrix (Fin n) (Fin n) ℤ) :
    ∃ S' : System ℓ (n * r), S'.β = S.β ∧ ∀ p, S.Good p → inertia p ≤ E.fixingSubgroup →
      S'.Good p ∧ ∀ σ, IsFrobMod p σ → ∀ k, S'.intTrace p k = (π (GalQ.res E σ) ^ k).trace * S.intTrace p k := by
  let π' := (Int.castRingHom ℚ_[ℓ]).mapMatrix.toMonoidHom.comp π
  have c : Continuous (π' ∘ GalQ.res E) := continuous_of_discreteTopology.comp (InfiniteGalois.restrictNormalHom_continuous E)
  let ρ : GalQ →ₜ* Matrix _ _ ℚ_[ℓ] := ⟨tensor.comp ((π'.comp (GalQ.res E)).prod S.ρ.toMonoidHom),
    continuous_matrix fun _ _ => (c.matrix_elem _ _).mul (S.ρ.continuous.matrix_elem _ _)⟩
  have hρ (σ) : ρ σ = tensor (π' (GalQ.res E σ), S.ρ σ) := rfl
  have t {p σ} (h : S.Good p) (m : IsFrobMod p σ) (k : ℕ) : (ρ σ ^ k).trace = ((π (GalQ.res E σ) ^ k).trace * S.intTrace p k : ℤ) := by
    rw [hρ, trace_tensor, ← map_pow S.ρ, h.trace_pow m, ← map_pow, ← map_pow π]
    generalize GalQ.res E σ ^ k = g
    simp [π', Matrix.trace]
  have : ∀ p, S.Good p → inertia p ≤ E.fixingSubgroup → ∃ χ, IsPureAt ρ S.β p χ := fun p h u => by
    obtain ⟨τ, f⟩ := exists_isFrobenius h.prime
    obtain ⟨A, e⟩ := exists_companion h.monic
    have a (k) : (A ^ k).trace = S.intTrace p k := Int.cast_injective (α := ℂ) (by rw [intTrace, cast_powerSum ℂ h.monic]; simpa [e] using trace_pow ℂ A k)
    refine ⟨(tensor (π (GalQ.res E τ), A)).charpoly, h.prime, fun i => ?_, fun {σ} m => ?_, fun z m => ?_⟩
    · rw [hρ, h.unramified i, (GalQ.res_eq_one E).2 (u i.mem), map_one]; exact map_one tensor
    · have := eq_of_power_sums (s := (ρ σ).charpoly.aroots (PadicAlgCl ℓ)) (t := (tensor (π (GalQ.res E τ), A)).charpoly.aroots _) fun k => by
        obtain ⟨g, c⟩ := (π.map_isConj (m.mod.isConj (GalQ.res E) (E.restrictNormalHom_ker ▸ u) h.prime f.mod)).pow k
        rw [← trace_pow, ← trace_pow, t h m.mod, trace_tensor, a, (Units.eq_mul_inv_iff_mul_eq g).2 c.eq.symm, Matrix.trace_units_conj]; simp
      apply Polynomial.map_injective _ (algebraMap _ (PadicAlgCl ℓ)).injective
      rw [Polynomial.map_map, RingHom.ext_int (.comp _ _) (algebraMap ℤ _), (IsAlgClosed.splits _).eq_prod_roots_of_monic ((ρ σ).charpoly_monic.map _),
        ← aroots_def, this, ← (IsAlgClosed.splits _).eq_prod_roots_of_monic ((Matrix.charpoly_monic _).map _)]
    · have := eq_of_power_sums (s := ((tensor (π (GalQ.res E τ), A)).charpoly.aroots ℂ).map (· ^ Nat.card Gal(E/ℚ)))
          (t := n • ((S.χ p).aroots ℂ).map (· ^ Nat.card Gal(E/ℚ))) fun k => by
        simp only [Multiset.map_nsmul, Multiset.map_map, Function.comp_def, ← pow_mul, Multiset.sum_nsmul]
        rw [← trace_pow, ← cast_powerSum ℂ h.monic, trace_tensor, a, ← map_pow, pow_mul, pow_card_eq_one']; simp [intTrace]
      obtain ⟨w, m, e⟩ := Multiset.mem_map.1 (Multiset.mem_of_mem_nsmul (this ▸ Multiset.mem_map_of_mem _ m))
      rw [← h.norm_root w m, ← pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (Nat.card_pos (α := Gal(E/ℚ))).ne', ← norm_pow, ← e, norm_pow]
  choose! χ g using this
  refine ⟨⟨ρ, S.β, χ, (S.pure.and (eventually_inertia_le E)).mono fun p h hp => g p (h.1 hp) (h.2 hp)⟩, rfl, fun p h u =>
    (and_iff_left_of_imp fun h' σ m k => Int.cast_injective (α := ℚ_[ℓ]) ?_).2 (g p h u)⟩
  rw [← Good.trace_pow h' m, ← t h m, map_pow]

theorem exists_split (E : IntermediateField ℚ Qbar) [FiniteDimensional ℚ E] : ∃ n > 0, ∃ S' : System ℓ (n * r), S'.β = S.β ∧
    ∀ᶠ p : ℕ in atTop, p.Prime → S.Good p ∧ S'.Good p ∧
      ∀ k, S'.trace p k = 0 ∨ S'.trace p k = n * S.trace p k ∧ ∀ σ, IsFrobMod p σ → σ ^ k ∈ E.fixingSubgroup := by
  obtain ⟨E', _, _, l⟩ := GalQ.exists_field (E.fixingSubgroup_isOpen.mem_nhds (one_mem _))
  obtain ⟨n, n0, π, z⟩ := exists_regular Gal(E'/ℚ)
  obtain ⟨S', b, g⟩ := S.exists_tensor E' π
  refine ⟨n, n0, S', b, ?_⟩
  filter_upwards [S.pure, eventually_inertia_le E'] with p h u hp
  obtain ⟨h', t⟩ := g p (h hp) (u hp)
  refine ⟨h hp, h', fun k => or_iff_not_imp_left.2 fun n => ?_⟩
  have o (σ) (m : IsFrobMod p σ) : GalQ.res E' σ ^ k = 1 := by_contra fun c => n (by simp [h'.trace_eq, t σ m, ← map_pow π, z _ c, -map_pow])
  obtain ⟨τ, f⟩ := exists_isFrobenius hp
  refine ⟨?_, fun σ m => l ((GalQ.res_eq_one E').1 ((map_pow ..).trans (o σ m)))⟩
  rw [h'.trace_eq, Good.trace_eq (h hp), t τ f.mod, ← map_pow, o τ f.mod, b]; simp [mul_div_assoc]

end System
end GaussianFoundations.Motives

import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.Duality.KroneckerAdeles
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.FullAdeles
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.LocalPlaces

namespace SteinbergRankThree

open NumberField GaussianFoundations.Ideles
open _root_.Automorphic.Tate (rat)
open scoped MatrixGroups

variable [Datum]

theorem Kronecker.exists_reducedTrace_mul_eq_sum_coords (b : Fin 9 → E) : ∃ c : D, (∀ y : Addr, ∑ i, algebraMap E _ (b i) * Alg.coords y i = trd (y * addr c)) ∧ (c = 0 → b = 0) := by
  choose c e using Alg.exists_repr_eq
  have k (y : Addr) : ∑ i, algebraMap E _ (b i) * Alg.coords y i = trd (y * addr (∑ i, b i • c i)) := by
    simp [Alg.coords_apply, e, Finset.mul_sum, Alg.of_smul]
  exact ⟨_, k, fun z => funext fun i => by simpa [z, Pi.single_apply] using k (Alg.coords.symm (Pi.single i 1))⟩

theorem denseRange_triple {h : Addr} (n : h ∉ Set.range addr) : DenseRange fun a : D × D => (addr a.1 + addr a.2 * h, matL a.1, matL a.2) := by
  let P (j : Fin 2) : (Fin 2 × Fin 9 → Adele E) →ₗ[Adele E] Full := Alg.coords.symm.toLinearMap ∘ₗ .funLeft _ _ (j, ·)
  have c (j) : Continuous (P j) := Alg.coords.symm.continuous.comp (continuous_pi fun _ => continuous_apply _)
  have s (x : Fin 2 → Full) (j) : P j (fun i => Alg.coords (x i.1) i.2) = x j := Alg.coords.symm_apply_apply (x j)
  have r (a j) : P j (rat a) = Alg.of _ (basisD.equivFun.symm fun i => a (j, i)) :=
    Alg.coords.symm_apply_eq.2 <| funext fun i => by rw [Alg.coord_of, ← basisD.equivFun_apply, LinearEquiv.apply_symm_apply]; rfl
  clear_value P
  let φ : _ →+ Addr × M3 ℚ_[ℓ] × M3 ℚ_[ℓ] := .mk' (fun x => (Full.addr (P 0 x) + Full.addr (P 1 x) * h, Full.mat (P 0 x), Full.mat (P 1 x)))
    fun x y => by simp only [map_add, add_mul, add_add_add_comm, Prod.mk_add_mk]
  refine (Kronecker.denseRange φ (by simp only [φ, AddMonoidHom.mk'_apply]; fun_prop) (Function.Surjective.denseRange fun x => ?_) fun b k => ?_).mono ?_
  · exact ⟨fun i => Alg.coords (![Full.equiv.symm (x.1, x.2.1), Full.equiv.symm (0, x.2.2)] i.1) i.2, by simp [φ, s]⟩
  · choose d e z using fun j => Kronecker.exists_reducedTrace_mul_eq_sum_coords fun i => b (j, i)
    have t (y) : trd ((h * addr (d 0) - addr (d 1)) * y) = 0 := by
      have := congrArg (Away.proj lam) <|
        k (fun i => Alg.coords (![Full.equiv.symm (y * h, 0), Full.equiv.symm (-y, 0)] i.1) i.2) fun r => by simp [φ, s]
      rw [reducedTrace_comm]
      simp only [dotProduct, Fintype.sum_prod_type, map_sum, map_mul, Automorphic.Tate.rat_apply, Away.proj_algebraMap, ← Full.coords_addr, e] at this
      simpa [mul_add, mul_assoc, sub_eq_add_neg] using this
    have t := sub_eq_zero.1 (Alg.eq_zero_of_reducedTrace fun _ => t _)
    have z₀ : d 0 = 0 := by_contra fun k => n ⟨d 1 * (d 0)⁻¹, by rw [map_mul, ← t, mul_assoc, ← map_mul]; simp [k]⟩
    have z₁ : d 1 = 0 := by simpa [z₀] using t.symm
    exact funext fun i => congrFun (z i.1 (Fin.forall_fin_two (p := fun j => d j = 0) |>.2 ⟨z₀, z₁⟩ _)) i.2
  · rintro _ ⟨a, rfl⟩
    simp only [φ, AddMonoidHom.mk'_apply, r, Full.addr_of, Full.mat_of]
    exact ⟨(_, _), rfl⟩

theorem Kronecker.exists_ne_lam : ∃ v, v ≠ lam := by
  by_contra! h
  have k (p : ℕ) (P : p.Prime) : (p : 𝓞 E) ∈ lam.asIdeal := by
    obtain ⟨I, m, i⟩ := exists_max_ideal_of_mem_nonunits (a := (p : 𝓞 E)) fun u => P.ne_one <| by
      simpa [Int.isUnit_iff_natAbs_eq] using IsUnit.of_map (algebraMap ℤ (𝓞 E)) (p : ℤ) (by simpa using u)
    exact h ⟨I, m.isPrime, fun e => P.ne_zero (by simpa [e] using i)⟩ ▸ i
  exact lam.asIdeal.one_notMem (by convert sub_mem (k 3 Nat.prime_three) (k 2 Nat.prime_two); norm_num)

theorem exists_conj_notMem {h : Addr} (n : ∀ e : E, h ≠ addr (algebraMap E D e)) : ∃ g : G, g.1.1 * h * (g.1⁻¹ : Addrˣ) ∉ Set.range addr := by
  by_contra! k
  obtain ⟨d, rfl⟩ : ∃ d, addr d = h := by simpa using k 1
  obtain ⟨v, l⟩ := Kronecker.exists_ne_lam
  obtain ⟨w⟩ : Nonempty (InfinitePlace E) := inferInstance
  let ρ := (realSplit w).mat.comp addr
  have c (m : SL(3, ℝ)) : Commute m.1 (ρ d) := by
    obtain ⟨d', e⟩ := k (G.real fun _ => m)
    rw [Units.eq_mul_inv_iff_mul_eq] at e
    obtain rfl : d' = d := (Alg.of (v.adicCompletion E)).injective (by simpa using congrArg (Addr.fin v l) e)
    have : (realSplit w).mat (G.real fun _ => m).1.1 = m.1 := congrArg (fun g => (g w).1) (G.realPart_real fun _ => m)
    simpa [this, ρ, commute_iff_eq] using congrArg (realSplit w).mat e.symm
  obtain ⟨r, e⟩ := Matrix.mem_range_scalar_of_commute_transvectionStruct fun t => c ⟨t.toMatrix, t.det⟩
  obtain ⟨a, rfl⟩ := (Algebra.IsCentral.mem_center_iff E (x := d)).1 <| Subalgebra.mem_center_iff.2 fun x => ρ.injective <| by
    rw [map_mul, map_mul, ← e]; exact (Matrix.scalar_commute r (.all _) _).symm
  exact n a rfl

end SteinbergRankThree

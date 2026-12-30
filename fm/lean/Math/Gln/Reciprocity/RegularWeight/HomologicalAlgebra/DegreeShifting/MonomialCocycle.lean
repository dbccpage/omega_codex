import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.DegreeShifting.HeckeActionStatements
import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.MultilinearCocycle
open CategoryTheory groupCohomology
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace ResidueScalarsMonomialCocycle

def residueScalar (T : Type) [CommRing T] (n : ℕ) (c : ZMod n) : T := ((c.val : ℕ) : T)

theorem nsmul_mod {V : Type} [AddCommGroup V] {n : ℕ} (h : ∀ v : V, n • v = 0) (m : ℕ) (v : V) :
    (m % n) • v = m • v := by
  conv_rhs => rw [← Nat.mod_add_div m n]
  rw [add_nsmul, mul_nsmul', h, add_zero]

theorem via {T V : Type} [CommRing T] [AddCommGroup V] [Module T V] {n : ℕ} [NeZero n] (h1 : 1 < n)
    (h : ∀ v : V, n • v = 0) : Via (residueScalar T n) V := by
  refine ⟨fun x => ?_, fun a b x => ⟨?_, ?_⟩⟩
  · have : Fact (1 < n) := ⟨h1⟩
    simp [residueScalar, ZMod.val_one]
  · simp only [residueScalar, Nat.cast_smul_eq_nsmul, ZMod.val_add, nsmul_mod h, add_nsmul]
  · simp only [residueScalar, Nat.cast_smul_eq_nsmul, ZMod.val_mul, nsmul_mod h, mul_nsmul']

theorem kill_quot (S : Type) [CommRing S] (p k : ℕ) (x : quotientByPow S p k) : (p ^ k) • x = 0 := by
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [← map_nsmul]
  exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 ⟨s, by simp [nsmul_eq_mul]⟩)

theorem kill_fn {S T 𝒢 : Type} [CommRing S] [CommRing T] [Algebra S T] [Group 𝒢] {L : ArithmeticGroupCohomology.Level S 𝒢} (a : L.Act T)
    (p k : ℕ) (v : ArithmeticGroupCohomology.Fn a (quotientByPow S p k)) : (p ^ k) • v = 0 :=
  ArithmeticGroupCohomology.Fn.ext fun g => kill_quot S p k (v.val g)

theorem headProd_succ {Γ : Type} [Group Γ] {n : ℕ} (γ : Fin (n + 1) → Γ) (j : ℕ) :
    ArithmeticGroupCohomology.headProd γ (j + 1) = γ 0 * ArithmeticGroupCohomology.headProd (fun i : Fin n => γ i.succ) j := by
  simp [ArithmeticGroupCohomology.headProd, List.ofFn_succ]

theorem headProd_split {Γ : Type} [Group Γ] {n N : ℕ} (h : n = N + 1) (γ : Fin n → Γ) (j : ℕ) :
    ArithmeticGroupCohomology.headProd γ (j + 1) = γ (Fin.cast h.symm 0) * ArithmeticGroupCohomology.headProd (fun i : Fin N => γ (Fin.cast h.symm i.succ)) j := by
  subst h; exact headProd_succ γ j

theorem headProd_zero {Γ : Type} [Group Γ] {n : ℕ} (γ : Fin n → Γ) : ArithmeticGroupCohomology.headProd γ 0 = 1 := by
  simp [ArithmeticGroupCohomology.headProd]

theorem mono_succ {Γ Λ : Type} [CommRing Λ] {R b : ℕ} (y : Γ → Fin R → Λ) (e : Fin (b + 1) → Fin R)
    (g : Fin (b + 1) → Γ) : mono y e g = y (g 0) (e 0) * mono y (fun j => e j.succ) (fun j => g j.succ) := by
  simp only [mono]; exact Fin.prod_univ_succ _

theorem headProd_cast {Γ : Type} [Group Γ] {m n : ℕ} (h : m = n) (γ : Fin n → Γ) (j : ℕ) :
    ArithmeticGroupCohomology.headProd (fun i : Fin m => γ (Fin.cast h i)) j = ArithmeticGroupCohomology.headProd γ j := by
  subst h; rfl

theorem cocycles_eq {T Γ : Type} [CommRing T] [Group Γ] (M : Rep.{0} T Γ) {n : ℕ} (w w' : cocycles M n)
    (h : ∀ γ, (iCocycles M n w : (Fin n → Γ) → M.V) γ = (iCocycles M n w' : (Fin n → Γ) → M.V) γ) : w = w' :=
  (ModuleCat.mono_iff_injective (iCocycles M n)).1 inferInstance (funext h)

theorem shift {T Γ : Type} [CommRing T] [Group Γ] (M : Rep.{0} T Γ) {m n : ℕ} (h : m = n) (t : T)
    (w : cocycles M m) (w' : cocycles M n)
    (hw : ∀ γ : Fin n → Γ, (iCocycles M n w' : (Fin n → Γ) → M.V) γ =
      (iCocycles M m w : (Fin m → Γ) → M.V) fun i => γ (Fin.cast h i))
    (h0 : t • groupCohomology.π M m w = 0) : t • groupCohomology.π M n w' = 0 := by
  subst h
  rw [cocycles_eq M w' w hw]
  exact h0

theorem isCocycle_monomial {Λ Γ : Type} [CommRing Λ] [Group Γ] {R b : ℕ} (y : Γ → Fin R → Λ)
    (hy : ∀ g h, y (g * h) = y g + y h) (e : Fin b → Fin R) :
    ArithmeticGroupCohomology.IsCoc (Rep.trivial Λ Γ Λ) b (mono y e) := by
  have h := ArithmeticGroupCohomology.InitialProductCocycle.isCocycle_multilinear_translates (Rep.trivial Λ Γ Λ) (Representation.trivial Λ Γ (Fin R → Λ)) y
    (fun g h => by simp [hy]) ((MultilinearMap.mkPiAlgebra Λ (Fin b) Λ).compLinearMap fun j => LinearMap.proj (e j))
    (fun g v => by simp)
  have e' : (fun γ : Fin b → Γ => ((MultilinearMap.mkPiAlgebra Λ (Fin b) Λ).compLinearMap
      fun j => LinearMap.proj (e j)) fun j =>
      Representation.trivial Λ Γ (Fin R → Λ) (ArithmeticGroupCohomology.headProd γ j) (y (γ j))) = mono y e := by
    funext γ
    simp [mono]
  rwa [e'] at h

end ResidueScalarsMonomialCocycle
end WeightedShifting

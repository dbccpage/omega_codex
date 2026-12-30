import Gln.GaussianModel.Ramanujan.Variety.Smooth.Frobenius.PowerBases

noncomputable section
namespace RamanujanBound.Tube
open MvPolynomial
variable {k S T σ : Type} [CommRing k] [CommRing S] [CommRing T] [Algebra k S] [Algebra k T] (Q : ℕ) (c : σ → S)

def Roots : Type := MvPolynomial σ S ⧸ Ideal.span (.range fun i => X i ^ Q - C (c i))

namespace Roots

instance instCommRing : CommRing (Roots Q c) := inferInstanceAs (CommRing (_ ⧸ _))
instance instAlgebra : Algebra k (Roots Q c) := inferInstanceAs (Algebra k (_ ⧸ _))
instance instIsScalarTower : IsScalarTower k S (Roots Q c) := .of_algebraMap_eq fun _ => rfl

def mk : MvPolynomial σ S →ₐ[S] Roots Q c := Ideal.Quotient.mkₐ S _

def Y (i : σ) : Roots Q c := mk Q c (X i)

variable {Q c}

theorem mk_surjective : Function.Surjective (mk Q c) := Ideal.Quotient.mk_surjective

instance [Finite σ] [Algebra.FiniteType k S] : Algebra.FiniteType k (Roots Q c) :=
  .of_surjective ((mk Q c).restrictScalars k) mk_surjective

@[simp] theorem mk_X (i : σ) : mk Q c (X i) = Y Q c i := rfl

@[simp] theorem Y_pow (i : σ) : Y Q c i ^ Q = algebraMap S _ (c i) :=
  (map_pow (mk Q c) ..).symm.trans (Ideal.Quotient.eq.2 (Ideal.subset_span ⟨i, rfl⟩))

@[elab_as_elim] theorem ind {P : Roots Q c → Prop} (const : ∀ s, P (algebraMap S _ s)) (add : ∀ x y, P x → P y → P (x + y))
    (mul : ∀ x i, P x → P (x * Y Q c i)) (x) : P x := by
  obtain ⟨x, rfl⟩ := mk_surjective x
  induction x using MvPolynomial.induction_on with
  | C s => exact const s
  | add x y h h' => simpa using add _ _ h h'
  | mul_X x i h => simpa using mul _ i h

def lift (g : S →ₐ[k] T) (y : σ → T) (h : ∀ i, y i ^ Q = g (c i)) : Roots Q c →ₐ[k] T :=
  Ideal.Quotient.liftₐ _ (aevalTower g y) fun _ m => (Ideal.span_le (I := RingHom.ker (aevalTower g y))).2
    (Set.range_subset_iff.2 fun i => by simp [h]) m

@[simp] theorem lift_Y (g : S →ₐ[k] T) (y h) (i : σ) : lift g y h (Y Q c i) = y i := aevalTower_X ..

@[simp] theorem lift_algebraMap (g : S →ₐ[k] T) (y h) (s : S) : lift g y h (algebraMap S (Roots Q c) s) = g s := aevalTower_C ..

def map (g : S →ₐ[k] T) (c' : σ → T) (h : ∀ i, g (c i) = c' i) : Roots Q c →ₐ[k] Roots Q c' :=
  lift ((IsScalarTower.toAlgHom k T _).comp g) (Y Q c') (by simp [h])

@[simp] theorem map_Y (g : S →ₐ[k] T) (c' h) (i : σ) : map g c' h (Y Q c i) = Y Q c' i := lift_Y ..

@[simp] theorem map_algebraMap (g : S →ₐ[k] T) (c' h) (s : S) : map g c' h (algebraMap S (Roots Q c) s) = algebraMap T _ (g s) :=
  lift_algebraMap ..

theorem map_surjective {g : S →ₐ[k] T} (s : Function.Surjective g) {c' h} : Function.Surjective (map (Q := Q) (c := c) g c' h) := fun x =>
  show x ∈ (map g c' h).range from
    ind (s.forall.2 fun _ => ⟨_, map_algebraMap ..⟩) (fun _ _ => add_mem) (fun _ _ m => mul_mem m ⟨_, map_Y ..⟩) x

theorem exists_pow [H : AddPow (Roots Q c) Q] (x : Roots Q c) : ∃ s, algebraMap S _ s = x ^ Q :=
  ind (fun s => ⟨s ^ Q, by simp⟩) (fun x y ⟨s, e⟩ ⟨t, f⟩ => ⟨s + t, by simp [H.add, e, f]⟩) (fun x i ⟨s, e⟩ => ⟨s * c i, by simp [mul_pow, e]⟩) x

variable [Fintype σ] [NeZero Q]

theorem mk_monomial (m : σ →₀ ℕ) (s : S) :
    mk Q c (monomial m s) = (s * ∏ i, c i ^ (m i / Q)) • smallMonomial (Y Q c) fun i => Fin.ofNat Q (m i) := by
  simp only [monomial_eq, map_mul, algHom_C, Finsupp.prod_pow, map_prod, map_pow, mk_X, Algebra.smul_def, smallMonomial, mul_assoc,
    ← Finset.prod_mul_distrib, ← Y_pow, ← pow_mul, ← pow_add, Fin.val_ofNat, Nat.div_add_mod]

theorem independent : LinearIndependent S (smallMonomial (Q := Q) (Y Q c)) := by
  classical
  let κ : MvPolynomial σ S →ₗ[S] (σ → Fin Q) →₀ S :=
    (basisMonomials σ S).constr S fun m => .single (fun i => Fin.ofNat Q (m i)) (∏ i, c i ^ (m i / Q))
  have e (m) : κ (monomial m 1) = .single (fun i => Fin.ofNat Q (m i)) (∏ i, c i ^ (m i / Q)) := (basisMonomials σ S).constr_basis ..
  have z (i) : κ ∘ₗ .mulRight S (X i ^ Q - C (c i) : MvPolynomial σ S) = 0 := (basisMonomials σ S).ext fun m => by
    simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, coe_basisMonomials, LinearMap.zero_apply]
    rw [mul_sub, ← monomial_add_single, mul_comm, C_mul', map_sub, map_smul, e, e, sub_eq_zero, Finsupp.smul_single]
    congr 1
    · ext j
      by_cases h : i = j <;> simp [h]
    · rw [smul_eq_mul, ← Fintype.prod_ite_eq i c, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      by_cases h : i = j <;> simp [h, NeZero.pos, pow_succ']
  have z (f) (h : mk Q c f = 0) : κ f = 0 := by
    obtain ⟨u, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 (Ideal.Quotient.eq_zero_iff_mem.1 h)
    rw [map_sum]
    exact Finset.sum_eq_zero fun i _ => LinearMap.congr_fun (z i) (u i)
  let v (α : σ → Fin Q) : MvPolynomial σ S := monomial (Finsupp.equivFunOnFinite.symm fun i => α i) 1
  have s (a : Fin Q) : a / Q = 0 := Nat.div_eq_of_lt a.2
  refine linearIndependent_iff.2 fun l h => ?_
  refine (show (l.sum fun α s => Finsupp.single (fun i => α i) s) = l from l.sum_single).symm.trans ?_
  simpa [Finsupp.linearCombination_apply, map_finsuppSum, v, e, s] using z (Finsupp.linearCombination S v l)
    (by simpa [Finsupp.linearCombination_apply, map_finsuppSum, v, mk_monomial, s] using h)

variable (Q c) in
def basis : Module.Basis (σ → Fin Q) S (Roots Q c) := .mk independent fun x _ => by
  obtain ⟨x, rfl⟩ := mk_surjective x
  rw [x.as_sum, map_sum]
  exact sum_mem fun m _ => mk_monomial (Q := Q) (c := c) .. ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

theorem basis_apply (α : σ → Fin Q) : basis Q c α = smallMonomial (Y Q c) α := Module.Basis.mk_apply ..

instance instFree : Module.Free S (Roots Q c) := .of_basis (basis Q c)
instance instFinite : Module.Finite S (Roots Q c) := .of_basis (basis Q c)

@[simp] theorem repr_algebraMap (s : S) : (basis Q c).repr (algebraMap S _ s) = .single 0 s := by
  have : 1 = basis Q c 0 := by simp [basis_apply, smallMonomial]
  simp [Algebra.algebraMap_eq_smul_one, this]

theorem injective : Function.Injective (algebraMap S (Roots Q c)) := fun s t e => by simpa using congrArg ((basis Q c).repr · 0) e

instance : Module.FaithfullyFlat S (Roots Q c) := by
  cases subsingleton_or_nontrivial S
  · exact ⟨fun m h => (h.ne_top (Subsingleton.elim ..)).elim⟩
  · have := (injective (Q := Q) (c := c)).nontrivial
    infer_instance

@[simp] theorem repr_map (g : S →ₐ[k] T) (c' h) (x : Roots Q c) (α) : (basis Q c').repr (map g c' h x) α = g ((basis Q c).repr x α) := by
  classical
  have : map g c' h x = ∑ α, g ((basis Q c).repr x α) • basis Q c' α := by
    conv_lhs => rw [← (basis Q c).sum_repr x, map_sum]
    simp [Algebra.smul_def, basis_apply, smallMonomial]
  rw [this, Module.Basis.repr_sum_self]

end Roots
end RamanujanBound.Tube

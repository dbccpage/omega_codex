import Gln.Motives.AbelianVarieties.Shtukas.Theta.Germs
import Gln.Motives.AbelianVarieties.Shtukas.Fibre.Defs
import Gln.Motives.AbelianVarieties.Shtukas.Galois.AlgebraicPrimes
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace ShtukaTheory.Theta
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Filter TensorProduct

def powFin (S : Spaces) {Ω : Type} (y : S.Flag Ω) : ∀ n, S.Flag (Fin n → Ω)
  | 0 => 0
  | n + 1 => S.move (Fin.consEquiv fun _ => Ω) (S.oplus y (powFin S y n))

def power (S : Spaces) (ι : Type) [Fintype ι] {Ω : Type} (y : S.Flag Ω) : S.Flag (ι → Ω) :=
  S.move ((Fintype.equivFin ι).symm.arrowCongr (.refl Ω)) (powFin S y _)

def atInfinity : Weight where
  d v := if v.p = 0 then 1 else 0
  nonneg _ := by split_ifs <;> norm_num
  simple := ⟨⟨⊤, fun _ _ _ => rfl⟩, {0}, fun v h => ite_eq_right (by simpa using h)⟩
  total := by
    have m := AlgebraicPrime.measurableSet_p (· = 0)
    have k : (fun v : AlgebraicPrime => if v.p = 0 then (1 : ℝ) else 0) = {v : AlgebraicPrime | v.p = 0}.indicator 1 := by
      ext v; simp [Set.indicator_apply]
    rw [k, integral_indicator_one m]
    have e : (fun x : ℕ × GalQ => x.2 • AlgebraicPrime.base x.1) ⁻¹' {v | v.p = 0} = {p | ¬p.Prime} ×ˢ Set.univ := by
      ext x; simpa [AlgebraicPrime.base_p_eq] using ⟨fun h k => k.ne_zero (h k), fun h k => (h k).elim⟩
    have s : {p : ℕ | ¬p.Prime} ∩ {p | p = 0 ∨ p.Prime} = {0} := by
      ext p; exact ⟨fun h => h.2.resolve_right h.1, fun h => ⟨h ▸ Nat.not_prime_zero, .inl h⟩⟩
    change (Measure.map _ _ _).toReal = 1
    rw [Measure.map_apply AlgebraicPrime.measurable_param m, e, Measure.prod_prod, countPrimes, Measure.restrict_apply .of_discrete, s]
    simp

section
variable {R ι κ : Type} [CommRing R] [Fintype ι] [DecidableEq ι] (V : Type) [AddCommGroup V] [Module R V]

@[simps] def act (A : Matrix κ ι R) : (ι → V) →+ (κ → V) where
  toFun x k := ∑ i, A k i • x i
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp [Finset.sum_add_distrib]

theorem act_one (x : ι → V) : act V (1 : Matrix ι ι R) x = x := by ext; simp [Matrix.one_apply]

omit [DecidableEq ι] in
theorem act_act {μ : Type} [Fintype κ] (B : Matrix μ κ R) (A : Matrix κ ι R) (x : ι → V) :
    act V B (act V A x) = act V (B * A) x := by
  ext; simp only [act_apply, Matrix.mul_apply, Finset.smul_sum, Finset.sum_smul, mul_smul]; exact Finset.sum_comm

def actEquiv (B : GL ι R) : (ι → V) ≃+ (ι → V) where
  __ := act V B.val
  invFun := act V (B⁻¹).val
  left_inv x := (act_act ..).trans (by rw [B.inv_mul, act_one])
  right_inv x := (act_act ..).trans (by rw [B.mul_inv, act_one])

def contract (r : ι → R) : (ι → R) ⊗[R] V →ₗ[R] V :=
  TensorProduct.lid R V ∘ₗ (dotProductBilin R R r).rTensor V

omit [DecidableEq ι] in
@[simp] theorem contract_tmul (r t : ι → R) (x : V) : contract V r (t ⊗ₜ x) = (r ⬝ᵥ t) • x := rfl

theorem sum_contract (z : (ι → R) ⊗[R] V) : ∑ k, (Pi.single k 1 : ι → R) ⊗ₜ contract V (Pi.single k 1) z = z := by
  induction z with
  | add a b ha hb => simp only [map_add, tmul_add, Finset.sum_add_distrib, ha, hb]
  | tmul t x =>
    simp only [contract_tmul, single_one_dotProduct, ← smul_tmul, ← sum_tmul]
    congr 1; ext; simp [Pi.single_apply]

variable (R ι) [Adic R] in
def resEquiv (n : ℕ) : (ι → Res R V n) ≃+ Res R ((ι → R) ⊗[R] V) n where
  toFun x := ∑ k, Res.map n (mk R (ι → R) V (Pi.single k 1)) (x k)
  invFun z k := Res.map n (contract V (Pi.single k (1 : R))) z
  map_add' _ _ := by simp [Finset.sum_add_distrib]
  left_inv x := by
    have (j k : ι) (x : Res R V n) : Res.map n (contract V (Pi.single j (1 : R)))
        (Res.map n (mk R (ι → R) V (Pi.single k 1)) x) = if j = k then x else 0 := by
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      by_cases h : j = k <;> simp [Res.map, h]
    ext j; simp only [map_sum, this]; simp
  right_inv z := by
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    exact (map_sum (mults R _ n).mkQ _ _).symm.trans (congrArg _ (sum_contract V z))

end

variable {ℓ : ℕ} [Fact ℓ.Prime] {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']

def bettiFlag (S : Spaces) {V : Type} [AddCommGroup V] [Module ℤ_[ℓ] V] (B : GL ι ℤ_[ℓ]) (y : S.Flag V) : S.Flag (ι → V) :=
  S.move (actEquiv V B).toEquiv (power S ι y)

abbrev onTate (M : Type) [AddCommGroup M] [Module ℤ_[ℓ] M] (f : Matrix ι' ι ℤ_[ℓ]) :
    (ι → ℤ_[ℓ]) ⊗[ℤ_[ℓ]] M →ₗ[ℤ_[ℓ]] (ι' → ℤ_[ℓ]) ⊗[ℤ_[ℓ]] M := (Matrix.toLin' f).rTensor M

namespace Family
variable (X : Family ℓ ι) (W : HeightedPlaceSystem) {I : Index} {M : Type} [AddCommGroup M] [Module ℤ_[ℓ] M]

def bettiFlagAverage (x : X.Pt) (y : W.Flag M) : W.Flag (ι → M) := W.avg atInfinity 1 fun v => bettiFlag W.toSpaces (X.betti x v) y

def tate (x : X.Pt) (Y : W.Boxes ℤ_[ℓ] M) : W.Boxes ℤ_[ℓ] ((ι → ℤ_[ℓ]) ⊗[ℤ_[ℓ]] M) := fun n t =>
  W.move (resEquiv ℤ_[ℓ] ι M n).toEquiv (X.bettiFlagAverage W x (Y n t))

abbrev tateBoxes (x : I → X.Pt) (Y : I → W.Boxes ℤ_[ℓ] M) (i : I) := X.tate W (x i) (Y i)

def Small (x : I → X.Pt) : Prop := I.Negligible fun i => X.h (x i)

def CongAt (ω : I → W.Place) (Δ : I → ℝ) (x x' : I → X.Pt) : Prop :=
  ∃ e m : I → ℝ, I.Negligible m ∧
    ∀ᶠ i in I.𝒰, 0 < e i ∧ X.Cong (W.pri (ω i)) (e i) (x i) (x' i) ∧ Δ i ≤ m i * (e i * Real.log (W.char (ω i)))

structure IsTate (Y : I → W.Boxes ℤ_[ℓ] M) (Z : I → X.Pt → W.Boxes ℤ_[ℓ] ((ι → ℤ_[ℓ]) ⊗[ℤ_[ℓ]] M)) : Prop where
  small {x : I → X.Pt} {n t : I → ℕ} : X.Small x → I.Modulus n → t ≤ n →
    (W.generic I).Same (fun i => Z i (x i) (n i) (t i)) fun i => X.tateBoxes W x Y i (n i) (t i)
  low (x : I → X.Pt) : W.LowLattice (fun i => Z i (x i)) fun i => X.h (x i)
  cong {x x' : I → X.Pt} {ω Δ} : X.CongAt W ω Δ x x' → (W.fibre I ω Δ).IsLattice Y →
    (W.fibre I ω Δ).Bdd (fun i => Z i (x i)) (fun i => Z i (x' i))
      (fun i => onTate M (X.carry (W.pri (ω i)) (x i) (x' i)).val) 0 ∧
    (W.fibre I ω Δ).Bdd (fun i => Z i (x' i)) (fun i => Z i (x i))
      (fun i => onTate M (X.carry (W.pri (ω i)) (x i) (x' i))⁻¹.val) 0
  good {x : I → X.Pt} {ω Δ} : (∀ᶠ i in I.𝒰, X.Good (x i) (W.pri (ω i))) → (W.fibre I ω Δ).IsLattice Y →
    (W.fibre I ω Δ).IsLattice fun i => Z i (x i)

end Family

section
variable (W : HeightedPlaceSystem) (X : Family ℓ ι) (X' : Family ℓ ι') {I : Index} {M M' : Type}
  [AddCommGroup M] [Module ℤ_[ℓ] M] [AddCommGroup M'] [Module ℤ_[ℓ] M']
  (x : I → X.Pt) (Y : I → W.Boxes ℤ_[ℓ] M)

structure Props : Prop where
  low : W.LowLattice (X.tateBoxes W x Y) fun _ => 1
  betti {Δ : I → ℝ} : I.Negligible Δ → ∀ᶠ ω in I.nearly fun _ => W.above 0, ∀ k,
    (W.fibre I ω Δ).Bdd Y (X.tateBoxes W x Y) (fun i => mk ℤ_[ℓ] (ι → ℤ_[ℓ]) M ((X.betti (x i) (W.pri (ω i))).val.col k)) 0 ∧
    (W.fibre I ω Δ).Bdd (X.tateBoxes W x Y) Y (fun i => contract M ((X.betti (x i) (W.pri (ω i)))⁻¹.val k)) 0
  cong {x' : I → X.Pt} {ω Δ} : X.Small x' → X.CongAt W ω Δ x x' → (W.fibre I ω Δ).IsLattice Y →
    (W.fibre I ω Δ).Bdd (X.tateBoxes W x Y) (X.tateBoxes W x' Y) (fun i => onTate M (X.carry (W.pri (ω i)) (x i) (x' i)).val) 0 ∧
    (W.fibre I ω Δ).Bdd (X.tateBoxes W x' Y) (X.tateBoxes W x Y) (fun i => onTate M (X.carry (W.pri (ω i)) (x i) (x' i))⁻¹.val) 0
  good {ω Δ} : (∀ᶠ i in I.𝒰, X.Good (x i) (W.pri (ω i))) → (W.fibre I ω Δ).IsLattice Y →
    (W.fibre I ω Δ).IsLattice (X.tateBoxes W x Y)
  generic {M' : Type} [AddCommGroup M'] [Module ℤ_[ℓ] M'] [Module.Free ℤ_[ℓ] M'] [Module.Finite ℤ_[ℓ] M']
      {Y' : I → W.Boxes ℤ_[ℓ] M'} {f a} : W.LowLattice Y' (fun _ => 1) → (W.generic I).Bdd Y Y' f a →
    (W.generic I).Bdd (X.tateBoxes W x Y) (X.tateBoxes W x Y') (fun i => (f i).lTensor _) a
  map {M' : Type} [AddCommGroup M'] [Module ℤ_[ℓ] M'] [Module.Free ℤ_[ℓ] M'] [Module.Finite ℤ_[ℓ] M']
      {Y' : I → W.Boxes ℤ_[ℓ] M'} {ω Δ f a} : W.LowLattice Y' (fun _ => 1) → (∀ᶠ i in I.𝒰, X.Good (x i) (W.pri (ω i))) →
    (W.fibre I ω Δ).IsLattice Y → (W.fibre I ω Δ).IsLattice Y' → (W.fibre I ω Δ).Bdd Y Y' f a →
    (W.fibre I ω Δ).Bdd (X.tateBoxes W x Y) (X.tateBoxes W x Y') (fun i => (f i).lTensor _) a

structure HomProps (x' : I → X'.Pt) (f : I → Matrix ι' ι ℤ_[ℓ]) (a : ℝ) : Prop where
  bdd : (W.generic I).Bdd (X.tateBoxes W x Y) (X'.tateBoxes W x' Y) (fun i => onTate M (f i)) a
  onto {p : I → ℕ} {Δ : I → ℝ} : (∀ i, (p i).Prime) → I.HasSize Δ 0 →
    (∀ᶠ i in I.𝒰, ∀ v A, v.p = 0 → X.HasMatrix X' (x i) (x' i) v (f i) A → ∃ B : Matrix ι ι' ℤ, A * B = 1) →
    ∃ c : ℝ, ∀ᶠ ω in I.nearly fun i => W.above (p i),
      ∀ (M' : Type) [AddCommGroup M'] [Module ℤ_[ℓ] M'] [Module.Free ℤ_[ℓ] M'] [Module.Finite ℤ_[ℓ] M']
        (Y' : I → W.Boxes ℤ_[ℓ] M') u b, (W.fibre I ω Δ).IsLattice Y' →
        (W.fibre I ω Δ).Bdd (X.tateBoxes W x Y) Y' (fun i => u i ∘ₗ onTate M (f i)) b →
        (W.fibre I ω Δ).Bdd (X'.tateBoxes W x' Y) Y' u (b + c)
  into {p : I → ℕ} {Δ : I → ℝ} : (∀ i, (p i).Prime) → I.HasSize Δ 0 →
    (∀ᶠ i in I.𝒰, ∀ v A, v.p = 0 → X.HasMatrix X' (x i) (x' i) v (f i) A → ∃ B : Matrix ι ι' ℤ, B * A = 1) →
    ∃ c : ℝ, ∀ᶠ ω in I.nearly fun i => W.above (p i),
      ∀ (M' : Type) [AddCommGroup M'] [Module ℤ_[ℓ] M'] [Module.Free ℤ_[ℓ] M'] [Module.Finite ℤ_[ℓ] M']
        (Y' : I → W.Boxes ℤ_[ℓ] M') u b, (W.fibre I ω Δ).IsLattice Y' →
        (W.fibre I ω Δ).Bdd Y' (X'.tateBoxes W x' Y) (fun i => onTate M (f i) ∘ₗ u i) b →
        (W.fibre I ω Δ).Bdd Y' (X.tateBoxes W x Y) u (b + c)

end

class Theorem (W : HeightedPlaceSystem) : Prop where
  props {ℓ : ℕ} [Fact ℓ.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {X : Family ℓ ι} [X.HasCurves] {I : Index}
    {M : Type} [AddCommGroup M] [Module ℤ_[ℓ] M] [Module.Free ℤ_[ℓ] M] [Module.Finite ℤ_[ℓ] M]
    {x : I → X.Pt} {Y : I → W.Boxes ℤ_[ℓ] M} : X.Small x → W.LowLattice Y (fun _ => 1) → Props W X x Y
  all {ℓ : ℕ} [Fact ℓ.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (X : Family ℓ ι) [X.HasCurves] {I : Index}
    {M : Type} [AddCommGroup M] [Module ℤ_[ℓ] M] [Module.Free ℤ_[ℓ] M] [Module.Finite ℤ_[ℓ] M]
    {Y : I → W.Boxes ℤ_[ℓ] M} : W.LowLattice Y (fun _ => 1) → ∃ Z, X.IsTate W Y Z

class Corollary (W : HeightedPlaceSystem) : Prop where
  hom {ℓ : ℕ} [Fact ℓ.Prime] {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
    {X : Family ℓ ι} {X' : Family ℓ ι'} [X.HasCurves] [X'.HasCurves] {I : Index}
    {M : Type} [AddCommGroup M] [Module ℤ_[ℓ] M] [Module.Free ℤ_[ℓ] M] [Module.Finite ℤ_[ℓ] M]
    {x : I → X.Pt} {x' : I → X'.Pt} {Y : I → W.Boxes ℤ_[ℓ] M} {f c a} : X.Small x → X'.Small x' →
    W.LowLattice Y (fun _ => 1) → (∀ᶠ i in I.𝒰, X.IsHom X' (x i) (x' i) (f i) (c i)) → I.SizeLE c a →
    HomProps W X X' x Y x' f a
  count {ℓ : ℕ} [Fact ℓ.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {X : Family ℓ ι} [X.HasCurves] {I : Index}
    {M : Type} [AddCommGroup M] [Module ℤ_[ℓ] M] [Module.Free ℤ_[ℓ] M] [Module.Finite ℤ_[ℓ] M]
    {x : I → X.Pt} {Y : I → W.Boxes ℤ_[ℓ] M} {n t : I → ℕ} {τ : ℝ} {J : ℕ}
    {f : Fin J → ∀ i, Res ℤ_[ℓ] ((ι → ℤ_[ℓ]) ⊗[ℤ_[ℓ]] ℤ_[ℓ]) (n i) →+ Res ℤ_[ℓ] ((ι → ℤ_[ℓ]) ⊗[ℤ_[ℓ]] M) (n i)} :
    X.Small x → W.LowLattice Y (fun _ => 1) → I.Modulus n → t ≤ n → 0 < τ → I.HasSize (fun i => (ℓ : ℝ) ^ t i) τ →
    (∀ j, (W.generic I).Mor (fun i => X.tate W (x i) (W.β ℤ_[ℓ]) (n i) (t i)) (fun i => X.tateBoxes W x Y i (n i) (t i)) (f j)) →
    (∀ᶠ i in I.𝒰, ∀ b : Fin J → ℤ, (∀ j, |b j| < ℓ ^ t i) → ∑ j, b j • f j i = 0 → b = 0) →
    J ≤ Fintype.card ι ^ 2 * Module.finrank ℤ_[ℓ] M

end ShtukaTheory.Theta

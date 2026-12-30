import Gln.Motives.AbelianVarieties.Shtukas.Theta.Defs
import Gln.Motives.AbelianVarieties.Shtukas.Noise.Defs
import Gln.Motives.AbelianVarieties.Shtukas.Average.Defs
import Gln.Motives.AbelianVarieties.Shtukas.Basic.Size
import Gln.Motives.AbelianVarieties.Shtukas.Basic.AlmostAll
import Gln.Motives.AbelianVarieties.Shtukas.Basic.Places
import Gln.Motives.AbelianVarieties.Shtukas.State.Defs

set_option linter.unusedSectionVars false
noncomputable section
namespace ShtukaTheory.Abelian.Vectors
open Filter TensorProduct Theta Matrix

section Calculus
variable [ElementFunctorNoiseTheory] {I : Index} {S : I → System} {φ : Fibre I S} {R M M' M'' : Type} [CommRing R] [Adic R]
  [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]
  [AddCommGroup M'] [Module R M'] [Module.Free R M'] [Module.Finite R M']
  [AddCommGroup M''] [Module R M''] [Module.Free R M''] [Module.Finite R M'']
  {Y : ∀ i, (S i).Boxes R M} {Y' : ∀ i, (S i).Boxes R M'} {Y'' : ∀ i, (S i).Boxes R M''}
  {f f' : I → M →ₗ[R] M'} {g : I → M' →ₗ[R] M''} {a b : ℝ}

variable (φ Y Y' f a) in
structure Map : Prop where
  left : φ.IsLattice Y
  right : φ.IsLattice Y'
  bdd : φ.Bdd Y Y' f a

variable (φ Y Y' f) in
def Integral : Prop := ∃ a, Map φ Y Y' f a

omit [Module.Free R M] [Module.Finite R M] [Module.Free R M'] [Module.Finite R M'] [Module.Free R M''] [Module.Finite R M''] in
theorem act_comp (x : φ.Hat R M) : φ.act (fun i => g i ∘ₗ f i) x = φ.act g (φ.act f x) :=
  Subtype.ext <| funext fun n => Eq.symm <| (φ.noises.hom_hom ..).trans <| by
    refine congrArg (φ.noises.hom · _) (funext fun i => AddMonoidHom.ext ?_)
    rintro ⟨y⟩; rfl

omit [Module.Free R M] [Module.Finite R M] [Module.Free R M'] [Module.Finite R M'] in
theorem act_add (x : φ.Hat R M) : φ.act (fun i => f i + f' i) x = φ.act f x + φ.act f' x :=
  Subtype.ext <| funext fun n => Eq.trans (by
    refine congrArg (φ.noises.hom · _) (funext fun i => AddMonoidHom.ext ?_)
    rintro ⟨y⟩; rfl) (φ.noises.hom_add (fun i => Res.map (n.1 i) (f i)) (fun i => Res.map (n.1 i) (f' i)) _)

namespace Map

theorem mem (h : Map φ Y Y' f a) {τ x} (hx : x ∈ φ.ball Y τ) : φ.act f x ∈ φ.ball Y' (τ + a) :=
  (ElementFunctorNoiseTheory.bdd_iff h.left h.right).1 h.bdd τ x hx

theorem of_mem (l : φ.IsLattice Y) (r : φ.IsLattice Y') (h : ∀ τ, ∀ x ∈ φ.ball Y τ, φ.act f x ∈ φ.ball Y' (τ + a)) :
    Map φ Y Y' f a := ⟨l, r, (ElementFunctorNoiseTheory.bdd_iff l r).2 h⟩

theorem mono (h : Map φ Y Y' f a) (le : a ≤ b) : Map φ Y Y' f b :=
  of_mem h.left h.right fun _ _ m => (ElementFunctorNoiseTheory.balls h.right).mono (by linarith) (h.mem m)

theorem congr (h : Map φ Y Y' f a) (e : ∀ᶠ i in I.𝒰, f i = f' i) : Map φ Y Y' f' a :=
  of_mem h.left h.right fun _ x m => by
    have : φ.act f x = φ.act f' x := Subtype.ext <| funext fun n =>
      DFunLike.congr_fun (φ.noises.hom_congr (f := fun i => Res.map (n.1 i) (f i)) (g := fun i => Res.map (n.1 i) (f' i))
        (e.mono fun i e => by rw [e])) _
    exact this ▸ h.mem m

theorem cast (h : Map φ Y Y' f a) (e : ∀ i, f i = f' i) (le : a ≤ b := by linarith) : Map φ Y Y' f' b :=
  (h.congr (.of_forall e)).mono le

theorem comp (k : Map φ Y' Y'' g b) (h : Map φ Y Y' f a) : Map φ Y Y'' (fun i => g i ∘ₗ f i) (a + b) :=
  of_mem h.left k.right fun _ _ m => by rw [act_comp, ← add_assoc]; exact k.mem (h.mem m)

theorem add (h : Map φ Y Y' f a) (k : Map φ Y Y' f' a) : Map φ Y Y' (fun i => f i + f' i) a :=
  of_mem h.left h.right fun _ _ m => by rw [act_add]; exact add_mem (h.mem m) (k.mem m)

theorem zero (l : φ.IsLattice Y) (r : φ.IsLattice Y') (a : ℝ) : Map φ Y Y' (fun _ => 0) a :=
  of_mem l r fun _ x _ => by
    have := act_add (φ := φ) (f := fun _ => (0 : M →ₗ[R] M')) (f' := fun _ => 0) x
    simp only [add_zero, left_eq_add] at this
    exact this ▸ zero_mem _

omit [ElementFunctorNoiseTheory] [Module.Free R M] [Module.Finite R M] in
theorem int (l : φ.IsLattice Y) {m : I → ℤ} (h : I.SizeLE (fun i => m i) a) : Map φ Y Y (fun i => m i • .id) a :=
  ⟨l, l, l.smul m a h⟩

theorem id (l : φ.IsLattice Y) : Map φ Y Y (fun _ => .id) 0 :=
  (int l (m := fun _ => 1) (.const _)).cast fun _ => one_smul _ _

theorem zsmul (h : Map φ Y Y' f a) {m : I → ℤ} (hm : I.SizeLE (fun i => m i) b) :
    Map φ Y Y' (fun i => m i • f i) (a + b) := (int h.right hm).comp h

theorem cancel {m : I → ℤ} {c : ℝ} (k : Map φ Y Y' f c) (hm : I.IntSize m b) (h : Map φ Y Y' (fun i => m i • f i) (a + b)) :
    Map φ Y Y' f a :=
  of_mem h.left h.right fun _ _ hx => (ElementFunctorNoiseTheory.balls h.right).cancel hm (k.mem hx) <| by
    rw [add_assoc]
    exact Set.mem_of_eq_of_mem (act_comp (f := f) (g := fun i => m i • LinearMap.id) _).symm (h.mem hx)

theorem of_zsmul {m : I → ℤ} (hm : I.IntSize m 0) (h : Map φ Y Y' (fun i => m i • f i) a) : Map φ Y Y' f a :=
  of_mem h.left h.right fun τ x hx => by
    have B := ElementFunctorNoiseTheory.balls h.right
    obtain ⟨y, hy, z, hz, e⟩ := B.divide (τ := τ + a) hm (by rw [add_zero]; exact h.mem hx)
    rw [B.nonpos le_rfl, AddSubgroup.mem_bot] at hy
    rw [hy, zero_add] at e
    rwa [sub_eq_zero.1 (ElementFunctorNoiseTheory.eq_zero (x := φ.act f x - z) hm <| (map_sub _ _ _).trans <|
      sub_eq_zero.2 ((act_comp x).symm.trans e))]

end Map

namespace Integral

theorem congr (h : Integral φ Y Y' f) (e : ∀ᶠ i in I.𝒰, f i = f' i) : Integral φ Y Y' f' := h.imp fun _ h => h.congr e

theorem cast (h : Integral φ Y Y' f) (e : ∀ i, f i = f' i) : Integral φ Y Y' f' := h.congr (.of_forall e)

theorem comp : Integral φ Y' Y'' g → Integral φ Y Y' f → Integral φ Y Y'' fun i => g i ∘ₗ f i
  | ⟨_, k⟩, ⟨_, h⟩ => ⟨_, k.comp h⟩

theorem add : Integral φ Y Y' f → Integral φ Y Y' f' → Integral φ Y Y' fun i => f i + f' i
  | ⟨a, h⟩, ⟨b, k⟩ => ⟨_, (h.mono (le_max_left a b)).add (k.mono (le_max_right a b))⟩

theorem sum {κ : Type} (s : Finset κ) {f : κ → I → M →ₗ[R] M'} (l : φ.IsLattice Y) (r : φ.IsLattice Y')
    (h : ∀ k, Integral φ Y Y' (f k)) : Integral φ Y Y' fun i => ∑ k ∈ s, f k i := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨0, .zero l r 0⟩
  | cons k s _ ih => simpa only [Finset.sum_cons] using (h k).add ih

end Integral
end Calculus

variable {ℓ : ℕ} [Fact ℓ.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]

section Algebra
variable {M N P : Type} [AddCommGroup M] [Module ℤ_[ℓ] M] [AddCommGroup N] [Module ℤ_[ℓ] N] [AddCommGroup P] [Module ℤ_[ℓ] P]

def op (x : ι → ι → M →ₗ[ℤ_[ℓ]] N) : (ι → ℤ_[ℓ]) ⊗[ℤ_[ℓ]] M →ₗ[ℤ_[ℓ]] (ι → ℤ_[ℓ]) ⊗[ℤ_[ℓ]] N :=
  ∑ a, ∑ b, TensorProduct.mk ℤ_[ℓ] (ι → ℤ_[ℓ]) N (Pi.single a 1) ∘ₗ x a b ∘ₗ contract M (Pi.single b 1)

def entry (x : ι → ι → M) (ζ t : ι → ℤ_[ℓ]) : M := ∑ a, ∑ b, (ζ a * t b) • x a b

theorem map_entry (f : M →ₗ[ℤ_[ℓ]] N) (x : ι → ι → M) (ζ t : ι → ℤ_[ℓ]) :
    f (entry x ζ t) = entry (fun a b => f (x a b)) ζ t := by simp [entry]

@[simp] theorem entry_single (x : ι → ι → M) (a b) : entry (ℓ := ℓ) x (Pi.single a 1) (Pi.single b 1) = x a b := by
  simp [entry, Pi.single_apply]

@[simp] theorem contract_op (x : ι → ι → M →ₗ[ℤ_[ℓ]] N) (ζ t : ι → ℤ_[ℓ]) (m : M) :
    contract N ζ (op x (t ⊗ₜ m)) = entry (fun a b => x a b m) ζ t := by
  simp [op, entry, smul_smul, mul_comm]

@[simp] theorem contract_lTensor (f : M →ₗ[ℤ_[ℓ]] N) (ζ : ι → ℤ_[ℓ]) (z) :
    contract N ζ (f.lTensor _ z) = f (contract M ζ z) := by
  induction z <;> simp [*]

theorem tensor_ext {z z' : (ι → ℤ_[ℓ]) ⊗[ℤ_[ℓ]] N}
    (h : ∀ a, contract N (Pi.single a (1 : ℤ_[ℓ])) z = contract N (Pi.single a (1 : ℤ_[ℓ])) z') : z = z' := by
  rw [← sum_contract N z, ← sum_contract N z']; simp only [h]

theorem hom_ext {f g : (ι → ℤ_[ℓ]) ⊗[ℤ_[ℓ]] M →ₗ[ℤ_[ℓ]] N} (h : ∀ b m, f (Pi.single b 1 ⊗ₜ m) = g (Pi.single b 1 ⊗ₜ m)) :
    f = g := LinearMap.ext fun z => by rw [← sum_contract M z]; simp only [map_sum, h]

variable (ℓ ι M) in
abbrev swap := (leftComm ℤ_[ℓ] (ι → ℤ_[ℓ]) (ι → ℤ_[ℓ]) M).toLinearMap

theorem swap_op (x : ι → ι → M →ₗ[ℤ_[ℓ]] N) :
    swap ℓ ι N ∘ₗ (op x).lTensor _ ∘ₗ swap ℓ ι M = op fun a b => (x a b).lTensor (ι → ℤ_[ℓ]) := by
  refine ext_threefold' fun s t m => ?_
  simp [op, tmul_sum]

theorem sum_col (B : GL ι ℤ_[ℓ]) (t : ι → ℤ_[ℓ]) : ∑ k, (B⁻¹.val k ⬝ᵥ t) • B.val.col k = t := by
  conv_rhs => rw [← one_mulVec t, ← B.mul_inv, ← mulVec_mulVec]
  ext a
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm (_ ⬝ᵥ t)]
  rfl

end Algebra

variable [ElementFunctorNoiseTheory] [HeightAverageLaws] {W : HeightedPlaceSystem} [Theta.Theorem W] {I : Index} {X : Theta.Family ℓ ι} [X.HasCurves]
  {A : I → X.Pt} {M M' : Type} [AddCommGroup M] [Module ℤ_[ℓ] M] [Module.Free ℤ_[ℓ] M] [Module.Finite ℤ_[ℓ] M]
  [AddCommGroup M'] [Module ℤ_[ℓ] M'] [Module.Free ℤ_[ℓ] M'] [Module.Finite ℤ_[ℓ] M']
  {Y : I → W.Boxes ℤ_[ℓ] M} {Y' : I → W.Boxes ℤ_[ℓ] M'} {f : I → M →ₗ[ℤ_[ℓ]] M'} {ω : I → W.Place} {a : ℝ}

variable (W) in
abbrev fib (ω : I → W.Place) : W.Fibre I := W.fibre I ω fun _ => 1

variable (W) in
abbrev Low (Y : I → W.Boxes ℤ_[ℓ] M) : Prop := W.LowLattice Y fun _ => 1

theorem Map.fibre {φ : W.Fibre I} (h : Map (W.generic I) Y Y' f a) (l : φ.IsLattice Y) (r : φ.IsLattice Y') :
    Map φ Y Y' f a := ⟨l, r, (W.generic_finer φ).bdd h.bdd⟩

theorem Integral.fibre {φ : W.Fibre I} (h : Integral (W.generic I) Y Y' f) (l : φ.IsLattice Y) (r : φ.IsLattice Y') :
    Integral φ Y Y' f := h.imp fun _ h => h.fibre l r

theorem Map.generic (l : Low W Y) (r : Low W Y') (h : (W.generic I).Bdd Y Y' f a) : Map (W.generic I) Y Y' f a :=
  ⟨l.toIsLattice, r.toIsLattice, h⟩

theorem nearly_lattice (l : Low W Y) (p : I → ℕ) : ∀ᶠ ω in I.nearly fun i => W.above (p i), (fib W ω).IsLattice Y :=
  (HeightedPlaceSystem.load_above p (.of_forall fun _ => one_pos)).isLattice l

theorem Integral.liouville (l : Low W Y) (r : Low W Y') {p : I → ℕ}
    (h : ∃ᶠ ω in I.nearly fun i => W.above (p i), Integral (fib W ω) Y Y' f) : Integral (W.generic I) Y Y' f := by
  by_contra n
  refine h ((Index.nearly_forall fun a : ℕ => not_frequently.1 fun k => n ⟨a, .generic l r <|
    (HeightedPlaceSystem.load_above p (.of_forall fun _ => one_pos)).bdd l r k⟩).mono fun ω k ⟨a, h⟩ => ?_)
  exact k ⌈a⌉₊ (h.mono (Nat.le_ceil a)).bdd

variable (X W A ω) in
abbrev GoodAt : Prop := ∀ᶠ i in I.𝒰, X.Good (A i) (W.pri (ω i))

theorem low_tate (s : X.Small A) (l : Low W Y) : Low W (X.tateBoxes W A Y) := (Theorem.props s l).low

theorem lattice_tate (s : X.Small A) (l : Low W Y) (g : GoodAt W X A ω) (h : (fib W ω).IsLattice Y) :
    (fib W ω).IsLattice (X.tateBoxes W A Y) := (Theorem.props s l).good g h

theorem Map.tate (h : Map (fib W ω) Y Y' f a) (s : X.Small A) (l : Low W Y) (r : Low W Y') (g : GoodAt W X A ω) :
    Map (fib W ω) (X.tateBoxes W A Y) (X.tateBoxes W A Y') (fun i => (f i).lTensor _) a :=
  ⟨lattice_tate s l g h.left, lattice_tate s r g h.right, (Theorem.props s l).map r g h.left h.right h.bdd⟩

variable (X W A ω) in
def Functorial : Prop := ∀ ⦃N : Type⦄ [AddCommGroup N] [Module ℤ_[ℓ] N] [Module.Free ℤ_[ℓ] N] [Module.Finite ℤ_[ℓ] N]
  ⦃B : I → W.Boxes ℤ_[ℓ] N⦄ ⦃g : I → N →ₗ[ℤ_[ℓ]] N⦄, Low W B → (fib W ω).IsLattice (X.tateBoxes W A B) → Integral (fib W ω) B B g →
    Integral (fib W ω) (X.tateBoxes W A B) (X.tateBoxes W A B) fun i => (g i).lTensor _

variable (X W A ω) in
def IsVec (t : I → ι → ℤ_[ℓ]) : Prop := ∃ n : ι → I → ℤ, (∀ k, I.Moderate fun i => n k i) ∧
  ∀ᶠ i in I.𝒰, ∑ k, n k i • (X.betti (A i) (W.pri (ω i))).val.col k = t i

variable (X W A ω) in
def IsCovectorFamily (ζ : I → ι → ℤ_[ℓ]) : Prop := ∃ n : ι → I → ℤ, (∀ k, I.Moderate fun i => n k i) ∧
  ∀ᶠ i in I.𝒰, ∑ k, n k i • (X.betti (A i) (W.pri (ω i)))⁻¹.val k = ζ i

theorem at_infinity (s : X.Small A) (l : Low W Y) : ∀ᶠ ω in I.nearly fun _ => W.above 0,
    (∀ t, IsVec W X A ω t → Integral (fib W ω) Y (X.tateBoxes W A Y) fun i => TensorProduct.mk _ _ _ (t i)) ∧
    ∀ ζ, IsCovectorFamily W X A ω ζ → Integral (fib W ω) (X.tateBoxes W A Y) Y fun i => contract M (ζ i) := by
  filter_upwards [(Theorem.props s l).betti (Δ := fun _ => 1) (.const _), nearly_lattice l fun _ => 0,
    nearly_lattice (low_tate s l) fun _ => 0] with ω h a b
  refine ⟨fun t ⟨n, m, e⟩ => ?_, fun ζ ⟨n, m, e⟩ => ?_⟩
  · refine (Integral.sum .univ a b fun k => ⟨_, Map.zsmul ⟨a, b, (h k).1⟩ (m k).choose_spec⟩).congr (e.mono fun i e => ?_)
    simp only [← e, map_sum, map_zsmul]
  · refine (Integral.sum .univ b a fun k => ⟨_, Map.zsmul ⟨b, a, (h k).2⟩ (m k).choose_spec⟩).congr (e.mono fun i e => ?_)
    refine ext' fun t y => ?_
    simp only [← e, LinearMap.sum_apply, LinearMap.smul_apply, contract_tmul, sum_dotProduct, smul_dotProduct,
      Finset.sum_smul, smul_assoc]

theorem integral_swap (s : X.Small A) (l : Low W Y) :
    Integral (W.generic I) (X.tateBoxes W A (X.tateBoxes W A Y)) (X.tateBoxes W A (X.tateBoxes W A Y)) fun _ => swap ℓ ι M := by
  have l' := low_tate s l
  have l'' := low_tate s l'
  have := W.isProbability_above (p := 0) (.inl rfl)
  refine .liouville l'' l'' (p := fun _ => 0) (Eventually.frequently ?_)
  filter_upwards [(Theorem.props s l).betti (Δ := fun _ => 1) (.const _),
    (Theorem.props s l').betti (Δ := fun _ => 1) (.const _), nearly_lattice l fun _ => 0, nearly_lattice l' fun _ => 0,
    nearly_lattice l'' fun _ => 0] with ω h h' a b c
  refine (Integral.sum .univ c c fun j => Integral.sum .univ c c fun k => ⟨_, Map.comp ⟨b, c, (h' k).1⟩ <|
    Map.comp ⟨a, b, (h j).1⟩ <| Map.comp ⟨b, a, (h k).2⟩ ⟨c, b, (h' j).2⟩⟩).cast fun i => ext_threefold' fun u t m => ?_
  generalize X.betti (A i) (W.pri (ω i)) = B
  conv_rhs => rw [LinearEquiv.coe_coe, leftComm_tmul, ← sum_col B u, ← sum_col B t]
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, contract_tmul, map_smul, mk_apply, sum_tmul, tmul_sum,
    ← smul_tmul', tmul_smul, Finset.smul_sum]

variable {O : Type} [Ring O] [Algebra ℤ_[ℓ] O] [Module.Free ℤ_[ℓ] O] [Module.Finite ℤ_[ℓ] O]
  (Z : I → W.Boxes ℤ_[ℓ] O) (tr : O →ₗ[ℤ_[ℓ]] ℤ_[ℓ])

variable (X A ω) in
def Acts (x : I → ι → ι → O) : Prop :=
  Integral (fib W ω) (X.tateBoxes W A Z) (X.tateBoxes W A Z) fun i => op fun a b => LinearMap.mulLeft ℤ_[ℓ] (x i a b)

variable (X A) in
structure Word (l : List (I → ι → ι → O)) where
  N : Type
  M : Type
  [groupN : AddCommGroup N]
  [moduleN : Module ℤ_[ℓ] N]
  [freeN : Module.Free ℤ_[ℓ] N]
  [finiteN : Module.Finite ℤ_[ℓ] N]
  [groupM : AddCommGroup M]
  [moduleM : Module ℤ_[ℓ] M]
  [freeM : Module.Free ℤ_[ℓ] M]
  [finiteM : Module.Finite ℤ_[ℓ] M]
  B : I → W.Boxes ℤ_[ℓ] N
  Y : I → W.Boxes ℤ_[ℓ] M
  π : O →ₐ[ℤ_[ℓ]] Module.End ℤ_[ℓ] M
  unit : N →ₗ[ℤ_[ℓ]] M
  trace : M →ₗ[ℤ_[ℓ]] N
  w : I → M →ₗ[ℤ_[ℓ]] M
  lowB : Low W B
  lowY : Low W Y
  unit_bdd : (W.generic I).Bdd B Y (fun _ => unit) 0
  trace_bdd : (W.generic I).Bdd Y B (fun _ => trace) 0
  cyclic (i : I) (a b : O) (n : N) : trace (π a (w i (π b (unit n)))) = trace (π (b * a) (w i (unit n)))
  acts (p : I → ℕ) : ∀ᶠ ω in I.nearly fun i => W.above (p i), Functorial W X A ω → ∀ x, Acts X A ω Z x →
    Integral (fib W ω) (X.tateBoxes W A Y) (X.tateBoxes W A Y) fun i => op fun a b => π (x i a b)
  passes (p : I → ℕ) : ∀ᶠ ω in I.nearly fun i => W.above (p i), Functorial W X A ω → ∀ (J : ℕ) (s s' : Fin J → I → O),
    (∀ᶠ i in I.𝒰, ∑ j, s j i * s' j i = 1) →
    (∀ x ∈ l, ∀ j k, Acts X A ω Z fun i a b => s' j i * x i a b * s k i) → l ≠ [] →
    ∀ j k, Integral (fib W ω) Y Y fun i => π (s' j i) ∘ₗ w i ∘ₗ π (s k i)
  nil : l = [] → ∀ i, w i = .id
  infinite : ∀ᶠ ω in I.nearly fun _ => W.above 0, ∀ d : List (I → O),
    List.Forall₂ (fun x d => ∃ ζ t, IsCovectorFamily W X A ω ζ ∧ IsVec W X A ω t ∧ ∀ᶠ i in I.𝒰, entry (x i) (ζ i) (t i) = d i) l d →
    ∃ u c, Integral (fib W ω) (fun _ => W.β ℤ_[ℓ]) B u ∧ Integral (fib W ω) B (fun _ => W.β ℤ_[ℓ]) c ∧
      ∀ᶠ i in I.𝒰, ∀ a, c i (trace (π a (w i (unit (u i 1))))) = tr (a * d.prod i)

attribute [instance] Word.groupN Word.moduleN Word.freeN Word.finiteN Word.groupM Word.moduleM Word.freeM Word.finiteM

structure Base : Prop where
  lowβ : Low W fun _ : I => W.β ℤ_[ℓ]
  low : Low W Z
  comm (a b) : tr (a * b) = tr (b * a)
  unit : (W.generic I).Bdd (fun _ => W.β ℤ_[ℓ]) Z (fun _ => Algebra.linearMap ℤ_[ℓ] O) 0
  trace : (W.generic I).Bdd Z (fun _ => W.β ℤ_[ℓ]) (fun _ => tr) 0

variable {Z tr} [StateTheory]

def Word.empty (h : Base Z tr) : Word X A Z tr [] where
  N := ℤ_[ℓ]
  M := O
  B _ := W.β ℤ_[ℓ]
  Y := Z
  π := Algebra.lmul _ _
  unit := Algebra.linearMap _ _
  trace := tr
  w _ := .id
  lowB := h.lowβ
  lowY := h.low
  unit_bdd := h.unit
  trace_bdd := h.trace
  cyclic _ a b n := by
    change tr (a * (b * algebraMap _ _ n)) = tr (b * a * algebraMap _ _ n)
    rw [h.comm, Algebra.right_comm]
  acts _ := .of_forall fun _ _ _ k => k
  passes _ := .of_forall fun _ _ _ _ _ _ _ n => (n rfl).elim
  nil _ _ := rfl
  infinite := .of_forall fun ω d k => ⟨_, _, ⟨_, .id (Fibre.isLattice_β _)⟩, ⟨_, .id (Fibre.isLattice_β _)⟩, by
    cases k; simp⟩

def Word.cons {l} (V : Word X A Z tr l) (s : X.Small A) (x : I → ι → ι → O) : Word X A Z tr (x :: l) where
  N := (ι → ℤ_[ℓ]) ⊗[ℤ_[ℓ]] V.N
  M := (ι → ℤ_[ℓ]) ⊗[ℤ_[ℓ]] V.M
  B := X.tateBoxes W A V.B
  Y := X.tateBoxes W A V.Y
  π := (Module.End.lTensorAlgHom _ _ _).comp V.π
  unit := V.unit.lTensor _
  trace := V.trace.lTensor _
  w i := op fun a b => V.π (x i a b) ∘ₗ V.w i
  lowB := low_tate s V.lowB
  lowY := low_tate s V.lowY
  unit_bdd := (Theorem.props s V.lowB).generic V.lowY V.unit_bdd
  trace_bdd := (Theorem.props s V.lowY).generic V.lowB V.trace_bdd
  cyclic i a b n := by
    change V.trace.lTensor _ ((V.π a).lTensor _ (op _ ((V.π b).lTensor _ _))) = V.trace.lTensor _ ((V.π _).lTensor _ _)
    rw [← sum_contract V.N n]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun k _ => tensor_ext fun j => ?_
    simpa using V.cyclic i (a * x i j k) b _
  acts p := by
    filter_upwards [V.acts p, nearly_lattice (low_tate s (low_tate s V.lowY)) p] with ω k L g x h
    have e := (integral_swap s V.lowY).fibre L L
    exact (e.comp ((g (low_tate s V.lowY) L (k g x h)).comp e)).cast fun i => swap_op _
  passes p := by
    filter_upwards [V.acts p, V.passes p, nearly_lattice (low_tate s V.lowY) p] with ω acts passes L g J u u' e h _ j k
    change Integral (fib W ω) (X.tateBoxes W A V.Y) (X.tateBoxes W A V.Y) fun i =>
      (V.π (u' j i)).lTensor (ι → ℤ_[ℓ]) ∘ₗ (op fun a b => V.π (x i a b) ∘ₗ V.w i) ∘ₗ (V.π (u k i)).lTensor (ι → ℤ_[ℓ])
    by_cases n : l = []
    · refine (acts g _ (h x (by simp) j k)).cast fun i => hom_ext fun b m => tensor_ext fun a => ?_
      simp [V.nil n]
    refine (Integral.sum .univ L L fun m => (acts g _ (h x (by simp) j m)).comp <|
      g V.lowY L (passes g J u u' e (fun y hy => h y (by simp [hy])) n m k)).congr <|
      e.mono fun i e => hom_ext fun b m => tensor_ext fun a => ?_
    simpa using congrArg (fun y => V.π (u' j i) (V.π (x i a b) (V.π y (V.w i (V.π (u k i) m))))) e
  nil := by simp
  infinite := by
    filter_upwards [V.infinite, at_infinity s V.lowB] with ω h k d hd
    obtain _ | ⟨⟨ζ, t, hζ, ht, e⟩, hd⟩ := hd
    obtain ⟨u, c, hu, hc, h⟩ := h _ hd
    refine ⟨_, _, (k.1 t ht).comp hu, hc.comp (k.2 ζ hζ), ?_⟩
    filter_upwards [e, h] with i e h a
    change c i (contract _ _ (V.trace.lTensor _ ((V.π a).lTensor _ _))) = _
    rw [List.prod_cons, Pi.mul_apply, ← mul_assoc, ← h, ← e]
    simp [entry]

theorem trace_integral (b : Base Z tr) (s : X.Small A) {l : List (I → ι → ι → O)} (n : l ≠ []) {p : I → ℕ}
    (h : ∃ᶠ ω in I.nearly fun i => W.above (p i), Functorial W X A ω ∧ ∃ (J : ℕ) (u u' : Fin J → I → O),
      (∀ᶠ i in I.𝒰, ∑ j, u j i * u' j i = 1) ∧ ∀ x ∈ l, ∀ j k, Acts X A ω Z fun i a b => u' j i * x i a b * u k i) :
    ∀ᶠ ω in I.nearly fun _ => W.above 0, ∀ d : List (I → O),
      List.Forall₂ (fun x d => ∃ ζ t, IsCovectorFamily W X A ω ζ ∧ IsVec W X A ω t ∧ ∀ᶠ i in I.𝒰, entry (x i) (ζ i) (t i) = d i) l d →
      ∃ a, (fib W ω).Vec (fun _ => W.β ℤ_[ℓ]) (fun i => tr (d.prod i)) a := by
  have V : Word X A Z tr l := l.rec (.empty b) fun x _ V => V.cons s x
  have key : Integral (W.generic I) V.B V.B fun i => V.trace ∘ₗ V.w i ∘ₗ V.unit := by
    refine .liouville V.lowB V.lowB ((h.and_eventually <|
      (V.passes p).and ((nearly_lattice V.lowB p).and (nearly_lattice V.lowY p))).mono ?_)
    rintro ω ⟨⟨g, J, u, u', e, h⟩, passes, B, Y⟩
    refine (Integral.sum .univ B B fun j => .comp ⟨_, (Map.generic V.lowY V.lowB V.trace_bdd).fibre Y B⟩ <|
      (passes g J u u' e h n j j).comp ⟨_, (Map.generic V.lowB V.lowY V.unit_bdd).fibre B Y⟩).congr <|
      e.mono fun i e => LinearMap.ext fun m => ?_
    simpa [V.cyclic] using congrArg (fun y => V.trace (V.π y (V.w i (V.unit m)))) e
  filter_upwards [V.infinite, nearly_lattice V.lowB fun _ => 0] with ω h B d hd
  obtain ⟨u, c, hu, hc, e⟩ := h d hd
  obtain ⟨a, k⟩ := hc.comp ((key.fibre B B).comp hu)
  exact ⟨a, (k.congr (e.mono fun i e => LinearMap.ext_ring (by simpa using e 1))).bdd⟩

end ShtukaTheory.Abelian.Vectors

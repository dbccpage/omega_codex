import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Vectors.TensorProducts
import Gln.Motives.AbelianVarieties.Shtukas.Shtuka.Lemmas

set_option linter.unusedSectionVars false
noncomputable section
namespace ShtukaTheory.Abelian.Vectors
open Filter TensorProduct Theta Matrix Shtuka

variable {ℓ : ℕ} [Fact ℓ.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {O : Type} [Ring O] [Algebra ℤ_[ℓ] O]

variable (O) in
def up : Matrix ι ι ℤ_[ℓ] →ₐ[ℤ_[ℓ]] Matrix ι ι O := (Algebra.ofId ℤ_[ℓ] O).mapMatrix

@[simp] theorem up_apply (u : Matrix ι ι ℤ_[ℓ]) (a b) : up O u a b = algebraMap ℤ_[ℓ] O (u a b) := rfl

def left (x : Matrix ι ι O) : Module.End ℤ_[ℓ] ((ι → ℤ_[ℓ]) ⊗[ℤ_[ℓ]] O) := op fun a b => LinearMap.mulLeft ℤ_[ℓ] (x a b)

theorem contract_left (x : Matrix ι ι O) (a z) :
    contract O (Pi.single a (1 : ℤ_[ℓ])) (left x z) = ∑ b, x a b * contract O (Pi.single b (1 : ℤ_[ℓ])) z := by
  conv_lhs => rw [← sum_contract O z]
  simp [left]

theorem left_mul (x y : Matrix ι ι O) : left (ℓ := ℓ) (x * y) = left x ∘ₗ left y := by
  refine LinearMap.ext fun z => tensor_ext fun a => ?_
  simp only [LinearMap.comp_apply, contract_left, mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem left_up (u : Matrix ι ι ℤ_[ℓ]) : left (up O u) = onTate O u :=
  hom_ext fun b m => tensor_ext fun a => by simp [left, Algebra.smul_def]

theorem entry_eq (x : Matrix ι ι O) (u u' : Matrix ι ι ℤ_[ℓ]) (a b) :
    entry (fun a b => x a b) (u a) (u'.col b) = (up O u * x * up O u') a b := by
  simp only [entry, mul_apply, Finset.sum_mul, up_apply, col_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [← Algebra.commutes, ← Algebra.smul_def, ← Algebra.smul_def, smul_smul, mul_comm]

variable [ElementFunctorNoiseTheory] [StateTheory] [HeightAverageLaws] {W : HeightedPlaceSystem} [Theta.Theorem W] [W.HasShtukas] {I : Index}
  {X : Theta.Family ℓ ι} [X.HasCurves] {A : I → X.Pt} [Module.Free ℤ_[ℓ] O] [Module.Finite ℤ_[ℓ] O]
  {M P : Type} [AddCommGroup M] [Module ℤ_[ℓ] M] [Module.Free ℤ_[ℓ] M] [Module.Finite ℤ_[ℓ] M]
  [AddCommGroup P] [Module ℤ_[ℓ] P] [Module.Free ℤ_[ℓ] P] [Module.Finite ℤ_[ℓ] P]
  {Y : I → W.Boxes ℤ_[ℓ] M} {V : I → GalRep ℤ_[ℓ] O} {tr : O →ₗ[ℤ_[ℓ]] ℤ_[ℓ]} {T : I → GalRep ℤ_[ℓ] (Matrix ι ι ℤ_[ℓ])}

theorem facts (h : Shtuka.Small V tr) (l : Low W Y) : Facts W V tr 1 Y := HeightedPlaceSystem.HasShtukas.facts h (fun _ => one_pos) l

theorem standard : I.HasSize ((fun _ => 1) / 1) 0 := standard_self (s := 1) fun _ => one_pos

theorem exchange (h : Shtuka.Small V tr) (l : Low W Y) {Y' : I → W.Boxes ℤ_[ℓ] (P ⊗[ℤ_[ℓ]] (O ⊗[ℤ_[ℓ]] M))}
    {Y'' : I → W.Boxes ℤ_[ℓ] (P ⊗[ℤ_[ℓ]] M)} (l' : Low W Y') (l'' : Low W Y'')
    (k : ∀ p, Good V p → I.Admissible (fun i => p i) → ∀ᶠ ω in I.nearly fun i => W.above (p i),
      ∀ f, Map (fib W ω) (tensor W V 1 Y) Y f 0 → (fib W ω).Bdd Y' Y'' (fun i => (f i).lTensor P) 0) :
    (W.generic I).Bdd Y' (tensor W V 1 Y'') (fun _ => (leftComm ℤ_[ℓ] P O M).toLinearMap) 0 := by
  refine (facts h l'').into l' standard (AtLarge.atWindow <| .of_forall fun p g a => ?_)
  filter_upwards [k p g a, (facts h l).frob_zero g a.negligible standard.sizeLE, nearly_lattice l p,
    nearly_lattice (facts h l).low p] with ω k f b c d
  convert k _ ⟨c, b, f d⟩ using 2
  exact ext_threefold' fun _ _ _ => by simp

variable (X A) in
def GoodOutside (T : I → GalRep ℤ_[ℓ] O) : Prop :=
  ∃ q : ℕ, ∀ i (v : AlgebraicPrime), v.p.Prime → q ≤ v.p → v.p ∉ (T i).S → X.Good (A i) v

theorem exchange_tate (h : Shtuka.Small V tr) (l : Low W Y) (s : X.Small A) (g : GoodOutside X A V) :
    (W.generic I).Bdd (X.tateBoxes W A (tensor W V 1 Y)) (tensor W V 1 (X.tateBoxes W A Y))
      (fun _ => (leftComm ℤ_[ℓ] _ O M).toLinearMap) 0 := by
  obtain ⟨q, g⟩ := g
  refine exchange h l (low_tate s (facts h l).low) (low_tate s l) fun p hp a => ?_
  filter_upwards [nearly_char_eq W p] with ω e f k
  refine (k.tate s (facts h l).low l ?_).bdd
  filter_upwards [e, hp.prime, hp.notMem, (tendsto_of_admissible a).eventually_ge_atTop q] with i e a b c
  rw [← e, ← W.underlyingPrime_p_eq_char] at a b c
  exact g i _ a (by exact_mod_cast c) b

variable (W X A T) in
def Spanning (Y : I → W.Boxes ℤ_[ℓ] M) : Prop := ∃ (e : ℕ) (v : _ → I → AlgebraicPrime),
  (∀ᶠ i in I.𝒰, (T i).IsFrame e fun j => (v j i).frob) ∧ ∀ j, (Good T fun i => (v j i).p) ∧ (I.Negligible fun i => (v j i).p) ∧
    ∀ σ ω, Anchored W T (v j) σ ω → (fib W ω).IsLattice Y →
      (fib W ω).Bdd (X.tateBoxes W A Y) (X.tateBoxes W A Y) (fun i => onTate M ((T i).ρ (W.frob (ω i)))) 0

variable (ℓ ι M) in
def coaction : (ι → ℤ_[ℓ]) ⊗[ℤ_[ℓ]] M →ₗ[ℤ_[ℓ]] Matrix ι ι ℤ_[ℓ] ⊗[ℤ_[ℓ]] ((ι → ℤ_[ℓ]) ⊗[ℤ_[ℓ]] M) :=
  ∑ a, ∑ b, TensorProduct.mk _ _ _ (single b a (1 : ℤ_[ℓ])) ∘ₗ onTate M (single a b 1)

theorem sum_onTate (u : Matrix ι ι ℤ_[ℓ]) (z) : ∑ a, ∑ b, u a b • onTate M (single a b (1 : ℤ_[ℓ])) z = onTate M u z := by
  conv_rhs => rw [show u = ∑ a, ∑ b, u a b • single a b (1 : ℤ_[ℓ]) by simpa using matrix_eq_sum_single u]
  simp only [onTate, ← LinearMap.coe_rTensorHom, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]

theorem exists_action (h : Shtuka.Small T (traceLinearMap _ _ _)) (l : Low W Y) (s : X.Small A) (g : GoodOutside X A T)
    (k : Spanning W X A T Y) : ∃ f, (∀ t u y, f (t ⊗ₜ (u ⊗ₜ y)) = (u *ᵥ t) ⊗ₜ[ℤ_[ℓ]] y) ∧
      (W.generic I).Bdd (X.tateBoxes W A (tensor W T 1 Y)) (X.tateBoxes W A Y) (fun _ => f) 0 := by
  obtain ⟨e, v, fr, k⟩ := k
  have l₁ := low_tate s l
  have F := facts h l₁
  have F' := facts h F.low
  have c : (W.generic I).Bdd (X.tateBoxes W A Y) (tensor W T 1 (X.tateBoxes W A Y)) (fun _ => coaction ℓ ι M) 0 := by
    refine F.into_of_frame e v l₁ standard fr (fun j => (k j).1) (fun j => (k j).2.1) fun j => ?_
    filter_upwards [nearly_lattice l fun i => (v j i).p] with ω L _ σ a
    convert (k j).2.2 σ ω a L using 2
    refine LinearMap.ext fun z => .trans ?_ (sum_onTate _ z)
    simp [coaction, trace_single_mul]
  refine ⟨_, fun t u y => ?_, ((Map.generic F.low l₁ F.trace).comp <| (Map.generic F'.low F.low F.mulL).comp <|
    (Map.generic F.low F'.low (F.map F.low c)).comp <|
      .generic (low_tate s (facts h l).low) F.low (exchange_tate h l s g)).mono (by simp) |>.bdd⟩
  refine .trans ?_ (sum_onTate u (t ⊗ₜ y))
  simp [coaction, tmul_sum, trace_mul_single]

set_option maxHeartbeats 800000 in
theorem left_map {U : I → GalRep ℤ_[ℓ] (O ⊗[ℤ_[ℓ]] Matrix ι ι ℤ_[ℓ])} {tr'} {p : I → ℕ} (hV : Shtuka.Small V tr)
    (hT : Shtuka.Small T (traceLinearMap _ _ _)) (hU : Shtuka.Small U tr') (e : ∀ x y, tr' (x ⊗ₜ y) = tr x * y.trace)
    (prod : ∀ᶠ i in I.𝒰, ∀ g ∈ (U i).G, g ∈ (V i).G ∧ g ∈ (T i).G ∧ (U i).ρ g = (V i).ρ g ⊗ₜ (T i).ρ g)
    (sub : ∀ p, Good T p → I.Admissible (fun i => p i) → Good V p) (b : Low W fun _ : I => W.β ℤ_[ℓ]) (s : X.Small A)
    (g : GoodOutside X A T) (k : Spanning W X A T (Z W V 1)) (hp : Good U p) :
    ∀ᶠ ω in I.nearly fun i => W.above (p i), GoodAt W X A ω → ∀ x a, (fib W ω).Vec (Z W U 1) x a →
      Map (fib W ω) (X.tateBoxes W A (Z W V 1)) (X.tateBoxes W A (Z W V 1))
        (fun i => left ((matrixEquivTensor ι ℤ_[ℓ] O).symm (x i))) a := by
  have lZ : Low W (Z W V 1) := (HeightedPlaceSystem.HasShtukas.zFacts hV).low fun _ => one_pos
  have FV := facts hV b
  have FT := facts hT b
  have FU := facts hU b
  have VT := (facts hV FT.low).low
  have TV := facts hT FV.low
  have TZ := (facts hT lZ).low
  obtain ⟨p₁, p₂⟩ := HeightedPlaceSystem.HasShtukas.changes.product (s := 1) hV hT hU e (fun _ => one_pos) b prod
  have m₁ := (Map.generic VT FU.low p₂).comp <| (Map.generic FV.low VT (FV.map FT.low FT.unit)).comp <|
    .generic lZ FV.low (bdd_Z_right.1 (bdd_id lZ.toIsLattice))
  have m₂ := (Map.generic TV.low TZ (TV.map lZ (bdd_Z_left.1 (bdd_id lZ.toIsLattice)))).comp <|
    (Map.generic VT TV.low <| exchange hT b VT FV.low fun q hq a =>
      ((facts hV FT.low).loc b (sub q hq a) standard).mono fun ω h f m => h f 0 m.bdd).comp (.generic FU.low VT p₁)
  obtain ⟨f, hf, m₃⟩ := exists_action hT lZ s g k
  filter_upwards [FU.tfae hp standard, nearly_lattice lZ p, nearly_lattice FU.low p, nearly_lattice TZ p]
    with ω h L₁ L₂ L₃ g x a v
  have m := ((m₂.fibre L₂ L₃).comp <| Map.comp ⟨L₂, L₂, (h x a _ (.head _) _ (.tail _ (.head _))).1 (vec_Z.1 v)⟩ (m₁.fibre L₁ L₂)).tate s lZ TZ g
  refine (((Map.generic (low_tate s TZ) (low_tate s lZ) m₃).fibre m.right m.left).comp m).cast fun i =>
    hom_ext fun b z => tensor_ext fun a => ?_
  simp only [left, contract_op, entry_single, LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearMap.id_apply,
    LinearEquiv.coe_coe, rid_symm_apply, mk_apply, assoc_symm_tmul, LinearMap.rTensor_tmul, LinearMap.mulLeft_apply]
  induction x i with
  | tmul o u => simp [hf, ← Algebra.commutes, ← Algebra.smul_def]
  | add x y hx hy => simp only [add_mul, add_tmul, tmul_add, map_add, hx, hy, Matrix.add_apply]

end ShtukaTheory.Abelian.Vectors

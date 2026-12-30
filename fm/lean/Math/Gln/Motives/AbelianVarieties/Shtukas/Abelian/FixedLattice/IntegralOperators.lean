import Gln.Motives.AbelianVarieties.Shtukas.Abelian.FixedLattice.Lattice

set_option linter.unusedSectionVars false
noncomputable section
namespace ShtukaTheory.Abelian.Fixed
open Filter Shtuka Speed TensorProduct

variable {ℓ : ℕ} [Fact ℓ.Prime] {E : Type} [Ring E] [Algebra ℤ_[ℓ] E] {I : Index} [Module.Free ℤ_[ℓ] E]
  [Module.Finite ℤ_[ℓ] E] [StateTheory] [ElementFunctorNoiseTheory] [HeightAverageLaws] {W : HeightedPlaceSystem} [W.HasShtukas] [W.HasSpeed]
  {U : I → GalRep ℤ_[ℓ] E} {v : I → AlgebraicPrime} {tr : E →ₗ[ℤ_[ℓ]] ℤ_[ℓ]} {d : E →ₗ[ℤ_[ℓ]] E} {a b : ℝ}
  {P Q : I → Module.End ℤ_[ℓ] E} {z : I → E}

theorem EventuallyAtAnchoredPlaces.mono {p q} (h : EventuallyAtAnchoredPlaces W U v p) (k : ∀ σ ω, Anchored W U v σ ω → p σ ω → q σ ω) : EventuallyAtAnchoredPlaces W U v q :=
  Eventually.mono h fun ω h σ A => k σ ω A (h σ A)

theorem EventuallyAtAnchoredPlaces.and {p q} (h : EventuallyAtAnchoredPlaces W U v p) (k : EventuallyAtAnchoredPlaces W U v q) : EventuallyAtAnchoredPlaces W U v fun σ ω => p σ ω ∧ q σ ω :=
  (Eventually.and h k).mono fun _ h σ A => ⟨h.1 σ A, h.2 σ A⟩

variable (W U v z a) in
def VecAt : Prop := EventuallyAtAnchoredPlaces W U v fun σ ω => (W.fibre I ω fun _ => 1).Vec (Z W U 1) (fun i => (U i).conj (σ i) (z i)) a

namespace Bounded

theorem cast (h : Bounded W U v P a) (e : ∀ i z, P i z = Q i z) (le : a ≤ b) : Bounded W U v Q b :=
  EventuallyAtAnchoredPlaces.mono h fun _ _ _ h => h.cast (fun i z => by simp only [LinearMap.comp_apply, e]) le

theorem add (h : Bounded W U v P a) (k : Bounded W U v Q a) : Bounded W U v (fun i => P i + Q i) a :=
  (EventuallyAtAnchoredPlaces.and h k).mono fun _ _ _ h => (h.1.add h.2).cast (fun i z => by
    simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add]) le_rfl

theorem mul (s : Shtuka.Small U tr) (h : Bounded W U v P a) (k : Bounded W U v Q b) :
    Bounded W U v (fun i => P i ∘ₗ Q i) (a + b) :=
  (EventuallyAtAnchoredPlaces.and h k).mono fun _ _ A h =>
    have l := isLattice s A fun _ => 1
    ((h.1.comp h.2 l l l).of_eq <| A.mem.mono fun i m => LinearMap.ext fun z => by
      simp only [LinearMap.comp_apply, (U i).conj_inv_conj m]).mono (add_comm _ _).le

theorem int (s : Shtuka.Small U tr) {m : I → ℤ} (h : I.SizeLE (fun i => m i) a) : Bounded W U v (fun i => m i • .id) a :=
  Eventually.of_forall fun _ _ A => ((isLattice s A _).smul m a h).of_eq <| A.mem.mono fun i m => LinearMap.ext fun z => by
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, map_zsmul, (U i).conj_conj_inv m]

end Bounded

theorem VecAt.bounded (h : VecAt W U v a z) (s : Shtuka.Small U tr) (g : Good U fun i => (v i).p) :
    Bounded W U v (fun i => .mulLeft _ (z i)) a ∧ Bounded W U v (fun i => .mulRight _ (z i)) a := by
  have t := Z_tfae (W := W) s (fun _ => one_pos) g standard
  constructor <;> filter_upwards [t, h] with ω t h σ A
  · exact Fibre.Bdd.of_eq (((t _ a).out 1 2).1 (h σ A)) <| A.mem.mono fun i m => LinearMap.ext fun y => by
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, (U i).conj_map_mul m, (U i).conj_conj_inv m]
  · exact Fibre.Bdd.of_eq (((t _ a).out 1 3).1 (h σ A)) <| A.mem.mono fun i m => LinearMap.ext fun y => by
      simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, (U i).conj_map_mul m, (U i).conj_conj_inv m]

theorem VecAt.dagger (h : VecAt W U v a z) (w : HasWeight U tr (fun _ => d) 2)
    (c : ∀ i, ∀ σ ∈ (U i).G, ∀ z, d ((U i).conj σ z) = (U i).conj σ (d z)) : VecAt W U v a fun i => d (z i) :=
  EventuallyAtAnchoredPlaces.mono h fun _ _ A h =>
    have l := isLattice w.small A fun _ => 1
    have b : (W.generic I).Bdd (Z W U 1) (Z W U 1) (fun _ => d) 0 :=
      bdd_Z_Z.2 (HeightedPlaceSystem.HasSpeed.dagger w (fun _ => one_pos) (lowLattice_β W _ _))
    ((((W.generic_finer _).bdd b).vec h l l).of_eq (A.mem.mono fun i m => c i _ m _)).mono (by simp)

theorem vecAt_frob {E' : Type} [Ring E'] [Algebra ℤ_[ℓ] E'] [Module.Free ℤ_[ℓ] E'] [Module.Finite ℤ_[ℓ] E']
    {U' : I → GalRep ℤ_[ℓ] E'} {T : I → GalRep ℤ_[ℓ] (E ⊗[ℤ_[ℓ]] E')} (h : IsProduct T U U') (g : Good U fun i => (v i).p)
    (g' : Good U' fun i => (v i).p) (s : I.SizeLE (fun i => (v i).p) a) :
    VecAt W T v (a / 2) (fun i => (U i).ρ (v i).frob ⊗ₜ 1) ∧ VecAt W T v (a / 2) fun i => 1 ⊗ₜ (U' i).ρ (v i).frob := by
  obtain ⟨tr, tr₁, tr₂, d₁, d₂, sm, w₁, w₂, e⟩ := h.weights
  have one (i : I) : 0 < (1 : I → ℝ) i := one_pos
  have β := lowLattice_β (I := I) W ℤ_[ℓ] 1
  have F₂ := HeightedPlaceSystem.HasShtukas.facts w₂.small one β
  have F₁ := HeightedPlaceSystem.HasShtukas.facts w₁.small one F₂.low
  have p := (HeightedPlaceSystem.HasShtukas.changes.product w₁.small w₂.small sm e one β h.tmul).2
  suffices k : EventuallyAtAnchoredPlaces W T v fun σ ω => _ ∧ _ from ⟨k.mono fun _ _ _ => And.left, k.mono fun _ _ _ => And.right⟩
  filter_upwards [HeightedPlaceSystem.HasSpeed.frob w₁ one F₂.low g s standard, HeightedPlaceSystem.HasSpeed.frob w₂ one β g' s standard,
    nearly_isLattice F₂.low one standard fun i => (v i).p, nearly_isLattice F₁.low one standard fun i => (v i).p]
    with ω f₁ f₂ l₂ l₁ σ A
  have l := isLattice_Z.1 (isLattice sm A fun _ => 1)
  have l₀ := Fibre.isLattice_β (φ := W.fibre I ω fun _ => 1) ℤ_[ℓ]
  have fine := W.generic_finer (W.fibre I ω fun _ => 1)
  have k : ∀ᶠ i in I.𝒰, (W.frob (ω i) ∈ (U i).G ∧ W.frob (ω i) ∈ (U' i).G) ∧
      (T i).conj (σ i) ((U i).ρ (v i).frob ⊗ₜ 1) = (U i).ρ (W.frob (ω i)) ⊗ₜ 1 ∧
      (T i).conj (σ i) (1 ⊗ₜ (U' i).ρ (v i).frob) = 1 ⊗ₜ (U' i).ρ (W.frob (ω i)) := by
    filter_upwards [A.prime, g.notMem, g'.notMem, A.mem, A.frob, A.pri, h.tmul] with i a b b' c d e t
    have x := (U i).anchored_frob a b (t _ c).1 (t _ d).1 e
    have y := (U' i).anchored_frob a b' (t _ c).2.1 (t _ d).2.1 e
    have k (y z) : (T i).conj (σ i) (y ⊗ₜ z) = (U i).conj (σ i) y ⊗ₜ (U' i).conj (σ i) z := by
      simp [(t _ c).2.2, (t _ (inv_mem c)).2.2]
    exact ⟨⟨x.2.1, y.2.1⟩, by rw [k, x.2.2, (U' i).conj_map_one (t _ c).2.1], by rw [k, y.2.2, (U i).conj_map_one (t _ c).1]⟩
  constructor
  · exact vec_Z.2 <| (((fine.bdd p).comp ((f₁ (k.mono fun _ k => k.1.1)).1.comp (fine.bdd F₂.unit) l₀ l₂ l₁) l₀ l₁ l).of_eq <|
      k.mono fun i k => by rw [k.2.1]; rfl).mono (by push_cast; linarith)
  · exact vec_Z.2 <| (((fine.bdd p).comp ((fine.bdd F₁.unit).comp (f₂ (k.mono fun _ k => k.1.2)).1 l₀ l₂ l₁) l₀ l₁ l).of_eq <|
      k.mono fun i k => by rw [k.2.2]; rfl).mono (by push_cast; linarith)

end ShtukaTheory.Abelian.Fixed

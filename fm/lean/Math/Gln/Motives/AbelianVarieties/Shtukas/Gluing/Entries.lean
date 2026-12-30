import Gln.Motives.AbelianVarieties.Shtukas.Gluing.Pairs
import Gln.Motives.AbelianVarieties.Shtukas.Noise.IntegralMaps
import Gln.Motives.AbelianVarieties.Shtukas.Average.Defs
import Gln.Motives.AbelianVarieties.Shtukas.Basic.AlmostAllPlaces
import Gln.Motives.AbelianVarieties.Shtukas.Chart.BetaFlags

set_option linter.unusedSectionVars false
noncomputable section
namespace ShtukaTheory.Gluing
open Filter TensorProduct Theta Index

class Lists (W : HeightedPlaceSystem) : Prop where
  out {ℓ : ℕ} [Fact ℓ.Prime] {ι ι' κ : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype κ]
    {X : Family ℓ ι} {X' : Family ℓ ι'} [X.HasCurves] [X'.HasCurves] {I : Index}
    {M : Type} [AddCommGroup M] [Module ℤ_[ℓ] M] [Module.Free ℤ_[ℓ] M] [Module.Finite ℤ_[ℓ] M]
    {Y : I → W.Boxes ℤ_[ℓ] M} {x : I → X.Pt} {x' : I → X'.Pt} {f : I → _} {g : I → _} {K : I → ℝ} (p : I → ℕ) :
    W.LowLattice Y (fun _ => 1) → X.Small x → X'.Small x' → I.Moderate K →
    (∀ᶠ i in I.𝒰, Covers κ X X' (x i) (x' i) (f i) (g i) (K i)) →
    ∀ᶠ ω in I.nearly fun i => W.above (p i), ∀ (c : I → TensorLinearMaps ℓ ι' ι' M) (b : ℝ),
      (∀ j k, (W.fibre I ω fun _ => 1).Bdd (X.tateBoxes W x fun _ => W.β ℤ_[ℓ]) (X.tateBoxes W x Y)
        (fun i => sandwich (g i j) (c i) (f i k)) b) →
      ∃ b, (W.fibre I ω fun _ => 1).Bdd (X'.tateBoxes W x' fun _ => W.β ℤ_[ℓ]) (X'.tateBoxes W x' Y) c b

variable {ℓ : ℕ} [Fact ℓ.Prime] {ι ι' κ : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype κ]
  {M M' : Type} [AddCommGroup M] [Module ℤ_[ℓ] M] [AddCommGroup M'] [Module ℤ_[ℓ] M']
  {X : Family ℓ ι} {X' : Family ℓ ι'} {W : HeightedPlaceSystem} {I : Index} {N : I → ℤ}

variable (ℓ) in
def Den (N : I → ℤ) (c : I → M) : Prop := ∃ (d : _) (e : I → M), I.IntSize d 0 ∧ I.Null ℤ_[ℓ] fun i => d i • c i - N i • e i

theorem Den.sum {c : κ → I → M} (h : ∀ k, Den ℓ N (c k)) (s : Finset κ) : Den ℓ N fun i => ∑ k ∈ s, c k i := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨_, 0, intSize_const one_ne_zero, Null.zero.of_eq (by simp)⟩
  | cons k s _ ih =>
    obtain ⟨d, e, z, n⟩ := h k
    obtain ⟨d', e', z', n'⟩ := ih
    exact ⟨_, fun i => d' i • e i + d i • e' i, add_zero (0 : ℝ) ▸ z.int_mul z',
      ((n.zsmul d').add (n'.zsmul d)).of_eq fun i => by simp only [Finset.sum_cons]; module⟩

section
variable {A A' : Type} [AddCommGroup A] [Module ℤ_[ℓ] A] [AddCommGroup A'] [Module ℤ_[ℓ] A']

theorem Den.of_sum {c : κ → κ → I → A →ₗ[ℤ_[ℓ]] M} {c' : I → A' →ₗ[ℤ_[ℓ]] M'} (den : ∀ j k, Den ℓ N (c j k))
    (g : κ → I → M →ₗ[ℤ_[ℓ]] M') (f : κ → I → A' →ₗ[ℤ_[ℓ]] A)
    (h : ∀ᶠ i in I.𝒰, ∑ j, ∑ k, g j i ∘ₗ c j k i ∘ₗ f k i = c' i) : Den ℓ N c' := by
  have each (j k : κ) : Den ℓ N fun i => g j i ∘ₗ c j k i ∘ₗ f k i :=
    let ⟨d, e, s, n⟩ := den j k
    ⟨d, fun i => g j i ∘ₗ e i ∘ₗ f k i, s, ((n.comp_right (f k)).comp_left (g j)).of_eq fun i => by ext; simp⟩
  obtain ⟨d, e, s, n⟩ := Den.sum (fun j => Den.sum (each j) .univ) .univ
  exact ⟨d, e, s, n.congr (h.mono fun i h => by rw [← h])⟩

theorem bdd_of_null [StateTheory] [ElementFunctorNoiseTheory] [Module.Free ℤ_[ℓ] M] [Module.Finite ℤ_[ℓ] M] [Module.Free ℤ_[ℓ] A]
    [Module.Finite ℤ_[ℓ] A] {φ : W.Fibre I} {Z : I → W.Boxes ℤ_[ℓ] A} {Z' : I → W.Boxes ℤ_[ℓ] M} (l : φ.IsLattice Z)
    (l' : φ.IsLattice Z') {s a : ℝ} (hN : I.IntSize N s) {c e : I → A' →ₗ[ℤ_[ℓ]] M'} {c' e' u w : I → A →ₗ[ℤ_[ℓ]] M}
    {d d'} (hd : I.IntSize d 0) (hd' : I.IntSize d' 0) (null : I.Null ℤ_[ℓ] fun i => d i • c i - N i • e i)
    (null' : I.Null ℤ_[ℓ] fun i => d' i • c' i - N i • e' i) (fit : φ.Bdd Z Z' u a)
    (g : I → M' →ₗ[ℤ_[ℓ]] M) (f : I → A →ₗ[ℤ_[ℓ]] A') (g₂ : I → M →ₗ[ℤ_[ℓ]] M) (f₂ : I → A →ₗ[ℤ_[ℓ]] A)
    (hc : ∀ i, c' i = g i ∘ₗ c i ∘ₗ f i) (hu : ∀ i, u i = g₂ i ∘ₗ e' i ∘ₗ f₂ i)
    (hw : ∀ i, w i = g₂ i ∘ₗ (g i ∘ₗ e i ∘ₗ f i) ∘ₗ f₂ i) : φ.Bdd Z Z' w a := by
  have n : I.Null ℤ_[ℓ] fun i => d i • u i - d' i • w i :=
    .of_zsmul (((((((null.comp_right f).comp_left g).zsmul d').sub (null'.zsmul d)).comp_right f₂).comp_left g₂).of_eq
      fun i => by
        ext
        simp only [hc, hu, hw, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_zsmul]
        module) hN
  exact (((fit.zsmul l l' hd.int_sizeLE).congr_null n).of_zsmul l l' hd').mono (add_zero a).le

end

theorem Covers.inverses {x x' f g K} (h : Covers κ X X' x x' f g K) :
    ∃ e : (κ → Matrix ι ι' ℤ_[ℓ]) × (κ → Matrix ι' ι ℤ_[ℓ]), ∑ k, f k * e.1 k = 1 ∧ ∑ k, e.2 k * g k = 1 := by
  obtain ⟨v, hv⟩ : ∃ v : AlgebraicPrime, v.p = 0 := ⟨_, AlgebraicPrime.base_p (.inl rfl)⟩
  choose A hA _ using fun k => (h.hom k).1 v hv
  choose A' hA' _ using fun k => (h.hom k).2 v hv
  obtain ⟨B, e⟩ := h.onto hv hA
  obtain ⟨B', e'⟩ := h.into hv hA'
  let φ (A : Matrix ι' ι ℤ) := (X'.betti x' v).val * A.map (Int.cast : ℤ → ℤ_[ℓ]) * (X.betti x v)⁻¹.val
  let ψ (B : Matrix ι ι' ℤ) := (X.betti x v).val * B.map (Int.cast : ℤ → ℤ_[ℓ]) * (X'.betti x' v)⁻¹.val
  have key {A : κ → _} {B : κ → _} (e : ∑ k, A k * B k = (1 : Matrix ι' ι' ℤ)) : ∑ k, φ (A k) * ψ (B k) = 1 := by
    have := congrArg (fun u => (X'.betti x' v).val * (Int.castRingHom ℤ_[ℓ]).mapMatrix u * (X'.betti x' v)⁻¹.val) e
    simp only [map_one, mul_one, Units.mul_inv, map_sum, Finset.mul_sum, Finset.sum_mul] at this
    refine (Finset.sum_congr rfl fun k _ => ?_).trans this
    simp only [φ, ψ, RingHom.mapMatrix_apply, Matrix.map_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (X.betti x v)⁻¹.val, Units.inv_mul, Matrix.one_mul]
    rfl
  refine ⟨(fun k => ψ (B k), fun k => φ (B' k)), (Finset.sum_congr rfl fun k _ => ?_).trans (key e),
    (Finset.sum_congr rfl fun k _ => ?_).trans (key e')⟩ <;> congr 1
  · simp only [φ]; rw [← hA k, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  · simp only [ψ]; rw [← hA' k, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]

theorem sandwich_natCast (m : ℕ) (c : TensorLinearMaps ℓ ι ι M) : sandwich (m : Matrix ι ι ℤ_[ℓ]) c (m : Matrix ι ι ℤ_[ℓ]) = (m * m : ℤ) • c := by
  have := sandwich_sum (.range m) (.range m) (fun _ => (1 : Matrix ι ι ℤ_[ℓ])) c fun _ => (1 : Matrix ι ι ℤ_[ℓ])
  rw [← Nat.cast_mul, natCast_zsmul]
  simpa [mul_smul] using this

theorem twist_sandwich (γ : GL ι ℤ_[ℓ]) (γ' : GL ι' ℤ_[ℓ]) (r : Module.End ℤ_[ℓ] M) (g : Matrix ι ι' ℤ_[ℓ]) (e)
    (f : Matrix ι' ι ℤ_[ℓ]) :
    twist γ r (sandwich (γ⁻¹.val * g * γ'.val) e (γ'⁻¹.val * f * γ.val)) = sandwich g (twist γ' r e) f := by
  simp only [twist, sandwich_lTensor, sandwich_sandwich, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
  rw [Matrix.mul_assoc _ γ.val, Units.mul_inv, Matrix.mul_one]

variable [StateTheory] [ElementFunctorNoiseTheory] [HeightAverageLaws] [Theta.Theorem W] [Theta.Corollary W] [X.HasCurves] [X'.HasCurves]
  [Module.Free ℤ_[ℓ] M] [Module.Finite ℤ_[ℓ] M] {Y : I → W.Boxes ℤ_[ℓ] M} {φ : W.Fibre I}

theorem low_β : W.LowLattice (fun _ : I => W.β ℤ_[ℓ]) fun _ => 1 :=
  ⟨Fibre.isLattice_β _, fun _ _ _ _ => .of_neutral (.of_forall fun _ => W.height_chart _ (Chart.isChart_digits _ _ _))⟩

variable (X Y φ) in
structure Ready (x : I → X.Pt) : Prop where
  small : X.Small x
  src : φ.IsLattice (X.tateBoxes W x fun _ => W.β ℤ_[ℓ])
  tgt : φ.IsLattice (X.tateBoxes W x Y)

theorem through (low : W.LowLattice Y fun _ => 1) {x x'} (r : Ready X Y φ x) (r' : Ready X' Y φ x')
    {f : I → κ → _} {g : I → κ → _} {K : I → ℝ} {a b : ℝ} {c : I → TensorLinearMaps ℓ ι' ι' M} {u : I → _} (hK : I.SizeLE K a)
    (hom : ∀ᶠ i in I.𝒰, ∑ k, f i k * g i k = u i ∧ ∀ k, X.IsHom X' (x i) (x' i) (f i k) (K i) ∧ X'.IsHom X (x' i) (x i) (g i k) (K i))
    (h : ∀ j k, φ.Bdd (X.tateBoxes W x fun _ => W.β ℤ_[ℓ]) (X.tateBoxes W x Y) (fun i => sandwich (g i j) (c i) (f i k)) b) :
    φ.Bdd (X'.tateBoxes W x' fun _ => W.β ℤ_[ℓ]) (X'.tateBoxes W x' Y) (fun i => sandwich (u i) (c i) (u i)) (a + b + a) := by
  have hf (k) := (W.generic_finer φ).bdd (Corollary.hom r.small r'.small low (hom.mono fun _ h => (h.2 k).1) hK).bdd
  have hg (k) := (W.generic_finer φ).bdd (Corollary.hom r'.small r.small low_β (hom.mono fun _ h => (h.2 k).2) hK).bdd
  refine (Fibre.Bdd.sum (s := .univ) fun j _ => Fibre.Bdd.sum (s := .univ) fun k _ =>
    (hf j).comp ((h j k).comp (hg k) r'.src r.src r.tgt) r'.src r.tgt r'.tgt).of_eq (hom.mono fun i e => ?_)
  rw [← e.1, sandwich_sum]
  simp only [← sandwich_sandwich]
  rfl

theorem steps (low : W.LowLattice Y fun _ => 1) {x y x' y'} (rx : Ready X Y φ x) (ry : Ready X Y φ y) (rx' : Ready X' Y φ x')
    (ry' : Ready X' Y φ y') {f : I → _} {g : I → _} {Hf : I → _} {Hg : I → _} {C a : ℝ} {K : I → ℝ} {c : I → TensorLinearMaps ℓ ι' ι' M}
    (a0 : 0 ≤ a) (sK : I.SizeLE K a)
    (link : ∀ᶠ i in I.𝒰, Linked κ X X' (x i) (y i) (x' i) (y' i) (f i) (g i) (Hf i) (Hg i) C (K i))
    (lists : ∀ (c : I → TensorLinearMaps ℓ ι' ι' M) (b : ℝ),
      (∀ j k, φ.Bdd (X.tateBoxes W x fun _ => W.β ℤ_[ℓ]) (X.tateBoxes W x Y) (fun i => sandwich (g i j) (c i) (f i k)) b) →
      ∃ b, φ.Bdd (X'.tateBoxes W x' fun _ => W.β ℤ_[ℓ]) (X'.tateBoxes W x' Y) c b)
    (key : ∀ (f : I → _) (g : I → _) {r a}, 0 ≤ a → I.SizeLE r a → (∀ᶠ i in I.𝒰, Hf i (f i) (r i) ∧ Hg i (g i) (r i)) →
      φ.Bdd (X.tateBoxes W y fun _ => W.β ℤ_[ℓ]) (X.tateBoxes W y Y) (fun i => sandwich (g i) (c i) (f i)) (2 * a)) :
    φ.Bdd (X'.tateBoxes W y' fun _ => W.β ℤ_[ℓ]) (X'.tateBoxes W y' Y) c 0 := by
  obtain ⟨α, fac⟩ := I.skolem (link.mono fun _ h => h.factor)
  obtain ⟨α', fac⟩ := I.skolem fac
  obtain ⟨β, fac⟩ := I.skolem fac
  obtain ⟨β', fac⟩ := I.skolem fac
  choose b hb using fun j j' => lists (fun i => sandwich (β i j) (c i) (β' i j')) (a + 2 * a + a) fun k k' => by
    simpa only [sandwich_one] using through low ry rx (f := α') (g := α) (u := fun _ => 1) sK
      (c := fun i => sandwich (g i k) (sandwich (β i j) (c i) (β' i j')) (f i k'))
      (fac.mono fun _ h => ⟨h.1, fun l => ⟨(h.2.2.1 l).2.1, (h.2.2.1 l).1⟩⟩) fun l l' =>
      (key (fun i => β' i j' * f i k' * α' i l') (fun i => α i l * g i k * β i j) a0 sK
        (fac.mono fun _ h => ⟨(h.2.2.2 j' k' l').1, (h.2.2.2 j k l).2⟩)).of_eq <| .of_forall fun i => by
        simp only [sandwich_sandwich, Matrix.mul_assoc]
  obtain ⟨b₀, hb₀⟩ := Finite.exists_le (Function.uncurry b)
  have int := through low rx' ry' (f := β') (g := β) (c := c) (u := fun _ => 1) sK
    (fac.mono fun _ h => ⟨h.2.1, fun l => ⟨(h.2.2.1 l).2.2.2, (h.2.2.1 l).2.2.1⟩⟩) fun j k => (hb j k).mono (hb₀ (j, k))
  simp only [sandwich_one] at int
  obtain ⟨m, spl⟩ := I.skolem (link.mono fun _ h => h.split)
  obtain ⟨f', spl⟩ := I.skolem spl
  obtain ⟨g', spl⟩ := I.skolem spl
  obtain ⟨μ, μ0, hm⟩ := (sK.moderate.of_le (m := fun i => m i) (spl.mono fun _ h => by simpa using h.2.1)).exists_hasSize
    (spl.mono fun _ h => Nat.one_le_cast.2 h.1)
  have sz := hm.sqrt.sizeLE.const_mul C
  have bound := through low ry ry' (f := f') (g := g') (c := c) (u := fun i => (m i : Matrix ι' ι' ℤ_[ℓ])) sz
    (spl.mono fun _ h => ⟨h.2.2.1, fun k => ⟨(h.2.2.2 k).1, (h.2.2.2 k).2.1⟩⟩) fun j k =>
      key (f' · k) (g' · j) (by positivity) sz (spl.mono fun _ h => ⟨(h.2.2.2 k).2.2.1, (h.2.2.2 j).2.2.2⟩)
  simp only [sandwich_natCast] at bound
  exact (bound.cancel int ry'.src ry'.tgt ((hm.mul hm).cast (by simp) rfl)).mono (by linarith)

theorem den_of_covers {x : I → X.Pt} {x' : I → X'.Pt} {f : I → _} {g : I → _} {K : I → ℝ} {c : I → TensorLinearMaps ℓ ι' ι' M}
    (cov : ∀ᶠ i in I.𝒰, Covers κ X X' (x i) (x' i) (f i) (g i) (K i))
    (den : ∀ j k, Den ℓ N fun i => sandwich (g i j) (c i) (f i k)) : Den ℓ N c := by
  obtain ⟨u, hu⟩ := I.skolem (cov.mono fun _ h => h.inverses)
  refine Den.of_sum den (fun j i => onTate M ((u i).2 j)) (fun k i => onTate ℤ_[ℓ] ((u i).1 k)) (hu.mono fun i h => ?_)
  change ∑ j, ∑ k, sandwich ((u i).2 j) (sandwich (g i j) (c i) (f i k)) ((u i).1 k) = _
  simp only [sandwich_sandwich, ← sandwich_sum, h.1, h.2, sandwich_one]

theorem ready_conj (low : W.LowLattice Y fun _ => 1) (D : Rational X) {x : I → X.Pt} (hx : X.Small x) (σ : I → GalQ) {ω Δ}
    (lat : (W.fibre I ω Δ).IsLattice Y) (g : ∀ᶠ i in I.𝒰, X.Good (D.conj (σ i) (x i)) (W.pri (ω i))) :
    Ready X Y (W.fibre I ω Δ) fun i => D.conj (σ i) (x i) :=
  have s : X.Small fun i => D.conj (σ i) (x i) := by simpa only [Family.Small, D.h_conj] using hx
  ⟨s, (Theta.Theorem.props s low_β).good g (Fibre.isLattice_β _), (Theta.Theorem.props s low).good g lat⟩

variable (W) in
theorem entries_of [Lists W] : Entries W := by
  constructor
  intro ℓ _ ι ι' κ _ _ _ _ _ X X' _ _ D D' I M _ _ _ _ Y v H x x' Hf Hg ρ C s K c N low hx hx' hK hN prime ⟨B, hH⟩ rel hyp
  obtain ⟨f, rel⟩ := I.skolem rel
  obtain ⟨g, rel⟩ := I.skolem rel
  obtain ⟨a, a0, sK⟩ : ∃ a ≥ 0, I.SizeLE K a := let ⟨a, h⟩ := hK; ⟨_, le_max_right a 0, h.mono (le_max_left _ _)⟩
  have := W.neBot_anchored (hH.mono fun _ h => h.1) (.of_forall prime)
  obtain ⟨d, e, hd, null⟩ : Den ℓ N c := den_of_covers (rel.mono fun _ h => h.1) fun j k => by
    obtain ⟨ω, h⟩ := hyp.exists
    obtain ⟨d, e, s, n, -⟩ := h (f · k) (g · j) K a a0 sK (rel.mono fun _ h => ⟨(h.2.1 k).1, (h.2.1 j).2⟩)
    exact ⟨d, e, s, n⟩
  refine ⟨d, e, hd, null, ?_⟩
  have load := HeightedPlaceSystem.load_above (W := W) (I := I) (fun i => (v i).p) (.of_forall fun _ => one_pos)
  have le := W.nearly_anchored_le_above (hH.mono fun _ h => h.2) v
  have ready {ι} [Fintype ι] [DecidableEq ι] {X : Family ℓ ι} [X.HasCurves] {x : I → X.Pt} (hx : X.Small x) :
      ∀ᶠ ω in I.nearly fun i => W.anchored (H i) (v i), Ready X Y (W.fibre I ω fun _ => 1) x :=
    le <| ((load.isLattice (Theta.Theorem.props hx low_β).low).and (load.isLattice (Theta.Theorem.props hx low).low)).mono
      fun _ h => ⟨hx, h.1, h.2⟩
  filter_upwards [hyp, ready hx, ready hx', le (load.isLattice low), W.nearly_anchored (hH.mono fun _ h => h.1) v,
    le (Lists.out _ low hx hx' hK (rel.mono fun _ h => h.1))] with ω hyp rx rx' lat anch lists
  have here := (rel.and anch).mono fun i h => W.prime_eq_mover_smul h.2.1 ▸ h.1.2.2 _ h.2.2
  refine steps low rx (ready_conj low D hx _ lat (here.mono fun _ h => h.1)) rx'
    (ready_conj low D' hx' _ lat (here.mono fun _ h => h.2.1)) a0 sK (here.mono fun _ h => h.2.2) lists fun f g r a a0 hr h => ?_
  obtain ⟨d', e', hd', null', fit⟩ := hyp _ _ r a a0 hr h
  let γ (i) := D.gal (W.mover (v i) (ω i)) (x i)
  let γ' (i) := D'.gal (W.mover (v i) (ω i)) (x' i)
  have ry := ready_conj low D hx _ lat (here.mono fun _ h => h.1)
  exact bdd_of_null ry.src ry.tgt hN (c := c) (e := e) (e' := e')
    (c' := fun i => sandwich ((γ i)⁻¹.val * g i * (γ' i).val) (c i) ((γ' i)⁻¹.val * f i * (γ i).val)) hd hd' null null' fit
    (fun i => onTate M ((γ i)⁻¹.val * g i * (γ' i).val)) (fun i => onTate ℤ_[ℓ] ((γ' i)⁻¹.val * f i * (γ i).val))
    (fun i => (ρ (W.mover (v i) (ω i))).lTensor _ ∘ₗ onTate M (γ i).val) (fun i => onTate ℤ_[ℓ] (γ i)⁻¹.val)
    (fun _ => rfl) (fun _ => rfl) fun i => (twist_sandwich (γ i) (γ' i) _ (g i) (e i) (f i)).symm

end ShtukaTheory.Gluing

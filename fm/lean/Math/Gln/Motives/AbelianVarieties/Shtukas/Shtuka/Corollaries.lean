import Gln.Motives.AbelianVarieties.Shtukas.Shtuka.Lemmas
import Gln.Motives.AbelianVarieties.Shtukas.Shtuka.Frames
import Gln.Motives.AbelianVarieties.Shtukas.Shtuka.TraceForm
import Gln.Motives.AbelianVarieties.Shtukas.Noise.Basic

set_option linter.unusedSectionVars false

noncomputable section
namespace ShtukaTheory.Shtuka
open MeasureTheory Filter Topology TensorProduct

variable {I : Index} {R O M M' N : Type} [CommRing R] [Adic R] [Ring O] [Algebra R O]
  [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] [AddCommGroup N] [Module R N]
  {W : HeightedPlaceSystem} {V : I → GalRep R O} {tr : O →ₗ[R] R} {φ : W.Fibre I}
  {Y : I → W.Boxes R M} {Y' : I → W.Boxes R M'} {Y'' : I → W.Boxes R N} {a : ℝ} {s Δ : I → ℝ} {p : I → ℕ}

namespace ShtukaCorollaries

theorem bdd_congr {f g : I → M →ₗ[R] M'} (h : φ.Bdd Y Y' f a) (e : ∀ᶠ i in I.𝒰, f i = g i) : φ.Bdd Y Y' g a :=
  fun n t t' x y z w => (h n t t' x y z w).of_eq (e.mono fun i e => by rw [e])

theorem bdd_ext {f g : I → M →ₗ[R] M'} (h : φ.Bdd Y Y' f a) (e : ∀ i, f i = g i) : φ.Bdd Y Y' g a :=
  bdd_congr h (.of_forall e)

theorem ratio_self (t : I → ℕ) : I.SizeLE (fun i => (Adic.L R : ℝ) ^ t i / (Adic.L R : ℝ) ^ t i) (-0) :=
  (Index.SizeLE.const 1).cast (fun _ => (div_self (pow_pos (Adic.pos_real R) _).ne').symm) (by simp)

theorem bdd_zsmul {f : I → M →ₗ[R] M'} (h : φ.Bdd Y Y' f a) [Module.Finite R M] [Module.Finite R M'] (m : ℤ) :
    φ.Bdd Y Y' (fun i => m • f i) a := fun n t t' x y z w => by
  have k := h n t t' x y z w
  induction m using Int.induction_on with
  | zero => exact Fibre.Mor.zero.ext fun i => Res.mk_surjective.forall.2 (by simp)
  | succ m ih => exact (ih.add k).ext fun i => Res.mk_surjective.forall.2 (by simp [add_smul])
  | pred m ih => exact (ih.sub k).ext fun i => Res.mk_surjective.forall.2 (by simp [sub_smul])

variable [StateTheory]

theorem after {f : I → M →ₗ[R] M'} {g : I → M' →ₗ[R] N} (hg : φ.Bdd Y' Y'' g 0) (hf : φ.Bdd Y Y' f a)
    (l : φ.IsLattice Y) (l' : φ.IsLattice Y') (l'' : φ.IsLattice Y'') : φ.Bdd Y Y'' (fun i => g i ∘ₗ f i) a :=
  fun n t t' x y z w => ((hg n t' t' x z z (ratio_self t')).comp (hf n t t' x y z w) (l.box n t x y).toState
    (l'.box n t' x z).toState (l''.box n t' x z).toState).ext fun _ _ => Res.map_map ..

theorem before {f : I → M →ₗ[R] M'} {g : I → M' →ₗ[R] N} (hg : φ.Bdd Y' Y'' g a) (hf : φ.Bdd Y Y' f 0)
    (l : φ.IsLattice Y) (l' : φ.IsLattice Y') (l'' : φ.IsLattice Y'') : φ.Bdd Y Y'' (fun i => g i ∘ₗ f i) a :=
  fun n t t' x y z w => ((hg n t t' x y z w).comp (hf n t t x y y (ratio_self t)) (l.box n t x y).toState
    (l'.box n t x y).toState (l''.box n t' x z).toState).ext fun _ _ => Res.map_map ..

theorem cancel [ElementFunctorNoiseTheory] [Module.Free R M] [Module.Finite R M] [Module.Free R M'] [Module.Finite R M']
    {f : I → M →ₗ[R] M'} {m : I → ℤ} (h : φ.Bdd Y Y' (fun i => m i • f i) a) (small : I.Negligible fun i => m i)
    (ne : ∀ᶠ i in I.𝒰, m i ≠ 0) (l : φ.IsLattice Y) (l' : φ.IsLattice Y') : φ.Bdd Y Y' f a := by
  have hm : I.IntSize m 0 := Index.Negligible.hasSize small.abs (ne.mono fun i h => mod_cast Int.one_le_abs h)
  rw [ElementFunctorNoiseTheory.bdd_iff l l'] at h ⊢
  intro τ x hx
  obtain ⟨y, hy, z, hz, rfl⟩ := (ElementFunctorNoiseTheory.balls l).divide (τ := τ) hm (x := x) (by simpa using hx)
  rw [(ElementFunctorNoiseTheory.balls l).nonpos le_rfl, AddSubgroup.mem_bot] at hy
  rw [hy, zero_add, Fibre.act_smul, ← Fibre.act_zsmul]
  exact h τ z hz

omit [StateTheory] in
theorem exists_admissible (I : Index) : ∃ x, I.Admissible x :=
  ⟨_, I.hasSize_exp_sqrt.sizeLE, fun k => (Index.Poly.unit.pow k).le_exp_sqrt.mono fun _ a => (le_abs_self _).trans a⟩

omit [StateTheory] in
theorem large_mul {x : I → ℝ} (hx : I.Admissible x) (hp : Good V p) : Large fun i => (p i : ℝ) ^ 1 * x i := fun k => by
  filter_upwards [hx.large k, hp.prime] with i a b
  exact a.trans (le_mul_of_one_le_left ((pow_nonneg (I.U_nonneg i) k).trans a) (by simpa using b.one_le))

end ShtukaCorollaries

open ShtukaCorollaries

namespace Core
variable (c : Core W V tr s Y)
include c

theorem frob {θ : ℝ} (hp : Good V p) (ha : I.SizeLE (fun i => p i) a) (hθ : 0 ≤ θ) (hΔ : I.Negligible (Δ / s))
    (h : ∃ C : ℝ, ∀ᶠ i in I.𝒰, ∀ v : AlgebraicPrime, v.p.Prime → C ≤ v.p → v.p ∉ (V i).S → v.frob ∈ (V i).G →
      ∃ u : ℤ, tr ((V i).ρ v.frob) = u ∧ |(u : ℝ)| ≤ C * (v.p : ℝ) ^ θ) :
    HoldsAtPlacesOverPrimeSequence W V p fun ω => (W.fibre I ω Δ).Bdd (tensor W V s Y) Y
      (fun i => contr M (formAt tr ((V i).ρ (W.frob (ω i))))) (θ * a) := by
  obtain ⟨x, hx⟩ := exists_admissible I
  have pos : 0 ≤ a := (Index.HasSize.one (I := I)).sizeLE_iff.1 (ha.of_le (hp.prime.mono fun i h => by simpa using h.one_le))
  simpa using c.form tr p (fun _ => 1) x Δ (θ * a) hp (hp.moderate.pow 1) hx (mul_nonneg hθ pos)
    (smallOn_of_rpow (hx := large_mul hx hp) (ha := by simpa using ha.mul_negligible hx.negligible) (hθ := hθ) (h := h) ..) hΔ

theorem frob_zero (hV : Small V tr) (hp : Good V p) (ha : I.Negligible fun i => p i) (hΔ : I.Negligible (Δ / s)) :
    HoldsAtPlacesOverPrimeSequence W V p fun ω => (W.fibre I ω Δ).Bdd (tensor W V s Y) Y (fun i => contr M (formAt tr ((V i).ρ (W.frob (ω i))))) 0 := by
  obtain ⟨x, hx⟩ := exists_admissible I
  simpa using c.form tr p (fun _ => 1) x Δ 0 hp (hp.moderate.pow 1) hx le_rfl
    (hV.smallOn ⟨(ha.pow 1).mul hx.negligible, large_mul hx hp⟩) hΔ

theorem into_of_frame {f : I → M' →ₗ[R] O ⊗[R] M} (e : ℕ) (v : Fin (Module.finrank R O) → I → AlgebraicPrime)
    (l : W.LowLattice Y' s) (hΔ : I.HasSize (Δ / s) 0) (fr : ∀ᶠ i in I.𝒰, (V i).IsFrame e fun j => (v j i).frob)
    (good : ∀ j, Good V fun i => (v j i).p) (small : ∀ j, I.Negligible fun i => (v j i).p)
    (h : ∀ j, HoldsAtPlacesOverPrimeSequence W V (fun i => (v j i).p) fun ω => ∀ σ, Anchored W V (v j) σ ω →
      (W.fibre I ω Δ).Bdd Y' Y (fun i => contr M (formAt tr ((V i).ρ (W.frob (ω i)))) ∘ₗ f i) a) :
    (W.generic I).Bdd Y' (tensor W V s Y) f a := fun n t t' x y z w =>
  c.mor_of_frame _ _ n t' _ e v Δ (l.box n t x y) (l.low n t x y) x z hΔ fr good small fun j =>
    (h j).mono fun _ k σ an => (k σ an n t t' x y z w).ext fun _ _ => (Res.map_map ..).symm

theorem into [Chebotarev] (hV : Small V tr) {f : I → M' →ₗ[R] O ⊗[R] M} (l : W.LowLattice Y' s) (hΔ : I.HasSize (Δ / s) 0)
    (h : AtWindow W V fun ω => (W.fibre I ω Δ).Bdd Y' Y (fun i => contr M (formAt tr ((V i).ρ (W.frob (ω i)))) ∘ₗ f i) a) :
    (W.generic I).Bdd Y' (tensor W V s Y) f a := by
  obtain ⟨x, B, hx, r, h⟩ := h
  obtain ⟨e, v, fr, k⟩ := hV.exists_frame_primes hx.large r
  have g j := good_of_window (V := V) hx ((k j).mono fun _ h => h.1)
  exact c.into_of_frame e v l hΔ fr (fun j => (g j).1) (fun j => (g j).2.negligible)
    fun j => (h _ (k j)).mono fun _ b _ _ => b

theorem mor_of_window [Chebotarev] (hV : Small V tr) {X : I → Type} [∀ i, AddCommGroup (X i)] {y : ∀ i, W.Flag (X i)}
    {D : ∀ i, AddSubgroup (X i)} {n t : I → ℕ} {f : ∀ i, X i →+ Res R (O ⊗[R] M) (n i)}
    (b : (W.generic I).Box y D) (l : W.Low y s) (hn : I.Modulus n) (ht : t ≤ n) (hΔ : I.HasSize (Δ / s) 0)
    (h : AtWindow W V fun ω => (W.fibre I ω Δ).Mor y (fun i => Y i (n i) (t i))
      fun i => (Res.map (n i) (contr M (formAt tr ((V i).ρ (W.frob (ω i)))))).comp (f i)) :
    (W.generic I).Mor y (fun i => tensor W V s Y i (n i) (t i)) f := by
  obtain ⟨x, B, hx, r, h⟩ := h
  obtain ⟨e, v, fr, k⟩ := hV.exists_frame_primes hx.large r
  have g j := good_of_window (V := V) hx ((k j).mono fun _ h => h.1)
  exact c.mor_of_frame _ _ n t f e v Δ b l hn ht hΔ fr (fun j => (g j).1) (fun j => (g j).2.negligible)
    fun j => (h _ (k j)).mono fun _ b _ _ => b

end Core

variable [StateTheory] [ElementFunctorNoiseTheory] [HeightAverageLaws] [Chebotarev] [Module.Free R M] [Module.Finite R M]

theorem Core.unit (c : Core W V tr s Y) (hV : Small V tr) (hs : ∀ i, 0 < s i) (l : W.LowLattice Y s) :
    (W.generic I).Bdd Y (tensor W V s Y) (fun _ => TensorProduct.mk R O M 1) 0 := by
  obtain ⟨x, hx⟩ := exists_admissible I
  obtain ⟨B, r, h⟩ := hV.smallOn hx
  refine c.into hV l (standard_self hs) ⟨x, B, hx, r, fun p hp => ?_⟩
  have g := (good_of_window hx (hp.mono fun _ h => h.1)).1
  refine (HoldsAtPlacesOverPrimeSequence.goodPlace W g).mono fun ω ⟨g, e⟩ => (W.generic_finer _).bdd ?_
  obtain ⟨m, u, hm, hu, k⟩ := h (fun i => W.pri (ω i)) (by
    filter_upwards [hp, e, g.prime, g.notMem, g.degOne] with i a e b c d
    exact ⟨by simpa [e] using a.1, by simpa [e] using a.2, ((V i).place_mem b c).2 d⟩)
  refine cancel (bdd_congr (l.smul u 0 hu) ?_) hm (k.mono fun _ h => h.1) l.toIsLattice l.toIsLattice
  filter_upwards [k, g.prime, g.notMem, g.degOne] with i k b c d
  ext y
  simp [← Int.cast_smul_eq_zsmul R, ← k.2, (V i).place_eq b c d, mul_smul]

variable (W) in
class HasSteps : Prop extends HasCore W where
  steps {I : Index} {R O M : Type} [CommRing R] [Adic R] [Ring O] [Algebra R O] [AddCommGroup M] [Module R M]
      [Module.Free R M] [Module.Finite R M] {V : I → GalRep R O} {tr} {s : I → ℝ} {Y : I → W.Boxes R M} :
    Small V tr → (∀ i, 0 < s i) → W.LowLattice Y s → Out W V s Y ∧ Local W V s Y ∧
      ∀ {p : I → ℕ} (j : I → ℕ) {Δ : I → ℝ}, Good V p → I.Negligible (Δ / s) → HoldsAtPlacesOverPrimeSequence W V p fun ω => Shifts W V s Y ω j Δ

namespace ShtukaCorollaries

omit [Module.Free R M] [Module.Finite R M] in
theorem casimir_right (h : IsTrace tr) {c : O ⊗[R] O} {m : ℤ} (hc : ∀ z, contr O (formAt tr z) c = m • z) (z : O) (y : M) :
    (contr M (formAt tr z)).lTensor O (TensorProduct.assoc R O O M (c ⊗ₜ y)) = m • z ⊗ₜ[R] y := by
  let k : O ⊗[R] O →ₗ[R] O := (TensorProduct.rid R O).toLinearMap ∘ₗ (formAt tr z).lTensor O
  have a (c : O ⊗[R] O) : (contr M (formAt tr z)).lTensor O (TensorProduct.assoc R O O M (c ⊗ₜ y)) = k c ⊗ₜ y := by
    induction c <;> simp_all [k, add_tmul, smul_tmul']
  have b (c : O ⊗[R] O) (w : O) : tr (k c * w) = tr (contr O (formAt tr w) c * z) := by
    induction c <;> simp_all [k, add_mul, mul_comm]
  rw [a, smul_tmul']
  congr 1
  refine sub_eq_zero.1 (h.nondeg _ fun w => ?_)
  rw [sub_mul, map_sub, b, hc, smul_mul_assoc, smul_mul_assoc, map_zsmul, map_zsmul, h.comm, sub_self]

variable [HasSteps W] (hV : Small V tr) (hs : ∀ i, 0 < s i) (l : W.LowLattice Y s)
include hV hs l

theorem left (hp : Good V p) (ha : I.Negligible fun i => p i) :
    HoldsAtPlacesOverPrimeSequence W V p fun ω => (W.fibre I ω s).Bdd (tensor W V s Y) (tensor W V s Y)
      (fun i => (LinearMap.mulLeft R ((V i).ρ (W.frob (ω i)))).rTensor M) 0 := by
  have := hV.finite
  have c := HasCore.core hV hs l
  have st := standard_self hs
  refine ((((HasSteps.steps hV hs l).2.2 (fun _ => 1) hp st.sizeLE).and (c.right p s hp ha st.sizeLE)).and
    ((HoldsAtPlacesOverPrimeSequence.of_nearly (nearly_isLattice c.low hs st p)).and (HoldsAtPlacesOverPrimeSequence.goodPlace W hp))).mono fun ω ⟨⟨x, y⟩, z, g, e⟩ => ?_
  have q : I.HasSize ((fun i => (W.char (ω i) : ℝ) ^ 1 * s i) / s) 0 :=
    (ha.hasSize (hp.prime.mono fun i h => mod_cast h.one_le)).congr (e.mono fun i e => by simp [e, (hs i).ne'])
  refine bdd_congr (after y (((c.scale _ q).fibre _).congr (.refl _) x.1) z z z) (g.degOne.mono fun i d => ?_)
  ext u v
  simp [mul_assoc, (V i).inv_mul d]

theorem bdd_mulL : (W.generic I).Bdd (tensor W V s (tensor W V s Y)) (tensor W V s Y) (fun _ => mulL R O M) 0 := by
  have := hV.finite
  have := hV.free
  have c := HasCore.core hV hs l
  refine (HasSteps.steps hV hs c.low).1 c.low (standard_self hs) (AtLarge.atWindow (.of_forall fun p hp ha =>
    (left hV hs l hp ha.negligible).mono fun ω h => bdd_ext h fun i => ?_))
  ext; simp

theorem bdd_mulR : (W.generic I).Bdd (tensor W V s (tensor W V s Y)) (tensor W V s Y) (fun _ => mulR R O M) 0 := by
  have := hV.finite
  have := hV.free
  have c := HasCore.core hV hs l
  refine (HasSteps.steps hV hs c.low).1 c.low (standard_self hs) (AtLarge.atWindow (.of_forall fun p hp ha =>
    (c.right p s hp ha.negligible (standard_self hs).sizeLE).mono fun ω h => bdd_ext h fun i => ?_))
  ext; simp

theorem bdd_casimir (x : O ⊗[R] O) (m : ℤ) (hx : ∀ z, contr O (formAt tr z) x = m • z) :
    (W.generic I).Bdd Y (tensor W V s (tensor W V s Y))
      (fun _ => (TensorProduct.assoc R O O M).toLinearMap ∘ₗ TensorProduct.mk R (O ⊗[R] O) M x) 0 := by
  have := hV.finite
  have := hV.free
  have c := HasCore.core hV hs l
  have st := standard_self hs
  refine (HasCore.core hV hs c.low).into hV l st (AtLarge.atWindow (.of_forall fun p hp ha => ?_))
  refine ((c.right p s hp ha.negligible st.sizeLE).and
    (.of_nearly ((nearly_isLattice l hs st p).and (nearly_isLattice c.low hs st p)))).mono fun ω ⟨h, y, z⟩ => ?_
  refine bdd_ext (bdd_zsmul (after h ((W.generic_finer _).bdd (c.unit hV hs l)) y z z) m) fun i => LinearMap.ext fun v => ?_
  have k (f : O →ₗ[R] R) (x : O ⊗[R] O) : contr _ f (TensorProduct.assoc R O O M (x ⊗ₜ v)) = contr O f x ⊗ₜ v := by
    clear hx
    induction x <;> simp_all [add_tmul, smul_tmul']
  simp [k, hx, smul_tmul']

end ShtukaCorollaries

theorem facts [HasSteps W] (hV : Small V tr) (hs : ∀ i, 0 < s i) (l : W.LowLattice Y s) : Facts W V tr s Y :=
  have := hV.finite
  have := hV.free
  have c := HasCore.core hV hs l
  have k := HasSteps.steps hV hs l
  { c with
    frob := c.frob
    frob_zero := c.frob_zero hV
    into := c.into hV
    into_of_frame := c.into_of_frame
    out := k.1
    loc := k.2.1
    shifts := k.2.2
    unit := c.unit hV hs l
    mulL := bdd_mulL hV hs l
    mulR := bdd_mulR hV hs l
    casimir := bdd_casimir hV hs l
    tfae := fun {p Δ} hp st => by
      obtain ⟨x, m, ne, hx⟩ := hV.toIsTrace.exists_casimir
      filter_upwards [k.2.1 c.low hp st, (HasSteps.steps hV hs c.low).2.1 l hp st, nearly_isLattice l hs st p,
        nearly_isLattice c.low hs st p, nearly_isLattice (HasCore.core hV hs c.low).low hs st p] with ω up down l₀ l₁ l₂ z a
      have fin := W.generic_finer (W.fibre I ω Δ)
      tfae_have 1 → 2 := fun h => bdd_ext (after (fin.bdd (bdd_mulR hV hs l)) (up _ _ h) l₁ l₂ l₁) fun i => by ext; simp
      tfae_have 1 → 3 := fun h => bdd_ext (after (fin.bdd (bdd_mulL hV hs l)) (up _ _ h) l₁ l₂ l₁) fun i => by ext; simp
      tfae_have 2 → 4 := fun h => bdd_ext (after (fin.bdd c.trace) h l₁ l₁ l₀) fun i => by ext; simp [hV.comm (z i)]
      tfae_have 3 → 4 := fun h => bdd_ext (after (fin.bdd c.trace) h l₁ l₁ l₀) fun i => by ext; simp
      tfae_have 4 → 1 := fun h => cancel (m := fun _ => m)
        (bdd_ext (before (down _ _ h) (fin.bdd (bdd_casimir hV hs l x m hx)) l₀ l₂ l₁)
          fun i => LinearMap.ext (casimir_right hV.toIsTrace hx (z i))) (.const _) (.of_forall fun _ => ne) l₀ l₁
      tfae_finish }

end ShtukaTheory.Shtuka

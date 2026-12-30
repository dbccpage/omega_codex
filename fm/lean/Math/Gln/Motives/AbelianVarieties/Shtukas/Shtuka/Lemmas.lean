import Gln.Motives.AbelianVarieties.Shtukas.Shtuka.Notation
import Gln.Motives.AbelianVarieties.Shtukas.State.Basic
import Gln.Motives.AbelianVarieties.Shtukas.Average.Defs
import Gln.Motives.AbelianVarieties.Shtukas.Basic.Adic
import Gln.Motives.AbelianVarieties.Shtukas.Basic.AlmostAll
import Gln.Motives.AbelianVarieties.Shtukas.Basic.Places
import Gln.Motives.AbelianVarieties.Shtukas.Galois.Frobenius
open scoped FiniteCoverTheory.Flags

set_option linter.unusedSectionVars false

noncomputable section
namespace ShtukaTheory.Shtuka
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Filter Topology TensorProduct

variable {I : Index} {R O M M' N : Type} [CommRing R] [Adic R] [Ring O] [Algebra R O]
  [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] [AddCommGroup N] [Module R N]
  {W : HeightedPlaceSystem} {V : I → GalRep R O} {tr : O →ₗ[R] R}

section Places
variable {R' O' : Type} [CommRing R'] [Adic R'] [Ring O'] [Algebra R' O'] {V' : I → GalRep R' O'}
  {p : I → ℕ} {P Q : (I → W.Place) → Prop}

theorem nearly_char_eq (W : HeightedPlaceSystem) (p : I → ℕ) :
    ∀ᶠ ω in I.nearly fun i => W.above (p i), ∀ᶠ i in I.𝒰, W.char (ω i) = p i :=
  Index.nearly_of_ae (p := fun i ω => W.char ω = p i) (.of_forall fun i => W.ae_above (p i))

theorem Good.of_eq {q : I → ℕ} (h : Good V p) (e : ∀ᶠ i in I.𝒰, q i = p i) : Good V q :=
  ⟨by filter_upwards [h.prime, e] with i a b using b ▸ a, by filter_upwards [h.notMem, e] with i a b using b ▸ a,
    h.moderate.congr (e.mono fun i e => by rw [e])⟩

namespace HoldsAtPlacesOverPrimeSequence

theorem mono (h : HoldsAtPlacesOverPrimeSequence W V p P) (k : ∀ ω, P ω → Q ω) : HoldsAtPlacesOverPrimeSequence W V p Q := Eventually.mono h fun ω a b => k ω (a b)

theorem of_nearly (h : ∀ᶠ ω in I.nearly fun i => W.above (p i), P ω) : HoldsAtPlacesOverPrimeSequence W V p P := h.mono fun _ a _ => a

protected theorem and (h : HoldsAtPlacesOverPrimeSequence W V p P) (k : HoldsAtPlacesOverPrimeSequence W V p Q) : HoldsAtPlacesOverPrimeSequence W V p fun ω => P ω ∧ Q ω :=
  (Eventually.and h k).mono fun _ a b => ⟨a.1 b, a.2 b⟩

theorem mp (h : HoldsAtPlacesOverPrimeSequence W V p P) (k : HoldsAtPlacesOverPrimeSequence W V p fun ω => P ω → Q ω) : HoldsAtPlacesOverPrimeSequence W V p Q := (h.and k).mono fun _ a => a.2 a.1

theorem goodPlace (W : HeightedPlaceSystem) (hp : Good V p) : HoldsAtPlacesOverPrimeSequence W V p fun ω => GoodPlace W V ω ∧ ∀ᶠ i in I.𝒰, W.char (ω i) = p i :=
  (nearly_char_eq W p).mono fun _ e d => ⟨⟨hp.of_eq e, d⟩, e⟩

theorem of_le (h : HoldsAtPlacesOverPrimeSequence W V p P) (le : ∀ᶠ i in I.𝒰, (V' i).G ≤ (V i).G) : HoldsAtPlacesOverPrimeSequence W V' p P :=
  Eventually.mono h fun _ a d => a (by filter_upwards [d, le] with i x y using y x)

end HoldsAtPlacesOverPrimeSequence

variable (W V) in
def AtLarge (P : (I → W.Place) → Prop) : Prop := ∃ B : I → Finset ℕ, I.Negligible (fun i => Galois.logSum (B i)) ∧
  ∀ p, Good V p → I.Admissible (fun i => p i) → (∀ᶠ i in I.𝒰, p i ∉ B i) → HoldsAtPlacesOverPrimeSequence W V p P

theorem good_of_window {x : I → ℝ} (hx : I.Admissible x) (h : ∀ᶠ i in I.𝒰, p i ∈ Galois.window (V i).S (x i)) :
    Good V p ∧ I.Admissible fun i => p i := by
  simp only [Galois.mem_window] at h
  have n : I.Negligible fun i => p i := (hx.negligible.const_mul (Real.exp (1 / 2))).of_le
    (h.mono fun i h => by rw [Nat.abs_cast]; exact h.2.2.2)
  exact ⟨⟨h.mono fun _ h => h.1, h.mono fun _ h => h.2.1, n.moderate⟩, n, fun k => by
    filter_upwards [h, hx.large k] with i a b using b.trans a.2.2.1⟩

theorem tendsto_of_admissible {x : I → ℝ} (hx : I.Admissible x) : Tendsto x I.𝒰 atTop :=
  tendsto_atTop_mono' _ (by simpa [EventuallyLE] using hx.large 1) I.tendsto

theorem negligible_logSum_union {B B' : I → Finset ℕ} (h : I.Negligible fun i => Galois.logSum (B i))
    (h' : I.Negligible fun i => Galois.logSum (B' i)) : I.Negligible fun i => Galois.logSum (B i ∪ B' i) :=
  (h.add h').of_le <| .of_forall fun i => by
    rw [abs_of_nonneg (Galois.logSum_nonneg _)]
    exact (le_add_of_nonneg_right (Galois.logSum_nonneg (B i ∩ B' i))).trans Finset.sum_union_inter.le

namespace AtLarge

theorem of_forall (h : ∀ p, Good V p → I.Admissible (fun i => p i) → HoldsAtPlacesOverPrimeSequence W V p P) : AtLarge W V P :=
  ⟨fun _ => ∅, .const _, fun p a b _ => h p a b⟩

theorem mono (h : AtLarge W V P) (k : ∀ ω, P ω → Q ω) : AtLarge W V Q :=
  h.imp fun _ h => ⟨h.1, fun p a b c => (h.2 p a b c).mono k⟩

protected theorem and (h : AtLarge W V P) (k : AtLarge W V Q) : AtLarge W V fun ω => P ω ∧ Q ω := by
  obtain ⟨B, n, h⟩ := h
  obtain ⟨B', n', k⟩ := k
  exact ⟨_, negligible_logSum_union n n', fun p a b c =>
    (h p a b (c.mono fun _ c d => c (Finset.mem_union_left _ d))).and
      (k p a b (c.mono fun _ c d => c (Finset.mem_union_right _ d)))⟩

theorem of_le (h : AtLarge W V P) (hV : Small V tr) (le : ∀ᶠ i in I.𝒰, (V' i).G ≤ (V i).G) : AtLarge W V' P := by
  obtain ⟨B, n, h⟩ := h
  exact ⟨_, negligible_logSum_union n hV.ramified.negligible, fun p a b c =>
    (h p ⟨a.prime, c.mono fun _ c d => c (Finset.mem_union_right _ d), a.moderate⟩ b
      (c.mono fun _ c d => c (Finset.mem_union_left _ d))).of_le le⟩

theorem goodPlace (W : HeightedPlaceSystem) (V : I → GalRep R O) :
    AtLarge W V fun ω => GoodPlace W V ω ∧ I.Admissible fun i => W.char (ω i) :=
  of_forall fun p a b => (HoldsAtPlacesOverPrimeSequence.goodPlace W a).mono fun ω ⟨g, e⟩ =>
    ⟨g, b.negligible.congr (e.mono fun i e => by rw [e]), fun k => by filter_upwards [b.large k, e] with i x y using y ▸ x⟩

theorem atWindow (h : AtLarge W V P) : AtWindow W V P := by
  obtain ⟨B, n, h⟩ := h
  have one i : 1 ≤ 1 + Galois.logSum (B i) := le_add_of_nonneg_right (Galois.logSum_nonneg _)
  have hx : I.Admissible fun i => Real.exp √(I.U i) * (1 + Galois.logSum (B i)) :=
    ⟨Index.Negligible.mul I.hasSize_exp_sqrt.sizeLE ((Index.SizeLE.const 1).add n), fun k =>
      (Index.Poly.unit.pow k).le_exp_sqrt.mono fun i a =>
        (le_abs_self _).trans (a.trans (le_mul_of_one_le_right (Real.exp_pos _).le (one i)))⟩
  refine ⟨_, fun i => B i, hx, ?_, fun p hp => ?_⟩
  · refine squeeze_zero (fun i => by positivity) (fun i => ?_)
      (tendsto_inv_atTop_zero.comp (Real.tendsto_exp_atTop.comp I.tendsto_sqrt))
    have pos := mul_pos (Real.exp_pos √(I.U i)) (one_pos.trans_le (one i))
    refine (Finset.sum_le_sum fun q hq => div_le_div_of_nonneg_left (Real.log_natCast_nonneg q) pos
      (by simp only [Finset.mem_filter] at hq; exact (Galois.mem_window.1 hq.1).2.2.1)).trans ?_
    rw [← Finset.sum_div, div_le_iff₀ pos]
    simp only [Function.comp_apply, inv_mul_cancel_left₀ (Real.exp_pos _).ne']
    exact le_add_of_nonneg_of_le zero_le_one (Finset.sum_le_sum_of_subset_of_nonneg (fun q hq => by simp_all)
      fun q _ _ => Real.log_natCast_nonneg q)
  · have := good_of_window hx (hp.mono fun _ h => h.1)
    exact h p this.1 this.2 (hp.mono fun _ h => h.2)

end AtLarge

namespace AtWindow

theorem of_forall (B : I → Finset ℕ) (hB : I.Negligible fun i => Galois.logSum (B i))
    (h : ∀ p, Good V p → I.Admissible (fun i => p i) → (∀ᶠ i in I.𝒰, p i ∉ B i) → HoldsAtPlacesOverPrimeSequence W V p P) : AtWindow W V P :=
  AtLarge.atWindow ⟨B, hB, h⟩

theorem mono (h : AtWindow W V P) (k : ∀ ω, P ω → Q ω) : AtWindow W V Q :=
  let ⟨x, B, a, b, c⟩ := h; ⟨x, B, a, b, fun p hp => (c p hp).mono k⟩

theorem and_forall (h : AtWindow W V P) (k : ∀ p, Good V p → I.Admissible (fun i => p i) → HoldsAtPlacesOverPrimeSequence W V p Q) :
    AtWindow W V fun ω => P ω ∧ Q ω :=
  let ⟨x, B, a, b, c⟩ := h
  ⟨x, B, a, b, fun p hp => have g := good_of_window a (hp.mono fun _ h => h.1); (c p hp).and (k p g.1 g.2)⟩

end AtWindow

variable {v : I → Spot} {H : I → Subgroup GalQ}

theorem nearly_mover (W : HeightedPlaceSystem) (o : ∀ᶠ i in I.𝒰, IsOpen (H i : Set GalQ)) :
    ∀ᶠ ω in I.nearly fun i => W.anchored (H i) (v i), ∀ᶠ i in I.𝒰, W.char (ω i) = (v i).p ∧ W.mover (v i) (ω i) ∈ H i :=
  Index.nearly_of_ae (p := fun i ω => W.char ω = (v i).p ∧ W.mover (v i) ω ∈ H i) (o.mono fun i o => W.ae_anchored o (v i))

theorem nearly_degOne (W : HeightedPlaceSystem) (o : ∀ᶠ i in I.𝒰, IsOpen (H i : Set GalQ)) (le : ∀ᶠ i in I.𝒰, H i ≤ (V i).G)
    (hv : ∀ᶠ i in I.𝒰, (v i).frob ∈ (V i).G) : ∀ᶠ ω in I.nearly fun i => W.anchored (H i) (v i), DegOne W V ω := by
  filter_upwards [nearly_mover W o] with ω h
  filter_upwards [h, le, hv] with i h le hv
  rw [Preworld.frob_eq_mover (h := h.1)]
  exact mul_mem (mul_mem (le h.2) hv) (inv_mem (le h.2))

theorem HoldsAtPlacesOverPrimeSequence.anchored (h : HoldsAtPlacesOverPrimeSequence W V (fun i => (v i).p) P) (o : ∀ᶠ i in I.𝒰, IsOpen (H i : Set GalQ))
    (le : ∀ᶠ i in I.𝒰, H i ≤ (V i).G) (deg : ∃ C : ℕ, ∀ᶠ i in I.𝒰, (H i).index ≤ C)
    (hv : ∀ᶠ i in I.𝒰, (v i).frob ∈ (V i).G) : ∀ᶠ ω in I.nearly fun i => W.anchored (H i) (v i), P ω := by
  obtain ⟨C, deg⟩ := deg
  refine (nearly_degOne W o le hv).mp (Eventually.filter_mono (Index.nearly_mono (ENNReal.natCast_ne_top C) ?_) h)
  filter_upwards [deg] with i d A
  exact (W.anchored_le_above (H i) (v i) A).trans (mul_le_mul' (Nat.cast_le.2 d) le_rfl)

theorem anchored_of_mover {ω : I → W.Place} (hp : Good V fun i => (v i).p) (hv : ∀ᶠ i in I.𝒰, (v i).frob ∈ (V i).G)
    (h : ∀ᶠ i in I.𝒰, W.char (ω i) = (v i).p ∧ W.mover (v i) (ω i) ∈ (V i).G) :
    Anchored W V (fun i => (v i).pri) (fun i => W.mover (v i) (ω i)) ω ∧ GoodPlace W V ω := by
  refine ⟨⟨hp.of_eq (hp.prime.mono fun i h => (v i).randomPlace_underlyingPrime_p (.inr h)), ?_, h.mono fun _ h => h.2,
    h.mono fun _ h => Preworld.prime_eq_mover_smul (h := h.1)⟩, hp.of_eq (h.mono fun _ h => h.1), ?_⟩
  · filter_upwards [hp.prime, hp.notMem, hv] with i a b c
    have e := (v i).randomPlace_underlyingPrime_p (.inr a)
    have f : (v i).pri.IsFrob (v i).frob := (AlgebraicPrime.isFrob_frob (by rwa [AlgebraicPrime.base_p (.inr a)])).conj (v i).g
    simpa using mul_mem c ((V i).unram _ _ (by rwa [e]) (f.isInertia (AlgebraicPrime.isFrob_frob f.1))).1
  · filter_upwards [h, hv] with i h hv
    rw [Preworld.frob_eq_mover (h := h.1)]
    exact mul_mem (mul_mem h.2 hv) (inv_mem h.2)

theorem nearly_anchored (W : HeightedPlaceSystem) (hp : Good V fun i => (v i).p) (o : ∀ᶠ i in I.𝒰, IsOpen (H i : Set GalQ))
    (le : ∀ᶠ i in I.𝒰, H i ≤ (V i).G) (hv : ∀ᶠ i in I.𝒰, (v i).frob ∈ (V i).G) :
    ∀ᶠ ω in I.nearly fun i => W.anchored (H i) (v i),
      Anchored W V (fun i => (v i).pri) (fun i => W.mover (v i) (ω i)) ω ∧ GoodPlace W V ω :=
  (nearly_mover W o).mono fun _ h => anchored_of_mover hp hv (by filter_upwards [h, le] with i a b using ⟨a.1, b a.2⟩)

end Places

section Lattices
variable {φ : W.Fibre I} {Y Y₁ Y₂ : I → W.Boxes R M} {Y' Y₁' : I → W.Boxes R M'} {a : ℝ} {s Δ : I → ℝ}

theorem Equal.refl (Y : I → W.Boxes R M) : Equal φ Y Y := fun _ _ _ _ => .refl _
theorem Equal.symm (h : Equal φ Y Y₁) : Equal φ Y₁ Y := fun n t a b => (h n t a b).symm
theorem Equal.trans (h : Equal φ Y Y₁) (k : Equal φ Y₁ Y₂) : Equal φ Y Y₂ := fun n t a b => (h n t a b).trans (k n t a b)

theorem standard_self (hs : ∀ i, 0 < s i) : I.HasSize (s / s) 0 :=
  Index.HasSize.one.cast (fun i => (div_self (hs i).ne').symm) rfl

theorem bdd_id (h : φ.IsLattice Y) : φ.Bdd Y Y (fun _ => .id) 0 := by
  simpa using h.smul (fun _ => 1) 0 (.const _)

variable [Module.Finite R M] [Module.Finite R M'] [Module.Finite R N]

theorem Equal.fibre [HeightAverageLaws] (h : Equal (W.generic I) Y Y₁) (φ : W.Fibre I) : Equal φ Y Y₁ :=
  fun n t a b => (W.generic_finer φ).same (h n t a b)

theorem Equal.congr {f : I → M →ₗ[R] M'} (h : Equal φ Y Y₁) (h' : Equal φ Y' Y₁') (b : φ.Bdd Y Y' f a) :
    φ.Bdd Y₁ Y₁' f a := fun n t t' x y z w => (b n t t' x y z w).congr (h n t x y) (h' n t' x z)

theorem Equal.bdd (h : Equal φ Y Y₁) (l : φ.IsLattice Y) : φ.Bdd Y Y₁ (fun _ => .id) 0 := (refl Y).congr h (bdd_id l)

theorem Equal.of_bdd [StateTheory] (l : φ.IsLattice Y) (l₁ : φ.IsLattice Y₁) (h : φ.Bdd Y Y₁ (fun _ => .id) 0)
    (k : φ.Bdd Y₁ Y (fun _ => .id) 0) : Equal φ Y Y₁ := fun n t a b => by
  have z : I.SizeLE (fun i => (Adic.L R : ℝ) ^ t i / (Adic.L R : ℝ) ^ t i) (-0) :=
    (Index.SizeLE.const 1).cast (fun i => (div_self (pow_pos (Adic.pos_real R) _).ne').symm) (by simp)
  exact ((h n t t a b b z).ext (by simp)).same ((k n t t a b b z).ext (by simp))
    (l.box n t a b).toState (l₁.box n t a b).toState

theorem nearly_isLattice [HeightAverageLaws] (h : W.LowLattice Y s) (hs : ∀ i, 0 < s i) (hΔ : I.HasSize (Δ / s) 0) (p : I → ℕ) :
    ∀ᶠ ω in I.nearly fun i => W.above (p i), (W.fibre I ω Δ).IsLattice Y := by
  have pos : ∀ᶠ i in I.𝒰, 0 < Δ i := hΔ.pos.mono fun i h => (div_pos_iff_of_pos_right (hs i)).1 h
  exact (HeightedPlaceSystem.load_above p pos).isLattice ⟨h.toIsLattice, fun n t a b =>
    (h.low n t a b).mono pos (hΔ.inv₀.sizeLE.cast (fun i => inv_div _ _) le_rfl)⟩

def transport (e : M ≃ₗ[R] N) (Y : I → W.Boxes R M) : I → W.Boxes R N := fun i n t => W.move (resEquiv n e) (Y i n t)

theorem mor_move_iff {X X' T T' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)]
    [∀ i, AddCommGroup (T i)] [∀ i, AddCommGroup (T' i)] [∀ i, Finite (X i)] [∀ i, Finite (X' i)]
    [∀ i, Finite (T i)] [∀ i, Finite (T' i)] (y : ∀ i, W.Flag (X i)) (y' : ∀ i, W.Flag (X' i))
    (e : ∀ i, X i ≃+ T i) (e' : ∀ i, X' i ≃+ T' i) (f : ∀ i, T i →+ T' i) (g : ∀ i, X i →+ X' i)
    (h : ∀ i x, f i (e i x) = e' i (g i x)) :
    φ.Mor (fun i => W.move (e i).toEquiv (y i)) (fun i => W.move (e' i).toEquiv (y' i)) f ↔ φ.Mor y y' g := by
  let E i := (e i).toEquiv.prodCongr (e' i).toEquiv
  have c i z : W.move (shear (f i)) (W.move (E i) z) = W.move (E i) (W.move (shear (g i)) z) := by
    rw [System.move_move, System.move_move]
    congr 1
    ext x <;> simp [E, h]
  simp only [Fibre.Mor, ← System.move_oplus]
  change φ.Same (fun i => W.move _ (W.move (E i) _)) (fun i => W.move (E i) _) ↔ _
  simp only [c]
  exact ⟨fun k => by simpa only [System.move_symm_move] using k.move fun i => (E i).symm, fun k => k.move E⟩

theorem bdd_transport_left {e : M ≃ₗ[R] N} {f : I → N →ₗ[R] M'} :
    φ.Bdd (transport e Y) Y' f a ↔ φ.Bdd Y Y' (fun i => f i ∘ₗ e.toLinearMap) a := by
  refine forall₃_congr fun n t t' => forall₄_congr fun _ _ _ _ => ?_
  rw [← mor_move_iff _ _ (fun i => Res.congr (n i) e) (fun _ => .refl _) (fun i => Res.map (n i) (f i))
    (fun i => Res.map (n i) (f i ∘ₗ e.toLinearMap)) fun i x => Res.map_map ..]
  exact iff_of_eq (congrArg (φ.Mor _ · _) (funext fun i => (System.move_refl ..).symm))

theorem bdd_transport_right {e : M ≃ₗ[R] N} {f : I → M' →ₗ[R] N} :
    φ.Bdd Y' (transport e Y) f a ↔ φ.Bdd Y' Y (fun i => e.symm.toLinearMap ∘ₗ f i) a := by
  refine forall₃_congr fun n t t' => forall₄_congr fun _ _ _ _ => ?_
  rw [← mor_move_iff _ _ (fun _ => .refl _) (fun i => Res.congr (n i) e) (fun i => Res.map (n i) (f i))
    (fun i => Res.map (n i) (e.symm.toLinearMap ∘ₗ f i)) fun i x => by simp [Res.map_map, ← LinearMap.comp_assoc]]
  exact iff_of_eq (congrArg (φ.Mor · _ _) (funext fun i => (System.move_refl ..).symm))

theorem transport_symm (e : M ≃ₗ[R] N) (Y : I → W.Boxes R M) : transport e.symm (transport e Y) = Y := by
  funext i n t
  exact System.move_symm_move (e := resEquiv n e) ..

theorem isLattice_transport [StateTheory] (h : φ.IsLattice Y) (e : M ≃ₗ[R] N) : φ.IsLattice (transport e Y) where
  box n t a b := by
    have := (h.box n t a b).move fun i => Res.congr (n i) e
    convert this using 2 with i i
    · rfl
    ext x
    change _ = 0 ↔ Res.down R M (n i) (t i) (Res.map (n i) e.symm.toLinearMap x) = 0
    rw [Res.down_map]
    exact (Res.congr (t i) e.symm).map_eq_zero_iff.symm
  smul m a k := by
    rw [bdd_transport_left, bdd_transport_right]
    convert h.smul m a k using 2
    ext; simp
  down n n' t a b c := (mor_move_iff _ _ (fun i => Res.congr (n i) e) (fun i => Res.congr (n' i) e) _ _
    fun _ _ => Res.down_map ..).2 (h.down n n' t a b c)

theorem isLattice_transport_iff [StateTheory] (e : M ≃ₗ[R] N) : φ.IsLattice (transport e Y) ↔ φ.IsLattice Y :=
  ⟨fun h => transport_symm e Y ▸ isLattice_transport h e.symm, (isLattice_transport · e)⟩

theorem lowLattice_transport [StateTheory] [HeightAverageLaws] (h : W.LowLattice Y s) (e : M ≃ₗ[R] N) :
    W.LowLattice (transport e Y) s :=
  ⟨isLattice_transport h.toIsLattice e, fun n t a b => (h.low n t a b).move fun i => resEquiv (n i) e⟩

theorem Equal.transport (h : Equal φ Y Y₁) (e : M ≃ₗ[R] N) : Equal φ (transport e Y) (transport e Y₁) :=
  fun n t a b => (h n t a b).move fun i => resEquiv (n i) e

theorem Z_eq : Z W V s = transport (TensorProduct.rid R O) (tensor W V s fun _ => W.β R) := rfl

variable [Module.Finite R O]

theorem bdd_Z_left {f : I → O →ₗ[R] M} : φ.Bdd (Z W V s) Y f a ↔
    φ.Bdd (tensor W V s fun _ => W.β R) Y (fun i => f i ∘ₗ (TensorProduct.rid R O).toLinearMap) a := by
  rw [Z_eq, bdd_transport_left]

theorem bdd_Z_right {f : I → M →ₗ[R] O} : φ.Bdd Y (Z W V s) f a ↔
    φ.Bdd Y (tensor W V s fun _ => W.β R) (fun i => (TensorProduct.rid R O).symm.toLinearMap ∘ₗ f i) a := by
  rw [Z_eq, bdd_transport_right]

theorem bdd_Z_Z {O' : Type} [Ring O'] [Algebra R O'] [Module.Finite R O'] {V' : I → GalRep R O'} {s' : I → ℝ}
    {f : I → O →ₗ[R] O'} : φ.Bdd (Z W V s) (Z W V' s') f a ↔
    φ.Bdd (tensor W V s fun _ => W.β R) (tensor W V' s' fun _ => W.β R) (fun i => (f i).rTensor R) a := by
  rw [bdd_Z_left, bdd_Z_right]
  exact iff_of_eq (congrArg (φ.Bdd _ _ · a) (by ext; simp))

theorem vec_Z {z : I → O} : φ.Vec (Z W V s) z a ↔
    φ.Bdd (fun _ => W.β R) (tensor W V s fun _ => W.β R) (fun i => TensorProduct.mk R O R (z i)) a := by
  rw [Fibre.Vec, bdd_Z_right]
  exact iff_of_eq (congrArg (φ.Bdd _ _ · a) (by ext; simp))

theorem covec_Z {l : I → O →ₗ[R] R} : φ.Bdd (Z W V s) (fun _ => W.β R) l a ↔
    φ.Bdd (tensor W V s fun _ => W.β R) (fun _ => W.β R) (fun i => contr R (l i)) a := by
  rw [bdd_Z_left]
  exact iff_of_eq (congrArg (φ.Bdd _ _ · a) (by ext; simp))

theorem isLattice_Z [StateTheory] : φ.IsLattice (Z W V s) ↔ φ.IsLattice (tensor W V s fun _ => W.β R) := by
  rw [Z_eq, isLattice_transport_iff]

end Lattices
end ShtukaTheory.Shtuka

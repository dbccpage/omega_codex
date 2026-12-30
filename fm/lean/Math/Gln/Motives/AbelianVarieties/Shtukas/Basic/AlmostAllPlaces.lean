import Gln.Motives.AbelianVarieties.Shtukas.Basic.Places
import Gln.Motives.AbelianVarieties.Shtukas.Basic.AlmostAll
import Gln.Motives.AbelianVarieties.Shtukas.Galois.Frobenius

noncomputable section
namespace ShtukaTheory
open MeasureTheory Filter Topology Index
open scoped ENNReal

theorem Spot.isFrob (v : Spot) (h : v.p.Prime) : v.pri.IsFrob v.frob :=
  (AlgebraicPrime.isFrob_frob (by rwa [AlgebraicPrime.base_p (.inr h)])).conj v.g

namespace HeightedPlaceSystem
variable (W : HeightedPlaceSystem)

theorem isFrob_frob {ω : W.Place} (h : (W.char ω).Prime) : (W.pri ω).IsFrob (W.frob ω) :=
  Spot.isFrob ⟨W.char ω, W.anchor ω⟩ h

theorem frob_mem_iff {H : Subgroup GalQ} {v : Spot} {ω : W.Place} (h : W.char ω = v.p) (m : W.mover v ω ∈ H) :
    W.frob ω ∈ H ↔ v.frob ∈ H := by
  rw [Preworld.frob_eq_mover h, H.mul_mem_cancel_right (H.inv_mem m), H.mul_mem_cancel_left m]

variable {I : Index} {H H' : I → Subgroup GalQ} {v : I → Spot} {p : I → ℕ} {w w' : I → Weight} {n : ℕ}
  {P : (I → W.Place) → Prop} {q : I → W.Place → Prop}

theorem nearly_char (p : I → ℕ) : ∀ᶠ ω in I.nearly fun i => W.above (p i), ∀ᶠ i in I.𝒰, W.char (ω i) = p i :=
  nearly_of_ae (p := fun i ω => W.char ω = p i) (.of_forall fun _ => W.ae_above _)

theorem nearly_anchored (o : ∀ᶠ i in I.𝒰, IsOpen (H i : Set GalQ)) (v : I → Spot) :
    ∀ᶠ ω in I.nearly fun i => W.anchored (H i) (v i), ∀ᶠ i in I.𝒰, W.char (ω i) = (v i).p ∧ W.mover (v i) (ω i) ∈ H i :=
  nearly_of_ae (p := fun i ω => W.char ω = (v i).p ∧ W.mover (v i) ω ∈ H i) (o.mono fun _ o => W.ae_anchored o _)

theorem nearly_marked (w : I → Weight) :
    ∀ᶠ ω in I.nearly fun i => W.weighted (w i), ∀ᶠ i in I.𝒰, (w i).d (W.pri (ω i)) ≠ 0 :=
  nearly_of_ae (p := fun i ω => (w i).d (W.pri ω) ≠ 0) (.of_forall fun _ => W.ae_weighted _)

theorem tendsto_prime_weighted (w : I → Weight) :
    Tendsto (fun ω i => W.pri (ω i)) (I.nearly fun i => W.weighted (w i)) (I.nearly fun i => (w i).law) :=
  tendsto_nearly_of_preserving (g := fun _ => W.pri) (.of_forall fun _ => W.measurePreserving_prime_weighted _)

theorem tendsto_prime_above (h : ∀ᶠ i in I.𝒰, p i = 0 ∨ (p i).Prime) :
    Tendsto (fun ω i => W.pri (ω i)) (I.nearly fun i => W.above (p i)) (I.nearly fun i => AlgebraicPrime.lawAt (p i)) :=
  tendsto_nearly_of_preserving (g := fun _ => W.pri) (h.mono fun _ => W.measurePreserving_prime_above)

theorem often_above (hp : ∀ᶠ i in I.𝒰, p i = 0 ∨ (p i).Prime) (h : ∀ᶠ ω in I.nearly fun i => W.above (p i), P ω) :
    I.Often (fun i => W.above (p i)) P :=
  .of_nearly one_pos (hp.mono fun _ e => by have := W.isProbability_above e; simp) h

theorem neBot_above (hp : ∀ᶠ i in I.𝒰, p i = 0 ∨ (p i).Prime) : (I.nearly fun i => W.above (p i)).NeBot :=
  (W.often_above hp (eventually_true _)).neBot

theorem often_anchored (o : ∀ᶠ i in I.𝒰, IsOpen (H i : Set GalQ)) (hp : ∀ᶠ i in I.𝒰, (v i).p.Prime)
    (h : ∀ᶠ ω in I.nearly fun i => W.anchored (H i) (v i), P ω) : I.Often (fun i => W.anchored (H i) (v i)) P :=
  .of_nearly one_pos (by filter_upwards [o, hp] with i o e; have := W.isProbability_anchored o (.inr e); simp) h

theorem neBot_anchored (o : ∀ᶠ i in I.𝒰, IsOpen (H i : Set GalQ)) (hp : ∀ᶠ i in I.𝒰, (v i).p.Prime) :
    (I.nearly fun i => W.anchored (H i) (v i)).NeBot :=
  (W.often_anchored o hp (eventually_true _)).neBot

theorem nearly_anchored_le_above (b : ∀ᶠ i in I.𝒰, (H i).index ≤ n) (v : I → Spot) :
    (I.nearly fun i => W.anchored (H i) (v i)) ≤ I.nearly fun i => W.above (v i).p :=
  nearly_mono (ENNReal.natCast_ne_top n) <| b.mono fun i b A =>
    (W.anchored_le_above (H i) (v i) A).trans (mul_le_mul_left (Nat.cast_le.2 b) (W.above (v i).p A))

theorem anchored_le_mul {H H' : Subgroup GalQ} (le : H ≤ H') (b : H.relIndex H' ≤ n) (v : Spot) (A : Set W.Place) :
    W.anchored H v A ≤ n * W.anchored H' v A :=
  (W.anchored_le_anchored le v A).trans (mul_le_mul_left (Nat.cast_le.2 b) (W.anchored H' v A))

theorem nearly_anchored_mono (b : ∀ᶠ i in I.𝒰, H i ≤ H' i ∧ (H i).relIndex (H' i) ≤ n) (v : I → Spot) :
    (I.nearly fun i => W.anchored (H i) (v i)) ≤ I.nearly fun i => W.anchored (H' i) (v i) :=
  nearly_mono (ENNReal.natCast_ne_top n) (b.mono fun _ b => W.anchored_le_mul b.1 b.2 _)

theorem often_anchored_mono (b : ∀ᶠ i in I.𝒰, H i ≤ H' i ∧ (H i).relIndex (H' i) ≤ n)
    (h : I.Often (fun i => W.anchored (H i) (v i)) P) : I.Often (fun i => W.anchored (H' i) (v i)) P :=
  h.mono_measure (ENNReal.natCast_ne_top n) (b.mono fun _ b => W.anchored_le_mul b.1 b.2 _)

theorem nearly_anchored_iff (o : ∀ᶠ i in I.𝒰, IsOpen (H i : Set GalQ)) (b : ∀ᶠ i in I.𝒰, (H i).index ≤ n) :
    (∀ᶠ ω in I.nearly fun i => W.anchored (H i) (v i), P ω) ↔
      ∀ᶠ ω in I.nearly fun i => W.above (v i).p, (∀ᶠ i in I.𝒰, W.mover (v i) (ω i) ∈ H i) → P ω := by
  refine ⟨fun ⟨A, t, k⟩ => ⟨fun i => A i ∩ {ω | W.mover (v i) ω ∈ H i}, ?_, fun ω e m => k ω ?_⟩, fun h => ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t (.of_forall fun _ => bot_le) (o.mono fun i o => ?_)
    rw [W.anchored_apply o]
    exact le_mul_of_one_le_left' (Nat.one_le_cast_iff_ne_zero.2 (finiteIndex_of_isOpen o).index_ne_zero)
  · filter_upwards [e, m] with i e m a using e ⟨a, m⟩
  · filter_upwards [W.nearly_anchored_le_above b v h, W.nearly_anchored o v] with ω h m
    exact h (m.mono fun _ => And.right)

private theorem exists_cosets {G : Type*} [Group G] (H : Subgroup G) [H.FiniteIndex] (b : H.index ≤ n) :
    ∃ g : Fin n → G, ∀ σ, ∃ k, σ * (g k)⁻¹ ∈ H := by
  obtain ⟨e⟩ : Nonempty (G ⧸ H ↪ Fin n) := ⟨(Finite.equivFin (G ⧸ H)).toEmbedding.trans (Fin.castLEEmb b)⟩
  refine ⟨fun k => (Function.invFun e k).out⁻¹, fun σ => ⟨e (σ⁻¹ : G), ?_⟩⟩
  simpa only [Function.leftInverse_invFun e.injective _, inv_inv] using
    QuotientGroup.eq.1 (QuotientGroup.out_eq' ((σ⁻¹ : G) : G ⧸ H)).symm

theorem nearly_above_of_anchored (o : ∀ᶠ i in I.𝒰, IsOpen (H i : Set GalQ)) (b : ∀ᶠ i in I.𝒰, (H i).index ≤ n)
    (h : ∀ g : I → GalQ, ∀ᶠ ω in I.nearly fun i => W.anchored (H i) ⟨p i, g i⟩, P ω) :
    ∀ᶠ ω in I.nearly fun i => W.above (p i), P ω := by
  obtain ⟨g, hg⟩ := I.skolem (P := fun i (g : Fin n → GalQ) => ∀ σ, ∃ k, σ * (g k)⁻¹ ∈ H i) <| by
    filter_upwards [o, b] with i o b
    have := finiteIndex_of_isOpen o
    exact exists_cosets _ b
  have all (k : Fin n) : ∀ᶠ ω in I.nearly fun i => W.above (p i), (∀ᶠ i in I.𝒰, W.mover ⟨p i, g i k⟩ (ω i) ∈ H i) → P ω := by
    have := (W.nearly_anchored_iff (P := P) (v := fun i => ⟨p i, g i k⟩) o b).1 (h fun i => g i k)
    dsimp only at this
    exact this
  filter_upwards [eventually_all.2 all] with ω hω
  have : ∀ᶠ i in I.𝒰, ∃ k, W.mover ⟨p i, g i k⟩ (ω i) ∈ H i := by
    simp only [Preworld.mover]
    exact hg.mono fun i e => e (W.anchor (ω i))
  obtain ⟨k, hk⟩ := Ultrafilter.eventually_exists_iff.1 this
  exact hω k hk

theorem nearly_frob_mem_iff (o : ∀ᶠ i in I.𝒰, IsOpen (H i : Set GalQ)) (b : ∀ᶠ i in I.𝒰, (H i).index ≤ n) :
    (∀ᶠ ω in I.nearly fun i => W.above (p i), (∀ᶠ i in I.𝒰, W.frob (ω i) ∈ H i) → P ω) ↔
      ∀ g : I → GalQ, (∀ᶠ i in I.𝒰, Spot.frob ⟨p i, g i⟩ ∈ H i) →
        ∀ᶠ ω in I.nearly fun i => W.anchored (H i) ⟨p i, g i⟩, P ω := by
  refine ⟨fun h g m => ?_, fun h => W.nearly_above_of_anchored o b fun g => ?_⟩
  · filter_upwards [W.nearly_anchored_le_above b (fun i => ⟨p i, g i⟩) h, W.nearly_anchored o fun i => ⟨p i, g i⟩] with ω h a
    exact h (by filter_upwards [a, m] with i a m using (W.frob_mem_iff a.1 a.2).2 m)
  · filter_upwards [eventually_imp_distrib_left.2 (h g), W.nearly_anchored o fun i => ⟨p i, g i⟩] with ω h a m
    exact h (by filter_upwards [a, m] with i a m using (W.frob_mem_iff a.1 a.2).1 m)

theorem nearly_weighted_mono {C : ℝ} (h : ∀ᶠ i in I.𝒰, ∀ v, (w i).d v ≤ C * (w' i).d v) :
    (I.nearly fun i => W.weighted (w i)) ≤ I.nearly fun i => W.weighted (w' i) :=
  nearly_mono_smul ENNReal.ofReal_ne_top (h.mono fun _ => W.weighted_le_weighted)

theorem often_weighted {C : ℝ} (le : ∀ᶠ i in I.𝒰, ∀ v, (w i).d v ≤ C * (w' i).d v)
    (h : ∀ᶠ ω in I.nearly fun i => W.weighted (w i), P ω) : I.Often (fun i => W.weighted (w' i)) P :=
  (Often.of_nearly one_pos (by simp) h).mono_measure (C := .ofReal C) ENNReal.ofReal_ne_top
    (le.mono fun _ le A => W.weighted_le_weighted le A)

theorem nearly_weighted_of_above {S : I → Finset ℕ} {c : I → ℕ → ℝ} {C : ℝ}
    (sum : ∀ᶠ i in I.𝒰, (∀ p ∈ S i, 0 ≤ c i p) ∧ ∑ p ∈ S i, c i p ≤ C)
    (le : ∀ᶠ i in I.𝒰, ∀ v, (w i).d v ≠ 0 → v.p ∈ S i ∧ (w i).d v ≤ c i v.p)
    (h : ∀ p : I → ℕ, (∀ᶠ i in I.𝒰, p i ∈ S i) → ∀ᶠ ω in I.nearly fun i => W.above (p i), ∀ᶠ i in I.𝒰, q i (ω i)) :
    ∀ᶠ ω in I.nearly fun i => W.weighted (w i), ∀ᶠ i in I.𝒰, q i (ω i) :=
  nearly_mixture (ν := fun _ => W.above) (s := S) (w := fun i p => .ofReal (c i p)) (C := .ofReal C) ENNReal.ofReal_ne_top
    (sum.mono fun _ s => (ENNReal.ofReal_sum_of_nonneg s.1).ge.trans (ENNReal.ofReal_le_ofReal s.2))
    (le.mono fun _ => W.weighted_le_sum) h

theorem nearly_weighted_of_above_pos {q : ℝ → I → W.Place → Prop} {S : I → Finset ℕ} {c : I → ℕ → ℝ} {C : ℝ}
    (mono : ∀ ε ε' i ω, 0 < ε → ε ≤ ε' → q ε i ω → q ε' i ω)
    (sum : ∀ᶠ i in I.𝒰, (∀ p ∈ S i, 0 ≤ c i p) ∧ ∑ p ∈ S i, c i p ≤ C)
    (le : ∀ᶠ i in I.𝒰, ∀ v, (w i).d v ≠ 0 → v.p ∈ S i ∧ (w i).d v ≤ c i v.p)
    (h : ∀ p : I → ℕ, (∀ᶠ i in I.𝒰, p i ∈ S i) →
      ∀ᶠ ω in I.nearly fun i => W.above (p i), ∀ ε > 0, ∀ᶠ i in I.𝒰, q ε i (ω i)) :
    ∀ᶠ ω in I.nearly fun i => W.weighted (w i), ∀ ε > 0, ∀ᶠ i in I.𝒰, q ε i (ω i) :=
  nearly_forall_gt (fun _ _ _ a b e => e.mono fun _ => mono _ _ _ _ a b) fun ε hε =>
    W.nearly_weighted_of_above (q := q ε) sum le fun p hp => (h p hp).mono fun _ e => e ε hε

end HeightedPlaceSystem
end ShtukaTheory

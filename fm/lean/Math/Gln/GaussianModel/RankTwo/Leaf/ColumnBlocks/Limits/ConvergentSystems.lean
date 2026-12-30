import Gln.GaussianModel.RankTwo.Leaf.ColumnBlocks.Limits.LengthHullConvergence
import Gln.GaussianModel.RankTwo.Leaf.ColumnBlocks.Limits.BoundedBasisChange
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.SampledSystems
import Gln.GaussianModel.RankTwo.Lattices.SpaceOfLattices

noncomputable section
namespace RankTwoForms.Leaf.Near
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Filter Topology Weight

variable {I P P₀ : Type} (𝒰 : Ultrafilter I) (K : I → Lin) [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] (w : I → Weight P) [∀ i, (w i).IsMean]
  (plane : I → P → Lattices.Lat) (K₀ : Lin) [Tensor K₀] [ValuedField K₀] (w₀ : Weight P₀) (plane₀ : P₀ → Lattices.Lat)

structure Bridge where
  V : ValuedProd 𝒰 K fun _ => 1
  σ : SitedFieldEmbedding K₀ V.K
  scales : IsScalingEmbedding σ 1
  π : (I → P) → P₀
  Good : (P₀ → K₀.Sub Unit) → Prop
  bot : Good fun _ => ⊥
  sup {A B} : Good A → Good B → Good fun z => A z ⊔ B z
  perm {A} (g) : Good A → Good fun z => perm g (A z)
  image {A} (R : K₀.Sub (Unit ⊕ Unit)) : Good A → Good fun z => R.relImage (A z)
  law {A U Y θ} : Good A → MeasurableSet U → Y ≤ ball 0 → 0 < θ →
    ((Weight.ulim 𝒰 w).restrict (π ⁻¹' (plane₀ ⁻¹' U)) fun z => len Y (ball θ ⊔ sub (A (π z)))) = w₀.restrict (plane₀ ⁻¹' U) fun z => len Y (ball θ ⊔ sub (A z))
  ae {U} : MeasurableSet U → ∀ᶠ z in (Weight.ulim 𝒰 w).ae, ∀ᶠ i in 𝒰, plane i (z i) ∈ U ↔ plane₀ (π z) ∈ U

section
variable {K : Lin} [Tensor K] [ValuedField K]

open Classical in
def mask (U : Set P) (A : P → K.Sub Unit) (z : P) : K.Sub Unit := if z ∈ U then A z else ⊤

theorem mean_mask (w : Weight P) (U) (A : P → K.Sub Unit) (Y Z) : (w fun z => len Y (Z ⊔ sub (mask U A z))) = w.restrict U fun z => len Y (Z ⊔ sub (A z)) := by
  rw [restrict_apply]; congr 1; ext z; by_cases h : z ∈ U <;> simp [mask, h]

theorem hullAt_congr {w : Weight P} {v : Weight P₀} {A : P → K.Sub Unit} {B θ Λ}
    (h : ∀ Y ≤ ball 0, (w fun z => len Y (ball θ ⊔ sub (A z))) = v fun z => len Y (ball θ ⊔ sub (B z))) : w.hullAt θ Λ (ball 0) A = v.hullAt θ Λ (ball 0) B :=
  congrArg (· / θ) (iInf_congr fun J => by simp [lenShare, vanish, h _ J.2.1])

def Rebases (X Y : Samp K P) : Prop := ∃ (A : _) (_ : HasLim A) (Λ : K.Mod Unit) (b : Basis Λ (⊤ : K.Sub Unit)),
  Λ ≋ ball 0 ∧ sampledSystem₂ ⊤ A = X ∧ sampledSystem₂ ⊤ (fun z => b.rel.relPreimage (A z)) = Y

end

namespace Bridge
variable {𝒰 K w plane K₀ w₀ plane₀} (ℬ : Bridge 𝒰 K w plane K₀ w₀ plane₀) {A A' : P₀ → K₀.Sub Unit} {B B' : ∀ i, P → (K i).Sub Unit} {S T : Set Site}
  {U : Set Lattices.Lat} {θ Λ : ℝ} {X₀ Y₀ : Samp K₀ P₀} {X Y : ∀ i, Samp (K i) P}

variable (A B S) in
structure Kernels : Prop extends Tends ℬ.σ w (fun z => A (ℬ.π z)) B S where
  good : ℬ.Good A
  on (z) : On S (A z)

variable (X₀ X) in
structure Converges : Prop where
  pos : ∃ x > 0, ∀ z, X₀.rank z = x
  out : ∃ A B S, ℬ.Kernels A B S ∧ sampledSystem₂ ⊤ A = X₀ ∧ ∀ i, sampledSystem₂ ⊤ (B i) = X i

variable {ℬ}

namespace Kernels
variable (h : ℬ.Kernels A B S)
include h

theorem hasLim_left : HasLim A := .of_on h.countable h.on
theorem hasLim_right (i) : HasLim (B i) := .of_on h.countable (h.right i)

theorem tends_mask (u : MeasurableSet U) : Tends ℬ.σ w (mask (ℬ.π ⁻¹' (plane₀ ⁻¹' U)) fun z => A (ℬ.π z)) (fun i => mask (plane i ⁻¹' U) (B i)) S := by
  have o (i z) : On S (mask (plane i ⁻¹' U) (B i) z) := by unfold mask; split; exacts [h.right .., Class.top _]
  refine ⟨h.countable, fun z => by unfold mask; split; exacts [h.on _, Class.top _], o, ?_⟩
  filter_upwards [h.ae, ℬ.ae u] with z e k
  have := h.hasLim z; have := HasLim.of_on h.countable fun i => o i (z i)
  by_cases m : plane₀ (ℬ.π z) ∈ U
  · rw [ℬ.V.lim_congr (Y := fun i => B i (z i)) (k.mono fun i k => by simp [mask, k, m])]; simpa [mask, m]
  · rw [ℬ.V.lim_congr (Y := fun _ => ⊤) (k.mono fun i k => by simp [mask, k, m])]; simp [mask, m]

theorem length {Y Z} (y : Approach ℬ.σ Y Z) (p : 0 < θ) (u : MeasurableSet U) :
    Tendsto (fun i => (w i).restrict (plane i ⁻¹' U) fun z => len (Z i) (ball θ ⊔ sub (B i z))) 𝒰
      (𝓝 (w₀.restrict (plane₀ ⁻¹' U) fun z => len Y (ball θ ⊔ sub (A z)))) := by
  simpa only [mean_mask, ℬ.law h.good u y.le p] using (h.tends_mask u).length y p

theorem share (u : MeasurableSet U) : Tendsto (fun i => ((w i).restrict (plane i ⁻¹' U)).share (B i) ⊤) 𝒰 (𝓝 ((w₀.restrict (plane₀ ⁻¹' U)).share A ⊤)) := by
  have e {K : Lin} [Tensor K] [ValuedField K] (a : K.Sub Unit) : exc ⊤ a = len (ball 0) (ball 1 ⊔ sub a) := by
    simpa using (len_target (ball 0) a zero_le_one).symm
  simpa only [Weight.share, e, mean_mask, ℬ.law h.good u le_rfl one_pos] using (h.tends_mask u).share

theorem spans {Y Z} (y : Approach ℬ.σ Y Z) (p : 0 < θ) (u : MeasurableSet U) :
    Tendsto (fun i => (w i).restrict (plane i ⁻¹' U) fun z => len (ball 0) (Z i ⊔ ball θ ⊔ sub (B i z))) 𝒰
      (𝓝 (w₀.restrict (plane₀ ⁻¹' U) fun z => len (ball 0) (Y ⊔ ball θ ⊔ sub (A z)))) := by
  simpa [len_spans y.le p, len_spans (y.le_ball _) p, Weight.share] using ((h.share u).const_mul θ).sub (h.length y p u)

theorem hullAt (p : 0 < θ) (l : 0 ≤ Λ) (u : MeasurableSet U) :
    Tendsto (fun i => ((w i).restrict (plane i ⁻¹' U)).hullAt θ Λ (ball 0) (B i)) 𝒰 (𝓝 ((w₀.restrict (plane₀ ⁻¹' U)).hullAt θ Λ (ball 0) A)) := by
  convert (h.tends_mask u).hullAt ℬ.scales p l using 2 <;> refine hullAt_congr fun Y y => ?_ <;> rw [mean_mask]
  rw [ℬ.law h.good u y p]

theorem perm (g) : ℬ.Kernels (fun z => GaussianFoundations.perm g (A z)) (fun i z => GaussianFoundations.perm g (B i z)) (g '' S) :=
  ⟨⟨h.countable.image g, fun _ => On.image (h.on _) g, fun _ _ => On.image (h.right ..) g, h.ae.mono fun z e => by
    have := h.hasLim z; simp [e]⟩, ℬ.perm g h.good, fun _ => On.image (h.on _) g⟩

theorem sup (k : ℬ.Kernels A' B' T) (d : Disjoint S T) : ℬ.Kernels (fun z => A z ⊔ A' z) (fun i z => B i z ⊔ B' i z) (S ∪ T) := by
  have := h.on; have := k.on; have := h.right; have := k.right
  refine ⟨⟨h.countable.union k.countable, fun _ => by sites, fun _ _ => by sites, ?_⟩, ℬ.sup h.good k.good, fun _ => by sites⟩
  filter_upwards [h.ae, k.ae] with z e e'
  have := h.hasLim z; have := k.hasLim z
  simpa [e, e'] using ℬ.V.lim_sup_pow d (.of_forall fun i => h.right i (z i)) (.of_forall fun i => k.right i (z i))

end Kernels

namespace Converges

protected theorem one : ℬ.Converges 1 fun _ => 1 :=
  ⟨⟨1, by simp⟩, _, fun _ _ => ⊥, ∅, ⟨⟨by simp, by simp, by simp, by simp⟩, ℬ.bot, by simp⟩, rfl, fun _ => rfl⟩

variable (h : ℬ.Converges X₀ X)
include h

theorem exists_off {N} [HasLim A] (e : sampledSystem₂ N A = X₀) (c : T.Countable) (o : ∀ z, On Tᶜ (A z)) :
    N = ⊤ ∧ ∃ B S, ℬ.Kernels A B S ∧ Disjoint T S ∧ ∀ i, sampledSystem₂ ⊤ (B i) = X i := by
  obtain ⟨A', B, S, k, e', x⟩ := h.out
  have := k.hasLim_left; have := k.hasLim_right
  obtain ⟨g, n, a⟩ := sample_eq_iff.1 (e'.trans e.symm)
  obtain rfl : ⊤ = N := by simpa using n
  have k := k.perm g
  simp only [top_inf_eq] at a; simp only [a] at k
  obtain ⟨u, fix, d⟩ := exists_perm_disjoint (k.countable.mono (Set.inter_subset_left (t := Tᶜ))) k.countable c (by sites)
  have k' := k.perm u
  simp only [fun z => On.fixed (On.inter (k.on z) (o z)) fix] at k'
  exact ⟨rfl, _, _, k', d, fun i => Eq.trans (sample_eq_iff.2 ⟨u * g, by simp [perm_mul]⟩).symm (x i)⟩

protected theorem mul (k : ℬ.Converges Y₀ Y) : ℬ.Converges (X₀ * Y₀) fun i => X i * Y i := by
  obtain ⟨⟨x, p, r⟩, A, B, S, a, rfl, e⟩ := h
  obtain ⟨y, q, r'⟩ := k.pos
  obtain ⟨N, A', T, t, d, -, o, -, rfl⟩ := Y₀.exists_off a.countable
  have := HasLim.of_on t o
  obtain ⟨rfl, B', S', b, d', e'⟩ := k.exists_off rfl a.countable fun z => On.compl (o z) d
  have := a.hasLim_left; have := a.hasLim_right; have := b.hasLim_right
  exact ⟨⟨x * y, mul_pos p q, fun z => by rw [Samp.rank_mul, r, r']⟩, _, _, _, a.sup b d',
    by rw [sampled_mul_of_disjoint d' (Class.top _) a.on (Class.top _) b.on, top_inf_eq], fun i => by
      rw [← e, ← e', sampled_mul_of_disjoint d' (Class.top _) (a.right i) (Class.top _) (b.right i), top_inf_eq]⟩

protected theorem pow (n : ℕ) : ℬ.Converges (X₀ ^ n) fun i => X i ^ n := by
  induction n with
  | zero => exact .one
  | succ n k => simpa only [pow_succ] using k.mul h

theorem rank_pos [w₀.IsMean] : 0 < w₀ X₀.rank := by obtain ⟨x, p, r⟩ := h.pos; simpa [funext r]

theorem rank : Tendsto (fun i => w i (X i).rank) 𝒰 (𝓝 (w₀ X₀.rank)) := by
  obtain ⟨A, B, S, k, rfl, e⟩ := h.out
  have := k.hasLim_left; have := k.hasLim_right
  simpa [← e] using k.share .univ

theorem hullAt (p : 0 < θ) (u : MeasurableSet U) (Λ : ℝ) (l : 0 ≤ Λ := by positivity) :
    Tendsto (fun i => (X i).hullAt ((w i).restrict (plane i ⁻¹' U)) θ Λ) 𝒰 (𝓝 (X₀.hullAt (w₀.restrict (plane₀ ⁻¹' U)) θ Λ)) := by
  obtain ⟨A, B, S, k, rfl, e⟩ := h.out
  have := k.hasLim_left; have := k.hasLim_right
  simpa [← e] using k.hullAt p l u

theorem exists_iso [Unbounded (𝒰 : Filter I)] (iso : X₀.Iso Y₀) : ∃ Y, ℬ.Converges Y₀ Y ∧ ∀ i, Rebases (X i) (Y i) := by
  obtain ⟨pos, A, B, S, k, rfl, e⟩ := h
  have := k.hasLim_left; have := k.hasLim_right
  rw [iso.rank_eq] at pos
  obtain ⟨N, R, r, rfl⟩ := Samp.iso_iff.1 iso
  obtain rfl : N = ⊤ := eq_of_le_of_rk_le le_top (by simpa using r.rk_sub.le)
  have r' : GraphIso (ℬ.σ R) ⊥ ⊤ ⊥ ⊤ := by simpa using r.hom ℬ.σ.toHom
  obtain ⟨Λ, b, bounded, l, E⟩ := exists_lim_basis ℬ.V r'.symm
  obtain ⟨⟨T, t, o⟩, T', t', o'⟩ := And.intro l.out (Site.exists_large (eventually_on R))
  have a (z) : On (S ∪ T ∪ T') (R.relImage (A z)) := Class.relImage _ (On.inr o') (On.inl (On.inl (k.on z)))
  refine ⟨_, ⟨pos, _, fun i z => (b i).rel.relPreimage (B i z), _, ⟨⟨(k.countable.union t).union t', fun _ => a _,
    fun i z => On.inl (Class.relPreimage _ (On.inr (o i)) (On.inl (k.right i z))), k.ae.mono fun z e => ?_⟩, ℬ.image R k.good, a⟩, rfl, fun _ => rfl⟩,
    fun i => ⟨_, this i, _, b i, bounded i, e i, rfl⟩⟩
  have := k.hasLim z
  have E : (ℬ.V.lim fun i => (b i).rel.relSymm) = ℬ.σ R := by simp [E]
  simp only [← relImage_relSymm]
  rw [ℬ.σ.toHom.map_relImage, ← E, ← e]
  exact ℬ.V.lim_relImage_of_iso
    (.of_forall fun i => (b i).iso.symm.source ▸ le_top.trans (by simpa using (bounded i).2.span_le)) (E ▸ r'.kernel) (E ▸ r'.slack)

end Converges
end Bridge
end RankTwoForms.Leaf.Near

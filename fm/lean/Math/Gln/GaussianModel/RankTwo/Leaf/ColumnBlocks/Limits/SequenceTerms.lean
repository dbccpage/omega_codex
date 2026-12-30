import Gln.GaussianModel.RankTwo.Leaf.ColumnBlocks.Limits.ConvergentSystems
import Gln.GaussianModel.RankTwo.Leaf.ColumnBlocks.Defs

noncomputable section
namespace RankTwoForms.Leaf.Near.Bridge
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Filter MeasureTheory

variable {I P P₀ : Type} {𝒰 : Ultrafilter I} {K : I → Lin} [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] {w : I → Weight P} [∀ i, (w i).IsMean]
  {plane : I → P → Lattices.Lat} {K₀ : Lin} [Tensor K₀] [ValuedField K₀] {w₀ : Weight P₀} [w₀.IsMean] {plane₀ : P₀ → Lattices.Lat}
  {ℬ : Bridge 𝒰 K w plane K₀ w₀ plane₀} {U : Set Lattices.Lat} {D D' H Λ ε ε' η η' ζ ζ' : ℝ} {X₀ Y₀ : Samp K₀ P₀} {X Y : ∀ i, Samp (K i) P}
  {𝓝₀ : ℝ → Samp K₀ P₀ → Prop} {𝓝 : ∀ i, ℝ → Samp (K i) P → Prop}

variable (ℬ 𝓝₀ 𝓝) in
def Reaches : Prop := ∀ ⦃b X₀⦄, 𝓝₀ b X₀ → ∃ X, ℬ.Converges X₀ X ∧ ∀ i, ∀ b' ≥ b, 𝓝 i b' (X i)

namespace Converges
variable (h : ℬ.Converges X₀ X)
include h

theorem hasSection (s : HasSection w₀ X₀ (plane₀ ⁻¹' U) H ε) (u : MeasurableSet U) (p : 0 ≤ H) (e : 0 ≤ ε) (l : ε < ε') :
    ∀ᶠ i in 𝒰, HasSection (w i) (X i) (plane i ⁻¹' U) H ε' := by
  obtain rfl | p := p.eq_or_lt
  · refine .of_forall fun i => ⟨⊥, bot_le, ?_⟩
    have := e.trans l.le; have : 0 ≤ w i (X i).rank := (w i).nonneg (by simp)
    simp [len_of_le, le_sup_of_le_left]; constructor <;> positivity
  obtain ⟨top, B, S, k, -, E⟩ := h.exists_off X₀.sampled_source_kernel Set.countable_empty (by simp)
  obtain ⟨Y, y, r, s⟩ := s
  rw [top, lat_top] at y s
  obtain ⟨Z, z⟩ := exists_approach ℬ.scales y
  have pos := h.rank_pos
  obtain ⟨c, c₁, c₂⟩ := exists_between (r.trans_lt (by gcongr : _ < (1 + ε') * w₀ X₀.rank))
  filter_upwards [z.rank c₁, (h.rank.const_mul _).eventually_const_le c₂,
    ((k.spans z p u).add (k.length z p u.compl)).eventually_lt (h.rank.const_mul ε') (s.trans_lt (by gcongr))] with i r r' s
  have := k.hasLim_right i
  obtain ⟨g, n, a⟩ := Samp.exists_perm ⊤ (B i)
  rw [E] at n a
  refine ⟨move g (Z i), by simpa [n] using (move g).mono (z.le_ball i), by simpa using r.trans r', le_of_eq_of_le ?_ s.le⟩
  congr 2 <;> ext <;> refine Eq.trans ?_ (len_move g ..) <;> simp [n, a]

theorem spans (k : ℬ.Converges Y₀ Y) (s : Spans w₀ X₀ Y₀ H ε) (p : 0 < H) (l : ε < ε') : ∀ᶠ i in 𝒰, Spans (w i) (X i) (Y i) H ε' := by
  obtain ⟨S, N, M, A, A', _, lim, -, -, o, e, e', J, j, s, s'⟩ := s
  obtain ⟨T, t, o'⟩ := lim.out
  have o' (z) := On.inter (o' z) (o z).2.1
  obtain ⟨rfl, B, S₁, a, d, E⟩ := h.exists_off e (t.mono (Set.inter_subset_left (t := Sᶜ))) fun z => On.mono (o z).1 fun _ m n => n.2 m
  obtain ⟨rfl, B', S₂, b, d', E'⟩ := k.exists_off e' a.countable fun z => On.compl (o' z) d.symm
  rw [top_inf_eq, lat_top] at j s'
  obtain ⟨Z, z⟩ := exists_approach ℬ.scales j
  have pos := (h.mul k).rank_pos
  have t := (a.sup b d').length z one_pos .univ
  have t' := a.spans z p .univ
  simp only [Set.preimage_univ, Weight.restrict_univ] at t t'
  filter_upwards [t.eventually_lt ((h.mul k).rank.const_mul ε') (s.trans_lt (by gcongr)),
    t'.eventually_lt ((h.mul k).rank.const_mul ((1 + ε') * H)) (s'.trans_lt (by gcongr))] with i s s'
  exact ⟨S₁, ⊤, ⊤, _, _, a.hasLim_right i, b.hasLim_right i, Class.top _, Class.top _, fun z => ⟨a.right i z, On.compl (b.right i z) d', le_top, le_top⟩,
    E i, E' i, Z i, by simpa using z.le_ball i, s.le, by rw [top_inf_eq, lat_top]; exact s'.le⟩

variable (r : ℬ.Reaches 𝓝₀ 𝓝)
include r

theorem areSpanned (s : Spanned w₀ 𝓝₀ X₀ ζ) (l : ζ < ζ') : AreSpanned 𝒰 w 𝓝 X ζ' := fun H m => by
  obtain ⟨R₀, n, s⟩ := s H m
  obtain ⟨R, k, n⟩ := r n
  exact (k.spans h s m.1 l).mono fun i s => ⟨_, n i _ l.le, s⟩

theorem areBlocks (s : IsBlock w₀ 𝓝₀ plane₀ X₀ U D D' Λ η ζ) (degree : ∀ i, 𝓝 i (D * volume.real U + D' * (1 - volume.real U) + ζ') (X i))
    (u : MeasurableSet U) (v : volume.real U ∈ Set.Ioo 0 1) (l : ζ < ζ') (l' : η < η') (p : 0 < D := by positivity) (p' : 0 ≤ D' := by positivity)
    (q : 0 ≤ Λ := by positivity) (z : 0 ≤ ζ := by positivity) : AreBlocks 𝒰 w 𝓝 plane X U D D' Λ η' ζ' := by
  have v₀ := v.1; have v₁ := sub_pos.2 v.2
  obtain ⟨-, ⟨R₀, n, s, s'⟩, c, counts⟩ := s
  obtain ⟨R, k, n⟩ := r n
  refine ⟨.of_forall degree, ?_, c + 1, fun d d₀ m m₀ Θ o ε e => ?_⟩
  · filter_upwards [(k.mul h).hasSection s u (by positivity) z l, (k.mul h).hasSection s' u.compl (by positivity) z l] with i s s'
    exact ⟨_, n i _ l.le, s, s'⟩
  obtain ⟨F₀, T₀, μ, μ₀, f, t, s, hulls⟩ := counts d d₀ m m₀ Θ o _ (half_pos e)
  obtain ⟨⟨F, f, nf⟩, T, t, nt⟩ := And.intro (r f) (r t)
  have a := f.mul h; have b := a.mul (t.pow m); have := a.rank_pos; have := b.rank_pos
  have low (θ) (i : θ ∈ Θ) := (a.rank.const_mul ((1 - η') * D * volume.real U * μ)).eventually_lt (a.hullAt (o θ i).1 u (Λ * D * μ))
    ((hulls θ i).1.trans_lt' (by gcongr))
  have high (θ) (i : θ ∈ Θ) := (b.hullAt (o θ i).1 u (μ / ε)).eventually_lt ((b.hullAt (o θ i).1 u (m * d * μ)).add (b.rank.const_mul ((c + 1) * μ)))
    (((Samp.hullAt_mono _ _ le_rfl (by gcongr; linarith) (o θ i).1).trans (hulls θ i).2).trans_lt (by gcongr; simp))
  filter_upwards [Θ.eventually_all.2 low, Θ.eventually_all.2 high, t.hasSection (s U (by simp)) u (by positivity) (by positivity) (half_lt_self e),
    t.hasSection (s .univ (by simp)) .univ (by positivity) (by positivity) (half_lt_self e)] with i low high s s'
  exact ⟨F i, T i, μ, μ₀, nf i _ l.le, nt i _ (by linarith), by simpa using ⟨s, s'⟩, fun θ i => ⟨(low θ i).le, (high θ i).le⟩⟩

end Converges
end RankTwoForms.Leaf.Near.Bridge

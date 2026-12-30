import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.Points.Flatness
import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.Defs
import Gln.GaussianModel.MaassForms.RichFields.CompositumEmbedding

namespace SteinbergRankThree.Constants
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Lin.Sub Filter Topology

variable {L k K Ω Ω' : Lin} [World L] [Tensor k] [Tensor K] [Tensor Ω] [Tensor Ω'] {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z} {ι : Type}
  [Finite ι] {A : L.Sub ι} {S : Set Site} {ε : ℝ} {j : SitedFieldEmbedding k Ω} {j' : SitedFieldEmbedding k Ω'} {ξ : PartialFieldEmb N.field Ω} {ξ' : PartialFieldEmb N.field Ω'}

namespace Points

theorem eventually_le_of_spread {f : Z → ℝ} {n : ℕ} (h : ∀ z : Fin (n + 1) → Z, Spread z → ∑ a, f (z a) ≤ (n + 1) * ε) :
    ∀ᶠ z in cocompact Z, f z ≤ ε := by
  by_contra! k
  obtain ⟨u, large, far⟩ := Rules.exists_spread k
  refine (h (u ·) (far.comp_of_injective Fin.val_injective)).not_gt ?_
  simpa using Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun (a : Fin (n + 1)) _ => large a

variable [HasCopies L]

theorem exists_test (a : N.field A) (s : S.Countable) (e : 0 < ε) : ∃ (w : ℕ) (Γ : L.Sub (Fin w × ι)), Neutral Γ ∧
    ∀ {Ω : Lin} [Tensor Ω] (ξ : PartialFieldEmb N.field Ω) {X}, On S X → ∀ᶠ z in cocompact Z, dist (rk (ξ (N.act z A) ⊓ X)) (rk (ξ Γ ⊓ X.right _) / w) ≤ ε := by
  obtain ⟨T, n, w, m, Γ, -, d, neutral, h⟩ := exists_presents N a s e
  refine ⟨w, Γ, neutral, fun ξ X o => ?_⟩
  have k z spread := (h ξ z spread).elim fun _ h => h.abs_sum_le (On.compl o d.symm)
  simp only [abs_le', ← Finset.sum_neg_distrib, Nat.card_fin, Fintype.card_fin, Nat.cast_succ] at k
  filter_upwards [eventually_le_of_spread (f := fun z => rk (ξ (N.act z A) ⊓ X) - _) fun z h => (k z h).1,
    eventually_le_of_spread (f := fun z => -(rk (ξ (N.act z A) ⊓ X) - _)) fun z h => (k z h).2] with z a b using abs_le'.2 ⟨a, b⟩

theorem tendsto_dist (h : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, Neutral X → ∃ C, ξ X = j C ∧ ξ' X = j' C) (a : N.field A) (X : k.Sub ι)
    {I : Type} {l : Filter I} {z z' : I → Z} (far : Tendsto z l (cocompact Z)) (far' : Tendsto z' l (cocompact Z)) :
    Tendsto (fun i => dist (rk (ξ (N.act (z i) A) ⊓ j X)) (rk (ξ' (N.act (z' i) A) ⊓ j' X))) l (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε e => ?_
  obtain ⟨S, s, o⟩ := exists_on X
  obtain ⟨w, Γ, neutral, test⟩ := exists_test (ε := ε / 3) a s (by positivity)
  obtain ⟨C, c, c'⟩ := h neutral
  filter_upwards [far.eventually (test ξ (j.on o)), far'.eventually (test ξ' (j'.on o))] with i x y
  simp only [c, c', ← Lax.map_right, ← Hom.map_inf, Emb.rk_eq] at x y
  rw [Real.dist_0_eq_abs, abs_dist]
  exact (dist_triangle_right ..).trans_lt ((add_le_add x y).trans_lt (by linarith))

end Points

namespace Enlargement
variable [Complete k] (𝓔 : Enlargement N k K)

theorem rk_act_inf (z) (a : N.field A) (X : k.Sub ι) : rk (𝓔.old (N.act z A) ⊓ 𝓔.const X) = rk (𝓔.old A ⊓ 𝓔.const X) := by
  rw [← (𝓔.act z).rk_eq (𝓔.old A ⊓ _), Hom.map_inf, 𝓔.act_original z a, 𝓔.act_const]

theorem exists_emb [Complete Ω] (h : ∀ ⦃ι : Type⦄ [Finite ι] ⦃A : L.Sub ι⦄, N.field A → ∀ X, rk (ξ A ⊓ j X) = rk (𝓔.old A ⊓ 𝓔.const X)) :
    ∃ i : SitedFieldEmbedding K Ω, i.comp 𝓔.const = j ∧ ∀ (ι : Type) [Finite ι] (A : L.Sub ι), N.field A → i (𝓔.old A) = ξ A := by
  obtain ⟨τ, const, old⟩ := (𝓔.const.transfer j).exists_sup (ξ.comp 𝓔.old.symm fun _ _ _ => 𝓔.old.symm_mem) <| by
    intro ι _ A X a x
    obtain ⟨A, m, rfl⟩ := 𝓔.old.range_apply.1 a; obtain ⟨X, rfl⟩ := 𝓔.const.range_apply.1 x
    simpa [m] using h m X
  exact ⟨τ.after (.id K) fun _ _ _ => 𝓔.generate.ge trivial, SitedFieldEmbedding.ext fun _ _ X => (const (𝓔.const.range_self X)).trans (by simp),
    fun _ _ A a => (old (𝓔.old.range_self a)).trans (by simp [a])⟩

variable [HasCopies L]

theorem tendsto_test (h : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, Neutral X → ξ X = j (𝓔.base X)) (a : N.field A) (X : k.Sub ι) :
    Tendsto (fun z => rk (ξ (N.act z A) ⊓ j X)) (cocompact Z) (𝓝 (rk (𝓔.old A ⊓ 𝓔.const X))) :=
  (tendsto_const_nhds.congr fun z => (𝓔.rk_act_inf z a X).symm).congr_dist <|
    Points.tendsto_dist (fun _ _ _ n => ⟨_, 𝓔.eq_const_base n, h n⟩) a X tendsto_id tendsto_id

theorem definedOver_const_range_of_isRich [IsRich k] (a : N.field A) : Maass.old 𝓔.const.range (𝓔.old A) := by
  refine exchangeable_of_dist_turn_perm_lt fun g ε e => ?_
  obtain ⟨S, s, o⟩ := exists_on A
  obtain ⟨T, n, w, m, Γ, t, d, neutral, h⟩ := Points.exists_presents (ε := ε / 4) N a (s.union (s.image g)) (by positivity)
  obtain ⟨d, d'⟩ := Set.disjoint_union_left.1 d
  obtain ⟨p, same, fix⟩ := Site.exists_glue₂ s t g 1 d (by simpa using d')
  obtain ⟨u, -, far⟩ := Rules.exists_spread (Z := Z) (.of_forall fun _ => trivial)
  obtain ⟨C, h⟩ := h 𝓔.old (u ·) (far.comp_of_injective Fin.val_injective)
  obtain ⟨Φ, -, off, packing, near⟩ := IsRich.out.swaps p T t fix (X := 𝓔.base Γ) trivial (ε / 4 * Nat.card (Fin w))
    (by have := h.pos; rw [← h.card]; positivity)
  replace off := 𝓔.const.on off
  replace packing : IsPacking (𝓔.const Φ) := packing.hom 𝓔.const.toHom
  have on z := 𝓔.old.on (N.act.mem z a) (N.act.on z a o)
  have turned := h.emb (turnEmb packing) (fun i => turnEmb_of_indep _ (On.indep_compl (h.on i) off)) fun i =>
    by rw [turnEmb_apply]; exact (On _).pack ((On _).packAlong off) ((On _).left (h.off i))
  have moved := h.emb (perm p) (fun i => On.fixed (h.on i) fix) fun i => On.congr (on _) same ▸ On.compl (On.image (on _) g) d'.symm
  obtain ⟨i, l⟩ := turned.exists_dist_le moved <| by
    simpa only [turnEmb_apply, 𝓔.eq_const_base neutral, map_turn, SitedFieldEmbedding.map_perm] using (𝓔.const.dist_eq ..).trans_le near.le
  rw [turnEmb_apply, On.congr (on _) same, ← 𝓔.act_original _ a, ← 𝓔.act_const (u i), ← map_turn, ← SitedFieldEmbedding.map_perm, Emb.dist_eq] at l
  exact ⟨_, 𝓔.const.range_self Φ, by linarith⟩

end Enlargement
end SteinbergRankThree.Constants

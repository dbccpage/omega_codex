import Gln.GaussianModel.Foundations.Moduli.Tripod.Defs

noncomputable section
namespace GaussianFoundations.Moduli
open Lin.Sub Filter Topology Galois Set
open Lines (Flags)
variable {Ω Ω' : Lin}

section
variable {ι κ : Type} [Finite ι] [Finite κ] (V : Rough Ω ι) (V' : Rough Ω κ) (τ : Tripod.Term)

theorem Rough.map_null (j : Hom Ω Ω') : (V.map (j ·)).null (V'.map (j ·)) = j (V.null V') := by simp [null, map]

theorem Rough.map_eval (j : Hom Ω Ω') : (V.map (j ·)).eval (V'.map (j ·)) τ = j (V.eval V' τ) := by
  unfold eval; induction τ <;> simp_all [null, map, step, tens]

@[simp] theorem Rough.rank_map [Ranked Ω] [Ranked Ω'] (j : Emb Ω Ω') : (V.map (j ·)).rank (V'.map (j ·)) τ = V.rank V' τ := by
  rw [rank, map_eval, map_null, Emb.excess_hom_eq]; rfl

end

namespace Tripod
variable [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω'] {ε q : ℝ}

theorem descends [ByRanks] (p : 0 < ε) : ∃ δ > 0, ∀ ⦃Ω Ω' : Lin⦄ [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω'] ⦃ι κ : Type⦄ [Finite ι]
    [Finite κ] ⦃V : Rough Ω ι⦄ ⦃V' : Rough Ω κ⦄ (j : SitedFieldEmbedding Ω Ω'), (V.map (j ·)).Close δ (V'.map (j ·)) → V.Close ε V' := by
  obtain ⟨δ, d, s, H⟩ := ByRanks.out ε p
  refine ⟨δ, d, fun Ω Ω' _ _ _ _ ι κ _ _ V V' j h => ?_⟩
  have n := (Rough.near_map _).1 h.left; have n' := (Rough.near_map _).1 h.right
  obtain ⟨g, a⟩ := n.toValid.exists_apart n'.toValid
  exact Rough.close_perm_right.1 <| H (a.map j) a (by simpa using h.perm 1 g) n (n'.map _) fun τ _ => by rw [Rough.rank_map]; simpa using d.le

variable {I J K : Type} {ι : I → Type} {κ : J → Type} {μ : K → Type} [∀ i, Finite (ι i)] [∀ i, Finite (κ i)] [∀ i, Finite (μ i)]
  {l : Filter I} {l' : Filter J} {l'' : Filter K} {U : ∀ i, Rough Ω (ι i)} {V : ∀ i, Rough Ω (κ i)} {W : ∀ i, Rough Ω (μ i)}

variable (l l' U V) in
def Same : Prop := ∀ ε > 0, ∀ᶠ i in l ×ˢ l', (U i.1).Close ε (V i.2)

namespace Same

theorem symm (h : Same l l' U V) : Same l' l V U := fun ε p => (tendsto_prod_swap.eventually (h ε p)).mono fun _ => .symm

theorem self (h : Same l l U U) (p : 0 < ε) : ∀ᶠ i in l, (U i).Close ε (U i) := (h ε p).diag_of_prod

theorem rescale (h : Same l l' U V) (hq : 0 < q) : Same l l' (fun i => (U i).rescale q) fun i => (V i).rescale q := fun _ p =>
  let ⟨δ, d, a, b⟩ := Rough.exists_rescale p hq; (h δ d).mono fun _ h => h.rescale d hq a b

theorem map_iff [ByRanks] (j : SitedFieldEmbedding Ω Ω') : Same l l' (fun i => (U i).map (j ·)) (fun i => (V i).map (j ·)) ↔ Same l l' U V :=
  ⟨fun h _ p => let ⟨δ, d, H⟩ := descends p; (h δ d).mono fun _ h => H j h, fun h ε p => (h ε p).mono fun _ h => h.map j⟩

variable [Transitive] (k : (⊤ : SubField Ω).HasPackings) (u : Same l l U U) (v : Same l' l' V V)
include k u v

theorem trans [l'.NeBot] (w : Same l'' l'' W W) (h : Same l l' U V) (h' : Same l' l'' V W) : Same l l'' U W := fun ε p => by
  obtain ⟨δ, d, H⟩ := Transitive.out ε p
  obtain ⟨j, a, b, c⟩ := ((v.self d).and ((h.symm δ d).curry.and (h' δ d).curry)).exists
  exact (((u.self d).and b).prod_mk ((w.self d).and c)).mono fun i h => H _ _ _ _ _ _ _ k h.1.1 a h.2.1 h.1.2.symm h.2.2

theorem of_frequently (h : ∀ ε > 0, ∃ᶠ i in l ×ˢ l', (U i.1).Close ε (V i.2)) : Same l l' U V := fun ε p => by
  obtain ⟨δ, d, H⟩ := Transitive.out ε p; obtain ⟨η, e, H'⟩ := Transitive.out δ d
  obtain ⟨s, m, a⟩ := eventually_prod_self_iff'.1 ((u δ d).and (u η e)); obtain ⟨t, m', b⟩ := eventually_prod_self_iff'.1 ((v δ d).and (v η e))
  obtain ⟨j, c, x, y⟩ := ((h η e).and_eventually (prod_mem_prod m m')).exists
  filter_upwards [prod_mem_prod m m'] with i ⟨x', y'⟩
  exact H _ _ _ _ _ _ _ k (a _ x' _ x').1 (b _ y _ y).1 (b _ y' _ y').1
    (H' _ _ _ _ _ _ _ k (a _ x' _ x').2 (a _ x _ x).2 (b _ y _ y).2 (a _ x' _ x).2 c) (b _ y _ y').1

end Same

variable {A A' : Flags Ω}

theorem unit_rescale (h : A.IsTripod) (p : 0 < q) : (A.rescale q).unit = A.unit / q := by
  have := h.rank q⁻¹ le_rfl le_rfl; have u := h.unit_pos
  simp only [h.flag_x.top le_rfl, h.flag_m.top le_rfl, inf_top_eq, sub_zero] at this
  rw [Flags.unit]; dsimp only; rw [one_div, this, ENNReal.toReal_ofReal (by positivity)]; rfl

theorem truncate_rescale (h : A.IsTripod) (p : 0 < q) : truncate (A.rescale q) = fun F => (truncate A F).rescale q := by
  ext1 F; simp [truncate, Rough.rescale, unit_rescale h p]

variable [Theory] [a : A.IsLine] [a' : A'.IsLine]

theorem hasGraph_iff : A.HasGraph A' ↔ Same atTop atTop (truncate A) (truncate A') :=
  ⟨Truncations.close, fun h => (Truncations.hasGraph a.tripod a'.tripod fun ε p => (h ε p).frequently).imp fun _ h => h.toIsGraph⟩

theorem hasGraph_rescale_iff (p : 0 < q) : A.HasGraph (A'.rescale q) ↔ Same atTop atTop (truncate A) fun F => (truncate A' F).rescale q := by
  have := (Lines.Theory.out Ω).isLine_rescale A' p
  rw [hasGraph_iff, truncate_rescale a'.tripod p]

variable (A) in
theorem cauchy_truncate : Same atTop atTop (truncate A) (truncate A) := hasGraph_iff.1 (a.diagonal.imp fun _ h => h.toIsGraph)

end Tripod
end GaussianFoundations.Moduli

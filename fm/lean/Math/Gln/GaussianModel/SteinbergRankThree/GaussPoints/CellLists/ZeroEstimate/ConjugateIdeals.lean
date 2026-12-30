import Gln.GaussianModel.SteinbergRankThree.GaussPoints.CellLists.ZeroEstimate.Basic
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Uniqueness.TubeLimits
import Mathlib.Topology.Algebra.Group.SubmonoidClosure

noncomputable section
namespace SteinbergRankThree.Gauss.Upper
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField Hodge Fibre
open scoped ENNReal NNReal

variable {F : Lin} [Tensor F] [Complete F] {V : Hodge.Variety F} {B : Fibre V.const} {H : Type} [Group H] [TopologicalSpace H]
  [IsTopologicalGroup H] {ρ : Translations V.const H} {U : Subgroup H} {ζ : B.Pt} {α β : B.Test → ℝ} {O S T : Set (B.Test → ℝ)}

section
variable (c : IsCompact (U : Set H))
include c

theorem eq_of_le (a : α ∈ ρ.orbit U ζ) (b : β ∈ ρ.orbit U ζ) (l : α ≤ β) : α = β := by
  obtain ⟨u, a, rfl⟩ := a
  obtain ⟨v, b, rfl⟩ := b
  have : CompactSpace U := isCompact_iff_compactSpace.1 c
  let g : U := ⟨v * u⁻¹, mul_mem b (inv_mem a)⟩
  have h (n : ℕ) : ρ.onType v ζ.type ≤ ρ.onType ((g ^ n).1 * v) ζ.type := by
    induction n with
    | zero => simp
    | succ n h =>
      rw [show (g ^ n).1 * v = (g ^ (n + 1)).1 * u by simp [g, pow_succ, mul_assoc]] at h
      rw [onType_mul] at h ⊢; exact h.trans fun _ => l _
  have o : IsClosed {x : U | ρ.onType v ζ.type ≤ ρ.onType (x.1 * v) ζ.type} :=
    isClosed_le continuous_const ((ζ.continuous_onType ρ).comp (by fun_prop))
  exact l.antisymm (by simpa [g] using o.mem_of_mapClusterPt (mapClusterPt_self_zpow_atTop_pow g (-1)) (.of_forall h))

omit [IsTopologicalGroup H] in
theorem eventually_le (A) {e : ℝ} (p : 0 < e) : ∀ᶠ β in 𝓝[ρ.orbit U ζ] α, ∀ Y, α (A, Y) < β (A, Y) + e := by
  have h : ∀ᶠ β in 𝓝 α, ∀ u ∈ (U : Set H), ρ.onType u ζ.type = β → ∀ Y, α (A, Y) < β (A, Y) + e := by
    refine c.eventually_forall_of_forall_eventually fun u _ => ?_
    obtain rfl | n := eq_or_ne (ρ.onType u ζ.type) α
    · filter_upwards [Metric.tendsto_nhds.1 (((ρ.continuous A).comp continuous_snd).tendsto (ρ.onType u ζ.type, u)) e p] with x d q Y
      exact q ▸ sub_lt_iff_lt_add'.1 ((abs_sub_le_iff.1 (ζ.abs_type_sub _ _ Y)).2.trans_lt d)
    · exact ((isOpen_ne_fun ((ζ.continuous_onType ρ).comp continuous_snd) continuous_fst).eventually_mem (x := (α, u)) n).mono
        fun _ n e => (n e).elim
  exact eventually_nhdsWithin_iff.2 (h.mono fun _ h ⟨u, m, e⟩ => h u m e)

theorem exists_sheet (d : Dense {A : F.Sub Unit | V.Finite (sys ⊤ A)}) (a : α ∈ ρ.orbit U ζ) (o : O ∈ 𝓝 α) : ∃ b t, b.Finite V ∧ B.Order b t ∧
    (∀ᶠ β in 𝓝 α, ∀ w : B.Arc, w.centre.type = β → t w = 0) ∧
      ∃ N ∈ 𝓝ˢ (ρ.orbit U ζ), ∀ w : B.Arc, w.type ∈ N → w.centre.type ∈ N → t w ≠ ⊤ → w.type ∈ O ∧ w.centre.type ∈ O := by
  have k : IsCompact (ρ.orbit U ζ \ interior O) := (isCompact_orbit c).diff isOpen_interior
  have s : ρ.orbit U ζ \ interior O ⊆ _ := fun _ m => orbit_subset m.1
  have s' := Set.singleton_subset_iff.2 (orbit_subset a)
  have i := mem_interior_iff_mem_nhds.2 o
  obtain ⟨_, u, -, -, x, y⟩ := exists_order d k s isCompact_singleton s' (by rintro β m _ rfl l; exact m.2 (eq_of_le c m.1 a l ▸ i))
  obtain ⟨P, p, op, m⟩ := eventually_nhds_iff.1 ((nhdsSet_singleton (x := α) ▸ y).and o)
  obtain ⟨b, t, fin, ord, x', y'⟩ := exists_order d isCompact_singleton s' ((isCompact_orbit (ρ := ρ) (ζ := ζ) c).diff op)
    (fun _ m => orbit_subset m.1) (by rintro _ rfl β n l; exact n.2 (eq_of_le c a n.1 l ▸ m))
  have j {P : Set _} {q : _ → Prop} (o : IsOpen P) (h : ∀ᶠ β in 𝓝ˢ (ρ.orbit U ζ \ P), q β) : ∀ᶠ β in 𝓝ˢ (ρ.orbit U ζ), q β ∨ β ∈ P :=
    (Eventually.union (h.mono fun _ => .inl) (mem_of_superset o.mem_nhdsSet_self fun _ => .inr)).filter_mono (nhdsSet_mono (by simp))
  refine ⟨b, t, fin, ord, nhdsSet_singleton (x := α) ▸ x', _, (j isOpen_interior x).and (j op y'), fun w h h' n => ?_⟩
  have q := p _ (h.2.resolve_left fun h => n (h w rfl))
  exact ⟨q.2, interior_subset (h'.1.resolve_left fun h => by simpa [h w rfl] using q.1 w rfl)⟩

end

def Covers (l : Filter (List B.Rat)) (a : Letters F) (g : B.Rat → B.Arc → ℝ≥0∞) (C S : Set (B.Test → ℝ)) : Prop :=
  ∃ b : Letters F, b.Finite V ∧ ∃ N ∈ 𝓝ˢ C, ∀ η > (0 : ℝ≥0), ∀ᶠ E in l, ∃ h, B.Order (a + η • b) h ∧
    (∀ᶠ β in 𝓝ˢ S, ∀ w : B.Arc, w.centre.type = β → h w = 0) ∧ ∀ y ∈ E, ∀ w : B.Arc, w.type ∈ N → w.centre.type ∈ N → g y w ≤ h w

theorem Covers.of_local {l a g} (d : Dense {A : F.Sub Unit | V.Finite (sys ⊤ A)}) (c : IsCompact S)
    (h : ∀ α ∈ S, ∃ T ∈ 𝓝[S] α, Covers l a g O T) : Covers l a g O S := by
  refine c.induction_on ?_ ?_ ?_ h
  · obtain ⟨A, fin⟩ := d.nonempty
    exact ⟨letter A, .single fin _, _, univ_mem, fun η p => .of_forall fun _ =>
      ⟨_, ((order_top fin).smul η).mono le_add_self, by simp, by simp [ENNReal.smul_def, p.ne']⟩⟩
  · rintro S T l ⟨b, fin, N, n, h⟩
    exact ⟨b, fin, N, n, fun η p => (h η p).mono fun _ ⟨h, o, x, y⟩ => ⟨h, o, x.filter_mono (nhdsSet_mono l), y⟩⟩
  · rintro S T ⟨b, fin, N, n, h⟩ ⟨b', fin', N', n', h'⟩
    refine ⟨_, fin.add fin', _, inter_mem n n', fun η p => ?_⟩
    filter_upwards [h η p, h' η p] with E ⟨h, o, x, y⟩ ⟨h', o', x', y'⟩
    exact ⟨h ⊓ h', (o.mono (by simp)).inf (o'.mono (by simp)),
      .union (x.mono fun _ h w e => by simp [h w e]) (x'.mono fun _ h w e => by simp [h w e]),
      fun z m w s t => le_inf (y z m w s.1 t.1) (y' z m w s.2 t.2)⟩

theorem covers_orbit {σ : Shape F} {N A : F.Sub Unit} {a s e : ℝ} (c : IsCompact (U : Set H)) (d : Dense {A : F.Sub Unit | V.Finite (sys ⊤ A)})
    (f : ∀ u ∈ U, ρ.toAction u σ.A = σ.A) (n : V.const N) (p : 0 < e)
    (h : ∀ α ∈ ρ.orbit U ζ, ∃ u ∈ U, ρ.onType u ζ.type = α ∧ σ.Kills ζ N (ρ.toAction u A) a s e) :
    Covers (successive (comap Rat.type (𝓝 ζ.type)) σ.r) (.single (sys N (N ⊓ A)) (exc N A).toNNReal)
      (fun y w => .ofReal (exc N A - 2 * e - e) * (.ofReal s * w.ord a σ.A (y.x σ.C))) (ρ.orbit U ζ) (ρ.orbit U ζ) := by
  refine .of_local d (isCompact_orbit c) fun α m => ?_
  obtain ⟨u, mem, rfl, O, o, h⟩ := h α m
  obtain ⟨b, t, fin, ord, x, P, q, y⟩ := exists_sheet (O := ρ.onType u⁻¹ ⁻¹' O) c d m
    ((continuous_pi fun _ => continuous_apply _ : Continuous (ρ.onType (B := B) u⁻¹)).tendsto' _ _ (by simp [← onType_mul]) o)
  refine ⟨_, (eventually_le c (N ⊓ A) p).and (nhdsWithin_le_nhds x.eventually_nhds), b, fin, P, q, fun η pos => ?_⟩
  filter_upwards [h] with E ⟨Y, l, unit, h⟩
  rw [← ρ.const u n, ← (ρ.toAction u).map_inf] at unit h
  rw [Emb.excess_hom_eq] at unit
  have k := Order.ord (A := N ⊓ A) (r := exc N A - 2 * e) n inf_le_left l (by simp [p.le])
  rw [show exc N (N ⊓ A) = exc N A by simp [GaussianFoundations.excess_eq_rank_sub_rank_inf₂]] at k
  refine ⟨_, k.add (ord.smul η), eventually_nhdsSet_iff_forall.2 fun β b => ?_, fun z m w i j => ?_⟩
  · have : exc N A - 2 * e < β (N ⊓ A, Y) := by have := b.1 Y; dsimp [Translations.onType] at this; linarith
    filter_upwards [((continuous_apply (N ⊓ A, Y)).tendsto β).eventually_const_lt this, b.2]
    rintro _ l z w rfl
    simp [z w rfl, Arc.ord_eq_zero.2 l.le]
  by_cases top : t w = ⊤
  · simp [top, ENNReal.smul_def, pos.ne']
  have k := h z m (@Arc.mk _ _ _ B (w.toPt.move ρ u⁻¹) w.valued w.trivial) (y w i j top).1 (y w i j top).2
  change ∀ θ > 0, _ ≤ _ * w.ord a (ρ.toAction u⁻¹ σ.A) _ → excMod θ (w.j Y) (w.x (ρ.toAction u⁻¹ _)) ≤ e at k
  rw [f _ (inv_mem mem), Action.inv_apply_apply] at k
  exact le_add_right (mul_le_ord k)

end SteinbergRankThree.Gauss.Upper

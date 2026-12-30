import Gln.GaussianModel.SteinbergForms.Canonical.RationalModel.Cox.Limit
import Gln.GaussianModel.SteinbergForms.Canonical.RationalModel.Cox.RationalForms
import Gln.GaussianModel.SteinbergForms.Canonical.RationalModel.Cox.BaseChange
import Gln.GaussianModel.SteinbergForms.Canonical.RationalModel.Cox.DirectedGauges
import Gln.GaussianModel.SteinbergForms.Canonical.RationalModel.Cox.CountableAction

namespace SteinbergForms.Sections.Acting

open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Filling Lifting Canonical.Model Canonical.Model.Ultra
open SteinbergRankThree (Bop)

noncomputable section

variable [SteinbergRankThree.Datum] {G : DimGroup} {K Ω : Lin} [Tensor Ω] [Complete Ω] {P : Type} [MulAction G P] {X : Variety Ω G P} {F : X.Ground} {S S' U W : Set Site}
  [Tensor K] [ValuedField K] {n q : ℕ} [n.AtLeastTwo] [NeZero q] {Y : Fibre n K} {Z : Y.Pt → Bool} {D : Filling.Divisor n} {𝒰 : Ultrafilter ℕ}
  [Unbounded (𝒰 : Filter ℕ)] {V : ValuedPow 𝒰 1 K} {v : SteinbergRankThree.Limit.Scaled V} {j : PartialFieldEmb F.const K} {j' : PartialFieldEmb F.const V.K} (A : Acting S q Y Z)

abbrev other {Z'} (A' : Acting S' q (ultra Y v).toFibre Z') (ample : D.Ample) : (A.frames ample).Other V.K :=
  letI X := A'.frames ample; ⟨X.Y, X.cut, X.rep, X.adic, X.sites, X.countable, A'.nonempty.inr, X.lies⟩

theorem exists_joined [HasRationals K] (has : Y.HasScheme Z q) {R : Rationals (ultra Y v).toFibre} (sees : R.Sees ((ultra Y v).side fun _ => Z)) (plain : A.IsPlain)
    {ample : D.Ample} (zero : Y.gauss.height D = 0) {p : (A.frames ample).Path U j} (mixed : A.IsMixed p) (const : ∀ W : Ω.Sub Unit, j' W = V.diag one_pos (j W))
    (c : W.Countable) (d : Disjoint U W) : ∃ (S' U' : Set Site) (A' : Acting S' q (ultra Y v).toFibre ((ultra Y v).side fun _ => Z)), Countable A'.scheme.B ∧
      (∀ s, A'.action.φ s ∈ R.germs) ∧ Disjoint U' W ∧ Nonempty (p.Joined (A.other A' ample) (V.diag one_pos) j' U') := by
  have := (Const.constant Y v).hasRationals
  have := plain.countable
  have same := sites_limit (ultra Y v)
  have sub : Y.sites ⊆ U ∧ Sᶜ ⊆ U := Set.union_subset_iff.1 p.subset
  have off : Disjoint U (W ∪ p.sites) := d.union_right p.isPath.disjoint
  obtain ⟨T, t, own, rest, inside⟩ : ∃ T : Set Site, T.Countable ∧ Y.sites ⊆ T ∧ W ∪ p.sites ⊆ T ∧ T ⊆ S := ⟨_, Y.countable.union (c.union (Cycle.countable_sitesOf _)),
    le_sup_left, le_sup_right, Set.union_subset A.action.le (Set.disjoint_compl_left_iff_subset.1 (off.mono_left sub.2))⟩
  have le := same.trans_subset own
  obtain ⟨U₁, u₁, ne, d₁, C, count, rat⟩ := sees.exists_cutting t (hasScheme _ has) le
  let A' := C.acting (hasScheme _ has) u₁ ne (d₁.mono_left le)
  obtain ⟨H, scalar, lim⟩ := exists_action (ultra Y v) A.gauge plain.scalar
  obtain ⟨E, _, power, ⟨old⟩, ⟨new⟩⟩ := Gauge.exists_wider ⟨A.gauge.toBase, H⟩ A'.gauge A.countable A'.countable t le (Set.subset_inter inside d₁.subset_compl_right) D
  obtain ⟨U₂, u₂, sub₂, big⟩ := E.exists_plain power D
  obtain ⟨-, -, -, -, -, δ, pos, small⟩ := Gauge.exists_plain ⟨A.gauge.toBase, H⟩ scalar D
  have z (a) : Y.gauss.height (D + .hodge n a) = 0 := by simp [zero, Divisor.hodge, height_standard]
  have act {a b s} (m : s ∈ A.gauge.A.hom a b) := act_ultra (lim s) (by rw [map_sub, z, z, sub_self]) (Y.sec_anti A.action.le (A.gauge.mem_hom D m))
  have far : Disjoint (U ∪ (U₁ ∪ U₂)) (W ∪ p.sites) := off.union_left ((d₁.symm.mono_right rest).union_left
    (.mono_left sub₂ ((off.mono_left (same.trans_subset sub.1)).union_left (disjoint_compl_left.mono_right rest))))
  obtain ⟨B, reads, lies, rel⟩ := mixed.reads
  refine ⟨_, U ∪ (U₁ ∪ U₂), A', count, rat, far.mono_right le_sup_left, V.isScalingEmbedding₂ one_pos, const, p.countable.union (u₁.union u₂),
    ⟨le_sup_left, Set.union_subset_union (same.trans_subset sub.1) ((compl_compl U₁).trans_le le_sup_left)⟩, fun a => ?_, far.mono_right le_sup_right, E.A, E.parts, E.rep D, ⟨big.mono (le_sup_of_le_right le_sup_right),
    fun m => (Field.act_onMap_le (V.isScalingEmbedding₂ one_pos)).2 ((A.frames ample).adic.integral m), fun m => ?_, δ, pos, fun a => ?_⟩,
    (A'.gauge.exists_plain C.scalar D).elim fun _ h => h.2.2.mono h.2.1, { old with act_eq m := (old.act_eq m).trans (act m).symm }, new, ⟨fun {a b s x} m k => ?_, fun {a x} k => ?_⟩, mixed.ranks _⟩
  · exact rel ▸ On.mono (reads.on_sections p.stop.countable lies) (Set.union_subset_union_left _ (le_sup_of_le_left same.ge))
  · dsimp only; rw [← Hom.map_graph]; exact SitedFieldEmbedding.on _ (On.inl (On.mono ((A.frames ample).lies m) p.subset))
  · exact (act (Lifting.Forms.mem_hom A.gauge.parts.ϖ_mem)).trans ((small a).trans (congrArg _ (act (A.gauge.A.degrees.one_mem a)).symm))
  · obtain ⟨f, -, o, h⟩ := E.exists_form m
    rw [rel] at k ⊢
    exact image_sections reads t own (fun y => On.mono (lies y) (le_trans (le_sup_of_le_right le_sup_left) rest)) (z a) (z b) (h D).1 o
      (Lin.Map.mem_image.2 ⟨x, k, congr($((h D).2.2.symm) x)⟩)
  · exact (E.frames D).stable.one ((frame_ultra _).ge ((V.diag one_pos).mono (((p.le a).trans inf_le_left).trans (A.frame_eq ample a).le) k))

end

end SteinbergForms.Sections.Acting

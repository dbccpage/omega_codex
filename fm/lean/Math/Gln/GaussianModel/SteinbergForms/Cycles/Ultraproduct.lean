import Gln.GaussianModel.SteinbergForms.Cycles.EulerCharacteristics
import Gln.GaussianModel.SteinbergForms.Cycles.RelationLimits.ApproximateRelation

noncomputable section
namespace SteinbergForms.Sheaf
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology MeasureTheory SteinbergForms.Cycle
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P I ι κ : Type} [MulAction G P] [Fintype ι] [Fintype κ] {S : Variety Ω G P} {F : S.Ground}
  {E : I → Lin} [∀ i, Tensor (E i)] [∀ i, Complete (E i)] {Z : I → Type} [∀ i, MulAction G (Z i)] {𝒰 : Ultrafilter I} {V : ∀ i, Variety (E i) G (Z i)}
  {V' : Variety (FieldUltraproduct 𝒰 E) G (∀ i, Z i)} {K : ∀ i, (V i).Ground} {K' : V'.Ground} {B : ∀ i, Sheaf (E i) G (Z i) ι} {B' : Sheaf (FieldUltraproduct 𝒰 E) G (∀ i, Z i) ι}
  {U R : Set Site} {v ε : ℝ} {cells : Finset (Cell G)}
set_option linter.unusedSectionVars false

theorem _root_.SteinbergForms.Cycle.rk_image_sub (f g : Ω.Map Unit Unit) (X) : rk ((f - g).image X) = exc (f.graph ⊓ X.comap .fst) g.graph := by
  have e : f.graph ⊓ X.comap .fst = (Lin.Map.pair 1 f).image X := by
    ext x; obtain ⟨x, y, rfl⟩ := exists_elim x; simp [Lin.Map.mem_graph, and_comm, Sum.elim_eq_iff]
  rw [e, Cycle.excess_image_eq_rank_sub, Lin.Map.rk_image, excess_eq_rank_sub_rank_inf₂]; congr 3; ext; simpa [Lin.Map.mem_graph, sub_eq_zero] using eq_comm

theorem _root_.SteinbergForms.Cycle.Lim.comap {n n' : Type} [Finite n] [Finite n'] {X : ∀ i, (E i).Sub n} {X' : (FieldUltraproduct 𝒰 E).Sub n} (h : Lim X X') (f : Mat n' n) :
    Lim (fun i => (X i).comap f) (X'.comap f) := have := h.1; ⟨inferInstance, by simp [h.2]⟩

theorem Splitting.exists_on {Y : Sheaf Ω G P ι} (s : Y.Splitting F v ε cells) (o : Y.LiesOn U) (u : U.Countable) (r : R.Infinite)
    (d : Disjoint (U ∪ (s.M.sites ∪ s.M'.sites)) R) : ∃ t : Y.Splitting F v ε cells, t.M = s.M ∧ t.M' = s.M' ∧ rk t.C' = rk s.C' ∧
      On (R ∪ s.M'.sites) t.C ∧ On (R ∪ s.M.sites) t.C' ∧ On (R ∪ (s.M.sites ∪ s.M'.sites)) t.φ.graph ∧ On (R ∪ (U ∪ (s.M.sites ∪ s.M'.sites))) t.p.graph := by
  let X := U ∩ s.sitesᶜ ∪ (s.M.sites ∪ s.M'.sites)
  obtain ⟨A, a, j, h⟩ := exists_on_union X ((s.C.prod s.C').prod (s.φ.graph.prod s.p.graph))
  obtain ⟨g, fix, into⟩ : ∃ g : Equiv.Perm Site, (∀ x ∈ X, g x = x) ∧ ∀ x ∈ A, g x ∈ R := by
    obtain ⟨n, i⟩ := Set.countable_iff_exists_injOn.1 a
    obtain ⟨g, e⟩ := Site.exists_extend a ((Subtype.val_injective.comp r.natEmbedding.injective).comp_injOn i)
    have m (x) (k : x ∈ A) : g x ∈ R := e x k ▸ Subtype.prop _
    obtain ⟨k, f, e⟩ := Site.exists_glue₂ (S := X) ((u.mono Set.inter_subset_left).union (s.M.countable.union s.M'.countable)) a 1 g j
      (d.mono (by simpa [X] using Set.union_subset_union_left (s.M.sites ∪ s.M'.sites) (Set.inter_subset_left (s := U) (t := s.sitesᶜ))) (Set.image_subset_iff.2 m))
    exact ⟨k, f, fun x h => e x h ▸ m x h⟩
  have key {n} [Finite n] {Q : Ω.Sub n} {N T} (h : On (X ∪ A) Q) (k : On N Q) (l : X ∩ N ⊆ T) : On (R ∪ T) (perm g Q) :=
    On.mono (On.image (On.inter h k) g) (Set.image_subset_iff.2 fun x m => m.1.symm.imp (into x) fun a => by rw [fix x a]; exact l ⟨a, m.2⟩)
  have split {n n'} [Finite n] [Finite n'] {Q : Ω.Sub n} {Q' : Ω.Sub n'} (h : On (X ∪ A) (Q.prod Q')) : On (X ∪ A) Q ∧ On (X ∪ A) Q' :=
    ⟨by simpa using Class.map _ (f := .fst) h, by simpa using Class.map _ (f := .snd) h⟩
  have same {M : Tuple Ω G P ι} (l : M.sites ⊆ X) : M.move g = M := Tuple.ext (funext fun i => Frame.move_eq_self _ fun x m => fix x (l (M.subset_sites i m)))
  suffices ∀ Y', Y.move g = Y' → ∃ t : Y'.Splitting F v ε cells, t.M = s.M ∧ t.M' = s.M' ∧ rk t.C' = rk s.C' ∧ On (R ∪ s.M'.sites) t.C ∧
      On (R ∪ s.M.sites) t.C' ∧ On (R ∪ (s.M.sites ∪ s.M'.sites)) t.φ.graph ∧ On (R ∪ (U ∪ (s.M.sites ∪ s.M'.sites))) t.p.graph from
    this Y ((o.inter s.apart).move_eq fun x m => fix x (.inl m))
  rintro _ rfl
  refine ⟨s.move g, same fun _ m => .inr (.inl m), same fun _ m => .inr (.inr m), by simp, key (split (split h).1).1 s.lies.2.1 (by grind),
    key (split (split h).1).2 s.lies.2.2.1 (by grind), ?_⟩
  simp only [move_φ, move_p, ← Hom.map_graph]
  exact ⟨key (split (split h).2).1 s.lies.2.2.2 (by grind), key (split (split h).2).2 (split (split h).2).2 (by grind)⟩

namespace IsLim
variable (h : IsLim B B') (k : Variety.Ground.IsLim K K') (m : ∀ a, B'.frame a ∈ K'.frames) (b : ∀ i, (B i).IsBundle (K i) v)

include h b in
theorem term : Term.IsLim K (fun i => (B i).term) B'.term :=
  have t : Tuple.IsLim K (fun i => (B i).toTuple) B'.toTuple := ⟨fun i => (b i).within.mem, h.frame⟩
  ⟨⟨t, h.cell⟩, .top, t.space.inf ⟨h.hasLim, h.rel.symm⟩⟩

include h in
theorem exists_liesOn : ∃ U, U.Countable ∧ B'.LiesOn U ∧ ∀ i, (B i).LiesOn U := by
  obtain ⟨U, u, o⟩ := B'.exists_liesOn
  have := h.hasLim
  obtain ⟨A, a, r⟩ := HasLim.exists_on fun i => (B i).rel
  exact ⟨U ∪ A, u.union a, o.mono Set.subset_union_left, fun i => ⟨fun a => ((h.frame a).sites i).trans ((o.frame a).trans Set.subset_union_left), On.inr (r i)⟩⟩

variable [∀ i, IsRich (E i)] [∀ i, (V i).Smooth]
include h k m b

set_option maxHeartbeats 600000 in
theorem isBundle : ∃ v', B'.IsBundle K' v' := by
  obtain ⟨w₀, split⟩ := exists_splitting G ι v
  obtain ⟨w, pos, lv, lw⟩ : ∃ w, 0 < w ∧ v ≤ w ∧ w₀ ≤ w := ⟨max 1 (max v w₀), by simp⟩
  obtain ⟨v', split⟩ := split (w + w); obtain ⟨U, u, o', o⟩ := h.exists_liesOn
  obtain ⟨i₀⟩ := nonempty_of_neBot (𝒰 : Filter I)
  have t := h.term b
  have within {T T' v} (h : Tuple.IsLim K (ι := ι) T T') (m : ∀ a, T'.frame a ∈ K'.frames) (w : (T i₀).Within (K i₀) v) : T'.Within K' v :=
    ⟨m, fun a => h.width i₀ a ▸ w.width a⟩
  have fit {T T'} (l : Tuple.IsLim K T T') (m : ∀ a, T'.frame a ∈ K'.frames) {a} (f : (V i₀).Fits ((T i₀).frame a) ((B i₀).cell a)) : V'.Fits (T'.frame a) (B'.cell a) :=
    ⟨K'.subset (m a), k.nhd_eq i₀ ▸ h.cell i₀ ▸ f.small, k.bound_eq i₀ ▸ h.cell i₀ ▸ l.width i₀ a ▸ f.wide⟩
  have fits (a) := fit t.stop.tuple m ((b i₀).fits a)
  refine ⟨max v v', (within t.stop.tuple m (b i₀).within).mono le_rfl (le_max_left ..), fits, Lim.const k ⟨h.hasLim, h.rel.symm⟩ fun i => (b i).const,
    fun ε e cells => Nonempty.map (Splitting.mono · (.refl K') (le_max_right ..)) ?_, fun a => by
      simpa only [k.bound_eq, h.cell, (h.frame a).width, Pi.one_apply, one_mul] using (b i₀).spare a⟩
  obtain ⟨N, n⟩ := K'.exists_isFresh u (w := fun (_ : ι) _ => w) fun _ _ => pos
  obtain ⟨N', n'⟩ := K'.exists_isFresh (u.union N.countable) (w := fun (_ : ι) _ => w + w) fun _ _ => add_pos pos pos
  obtain ⟨M, l⟩ := k.exists_tuple n.mem; obtain ⟨M', l'⟩ := k.exists_tuple n'.mem
  have all := u.union (N.countable.union N'.countable)
  obtain ⟨R, r, inf, d⟩ : ∃ R : Set Site, R.Countable ∧ R.Infinite ∧ Disjoint (U ∪ (N.sites ∪ N'.sites)) R := have ⟨f, i, d⟩ := Site.exists_new ℕ all
    ⟨_, Set.countable_range f, Set.infinite_range_of_injective i, Set.disjoint_right.2 (Set.forall_mem_range.2 d)⟩
  have d₁ := n.off; obtain ⟨d₂, d₃⟩ := Set.disjoint_union_left.1 n'.off
  have (i : I) : ∃ s : (B i).Splitting (K i) v' ε cells, s.M = M i ∧ s.M' = M' i ∧ min (M i).unit (M' i).unit ≤ v' * (rk s.C' * (M' i).unit) ∧ On (R ∪ N'.sites) s.C ∧
      On (R ∪ N.sites) s.C' ∧ On (R ∪ (N.sites ∪ N'.sites)) s.φ.graph ∧ On (R ∪ (U ∪ (N.sites ∪ N'.sites))) s.p.graph := by
    have x := l.sites i; have y := l'.sites i
    obtain ⟨s, e, e', low⟩ := split (b i) (M i) (M' i) (d₃.mono x y) ((o i).mono ((d₁.mono_right x).union_right (d₂.mono_right y)).subset_compl_right)
      (fun a => ⟨l.mem i a, l'.mem i a, by simp [l.width, l'.width, n.width, n'.width, lw]⟩) ε e cells
    rw [← e] at x; rw [← e'] at y
    obtain ⟨t, f, f', q, a₁, a₂, a₃, a₄⟩ := s.exists_on (o i) u inf (d.mono_left (by gcongr))
    exact ⟨t, f.trans e, f'.trans e', q ▸ low, On.mono a₁ (by gcongr), On.mono a₂ (by gcongr), On.mono a₃ (by gcongr), On.mono a₄ (by gcongr)⟩
  clear split
  choose s x y low a₁ a₂ a₃ a₄ using this
  obtain rfl := funext x; obtain rfl := funext y
  obtain ⟨C, c⟩ : ∃ C, Lim _ C := ⟨_, Lim.of_on (𝒰 := 𝒰) (r.union N'.countable) a₁⟩
  obtain ⟨C', c'⟩ : ∃ C, Lim _ C := ⟨_, Lim.of_on (𝒰 := 𝒰) (r.union N.countable) a₂⟩
  obtain ⟨φ, f⟩ := Lim.exists_map (𝒰 := 𝒰) (r.union (N.countable.union N'.countable)) a₃
  obtain ⟨p, q⟩ := Lim.exists_map (𝒰 := 𝒰) (r.union all) a₄
  have f₁ (a) := fit l n.mem ((s i₀).fits a).1; have f₂ (a) := fit l' n'.mem ((s i₀).fits a).2
  have z := t.null k l (π := id) ⟨d₁.mono_left o'.sites, fits, f₁⟩ 1; have z' := t.null k l' (π := id) ⟨d₂.mono_left o'.sites, fits, f₂⟩ 1
  have unit := (c.exc .bot).mul l.unit; have unit' := (c'.exc .bot).mul l'.unit
  simp only [term_null, excess_bot₂] at z z' unit unit'
  have ker {T T'} (l : Tuple.IsLim (𝒰 := 𝒰) K T T') (a : ι) (x ψ) : Lim (fun i => ((T i).frame a).K (x i) ψ) ((T'.frame a).K x ψ) :=
    ⟨(l.frame a).hasLim_K x _, by simp [(l.frame a).K]⟩
  have back {T T'} (l : Tuple.IsLim K T T') {a : ι} {ψ} (f : V'.Fits (T'.frame a) ψ) (i) : (V i).Fits ((T i).frame a) ψ :=
    ⟨(K i).subset (l.mem i a), k.nhd_eq i ▸ f.small, k.bound_eq i ▸ l.width i a ▸ f.wide⟩
  have src := c.inf l.space
  refine ⟨N, N', C, C', φ, p, R ∪ (N.sites ∪ N'.sites), o'.mono ((d.mono_left Set.subset_union_left).union_right (d₁.union_right d₂)).subset_compl_right,
    ⟨Set.subset_union_right, On.mono (c.on a₁) (by clear * - d d₃; sites), On.mono (c'.on a₂) (by clear * - d d₃; sites), f.on a₃⟩,
    ⟨within l n.mem (s i₀).within.1, within l' n'.mem (s i₀).within.2⟩, fun a => ⟨f₁ a, f₂ a⟩,
    ⟨c.const k fun i => (s i).const.1, c'.const k fun i => (s i).const.2.1, f.const k fun i => (s i).const.2.2.1, q.const k fun i => (s i).const.2.2.2⟩,
    (rk_nonneg _).lt_of_ne' fun e => (lt_min N.unit_pos N'.unit_pos).not_ge ?_, le_of_tendsto_of_tendsto' unit (unit'.const_mul v') fun i => (s i).rk_le,
    (f.image src).congr (c'.inf l'.space) (.of_forall fun i => (s i).onto), (q.image (src.inf t.stop.tuple.space)).le (c'.inf z') fun i => (s i).into, ?_,
    fun a x ψ m g g' => le_of_tendsto_of_tendsto' ((f.image (src.inf (ker l a x ψ))).exc (ker l' a x ψ)) (unit'.const_mul ε)
      fun i => (s i).local_φ a _ ψ m (back l g i) (back l' g' i),
    fun a x ψ m g g' => le_of_tendsto_of_tendsto' ((q.image ((src.inf t.stop.tuple.space).inf (ker l a x ψ))).exc (ker l' a x ψ))
      ((t.stop.tuple.unit.mul unit').const_mul ε) fun i => (s i).local_p a _ ψ m (back l g i) (back l' g' i)⟩
  · simpa only [e, zero_mul, mul_zero] using le_of_tendsto_of_tendsto' (l.unit.min l'.unit) (unit'.const_mul v') low
  · rw [rk_image_sub]
    exact le_of_tendsto_of_tendsto' ((f.inf ((c.inf z).comap .fst)).exc q) ((t.stop.tuple.unit.mul unit').const_mul ε) fun i => (rk_image_sub ..).ge.trans (s i).fixes

variable [V'.Smooth]

theorem exists_sum (κ : Type) [Fintype κ] : ∃ (N : ℕ) (a : Fin N → ℝ) (M : Fin N → ∀ i, Tuple (E i) G (Z i) κ) (M' : Fin N → _), (∀ j, Tuple.IsLim K (M j) (M' j)) ∧
    ∀ π, (∀ j, B'.term.Joins V' (M' j) π) ∧ (∀ g, B'.euler V' π g = ∑ j, a j / B'.unit * B'.term.number (M' j) π g) ∧
      ∀ i g, (B i).euler (V i) π g = ∑ j, a j / (B i).unit * (B i).term.number (M j i) π g := by
  obtain ⟨v', b'⟩ := h.isBundle k m b; obtain ⟨w, reach⟩ := exists_reach G ι κ (max v v'); obtain ⟨U, u, o', o⟩ := h.exists_liesOn
  obtain ⟨t, pos, l, l'⟩ : ∃ t, 0 < t ∧ w ≤ t ∧ v' ≤ t := ⟨max 1 (max w v'), by simp⟩
  obtain ⟨N, a, sum⟩ := exists_weights (κ × Fin 2) G.m t
  choose M' f using fun j : Fin N => K'.exists_isFresh u (w := fun (_ : κ) _ => t + j.1) fun _ _ => by positivity
  choose M lim using fun j => k.exists_tuple (f j).mem
  have key {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {P : Type} [MulAction G P] {S : Variety Ω G P} [S.Smooth] {F : S.Ground} {Y : Sheaf Ω G P ι}
      {M : Fin N → Tuple Ω G P κ} (b : Y.IsBundle F (max v v')) (o : Y.LiesOn U) (f : ∀ j, (M j).IsFresh F U fun _ _ => t + j.1) (π g) :
      Y.euler S π g = ∑ j, a j / Y.unit * Y.term.number (M j) π g := by
    rw [euler, ← sum _ (reach b π g).2]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [term_number, (reach b π g).1 _ (fun _ => F.subset ((f j).mem _)) (fun _ _ => (f j).width _ ▸ le_add_of_le_of_nonneg l (by positivity))
      (o.mono (f j).off.subset_compl_right), ← mul_assoc, div_mul_cancel₀ _ Y.unit_pos.ne']; simp [(f j).width]
  exact ⟨N, a, M, M', lim, fun π => ⟨fun j => b'.joins (f j).mem (fun _ _ => (f j).width _ ▸ le_add_of_le_of_nonneg l' (by positivity))
    (o'.mono (f j).off.subset_compl_right) π, key (b'.mono (.refl _) (by simp)) o' f π, fun i => key ((b i).mono (.refl _) (by simp)) (o i) (fun j => (lim j).isFresh (f j) i) π⟩⟩

theorem tendsto_euler (π : ι → κ) {g g'} (t : Tendsto g 𝒰 (𝓝 g')) : Tendsto (fun i => (B i).euler (V i) π (g i)) 𝒰 (𝓝 (B'.euler V' π g')) := by
  obtain ⟨N, a, M, M', l, e⟩ := h.exists_sum k m b κ
  simp only [(e π).2.1, (e π).2.2]
  exact tendsto_finsetSum _ fun j _ => (tendsto_const_nhds.div (h.term b).stop.tuple.unit B'.unit_pos.ne').mul ((h.term b).number_of_tendsto k (l j) ((e π).1 j) t)

theorem tendsto_pair (σ : κ ⊕ κ ≃ ι) {e : κ → G → ℝ} (n : ∀ k, Integrable (e k)) : Tendsto (fun i => (B i).pair (V i) σ e) 𝒰 (𝓝 (B'.pair V' σ e)) := by
  obtain ⟨v', b'⟩ := h.isBundle k m b; obtain ⟨C, le⟩ := exists_abs_euler_le G ι κ (max v v')
  have c := continuous_shifts (G := G) σ
  exact Cycle.tendsto_integral (Integrable.fintype_prod n) ((b'.continuous_euler _).comp c) (fun _ => le (b'.mono (.refl _) (by simp)) ..)
    (.of_forall fun i => ⟨((b i).continuous_euler _).comp c, fun _ => h.cell i ▸ le ((b i).mono (.refl _) (by simp)) ..⟩)
    fun _ _ t => h.tendsto_euler k m b _ ((c.tendsto _).comp t)

end IsLim
end SteinbergForms.Sheaf

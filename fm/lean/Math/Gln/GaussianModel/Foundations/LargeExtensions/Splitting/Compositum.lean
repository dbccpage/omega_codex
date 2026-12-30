import Gln.GaussianModel.Foundations.LargeExtensions.Splitting.DirectImageSteps
import Gln.GaussianModel.Foundations.LargeExtensions.Splitting.SummandSlopes

noncomputable section
namespace GaussianFoundations
open Lin.Sub Galois Roots Topology Splitting
open Filter hiding map comap
variable {L Ω : Lin} {ι κ G : Type} [Finite ι] [Finite κ]

section
variable [Sited L] [Degrees L] [Sited Ω] [Degrees Ω]

def Splitting.KeepsSlopes (φ : Ext L Ω) : Prop :=
  ∀ ⦃ι : Type⦄ [Finite ι] (t : Tilt (L.Sub ι)) (D w), (t.map (φ ·)).h0 (fun i => φ.div (D i)) w = t.h0 D w

theorem Splitting.bound_iff {D : ι → L.Div} {w m R' R} {a : NNReal} :
    Limit.Bound D w a R' R m ↔ (Tilt.cons a R' (.cons a R .nil)).h0 D (w - a) ≤ m + a * rk R' := by
  have e X : (Tilt.cons a R' (.cons a R .nil)).deg D X = deg D X + a * (rk X + rk R' - exc X R - exc R' X) := by
    simp [Tilt.deg, excess_eq_rank_sub_rank_inf₂, inf_comm R']; ring
  exact ⟨fun h => Tilt.h0_le _ _ fun X x => by linarith [h X x, e X], fun h X x => by linarith [(Tilt.le_h0 _ D x _).trans h, e X]⟩

theorem Splitting.KeepsSlopes.keeps {φ : Ext L Ω} (h : KeepsSlopes φ) : φ.Keeps := fun ι _ D w a m R' R p k => by
  lift a to NNReal using p
  rw [bound_iff] at k ⊢; rw [φ.rk_eq]; exact (h _ D _).trans_le k

end

namespace Splitting.Leg
variable [World L] [Tensor Ω] [Complete Ω] [Degrees Ω] [Group G] [TopologicalSpace G] [MeasurableSpace G] [IsTopologicalGroup G] [BorelSpace G]
  [CompactSpace G] {σ : Setting L Ω G}

structure Gives (a : Leg σ) (φ : Ext L Ω) : Prop where
  bdl {ι : Type} [Finite ι] {Y : Ω.Sub ι} : On a.Tᶜ Y → (Bdl (a.av Y) ↔ Bdl Y)
  deg_eq {ι : Type} [Finite ι] {Y : Ω.Sub ι} (D) : On a.Tᶜ Y → Bdl Y → deg D (a.av Y) = deg (fun i => φ.div (D i)) Y

namespace Gives
variable [Invariant Ω] [SecondCountableTopology G] {a b : Leg σ} {φ : Ext L Ω} {t : Tilt (Ω.Sub ι)} {t' : Tilt (Ω.Sub κ)} {S : Set Site}

section
variable (h : a.Gives φ) (o : t.All (On a.Tᶜ).Mem) (D : ι → L.Div)
include h o

theorem step_eq (s) : (t.map (a.av ·)).step D s = a.av (t.step (fun i => φ.div (D i)) s) := by
  have k {Y} (y : On a.Tᶜ Y) (b : Bdl Y) : (t.map (a.av ·)).deg D (a.av Y) - s * rk (a.av Y) = t.deg (fun i => φ.div (D i)) Y - s * rk Y := by
    rw [Tilt.deg, Tilt.deg, h.deg_eq D y b, a.av.rk_eq y, t.sum_map, (o.imp fun Z z => ?_).sum_eq]
    rw [← a.av.map_inf y z, a.av.rk_eq ((On _).inf y z)]
  obtain ⟨Y, y, e⟩ := a.exists_directImage_eq_step o D s
  have b := (h.bdl y).1 (e ▸ Tilt.bundle_tilt_step ..)
  have x := o.on_step (fun i => φ.div (D i)) s; have c := t.bundle_tilt_step (fun i => φ.div (D i)) s
  exact le_antisymm (e.ge.trans (a.av.mono y x (t.le_step _ b (by rw [← k y b, ← k x c, e]; exact Tilt.deg_le_step _ D ((h.bdl x).2 c) s))))
    (Tilt.le_step _ D ((h.bdl x).2 c) (by rw [← e, k y b, k x c]; exact t.deg_le_step _ b s))

theorem law_eq : t.law (fun i => φ.div (D i)) = (t.map (a.av ·)).law D :=
  MeasureTheory.Measure.ext_of_Ici _ _ fun s => (MeasureTheory.measureReal_eq_measureReal_iff (by simp) (by simp)).1 <| by
    rw [Tilt.law_Ici, Tilt.law_Ici, h.step_eq o, a.av.rk_eq (o.on_step _ s)]

end

theorem adds (c4 : C4 L) (h : a.Gives φ) (k : b.Gives φ) (l : a.T ⊆ S) (l' : b.T ⊆ Sᶜ) (o : t.All fun Z => On S Z ∧ On a.Tᶜ Z)
    (o' : t'.All fun Z => On Sᶜ Z ∧ On b.Tᶜ Z) (D : ι → L.Div) (E : κ → L.Div) : t.Adds t' (fun i => φ.div (D i)) fun i => φ.div (E i) := by
  have d : Disjoint a.T b.T := disjoint_compl_right.mono l l'
  have x := o.imp fun Z z => And.intro z.2 (On.mono z.1 (Set.subset_compl_comm.1 l'))
  have y := o'.imp fun Z z => And.intro (On.mono z.1 (Set.compl_subset_compl.2 l)) z.2
  have p : (t.map (a.av ·)).All (On S).Mem := t.all_map.2 (o.imp fun _ z => a.on_directImage z.2 l z.1)
  have q : (t'.map (b.av ·)).All (On Sᶜ).Mem := t'.all_map.2 (o'.imp fun _ z => b.on_directImage z.2 l' z.1)
  have u : (t.map (a.av ·)).All (a.Over b) := t.all_map.2 (x.imp fun _ z => a.over_directImage b d z.1 z.2)
  have v : (t'.map (b.av ·)).All (b.Over a) := t'.all_map.2 (y.imp fun _ z => b.over_directImage a d.symm z.2 z.1)
  have z : (t.tens t').All fun Z => On a.Tᶜ Z ∧ On b.Tᶜ Z := by
    simpa [Tilt.tens] using ⟨x.imp fun _ z => z.imp (On _).left (On _).left, y.imp fun _ z => z.imp (On _).right (On _).right⟩
  have w : ((t.tens t').map (a.av ·)).All (a.Over b) := (Tilt.all_map _).2 (z.imp fun _ z => a.over_directImage b d z.1 z.2)
  refine adds_of_law whole whole whole (show (t.tens t').law _ = (t.law _).conv (t'.law _) from ?_)
  rw [show (fun p : ι × κ => φ.div (D p.1) + φ.div (E p.2)) = fun p => φ.div (D p.1 + E p.2) by simp,
    h.law_eq (x.imp fun _ => And.left), k.law_eq (y.imp fun _ => And.right), h.law_eq (z.imp fun _ => And.left)]
  refine Eq.trans ?_ (c4.free.adds D E p q).law_eq
  let τ := (t.map fun Z => (a.av (Z.left κ), (a.av Z).left κ)).append (t'.map fun Z => (a.av (Z.right ι), (b.av Z).right ι))
  have f : τ.map Prod.fst = (t.tens t').map (a.av ·) := by simp only [τ, Tilt.tens, Tilt.map_append, Tilt.map_map]
  have g : τ.map Prod.snd = (t.map (a.av ·)).tens (t'.map (b.av ·)) := by simp only [τ, Tilt.tens, Tilt.map_append, Tilt.map_map]
  change _ = Tilt.law _ _
  rw [← f, ← g]
  refine Tilt.law_eq_of_summands fun ε e => ?_
  obtain ⟨W, ⟨m, pos⟩, near⟩ := (a.frequently_pos.and_eventually
    (t'.all fun Z => eventually_smallSets_forall.2 (eventually_near σ.ρ e (Z.right ι))).eventually).exists
  obtain ⟨c, s⟩ := a.exists_summand b d m
  have left {X : L.Sub ι} (x : a.Over b X) : c.Splits (X.left κ) := s.splits_over ⟨by simpa using a.u.Inv.left x.1, (On _).left x.2⟩
  have right {Y : L.Sub κ} (y : b.Over a Y) : c.Splits (Y.right ι) := s.symm.splits_over ⟨by simpa using b.u.Inv.right y.1, (On _).right y.2⟩
  rw [f, g]
  refine ⟨c, s.rk_eq ▸ pos, ⟨w.imp fun _ => s.splits_over, fun r => s.rk_part (a.over_step b w _ r)⟩,
    ⟨(Tilt.all_append _).2 ⟨(Tilt.all_map _).2 (u.imp fun _ => left), (Tilt.all_map _).2 (v.imp fun _ => right)⟩, c4.rk_part_step D E p q fun r r' => ?_⟩,
    (Tilt.all_append _).2 ⟨t.all_map.2 (x.imp fun Z z => ?_), t'.all_map.2 ((y.and near).imp fun Z z => ?_)⟩⟩
  · have x := a.over_step b u D r; have i := σ.j.on (p.on_step D r)
    refine ⟨(left x).inf (right (b.over_step a v E r')), ?_⟩
    rw [rk_tens ⟨S, p.on_step D r, q.on_step E r'⟩, k.step_eq (y.imp fun _ => And.right), ← mul_assoc, ← s.rk_part x]
    have y := (o'.imp fun _ => And.right).on_step (fun i => φ.div (E i)) r'; have j := (o'.imp fun _ => And.left).on_step (fun i => φ.div (E i)) r'
    generalize (t.map (a.av ·)).step D r = X, t'.step _ r' = Y at x y i j
    have off := σ.j.on x.off
    rw [← b.directImage_base x.off, ← b.av.map_tens off y, s.rank_part_directImage ((On _).tens off y), s.rank_part_directImage off, b.av.rk_eq y,
      ← rk_tens ⟨S, (On _).inf i ((On _).pow (On.mono (a.on W) l)), j⟩, tens, tens, left_inf, pow_left, inf_right_comm]
  · simpa [a.av.map_left z.1] using mul_nonneg e.le (rk_nonneg c.E)
  · exact b.av.map_right (κ := ι) z.1.2 ▸ s.dist_part_directImage_le ((On _).right z.1.1) ((On _).right z.1.2) z.2

variable (h : ∀ g, (a.copy g).Gives φ)
include h

theorem c4 (c4 : C4 L) (s : Function.Surjective φ.div) : C4 Ω := FreeC4.c4 <| freeC4_iff.2 fun ι κ _ _ D E S t t' o o' => by
  obtain ⟨D, rfl⟩ := s.comp_left D; obtain ⟨E, rfl⟩ := s.comp_left E
  obtain ⟨R, c, x, y⟩ := Site.exists_large ((t.all eventually_on).eventually.and (t'.all eventually_on).eventually)
  obtain ⟨f, d⟩ := Site.exists_disjoint a.countable c
  obtain ⟨g, d'⟩ := Site.exists_disjoint a.countable (c.union (a.countable.image f))
  change Disjoint _ (a.copy f).T at d; change Disjoint (_ ∪ (a.copy f).T) (a.copy g).T at d'
  rw [Set.disjoint_left] at d d'
  exact (h f).adds (S := S ∩ R ∪ (a.copy f).T) c4 (h g) Set.subset_union_right (by grind)
    ((o.and x).imp fun Z z => ⟨On.inl (On.inter z.1 z.2), On.mono z.2 d⟩)
    ((o'.and y).imp fun Z z => ⟨On.mono (On.inter z.1 z.2) (by grind), On.mono z.2 (by grind)⟩) D E

theorem keepsSlopes (e : φ.toEmb = σ.j.toEmb) : KeepsSlopes φ := fun ι _ t D w => by
  obtain ⟨R, c, x⟩ := Site.exists_large (t.all eventually_on).eventually
  obtain ⟨g, d⟩ := Site.exists_disjoint a.countable c
  replace x := x.imp fun _ z => On.compl z d.symm
  have := (h g).law_eq (t := t.map (φ ·)) (t.all_map.2 (x.imp fun _ => φ.on_iff.2)) D
  rw [Tilt.map_map, (x.imp fun _ z => e ▸ (a.copy g).directImage_base z).map_eq (f := fun Z => (a.copy g).av (φ Z)), Tilt.map_id] at this
  rw [(Tilt.hasSlopes_iff.2 this).h0_eq, (Tilt.hasSlopes_iff.2 rfl).h0_eq]

end Gives
end Splitting.Leg
end GaussianFoundations

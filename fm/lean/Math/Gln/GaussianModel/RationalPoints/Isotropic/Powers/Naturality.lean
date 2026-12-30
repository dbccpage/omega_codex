import Gln.GaussianModel.RationalPoints.Isotropic.Powers.FlatSheafEvaluation
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Product.Power

noncomputable section
namespace GaussianFoundations.Points.Isotropic
open Lin.Sub Filter Topology Construction Construction.Flat Flat.Product Equiv Finset
variable {L L' : Lin} [World L] [World L'] {ι α β : Type} [Finite ι] [Fintype α] [Fintype β]

theorem Chart.map_pull {J K} (φ : PartialRankEmbedding K L) (τ : Chart L J) (h : τ.ChartInClasses K K) {X : J → L.Sub ι} (x : ∀ j, K (X j)) {f : τ.P → _} {B : τ.P → _}
    (e : ∀ p, φ.onMap (τ.f p) = f p) (e' : ∀ p, φ (τ.lo p) = B p) :
    φ (τ.pull X) = inter fun p => (along ι (f p)).preimage (φ (X (τ.piece p)) ⊔ pow ι (B p)) := by
  have y p := K.sup (x (τ.piece p)) (K.pow (h p).2.1)
  rw [pull, φ.map_inter fun p => (hasMap_along (h p).1).preimage (y p)]
  congr! 2 with p
  rw [φ.map_preimage (hasMap_along (h p).1) (y p), φ.map_sup (x _) (K.pow (h p).2.1), ← e, ← e']
  simp [along, h p, (h p).1.right, (h p).1.right.comp]

theorem Chart.map_pull_eq {J K} (φ : PartialRankEmbedding K L) (τ σ : Chart L J) (h : τ.ChartInClasses K K) {X Y : J → L.Sub ι} (x : ∀ j, K (X j)) (i : τ.P ≃ σ.P)
    (e : ∀ p, φ.onMap (τ.f p) = σ.f (i p)) (e' : ∀ p, φ (τ.lo p) = σ.lo (i p)) (y : ∀ p, φ (X (τ.piece p)) = Y (σ.piece (i p))) : φ (τ.pull X) = σ.pull Y := by
  rw [τ.map_pull φ h x e e']; ext; simp only [y, pull, Lin.Sub.mem_inter, i.surjective.forall]

theorem Chart.op_congr {J} {τ σ : α → Chart L J} (d d') (p : ∀ a, (τ a).P) (q : ∀ a, (σ a).P) (F : L.Map Unit Unit →+* L.Map Unit Unit) (h : ∀ a, F ((τ a).f (p a)) = (σ a).f (q a)) :
    F (op τ d p univ) = op σ d' q univ := by
  unfold op; erw [map_noncommProd]; simp only [h]

theorem Atlas.AtlasInClasses.move {I} {J : I → Type} {C K g} {r : I → ℝ} {A : Atlas L J} (m : A.AtlasInClasses C K) (φ : ∀ n, Move K g (r n)) (h : A.AtlasInClasses K K)
    (c : ∀ n (X : L.Sub (Unit ⊕ Unit)), C X → C ((φ n).toFun X)) : (A.move φ h).AtlasInClasses C K := fun n =>
  Chart.ChartInClasses.move (φ n) (h n) (m n) (S := g '' A.aux) (T := g '' A.sites) (a := by rw [A.aux_eq]) (s := by rw [A.sites_eq]) (c n)

open scoped Classical
variable [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.spectrum.Growth] {U I : Type} [AddCommGroup U] [Module ℝ U]
  [ShiftRightModule c.spectrum U] {W : Stages c U I} {𝒰 : Ultrafilter I} {g : α → Perm Site} (d : W.Copies g) {z : I → Z} {ζ : Z}

theorem mem_axes {n j G} : G ∈ (d.stages n j).vars.axes ↔ ∃ a, ∃ F ∈ (W n (j a)).vars.axes, F.copy (g a) = G :=
  (Finset.ext_iff.1 (Stages.separate _ d n j).axes G).trans <| mem_biUnion.trans <| exists_congr fun _ =>
    ⟨fun m => (copy_moved ..).exists_eq m.2, fun ⟨_, m, e⟩ => ⟨mem_univ _, e ▸ (copy_moved ..).mem m⟩⟩

namespace Lists
variable (l : α → Lists W 𝒰)

def join (g : α → Perm Site) (n) (j : α → (W n).J) (F : Axis c) : Z → ℝ :=
  ∑ a, if F ∈ (moved (W n (j a)).vars (g a)).axes then (l a).D n (j a) (F.copy (g a)⁻¹) else 0

include d in
theorem join_copy {n j a F} (m : F ∈ (W n (j a)).vars.axes) : join l g n j (F.copy (g a)) = (l a).D n (j a) F := by
  replace m := (copy_moved _ (g a)).mem m
  exact (Fintype.sum_eq_single a fun b e => ite_eq_right (disjoint_right.1 (axes_disjoint ((Stages.separate _ d n j).disjoint e)) m)).trans
    ((ite_eq_left m).trans (by simp))

@[reducible] def power : Lists d.stages 𝒰 where
  probe n a := (l a).probe n
  lim a := (l a).lim
  tendsto f := by
    classical
    simpa [← map_sum, univ_sum_single] using tendsto_finsetSum univ fun a _ => (l a).tendsto (f ∘ₗ .single ℝ (fun _ => U) a)
  D := join l g
  lifts n j := by
    constructor <;> intro G m <;> obtain ⟨a, F, k, rfl⟩ := (mem_axes d).1 m <;> rw [join_copy d l k] <;> have q := copy_moved (W n (j a)).vars (g a)
    · exact ((l a).lifts n _).divisor k
    · refine (((l a).lifts n _).classOf k).trans (Eq.symm ?_)
      simpa [Piece.pi, Piece.productShiftEquivariantMap, Piece.copy] using (Stages.separate _ d n j).sum_keep (fun a => ((W n (j a)).copy (g a)).probe ((l a).probe n)) (a := a) (q.mem k)
    · exact congr($((((Stages.separate _ d n j).le a) (q.mem k)).2.trans (q.w_eq k)) + _).trans_lt (((l a).lifts n _).lt k)

theorem ev_power {n j a} {X : L.Sub ι} (s : (W n (j a)).vars.SubsheafClass X) (o : On W.sites X) :
    (d.stages n j).vars.Mov (perm (g a) X) ∧ (power d l).ev n j (perm (g a) X) = perm (g a) ((l a).ev n (j a) X) := by
  have q := copy_moved (W n (j a)).vars (g a); have le := (Stages.separate _ d n j).le a; have f := ((power d l).lifts n j).fits
  have o : On ((d.stages n j).vars.sites \ (moved (W n (j a)).vars (g a)).sites)ᶜ (perm (g a) X) := On.mono (On.image o _) fun x m k => by
    obtain ⟨G, u₀, v⟩ := Set.mem_iUnion₂.1 k.1
    obtain ⟨b, F, u, rfl⟩ := (mem_axes d).1 u₀
    have := Vars.sites_subset _ ((copy_moved _ (g b)).mem u) v
    exact (d (i := a) (j := b) (by rintro rfl; exact k.2 this)).ne_of_mem m ((W.copy (g b)).subset n _ this) rfl
  replace s := Vars.moving_of_subsheaf s
  exact ⟨Vars.moving_extend le (q.moving_perm s) o, (f.ev_extend le (q.moving_perm s) o).trans (((f.mono le).ev_copy q s).trans
    (by rw [Vars.ev_congr (x := (power d l).D n j ∘ _) (v := (l a).D n (j a))]; exact fun F m => join_copy d l m))⟩

theorem pieces_power (n) : (power d l).pieces n = .pi fun a => ((l a).pieces n).move (.copy (copious_alg c) (g a)) ((l a).in_alg n) := by
  have x (j : α → (W n).J) a := ev_power d l (n := n) (j := j) (a := a) (W n (j a)).sh_lo (W.on_lo n (j a))
  have y (j : α → (W n).J) a := ev_power d l (n := n) (j := j) (a := a) (W n (j a)).sh_hi (W.on_hi n (j a))
  have e j := (((power d l).ev n j).map_finsetInf (s := univ) fun a _ => (y j a).1).trans (inf_congr rfl fun a _ => (y j a).2)
  have e' j := (((power d l).ev n j).map_finsetSup (s := univ) fun a _ => (x j a).1).trans (sup_congr rfl fun a _ => (x j a).2)
  rw [pieces, Pieces.pi, Pieces.mk.injEq]
  refine ⟨funext fun j => (PHom.map_inf _ (Class.finsetInf _ fun a _ => (y j a).1) (Class.finsetSup _ fun a _ => (x j a).1)).trans congr($(e j) ⊓ $(e' j)),
    funext e, rfl, funext fun j => .trans (congrArg₂ _ ?_ (Form.pi_apply ..))
      ((sum_sub_distrib (fun a => (W n (j a)).vars.ν ((l a).D n (j a))) _).symm.trans (sum_congr rfl fun _ _ => (one_mul _).symm))⟩
  refine (sum_congr (Stages.separate _ d n j).axes fun _ _ => rfl).trans <|
    (sum_biUnion fun a _ b _ e => axes_disjoint ((Stages.separate _ d n j).disjoint e)).trans <| sum_congr rfl fun a _ => ?_
  exact ((copy_moved ..).ν _).trans (sum_congr rfl fun F m => congrArg Rules.comass (join_copy d l m))

theorem ev_takes (l : β → Lists W 𝒰) {g' : β → Perm Site} (d' : W.Copies g') (i : α ↪ β) {h} (t : W.Takes h g fun a => g' (i a)) {n j} {X : L.Sub ι}
    (s : (d.stages n fun a => j (i a)).vars.Mov X) (o : On d.stages.sites X) : (d'.stages n j).vars.Mov (perm h X) ∧
      (power d' l).ev n j (perm h X) = perm h ((power d fun a => l (i a)).ev n (fun a => j (i a)) X) := by
  have d₁ : W.Copies fun a => g' (i a) := d'.comp_of_injective i.injective
  obtain ⟨e, q, -⟩ := ((t.copy d d₁).piece n fun a => j (i a)).vars
  have le : (d₁.stages n fun a => j (i a)).vars ≤ (d'.stages n j).vars := fun G m₀ => by
    obtain ⟨a, F, m, rfl⟩ := (mem_axes d₁).1 m₀
    replace m := (copy_moved _ (g' (i a))).mem m
    exact ((Stages.separate _ d' n j).le (i a) m).imp_right (·.trans ((Stages.separate _ d₁ n fun a => j (i a)).le a m).2.symm)
  have f := ((power d' l).lifts n j).fits
  have o : On ((d'.stages n j).vars.sites \ (d₁.stages n fun a => j (i a)).vars.sites)ᶜ (perm h X) := On.mono (On.image o _) fun x m k => by
    obtain ⟨a, m⟩ := Set.mem_iUnion.1 ((t.copy d d₁).sites.ge m)
    obtain ⟨G, u₀, v⟩ := Set.mem_iUnion₂.1 k.1
    obtain ⟨b, F, u, rfl⟩ := (mem_axes d').1 u₀
    exact (d' (i := i a) (j := b) (by rintro rfl; exact k.2 (Vars.sites_subset _ ((mem_axes d₁).2 ⟨a, F, u, rfl⟩) v))).ne_of_mem m
      ((W.copy (g' b)).subset n _ (Vars.sites_subset _ ((copy_moved _ (g' b)).mem u) v)) rfl
  refine ⟨Vars.moving_extend le (q.moving_perm s) o, (f.ev_extend le (q.moving_perm s) o).trans (((f.mono le).ev_copy q s).trans
    congr(perm h ($(Vars.ev_congr fun G m => ?_) X)))⟩
  obtain ⟨a, F, k, rfl⟩ := (mem_axes d).1 m
  refine (congrArg (join l g' n j) (a₁ := e (F.copy (g a))) (by_contra fun n => ?_)).trans ((join_copy d' l (j := j) (a := i a) k).trans (join_copy d (fun a => l (i a)) (j := fun a => j (i a)) (a := a) k).symm)
  obtain ⟨x, u⟩ := sites_nonempty F
  refine (Vars.disjoint _ (q.mem m) ((mem_axes d₁).2 ⟨a, F, k, rfl⟩) n).ne_of_mem ?_ ?_ (t a x (W.subset _ _ (Vars.sites_subset _ k u)))
  · simpa [(q.copy m).sites]
  · simpa

variable [FiniteDimensional ℝ U]

@[reducible] def tr (l : Lists W 𝒰) (p : ∀ n, l.probe n = l.lim) (t : Tendsto z 𝒰 (𝓝 ζ)) : Lists W 𝒰 where
  probe n := Probe.shift (z n) (l.probe n)
  lim := Probe.shift ζ l.lim
  tendsto f := by
    obtain ⟨u, -, e⟩ := Probe.exists_unit (E := U)
    have this (z : Z) : f (Probe.shift z l.lim) = inner ℝ (Form.coef f l.lim) (u.shift z) := by rw [Form.inner_coef, Probe.mul_shift, e]
    simp only [p, this]; exact (Continuous.tendsto (f := fun z => inner ℝ _ (u.shift z)) (by fun_prop) ζ).comp t
  D n j F := Z.shift (z n) (l.D n j F)
  lifts n j := by rw [ShiftEquivariantMap.map_shift]; exact (l.lifts n j).shift _

theorem pieces_tr (l : Lists W 𝒰) (p) (t : Tendsto z 𝒰 (𝓝 ζ)) (n) : (l.tr p t).pieces n = (l.pieces n).move (.tr c (z n)) (l.in_alg n) := by
  simp [pieces, Pieces.move, ev, (l.lifts n _).fits.ev_shift, Piece.sh_lo, Piece.sh_hi, Vars.ν_shift, mul_sub]

end Lists

namespace Eval

theorem in_alg (e : Eval W 𝒰) : e.atlas.AtlasInClasses c.Alg c.Alg := fun n => (e.mem n).mono (fun _ _ _ => c.alg_of_const) le_rfl

variable (m : α → Eval W 𝒰)

variable (g) in
def Spaced : Prop := Pairwise fun a b => Disjoint (g a '' ((m a).atlas.sites ∪ W.sites)) (g b '' ((m b).atlas.sites ∪ W.sites))

variable (g) in
abbrev charts (n a) := ((m a).atlas.move (fun _ => .copy (copious_alg c) (g a)) (m a).in_alg).chart n

variable {m} in
theorem Spaced.charts (s : Spaced g m) (n) : Pairwise fun a b => Disjoint (charts g m n a).sites (charts g m n b).sites :=
  s.mono fun _ _ => .mono (Set.image_mono le_sup_left) (Set.image_mono le_sup_left)

@[reducible] def power (s : Spaced g m) : Eval d.stages 𝒰 where
  toLists := .power d fun a => (m a).toLists
  atlas := .pi (fun a => (m a).atlas.move (fun _ => .copy (copious_alg c) (g a)) (m a).in_alg) (s.mono fun _ _ => .mono (Set.image_mono le_sup_left) (Set.image_mono le_sup_left))
  fits := by
    classical
    rw [funext (Lists.pieces_power d _)]
    exact .pi _ fun a => (m a).fits.move _ (m a).in_alg (m a).toLists.in_alg tendsto_const_nhds
  mem n := .pi _ fun a => (m a).mem.move _ (m a).in_alg (fun _ _ => c.C.ample.perm _) n
  off := Set.disjoint_iUnion_left.2 fun a => Set.disjoint_iUnion_right.2 fun b => by
    obtain rfl | e := eq_or_ne a b
    · exact (Set.disjoint_image_iff (g a).injective).2 (m a).off
    obtain ⟨n, -⟩ := 𝒰.nonempty_of_mem univ_mem
    exact (s e).mono (Set.image_mono (Set.subset_union_of_subset_left ((m a).atlas.aux_eq n ▸ (m a).atlas.sites_eq n ▸ Chart.subset _) _)) (Set.image_mono (by simp))

variable [FiniteDimensional ℝ U]

@[reducible] def tr (e : Eval W 𝒰) (p : ∀ n, e.probe n = e.lim) (t : Tendsto z 𝒰 (𝓝 ζ)) : Eval W 𝒰 where
  toLists := e.toLists.tr p t
  atlas := e.atlas.move (fun n => .tr c (z n)) e.in_alg
  fits := by rw [funext (e.pieces_tr p t)]; exact e.fits.move _ e.in_alg e.toLists.in_alg ((Z.continuous_exp.tendsto _).comp t)
  mem := e.mem.move _ e.in_alg fun _ _ h => by simpa [h]
  off := e.off.mono_left (Set.image_id _).le

variable [Unbounded (𝒰 : Filter I)] {S : Set Site}

theorem exists_moving (N : W.Neutral 𝒰) (sw : c.C.HasSwaps) (s : S.Countable) (i : S.Infinite) (o : Disjoint W.sites S) (x : U) :
    ∃ e : Eval W 𝒰, e.lim = x ∧ (∀ n, e.probe n = e.lim) ∧ e.atlas.sites = W.sites ∪ S ∧ e.atlas.aux = S :=
  let l : Lists W 𝒰 := ⟨fun _ => x, x, fun _ => tendsto_const_nhds, _, fun _ _ => Vars.lifts ..⟩
  let ⟨A, a, b, m, f⟩ := NeutralLimit.exists_atlas (W := l.pieces) (N.along x) l.in_on W.countable s i o c sw l.in_alg
  ⟨⟨l, A, f, m, a ▸ o.symm⟩, rfl, fun _ => rfl, b, a⟩

structure Frozen (e : Eval W 𝒰) : Prop where
  probe : e.probe = 0
  D : e.D = 0
  const : e.atlas.AtlasInClasses c.C.toClass c.C.toClass

theorem exists_frozen (N : W.Neutral 𝒰) (sw : c.C.HasSwaps) (s : S.Countable) (i : S.Infinite) (o : Disjoint W.sites S) :
    ∃ e : Eval W 𝒰, e.Frozen ∧ e.atlas.sites = W.sites ∪ S := by
  let l : Lists W 𝒰 := ⟨0, 0, fun _ => tendsto_const_nhds, 0, fun n j => by
    obtain ⟨D, l, z⟩ := (W n j).vars.exists_lifts_zero 0
    simpa [show D = 0 from funext fun F => z F rfl] using l⟩
  have e n j {X : L.Sub Unit} (s : (W n j).vars.SubsheafClass X) : l.ev n j X = X := Vars.ev_zero (Vars.moving_of_subsheaf s)
  have z n : (l.pieces n).shift = 0 := by ext; simp [l, Vars.ν]
  have w n : (l.pieces n).StageInClass c.C.toClass := fun j => by
    simp [e, Piece.sh_lo, Piece.sh_hi, Vars.const_of_sh (W n j).sh_lo, Vars.const_of_sh (W n j).sh_hi]
  have q n : (l.pieces n).defect = 0 := by
    have x j := h0_neutral (c.C.neutral (w n j).1) (c.C.neutral (w n j).2) ((l.pieces n).subq j).3 0
    have y j := h0_sub_h1 ((l.pieces n).lo j) ((l.pieces n).hi j) 0
    simp only [x, (c.C.neutral (w n _).1).2, (c.C.neutral (w n _).2).2, max_self, zero_mul, sub_self, add_zero, zero_sub, neg_eq_zero] at y
    simp only [Pieces.defect, Pieces.h0, Pieces.h1, z, Pi.zero_apply, add_zero, x, y]; simp
  obtain ⟨A, a, b, m, f⟩ := NeutralLimit.exists_atlas_const (W := l.pieces) ⟨N.size.congr fun n => Stage.sum_congr _ fun j => by
    simp [e, Piece.sh_lo, Piece.sh_hi, excess_of_ge₂ (W n j).lo_le_hi, Piece.size], by simp [q]⟩ l.in_on W.countable s i o c sw w z
  exact ⟨⟨l, A, f, fun n => (m n).mono le_rfl fun _ _ _ => c.alg_of_const, a ▸ o.symm⟩, ⟨rfl, rfl, m⟩, b⟩

end Eval

variable [FiniteDimensional ℝ U] [Unbounded (𝒰 : Filter I)] {k : Type} [Field k] [Module k L.M] [Scalars k L] [c.C.toClass.HasScalars k]
  (Λ : CopyLimit 𝒰 L L') (P : W.Power α k 𝒰) (Q : W.Power β k 𝒰) (m : α → Eval W 𝒰) (s : Eval.Spaced P.g m) {Y : P.lin.Sub ι}

abbrev realise : PartialRankEmbedding (finite P.sheaf) L' := (Eval.power P.copies m s).emb Λ P.gives

theorem realise_strict (f : ∀ a, (m a).Frozen) (y : finite P.sheaf Y) : Λ.C c (realise Λ P m s Y) := by
  obtain ⟨X, t⟩ := P.limit.exists_to Y
  refine (Eval.to_emb _ Λ P.gives y t).mem (fun n => .pi _ fun a p => ?_) fun n j => ?_
  · obtain ⟨-, x, y⟩ := (f a).const n p
    exact ⟨((m a).mem.move (fun _ => .copy (copious_alg c) (P.g a)) (m a).in_alg (fun _ _ => c.C.ample.perm _) n p).1, c.C.ample.perm _ x, c.C.ample.perm _ y⟩
  rw [Lists.ev, Vars.ev_congr (v := 0) fun F _ => by simp [Lists.join, (f _).D], Vars.ev_zero (t.has.1 n j).moving_of_has]
  exact Vars.const_of_sh (t.has.1 n j).1

theorem realise_tr (p : ∀ a n, (m a).probe n = (m a).lim) (u : Tendsto z 𝒰 (𝓝 ζ)) (s') (y : finite P.sheaf Y) :
    realise Λ P (fun a => (m a).tr (p a) u) s' Y = Λ.tr c u (realise Λ P m s Y) := by
  obtain ⟨X, t⟩ := P.limit.exists_to Y
  let e := Eval.power P.copies m s
  refine (Eval.to_emb _ Λ P.gives y t).lim.unique ((CopyLimit.to_tr u (e.to_emb Λ P.gives y t).lim
    (fun n => Chart.pull_mem _ (e.in_alg n) (e.alg t.has n)) (e.rational Λ P.gives y).2).congr (.of_forall fun n => ?_))
  have fix {f : L.Map Unit Unit} (h : c.C.HasMap f) : (c.tr (z n)).onMap f = f := PHom.onMap_eq_self _ (c.alg_of_const h) (c.tr_const h)
  have ev j : (Eval.power P.copies _ s').ev n j (X n j) = c.tr (z n) (e.ev n j (X n j)) := by
    rw [← (e.lifts n j).fits.ev_shift (t.has.1 n j).1, Lists.ev, Vars.ev_congr]
    intro G k₀; obtain ⟨a, F, k, rfl⟩ := (mem_axes _).1 k₀
    simp only [e, Lists.join_copy P.copies _ k]
  refine Chart.map_pull_eq (c.tr (z n)) _ ((Eval.power P.copies _ s').atlas.chart n) (e.in_alg n) (e.alg t.has n) (.refl _)
    (fun q => (fix (e.mem n q).1).trans ?_) (fun q => ?_) fun _ => (ev _).symm
  · exact Chart.op_congr (s.charts n) (s'.charts n) q q (.id _) fun a => congrArg (Move.copy (copious_alg c) (P.g a)).onMap (fix ((m a).mem n _).1).symm
  · exact (PHom.map_finsetSup _ fun a _ => c.alg_perm.2 ((m a).mem n _).2.1).trans (sup_congr rfl fun a _ => c.tr_perm ..)

theorem pull_le_pull {g' : β → Perm Site} (d' : W.Copies g') (m : β → Eval W 𝒰) (i : α ↪ β) (s s') {h : Perm Site}
    (u : ∀ a, ∀ x ∈ (m (i a)).atlas.sites ∪ W.sites, h (g a x) = g' (i a) x) (n) {X : (α → (W n).J) → L.Sub ι} (x : ∀ j, c.Alg (X j))
    (o : ∀ j, On (⋃ a, g' (i a) '' W.sites) (perm h (X j))) :
    perm h (((Eval.power d (fun a => m (i a)) s).atlas.chart n).pull X) ≤ ((Eval.power d' m s').atlas.chart n).pull fun j => perm h (X fun a => j (i a)) := by
  let τ := Eval.charts g' m n; have dτ := s'.charts n
  refine le_trans (le_of_eq ?_) (Chart.pi_le_pi τ dτ i (X := fun j => perm h (X j)) fun j b k => On.compl (o j) <|
    Set.disjoint_iUnion_right.2 fun a => (s' (i := b) (j := i a) fun e => k ⟨a, e.symm⟩).mono (Set.image_mono le_sup_left) (Set.image_mono le_sup_right))
  have w {ι} [Finite ι] a {X : L.Sub ι} (o : On ((m (i a)).atlas.chart n).sites X) : perm h (perm (g a) X) = perm (g' (i a)) X := by
    rw [← perm_mul]; exact On.congr o fun x k => u a x (.inl ((m (i a)).atlas.sites_eq n ▸ k))
  have q g {f : L.Map Unit Unit} (a : c.Alg.HasMap f) : (Move.copy (copious_alg c) g).onMap f = (perm g).onMap f :=
    Lin.Map.graph_injective ((PHom.graph_onMap _ a).trans (Hom.map_graph _))
  have a := (Eval.power d _ s).in_alg n
  refine Chart.map_pull_eq ((perm h).toPartialRankEmbedding c.Alg) _ (.pi (fun b => τ (i b)) (dτ.comp_of_injective i.injective)) a x (.refl _) (fun p => (q h (a p).1).trans ?_)
    (fun p => ?_) fun _ => rfl
  · refine Chart.op_congr (σ := fun b => τ (i b)) (s.charts n) (dτ.comp_of_injective i.injective) p p ((perm h).onEnd Unit) fun a => Lin.Map.graph_injective ?_
    simp only [τ, Hom.onEnd_apply, q _ ((m (i a)).in_alg n _).1, ← Hom.map_graph]; exact w a (Chart.on_f ..)
  · exact (Hom.map_finsetSup ..).trans (sup_congr rfl fun a _ => w a (Chart.in_on _ le_rfl _).2.1)

theorem realise_emb (m : β → Eval W 𝒰) (i : α ↪ β) (s s') {h : Perm Site} (u : ∀ a, ∀ x ∈ (m (i a)).atlas.sites ∪ W.sites, h (P.g a x) = Q.g (i a) x)
    (y : finite P.sheaf Y) (y' : finite Q.sheaf (P.emb Q i Y)) : realise Λ Q m s' (P.emb Q i Y) = perm h (realise Λ P (fun a => m (i a)) s Y) := by
  classical
  obtain ⟨X, t⟩ := P.limit.exists_to Y
  let e := Eval.power P.copies _ s; let e' := Eval.power Q.copies m s'
  have v : W.Takes h P.g fun a => Q.g (i a) := fun a x k => u a x (.inr k)
  have t' := P.factors_emb Q i v t
  have o n j : On (⋃ a, Q.g (i a) '' W.sites) (perm h (e.ev n j (X n j))) := On.mono (On.image (e.on t.has n j) h) (v.copy P.copies (Q.copies_comp i)).sites.ge
  refine (e'.to_emb Λ Q.gives y' t').unique <|
    e'.fits.of_le (X := fun n j => perm h (e.ev n (fun a => j (i a)) (X n _))) (Λ.to_perm h (e.to_emb Λ P.gives y t).lim) (fun n => ?_)
      (fun n j => On.compl (o n _) (e'.off.mono_right (Set.iUnion_subset fun a => Set.subset_iUnion_of_subset (i a) le_rfl))) (e'.has t'.has) (fun n j => ?_)
      (by simpa only [Emb.rk_eq, PartialRankEmbedding.rk_eq _ y] using e'.tendsto_rk t')
  · exact pull_le_pull P.copies Q.copies m i s s' u n (e.alg t.has n) (o n)
  obtain ⟨a, b⟩ := Lists.ev_takes P.copies (fun a => (m a).toLists) Q.copies i v (j := j) (t.has.1 n _).moving_of_has (t.has.2 n _)
  dsimp only [Pi.inf_apply]
  rw [e'.ev_induced a]
  exact le_sup_of_le_left (inf_le_inf_right _ b.ge)

end GaussianFoundations.Points.Isotropic

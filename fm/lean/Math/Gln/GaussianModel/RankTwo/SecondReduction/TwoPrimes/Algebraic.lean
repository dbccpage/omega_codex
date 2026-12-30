import Gln.GaussianModel.RankTwo.SecondReduction.TwoPrimes.Pencil
import Gln.GaussianModel.RankTwo.SecondReduction.LeafDensity.LatticeChart
import Gln.GaussianModel.RankTwo.SecondReduction.LeafDensity.Main
import Gln.GaussianModel.RankTwo.MainComponent.ConservationLaw.LatticeInPiece

noncomputable section
namespace RankTwoForms.Integers
open GaussianFoundations GaussianFoundations.Galois Maass Planes Points ValuedField Filter Series Leaf Jensen.Far

variable {τ : Scale} {L Ω K : Lin} [World L] [Sheaves L] [Places L] [HasCopies L] {W : AllFields τ L} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {Y : Coordinate W}
  {R : S.Realises Y} {F₀ : Far W} [F₀.Principal] {f₀ : SitedFieldEmbedding S.const.lin F₀.K} [Tensor K] [ValuedField K] {T : Set Site}

variable (R) in
structure HasLines (F : Far W) : Prop where
  mixed : Dense.AllMixed F (Grid.levels W) Y.toRules
  generic (f) : F.Embeds R f → (F.sample R f).IsGeneric F.w
  columns (N : Piece S) : 0 < N.sys.rank → Points.Levels.ColumnsFromRows (Grid.levels W) R F N.sys

theorem HasLines.lineBezout {F : Far W} [F.Principal] [Countable F.I] (h : HasLines R F) {f} (e : F.Embeds R f) (P : F.Polys) {g}
    (d : Disjoint P.low.sites ((Grid.levels W).move g).sites) {N : Piece S} {ψ} (s : N.Spans f T ψ) (o : Disjoint (P.low.sites ∪ ((Grid.levels W).move g).sites) T)
    (pos : 0 < N.sys.rank) {a b} (ha : DegreeLe S N.sys 1 a) (hb : DegreeLe S N.sys 0 b) {m : ℕ} (hm : 0 < m) :
    Dense.LineBezout P d (fun i => Points.Grid.LocalRingAtPrime.gen (F.p i)) (Dense.longJets (Jensen.Far.plain P) (N.inBasis Y f ψ) 1 m) N.sys.rank (a + 2 * b + 18 * m) := by
  have k := o.mono_right s.sites
  have apart := R.sites_eq ▸ N.apart
  have off (a) := R.sites_eq ▸ k.mono_right (N.subset_sites a)
  obtain ⟨B, sys⟩ := s.plain R (Set.disjoint_union_left.1 o).1
  exact Dense.lineBezout_piece (h.generic f e) e (P := Jensen.Far.plain P) d apart off (h.mixed g apart (fun a => (Set.disjoint_union_left.1 (off a)).2) _) sys N.le
    (On.compl N.on_C' k) ⟨.of_le s.le, s.ge⟩ (On.compl s.on o) one_ne_zero (.of_forall fun _ => Points.Grid.LocalRingAtPrime.associated_gen ..) (.of_forall fun _ => by simp) hm pos
    (a := a + 2 * b + 17 * m) (by gcongr; norm_num) (Sys.rank_sys ..).symm <| Component.JetRanks.randomBezout_piece P (.of_forall fun _ => Points.Grid.LocalRingAtPrime.associated_gen ..) d e (h.generic f e) N
      (h.columns N pos) pos ha hb (fun z => On.compl (N.on_eval f (on_value R F z)) k) (On.compl s.on o) ⟨.of_le s.le, s.ge⟩ hm

variable {Λ : Link R F₀ f₀} {V : Place Λ.leaves.leaf.toFunctions K} {emb : PartialFieldEmb Λ.ground K} {x : Galois.Point L K} {g : Equiv.Perm Site} {shapes : Set (Shape W)}
  (lines : HasLines R Λ.F) (through : Through V x Λ.P.frame) (named : ShapesDefinedOverSubfield Λ.P.frame ((Grid.levels W).move g) T shapes Λ.known)
  (d : Disjoint Λ.P.low.sites ((Grid.levels W).move g).sites) (off : Disjoint (Λ.P.low.sites ∪ ((Grid.levels W).move g).sites) T) (t : T.Countable)
  (derivatives : ∀ D ∈ shapes, ∀ k > 0, Nonempty (Derivatives emb x V.p D k))
  (old : ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, Λ.known X → emb (fibre Λ.F fun _ => X) = x X)
  (same : ∀ {ι : Type} [Finite ι] {Z : Λ.F.K.Res.Sub ι}, Λ.ground Z → V.emb (Λ.leaves.field.toLin Z) = emb Z)
include lines through named d off t derivatives old same

theorem Link.Has.algebraic (big : T.Infinite) {O A X a b} (h : Λ.Has O A X) (pos : 0 < O.rank) (ha : DegreeLe S O 1 a) (hb : DegreeLe S O 0 b) :
    V.Algebraic X O.rank fun m => a + 2 * b + 20 * m := by
  obtain ⟨σ, fix, le⟩ := exists_perm_into Λ.P.low.countable X.countable big (Set.disjoint_union_left.1 off).1
  replace le : (X.copy σ fix).sites ⊆ T := fun s m => (le m).resolve_left ((X.copy σ fix).disjoint.notMem_of_mem_right m)
  refine Place.Algebraic.copy (?_ : V.Algebraic (X.copy σ fix) _ _) (σ := σ⁻¹) (fun s m => σ.inv_eq_iff_eq.2 (fix s m).symm) (σ.symm_image_image _)
    fun g m => by simp [Marked.jet, Marked.copy, ← perm_mul]
  replace h := h.copy σ fix
  generalize X.copy σ fix = X at h le
  obtain ⟨N, φ, ψ, h, o, -, shows⟩ := h
  obtain ⟨B, sys⟩ := h.snd.system R X.disjoint
  have one := h.snd.long (P := Jensen.Far.plain Λ.P.toPolys) R X.disjoint; have two := h.snd.long (P := Λ.P) R X.disjoint
  have mem (g k) : Λ.B (N.inBasis Y Λ.f ψ (Λ.F.fixed g k)) := (h.fixed g k).2 ▸ Λ.mem (h.fixed g k).1
  have base (m : ℕ) (g) : Λ.ground (Λ.P.jets (N.inBasis Y Λ.f ψ) m g) := jets_mem_ground (two.hasJets g) m.cast_nonneg (by simp) (mem g)
  have on (z) := On.mono (h.snd.on_kernel (on_value R _ z)) le
  have s := Far.Chart.isSurface (P := Jensen.Far.plain Λ.P.toPolys) sys t (Set.disjoint_union_left.1 off).1 on
  refine Jensen.Far.algebraic (P := Jensen.Far.plain Λ.P.toPolys) (A := N.inBasis Y Λ.f ψ) through named derivatives
    (fun k => ⟨(Λ.emb_compatibility k).2 ▸ Λ.mem (Λ.emb_compatibility k).1, old k⟩) ⟨on, s.on_jets, s.continuous, _, one.circles⟩ le Λ.P.unit (Λ.P.jets (N.inBasis Y Λ.f ψ)) (fun m g => ?_)
    (fun m g => ⟨jets_mem_ground (one.hasJets g) m.cast_nonneg (by simp) (mem g), base m g⟩)
    (fun m g => by rw [← same (base m g), ← shows.jet, SubField.toLin_incl]) d fun m hm => ?_
  · refine (congrArg _ (image_jets (κ := Fin m) (two.hasJets g) m.cast_nonneg (by simp) (one.hasJets g)).symm).trans ?_
    rw [Lin.Map.preimage_image, (Lin.Map.injective_iff _).1 (injective_dilate Λ.P.toPolys Λ.P.unit), sup_bot_eq]
  · rw [o.rank_eq, show a + 2 * b + 20 * m - 2 * m = a + 2 * b + 18 * m by ring]
    exact lines.lineBezout Λ.embeds _ d h.snd (off.mono_right le) (o.rank_eq ▸ pos) (o.degreeLe ha) (o.degreeLe hb) hm

end RankTwoForms.Integers

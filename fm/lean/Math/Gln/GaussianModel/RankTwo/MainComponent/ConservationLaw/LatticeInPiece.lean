import Gln.GaussianModel.RankTwo.MainComponent.ConservationLaw.SourceLifting
import Gln.GaussianModel.RankTwo.Points.Grid.Main
import Gln.GaussianModel.RankTwo.Points.Ruled.Twist
import Gln.GaussianModel.RankTwo.SecondReduction.Defs
import Gln.GaussianModel.RankTwo.SecondReduction.LeafDensity.Bezout

noncomputable section
namespace RankTwoForms.Component.JetRanks
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub ValuedField Filter Topology Finset Points Points.Grid
open RankTwoForms.Integers (Piece)
open RankTwoForms.Integers.Dense (RandomBezout)

variable {τ : Scale} {L Ω : Lin} [World L] [Sheaves L] [Places L] [IsRich L] {W : AllFields τ L} {F : Far W} [F.Principal] [Countable F.I] (P : F.Polys) {π : ∀ i, LocalRingAtPrime (F.p i)}
  {φ : F.K.Map Unit Unit} {σ a b : ℝ} {m : ℕ} (prime : ∀ᶠ i in F.𝒰, Associated (π i) (F.p i : ℕ))
include prime

theorem randomBezout {Λ : Planes.Levels W} (d : Disjoint P.low.sites Λ.sites) {A : F.Pt → F.K.Sub Unit} [HasLim A] {C} (off : ∀ z, On (P.low.sites ∪ Λ.sites)ᶜ (A z))
    (o : On (P.low.sites ∪ Λ.sites)ᶜ φ.graph) (h : φ.act (ball 0) ≋ lat C) (hσ : 0 < σ) (ha : 0 ≤ a) (rank : Tendsto (exc C <| A ·) F.typicalPt (𝓝 σ))
    (mean : F.w (sampledSystem₂ C A).rank = σ) (column : ColumnRule F Λ (sampledSystem₂ C A) a) (row : F.Algebraic F.typicalPt (C ⊓ A ·) (σ * b)) (hm : 0 < m) :
    RandomBezout P d π (φ.preimage <| A ·) m σ (a + 2 * b + 17 * m) := fun v hv r => by
  obtain ⟨e, ψ, p, q, plain, basis, up, down, eq⟩ := exists_plain (P.low.countable.union Λ.finite.countable) o h
  have range : e.range = C := by simpa using congrArg (span ·) plain
  have range' : φ.range = C := by simpa using h.span_eq
  have c : On (P.low.sites ∪ Λ.sites)ᶜ C := range ▸ Class.HasMap.image p (Class.top _)
  have : HasLim fun z => e.preimage (C ⊓ A z) := by unfold Lin.Map.preimage Lin.Sub.relPreimage; infer_instance
  have : NeZero m := .of_pos hm
  have := conservation_posPart' P d (A := fun z => e.preimage (C ⊓ A z)) prime (fun z => Class.HasMap.preimage p (Class.inf _ c (off z))) basis q up down hσ ha
    ((rank.const_sub 1).congr fun z => by simp [e.rk_preimage, range, excess_eq_rank_sub_rank_inf₂])
    (.preimage (fun Θ p η q => mean ▸ column (N := C) (A := (C ⊓ A ·)) ⟨inferInstance, by sites, by sites, fun _ => inf_le_left, by simp⟩ Θ p 1 one_pos η q _
      (nonneg_of_mem_steps one_pos)) (by sites) (fun _ => inf_le_left) (by sites) plain)
    (algebraic_preimage row (by simp [range])) (by simp only [eq]; exact algebraic_preimage row (by simp [range'])) (Fin m) hv r
  have k (z : _) : ψ.preimage (e.preimage (C ⊓ A z)) = φ.preimage (A z) := by rw [eq, φ.preimage_inf, top_unique (Lin.Map.image_le_iff.1 range'.le), top_inf_eq]
  simpa only [k, Nat.card_fin] using this

variable [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {Y : Coordinate W} {R : S.Realises Y} {f : SitedFieldEmbedding S.const.lin F.K}

theorem randomBezout_piece {g} (d : Disjoint P.low.sites ((levels W).move g).sites) (e : F.Embeds R f) (generic : (F.sample R f).IsGeneric F.w) (N : Piece S)
    (columns : Points.Levels.ColumnsFromRows (levels W) R F N.sys) (pos : 0 < N.sys.rank) (ha : RankTwoForms.Integers.DegreeLe S N.sys 1 a) (hb : RankTwoForms.Integers.DegreeLe S N.sys 0 b)
    (off : ∀ z, On (P.low.sites ∪ ((levels W).move g).sites)ᶜ (N.kernel Y F f z)) (o : On (P.low.sites ∪ ((levels W).move g).sites)ᶜ φ.graph)
    (h : φ.act (ball 0) ≋ lat (f N.C)) (hm : 0 < m) : RandomBezout P d π (fun z => φ.preimage (N.kernel Y F f z)) m N.sys.rank (a + 2 * b + 17 * m) := by
  let A := (univ.sup fun a => perm (N.copy a) (S.member (N.member a))) ⊔ S.const.incl N.C'
  have : HasLim (N.kernel Y F f) := by unfold Piece.kernel RankTwoForms.Integers.Dense.plain; infer_instance
  have value (w : _) : (F.sample R f).Evaluates w (sysOver S f N.sys) (sampledSystem₂ (f N.C) (N.kernel Y F f)) := by
    rw [Piece.sys, sysOver_sys, fnOver_const S f (S.const.incl_mem N.C), SubField.toLin_incl]
    refine Sample.evaluates_sys (Q := F.sample R f) (B := N.kernel Y F f)
      (Sample.values_of_tracks (.sup ?_ (by simpa using Tracks.const (j := fun _ : F.Pt => f.compPartialFieldEmb S.const.toLin) (S.const.incl_mem N.C')))) _
    unfold RankTwoForms.Integers.Dense.plain
    induction (univ : Finset N.α) using Finset.cons_induction with
    | empty => simpa using Tracks.const (j := fun _ : F.Pt => f.compPartialFieldEmb S.const.toLin) (S.const.incl_mem (⊥ : Lin.Sub _ Unit))
    | cons a s _ ih => simp only [sup_cons]; exact ((Tracks.gen (B := (F.sample R f).value) _).copy _).sup ih
  have isOver : N.sys.Over S.const ⊤ := Sys.over_sys.2 ⟨S.const.incl_mem _, trivial, by simpa [Piece.sys] using pos⟩
  have formula : S.Formula (S.const.incl N.C ⊓ A) := Class.inf _ (S.formula_const (S.const.incl_mem _))
    (Class.sup _ (Class.finsetSup _ fun _ _ => S.formula_copy _ _) (S.formula_const (S.const.incl_mem _)))
  have rep {C A} (h : S.Formula (C ⊓ A)) : S.Formula ((sys C A).source ⊓ (sys C A).kernel) := by
    obtain ⟨g, n, a⟩ := Sys.exists_perm C A; simpa [n, a] using S.formula_perm g h
  have gauss := e.isGeneric_gauss generic F.carries
  have mirror : S.FirstDegreeLe (S.mirror.sysMap N.sys) a := ⟨by simpa, by rw [Piece.sys, SitedFieldEmbedding.sysMap_sys]; exact rep (by simpa [A] using S.formula_mirror formula),
    fun Λ p => (Ruled.tilt_mirror ..).trans_le (ha Λ p)⟩
  have type : TendsToType (F.w + F.gauss).ae (fun _ => (Fun.const F.K).invOn) (F.sample R f).value fun m => fnOver S f (S.member m) := by
    rw [F.ae_add]; exact fun _ _ p u C k => (generic.type p u C k).sup (gauss.type p u C k)
  have row := e.algebraic F.ae_add.le type isOver (rep formula) hb (value _).isLattice
  obtain ⟨V, v⟩ : ∃ V, (F.sample R f).Evaluates (F.w + F.gauss) (sysOver S f (S.mirror.sysMap N.sys)) V := by
    have x := over_sysOver S f mirror.1
    obtain ⟨_, A, e⟩ := (sysOver S f (S.mirror.sysMap N.sys)).exists_rep
    rw [← e] at x ⊢; obtain ⟨⟨C, -, rfl⟩, x, -⟩ := Sys.over_sys.1 x
    obtain ⟨_, a⟩ := type.exists_values x; obtain ⟨U, c, o⟩ := exists_on A; obtain ⟨B, b, o⟩ := type.exists_values_on a c o
    have : HasLim B := .of_on c o
    exact ⟨_, Sample.evaluates_sys b C⟩
  have row' := e.algebraic F.ae_add.le type mirror.1 mirror.2 mirror.3 v.isLattice
  rw [F.ae_add, Far.algebraic_samp_kernel_iff] at row; rw [F.ae_add, SitedFieldEmbedding.rank_sysMap] at row'
  have rank {w} (g : (F.sample R f).IsGeneric w) : Tendsto (exc (f N.C) <| N.kernel Y F f ·) w.ae (𝓝 N.sys.rank) := by
    have := g.isMean; simpa only [rank_sysOver] using (Samp.hasRank_iff_tendsto.1 ((value w).hasRank g)).congr fun _ => Samp.rank_sampledSystem ..
  refine randomBezout P prime d off o h pos (nonneg_of_mul_nonneg_right row'.nonneg pos)
    ((rank generic).sup (rank gauss)) (((value _).isLattice.mean_rank generic).trans (rank_sysOver ..))
    (.move (columns e generic (value _) fun U u => ?_) g) row hm
  have bound := (e.rows generic F.carries mirror v.isLattice).2.1
  obtain ⟨C, _, B, _, b, x, rfl⟩ := v.of_le (le_sup_left.trans F.ae_add.ge)
  obtain ⟨B', _, b', rfl⟩ := Sample.evaluates_iff.1 (x ▸ u)
  obtain ⟨⟨p, s, k⟩, p', s', k'⟩ := And.intro (Samp.exists_perm C B) (Samp.exists_perm C B')
  refine rowRule (g := p * p'⁻¹) bound (by simp only [Samp.mean_rank_sampled]; exact (generic.share_eq b' C).trans (generic.share_eq b C).symm) (by simp [s, s', ← perm_mul]) ?_
  refine le_antisymm (.trans (F.w.mono fun z => ?_) ((generic.mean_dist b b').trans (dist_self _)).le) (F.w.nonneg fun _ => dist_nonneg)
  rw [k, k', ← perm_mul, inv_mul_cancel_right, Emb.dist_eq]; exact (dist_inf_inf ..).trans (by simp)

end RankTwoForms.Component.JetRanks

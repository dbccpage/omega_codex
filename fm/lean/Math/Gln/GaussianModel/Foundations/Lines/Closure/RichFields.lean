import Gln.GaussianModel.Foundations.Lines.Closure.RichSubfield
import Gln.GaussianModel.Foundations.Lines.Closure.Limit

noncomputable section
namespace GaussianFoundations.NewPoints
open Galois Lin.Sub Filter Lines.Closure
open Lines (Ind Space Flags)
variable {Ω Ω' : Lin} [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω'] {A : Flags Ω} [A.IsLine] {D : ℝ → (A.space.tens A.space).Sub}
  {c w : ℝ} {F : Finset A.space.I}

theorem excess_step (z : A.Point) (p : 0 ≤ c) (l : c ≤ w) : (A.deg w).excess (z.step c) = .ofReal (A.unit * c) := by
  refine le_antisymm ((Space.Sub.excess_mono le_top le_rfl).trans (z.corank p).le) ?_
  rw [← rank_deg, Space.Sub.rank_eq, ← (isCompl_step z c).inf_eq_bot, Space.Sub.isExcess.inf_right]
  exact Space.Sub.excess_mono (Flags.IsLine.tripod.mono l) le_rfl

theorem rigid_step {k : SubField Ω} (g : A.IsGraph A D) (deg : ∀ w, k (part (A.deg w) (incl F))) (diag : ∀ c, k (part₂ (D c) (incl F) (incl F)))
    (z : A.Point) (p : 0 ≤ c) (l : c ≤ w) (cov : Covers (A.deg (w + 1)) (incl F)) : rigid k (part (A.deg w ⊓ z.step c) (incl F)) := by
  have T : A.IsTripod := Flags.IsLine.tripod
  have u := T.unit_pos
  have X := Space.Sub.isExcess (E := A.space.tens A.space)
  have ex {c v} (p : 0 ≤ c) (l : c ≤ v) (m : v ≤ w + 1) : exc (part (A.deg v) (incl F)) (part (z.step c) (incl F)) = A.unit * c :=
    (ENNReal.ofReal_eq_ofReal_iff (exc_nonneg ..) (by positivity)).1 (((cov.mono (T.mono m)).excess_eq _).symm.trans (excess_step z p l))
  rw [part_inf]; refine rigid_inf (deg w) fun η q => ?_
  obtain ⟨ε, e, one, small⟩ := ((eventually_lt_nhds one_pos).and (eventually_lt_nhds (div_pos q u))).exists_gt
  refine ⟨F, inferInstance, part (z.step ε) (incl F), part (A.deg ε) (incl F), _, diag (c + ε),
    (part₂_mono (z.box g c ε) ..).trans ((part₂_box ..).trans_le inf_le_left), ?_⟩
  rw [ex p l (by linarith), ex e.le le_rfl (by linarith)]
  refine lt_of_le_of_lt (b := A.unit * (c + ε) * (A.unit * ε)) ?_ (by gcongr ?_ * _; linarith [(lt_div_iff₀' u).1 small])
  let B := (A.deg (w + 1)).tens (A.deg (w + 1))
  have b {s t} (x : s ≤ w + 1 := by linarith) (y : t ≤ w + 1 := by linarith) : (A.deg s).tens (A.deg t) ≤ B := Space.Sub.tens_mono (T.mono x) (T.mono y)
  have cover {Y} (l : Y ≤ B) := (cov.tens cov).mono l
  have rem : (A.deg w).tens (A.deg ε) ≤ (A.deg (c + ε)).tens (A.deg (w + ε)) ⊔ D (c + ε) ⊓ B := by
    rw [← sup_inf_assoc_of_le _ (b (by linarith) (by linarith))]; exact le_inf (tens_le g ..) (b (by linarith) (by linarith))
  have le : part₂ (D (c + ε) ⊓ B ⊔ box ⊥ (z.step ε)) (incl F) (incl F) ≤ part₂ (D (c + ε)) (incl F) (incl F) ⊔ (snd (part (z.step ε) (incl F))).right F := by
    refine ((cover inf_le_right).part_sup _).trans_le (sup_le (le_sup_of_le_left (part₂_mono inf_le_left ..)) ((part₂_box ..).trans_le ?_))
    rw [either_inf (fst.mono (part_mono le_top _)) (snd.mono (part_mono le_top _))]
    exact sup_le_sup ((le_part₂ ..).trans (part₂_mono (by simp) ..)) inf_le_right
  refine (excess_mono₃ (le_part₂ ..) le).trans ((ENNReal.ofReal_le_ofReal_iff (by positivity)).1
    (((cover (b (by linarith) (by linarith))).excess_eq _).ge.trans ?_))
  rw [ENNReal.ofReal_mul (by positivity), ← rank_deg, ← excess_step z e.le (by linarith : ε ≤ w + ε), Space.Sub.rank_eq, ← Space.Sub.excess_tens]
  exact (X.mono (rem.trans (sup_le_sup_left le_sup_left _)) le_rfl).trans ((X.sup_left ..).trans_le (X.mono le_rfl le_sup_right))

theorem exists_map_eq {E : Space Ω} {j : SitedFieldEmbedding Ω Ω'} {X : (E.map j).Sub} {F : Finset E.I} (cov : Covers (ι := F) X (incl F))
    (h : j.range (part (ι := F) X (incl F))) : ∃ Y : E.Sub, Y.map j = X := by
  obtain ⟨Y, e⟩ := j.range_apply.1 h
  have : (Ind.of (incl F) Y ⊔ E.bot).map j.toEmb = X.1 := by rw [Ind.map_sup, Ind.map_of]; exact (e ▸ cov.eq).symm
  exact ⟨⟨_, (Ind.map_le_map j.toEmb).1 (X.2.1.trans this.ge), (Ind.map_le_map j.toEmb).1 (this.trans_le X.2.2)⟩,
    Space.Sub.ext ((Space.Sub.val_map ..).trans this)⟩

variable (A) in
theorem exists_rich_surjective_point_map (rich : (⊤ : SubField Ω).Rich) (j : SitedFieldEmbedding Ω Ω') : ∃ (E : Ext Ω) (i : SitedFieldEmbedding E.N Ω'), i.comp E.j = j ∧ (⊤ : SubField E.N).Rich ∧
    Function.Surjective fun z : (A.map E.j).Point => z.map i := by
  obtain ⟨N, _, _, i, e⟩ : ∃ (N : Lin) (_ : Tensor N) (_ : Complete N) (i : SitedFieldEmbedding N Ω'), i.range = rigid j.range :=
    ⟨_, _, inferInstance, _, SubField.range_incl _⟩
  obtain ⟨σ, h⟩ := i.exists_lift j fun _ _ X => e ▸ le_rigid (j.range_self X)
  have old {ι : Type} [Finite ι] {X : Ω.Sub ι} {Y} (q : Y = σ X) : j.range (i Y) := q ▸ h X ▸ j.range_self X
  refine ⟨⟨N, σ⟩, i, SitedFieldEmbedding.ext fun _ _ => h, .of_image i ((congrArg SubField.Rich e).mpr (rich_rigid_of_rich (rich.image j))), fun z => z.exists_map i fun c => ?_⟩
  obtain p | p := le_total c 0
  · exact ⟨⊤, by simp [z.flag.top p]⟩
  obtain ⟨D, g, -⟩ := Flags.IsLine.diagonal (A := A)
  have l := Flags.IsLine.map (A := A.map σ) i
  have T := l.tripod
  have (w : ℝ) : ∃ Y : (A.map σ).space.Sub, Y.map i = ((A.map σ).map i).deg (max c w) ⊓ z.step c := by
    obtain ⟨F, cov⟩ := (covers_deg ((A.map σ).map i) (max c w + 1)).exists
    exact exists_map_eq (cov.mono (inf_le_left.trans (T.mono (by simp)))) (e.ge (rigid_step ((Flags.isGraph_map i).2 ((Flags.isGraph_map σ).2 g))
      (fun w => (congrArg _ (part_map i ..)).mpr (old (part_map σ ..))) (fun c => (congrArg _ (part₂_map i ..)).mpr (old (part₂_map σ ..)))
      z p (le_max_left c w) cov))
  choose Y q using this
  refine ⟨⨆ w, Y w, ?_⟩
  simp only [Space.Sub.map_iSup, q]
  refine le_antisymm (iSup_le fun _ => inf_le_right) ((le_inf le_rfl (le_top.trans T.union.ge)).trans ?_)
  rw [Space.Sub.inf_iSup T.mono.directed_le]
  exact iSup_mono fun w => le_inf (inf_le_right.trans (T.mono (le_max_right c w))) inf_le_left

end GaussianFoundations.NewPoints

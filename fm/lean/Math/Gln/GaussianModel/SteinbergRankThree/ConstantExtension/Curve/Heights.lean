import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.Curve.FlatFrames
import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.Curve.HullInvariance

noncomputable section
namespace SteinbergRankThree.Constants
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms RankTwoForms.Slopes Lin.Sub

variable {L K : Lin} {ι : Type} [Finite ι]

theorem Padded.ht_eq [Tensor L] [Complete L] [World K] (V : Padded L) {k : SubField K} [Plenty k] (j : Slopes.Ext V.const V.field k)
    (H : (j.frames V.frames).Computes) {Y : L.Sub ι} (y : V.field Y) :
    (Bdl (j.emb Y) ↔ Bdl (V.height.emb Y)) ∧ (Bdl (j.emb Y) → ht (j.emb Y) = ht (V.height.emb Y)) := by
  have unit {Y : L.Sub Unit} (y : V.field Y) {c} : Bdl (j.emb Y) ∧ ht (j.emb Y) ≤ c ↔ Bdl (V.height.emb Y) ∧ ht (V.height.emb Y) ≤ c := by
    refine H.trans ⟨fun le => ?_, fun h _ _ p q => (tilt_le_of_le j y h.1 le_rfl p q).trans (by simpa [y] using h.2)⟩
    have := plenty V.le V.rich.packings V.swaps
    let i := Slopes.Ext.toLin ⟨.refl _, V.le, id, fun _ _ _ => rfl⟩ V.le fun _ _ _ => id
    have inv {ι : Type} [Finite ι] (X : V.field.lin.Sub ι) : i.emb (V.field.incl X) = X := V.field.toLin_incl X
    let := (i.frames V.frames).world fun ι _ X => inv X ▸ mem_closure i (V.field.incl_mem X)
    have H' : (i.frames V.frames).Computes := Frames.height_le_iff _
    have h : Bdl (i.emb Y) ∧ ht (i.emb Y) ≤ c := H'.2 fun _ _ p q =>
      have := V.frames.neBot q
      (add_left_cancel (tendsto_nhds_unique (i.cost_tendsto_tilt_frameExtension V.frames y p q) (j.cost_tendsto_tilt_frameExtension V.frames y p q))).trans_le (le p q)
    have e := agrees i H' V.field.incl (fun _ _ => V.field.incl_mem) inv (fun _ => id) h.1
    rw [show V.field.incl (i.emb Y) = Y from V.field.incl_toLin y] at e
    exact ⟨e.1, e.2.trans_le h.2⟩
  cases isEmpty_or_nonempty ι
  · obtain rfl : Y = ⊤ := by ext x; simp [Subsingleton.elim x 0]
    simp
  obtain ⟨S, count, o⟩ := exists_on Y
  obtain ⟨Φ, p, c, o'⟩ := V.rich.ample.exists_packing ι count
  have f := V.le c
  have scale {K : Lin} [World K] (e : PartialFieldEmb V.field K) (n : Neutral (e Φ)) t :
      Bdl (e (pack Φ Y)) ∧ ht (e (pack Φ Y)) ≤ t / Nat.card ι ↔ Bdl (e Y) ∧ ht (e Y) ≤ t := by
    have i := On.indep_compl (e.on y o) (e.on f o')
    have q := Change.isPacking_emb e f p
    rw [Change.emb_pack e f y, show Bdl (pack (e Φ) (e Y)) ↔ _ from ⟨q.bundle_of_bundle_pack n i, Class.pack _ n.1⟩]
    exact and_congr_right fun b => by rw [q.ht_pack n b i, div_le_div_iff_of_pos_right (by simp)]
  have all t := (scale _ (H.neutral (j.const c)) t).symm.trans ((unit (Class.pack _ f y)).trans (scale _ (V.height.neutral c) t))
  have down b := (all _).1 ⟨b, le_rfl⟩; have up b := (all _).2 ⟨b, le_rfl⟩
  exact ⟨⟨fun b => (down b).1, fun b => (up b).1⟩, fun b => (up (down b).1).2.antisymm (down b).2⟩

namespace Larger
variable [World L] [Sheaves L] [Places L] {Z : Flow} {c : GaussianFoundations.Curve L Z} [Tensor K] [Complete K] (B : Larger c K)

instance : Plenty B.const :=
  have r : B.const.Rich := ⟨fun ι _ _ => (c.C.ample.packing ι).elim fun _ h => ⟨_, Change.isPacking_emb B.emb (c.alg_of_const h.2) h.1, B.emb_const h.2⟩,
    B.swaps.mono le_rfl le_top⟩
  ⟨r, fun _ => r.swaps_iff_le_exchangeable.1 B.swaps trivial⟩

def ext : Slopes.Ext (padded c B.const_swaps_alg).const (padded c B.const_swaps_alg).field B.const :=
  ⟨B.emb, Padded.le _, B.emb_const, fun n a => rawHull_equivariant (k := constOf c) B.emb B.act (fun _ _ _ => c.alg_of_const) (fun _ => B.emb_const)
    (fun z _ => B.act_const z) (fun z _ x => ⟨_, c.alg_tr z x, (B.act_emb z x).symm⟩)
    (fun _ x h => const_of_fixed c x fun z => (B.emb.eq_iff (c.alg_tr z x) x).1 ((B.act_emb z x).symm.trans (h z))) (c.alg_of_const n) a⟩

abbrev frames : Frames B.const ⊤ := B.ext.frames (padded c B.const_swaps_alg).frames

theorem dense (X : K.Sub ι) : B.frames.finiteHeightClass.closure X := by
  let N : SubField K := ⟨B.frames.finiteHeightClass.closure, Class.closed_closure _, fun g _ h =>
    map_mem_closure (perm g).continuous h fun X ⟨c, h⟩ => ⟨c, fun _ _ p q => ((Frames.gauge _ p q).perm g X).trans_le (h p q)⟩⟩
  exact (B.generate.ge.trans (sup_le (c := N) (fun _ _ _ c => Class.le_closure _ ⟨0, Frames.le_const _ c⟩)
    (B.emb.range_le.2 fun _ _ _ => Padded.mem_closure B.ext))) trivial

@[reducible] def world : World K := B.frames.world fun _ _ => B.dense

theorem computes : letI := B.world; B.frames.Computes := Frames.height_le_iff _

end Larger
end SteinbergRankThree.Constants

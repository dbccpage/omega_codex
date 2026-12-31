import Gln.GaussianModel.RankTwo.BaseChange.GroundField
import Gln.GaussianModel.SteinbergRankThree.Descent.RationalApproximation.Noether.SectionCount

namespace SteinbergRankThree.Descent
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Varieties Filter Topology RankTwoForms

variable {K F : RankTwoForms.Ground} {u : ℕ → ℕ} {X Y Z R : ℕ → Sys (Fun F.k)} {Λ : ℝ}

theorem no_excess (e : K.Hom F) (top : Tendsto u (hyperfilter ℕ) atTop) : letI 𝓕 := F.S.V.family.scale u
    Full 𝓕 X → Inverse 𝓕 X Y Z → 𝓕.Rational R → ∑ i, 𝓕.deg R i ≤ ∑ i, 𝓕.deg X i →
    (∀ M, (K.S.V.family.scale u).Over M → ∀ Λ, 0 ≤ Λ →
      𝓕.hull (X * fun n => Fun.sys e.emb.toPoint (M n)) Λ ≤ 𝓕.hull (R * fun n => Fun.sys e.emb.toPoint (M n)) Λ) →
    0 ≤ Λ → 𝓕.hull R Λ = 𝓕.hull X Λ := fun x inv r deg cover l => by
  let c := e.change.toChange.family.scale u
  have same (M) : c.sys M = fun n => Fun.sys e.emb.toPoint (M n) := funext fun _ => e.change.toChange_sys _
  have map (N A) : Fun.sys e.emb.toPoint (sys N A) = sys (Fun.map e.emb N) (Fun.map e.emb A) := by
    rw [Fun.sys, Sys.map_sys (F := ⊤) _ trivial trivial]; simp
  refine Noether.Smaller.hull_eq (k := fun _ => K.S.V.const.image (Fun.map e.emb)) (E := fun _ => K.S.V.field.image (Fun.map e.emb))
    ⟨fun _ => K.S.V.rich.image _, fun _ => ?_, fun _ => ?_, fun p => ?_⟩ x r (fun M _ o Λ l => ?_) inv deg l
  · rintro _ _ _ ⟨N, n, rfl⟩; exact e.change.toChange_apply N ▸ e.change.toChange.const n
  · rintro _ _ _ ⟨A, a, rfl⟩; exact (K.S.V.rich.exchangeable_image_iff _).2 (K.S.V.rich.swaps_iff_le_exchangeable.1 K.S.V.swaps a)
  · obtain ⟨B, b⟩ := exists_box (K.S.V.family.scale u) p
    refine ⟨_, same B ▸ c.box b, b.even.over.mono fun n o => ?_⟩
    rw [← (B n).sys_source, map]
    exact Sys.over_sys.2 ⟨⟨_, o.source, rfl⟩, ⟨_, o.kernel, rfl⟩, by simpa [Sys.rank] using o.pos⟩
  obtain ⟨P, p⟩ := (Filter.skolem (P := fun n (P : Sys (Fun K.k)) => P.Over K.S.V.const K.S.V.field ∧ Fun.sys e.emb.toPoint P = M n)).1 <|
    o.mono fun n ⟨⟨N, c, a⟩, ⟨A, f, b⟩, p⟩ => ⟨sys N A, Sys.over_sys.2 ⟨c, f, by simpa [Sys.rank, ← a, ← b] using p⟩, by rw [map, ← (M n).sys_source, ← a, ← b]⟩
  have congr (X) : (F.S.V.family.scale u).hull (X * fun n => Fun.sys e.emb.toPoint (P n)) Λ = (F.S.V.family.scale u).hull (X * M) Λ :=
    iInf_congr fun _ => lim_congr _ (p.mono fun n h => by simp only [Pi.mul_apply, h.2])
  simpa only [congr] using cover P (p.mono fun _ => And.left) Λ l

end SteinbergRankThree.Descent

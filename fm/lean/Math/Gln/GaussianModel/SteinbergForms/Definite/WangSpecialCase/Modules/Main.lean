import Gln.GaussianModel.SteinbergForms.Definite.WangSpecialCase.Modules.Relation
import Gln.GaussianModel.SteinbergForms.Definite.WangSpecialCase.Modules.CosetIntegral
import Gln.GaussianModel.SteinbergForms.Minors.Modules.Main

namespace SteinbergForms.Minors.Modules.TranslatedGraphModules

open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms MeasureTheory Filter Definite.Wang
open SteinbergRankThree (AdicField)

variable [Datum] {σ : Scale} {K Ω : Lin} [Tensor K] [ValuedField K] [AdicField σ K] [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P J : Type} [MulAction G P]
  [Fintype J] {S : Variety Ω G P} [S.Smooth] {r : ℕ} {t : J → Slide} {e : LeafGroup → ℝ} {c : Equiv.Perm (Fin r) → ℝ}

theorem _root_.SteinbergForms.Definite.Wang.Slide.Relates.obeys (h : Slide.Relates t e c) (O : Over K S) (adic : SteinbergRankThree.Picard.Adic O.ext.emb) (onto : Function.Surjective O.f)
    (i : Integrable e) {Y : Sheaf Ω G P (Fin r ⊕ Fin r)} {v} (b : Y.IsBundle S.ground v) :
    ∑ π, c π * Y.pair S (.sumCongr (.refl _) π) (fun _ g => Slide.sum t e (O.f g)) = 0 := by
  choose lift onto using onto
  let L (j : Fin r → J) (u : Fin r → LeafGroup) (i) := lift (LeafGroup.toTranslationGroup (u i) * (t (j i)).h⁻¹)
  have := O.tight
  obtain ⟨d, s⟩ := exists_splits b
  obtain ⟨U, u, y⟩ := Y.exists_liesOn
  obtain ⟨w, poly⟩ := Sheaf.exists_reach G (Fin r ⊕ Fin r) (Fin r) v
  obtain ⟨W, large⟩ := ((Over.eventually_relationSolutions O adic onto i h s y u).and
    (eventually_ge_atTop (w ⊔ 1))).exists_forall_of_atTop
  obtain ⟨X, a, big, eq⟩ := exists_weights (Fin r × Fin 2) G.m W
  have mem : (fun (π : _ × _) u => Y.chi S (.sumCongr (.refl _) π.2) (L π.1 u)) ∈ relationSolutions e (c ·.2) := by
    have one (x) (m : x ∈ X) : 
        (fun (π : _ × _) u => (Y.poly S ((pairs π.2).symm · |>.2) (turn (L π.1 u) <| (pairs π.2).symm ·)).eval fun _ => x) ∈ relationSolutions e (c ·.2) := by
      obtain ⟨k, l⟩ := large x (big x m).le
      obtain ⟨T, n⟩ := exists_fresh S (w := fun (_ : Fin r) _ => x) u fun _ _ => one_pos.trans_le (le_sup_right.trans l)
      convert k T n using 3 with π g
      rw [(poly b _ _).1 T n.mem (fun k _ => n.width k ▸ le_sup_left.trans l) (y.mono n.off.subset_compl_right)]; simp only [n.width, L]
    convert sum_mem fun x m => Submodule.smul_mem _ (a x) (one x m) using 1
    ext π g
    simp only [Finset.sum_apply]
    refine .trans (congrArg₂ (Y.euler S) ?_ ?_) (eq _ (poly b _ _).2) <;> ext1 (_ | _) <;> rfl
  refine .trans (Finset.sum_congr rfl fun π _ => ?_) ((Fintype.sum_prod_type_right _).symm.trans mem.2)
  exact (congrArg _ (integral_sum O.f onto (mem.1 ⟨·, π⟩))).trans (Finset.mul_sum ..)

end SteinbergForms.Minors.Modules.TranslatedGraphModules

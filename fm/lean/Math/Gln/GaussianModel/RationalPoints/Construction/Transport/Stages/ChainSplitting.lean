import Gln.GaussianModel.RationalPoints.Construction.Transport.Stages.GeneralFibres

noncomputable section
namespace GaussianFoundations.Points.Construction.Transport
open Filter Finset SlopeInstability Plane
variable {k : Type} [Field k] [Ground k] [Uncountable k] {L : Lin} [World L] [Module k L.M] [Scalars k L]
  [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.Equipped k] [c.spectrum.Growth] {e : c.spectrum.N}
  (S : GaussianMixingBounds.Sheaf k e) (j : Fin S.split.n)

def summand : S.Sub := S.H ((Fintype.equivFin _).symm j)

theorem summand_sup : summand S j ⊔ S.split j = S.split (j + 1) ∧ rk (summand S j) = S.split.rank j := by
  classical
  have : ({a | (Fintype.equivFin S.σ a).1 < j + 1} : Finset _) = insert ((Fintype.equivFin _).symm j) ({a | (Fintype.equivFin S.σ a).1 < j} : Finset _) := by
    ext a
    simp only [mem_insert, mem_filter, mem_univ, true_and, Nat.lt_succ_iff_lt_or_eq, or_comm (a := _ < _)]
    exact or_congr_left (Fin.ext_iff.symm.trans (Equiv.eq_symm_apply _).symm)
  refine ⟨(sup_insert (f := S.H)).symm.trans (congrArg (Finset.sup · S.H) this.symm), eq_sub_of_add_eq ?_⟩
  refine ((congrArg _ (S.H.rk_sup _)).trans ?_).trans (S.H.rk_sup _).symm
  rw [this, sum_insert fun m => (mem_filter.1 m).2.ne (congrArg Fin.val (Equiv.apply_symm_apply ..))]; rfl

theorem summand_inf : summand S j ⊓ S.split j = ⊥ := rk_eq_zero.1 <| by
  have := rk_sup_add_inf (summand S j) (S.split j)
  rw [(summand_sup S j).1, (summand_sup S j).2, Chain.rank] at this; linarith

theorem along_summand (x) : S.V.along ((dirs e _).ev x) (summand S j) = S.split.rank j * (dirs e _).ev x (S.V.chern S.split j) := by
  refine (sum_eq_sum_iff_of_le (s := univ) (f := fun j => S.V.along ((dirs e _).ev x) (summand S j))
    (g := fun j => S.split.rank j.1 * (dirs e _).ev x (S.V.chern S.split j.1)) fun j _ => ?_).1 ?_ j (mem_univ j)
  · have := (S.V.isDegree x).super (a := summand S j) (S.fin_H _) (S.split.isChain.mem j)
    rw [(summand_sup S j).1, summand_inf, (S.V.isDegree x).bot, add_zero] at this
    rw [S.V.mul_chern]; exact le_sub_iff_add_le.2 this
  · refine ((Fintype.equivFin S.σ).symm.sum_comp fun a => S.V.along _ (S.H a)).trans (.trans ?_ ((S.mean_split ((dirs e _).ev x)).symm.trans (sum_range _)))
    simp only [DegreeData.along, S.deg_H, map_smul, smul_eq_mul]

theorem along_eq {X : S.Sub} (h : S.V.Fin X) (x) :
    S.V.along ((dirs e _).ev (.inl x)) X = S.vars.famDeg (S.probe x) X.1 - S.vars.famDeg (S.probe x) S.lo - rk X * S.centre.1 x :=
  congrArg (· - _) (congrArg₂ (· - ·) (Vars.AllFin.ev h (.inl x)) (S.fin_lo.ev (.inl x)))

structure Parted (sites : Set Site) (q : S.I → M k) : Prop where
  on : On sites ((summand S j).1.fibre q)
  fin (x) : S.vars.Fin (S.probe x) ((summand S j).1.fibre q)
  inf : (summand S j).1.fibre q ⊓ (S.split j).1.fibre q = S.lo.fibre q
  sup : (summand S j).1.fibre q ⊔ (S.split j).1.fibre q = (S.split (j + 1)).1.fibre q
  deg (x) : S.vars.deg (S.probe x) ((summand S j).1.fibre q) =
    S.vars.famDeg (S.probe x) (S.split (j + 1)).1 - S.vars.famDeg (S.probe x) (S.split j).1 + S.vars.famDeg (S.probe x) S.lo

theorem general_parted {sites} (o : (On sites : Class L).fam _ (summand S j).1) : ∀ᶠ q in general _, Parted S j sites q := by
  have f : S.V.Fin (summand S j) := S.fin_H _
  filter_upwards [o, general_deg f, Fam.fibre_inf (summand S j).1 (S.split j).1, Fam.fibre_sup (summand S j).1 (S.split j).1] with q o deg inf sup
  refine ⟨o, fun x => (deg.2 x).1, inf.symm.trans (congrArg (·.fibre q) ((congrArg (·.1) (summand_inf S j)).trans S.sheaf.val_bot)),
    sup.symm.trans (congrArg (·.1.fibre q) (summand_sup S j).1), fun x => (deg.2 x).2.trans ?_⟩
  have := along_summand S j (.inl x)
  rw [S.V.mul_chern, along_eq S f, along_eq S (S.split.isChain.mem _), along_eq S (S.split.isChain.mem _), (summand_sup S j).2, Chain.rank] at this
  linarith

end GaussianFoundations.Points.Construction.Transport

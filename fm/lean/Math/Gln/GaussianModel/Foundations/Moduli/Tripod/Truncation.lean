import Gln.GaussianModel.Foundations.Moduli.Tripod.PlaneConstruction
import Gln.GaussianModel.Foundations.Lines.Space.Main

noncomputable section
namespace GaussianFoundations.Moduli.Tripod
open Set Filter Galois
open Lines (Flags Ind Space)
variable {Ω Ω' : Lin} [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω'] {A : Flags Ω} {E : Space Ω} {t a c δ : ℝ}

def Within (X : E.Sub) (F : Finset E.I) : Prop := X.1 ≤ E.bot ⊔ .of Subtype.val (⊤ : Ω.Sub F)

theorem Within.eq {X : E.Sub} {F} (h : Within X F) : E.bot ⊔ .of Subtype.val (X.1.on F) = X.1 := by
  rw [Ind.of_part, inf_comm, ← sup_inf_assoc_of_le _ X.2.1, inf_eq_right.2 h]

theorem Within.excess {X : E.Sub} {F} (h : Within X F) (Y : E.Sub) : X.excess Y = .ofReal (exc (X.1.on F) (Y.1.on F)) :=
  Ind.excess_eq_ofReal_excess_part (h.eq.ge.trans (sup_le_sup_right Y.2.1 _))

theorem eventually_within {X : E.Sub} (h : X.IsSpace) : ∀ᶠ F in atTop, Within X F :=
  let ⟨G, l⟩ := Space.Sub.isSpace_iff.1 h
  (eventually_ge_atTop G).mono fun F k => l.trans (sup_le_sup_left (by simpa using Ind.monotone_of (⊤ : Ind Ω E.I) k) _)

theorem valid_truncate (h : A.IsTripod) (F) : (truncate A F).Valid :=
  ⟨h.unit_pos, fun _ _ l => Ind.part_mono (h.mono l) _, fun _ _ l => Ind.part_mono (h.flag_x.anti l) _, fun _ _ l => Ind.part_mono (h.flag_m.anti l) _,
    fun t => le_inf (le_inf (Ind.part_mono (A.deg t).2.1 _) (Ind.part_mono (A.x t).2.1 _)) (Ind.part_mono (A.m t).2.1 _),
    fun t => le_inf (Ind.part_mono ((le_top (a := A.deg t)).trans (h.flag_x.top le_rfl).ge) _)
      (Ind.part_mono ((le_top (a := A.deg t)).trans (h.flag_m.top le_rfl).ge) _)⟩

theorem step_truncate (F p) : (truncate A F).step p = (A.deg p.1 ⊓ A.x p.2.1 ⊓ A.m p.2.2).1.on F := by simp [truncate, Rough.step]

theorem rk_truncate (h : A.IsTripod) {F} (w : Within (A.deg t) F) (p : 0 ≤ a) (q : 0 ≤ c) :
    exc ((truncate A F).step (t, a, c)) (truncate A F).zero = A.unit * max (t - a - c) 0 := by
  have := congrArg ENNReal.toReal ((Within.excess (le_trans (inf_le_left.trans inf_le_left) w) ⊥).symm.trans (h.rank t p q))
  rw [ENNReal.toReal_ofReal (exc_nonneg ..), ENNReal.toReal_ofReal'] at this
  rwa [step_truncate, mul_max_of_nonneg _ _ h.unit_pos.le, mul_zero]

theorem eventually_near (h : A.IsTripod) (p : 0 < δ) : ∀ᶠ F in atTop, (truncate A F).Near δ :=
  (eventually_within (h.isSpace δ⁻¹)).mono fun F w => ⟨valid_truncate h F, fun t x a y c z => by
    have := rk_truncate h (le_trans (h.mono x.2) w) y.1 z.1; rw [Rough.step] at this; rw [this]; simpa [truncate, h.unit_pos.ne'] using p.le⟩

theorem eventually_full (h : A.IsTripod) (p : 0 ≤ t) : ∀ᶠ F in atTop, exc ((truncate A F).A t) (truncate A F).zero = A.unit * t :=
  (eventually_within (h.isSpace t)).mono fun F w => by simpa [(valid_truncate h F).step_A, p] using rk_truncate h w le_rfl le_rfl

theorem truncate_map (j : SitedFieldEmbedding Ω Ω') (A : Flags Ω) (F : Finset A.space.I) : truncate (A.map j) F = (truncate A F).map (j ·) := by
  have e (X : A.space.Sub) : (X.map j).1.on F = j (X.1.on F) := (congrArg (Ind.on · F) (Space.Sub.val_map j X)).trans (Ind.part_map ..)
  unfold truncate Rough.map; congr 1
  exacts [Ind.part_map .., Flags.unit_map .., funext fun _ => e _, funext fun _ => e _, funext fun _ => e _]

end GaussianFoundations.Moduli.Tripod

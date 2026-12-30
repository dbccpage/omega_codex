import Gln.GaussianModel.SteinbergRankThree.Frames.JetShadows.FrameIndependence
import Gln.GaussianModel.MaassForms.RichFields.Hall

namespace SteinbergRankThree.IsEnergyMinimisingPair
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Jets

variable {Ω : Lin} [Tensor Ω] {G : HaarGroup} {P : Type} [MulAction G P] {ι : Type} [Finite ι] {R : Set Site} {t t' : ℝ}
  {N N' J J' X X' : Ω.Sub ι} {Q : Ω.Sub Unit}

structure IsExcessMinimiser₂ (R : Set Site) (Q : Ω.Sub Unit) (t : ℝ) (N J X : Ω.Sub ι) : Prop where
  on : On R Q
  le : X ≤ N
  off : On Rᶜ X
  min {Y} : Y ≤ N → On Rᶜ Y → exc (X ⊓ Q.pow ι) J - t * rk X ≤ exc (Y ⊓ Q.pow ι) J - t * rk Y

theorem IsExcessMinimiser₂.mono (h : IsExcessMinimiser₂ R Q t N J X) (h' : IsExcessMinimiser₂ R Q t' N' J' X') (n : N ≤ N') (j : N ⊓ Q.pow ι ⊓ J ≤ J') (l : t < t') :
    X ≤ X' := by
  have p := h.min (inf_le_of_left_le h.le) (Class.inf _ h.off h'.off)
  have q := h'.min (sup_le (h.le.trans n) h'.le) (Class.sup _ h.off h'.off)
  rw [inf_inf_distrib_right X X'] at p
  rw [sup_inf_pow (On.indep_compl h.on h.off).symm (On.indep_compl h.on h'.off).symm] at q
  grw [← h.le] at j
  generalize X ⊓ Q.pow ι = a, X' ⊓ Q.pow ι = b at *
  have r : rk (a ⊓ J ⊔ b ⊓ J') ≤ rk ((a ⊔ b) ⊓ J') := rk_mono (by order)
  have s : rk (a ⊓ J ⊓ (b ⊓ J')) ≤ rk (a ⊓ b ⊓ J) := rk_mono (by order)
  simp only [excess_eq_rank_sub_rank_inf₂] at p q
  refine inf_eq_left.1 (eq_of_le_of_rk_le inf_le_left (le_of_mul_le_mul_left ?_ (sub_pos.2 l)))
  linarith [rk_sup_add_inf (a ⊓ J) (b ⊓ J'), rk_sup_add_inf a b, congr(t' * $(rk_sup_add_inf X X'))]

variable [Complete Ω] [IsRich Ω] {S : Surface Ω G P} {v : S.Var} {T : Frame Ω G P} {E : Profile G}

theorem IsExcessMinimiser₂.jets (h : IsExcessMinimiser₂ R Q t N J X) (m : T ∈ v.frames) (f : S.Fits T E) (r : R.Countable) (d : Disjoint R T.sites)
    (q : v.const Q) (n : v.const N) (oN : On (R ∪ T.sites)ᶜ N) (j : v.dom T J) (x : v.dom T X) (lo : 0 ≤ t) (hi : t ≤ rk Q) :
    IsExcessMinimiser₂ R Q t (N ⊓ T.space.pow ι) (v.jets T E J) (N ⊓ v.jets T E X) := by
  have oQ := h.on
  have oT := T.on_space
  have le : N ⊓ v.jets T E X ≤ N ⊓ T.space.pow ι := inf_le_inf_left _ (v.jets_le ..)
  refine ⟨oQ, le, by sites [v.on_jets m f x h.off], fun {Y} y oY => ?_⟩
  have q' : v.dom T (Q.pow ι) := Class.pow _ (v.dom_const q (by sites))
  have k : exc (N ⊓ v.jets T E X ⊓ Q.pow ι) (v.jets T E J) ≤ T.unit * E.area * exc (X ⊓ Q.pow ι) J := by
    rw [← v.excess_jets_jets m f (Class.inf _ x q') j, v.jets_inf m f x q', v.jets_const m f (Class.pow _ q) q'.2, Frame.mark]
    exact excess_mono₃ (by have := v.jets_le T E X; order) le_rfl
  have e := v.excess_inf_space_jets₂ m f x n (by sites)
  rw [excess_of_ge₂ h.le, ← excess_inf_of_le₈ inf_le_left, inf_comm _ N, excess_of_ge₂ le] at e
  suffices T.unit * E.area * (t * (rk N - rk X) + exc (X ⊓ Q.pow ι) J) ≤
      t * (rk (N ⊓ T.space.pow ι) - rk Y) + exc (Y ⊓ Q.pow ι) (v.jets T E J) by linarith [congr(t * $e)]
  refine le_of_forall_pos_le_add fun ε p => ?_
  obtain ⟨δ, p, s⟩ := exists_pos_mul_lt p (T.unit * E.area * (rk N + 1))
  obtain ⟨U, -, u, uY⟩ := On.exists_countable (on_univ Y)
  obtain ⟨V, -, w, wN⟩ := On.exists_countable (on_univ N)
  obtain ⟨W, g, C, c, rfl, i, H, a⟩ := exists_isHall (J := fun _ : Unit => J) v.rich r (T.countable.union (u.union w)) q oQ lo hi p
    fun _ => v.field_le_overfield_const j.1
  obtain ⟨-, J', j', near⟩ := a ()
  clear a
  have og := H.on_sites
  have b := H.near (X := N) (by sites) j' J
  have z := h.min (hallSub_le (S := R) (N := Q) (r := rk g) (J := J)) (hallSub_off (by sites))
  have easy := excess_inf_pow_le_of_le y H.le (by sites) (by sites) (v.jets T E J)
  rw [inf_right_comm, v.excess_inf_space_jets₂ m f j (Class.inf _ n (Class.pow _ c)) (by sites)] at easy
  have l : rk g * (rk N - rk X) + exc (X ⊓ Q.pow ι) J ≤ exc (N ⊓ g.pow ι) J + δ * (rk N + 1) := by unfold hallRank at b; linarith
  linarith [mul_le_mul_of_nonneg_left l (mul_nonneg T.unit_pos.le E.area_nonneg)]

end SteinbergRankThree.IsEnergyMinimisingPair

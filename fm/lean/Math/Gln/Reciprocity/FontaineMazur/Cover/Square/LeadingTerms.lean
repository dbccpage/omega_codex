import Gln.Reciprocity.FontaineMazur.Cover.Square.Defs
import Gln.Reciprocity.FontaineMazur.Cover.FarFibre.Defs
import Gln.Reciprocity.FontaineMazur.Cover.Square.FittingPairs
import Gln.Reciprocity.FontaineMazur.Cover.FarFibre.RiemannRoch
import Gln.Reciprocity.FontaineMazur.Cover.WeakCurve.Basic
import Gln.Reciprocity.FontaineMazur.Ground.Product.LatticesInProducts

noncomputable section

open MeasureTheory Real Set Filter Topology MetricLattice

namespace FontaineMazurTheory.Cover

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {V : Places P law} {E E' T : Bundle Λ} {d d' ε : ℝ} {S : (Pt K → ℝ) → E.Sub} {S' : (Pt K → ℝ) → E'.Sub}
  {F D D' L L' : Pt K → ℝ}

namespace IsWeakCurve

variable (h : IsWeakCurve V d S) (h' : IsWeakCurve V d' S') (t : Tensor E E' T)
include h h'

theorem square_le_sup_farSections (X : Scales ℕ) [X.IsFar] (hD : IsBump D) (hD' : IsBump D') (fits : Fits F D D') :
    X.old (t.square S S' F) ≤
      (X.farTensor t).left (X.farSections S D) ⊔ (X.farTensor t).right (X.farSections S' D') :=
  Scales.BundleLimit.SubLim.le ((X.farLimit T).subLim_constLimit _)
    ((X.farLimit T).sup ((X.tensorLimit_farTensor t).left (h.subLim_farSections X hD.isDivisor))
      ((X.tensorLimit_farTensor t).right (h'.subLim_farSections X hD'.isDivisor)))
    (.of_forall fun _ => square_le (hD.left _) (hD'.left _) (fits.left _))

omit h' in
theorem relVal_add_add_le (hL : IsDivisor L) (hD : IsDivisor D) (hD' : IsDivisor D') (le : D ≤ D')
    (near : deg D' - d * ε ≤ deg D) : relVal (S (L + D)) (S (L + D')) ≤ ε := by
  have := h.relVal_add_le (hL.add hD) (hD'.sub hD le)
  rw [add_add_sub_cancel, hD'.deg_sub hD] at this
  exact le_of_mul_le_mul_left (by linarith) h.pos

theorem square_inf_le (hD : IsBump D) (hD' : IsBump D') (fits : Fits F D D') (hL : IsDivisor L) (hL' : IsDivisor L') :
    t.square S S' F ⊓ (t.left (S L) ⊓ t.right (S' L')) ≤ t.left (S (L + D)) ⊔ t.right (S' (L' + D')) := by
  obtain ⟨X, _, _⟩ := law.exists_along
  refine relVal_nonpos_iff.1 (le_of_forall_gt_imp_ge_of_dense fun ε pos => ?_)
  obtain ⟨A, hA, le, near, η, hη, room⟩ := Square.exists_below hD (mul_pos h.pos (half_pos pos))
  obtain ⟨A', hA', le', near', η', hη', room'⟩ := Square.exists_below hD' (mul_pos h'.pos (half_pos pos))
  obtain ⟨θ, hθ, red, red'⟩ := (eventually_mem_nhdsWithin.and ((h.eventually_red_inf_farSections_le_image X hA.isDivisor hD hη room).and
    (h'.eventually_red_inf_farSections_le_image X hA'.isDivisor hD' hη' room'))).exists
  have hδ := X.ballDepth_pos V 1 hθ
  have key : t.square S S' F ⊓ (t.left (S L) ⊓ t.right (S' L')) ≤ t.left (S (L + A)) ⊔ t.right (S' (L' + A')) := by
    refine (X.farLimit T).le_of_red_eq_red_const_le hδ ?_
    have := (X.farTensor t).red_sup_le hδ.le (red L hL 1 _ le_rfl) (red' L' hL' 1 _ le_rfl)
    rw [left_one, left_one, ← X.farSubspace_left, ← X.farSubspace_right, ← SupHomClass.map_sup] at this
    refine le_trans (Bundle.Sub.cut_mono_left ?_ _ _) this
    rw [InfHomClass.map_inf, InfHomClass.map_inf, X.farSubspace_left, X.farSubspace_right, inf_comm]
    refine (inf_le_inf_left _ (h.square_le_sup_farSections h' t X hD hD' fits)).trans ?_
    rw [Tensor.inf_inf_sup]
    exact sup_le_sup inf_le_left inf_le_right
  have := relVal_inf_add_relVal_sup_le (t.left (S (L + A))) (t.left (S (L + D))) (t.right (S' (L' + A'))) (t.right (S' (L' + D')))
  rw [t.relVal_left, t.relVal_right, h.dim_eq, h'.dim_eq] at this
  refine (relVal_mono key le_rfl).trans (((le_add_of_nonneg_left (relVal_nonneg ..)).trans this).trans ?_)
  linarith [h.relVal_add_add_le hL hA.isDivisor hD.isDivisor le near, h'.relVal_add_add_le hL' hA'.isDivisor hD'.isDivisor le' near']

theorem exists_relVal_square_le (hF : IsBump F) (pos : 0 < ε) : ∃ θ > 0, ∀ x ψ, IsBump ψ → (∀ y, ψ y ≤ θ) →
    (∀ y, ψ y ≠ 0 → dist y x ≤ θ) → ∀ L L', IsDivisor L → IsDivisor L' →
      relVal (t.square S S' F ⊓ (t.left (S L) ⊓ t.right (S' L')))
        (t.left (S (L + ψ)) ⊔ t.right (S' (L' + left x F))) ≤ ε * deg ψ := by
  obtain ⟨F', hF', le, near, θ, hθ, fits⟩ := hF.exists_fits (mul_pos h'.pos (mul_pos pos h.pos))
  refine ⟨θ, hθ, fun x ψ hψ low close L L' hL hL' => ?_⟩
  have key := le_inf (inf_le_right.trans inf_le_left) (h.square_inf_le h' t hψ (hF'.left x) (fits x ψ low close) hL hL')
  refine (relVal_mono key le_rfl).trans ?_
  rw [t.left_inf_sup, sup_comm, relVal_sup_eq_of_le (le_sup_of_le_left (t.left_mono inf_le_right)), t.relVal_inf_sup]
  have := h'.relVal_add_add_le (ε := ε * d) hL' (hF'.left x).isDivisor (hF.left x).isDivisor (left_mono x le)
    (by rwa [deg_left, deg_left])
  nlinarith [h.relVal_add_le hL hψ.isDivisor, relVal_nonneg (S L) (S (L + ψ))]

theorem exists_val_square_inf_le (hF : IsBump F) (hL : IsDivisor L) (hL' : IsDivisor L') {r : ℝ} (hr : 0 ≤ r) (pos : 0 < ε) :
    ∃ N, IsDivisor N ∧ deg N = deg L + r ∧ d * d' * val (t.square S S' F ⊓ (t.left (S L) ⊓ t.right (S' L'))) ≤
      d * d' * val (t.square S S' F ⊓ (t.left (S N) ⊓ t.right (S' L'))) + r * (max (d' - deg L' - deg F) 0 + ε) := by
  obtain ⟨F', hF', -, near, θ, hθ, fits⟩ := hF.exists_fits pos
  obtain ⟨n, ψ, hψ, rfl, low, close⟩ := Square.exists_part K hθ hr
  have fibre : d' * val (S' (L' + F')) ≤ max (d' - deg L' - deg F) 0 + ε := by
    rw [h'.val_eq (hL'.add hF'.isDivisor), hL'.deg_add hF'.isDivisor]; grind
  clear hr
  induction n with
  | zero => exact ⟨L, hL, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨N, hN, e, le⟩ := ih
    refine ⟨N + ψ, hN.add hψ.isDivisor, by rw [hN.deg_add hψ.isDivisor, e]; push_cast; ring, ?_⟩
    have step := t.relVal_le_of_le_sup (inf_le_right.trans inf_le_left)
      (h.square_inf_le h' t hψ hF' (left_one F' ▸ fits 1 ψ low close) hN hL')
    rw [relVal, inf_assoc, inf_right_comm, inf_eq_right.2 (t.left_mono (h.add_le_left hN hψ.isDivisor))] at step
    have := mul_le_mul (h.relVal_add_le hN hψ.isDivisor) fibre
      (mul_nonneg h'.pos.le (CompleteMetricLattice.val_nonneg _)) hψ.isDivisor.deg_nonneg
    push_cast
    linarith [mul_le_mul_of_nonneg_left step (mul_pos h.pos h'.pos).le]

theorem val_square_inf_le (hF : IsBump F) (hL : IsDivisor L) (hL' : IsDivisor L') :
    d * d' * val (t.square S S' F ⊓ (t.left (S L) ⊓ t.right (S' L'))) ≤
      max (d - deg L - wt F) 0 * max (d' - deg L' - deg F) 0 := by
  refine le_of_forall_pos_le_add fun η pos => ?_
  obtain ⟨ε, pos, small⟩ := exists_pos_mul_lt pos (max (d - deg L - wt F) 0 + d')
  obtain ⟨N, hN, e, le⟩ := h.exists_val_square_inf_le h' t hF hL hL' (le_max_right (d - deg L - wt F) 0) pos
  obtain ⟨N', hN', e', le'⟩ := h'.exists_val_square_inf_le h t.swap hF.reflect hL' hN h'.pos.le pos
  have zero : S' N' = ⊥ := CompleteMetricLattice.eq_bot_of_val_nonpos
    (nonpos_of_mul_nonpos_right (by rw [h'.val_eq hN']; exact max_le (by linarith [hL'.deg_nonneg]) le_rfl) h'.pos)
  rw [Tensor.square_swap, zero, deg_reflect, max_eq_right (by linarith [le_max_left (d - deg L - wt F) 0])] at le'
  simp only [BotHomClass.map_bot, bot_inf_eq, inf_bot_eq, Bundle.val_bot, Tensor.swap_left, Tensor.swap_right, inf_comm (t.right _)] at le'
  linarith

end IsWeakCurve

end FontaineMazurTheory.Cover

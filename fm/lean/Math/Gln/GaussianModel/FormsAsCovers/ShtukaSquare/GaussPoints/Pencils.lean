import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.GaussPoints.Cells
import Gln.GaussianModel.AllRanks.Heights.Size

noncomputable section
namespace FormsAsCovers.Blur.Gauss
open Grand GaussianFoundations GaussianFoundations.Galois Maass Finset Filter
open GaussianFoundations.Motives (Qbar)

variable {ι σ : Type} [Finite ι] [Finite σ] {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {q D N δ H h ε : ℝ} {T : Set Site}

theorem IsPencil.of_size {Z : Qbar → L.Sub σ} {Y} (m : (line W).Member T H h Z Y) (c : T.Countable) (R : L.Sub (σ ⊕ ι))
    (size : HasSize (((line W).emb R).relImage Y) (q * D) ε) (rank : |corank₃ (((line W).emb R).relImage Y) - q| ≤ ε) (e0 : 0 < ε) (h0 : 0 < h) (D0 : 0 < D)
    (small : 3 * ε ≤ q * δ ^ 2) (many : 2 * H * h ≤ ε ^ 2 * N) (deep : D * h ≤ ε * N) : IsPencil W q D N δ fun c => R.relImage (Z c) := by
  obtain ⟨Y', b, ht', near⟩ := size
  obtain ⟨S, c', on⟩ := exists_on R
  have N0 : 0 < N := pos_of_mul_pos_right ((mul_pos D0 h0).trans_le deep) e0.le
  have t : 0 < ε / h := by positivity
  let B := {c | ε < (red ((ε / h) • (line W).div c)).relLoss ((line W).emb R) Y}
  have few (s : Finset Qbar) (l : ↑s ⊆ B) : #s ≤ N := by
    have sum (X : L.Sub σ) : ∑ c ∈ s, ε / h * (red ((ε / h) • (line W).div c)).loss Y ((line W).emb X) ≤ H := by
      have := sum_loss_le (S := s) (fun c _ => ((line W).posDiv c t).nonneg) (((line W).disjoint_smul t.le).set_pairwise _) m.bdl ((line W).neutral X).1
      rw [((line W).neutral X).2, add_zero] at this
      simpa only [map_smul, (line W).divisorDegree_div, smul_eq_mul, mul_one] using this.trans m.ht_le
    have := add_le_add (sum (R.map .fst)) (sum (R.comap .inl))
    grw [← sum_add_distrib, ← card_nsmul_le_sum _ _ (ε / h * ε) fun c k => ?_, nsmul_eq_mul] at this
    · exact le_of_mul_le_mul_left (by field_simp at this; linarith) (sq_pos_of_pos e0)
    rw [← mul_add]; gcongr
    refine (l k).le.trans ((Spec.relLoss_le ..).trans ?_)
    simp only [Spec.mapLoss, ← red_map _ ((line W).neutral R), Spec.rk_eq, Hom.map_map, Hom.map_comap]; linarith
  have fin : B.Finite := Set.not_infinite.1 fun i => let ⟨s, l, e⟩ := i.exists_subset_card_eq (⌊N⌋₊ + 1); (few s l).not_gt (by simpa [e] using Nat.lt_floor_add_one N)
  refine ⟨T ∪ S, Y', fin.toFinset, c.union c', fun c => by sites [m.on_value c], b, ht', ?_, few _ (by simp), fun c out => ?_⟩
  · have := (abs_rk_sub_le ..).trans near
    simp only [corank₃, abs_le] at this rank ⊢; constructor <;> linarith
  have z : 0 < D / N := by positivity
  have mono := loss_red_anti (U := (line W).div c) ⟨(line W).div_nonneg c, by simp⟩ z ((div_le_div_iff₀ N0 h0).2 deep) Y' ((line W).emb (R.relImage (Z c)))
  rw [loss_red_eq ((line W).posDiv c z), loss_red_eq ((line W).posDiv c t), div_le_div_iff_of_pos_right two_pos, sub_le_sub_iff_left] at mono
  have zero : (red ((ε / h) • (line W).div c)).relLoss ((line W).emb R) ((line W).emb (Z c)) ≤ 0 := (Spec.relLoss_le ..).trans (by
    have e X : (red ((ε / h) • (line W).div c)).loss ((line W).emb (Z c)) ((line W).emb X) = 0 := by
      rw [← Spec.dist_sup_eq_loss, red_sup ((line W).neutral _) ((line W).neutral _), dist_self]
    simp only [Spec.mapLoss, ← red_map _ ((line W).neutral R), Spec.rk_eq, ← Hom.map_map, ← Hom.map_comap, e]; simp)
  have out : dist _ _ ≤ ε := not_lt.1 (mt fin.mem_toFinset.2 out)
  grw [mono, distAt_eq ((line W).posDiv c t), Hom.map_relImage, dist_le_zero.1 zero, dist_triangle _ ((red _ ((line W).emb R)).relImage (red _ Y)),
    dist_triangle _ (red _ (((line W).emb R).relImage Y)), out, Spec.dist_le, near, dist_relImage, dist_self, m.dist_le c t, mul_div_cancel₀ _ h0.ne']
  linarith

end FormsAsCovers.Blur.Gauss

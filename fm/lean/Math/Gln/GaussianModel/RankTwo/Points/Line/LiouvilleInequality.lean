import Gln.GaussianModel.RankTwo.Points.Line.AgreementPlaces
import Gln.GaussianModel.Foundations.Sheaves.Reduction.Main

noncomputable section
namespace RankTwoForms.Points.Line
open GaussianFoundations Maass Lattices Planes Filter Topology Real Finset
open GaussianFoundations.Motives (Qbar)
variable {τ : Scale} {L : Lin} [World L] (W : AllFields τ L) {ι κ α : Type} [Finite ι] [Finite κ] {U : L.Div} {θ γ : ℝ}

section
variable (V : L.Div) (f : Mat ι κ) (X X' : L.Sub ι)

def loss : ℝ := rk (X.map f) - rk ((red V X).map f)

theorem loss_eq_map : loss V f X = dist ((red V X).map f) (red V (X.map f)) := by rw [dist_of_le ((red V).map_le X f), (red V).rk_eq, loss]

theorem loss_eq_ker : loss V f X = dist (red V (X ⊓ .ker f)) (red V X ⊓ .ker f) := by
  rw [dist_of_le (by simpa using Reduction.inf_comap_le (red V) (X := X) (Y := ⊥) (f := f)), (red V).rk_eq, loss]
  linarith [rk_exact f X, rk_exact f (red V X), (red V).rk_eq X]

theorem loss_nonneg : 0 ≤ loss V f X := loss_eq_map V f X ▸ dist_nonneg

theorem loss_le : loss V f X ≤ Nat.card κ := (sub_le_self _ (rk_nonneg _)).trans (rk_le_card _)

theorem loss_prod : loss V (.fst + .snd) (X.prod X') = exc X X' - exc (red V X) (red V X') := by
  simp [loss, ← Lin.Sub.sup_eq_map, exc]

theorem rk_map_le_dist {L : Lin} [Ranked L] (X X' : L.Sub ι) : rk (X.map f) ≤ rk (X'.map f) + dist X X' := by
  grw [rk_le_rk_add_excess _ (X'.map f), excess_map_le₃, excess_le_dist₂]

end

theorem smul_inf_smul_eq_zero {V V' : L.Div} {a b : ℝ} (p : 0 ≤ a) (q : 0 ≤ b) (d : V ⊓ V' = 0) : a • V ⊓ b • V' = 0 := by
  ext x
  obtain ⟨e, l⟩ | ⟨e, l⟩ := min_eq_iff.1 (show min (V.1 x) (V'.1 x) = 0 from congrArg (·.1 x) d) <;> rw [e] at l <;> simp [e] <;> positivity

theorem posDiv_meet (z) (p : 0 < θ) : ∀ᶠ ζ in atTop, PosDiv (θ • meet W z ζ) := (modulus_meet W z).mono fun _ m => m.toPosDiv.smul p

variable {S : Finset α} {c : α → Qbar}

theorem sum_loss (i : Set.InjOn c S) {θ : α → ℝ} (p : ∀ j ∈ S, 0 ≤ θ j) (f : Mat ι κ) (g : 0 < γ) : ∀ᶠ ζ : ℕ in atTop, ∀ X, Bdl X →
    (∑ j ∈ S, θ j * loss (θ j • meet W (c j) ζ) f X - γ) * log ζ ≤ ht X - ht (X ⊓ .ker f) - ht (X.map f) := by
  obtain ⟨U, d, u⟩ := ((pairwise_part W i).and (eventually_ge_atTop 0)).exists
  choose C h using fun j => abs_degree_meet_sub_log_le W (c j)
  filter_upwards [d, S.eventually_all.2 fun j _ => h j, eventually_le_log (∑ j ∈ S, θ j * ((C j + ddeg U) * Nat.card κ)) g] with ζ d h l X b
  set V := fun j => θ j • part W (c j) U ζ
  have v j (m : j ∈ S) : 0 ≤ V j := smul_nonneg (p j m) (part_nonneg W)
  have k := lenAt_liouville f (∑ j ∈ S, V j) b
  rw [lenAt_sum f X v fun j m k m' n => smul_inf_smul_eq_zero (p j m) (p k m') (d m m' n), map_sum, sum_mul, ← sum_sub_distrib] at k
  suffices ∀ j ∈ S, θ j * loss (θ j • meet W (c j) ζ) f X * log ζ ≤ ddeg (V j) * rk (X.map f) - lenAt (V j) f X + θ j * ((C j + ddeg U) * Nat.card κ) by
    have := sum_le_sum this
    rw [sum_add_distrib, ← sum_mul] at this; linarith
  intro j m
  have p := p j m
  have a := lenAt_mono f X (smul_le_smul_of_nonneg_left (part_le W (z := c j) (ζ := ζ) u) p)
  rw [← mul_rk_map_red (smul_nonneg p (meet_nonneg W))] at a
  set e := loss (θ j • meet W (c j) ζ) f X
  have : e * (log ζ - ddeg (meet W (c j) ζ)) + (ddeg (meet W (c j) ζ) - ddeg (part W (c j) U ζ)) * rk (X.map f) ≤ Nat.card κ * C j + ddeg U * Nat.card κ := by
    have := (abs_nonneg _).trans (h j m)
    have := divisor_degree_nonneg u
    have : 0 ≤ e := loss_nonneg ..
    grw [(abs_sub_le_iff.1 (h j m)).2, sub_le_comm.1 (le_divisorDegree_part W), rk_le_card, show e ≤ _ from loss_le ..]
    exact rk_nonneg _
  have := mul_le_mul_of_nonneg_left this p
  simp only [V, e, loss, map_smul, smul_eq_mul] at a this ⊢; linarith

theorem sum_exc_mul_log_le_ht (i : Set.InjOn c S) {θ : α → ℝ} (p : ∀ j ∈ S, 0 ≤ θ j) (g : 0 < γ) : ∀ᶠ ζ : ℕ in atTop, ∀ X X' : L.Sub ι, Bdl X → Bdl X' →
    (∑ j ∈ S, θ j * (exc X X' - exc (red (θ j • meet W (c j) ζ) X) (red _ X')) - γ) * log ζ ≤ ht X + ht X' - ht (X ⊓ X') - ht (X ⊔ X') := by
  filter_upwards [sum_loss W i p (.fst + .snd : Mat (ι ⊕ ι) ι) g] with ζ h X X' b b'
  have h := h _ (Bdl.prod b b')
  have k := ht_map_le .fst (show Bdl (X.prod X' ⊓ .ker ((1 : Mat ι ι).comp .fst + .snd)) by in_class)
  rw [Lin.Sub.map_fst_fibre, show (Lin.Sub.ker ((1 : Mat ι ι).comp .fst + .snd) : L.Sub _) = .ker (.fst + .snd) by ext; simp] at k
  simp only [loss_prod, ht_prod b b', ← Lin.Sub.sup_eq_map, Lin.Sub.comap_one] at h k; linarith

theorem eventually_loss (z) (p : 0 < θ) (f : Mat ι κ) (X) (g : 0 < γ) : ∀ᶠ ζ in atTop, loss (θ • meet W z ζ) f X ≤ γ := by
  obtain ⟨X', b, d⟩ := Degrees.dense.exists_dist_lt X (show 0 < γ / 4 by positivity)
  have g' : 0 < θ * (γ / 4) := by positivity
  filter_upwards [sum_loss W (S := {z}) (Set.injOn_id _) (fun _ _ => p.le) f g', eventually_le_log (ht X') g', tendsto_log.eventually_gt_atTop 0] with ζ h l o
  have h := h X' b
  have : loss (θ • meet W z ζ) f X' ≤ γ / 2 := le_of_mul_le_mul_left (a := θ * log ζ) (by
    simp only [sum_singleton, id] at h
    linarith [ht_nonneg (Bdl.map (f := f) b), ht_nonneg (Bdl.inf b (Bdl.comap (f := f) Bdl.bot))]) (by positivity)
  unfold loss at *
  linarith [rk_map_le_dist f X X', rk_map_le_dist f (red (θ • meet W z ζ) X') (red _ X), (red (θ • meet W z ζ)).dist_le X' X, dist_comm X X']

theorem eventually_exc_le_exc_red (z) (p : 0 < θ) (X X' : L.Sub ι) (g : 0 < γ) : ∀ᶠ ζ in atTop, exc X X' ≤ exc (red (θ • meet W z ζ) X) (red _ X') + γ :=
  (eventually_loss W z p (.fst + .snd) (X.prod X') g).mono fun _ h => by rw [loss_prod] at h; linarith

theorem distAt_meet_le (z) (u : 0 ≤ U) (p : 0 < θ) (g : 0 < γ) :
    ∀ᶠ ζ in atTop, ∀ X X' : L.Sub Unit, distAt (θ • meet W z ζ) X X' ≤ distAt (θ • part W z U ζ) X X' + γ := by
  filter_upwards [modulus_part W z u, posDiv_meet W z p, ((tendsto_divisorDegree_part W z U).const_mul_atTop g).eventually_ge_atTop (ddeg U)] with ζ m o l X X'
  have le := part_le W (z := z) (ζ := ζ) u
  have k := lenAt_sub_le (.fst + .snd) (X.prod X') (smul_nonneg p.le m.nonneg) (smul_le_smul_of_nonneg_left le p.le)
  have a := mul_distAt X X' (smul_nonneg p.le m.nonneg)
  have b := mul_distAt X X' o.nonneg
  have d : (ddeg (meet W z ζ) - ddeg (part W z U ζ)) * (2 * rk (X ⊔ X') - rk X - rk X' - distAt (θ • meet W z ζ) X X') ≤ γ * ddeg (part W z U ζ) :=
    (mul_le_of_le_one_right (sub_nonneg.2 (divisor_degree_mono le)) (by linarith [distAt_nonneg o X X', rk_sup_le X X', rk_le_one (X ⊔ X')])).trans
      ((sub_le_comm.1 (le_divisorDegree_part W)).trans l)
  simp only [map_smul, smul_eq_mul, ← Lin.Sub.sup_eq_map] at k a b
  exact le_of_mul_le_mul_left (by linarith [mul_le_mul_of_nonneg_left d p.le]) (mul_pos p m.pos)

end RankTwoForms.Points.Line

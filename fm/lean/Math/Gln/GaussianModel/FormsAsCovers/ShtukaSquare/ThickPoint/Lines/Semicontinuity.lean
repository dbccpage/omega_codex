import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.GaussPoints.RiemannInequality

noncomputable section

namespace FormsAsCovers.Blur.Thick.Lines
open Grand GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms.Planes Finset Filter Topology FormsAsCovers.Blur.Gauss

variable {ι σ α P : Type} [Finite ι] [Finite σ] {L : Lin} [World L] {Λ : Pencil.Line L P} {H h θ ε κ : ℝ} {T : Set Site}

def counts {K : Lin} [Ranked K] (R : K.Sub (σ ⊕ ι)) (X : K.Sub σ) : ℝ := rk (X ⊓ R.map .fst) + rk (X ⊓ R.comap .inl)

theorem tendsto_loss {X Y : Λ.Ω.Sub ι} (a : Bdl X) (b : Bdl Y) (t : 0 < θ) : Tendsto (fun c => (red (θ • Λ.div c)).loss X Y) cofinite (𝓝 0) :=
  Summable.tendsto_cofinite_zero <| summable_of_sum_le (c := (ht X + ht Y) / θ) (fun _ => Spec.loss_nonneg ..) fun s => by
    have := sum_loss_le (S := s) (fun c _ => (Λ.posDiv c t).nonneg) ((Λ.disjoint_smul t.le).set_pairwise _) a b
    rw [le_div_iff₀' t, mul_sum]; simpa only [map_smul, Λ.divisorDegree_div, smul_eq_mul, mul_one] using this

theorem loss_emb (V) (X Y : L.Sub ι) : (red V).loss (Λ.emb X) (Λ.emb Y) = 0 := by rw [← Spec.dist_sup_eq_loss, red_sup (Λ.neutral _) (Λ.neutral _), dist_self]

theorem tendsto_excess_inf {Y : α → Λ.Ω.Sub ι} (b : ∀ a, Bdl (Y a)) (t : 0 < θ) (S : Finset α) :
    Bdl (S.inf Y) ∧ Tendsto (fun c => exc (S.inf fun a => red (θ • Λ.div c) (Y a)) (red _ (S.inf Y))) cofinite (𝓝 0) := by
  induction S using Finset.cons_induction with
  | empty => exact ⟨Class.top _, tendsto_const_nhds.congr (by simp)⟩
  | cons a S _ ih =>
    simp only [inf_cons]
    refine ⟨Class.inf _ (b a) ih.1, squeeze_zero (fun _ => exc_nonneg ..) (fun c => ?_) (by simpa only [add_zero] using ih.2.add (tendsto_loss (b a) ih.1 t))⟩
    grw [excess_triangle₄ _ (red _ (Y a) ⊓ red _ (S.inf Y)), excess_inf_inf, excess_self₃, zero_add, ← Spec.dist_inf_eq_loss]
    gcongr; first | exact excess_le_dist₂ .. | exact (excess_le_dist₂ ..).trans_eq (dist_comm ..)

theorem corank_le_corank_add_excess {K : Lin} [Ranked K] (X Y : K.Sub ι) : Gauss.corank₃ Y ≤ Gauss.corank₃ X + exc X Y := by simpa only [Gauss.corank_eq_exc_top] using excess_triangle₄ ⊤ X Y

theorem corank_finset_inf_le {K K' : Lin} [Ranked K] [Ranked K'] (φ : Spec K K') (S : Finset α) (X Y : α → K.Sub ι) :
    Gauss.corank₃ (S.inf Y) ≤ Gauss.corank₃ (S.inf X) + (∑ a ∈ S, dist (φ (X a)) (φ (Y a)) + exc (S.inf fun a => φ (Y a)) (φ (S.inf Y))) := by
  have := corank_le_corank_add_excess (φ (S.inf X)) (φ (S.inf Y))
  grw [excess_triangle₄ _ (S.inf fun a => φ (Y a)), Gauss.excess_finsetInf_le₃, sum_le_sum fun a m => (excess_mono₃ (φ.mono (Finset.inf_le m)) le_rfl).trans (excess_le_dist₂ ..)] at this
  simpa only [Gauss.corank₃, Spec.rk_eq] using this

variable {Z : P → L.Sub σ} {Y : Λ.Ω.Sub σ} (R : L.Sub (σ ⊕ ι))

theorem dist_image_le (m : Λ.Member T H h Z Y) (t : 0 < θ) (c) :
    distAt (θ • Λ.div c) ((Λ.emb R).relImage Y) (Λ.emb (R.relImage (Z c))) ≤ counts R (Z c) - counts (Λ.emb R) Y + 3 * h * θ := by
  have rel (X) : (red (θ • Λ.div c)).relLoss (Λ.emb R) X ≤ (red (θ • Λ.div c)).loss X (Λ.emb (R.map .fst)) + (red (θ • Λ.div c)).loss X (Λ.emb (R.comap .inl)) :=
    (Spec.relLoss_le ..).trans (by simp only [Spec.mapLoss, ← red_map _ (Λ.neutral R), Spec.rk_eq, Hom.map_map, Hom.map_comap]; linarith)
  have zero := rel (Λ.emb (Z c))
  rw [loss_emb, loss_emb, add_zero] at zero
  have out : dist _ _ ≤ _ := rel Y
  grw [distAt_eq (Λ.posDiv c t), Hom.map_relImage, dist_le_zero.1 zero, dist_triangle _ ((red _ (Λ.emb R)).relImage (red _ Y)), out, dist_relImage, dist_self, m.dist_le c t]
  have a := le_of_abs_le (m.abs_count_le (R.map .fst) c t); have b := le_of_abs_le (m.abs_count_le (R.comap .inl) c t)
  simp only [counts, ← Hom.map_map, ← Hom.map_comap]; linarith

theorem eventually_counts_le (m : Λ.Member T H h Z Y) (p : 0 < ε) : ∀ᶠ c in cofinite, counts R (Z c) ≤ counts (Λ.emb R) Y + ε := by
  obtain ⟨θ, t, l⟩ := exists_pos_mul_lt (half_pos (half_pos p)) h
  have small C := (tendsto_loss m.bdl (Λ.neutral C).1 t).eventually_le_const (half_pos (half_pos p))
  filter_upwards [small (R.map .fst), small (R.comap .inl)] with c x y
  have a := neg_le_of_abs_le (m.abs_count_le (R.map .fst) c t); have b := neg_le_of_abs_le (m.abs_count_le (R.comap .inl) c t)
  simp only [counts, ← Hom.map_map, ← Hom.map_comap]; linarith

theorem eventually_joint {Z : α → P → L.Sub σ} (m : ∀ a, ∃ Y, Λ.Member T H h (Z a) Y) (on : On T R) {K : α → L.Sub Unit} (off : ∀ a, On Tᶜ (K a)) (rank : ∀ a, 1 - rk (K a) = κ)
    (k0 : 0 ≤ κ) (S : Finset α) (c₀) (p : 0 < ε) : ∀ᶠ c in cofinite, Gauss.corank₃ (S.inf fun a => R.relImage (Z a c₀) ⊔ (K a).pow ι) - κ * ∑ a ∈ S, counts R (Z a c₀) <
      Gauss.corank₃ (S.inf fun a => R.relImage (Z a c) ⊔ (K a).pow ι) - κ * ∑ a ∈ S, counts R (Z a c) + ε := by
  choose Y m using m
  obtain ⟨θ, t, l⟩ := exists_pos_mul_lt p (1 + κ * #S * (6 * h + 2))
  let G a := (Λ.emb R).relImage (Y a) ⊔ (Λ.emb (K a)).pow ι
  have near c a : dist (red (θ • Λ.div c) (G a)) (red _ (Λ.emb (R.relImage (Z a c) ⊔ (K a).pow ι))) ≤ κ * (counts R (Z a c) - counts (Λ.emb R) (Y a) + 3 * h * θ) := by
    have := Λ.emb.on (off a); have := Λ.emb.on on; have := (m a).on
    have := Λ.emb.on (show On T (R.relImage (Z a c)) by sites [(m a).on_value c])
    rw [Hom.map_sup, Lax.map_pow]
    grw [dist_red_sup_le (Λ.posDiv c t) (by sites) (by sites), Emb.rk_eq, rank, dist_image_le R (m a) t]
  have emb (X : α → L.Sub ι) (S : Finset α) : (S.inf fun a => Λ.emb (X a)) = Λ.emb (S.inf X) := by
    induction S using Finset.cons_induction with
    | empty => simp
    | cons a S _ ih => rw [inf_cons, ih, inf_cons, Hom.map_inf]
  have flat (X : α → L.Sub ι) (S : Finset α) : (S.inf fun a => red (θ • Λ.div c₀) (Λ.emb (X a))) = red _ (Λ.emb (S.inf X)) := by
    induction S using Finset.cons_induction with
    | empty => simp
    | cons a S _ ih => rw [inf_cons, ih, inf_cons, Hom.map_inf]; first | rw [← dist_eq_zero, Spec.dist_inf_eq_loss, loss_emb] | rw [eq_comm, ← dist_eq_zero, Spec.dist_inf_eq_loss, loss_emb]
  have first := corank_finset_inf_le (red (θ • Λ.div c₀)) S G fun a => Λ.emb (R.relImage (Z a c₀) ⊔ (K a).pow ι)
  grw [sum_le_sum fun a _ => near c₀ a, flat, emb, excess_self₃] at first
  filter_upwards [(tendsto_excess_inf (Y := G) (fun a => Class.sup _ (Class.relImage _ (Λ.neutral R).1 (m a).bdl) (Class.pow _ (Λ.neutral _).1)) t S).2.eventually_le_const t,
    S.eventually_all.2 fun a _ => eventually_counts_le R (m a) t] with c small low
  have second := corank_finset_inf_le (red (θ • Λ.div c)) S (fun a => Λ.emb (R.relImage (Z a c) ⊔ (K a).pow ι)) G
  grw [sum_le_sum fun a _ => (dist_comm ..).trans_le (near c a), small, emb] at second
  replace low := mul_le_mul_of_nonneg_left (sum_le_sum low) k0
  simp only [Gauss.corank₃, Emb.rk_eq, ← mul_sum, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul] at first second low ⊢
  linarith

end FormsAsCovers.Blur.Thick.Lines

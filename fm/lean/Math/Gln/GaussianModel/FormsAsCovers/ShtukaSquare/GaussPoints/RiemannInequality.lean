import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.GaussPoints.Line

noncomputable section
namespace FormsAsCovers.Blur.Gauss
open Grand GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms.Planes Filter Topology Finset Lin.Sub
open GaussianFoundations.Motives (Qbar)

variable {ι α : Type} [Finite ι]

section
variable {K : Lin} [Ranked K]

def corank₃ (X : K.Sub ι) : ℝ := Nat.card ι - rk X

theorem corank_nonneg₃ (X : K.Sub ι) : 0 ≤ corank₃ X := sub_nonneg.2 (rk_le_card X)
theorem corank_eq_exc_top (X : K.Sub ι) : corank₃ X = exc ⊤ X := by simp [corank₃, exc]
@[gcongr] theorem corank_anti₂ {X Y : K.Sub ι} (l : Y ≤ X) : corank₃ X ≤ corank₃ Y := sub_le_sub_left (rk_mono l) _

theorem rk_sup_eq (X Y : K.Sub ι) : rk (X ⊔ Y) = rk X + rk Y - rk (X ⊓ Y) := by have := excess_eq_rank_sub_rank_inf₂ X Y; rw [exc] at this; linarith

theorem excess_finsetInf_le₃ (X : K.Sub ι) (S : Finset α) (Y : α → K.Sub ι) : exc X (S.inf Y) ≤ ∑ a ∈ S, exc X (Y a) := by
  induction S using Finset.cons_induction with
  | empty => simp [exc]
  | cons a S _ ih => grw [inf_cons, sum_cons, excess_inf_le₂, ih]

theorem dist_sup_add_inf (X Y Z : K.Sub ι) : dist (X ⊔ Z) (Y ⊔ Z) + dist (X ⊓ Z) (Y ⊓ Z) ≤ dist X Y := by
  have d (X Y : K.Sub ι) : dist X Y = 2 * rk (X ⊔ Y) - rk X - rk Y := by rw [dist_eq_excess_add_excess, exc, exc, sup_comm Y]; ring
  rw [d, d, d, ← sup_sup_distrib_right]
  linarith [rk_sup_eq X Z, rk_sup_eq Y Z, rk_sup_eq (X ⊔ Y) Z, rk_mono (show X ⊓ Z ⊔ Y ⊓ Z ≤ (X ⊔ Y) ⊓ Z by order)]

end

theorem corank_sup_pow {K : Lin} [Tensor K] {X : K.Sub ι} {C : K.Sub Unit} (i : Indep X C) : corank₃ (X ⊔ C.pow ι) = (1 - rk C) * corank₃ X := by
  rw [corank₃, corank₃, GaussianFoundations.rk_sup_pow i]; ring

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {Q : Width τ} [Q.Linear] (F : Frame W Q) {κ θ ε δ D : ℝ}

theorem red_sup_pow {X : L.Sub ι} {C : L.Sub Unit} (i : Indep X C) (V) : red V (X ⊔ C.pow ι) = red V X ⊔ (red V C).pow ι := by
  rw [← Lax.map_pow, ← dist_eq_zero, Spec.dist_sup_eq_loss, ← Spec.dist_inf_eq_loss, red_inf_pow i, Lax.map_pow, dist_self]

theorem dist_red_sup_le {X Y : L.Sub ι} {C : L.Sub Unit} {V} (o : PosDiv V) (i : Indep X C) (j : Indep Y C) :
    dist (red V (X ⊔ C.pow ι)) (red V (Y ⊔ C.pow ι)) ≤ (1 - rk C) * distAt V X Y := by
  have := distAt_inf_pow o i j
  rw [distAt_eq o, red_inf_pow i, red_inf_pow j] at this
  rw [red_sup_pow i, red_sup_pow j]
  linarith [dist_sup_add_inf (red V X) (red V Y) ((red V C).pow ι), distAt_eq o X Y]

theorem sum_loss_le_sub {S : Finset α} {V : α → L.Div} (p : ∀ j ∈ S, 0 ≤ V j) (d : (S : Set α).Pairwise fun j k => V j ⊓ V k = 0) {A Y : L.Sub ι}
    (a : Neutral A) (y : Bdl Y) : ∑ j ∈ S, ddeg (V j) * (red (V j)).loss A Y ≤ ht Y - ht (A ⊔ Y) := by
  have b : Bdl (A.prod Y) := Class.prod _ a.1 y
  have := sum_mapLoss_le p d (.fst + .snd : Mat (ι ⊕ ι) ι) b
  simp only [← Spec.loss_eq_mapLoss, ← Lin.Sub.sup_eq_map, ht_prod a.1 y, a.2] at this
  linarith [Degrees.ht_nonneg (Bdl.inf b (show Bdl (ker (.fst + .snd : Mat (ι ⊕ ι) ι)) from Class.comap _ (Class.bot _)))]

theorem roch (p : 0 < Q.scale) {Z : Qbar → L.Sub ι} {Y : (line W).Ω.Sub ι} (z : ∀ c, On F.sitesᶜ (Z c)) (y : On F.sitesᶜ Y) (b : Bdl Y) {B : Finset Qbar}
    (t : 0 < θ) (near : ∀ c ∉ B, distAt (θ • (line W).div c) Y ((line W).emb (Z c)) ≤ ε) (k0 : 0 < κ) (k1 : 2 * κ < 1) {j : ℕ} (d0 : 0 < δ)
    (e : j * θ = (1 + δ) * Q.scale) :
    ∃ A, corank₃ A ≤ (1 + δ + j * κ) * (corank₃ Y + ε) ∧
      ∀ c ∉ B, exc A (Z c ⊔ (cells F κ {c}).pow ι) ≤ κ * ((ht Y / Q.scale + 2 * κ * corank₃ Y + (1 + δ) * ε) / δ + ε) := by
  classical
  obtain ⟨C, m, thick⟩ := exists_cell F p k0.le
  generalize line W = Λ at *
  have rC : rk C = 1 - κ := by rw [m.rk_eq 0, rk_cells F k0.le]; simp; linarith
  have oC := m.on
  have iY : Indep Y C := by sites
  have iZ c : Indep (Λ.emb (Z c)) C := by have := Λ.emb.on (z c); sites
  have close {c} (n : c ∉ B) {η} (q : 0 < η) (l : η ≤ θ) : dist (red (η • Λ.div c) (Y ⊔ C.pow ι)) (red _ (Λ.emb (Z c) ⊔ C.pow ι)) ≤ κ * ε := by
    have := loss_red_anti (U := Λ.div c) ⟨Λ.div_nonneg c, by simp⟩ q l Y (Λ.emb (Z c))
    rw [loss_red_eq (Λ.posDiv c q), loss_red_eq (Λ.posDiv c t)] at this
    grw [dist_red_sup_le (Λ.posDiv c q) iY (iZ c), rC, sub_sub_cancel]
    gcongr; linarith [near c n]
  have split (V) (X : L.Sub ι) (P : L.Sub Unit) : red V (Λ.emb (X ⊔ P.pow ι)) = red V (Λ.emb X) ⊔ (red V (Λ.emb P)).pow ι := by
    rw [Hom.map_sup, red_sup (Λ.neutral _) (Λ.neutral _), Lax.map_pow, Lax.map_pow]
  obtain ⟨U, out, rfl⟩ := B.finite_toSet.infinite_compl.exists_subset_card_eq j
  obtain ⟨A, hA⟩ : ∃ A, A = U.inf fun u => Z u ⊔ (cells F (κ + θ / Q.scale) {u}).pow ι := ⟨_, rfl⟩
  refine ⟨A, ?_, fun c n => ?_⟩
  · grw [corank_eq_exc_top, hA, excess_finsetInf_le₃, sum_le_card_nsmul _ _ ((κ + θ / Q.scale) * (corank₃ Y + ε)) fun u k => ?_]
    · rw [nsmul_eq_mul, ← mul_assoc, mul_add _ κ, ← mul_div_assoc, e, mul_div_cancel_right₀ _ p.ne', add_comm]
    have a := (abs_rk_sub_le ..).trans (distAt_eq (Λ.posDiv u t) Y _ ▸ near u (out k))
    simp only [Spec.rk_eq, Emb.rk_eq, abs_le] at a
    rw [← corank_eq_exc_top, corank_sup_pow (by have := z u; have := on_cells F (κ := κ + θ / Q.scale) (U := {u}); sites), rk_cells F (by positivity)]
    exact mul_le_mul (by simp only [card_singleton, Nat.cast_one, one_mul]; grind) (by simp only [corank₃]; linarith) (corank_nonneg₃ _) (by positivity)
  have bK : Bdl (Y ⊔ C.pow ι) := Class.sup _ b (Class.pow _ m.bdl)
  obtain ⟨x, hx⟩ : ∃ x, exc (Λ.emb A) (Y ⊔ C.pow ι) = κ * x := ⟨_, (mul_div_cancel₀ _ k0.ne').symm⟩
  have upper : #U * (θ * (κ * x - κ * ε)) ≤ ht (Y ⊔ C.pow ι) - ht (Λ.emb A ⊔ (Y ⊔ C.pow ι)) := by
    refine le_trans ?_ (sum_loss_le_sub (S := U) (fun c _ => (Λ.posDiv c t).nonneg) ((Λ.disjoint_smul t.le).set_pairwise _) (Λ.neutral A) bK)
    rw [← nsmul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun u k => ?_
    rw [map_smul, Λ.divisorDegree_div, smul_eq_mul, mul_one, Spec.loss_eq_exc_sub_exc, hx]
    gcongr _ * (_ - ?_)
    refine le_trans (excess_mono₃ ?_ le_rfl) ((excess_le_dist₂ ..).trans ((dist_comm ..).trans_le (close (out k) t le_rfl)))
    refine ((red _).mono (Λ.emb.mono (hA.trans_le (Finset.inf_le k)))).trans ?_
    rw [split, red_sup_pow (iZ u)]; gcongr _ ⊔ Lin.Sub.pow ι ?_; exact thick u θ t
  have lower : Q.scale * (1 - 2 * κ) * corank₃ (Λ.emb A ⊔ (Y ⊔ C.pow ι)) ≤ ht (Λ.emb A ⊔ (Y ⊔ C.pow ι)) := by
    have q := mul_pos p (sub_pos.2 k1)
    have l := thick 0 _ q
    rw [mul_div_cancel_left₀ _ p.ne'] at l
    have top : Λ.emb (cells F (κ + (1 - 2 * κ)) {0}) ⊔ C = ⊤ := eq_of_le_of_rk_le le_top <| by
      have le : cells F κ {1} ⊓ cells F (κ + (1 - 2 * κ)) {0} ≤ F.model 1 {0, 1} id fun c : Qbar => if c = 0 then κ + (1 - 2 * κ) else κ := fun x h => by
        rw [F.mem_model_iff (s := id) (by simp) fun _ _ _ _ n => ⟨n, by simp⟩]
        simp only [Lin.Sub.mem_inf, mem_cells] at h; simp_all
      have := (m.count_le _ 1).trans (rk_mono le)
      rw [F.rk_model_eq (by simp), inf_comm] at this
      rw [rk_sup_eq, Emb.rk_eq, rk_cells F (by linarith), rC]
      simp at this ⊢; grind
    have := mul_loss_le (Λ.posDiv 0 q).nonneg (Λ.neutral ((cells F (κ + (1 - 2 * κ)) {0}).pow ι)).1 (Class.sup _ (Λ.neutral A).1 bK)
    have sub : C.pow ι ≤ Λ.emb A ⊔ (Y ⊔ C.pow ι) := by order
    rwa [(Λ.neutral _).2, zero_add, map_smul, Λ.divisorDegree_div, smul_eq_mul, mul_one, Spec.loss_eq_exc_sub_exc, Lax.map_pow,
      excess_eq_zero₂.2 (le_trans (by rw [Lax.map_pow, Lax.map_pow]; gcongr Lin.Sub.pow ι ?_) ((red _).mono sub)), sub_zero, exc,
      top_unique (le_trans (by rw [← Lin.Sub.pow_sup, top]; simp) (sup_le_sup_left sub _)), rk_top] at this
  have key : x ≤ (ht Y / Q.scale + 2 * κ * corank₃ Y + (1 + δ) * ε) / δ := by
    have c : corank₃ (Λ.emb A ⊔ (Y ⊔ C.pow ι)) = κ * corank₃ Y - κ * x := by
      have := corank_sup_pow iY
      rw [rC] at this; rw [exc] at hx; simp only [corank₃] at *; linarith
    have x0 : 0 ≤ κ * x := hx ▸ exc_nonneg ..
    rw [← mul_assoc, e, ht_sup_pow b m.bdl iY, rC, ← corank₃] at upper
    rw [c] at lower
    rw [le_div_iff₀ d0]
    refine le_of_mul_le_mul_left ?_ (mul_pos p k0)
    linear_combination upper + lower + mul_le_mul_of_nonneg_left m.ht_le (corank_nonneg₃ Y) + 2 * (mul_nonneg (mul_pos p k0).le x0) - κ * mul_div_cancel₀ (ht Y) p.ne'
  refine ge_of_tendsto (x := 𝓝[>] (0 : ℝ)) (f := fun η => κ * x + κ * ε + Nat.card ι * (2 / Q.scale * η))
    (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) 0 (κ * (x + ε)) (by ring))) ?_ |>.trans (by gcongr)
  filter_upwards [Ioc_mem_nhdsGT t] with η ⟨q, l⟩
  have : exc A (Z c ⊔ (cells F κ {c}).pow ι) = exc (red (η • Λ.div c) (Λ.emb A)) (red _ (Λ.emb (Z c ⊔ (cells F κ {c}).pow ι))) := by
    rw [exc, exc, ← red_sup (Λ.neutral _) (Λ.neutral _), ← Hom.map_sup]; simp only [Spec.rk_eq, Emb.rk_eq]
  grw [this, excess_triangle₄ _ (red _ (Λ.emb (Z c) ⊔ C.pow ι)), excess_triangle₄ _ (red _ (Y ⊔ C.pow ι)), Spec.excess_spec_le, hx, excess_le_dist₂, close n q l, excess_le_dist₂,
    split, red_sup_pow (iZ c), dist_sup_sup, dist_self, zero_add, dist_pow, m.dist_le c q]

end FormsAsCovers.Blur.Gauss

import Gln.GaussianModel.MaassForms.Variety.Cut.Systems
import Gln.GaussianModel.MaassForms.Variety.Degree.Block

namespace Maass.Cut
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Finset MeasureTheory Real
noncomputable section

section World
variable {L : Lin} [World L] {α : Type} {J : α → L.Sub Unit} {N A B C E E' Z : L.Sub Unit} {t c D η : ℝ}

theorem h0_inf (b : ∀ l, Bdl (J l)) (i : ∀ l m, l ≠ m → Indep (J l) (J m)) (g : ∀ l, SlopesGe 0 ⊥ (J l) (-t)) (p : 0 < c) (s : Finset α) (w : ℝ) :
    h0 ⊥ (s.inf J) w ≤ exp (c * (w - ∑ l ∈ s, (1 - c * t) * ht (J l))) / c := by
  induction s using Finset.cons_induction generalizing w with
  | empty =>
    rw [inf_empty, h0_neutral Neutral.bot Neutral.top bot_le]
    simpa using ⟨(le_div_iff₀ p).2 (by linarith [add_one_le_exp (c * w)]), by positivity⟩
  | cons l s m ih =>
    have q : IsSubbundlePair ⊥ (J l) := ⟨Bdl.bot, b l, bot_le⟩
    have r : IsSubbundlePair ⊥ (s.inf J) := ⟨Bdl.bot, Bdl.finsetInf fun l _ => b l, bot_le⟩
    rw [inf_cons, (adds_sub_sub (b l) r.2 (indep_inf fun x e => i _ _ (ne_of_mem_of_not_mem e m).symm)).h0_eq, sum_cons]
    generalize ∑ l ∈ s, (1 - c * t) * ht (J l) = M at ih
    have f := (integrable_slopes q).const_mul (c * (1 - c * t))
    calc _ ≤ ∫ x, (1 + c * (1 - c * t) * x) * (exp (c * (w - M)) / c) ∂slopes ⊥ (J l) := by
          refine integral_mono_of_nonneg (.of_forall fun _ => h0_nonneg r _) (((integrable_const 1).add f).mul_const _) ?_
          filter_upwards [(slopesGe_iff_ae q).1 (g l), (slopesLe_iff_ae q).1 (slopesLe_bot _)] with x lo hi
          have n : c * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos p.le hi
          have e : exp (c * x) ≤ 1 + c * x + (c * x) ^ 2 := by
            have := mul_le_mul_of_nonneg_right (add_one_le_exp (-(c * x))) (exp_nonneg (c * x))
            rw [← exp_add, neg_add_cancel, exp_zero] at this
            refine le_of_mul_le_mul_left (this.trans ?_) (by linarith)
            linarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (c * x)) n]
          grw [ih, add_sub_assoc, mul_add, exp_add, mul_div_assoc]
          gcongr ?_ * _
          linarith [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg p.le (sub_nonneg.2 lo)) n]
      _ ≤ exp (-(c * (1 - c * t) * ht (J l))) * (exp (c * (w - M)) / c) := by
          rw [integral_mul_const, integral_add (integrable_const 1) f, integral_const_mul, integral_slopes q, integral_const, slopes_univ q]
          gcongr ?_ * _
          simp only [rk_bot, ht_bot, smul_eq_mul]
          linarith [add_one_le_exp (-(c * (1 - c * t) * ht (J l))), rk_le_one (J l)]
      _ = _ := by rw [← mul_div_assoc, ← exp_add]; congr 2; ring

theorem h0_quot (b : ∀ l, Bdl (J l)) (s : Finset α) (w : ℝ) : h0 (s.inf J) ⊤ w ≤ ∑ l ∈ s, h0 (J l) ⊤ w := by
  induction s using Finset.cons_induction with
  | empty => simp [Bdl.top]
  | cons l s m ih =>
    grw [inf_cons, sum_cons, ← ih]
    simpa using h0_inf_inf ⟨b l, Bdl.top, le_top⟩ ⟨Bdl.finsetInf (s := s) fun l _ => b l, Bdl.top, le_top⟩ w

theorem ht_le (n : Bdl N) (c : Neutral C) (b : Bdl B) (e : Bdl E) (l : C ≤ N) (l' : B ≤ N) (i : Indep N E) (i' : Indep B E) (D w a : ℝ) :
    ht (C ⊓ B) ≤ (D - w) * exc C B + (w + a) * exc C (B ⊔ E) + h0 B N (-D) + exc N B * (h0 ⊥ E w + h0 E ⊤ (-a)) := by
  have g := Bdl.sup c.1 b
  have p := Bdl.sup b (Bdl.inf n e)
  have x : Adds ⊥ E B N B (B ⊔ N ⊓ E) := by simpa [inf_comm] using adds_layer ⟨Bdl.bot, e, bot_le⟩ ⟨b, n, l'⟩ (by sites)
  have y : Adds B N E ⊤ (B ⊔ N ⊓ E) N := by simpa using adds_pow_quot ⟨b, n, l'⟩ e (by sites)
  replace x := Degree.degree_le x ⟨b, Bdl.inf g p, by simp⟩ inf_le_right (-w) D
  replace y := Degree.degree_le y ⟨p, Bdl.sup g p, le_sup_right⟩ (by simp [l, l']) D a
  have := RankLattice.isModular (α := L.Sub Unit)
  have f : exc C (B ⊔ E) = rk (C ⊔ B ⊔ (B ⊔ N ⊓ E)) - rk (B ⊔ N ⊓ E) := by
    rw [← Hulls.excess_inf_right_of_le₂ l, inf_comm, sup_inf_assoc_of_le _ l', inf_comm, sup_assoc C, sup_left_idem, exc]
  rw [f, excess_of_ge₂ l', exc]
  simp only [neg_neg, rk_bot, rk_top, Nat.card_unique, Nat.cast_one] at x y
  linear_combination x + y + ht_sup_add_inf g p + ht_sup_add_inf c.1 b + c.2 + (D - w) * rk_sup_add_inf (C ⊔ B) (B ⊔ N ⊓ E)

theorem exc_sup_le_of_indep (l : C ≤ N) (a : A ≤ N) (i : Indep (N.prod A) (E.prod E')) : exc C (B ⊔ E') ≤ exc C (A ⊔ E) + exc N A * exc E E' + exc A B := by
  have := RankLattice.isModular (α := L.Sub Unit)
  grw [excess_triangle₄ C (A ⊔ E'), excess_sup_right_le, excess_triangle₄ C (N ⊓ (A ⊔ E)), Hulls.excess_inf_right_of_le₂ l, inf_comm, sup_inf_assoc_of_le _ a, excess_sup_le₂,
    excess_eq_zero₂.2 le_sup_left, inf_comm, Cut.excess_inf_sup_of_indep i, zero_add]

theorem isEven_fill (h : IsEven N A D t η) (n : Neutral N) (z : Neutral Z) (c : IsCompl N Z) (p : 0 ≤ t) : IsEven ⊤ (N ⊓ A ⊔ Z) D t η := by
  obtain ⟨B, b, l, d, g, m⟩ := h
  have u := Bdl.sup b z.1
  have e : N ⊓ (B ⊔ Z) = B := by simpa only [inf_eq_right.2 l] using inf_fill (A := B) c
  have k := alike_of_sup_inf ⟨b, n.1, l⟩ ⟨u, Bdl.top, le_top⟩ (by simp [sup_left_comm N, c.sup_eq_top]) e (by simpa [n.2] using ht_sup_neutral b z)
  have q : IsSubbundlePair ⊥ B := ⟨Bdl.bot, b, bot_le⟩
  have r : IsSubbundlePair ⊥ Z := ⟨Bdl.bot, z.1, bot_le⟩
  refine ⟨B ⊔ Z, u, le_top, ?_, (slopesGe_iff ⟨Bdl.bot, u, bot_le⟩).2 ?_, by simpa [k.h0_eq, k.h1_eq, excess_top_inf_sup_of_isCompl c]⟩
  · rw [top_inf_eq, excess_top_inf_sup_of_isCompl c]; exact (Degree.dist_sup_le ..).trans d
  · simpa [g.h1_eq q, (slopesGe_neutral z ⊥).h1_eq r, p] using h1_sup_sup q r t

end World

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {k F : SubField Ω} {h : Height k F} {V X C : Sys Ω} {D a t η δ u w Λ : ℝ} {j : ℕ}

theorem even_fill (r : k.Rich) (v : V.Over k F) (e : h.Even V D t η) (p : 0 ≤ t) : ∃ J, F J ∧ sys ⊤ J = V.fill k ∧ IsEven ⊤ (h.emb J) D t η := by
  obtain ⟨N, A, Z, n, z, c, rfl, f⟩ := exists_fill r v.source
  have a := (Sys.over_sys.1 v).2.1
  have n' := h.le n
  have z' := h.le z
  refine ⟨_, Class.sup _ (F.inf n' a) z', f, ?_⟩
  rw [h.emb.map_sup (F.inf n' a) z', h.emb.map_inf n' a]
  exact isEven_fill ((h.even_sys n a).1 e) (h.neutral n) (h.neutral z)
    (.of_eq (by rw [← h.emb.map_inf n' z', c.inf_eq_bot, h.emb.map_bot]) (by rw [← h.emb.map_sup n' z', c.sup_eq_top, h.emb.map_top])) p

theorem tilt_le (r : k.Rich) (cut : Sys.IsCut k V j δ C X) (x : X.Over k F) (v : V.Over k F) (ex : h.Even X (D * u) (δ ^ 2 * u) δ)
    (ev : h.Even V (a * u) (δ ^ 2 * u) δ) (u0 : 0 < u) (d0 : 0 < δ) (d1 : δ ≤ 1) (a0 : 0 ≤ a) (l0 : 0 ≤ Λ)
    (ew : w = j * V.rank * ((1 - δ) * (a * (1 - δ) - δ ^ 2))) : C.rank * h.tilt C (Λ * u) ≤
      u * ((D - w) * C.rank + δ * (|D - w| + Λ + |w + a| * (2 + j * V.rank) + δ + (1 + δ) * (1 + j * V.rank * δ)) * X.rank) := by
  obtain ⟨N, A, rfl⟩ := X.exists_rep
  have ⟨kn, fa, _⟩ := Sys.over_sys.1 x
  have fn := h.le kn
  have nn := h.neutral kn
  obtain ⟨B, bb, le, near, -, mean⟩ := (h.even_sys kn fa).1 ex
  rw [h.emb.exc_apply_apply fn fa] at near mean
  obtain ⟨J, fj, e, E, be, -, near', margin, mean'⟩ := even_fill r v ev (by positivity)
  have rj : rk J = 1 - V.rank := by simp [← rank_fill r v.source, ← e, excess_of_ge₂]
  have re : exc ⊤ (h.emb J) = V.rank := by simp [excess_of_ge₂, h.emb.rk_eq fj, rj]
  rw [re] at near' mean'
  rw [top_inf_eq] at near'
  obtain ⟨S, s, n, oa, ob⟩ := Site.exists_large (p := fun S => On S N ∧ On S A ∧ On S B) (by on_large)
  obtain ⟨T, t, oj, oe⟩ := Site.exists_large (p := fun S => On S J ∧ On S E) (by on_large)
  obtain ⟨g, c, d⟩ := exists_copies (Fin j) Set.countable_empty t s (by simp)
  have b : Knife k V fun l => perm (g l) J := ⟨fun l => by rw [← e, ← sys_perm (g l) ⊤ J, Lax.map_top], by simp [rj],
    fun l m n => On.indep (On.image oj _) (On.image oj _) (c.pairwise n)⟩
  have i {Z : Ω.Sub Unit} (z : On S Z) (l) := On.indep z (On.image oj _) (d l)
  obtain ⟨K, y, rfl⟩ := cut.exists_on b (i n) (i oa)
  have fk := h.le y.const
  have kl := h.emb.mono fk fn y.le
  have off {Z : h.L.Sub Unit} (z : On T Z) : On Sᶜ (univ.inf fun l => perm (g l) Z) := Class.finsetInf _ fun l _ => On.compl (On.image z _) (d l)
  have bl (l) : Bdl (perm (g l) E) := by simpa
  have qe : IsSubbundlePair E ⊤ := ⟨be, Bdl.top, le_top⟩
  have v0 := V.rank_nonneg
  have p₁ : h0 ⊥ (univ.inf fun l => perm (g l) E) (w * u) ≤ δ * u := by
    have z : u * V.rank * (a * (1 - δ) - δ ^ 2) ≤ ht E := by
      have p := h0_sub_h1 E ⊤ (-(a * u))
      have q := (abs_le.1 ((abs_rk_sub_le ..).trans near')).2
      rw [h.emb.rk_eq fj, rj] at q
      simp only [ht_top, rk_top, Nat.card_unique, Nat.cast_one] at p
      linarith [h0_nonneg qe (-(a * u)), mul_le_mul_of_nonneg_left q (mul_nonneg a0 u0.le)]
    grw [h0_inf bl (fun l m n => On.indep (On.image oe _) (On.image oe _) (c.pairwise n))
      (fun l => by simpa only [Lax.map_bot] using (alike_perm (g l) ⟨Bdl.bot, be, bot_le⟩).ge margin) (c := (δ * u)⁻¹) (by positivity), div_inv_eq_mul]
    refine mul_le_of_le_one_left (by positivity) (exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_))
    rw [show (δ * u)⁻¹ * (δ ^ 2 * u) = δ by field_simp]
    simp only [ht_perm _ be, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ew]
    linarith [mul_le_mul_of_nonneg_left z (mul_nonneg j.cast_nonneg (sub_nonneg.2 d1))]
  have p₂ : h0 (univ.inf fun l => perm (g l) E) ⊤ (-(a * u)) ≤ j * (δ ^ 2 * u * V.rank) := by
    refine (h0_quot bl ..).trans ((sum_le_sum (g := fun _ => δ ^ 2 * u * V.rank) fun l _ => ?_).trans (by simp))
    have := h0_perm (g l) qe (-(a * u))
    rw [Lax.map_top] at this
    linarith [h1_nonneg qe (-(a * u))]
  have p₃ : exc (univ.inf fun l => perm (g l) (h.emb J)) (univ.inf fun l => perm (g l) E) ≤ j * (δ * V.rank) := by
    suffices ∀ s : Finset (Fin j), exc (s.inf fun l => perm (g l) (h.emb J)) (s.inf fun l => perm (g l) E) ≤ ∑ _ ∈ s, δ * V.rank by simpa using this univ
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons l s _ p => grw [inf_cons, inf_cons, sum_cons, excess_inf_inf, p, Emb.excess_hom_eq, excess_le_dist₂, dist_comm, near']
  have p₄ : exc (h.emb K) (h.emb N ⊓ h.emb A ⊔ univ.inf fun l => perm (g l) (h.emb J)) ≤ δ * exc N A := by
    have m : F (univ.inf fun l => perm (g l) J) := Class.finsetInf _ fun l _ => F.perm_mem _ fj
    have := (y.quot kn le_rfl (i (Class.inf _ n oa))).excess_le_of_isCut
    rw [← h.emb.exc_apply_apply fk (Class.sup _ (F.inf fn fa) m), h.emb.map_sup (F.inf fn fa) m, h.emb.map_inf fn fa,
      h.emb.map_finsetInf fun l _ => F.perm_mem _ fj] at this
    simpa only [h.emb.map_perm _ fj] using this
  have o := off oe
  have o' := off (h.on fj oj)
  have bp := Bdl.finsetInf (s := univ) fun l _ => bl l
  generalize (univ.inf fun l => perm (g l) E) = P at *
  generalize (univ.inf fun l => perm (g l) (h.emb J)) = Q at *
  have on := h.on fn n
  have p₅ := exc_sup_le_of_indep (B := B) kl (inf_le_left (b := h.emb A))
    (On.indep_compl (Class.prod _ on (Class.inf _ on (h.on fa oa))) (Class.prod _ o' o))
  have r0 := exc_nonneg N A
  grw [p₄, Hulls.excess_self_inf₃, h.emb.exc_apply_apply fn fa, p₃, excess_le_dist₂ _ B, dist_comm, near] at p₅
  have close {Z} (l : Z ≤ h.emb N) : dist (Z ⊓ B) (Z ⊓ h.emb A) ≤ δ * exc N A := by
    simpa [← inf_assoc, inf_eq_left.2 l] using (dist_inf_inf Z _ Z _).trans (add_le_add le_rfl near)
  have rank {Z} (z : F Z) (l : h.emb Z ≤ h.emb N) : |exc (h.emb Z) B - exc Z A| ≤ δ * exc N A := by
    rw [← h.emb.exc_apply_apply z fa, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, sub_sub_sub_cancel_left, abs_sub_comm]; exact (abs_rk_sub_le ..).trans (close l)
  have p₆ : exc (h.emb N) B ≤ (1 + δ) * exc N A := by linarith [(abs_le.1 (rank fn le_rfl)).2]
  have p₇ : h0 B (h.emb N) (-(D * u)) ≤ δ ^ 2 * u * exc N A := by linarith [h1_nonneg ⟨bb, nn.1, le⟩ (-(D * u))]
  have p₈ : (D - w) * (exc (h.emb K) B - exc K A) ≤ |D - w| * (δ * exc N A) := by grw [← rank fk kl, ← abs_mul, ← le_abs_self]
  have p₉ := mul_le_mul (le_abs_self (w + a)) p₅ (exc_nonneg ..) (abs_nonneg _)
  have main := ht_le nn.1 (h.neutral y.const) bb bp kl le (On.indep_compl on o) (On.indep_compl ob o) (D * u) (w * u) (a * u)
  have := exc_nonneg (h.emb N) B
  grw [p₁, p₂, p₆, p₇] at main
  grw [Sys.rank_sys, Sys.rank_sys, h.excess_mul_tilt_eq_tiltHt y.const fa (by positivity), tiltHt_le (by positivity) (Bdl.inf (h.neutral y.const).1 bb), close kl]
  linear_combination main + u * p₈ + u * p₉

end
end Maass.Cut

import Gln.GaussianModel.MaassForms.Variety.Cut.Degree

namespace Maass.Varieties.Sheaf
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Finset Real Cut
noncomputable section

theorem excess_le_of_slopes₄ {L : Lin} [World L] {N B C E E' : L.Sub Unit} {S : Set Site} (b : IsSubbundlePair B N) (e : IsSubbundlePair E' E) (c : Neutral C) (l : C ≤ N)
    (on : On S N) (ob : On S B) (oe : On Sᶜ E) (oe' : On Sᶜ E') (D w a : ℝ) :
    (w - D) * exc C (B ⊔ E') ≤ (w + a) * exc C (B ⊔ E) + h0 B N (-D) + exc N B * (h0 E' E w + h0 E ⊤ (-a)) := by
  have p' := Bdl.sup b.1 (Bdl.inf b.2 e.1)
  have p := Bdl.sup b.1 (Bdl.inf b.2 e.2)
  have g := Bdl.sup c.1 p'
  have le : B ⊔ N ⊓ E' ≤ B ⊔ N ⊓ E := by gcongr; exact e.3
  have x : Adds E' E B N (B ⊔ N ⊓ E') (B ⊔ N ⊓ E) := by simpa [inf_comm] using adds_layer e b (by sites)
  have y : Adds B N E ⊤ (B ⊔ N ⊓ E) N := by simpa using adds_pow_quot b e.2 (by sites)
  replace x := Degree.degree_le x ⟨p', Bdl.inf g p, le_inf le_sup_right le⟩ inf_le_right (-w) D
  replace y := Degree.degree_le y ⟨p, Bdl.sup g p, le_sup_right⟩ (by simp [l, b.3]) D a
  have := RankLattice.isModular (α := L.Sub Unit)
  have f (E) : exc C (B ⊔ E) = rk (C ⊔ (B ⊔ N ⊓ E)) - rk (B ⊔ N ⊓ E) := by rw [← Hulls.excess_inf_right_of_le₂ l, inf_comm, sup_inf_assoc_of_le _ b.3, inf_comm, exc]
  have m := rk_sup_add_inf (C ⊔ (B ⊔ N ⊓ E')) (B ⊔ N ⊓ E)
  have s := ht_sup_add_inf g p
  rw [sup_assoc C, sup_eq_right.2 le] at m s y
  rw [f, f, excess_of_ge₂ b.3]
  simp only [neg_neg, rk_top, Nat.card_unique, Nat.cast_one] at x y
  linear_combination x + y + s + ht_sup_add_inf c.1 p' + c.2 + (D - w) * m + ht_nonneg (Bdl.inf c.1 p') + mul_nonneg (rk_nonneg E') (h0_nonneg b (-D))

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {k F : SubField Ω} {h : Height k F} {V X C : Sys Ω} {N A : Ω.Sub Unit} {a η δ u w γ σ L Λ : ℝ} {j : ℕ}

theorem exists_cuts (r : k.Rich) (x : X.Over k F) (v : V.Over k F) (l0 : 0 ≤ L) (lt : L < Λ) (h : (X * V).hull k Λ - (X * V).hull k L ≤ σ * (Λ - L)) :
    ∃ C : ℕ → Sys Ω, C 0 = X ∧ (∀ l : ℕ, Sys.IsCut k V l (l * V.rank * σ) (C l) X) ∧
      ∀ l j : ℕ, (C l).size - (C (l + j)).size ≤ Λ * (j * V.rank) * (C l).rank := by
  obtain ⟨N, A, rfl⟩ := X.exists_rep
  have ⟨kn, _, pos⟩ := Sys.over_sys.1 x
  have Λ0 := l0.trans lt.le
  obtain ⟨J, knife, off⟩ := exists_knife ℕ r v.source ![N, A]
  have n (l) : Indep N (J l) := off 0 l
  have a (l) : Indep A (J l) := off 1 l
  have m (l) := isMinimiser kn Λ0 (A ⊔ J l)
  have i (l l') (ne : l ≠ l') := indep_minimiser (k := k) Λ0 (n l') ((a l').sup_left (knife.indep l l' ne))
  obtain ⟨R, eq⟩ : ∃ R : ℕ → _, ∀ l, minimiser k Λ N (A ⊔ J l) = R l := ⟨_, fun _ => rfl⟩
  simp only [eq] at m i
  have share (l) : exc (R l) (A ⊔ J l) ≤ V.rank * σ * exc N A := by
    have e {t} (p : 0 ≤ t) : rawHull k t N (A ⊔ J l) = exc N A * V.rank * (sys N A * V).hull k t := by
      have := n l; have := a l
      rw [mul_comm _ V, ← ((spans_fill r v.source).mul_right x.source).hull_eq p, ← knife.copy l, mul_comm (sys _ _), Cut.sys_mul (by clear off i n a; sites), inf_top_eq,
        ← knife.excess_sup_eq_mul_rank l (n l) (a l), excess_mul_hull_eq_rawHull kn p]
    have := (m l).tangent l0
    rw [e l0, e Λ0] at this
    exact le_of_mul_le_mul_left (by linarith [mul_le_mul_of_nonneg_left h (mul_pos pos v.pos).le]) (sub_pos.2 lt)
  let C (l) := N ⊓ (range l).inf R
  have c (l) : k (C l) := k.inf kn (Class.finsetInf _ fun l _ => (m l).mem)
  refine ⟨fun l => sys (C l) A, by simp [C], fun l => ?_, fun l j => ?_⟩
  · refine Maass.IsCut.sys (J := fun p : Fin l => J p) ⟨c l, inf_le_left, (n ·), (a ·), (R ·), fun p => (m p).mem,
      fun p => inf_le_of_right_le (inf_le (mem_range.2 p.2)), fun p q ne => i _ _ (Fin.val_injective.ne ne), ?_⟩ (knife.comp Fin.val_injective) (by simp)
    exact (sum_le_sum fun p _ => share _).trans (by simp [mul_assoc])
  simp only [Sys.size_sys, Sys.rank_sys]
  induction j with
  | zero => simp
  | succ j ih =>
    have := (m (l + j)).exc_le_mul_exc_sup (c (l + j)) inf_le_left
    have le : C (l + j) ≤ C l := inf_le_inf_left _ (inf_mono (by simp))
    have p := v.pos
    grw [excess_mono₃ le_rfl (le_sup_left (a := A ⊔ J (l + j))), knife.excess_sup_eq_mul_rank _ ((n _).inf_left (indep_inf fun p h => (i p _ (mem_range.1 h).ne).symm).symm) (a _),
      excess_mono₃ le (le_refl A), excess_eq_rank_sub_rank_inf₂] at this
    rw [show C (l + (j + 1)) = C (l + j) ⊓ R (l + j) by simp only [C, ← add_assoc, range_add_one, inf_insert]; ac_rfl]
    push_cast; linarith

theorem rank_cut_le {B : h.L.Sub Unit} (r : k.Rich) (cut : Sys.IsCut k V j η C (sys N A)) (x : (sys N A).Over k F) (v : V.Over k F)
    (q : IsSubbundlePair B (h.emb N)) (near : exc (h.emb N ⊓ h.emb A) B ≤ δ * exc N A) (low : SlopesLe 0 B (h.emb N) ((w - γ) * u))
    (ev : h.Even V (a * u) (δ ^ 2 * u) δ) (u0 : 0 < u) (d0 : 0 < δ) (d1 : δ ≤ 1) (a0 : 0 ≤ a) (w0 : 0 ≤ w) (γ0 : 0 ≤ γ)
    (ew : w ≤ j * V.rank * ((1 - δ) * (a * (1 - δ) - δ ^ 2))) :
    γ * (C.rank - exc B (h.emb A)) ≤ ((w + a) * (η + (j * V.rank + 1) * δ) + (1 + δ) * (δ + j * V.rank * δ ^ 2)) * exc N A := by
  have ⟨kn, fa, _⟩ := Sys.over_sys.1 x
  have fn := h.le kn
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
    grw [Cut.h0_inf bl (fun l m n => On.indep (On.image oe _) (On.image oe _) (c.pairwise n))
      (fun l => by simpa only [Lax.map_bot] using (alike_perm (g l) ⟨Bdl.bot, be, bot_le⟩).ge margin) (c := (δ * u)⁻¹) (by positivity), div_inv_eq_mul]
    refine mul_le_of_le_one_left (by positivity) (exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_))
    rw [show (δ * u)⁻¹ * (δ ^ 2 * u) = δ by field_simp]
    simp only [ht_perm _ be, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left z (mul_nonneg j.cast_nonneg (sub_nonneg.2 d1)), mul_le_mul_of_nonneg_right ew u0.le]
  have p₂ : h0 (univ.inf fun l => perm (g l) E) ⊤ (-(a * u)) ≤ j * (δ ^ 2 * u * V.rank) := by
    refine (Cut.h0_quot bl ..).trans ((sum_le_sum (g := fun _ => δ ^ 2 * u * V.rank) fun l _ => ?_).trans (by simp))
    have := h0_perm (g l) qe (-(a * u))
    rw [Lax.map_top] at this
    linarith [h1_nonneg qe (-(a * u))]
  have p₃ : exc (univ.inf fun l => perm (g l) (h.emb J)) (univ.inf fun l => perm (g l) E) ≤ j * (δ * V.rank) := by
    suffices ∀ s : Finset (Fin j), exc (s.inf fun l => perm (g l) (h.emb J)) (s.inf fun l => perm (g l) E) ≤ ∑ _ ∈ s, δ * V.rank by simpa using this univ
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons l s _ p => grw [inf_cons, inf_cons, sum_cons, excess_inf_inf, p, Emb.excess_hom_eq, excess_le_dist₂, dist_comm, near']
  have p₄ : exc (h.emb K) (h.emb N ⊓ h.emb A ⊔ univ.inf fun l => perm (g l) (h.emb J)) ≤ η * exc N A := by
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
  have p₆ := excess_triangle₄ (h.emb N) (h.emb N ⊓ h.emb A) B
  grw [Hulls.excess_self_inf₃, h.emb.exc_apply_apply fn fa, near] at p₅ p₆
  grw [p₄, p₃] at p₅
  have main := excess_le_of_slopes₄ q ⟨Bdl.bot, bp, bot_le⟩ (h.neutral y.const) kl on ob o (Class.bot _) ((w - γ) * u) (w * u) (a * u)
  have := exc_nonneg (h.emb N) B
  grw [p₁, p₂, p₆, (slopesLe_iff q).1 low, p₅, sup_bot_eq] at main
  grw [Sys.rank_sys, ← h.emb.exc_apply_apply fk fa, excess_triangle₄ (h.emb K) B]
  exact le_of_mul_le_mul_left (by linear_combination main) u0

end
end Maass.Varieties.Sheaf

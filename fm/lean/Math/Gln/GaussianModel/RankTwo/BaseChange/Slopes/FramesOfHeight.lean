import Gln.GaussianModel.RankTwo.BaseChange.Slopes.Sections
import Gln.GaussianModel.MaassForms.Variety.Cut.Degree

noncomputable section
namespace RankTwoForms.Slopes
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Finset

theorem ht_finsetInf {L : Lin} [World L] {α : Type} {J : α → L.Sub Unit} {z m : ℝ} (b : ∀ l, Bdl (J l)) (i : ∀ l n, l ≠ n → Indep (J l) (J n))
    (r : ∀ l, rk (J l) = z) (e : ∀ l, ht (J l) = m * z) (s : Finset α) : rk (s.inf J) = z ^ #s ∧ ht (s.inf J) = #s * m * z ^ #s := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s n ih =>
    have j : Indep (J a) (s.inf J) := Cut.indep_inf fun l m => i _ _ (by grind)
    rw [inf_cons, j.rk_inf, j.ht_inf (b a) (Class.finsetInf _ fun l _ => b l), ih.1, ih.2, r, e, card_cons]
    constructor <;> push_cast <;> ring

variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω} (h : Height k F) {x y v w ε η τ D Λ : ℝ}

theorem good_tight (x0 : 0 < x) (v0 : 0 < v) (e : 0 < ε) : ∀ᶠ V in good h x, Tight h V.A (x * V.r) x v (ε * V.r) := by
  obtain ⟨η, η0, η₁, η₂, η₃⟩ := exists_small ((small (ε := ε) id).and <| (small (ε := v) id).and (small (ε := ε) (· * (1 + x))))
  dsimp at η₁ η₂
  filter_upwards [(isFrame h x).mem, (isFrame h x).even η0] with V a ⟨M, m, _, d, g, ev⟩
  have s : IsSubbundlePair M ⊤ := ⟨m, Class.top _, le_top⟩
  have r0 := V.r_pos
  rw [excess_top_unit, h.emb.rk_eq a, ← Pad.r] at d ev
  rw [top_inf_eq] at d
  have le : η * V.r ≤ ε * V.r := by gcongr
  have rM := abs_le.1 ((abs_rk_sub_le ..).trans d)
  have eq := h0_sub_h1 M ⊤ (-x)
  have p₀ := h0_nonneg s (-x); have p₁ := h1_nonneg s (-x)
  simp only [rk_top, Nat.card_unique, Nat.cast_one, ht_top] at eq
  rw [h.emb.rk_eq a, show rk V.A = 1 - V.r by simp [Pad.r]] at rM
  exact ⟨M, m, d.trans le, abs_le.2 ⟨by linear_combination eq + ev + 2 * p₀ + x * rM.2 + V.r * η₃, by linear_combination ev - eq + 2 * p₁ + x * rM.1 + V.r * η₃⟩,
    by linarith, (g.h1_eq ⟨Class.bot _, m, bot_le⟩ (by linarith)).trans_le (by positivity)⟩

theorem exists_knife (D0 : 2 ≤ D) [(good h D).NeBot] (w0 : 0 < w) (e : 0 < ε) :
    ∃ K d, F K ∧ 1 - 8 * w / D - ε ≤ rk K ∧ |d - w| ≤ w * (8 * w / D) + ε ∧ Tight h K d D w ε := by
  obtain ⟨η, η0, η₁, η₂, η₃, η₄, η₅⟩ := exists_small ((small (ε := 1 / 3) id).and <| (small (ε := w) id).and <| (small (ε := ε / 2) id).and <|
    (small (ε := ε) (· * (4 * w / D))).and (small (ε := 2) fun η => Real.exp (4 / ε * (w - (1 - 4 / ε * η) * (w * (1 - η))))) |>.and
      (small (ε := 1) (4 / ε * ·)))
  obtain ⟨η₄, η₆⟩ := η₄
  dsimp at η₁ η₂ η₃
  obtain ⟨V, a, M, b, -, d, g, ev⟩ := ((isFrame h D).mem.and ((isFrame h D).even η0)).exists
  have s : IsSubbundlePair M ⊤ := ⟨b, Class.top _, le_top⟩
  have r0 := V.r_pos
  have Dp : 0 < D := by linarith
  rw [excess_top_unit, h.emb.rk_eq a, ← Pad.r] at d ev
  rw [top_inf_eq] at d
  have rM := abs_le.1 ((abs_rk_sub_le ..).trans d)
  have eq := h0_sub_h1 M ⊤ (-D)
  have p₀ := h0_nonneg s (-D); have p₁ := h1_nonneg s (-D)
  simp only [rk_top, Nat.card_unique, Nat.cast_one, ht_top] at eq
  rw [h.emb.rk_eq a, show rk V.A = 1 - V.r by simp [Pad.r]] at rM
  have lo : V.r * D / 2 ≤ ht M := by linear_combination eq + ev + 2 * p₀ + D * rM.2 + V.r * ((D + 1) * η₁ + D0 / 6)
  have hi : ht M ≤ η * rk M := by simpa [rk_bot] using slopesGe_zero.1 g ⊥ (Class.bot _) le_rfl bot_le
  have h0' : 0 < ht M := lt_of_lt_of_le (by positivity) lo
  have z0 : 0 < rk M := pos_of_mul_pos_right (h0'.trans_le hi) η0.le
  have z1 := rk_le_one M
  have r1 : V.r ≤ 1 := sub_le_self _ (rk_nonneg _)
  have zη : 1 - η ≤ rk M := by
    have := sub_nonneg.2 z1
    linear_combination (eq + ev + 2 * p₀ + hi + η * (z1 + r1) + (1 - rk M) * D0) / 2
  obtain ⟨m, m0, hm⟩ : ∃ m, 0 < m ∧ ht M = m * rk M := ⟨ht M / rk M, by positivity, by field_simp⟩
  have mη : m ≤ η := le_of_mul_le_mul_right (hm ▸ hi) z0
  obtain ⟨j, j₁, j₂⟩ : ∃ j : ℕ, w ≤ j * m ∧ j * m ≤ w + m := ⟨⌈w / m⌉₊, (div_le_iff₀ m0).1 (Nat.le_ceil _),
    (mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (by positivity)).le m0.le).trans_eq (by field_simp)⟩
  have time : j * V.r ≤ 4 * w / D := (le_div_iff₀ Dp).2 (by linear_combination 2 * ((j : ℝ) * (lo + hm + m * z1) + j₂ + mη + η₂))
  obtain ⟨R, c, oA, oM⟩ := Site.exists_large ((eventually_on V.A).and (eventually_on M))
  obtain ⟨σ, cop, -⟩ := exists_copies ℕ Set.countable_empty c c (Set.empty_disjoint R)
  have bJ (l) : Bdl (perm (σ l) M) := (subbundle_perm_iff _).2 b
  have iJ (l n) (ne : l ≠ n) : Indep (perm (σ l) M) (perm (σ n) M) := On.indep (On.image oM _) (On.image oM _) (cop.pairwise ne)
  obtain ⟨rN, hN⟩ := ht_finsetInf (z := rk M) bJ iJ (by simp) (fun l => (ht_perm _ b).trans hm) (range j)
  have q₀ := Cut.h0_inf (t := η) (c := 4 / ε) bJ iJ (fun l => by simpa using (alike_perm (σ l) ⟨Class.bot _, b, bot_le⟩).ge g) (by positivity) (range j) w
  have q₁ := (Cut.h0_quot bJ (range j) (-D)).trans (sum_le_card_nsmul _ _ (η * V.r) fun l _ => by
    rw [← Lax.map_top (perm (σ l)).toLax, h0_perm _ s]; linarith)
  have mem (s : Finset ℕ) : F (s.inf fun l => perm (σ l) V.A) := Class.finsetInf _ fun _ _ => F.perm_mem _ a
  have near (s : Finset ℕ) : dist (s.inf fun l => perm (σ l) M) (h.emb (s.inf fun l => perm (σ l) V.A)) ≤ #s * (η * V.r) := by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons l s _ ih =>
      rw [inf_cons, inf_cons, h.emb.map_inf (F.perm_mem _ a) (mem s), h.emb.map_perm _ a]
      exact (dist_inf_inf ..).trans (by rw [Emb.dist_eq, card_cons]; push_cast; linarith)
  have bN : Bdl ((range j).inf fun l => perm (σ l) M) := Class.finsetInf _ fun l _ => bJ l
  specialize near (range j); specialize mem (range j)
  simp only [card_range, ht_perm _ b, sum_const, nsmul_eq_mul] at rN hN q₀ q₁ near
  generalize (range j).inf (fun l => perm (σ l) M) = N at *
  generalize (range j).inf (fun l => perm (σ l) V.A) = K at *
  have err : j * (η * V.r) ≤ ε := by linear_combination η * time + η₄
  have big : 1 - 8 * w / D ≤ rk N := by
    linear_combination one_add_mul_sub_le_pow (a := rk M) (by linarith) j - rN + 2 * time + (j : ℝ) * (rM.1 + V.r * η₁ + 2 / 3 * r0.le)
  rw [← rN] at hN
  have n0 := rk_nonneg N; have n1 := rk_le_one N
  have rK := (abs_le.1 ((abs_rk_sub_le ..).trans (near.trans err))).2
  rw [h.emb.rk_eq mem] at rK
  refine ⟨K, ht N, mem, by linarith, abs_le.2 ⟨by linear_combination rk N * j₁ + w * big - hN + e.le,
    by linear_combination hN + j * m * n1 + j₂ + mη + η₃ + 8 * w / D * w0.le + e.le / 2⟩, N, bN, near.trans err, by simpa using e.le, q₁.trans err, ?_⟩
  have := sub_nonneg.2 η₅
  have q : h0 ⊥ N w ≤ 2 / (4 / ε) := q₀.trans (div_le_div_of_nonneg_right (le_trans (Real.exp_le_exp.2
    (by linear_combination 4 / ε * (1 - 4 / ε * η) * (w * zη + rk M * j₁ - j * hm))) η₆) (by positivity))
  have eq := h0_sub_h1 ⊥ N w
  rw [div_div_eq_mul_div] at q
  rw [ht_bot, rk_bot] at eq
  linear_combination q - eq + hN + rk N * j₂ + m * n1 + mη + η₃

variable [Complete Ω]

theorem good_good (x0 : 0 < x) (y0 : 0 < y) (e : 0 < ε) :
    ∀ᶠ V in good h x, ∀ᶠ P in good h y, |P.cost k (x + y) V.A - y * V.r - x * V.r| ≤ ε * V.r ∧ P.Generates k (ε * V.r) V.A := by
  obtain ⟨η, η0, H⟩ := exists_small (tight h x0.le y0 (half_lt_self y0) (add_comm ..).le e)
  filter_upwards [(isFrame h x).mem, good_tight h x0 (half_pos y0) η0] with V a t using H a V.r_pos le_rfl t

theorem isFrame_mul (x0 : 0 < x) (y0 : 0 < y) :
    IsFrame h (x + y) ((good h x).bind fun V => (good h y).bind fun P => 𝓟 {Q | Q.A = V.A ⊔ P.A ∧ Q.κ = P.κ}) := by
  have f := isFrame h x; have g := isFrame h y
  constructor <;> simp only [eventually_bind, eventually_principal]
  · exact f.mem.mono fun V v => g.mem.mono fun P p Q q => q.1 ▸ Class.sup _ v p
  · exact fun c => (f.off c).mono fun V v => (g.off c).mono fun P p Q q => q.1 ▸ Class.sup _ v p
  · intro η e
    obtain ⟨δ, d, d₁, d₂⟩ := exists_small ((small (ε := 1) id).and (small (ε := η) (4 * ·)))
    filter_upwards [f.mem, f.even d] with V v eV
    filter_upwards [g.mem, g.even d, good_indep h y V.A] with P p eP ⟨S, o, o'⟩ Q q
    have := (((even_top h v).2 eV).mul ((even_top h p).2 eP)
      (by simp [v, V.rk_lt]) (by simp [p, P.rk_lt]) d₁).mono d₂ (show 3 * δ ≤ η by linarith)
    rwa [sys_mul (Class.top _) o (Class.top _) o', inf_idem, even_top h (Class.sup _ v p), ← q.1] at this
  · intro η e
    filter_upwards [good_good h x0 y0 e] with V H
    filter_upwards [H, good_indep h y V.A] with P H i Q q
    rw [Pad.cost_functional_join i q.1 q.2, le_div_iff₀ V.r_pos, pow_unit, bot_sup_eq]
    linarith [(abs_le.1 H.1).1]
  · exact fun a b c d => f.mem.mono fun V v => (g.bound (Class.sup _ a v) b c d).mono fun P p Q q => by rwa [q.1, q.2, ← sup_assoc]

@[simps pad] def frames (n : ∀ {x}, 0 < x → (good h x).NeBot) : Frames k F where
  pad := good h
  neBot := n
  mem x := (isFrame h x).mem
  off x := (isFrame h x).off
  tendstoCostBot₂ {x Λ} x0 l := Metric.tendsto_nhds.2 fun ε e => by
    obtain ⟨η, η0, H⟩ := exists_small (tight h le_rfl x0 x0 ((add_zero x).trans_le l) (half_pos e))
    filter_upwards [H (d := 0) (Class.bot _) one_pos (by simp) ⟨⊥, Class.bot _, by simp [η0.le, h0_top]⟩] with P H
    exact lt_of_le_of_lt (by simpa [rk_bot, Real.dist_eq] using H.1) (half_lt_self e)
  mul {x y p} x0 y0 e := by
    filter_upwards [eventually_bind.1 (e.filter_mono (le_sSup (isFrame_mul h x0 y0)))] with V e
    filter_upwards [eventually_bind.1 e, good_indep h y V.A] with P e i
    exact ⟨⟨V.A ⊔ P.A, P.κ, by rw [i.rk_sup]; exact sub_lt_self _ (mul_pos V.r_pos P.r_pos), P.κ_pos⟩, e ⟨rfl, rfl⟩, rfl, rfl⟩
  generates x0 y0 e := (good_good h x0 y0 e).mono fun _ H => H.mono fun _ => And.right
  knife {w τ} w0 τ0 := by
    have t : Tendsto (fun D : ℝ => 8 * w / D) atTop (𝓝 0) := tendsto_id.const_div_atTop _
    obtain ⟨D, D0, D₁, D₂⟩ := ((eventually_ge_atTop 2).and <| (t.eventually_le_const (half_pos τ0)).and
      ((t.const_mul w).eventually_le_const (u := τ / 2) (by simpa))).exists
    have := n (two_pos.trans_le D0)
    choose! K d H using fun ε => exists_knife (ε := ε) h D0 w0
    refine ⟨D, by linarith, (𝓝[>] 0).map K, inferInstance, fun y l Λ big θ θ0 => eventually_map.2 ?_⟩
    filter_upwards [self_mem_nhdsWithin, small (ε := τ / 4) id, tight (ε := min θ (τ / 4)) h (by linarith) (w0.trans l) l big (by positivity)]
      with η η0 (η₁ : η ≤ _) T
    obtain ⟨f, r, e, t⟩ := H η η0
    refine ⟨f, by linarith, (T f one_pos (by simp) (t.mono le_rfl (mul_one η).ge)).mono fun P ⟨c, g⟩ => ⟨?_, g.imp fun C c => ⟨c.1, c.2.trans ?_⟩⟩⟩
    · linarith [abs_sub_le (P.cost k Λ (K η) - y * (1 - rk (K η))) (d η) w, min_le_right θ (τ / 4)]
    · exact mul_le_mul_of_nonneg_right (by simp) P.r_pos.le

end RankTwoForms.Slopes

import Gln.GaussianModel.RankTwo.Descent.Frames.RoofEmbedding
import Gln.GaussianModel.MaassForms.Variety.Cut.Existence
import Gln.GaussianModel.MaassForms.Variety.StableHull.CorankMonotonicity

namespace RankTwoForms.Descent.Frames
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Varieties Lin.Sub Filter Topology

section
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {k : SubField Ω} {V X C C' G G' : Sys Ω} {η : ℝ}

theorem isCut_of_sub {j} (h : Sys.IsCut k V j η C C') (s : C'.IsSub k X) (r : k.Rich) (v : k V.source) (e : 0 ≤ η) : Sys.IsCut k V j η C X := by
  obtain ⟨M, N, A, -, l, rfl, rfl⟩ := s
  obtain ⟨J, b, i⟩ := exists_knife (Fin j) r v ![M, N, A]
  obtain ⟨C, c, rfl⟩ := h.exists_on b (i 0) (i 2)
  exact ((c.of_le (c.le.trans l) (i 1)).mono (by gcongr)).sys b (by simp)

variable {F : Fin 2 → Sys Ω} {j : Fin 2 → ℕ}

private theorem place {N A M B} {J : ∀ i, Fin (j i) → Ω.Sub Unit} (h : Sys.IsCut k (F 0) (j 0) η C' (sys N A)) (h' : Sys.IsCut k (F 1) (j 1) η C C') (e : 0 ≤ η)
    (b : ∀ i, Knife k (F i) (J i)) (d : ∀ l m, Indep (J 0 l) (J 1 m)) (n : ∀ i l, Indep N (J i l)) (a : ∀ i l, Indep A (J i l)) (m : ∀ i l, Indep M (J i l))
    (o : ∀ i l, Indep B (J i l)) {S T : Set Site} (s : Disjoint S T) (on : On S N) (oa : On S A) (om : On T M) (ob : On T B) :
    ∃ K, sys K A = C ∧ Indep K (Lin.Sub.prod (ι := Unit) (κ := Unit) M B) ∧ ∀ i, IsCut k (J i) (η * exc N A) K N A := by
  have zn : ∀ z, Indep N (![M, B] z) := Fin.forall_fin_two.2 ⟨On.indep on om s, On.indep on ob s⟩
  have za : ∀ z, Indep A (![M, B] z) := Fin.forall_fin_two.2 ⟨On.indep oa om s, On.indep oa ob s⟩
  have zj (i l) : ∀ z, Indep (J i l) (![M, B] z) := Fin.forall_fin_two.2 ⟨(m i l).symm, (o i l).symm⟩
  rw [← Fintype.card_fin (j _)] at h h'
  obtain ⟨P, p, rfl, off⟩ := h.exists_off (b 0) (n 0) (a 0) (Sum.elim ![M, B] (J 1)) (Sum.rec zn (n 1)) (Sum.rec za (a 1)) fun l => Sum.rec (zj 0 l) (d l)
  obtain ⟨K, c, rfl, i⟩ := h'.exists_off (b 1) (fun l => off (.inr l)) (a 1) ![M, B] (fun z => off (.inl z)) za (zj 1)
  exact ⟨K, rfl, Indep.symm ((Apart K).prod (i 0).symm (i 1).symm),
    Fin.forall_fin_two.2 ⟨p.sub c.const c.le, (c.of_le (c.le.trans p.le) (n 1)).mono (by grw [p.le])⟩⟩

theorem exists_isRoof_isCut (c' : Sys.IsCut k (F 0) (j 0) η C' V) (c : Sys.IsCut k (F 1) (j 1) η C C') (g' : Sys.IsCut k (F 0) (j 0) η G' X)
    (g : Sys.IsCut k (F 1) (j 1) η G G') (r : k.Rich) (f : ∀ i, k (F i).source) (v : k V.source) (x : k X.source) (e : 0 ≤ η) :
    ∃ D, IsRoof k V X C G D ∧ ∀ i, Sys.IsCut k (F i) (j i) (2 * η) D (V * X) := by
  obtain ⟨N, A, M, B, S, -, n, a, m, b, rfl, rfl⟩ := Sys.exists_pair V X
  rw [Sys.source_mem_sys] at v x
  obtain ⟨J, knife, d, o⟩ : ∃ J : ∀ i, Fin (j i) → Ω.Sub Unit, (∀ i, Knife k (F i) (J i)) ∧ (∀ l m, Indep (J 0 l) (J 1 m)) ∧ ∀ i z l, Indep (![N, A, M, B] z) (J i l) := by
    obtain ⟨J, p, i⟩ := exists_knife (Fin (j 0)) r (f 0) ![N, A, M, B]
    obtain ⟨J', p', i'⟩ := exists_knife (Fin (j 1)) r (f 1) (Sum.elim ![N, A, M, B] J)
    exact ⟨Fin.cons J (Fin.cons J' finZeroElim), Fin.forall_fin_two.2 ⟨p, p'⟩, fun l => i' (.inr l), Fin.forall_fin_two.2 ⟨i, fun z => i' (.inl z)⟩⟩
  have s : Indep (N.prod A) (M.prod B) := ⟨S, Class.prod _ n a, Class.prod _ m b⟩
  obtain ⟨C, rfl, ic, c⟩ := place c' c e knife d (o · 0) (o · 1) (o · 2) (o · 3) disjoint_compl_right n a m b
  obtain ⟨G, rfl, ig, g⟩ := place g' g e knife d (o · 2) (o · 3) (o · 0) (o · 1) disjoint_compl_left m b n a
  refine ⟨_, ⟨N, A, M, B, C, G, rfl, rfl, rfl, rfl, rfl, (c 0).const, (g 0).const, (c 0).le, (g 0).le, (Apart _).prod ic s, ig⟩, fun i => ?_⟩
  have p := (c i).mul (B := B) v x ((Apart _).prod ic s) (o i 2) (o i 3)
  have q := (g i).mul (B := A) x v ((Apart _).prod ig s.symm) (o i 0) (o i 1)
  rw [inf_comm G, inf_comm M, sup_comm] at q
  rw [sys_mul n a m b]
  exact ((p.sup q).mono (by rw [excess_inf_sup_of_on_compl₂ n a m b]; linarith)).sys (knife i) (by simp)

end

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω (Fin 2)} {X V C : ∀ n, Sys (Ω n)} {κ : I → ℝ} {b τ : Fin 2 → ℝ}
  {σ Λ D ε : ℝ}

theorem tendsto_raw_hullIn {j} (c : 𝓕.IsCut V j σ C X) (p : ∀ n, 0 < κ n) (l : 0 ≤ Λ) :
    Tendsto (fun n => (C n).raw (𝓕.const n) (Λ * κ n) / (κ n * (X n).rank)) 𝓕.𝒰 (𝓝 (σ * 𝓕.hullIn C κ Λ)) := by
  have := (Stable.piece_of_sub c.over c.isSub c.share).tendsto .one p l
  rw [one_mul] at this
  exact this.congr' (c.isSub.mono fun n s => by simp only [Pi.one_apply, one_mul, ← Sys.rank_mul_hull s.source (mul_nonneg l (p n).le)]; ring)

theorem hullIn_le_of_cuts {F : Fin 2 → _} {j : Fin 2 → _} {a : Fin 2 → _} (c : ∀ i, 𝓕.IsCut (F i) (j i) σ C X) (t : ∀ i, 𝓕.Timed (F i) (j i) (τ i))
    (f : ∀ i, 𝓕.Even (F i) (a i)) (s : 0 < σ) (x : 𝓕.Even X b) (o : 𝓕.Absorbed X κ) (p : ∀ n, 0 < κ n) (l : 0 ≤ Λ) :
    𝓕.hullIn C κ Λ ≤ 𝓕.hullIn C κ (∏ i, (b i - τ i * a i i)) := by
  have y := (c 0).over_left s
  obtain le | le := le_total Λ (∏ i, (b i - τ i * a i i))
  · exact hullIn_mono y p l le
  refine (Yomdin.hullIn_eq y p (Finset.prod_nonneg fun i _ => (deg_nonneg C i).trans ((c i).deg_le (t i) s x (f i) i)) le fun δ d =>
    (o.sub p x.over (half_pos s) ((c 0).half s)).hullIn_le p y d (fun K k => ⟨(((c 0).rational s x.rational).of_share d k).1, fun i => ?_⟩) le_rfl le
      (Finset.prod_nonneg fun i _ => (deg_nonneg C i).trans ((c i).deg_le (t i) s x (f i) i))).le
  obtain ⟨r, le, k⟩ := (c i).sub k
  exact k.deg_le (t i) ((mul_pos d s).trans_le le) x (f i) i

theorem exists_cut {j} {τ μ : ℝ} (t : 𝓕.Timed V j τ) (x : 𝓕.Over X) (p : ∀ n, 0 < κ n) (m : 0 ≤ μ) (l : 0 ≤ Λ)
    (h : 𝓕.hullIn (X * V) κ (μ + 1) ≤ 𝓕.hullIn (X * V) κ μ) : ∃ σ C, 𝓕.IsCut V j σ C X ∧ 𝓕.hullIn X κ Λ ≤ σ * 𝓕.hullIn C κ Λ + τ * 𝓕.hullIn (X * V) κ μ := by
  obtain ⟨σ, C, c, few⟩ := t.exists_cut x p m (lt_add_one μ) h
  refine ⟨σ, C, c, le_of_forall_pos_le_add fun δ d => ?_⟩
  rw [add_assoc]
  refine le_of_tendsto_of_tendsto (tendsto_hullIn x p l) ((tendsto_raw_hullIn c p l).add_const _) ?_
  filter_upwards [few _ (lt_add_of_pos_right _ d), c.isSub, x] with n few s x
  have := p n
  have := x.pos
  rw [Sys.hull_eq_div, div_div, mul_comm (X n).rank, div_add' _ _ _ (by positivity)]
  gcongr
  linarith [s.unnormalizedHull_le_add (mul_nonneg l (p n).le)]

theorem exists_cuts {F : Fin 2 → _} {j : Fin 2 → _} (t : ∀ i, 𝓕.Timed (F i) (j i) (τ i)) (f : ∀ i, 𝓕.Even (F i) (Pi.single i D)) (x : 𝓕.Even X b)
    (o : ∀ i, 𝓕.Absorbed (X * F i) κ) (p : ∀ n, 0 < κ n) (w : ∀ i, τ i * D < b i) (e : ε < 1) (l : 0 ≤ Λ)
    (full : (1 + τ 0 + τ 1) * ∏ i, b i ≤ 𝓕.hullIn X κ Λ + ε * ∏ i, (b i - τ i * D)) :
    ∃ σ₀ σ₁ σ C' C, 𝓕.IsCut (F 0) (j 0) σ₀ C' X ∧ 𝓕.IsCut (F 1) (j 1) σ₁ C C' ∧ 𝓕.IsCut (F 1) (j 1) σ C X ∧
      (1 - ε) * ∏ i, (b i - τ i * D) ≤ σ * 𝓕.hullIn C κ (∏ i, (b i - τ i * D)) := by
  have ⟨b0, b1⟩ := Fin.forall_fin_two.1 x.nonneg
  have ⟨t0, t1⟩ := Fin.forall_fin_two.1 fun i => (t i).nonneg
  have ⟨w0, w1⟩ := Fin.forall_fin_two.1 fun i => sub_pos.2 (w i)
  have d : 0 ≤ D := by simpa using (f 0).nonneg 0
  have gain := mul_pos (sub_pos.2 e) (mul_pos w0 w1)
  simp only [Fin.prod_univ_two] at full ⊢
  obtain ⟨σ, C', c', h⟩ := exists_cut (μ := (b 0 + D) * b 1) (t 0) x.over p (by positivity) l (by simpa using ((o 0).even p (x.mul (f 0)) (le_add_of_nonneg_right zero_le_one)).le)
  grw [hullIn_le (x.over.mul (f 0).over) p (by positivity)] at h
  have s : 0 < σ := c'.nonneg.lt_of_ne (by rintro rfl; linarith [show 0 ≤ τ 1 * (b 0 * b 1 + D * (b 0 - τ 0 * D)) by positivity])
  have s1 : σ ≤ 1 := (c'.share_le (t 0)).trans (by simpa)
  obtain ⟨ρ, C, c, h'⟩ := exists_cut (μ := (b 0 - τ 0 * D) * (b 1 + D)) (t 1) (c'.over_left s) p (by positivity) l
    ((hullIn_le_of_cuts (fun _ => c'.mul_right (f 1).over) (fun _ => t 0) (fun _ => f 0) s (x.mul (f 1)) (o 1) p (by positivity)).trans_eq (by simp))
  grw [hullIn_le (c.over.mul (f 1).over) p (by positivity)] at h'
  have key : (1 - ε) * ((b 0 - τ 0 * D) * (b 1 - τ 1 * D)) ≤ ρ * σ * 𝓕.hullIn C κ Λ := by
    linarith [mul_le_mul_of_nonneg_left h' s.le, mul_le_mul_of_nonneg_right s1 (show 0 ≤ τ 1 * ((b 0 - τ 0 * D) * (b 1 + D)) by positivity),
      show 0 ≤ τ 1 * τ 0 * D * b 1 by positivity]
  have r : 0 < ρ * σ := pos_of_mul_pos_left (gain.trans_le key) (by
    exact hullIn_nonneg (c.over_left (c.nonneg.lt_of_ne (by rintro rfl; linarith))) p l)
  have share := (c.share.mul c'.share).congr' (c.over.mono fun n o => div_mul_div_cancel₀ o.pos.ne')
  have cuts : ∀ i, 𝓕.IsCut (F i) (j i) (ρ * σ) C X := Fin.forall_fin_two.2 ⟨⟨x.over, fun η e => by
      filter_upwards [c'.cut η e, c.isSub] with n ⟨J, K, N, A, b, h, e, f⟩ s
      obtain ⟨M, m, l, e⟩ := Sys.isSub_sys_iff.1 (e ▸ s)
      exact ⟨J, M, N, A, b, h.sub m l, e, f⟩, share⟩,
    x.over, fun η e => by filter_upwards [c.cut η e, c'.isSub, (f 1).over] with n h s o using isCut_of_sub h s (𝓕.term n).rich o.source e.le, share⟩
  refine ⟨_, _, _, _, _, c', c, cuts 1, key.trans (mul_le_mul_of_nonneg_left ?_ r.le)⟩
  simpa using hullIn_le_of_cuts cuts t f r x ((o 0).incl p (x.over.mul (f 0).over) x.over (incl_mul x.over (f 0).over)) p l

end RankTwoForms.Descent.Frames

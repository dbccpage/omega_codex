import Gln.GaussianModel.Foundations.Zeros.Crossings.MovingCrossings

noncomputable section
namespace GaussianFoundations.Cross
open Filter Topology Rules Square Sheaf
variable {L : Lin} [World L] [Sheaves L] {Z : Flow} {C : Square L Z} {I : L.Sheaf Unit} {w w' η : ℝ} {S : Set Site} {A A' B₁ B₂ B' P φ ψ : Z → ℝ}
  {F F' H : Factor C}

theorem Sec.rk {N : Factor C → L.Sub Unit} (h : Sec I N) : Tendsto (fun F => rk (N F)) (wide C) (𝓝 (rk (sat I))) := by
  simpa [(Factor.width_pos _).ne'] using (h.height.div_atTop tendsto_width).const_sub (RankLattice.rk (sat I))

theorem exists_shift_disjoint (p : IsProfile φ) (q : IsProfile ψ) : ∃ u, ψ ⊓ Z.shift u φ = 0 := by
  obtain ⟨a, ha⟩ := (IsCompact.image q.compact Z.continuous_pos).bddAbove
  obtain ⟨b, hb⟩ := (IsCompact.image p.compact Z.continuous_pos).bddBelow
  refine ⟨Z.real (a - b + 1), funext fun z => le_antisymm (not_lt.1 fun h => ?_) ((q.inf (p.shift _)).nonneg z)⟩
  obtain ⟨h, h'⟩ := lt_min_iff.1 h
  have := ha ⟨z, subset_tsupport ψ h.ne', rfl⟩; have h := hb ⟨_, subset_tsupport φ h'.ne', rfl⟩
  simp at h; linarith

theorem tendsto_jets {N : Factor C → L.Sub Unit} {d} (c : ∀ G, C.Const (N G)) (t : Tendsto (fun G => G.width * (1 - rk (N G))) (wide C) (𝓝 d))
    (p : IsProfile φ) : Tendsto (fun G => G.width * (1 - rk (G.K φ ⊔ N G))) (wide C) (𝓝 0) := by
  have key (G : Factor C) (n : ℕ) (l : n * mass φ ≤ G.width) :
      ∃ ψ, IsProfile ψ ∧ mass ψ ≤ n * mass φ ∧ n * (1 - rk (G.K φ ⊔ N G)) ≤ 1 - rk (G.K ψ ⊔ N G) := by
    induction n with
    | zero => exact ⟨0, .zero, by simp⟩
    | succ n ih =>
      push_cast at l ⊢
      obtain ⟨ψ, q, m, h⟩ := ih (by linarith [mass_nonneg p])
      obtain ⟨u, z⟩ := exists_shift_disjoint p q
      have e := mass_sup_add_inf q (p.shift u); rw [z, mass_zero, mass_shift] at e
      refine ⟨_, q.sup (p.shift u), by linarith, ?_⟩
      have r := (C.tr u).rk_eq (Class.sup _ (G.alg_K φ) (C.const_alg (c G)))
      rw [(C.tr u).map_sup (G.alg_K φ) (C.const_alg (c G)), G.tr_K p, C.tr_const u (c G)] at r
      have s := rk_sup_add_inf (G.K ψ ⊔ N G) (G.K (Z.shift u φ) ⊔ N G)
      rw [← sup_sup_distrib_right, ← G.K_inf q (p.shift u) (by linarith), z] at s; simp at s
      rw [G.K_sup q (p.shift u)]
      linarith [rk_mono (le_inf (sup_le_sup_right (inf_le_left (a := G.K ψ) (b := G.K (Z.shift u φ))) (N G)) (sup_le_sup_right inf_le_right _))]
  refine tendsto_order.2 ⟨fun a h => .of_forall fun G => h.trans_le (mul_nonneg G.width_pos.le (sub_nonneg.2 (rk_le_one _))), fun ε q => ?_⟩
  obtain ⟨n, h⟩ := exists_lt_nsmul q d
  filter_upwards [wide_gt (n * mass φ), t.eventually (gt_mem_nhds h)] with G l h
  obtain ⟨ψ, -, -, k⟩ := key G n l.le
  grw [← le_sup_right (a := G.K ψ)] at k
  exact lt_of_mul_lt_mul_left (a := (n : ℝ)) (by rw [nsmul_eq_mul] at h; linarith [mul_le_mul_of_nonneg_left k G.width_pos.le]) n.cast_nonneg

theorem sup_inf_layer {X T Q : L.Sub Unit} (i : Indep X Q) (j : Indep T Q) : (X ⊔ Q) ⊓ T = X ⊓ T ⊔ Q ⊓ T := by
  rw [← sup_inf_assoc_of_le Q inf_le_right, inf_sup_indep i j, inf_assoc, inf_eq_right.2 (le_sup_left (a := T))]

theorem compare {D X₁ X₂ Y₁ Y₂ U V : L.Sub Unit} (top : sat I = ⊤) (i : Lies S I) (d : (Bdl ⊓ On Sᶜ) D) (x₁ : (Bdl ⊓ On Sᶜ) X₁) (x₂ : (Bdl ⊓ On Sᶜ) X₂)
    (y₁ : (Bdl ⊓ On Sᶜ) Y₁) (y₂ : (Bdl ⊓ On Sᶜ) Y₂) (u : Bdl U) (v : Bdl V) (u₁ : X₁ ≤ U) (u₂ : X₂ ≤ U) (v₁ : Y₁ ≤ V) (v₂ : Y₂ ≤ V) :
    Sheaf.len (sheaf X₁ ⊔ sheaf X₂) I ≤ Sheaf.len (sheaf Y₁ ⊔ sheaf Y₂) I + (Sheaf.len (sheaf U) I - Sheaf.len (sheaf U) (sheaf D ⊔ I)) +
      2 * (Sheaf.len (sheaf V) I - Sheaf.len (sheaf V) (sheaf D ⊔ I)) + height I * ((exc (X₁ ⊔ Y₁) D - rk Y₁) + (exc (X₂ ⊔ Y₂) D - rk Y₂)) := by
  have s {J K : L.Sheaf Unit} (l : I ≤ K) : sat J ≤ sat K := (le_top.trans top.ge).trans (Lax.mono _ l)
  have e J : Sheaf.len J I - Sheaf.len J (sheaf D ⊔ I) = Sheaf.len (J ⊓ (sheaf D ⊔ I)) I := by
    have := len_inf_eq J (sheaf D ⊔ I) I; rw [inf_eq_right.2 le_sup_right] at this; linarith
  have mono {J K} (l : J ≤ K) : Sheaf.len J I - Sheaf.len J (sheaf D ⊔ I) ≤ Sheaf.len K I - Sheaf.len K (sheaf D ⊔ I) := by
    rw [e, e]; exact len_mono (inf_le_inf_right _ l) le_rfl (s le_rfl)
  have near {X Y : L.Sub Unit} (x : (Bdl ⊓ On Sᶜ) X) (y : (Bdl ⊓ On Sᶜ) Y) (l : Y ≤ V) (l' : sheaf Y ≤ sheaf Y₁ ⊔ sheaf Y₂) :
      Sheaf.len (sheaf X) (sheaf Y₁ ⊔ sheaf Y₂ ⊔ (sheaf D ⊔ I)) ≤
        Sheaf.len (sheaf V) I - Sheaf.len (sheaf V) (sheaf D ⊔ I) + height I * (exc (X ⊔ Y) D - rk Y) := by
    have b := Class.sup _ (Class.sup _ x y) d
    have := len_mono (F := sheaf X ⊔ sheaf Y ⊔ sheaf D) (le_sheaf b.1 (by simp only [Hom.map_sup]; gcongr <;> exact sat_sheaf_le _)) le_rfl (s le_rfl)
    rw [exc]
    linarith [len_mono (le_refl (sheaf X)) (sup_le_sup_right l' (sheaf D ⊔ I)) (s (by order)), len_sup_eq (sheaf X) (sheaf Y) (sheaf D ⊔ I),
      len_sup_eq (sheaf X ⊔ sheaf Y) (sheaf D) I, mono (sheaf_mono v l), len_sheaf S b.1 top i b.2, len_sheaf S y.1 top i y.2, len_sheaf S d.1 top i d.2]
  have a := len_sup_eq (sheaf X₁ ⊔ sheaf X₂) (sheaf Y₁ ⊔ sheaf Y₂) (sheaf D ⊔ I)
  have b := len_mono (le_sup_left (a := sheaf X₁ ⊔ sheaf X₂) (b := sheaf Y₁ ⊔ sheaf Y₂)) (le_refl (sheaf D ⊔ I)) (s le_sup_right)
  have c := len_sup_le (F := sheaf X₁) (F' := sheaf X₂) (G := sheaf Y₁ ⊔ sheaf Y₂ ⊔ (sheaf D ⊔ I)) (s (by order)) (s (by order))
  have z := mono (bot_le (a := sheaf Y₁ ⊔ sheaf Y₂)); simp only [bot_len] at z
  linarith [near x₁ y₁ v₁ le_sup_left, near x₂ y₂ v₂ le_sup_right, mono (sup_le (sheaf_mono u u₁) (sheaf_mono u u₂))]

variable [C.Wide] [C.Subadditive] [C.Flat]

variable (C) in
theorem exists_fin_within (h : IsOpenProfile ψ) (p : 0 < η) : ∃ χ, C.Fin χ ∧ Within χ ψ ∧ mass ψ - η < mass χ := by
  obtain ⟨φ, w, m, -⟩ := h.exists_within p
  obtain ⟨χ, e, a, b⟩ := C.exists_elementary w h
  exact ⟨χ, e.fin, b, m.trans_le (mass_mono w.1 b.1 (a.le b.isOpen))⟩

theorem embed (d : Disjoint F.sites F'.sites) (d₁ : Disjoint H.sites F.sites) (d₂ : Disjoint H.sites F'.sites) (b' : C.Fin B') (p : C.Fin P)
    (top : sat (sheaf (H.K B') ⊔ sheaf (H.K P)) = ⊤) (f : C.Fin ψ) (hη : 0 < η) : ∀ᶠ α in C.thin, ∀ w, mass ψ + mass α < w → w ≤ F.width →
      mass α * (height (sheaf (H.K B') ⊔ sheaf (H.K P)) - η) ≤
        F.width * Sheaf.len (sheaf (F.K ψ ⊓ F.T w)) (sheaf (F'.Γ (F.K α)) ⊔ (sheaf (H.K B') ⊔ sheaf (H.K P))) := by
  obtain ⟨χ, wi, -, m⟩ := f.1.exists_within hη
  obtain ⟨δ, q, lead⟩ := Factor.leading (C := C) wi f.1
  filter_upwards [C.eventually_diagonal q] with α a w lt l
  have sec := (Sec.of C (H.bundle_kernel_of_finite b')).sup (Sec.of C (H.bundle_kernel_of_finite p))
  have t := sec.height; rw [top, rk_top, Nat.card_unique, Nat.cast_one] at t
  have t' := (((t.sub (tendsto_jets (fun G => by member) t wi.1.adj)).sub_const η).const_mul (mass α)).sub (tendsto_h1_adj (w := w - mass α) f (by linarith))
  simp only [sub_zero] at t'
  refine le_of_tendsto_of_tendsto t' (((Sec.of C (F.bundle_kernel_inf_truncation f l).1).len ((Sec.const (F'.const_Γ _)).sup sec) (by rw [Hom.map_sup, top]; simp)).const_mul _) ?_
  filter_upwards [wide_disjoint F.countable, wide_disjoint F'.countable] with G e₁ e₂
  have cN : C.Const (G.Γ (H.K B') ⊔ G.Γ (H.K P)) := by member
  have oN : On F.sitesᶜ (G.Γ (H.K B') ⊔ G.Γ (H.K P)) := by member
  have oN' : On F'.sitesᶜ (G.Γ (H.K B') ⊔ G.Γ (H.K P)) := by member
  have eE : G.Γ (F.K ψ ⊓ F.T w) = F.Γ (G.K (Z.adj ψ)) ⊓ F.T w := by rw [G.Γ_inf, G.Γ_eq (F.T w), Factor.symm e₁ f.1]
  have le : G.Γ (F.K ψ ⊓ F.T w) ≤ F.K α ⊔ G.K (Z.adj χ) := (G.Γ_mono inf_le_left).trans (by simpa using lead e₁ a.thin .zero .zero)
  have cE := G.const_Γ (F.K ψ ⊓ F.T w)
  have oE : On F'.sitesᶜ (G.Γ (F.K ψ ⊓ F.T w)) := by member
  generalize G.Γ (H.K B') ⊔ G.Γ (H.K P) = N, G.Γ (F.K ψ ⊓ F.T w) = E at *
  have r₁ : rk (E ⊓ (N ⊔ F'.Γ (F.K α))) ≤ rk (E ⊓ (N ⊔ F.K α)) := by
    have := h0_bot_le (Class.inf _ (C.subbundle_of_const cE) (Class.sup _ (C.subbundle_of_const cN) (F.bundle_kernel_of_finite a.fin))) F'.width_pos.le
    rw [← F'.rk_Γ (E ⊓ (N ⊔ F.K α)), F'.Γ_inf, F'.Γ_eq E, F'.Γ_sup_const (F.indep' (A := N) (B := F.K α))] at this
    exact le_of_mul_le_mul_left this F'.width_pos
  have r₂ : exc E (F.K α) + (1 - rk (F.K α)) * (rk (G.K (Z.adj χ) ⊔ N) - rk N - rk (G.K (Z.adj χ))) ≤ exc E (F'.Γ (F.K α) ⊔ N) := by
    have := excess_sup_right_le (F.K α ⊔ G.K (Z.adj χ)) (E ⊔ F.K α) N
    rw [excess_of_ge₂ (sup_le le le_sup_left), excess_of_ge₂ (sup_le_sup_right (sup_le le le_sup_left) _), sup_assoc, sup_assoc,
      (F.indep (A := F.K α) (B := G.K (Z.adj χ) ⊔ N)).rk_sup, (F.indep (A := F.K α) (B := G.K (Z.adj χ))).rk_sup] at this
    rw [sup_comm N, sup_comm N] at r₁
    rw [excess_eq_rank_sub_rank_inf₂ E (_ ⊔ _), exc]; linarith [rk_sup_add_inf E (F.K α ⊔ N), (F.indep (A := F.K α) (B := N)).rk_sup]
  have r₃ : mass α * rk (G.K (Z.adj ψ)) - h1 ⊥ (G.K (Z.adj ψ)) (w - mass α) ≤ F.width * exc E (F.K α) := by
    rw [excess_eq_rank_sub_rank_inf₂, eE, inf_right_comm, mul_sub, F.rk_Γ_T (G.K (Z.adj ψ)) l, F.rk_Γ_K (G.K (Z.adj ψ)) a.fin.profile l, h0_eq, h0_eq]
    linarith [h1_nonneg (isSubbundlePair_bot₂ (G.bundle_kernel_of_finite f.adj)) w]
  have r₄ : F.width * (1 - rk (F.K α)) = mass α := by
    rw [mul_sub, F.rk_K a.fin.profile, max_eq_left (by linarith [mass_nonneg f.profile])]; ring
  have r₅ : G.width * rk (G.K (Z.adj χ)) ≤ G.width * rk (G.K (Z.adj ψ)) + η := by
    rw [G.rk_K wi.1.adj, G.rk_K f.adj.profile, mass_adj, mass_adj]; grind
  have r₂ := mul_le_mul_of_nonneg_left r₂ F.width_pos.le
  grw [mul_add, ← r₃, ← mul_assoc, r₄] at r₂
  linarith [mul_le_mul_of_nonneg_left r₂ G.width_pos.le, mul_le_mul_of_nonneg_left r₅ a.mass_pos.le]

theorem close (d : Disjoint F.sites F'.sites) {ψ₁ φ₁ ψ₂ φ₂ : Z → ℝ} (p₁ : C.Fin ψ₁) (q₁ : C.Fin φ₁) (p₂ : C.Fin ψ₂) (q₂ : C.Fin φ₂)
    (e : ψ₁ + φ₁ = ψ₂ + φ₂) (m : mass ψ₁ + mass φ₁ ≤ w + w') (l : w ≤ F.width) (pos : 0 < w') (l' : w' ≤ F'.width) (hη : 0 < η) :
    ∀ᶠ α in C.thin, F'.width * (F.width * exc (F.K ψ₁ ⊓ F.T w ⊓ (F'.K φ₁ ⊓ F'.T w') ⊔ F.K ψ₂ ⊓ F.T w ⊓ (F'.K φ₂ ⊓ F'.T w')) (F.Γ (F'.K α))) ≤
      mass α * (w + w' - (mass ψ₁ + mass φ₁) + 3 * η) := by
  obtain ⟨χ₁, f₁, w₁, m₁⟩ := exists_fin_within C q₁.1 hη
  obtain ⟨χ₂, f₂, w₂, m₂⟩ := exists_fin_within C q₂.1 hη
  obtain ⟨χ, f, l₁, l₂, lo, hi⟩ : ∃ χ, C.Fin χ ∧ χ ≤ ψ₁ + χ₁ ∧ χ ≤ ψ₂ + χ₂ ∧ mass ψ₁ + mass φ₁ - 2 * η ≤ mass χ ∧ mass χ ≤ w + w' := by
    have a := fin_add p₁ f₁; have b := fin_add p₂ f₂
    have l := add_le_add (le_refl ψ₁) (w₁.le q₁.1)
    refine ⟨_, (a.lattice b).2.1, inf_le_left, inf_le_right, ?_, ?_⟩ <;>
    linarith [mass_sup_add_inf a.profile b.profile, mass_add p₁.profile f₁.profile, mass_add p₂.profile f₂.profile, congrArg mass e,
      mass_add p₁.profile q₁.profile, mass_add p₂.profile q₂.profile, mass_mono (a.profile.inf b.profile) (fin_add p₁ q₁).profile (inf_le_left.trans l),
      mass_mono (a.profile.sup b.profile) (fin_add p₁ q₁).profile (sup_le l (e ▸ add_le_add le_rfl (w₂.le q₂.1)))]
  have lead {ψ φ χ'} (p : C.Fin ψ) (q : C.Fin φ) (wi : Within χ' φ) (le : χ ≤ ψ + χ') : ∀ᶠ α in C.thin, ∀ᶠ G in wide C,
      G.Γ (F.K ψ ⊓ F.T w ⊓ (F'.K φ ⊓ F'.T w')) ≤ F.Γ (F'.K α ⊓ F'.T w' ⊔ G.K (Z.adj χ) ⊓ F'.T w') ⊓ F.T w := by
    obtain ⟨δ, pδ, lead⟩ := Factor.leading (C := C) wi q.1
    filter_upwards [C.eventually_diagonal pδ] with α a
    filter_upwards [wide_disjoint F.countable, wide_disjoint F'.countable] with G e₁ e₂
    have := lead e₂ a.thin .zero p.adj.profile
    grw [F'.K_zero, inf_top_eq, zero_add, Flow.shift_one, ← adj_add, G.K_anti f.adj.profile (p.profile.add wi.1).adj (adj_mono le)] at this
    grw [← sup_inf_layer (F'.indep (A := F'.K α) (B := G.K (Z.adj χ))) F'.indep, ← this]
    simp only [G.Γ_inf, F.Γ_inf]
    rw [G.Γ_eq (F.T w), G.Γ_eq (F'.T w'), F.Γ_eq (F'.T w'), F.Γ_eq (G.Γ (F'.K φ)), Factor.symm e₁ p.1]; order
  filter_upwards [lead p₁ q₁ w₁ l₁, lead p₂ q₂ w₂ l₂, F'.jets pos l' hη, C.eventually_diagonal one_pos] with α h₁ h₂ ⟨mα, _, jet⟩ a
  have bd {ψ φ} (p : C.Fin ψ) (q : C.Fin φ) := Class.inf _ (F.bundle_kernel_inf_truncation p l).1 (F'.bundle_kernel_inf_truncation q l').1
  have t := (((Sec.of C (bd p₁ q₁)).sup (Sec.of C (bd p₂ q₂))).sup (Sec.const (F.const_Γ (F'.K α)))).rk
  rw [Hom.map_sup, Hom.map_sup, sat_sheaf (bd p₁ q₁), sat_sheaf (bd p₂ q₂), sat_sheaf (F.neutral_Γ _).1] at t
  refine le_of_tendsto (((t.sub_const _).const_mul _).const_mul _) ?_
  filter_upwards [h₁, h₂, wide_disjoint F.countable, wide_disjoint F'.countable] with G h₁ h₂ e₁ e₂
  have sq := F'.subq_K_inf_T (F'.bundle_kernel_of_finite a.fin) w'
  have ad := adds_layer (isSubbundlePair_bot₂ (G.bundle_kernel_of_finite f.adj)) sq (On.indep_compl (S := G.sites) (Class.prod _ (by member) (by member)) (Class.prod _ (by member) (by member)))
  simp only [Lin.Sub.pow_unit, bot_inf_eq, sup_bot_eq] at ad
  have r₁ := ad.h0_le (a := -mass χ) ((slopesLe_iff (isSubbundlePair_bot₂ (G.bundle_kernel_of_finite f.adj))).2 (by simpa using (G.h0_K_comass f.adj.1).le)) w
  grw [rk_bot, sub_zero, mul_le_of_le_one_left (h0_nonneg sq _) (rk_le_one _), h0_le_add sq (v := -w') (by linarith), jet,
    F'.rk_jets a.fin.profile mα l'] at r₁
  have r₂ := h0_subadd (isSubbundlePair_bot₂ (F'.bundle_kernel_inf_truncation a.fin l').1) ad.isSubbundlePair_tensor w
  rw [← F.rk_Γ_T (F'.K α ⊓ F'.T w' ⊔ G.K (Z.adj χ) ⊓ F'.T w') l, ← F.rk_Γ_T (F'.K α ⊓ F'.T w') l] at r₂
  have r₃ := excess_mono₃ (sup_le h₁ h₂) (inf_le_of_left_le (b := F.T w) (F.Γ_mono (inf_le_left (a := F'.K α) (b := F'.T w'))))
  rw [excess_of_ge₂ (inf_le_inf_right _ (F.Γ_mono le_sup_left)), exc] at r₃
  have := F'.width_pos; have := a.mass_pos
  rw [← le_div_iff₀' F'.width_pos, mul_div_right_comm]
  linarith [mul_le_mul_of_nonneg_left r₃ F.width_pos.le, mul_le_mul_of_nonneg_left lo (show 0 ≤ mass α / F'.width by positivity)]

theorem twist (d : Disjoint F.sites F'.sites) (d₁ : Disjoint H.sites F.sites) (d₂ : Disjoint H.sites F'.sites) (b' : C.Fin B') (p : C.Fin P)
    (top : sat (sheaf (H.K B') ⊔ sheaf (H.K P)) = ⊤) (a : C.Fin A) (a' : C.Fin A') (b₁ : C.Fin B₁) (b₂ : C.Fin B₂) (m : mass B₁ + mass B₂ < w)
    (l : mass A + w ≤ F.width) (l' : mass A' + w ≤ F'.width) :
    F.width * Sheaf.len (cr F A B₁ B₂ (mass A + w)) (sheaf (H.K B') ⊔ sheaf (H.K P)) ≤
      F'.width * Sheaf.len (cr F' A' B₁ B₂ (mass A' + w)) (sheaf (H.K B') ⊔ sheaf (H.K P)) := by
  have em {ψ η} := embed (ψ := ψ) (η := η) d d₁ d₂ b' p top; have em' {ψ η} := embed (ψ := ψ) (η := η) d.symm d₂ d₁ b' p top
  have li : Lies H.sites (sheaf (H.K B') ⊔ sheaf (H.K P)) := by lies
  generalize sheaf (H.K B') ⊔ sheaf (H.K P) = I at *
  have n₁ := mass_nonneg b₁.profile; have n₂ := mass_nonneg b₂.profile; have pw := F.width_pos; have pw' := F'.width_pos
  rw [← sub_nonpos]
  refine ge_of_tendsto (x := 𝓝[>] (0 : ℝ)) (f := fun η => η * ((F.width + 2 * F'.width) * (height I + 1) + 8 * height I))
    (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))) ?_
  filter_upwards [Ioo_mem_nhdsGT (show 0 < w by linarith)] with η ⟨hη, lt⟩
  obtain ⟨V, v, mV⟩ : ∃ V, C.Fin V ∧ mass V = w - η := by
    obtain ⟨α, a⟩ := (C.eventually_diagonal one_pos).exists
    exact ⟨_, (a.fin.smul (div_pos (sub_pos.2 lt) a.mass_pos).le).1, by simp [a.mass_pos.ne']⟩
  have mv := mass_add a.profile v.profile; have mv' := mass_add a'.profile v.profile
  have cl {B} (b : C.Fin B) (m : mass B ≤ w) := close d (fin_add a b) (fin_add a' v) (fin_add a v) (fin_add a' b) (by abel)
    (by linarith [mass_add a.profile b.profile]) l (by linarith [mass_nonneg a'.profile]) l' hη
  obtain ⟨α, ⟨⟨g, sm⟩, em, em'⟩, c₁, c₂⟩ := ((((C.eventually_diagonal one_pos).and (C.eventually_mass_le (ε := η / (1 + η)) (by positivity))).and
    ((em (fin_add a v) hη).and (em' (fin_add a' v) hη))).and ((cl b₁ (by linarith)).and (cl b₂ (by linarith)))).exists
  rw [le_div_iff₀ (by positivity)] at sm; rw [Factor.symm d g.fin.1, g.adj] at em
  have pα := g.mass_pos; have pp := mul_pos pα hη
  have cut (F : Factor C) (d : Disjoint H.sites F.sites) {A} (a : C.Fin A) (l : mass A + w ≤ F.width) {J}
      (em : ∀ w, mass (A + V) + mass α < w → w ≤ F.width → mass α * (height I - η) ≤ F.width * Sheaf.len (sheaf (F.K (A + V) ⊓ F.T w)) J) :
      ∃ U, Bdl U ∧ On F.sites U ∧ U ≤ F.K (A + V) ⊓ F.T (mass A + w) ∧ F.width * rk U = mass α * (1 + η) ∧
        F.width * (Sheaf.len (sheaf U) I - Sheaf.len (sheaf U) J) ≤ mass α * η * (height I + 1) := by
    have le : mass (A + V) + mass α * (1 + η) ≤ mass A + w := by linarith [mass_add a.profile v.profile]
    have r := F.rk_K_T (fin_add a v).profile (le.trans l); rw [add_sub_cancel_left, max_eq_left (by positivity)] at r
    have b := (F.bundle_kernel_inf_truncation (fin_add a v) (le.trans l)).1
    refine ⟨_, b, by member, inf_le_inf_left _ (F.T_mono le), r, ?_⟩
    rw [len_sheaf H.sites b top, mul_sub, ← mul_assoc, r]; linarith [em _ (by linarith) (le.trans l)]
  obtain ⟨U, u, o, le, r, e⟩ := cut F d₁ a l em
  obtain ⟨U', u', o', le', r', e'⟩ := cut F' d₂ a' l' em'
  have oH := On.compl o d₁; have oH' := On.compl o' d₂
  have bd {B} (b : C.Fin B) := (F.bundle_kernel_inf_truncation (fin_add a b) l).1; have bd' {B} (b : C.Fin B) := (F'.bundle_kernel_inf_truncation (fin_add a' b) l').1
  have x {B} (b : C.Fin B) : (Bdl ⊓ On H.sitesᶜ) (F.K (A + B) ⊓ F.T (mass A + w) ⊓ U') :=
    ⟨Class.inf _ (bd b) u', Class.inf _ (On.compl (Class.inf _ (F.on_K _) (F.on_T _)) d₁) oH'⟩
  have y {B} (b : C.Fin B) : (Bdl ⊓ On H.sitesᶜ) (F'.K (A' + B) ⊓ F'.T (mass A' + w) ⊓ U) :=
    ⟨Class.inf _ (bd' b) u, Class.inf _ (On.compl (Class.inf _ (F'.on_K _) (F'.on_T _)) d₂) oH⟩
  have cmp := compare (D := F.Γ (F'.K α)) top li ⟨(F.neutral_Γ _).1, F.on_Γ d₁.subset_compl_left (On.compl (F'.on_K _) d₂)⟩
    (x b₁) (x b₂) (y b₁) (y b₂) u' u inf_le_right inf_le_right inf_le_right inf_le_right
  have prod (F F' : Factor C) (d : Disjoint F.sites F'.sites) (d' : Disjoint H.sites F'.sites) {U φ ψ w} (u : Bdl U) (o : On F'.sites U)
      (b : Bdl (F.K φ ⊓ F.T w)) (b' : Bdl (F.K ψ ⊓ F.T w)) : Sheaf.len (sheaf (F.K φ ⊓ F.T w ⊓ U) ⊔ sheaf (F.K ψ ⊓ F.T w ⊓ U)) I =
        rk U * Sheaf.len (sheaf (F.K φ ⊓ F.T w) ⊔ sheaf (F.K ψ ⊓ F.T w)) I := by
    have k φ := lies_sheaf (Class.inf _ (F.on_K φ) (F.on_T w))
    rw [sheaf_inf b u, sheaf_inf b' u, ← sup_inf_sheaf F.sites _ _ U (k φ) (k ψ) (On.compl o d),
      len_inf_sheaf F'.sites u (le_top.trans top.ge) (Lies.compl (Class.sup _ (k φ) (k ψ)) d.symm) (Lies.compl li d'.symm) o]
  rw [prod F F' d d₂ u' o' (bd b₁) (bd b₂), prod F' F d.symm d₁ u o (bd' b₁) (bd' b₂)] at cmp
  have near {B X D} (b : C.Fin B) (m : mass B ≤ w) (c : F'.width * (F.width * exc (X ⊓ (F'.K (A' + V) ⊓ F'.T (mass A' + w)) ⊔
      F.K (A + V) ⊓ F.T (mass A + w) ⊓ (F'.K (A' + B) ⊓ F'.T (mass A' + w))) D) ≤
        mass α * (mass A + w + (mass A' + w) - (mass (A + B) + mass (A' + V)) + 3 * η)) :
      F'.width * (F.width * (exc (X ⊓ U' ⊔ F'.K (A' + B) ⊓ F'.T (mass A' + w) ⊓ U) D - rk (F'.K (A' + B) ⊓ F'.T (mass A' + w) ⊓ U))) ≤ mass α * η * 4 := by
    grw [← le, ← le', inf_comm U, mv', mV, mass_add a.profile b.profile] at c
    have k := F'.rk_K_T (fin_add a' b).profile l'
    rw [mass_add a'.profile b.profile, max_eq_left (by linarith)] at k
    rw [(On.indep (Class.inf _ (F'.on_K _) (F'.on_T _)) o d.symm).rk_inf]
    linarith [congrArg₂ (· * ·) k r, mul_le_mul_of_nonneg_left m pp.le]
  have := height_nonneg I
  refine le_of_mul_le_mul_left ?_ (show 0 < mass α * (1 + η) by positivity)
  linear_combination F.width * F'.width * cmp + F.width * e' + 2 * F'.width * e + height I * near b₁ (by linarith) c₁ +
    height I * near b₂ (by linarith) c₂ - F.width * Sheaf.len (cr F A B₁ B₂ (mass A + w)) I * r' +
    F'.width * Sheaf.len (cr F' A' B₁ B₂ (mass A' + w)) I * r + mass α * η * ((F.width + 2 * F'.width) * (height I + 1) + 8 * height I) * hη.le

end GaussianFoundations.Cross

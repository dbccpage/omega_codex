import Gln.GaussianModel.SteinbergForms.Descent.Transport.Curve.Frames

noncomputable section

namespace SteinbergForms.Descent.Transport
open GaussianFoundations GaussianFoundations.Rules Lin.Sub Maass Filter Topology Finset

variable {L : Lin} [World L] {Z : GaussianFoundations.Flow} {C : Square L Z} {φ ψ : Z → ℝ} {δ ε : ℝ}

variable (C) in
abbrev ofSquare : Setting L Z := ⟨C.Const, C.Alg, fun z X => C.tr z X⟩

open scoped Pointwise in
theorem eventually_mass_sup (p : IsProfile φ) (q : IsProfile ψ) : ∀ᶠ z in cocompact Z, mass (Z.shift z φ ⊔ ψ) = mass φ + mass ψ := by
  filter_upwards [(p.compact.isCompact.inv.mul q.compact.isCompact).compl_mem_cocompact] with z h
  suffices e : Z.shift z φ ⊓ ψ = 0 by simpa [e] using mass_sup_add_inf (p.shift z) q
  refine le_antisymm (fun σ => not_lt.1 fun l => ?_) (le_inf (p.shift z).nonneg q.nonneg)
  exact h ⟨_, Set.inv_mem_inv.2 (subset_tsupport φ (lt_min_iff.1 l).1.ne'), σ, subset_tsupport ψ (lt_min_iff.1 l).2.ne', by simp⟩

theorem tiles_K (F : Factor C) (p : IsProfile φ) {u n : ℕ} (e : F.width = u) (m : n * mass φ = 1) :
    (ofSquare C).Tiles (F.K φ) ∧ 1 - rk (F.K φ) = mass φ / F.width := by
  have w := F.width_pos
  have n0 : 0 < n := Nat.pos_of_ne_zero fun h => by simp [h] at m
  have u1 : (1 : ℝ) ≤ u := by rw [e] at w; exact_mod_cast w
  have r : 1 - rk (F.K φ) = mass φ / F.width := by
    have := F.rk_K p
    rw [max_eq_left (by nlinarith [Nat.one_le_cast (α := ℝ).2 n0])] at this; field_simp; linarith
  have h (k : ℕ) : ∃ (z : ℕ → Z) (ψ : _), IsProfile ψ ∧ mass ψ = k * mass φ ∧ (range k).inf (fun i => C.tr (z i) (F.K φ)) = F.K ψ := by
    induction k with
    | zero => exact ⟨1, 0, .zero, by simp⟩
    | succ k h =>
      obtain ⟨z, ψ, q, m, e⟩ := h
      obtain ⟨y, s⟩ := (eventually_mass_sup p q).exists
      refine ⟨Function.update z k y, _, (p.shift y).sup q, by simp [s, m]; ring, ?_⟩
      rw [range_add_one, inf_insert, F.K_sup (p.shift y) q, ← e, F.tr_K p, Function.update_self]; congr 1
      exact inf_congr rfl fun i m => by rw [Function.update_of_ne (mem_range.1 m).ne]
  obtain ⟨z, ψ, q, s, k⟩ := h (u * n)
  refine ⟨⟨F.alg_K _, u * n, z, by rw [r, e]; push_cast; field_simp; linarith, k.trans ?_⟩, r⟩
  simpa [F.T_width] using F.K_inf_T_eq_bot q le_rfl (by simp [s, e, mul_assoc, m])

theorem eventually_thin (p : IsOpenProfile φ) (pos : 0 < mass φ) (d : 0 < δ) (s : ∀ σ, φ σ ≠ 0 → dist σ 1 ≤ δ) :
    ∃ (n : ℕ) (t : ℝ), 0 < t ∧ Thin δ 1 (t • φ) ∧ n * mass (t • φ) = 1 := by
  obtain ⟨M, b⟩ := p.bdd
  obtain ⟨n, n0, l⟩ := ((eventually_gt_atTop 0).and ((tendsto_const_div_atTop_nhds_zero_nat (M / mass φ)).eventually_le_const d)).exists
  refine ⟨n, 1 / (n * mass φ), by positivity, ⟨(p.smul (by positivity)).profile, fun σ => ?_, fun h => s _ (right_ne_zero_of_mul h)⟩, by simp; field_simp⟩
  grw [Pi.smul_apply, smul_eq_mul, b ⟨σ, rfl⟩, ← l]; apply le_of_eq; ring

variable (C) in
theorem exists_thin (d : 0 < δ) : ∃ (n : ℕ) (α : _), C.Elementary α ∧ Thin δ 1 α ∧ n * mass α = 1 := by
  obtain ⟨b, h, p, c, a, pos, s⟩ := C.exists_bump d
  obtain ⟨n, t, t0, k⟩ := eventually_thin (.of_continuous p c) (mass_pos p c pos) d s
  exact ⟨n, _, by simpa using Square.Elementary.bump 1 h p c a t0, k⟩

variable [C.Wide]

theorem exists_larger (G : Factor C) (p : IsOpenProfile ψ) (pos : 0 < ε) : ∃ δ > 0, ∃ B, G.K ψ ≤ B ∧ On G.sites B ∧ rk B - rk (G.K ψ) ≤ ε ∧
    ∀ {F : Factor C} {α φ}, Disjoint F.sites G.sites → Thin δ 1 α → IsProfile φ → F.Γ (G.K ψ) ⊓ F.K φ ≤ F.K (φ + α) ⊔ B := by
  obtain ⟨χ, -, w, e⟩ := G.exists_elementary p pos
  obtain ⟨δ, d, h⟩ := Factor.leading C w.adj p.adj
  have l := G.K_anti w.profile p.profile (w.le p)
  exact ⟨δ, d, _, l, G.on_K _, by rwa [← excess_of_ge₂ l], fun d t q => by simpa [Factor.symm d p.adj] using h d t q .zero⟩

theorem exists_diagonal (d : 0 < δ) (pos : 0 < ε) : ∃ (n : ℕ) (ψ : _), Thin δ 1 ψ ∧ n * mass ψ = 1 ∧ ∀ h ≥ (0 : ℝ), ∃ (G : Factor C) (α : _),
    (ofSquare C).Tiles (G.K α) ∧ ∀ F : Factor C, Disjoint G.sites F.sites → ∃ Δ, C.Const Δ ∧ Δ ≤ F.K ψ ⊔ G.K α ∧
      ∀ φ, IsProfile φ → F.width - mass φ = h → F.width * exc (F.K φ) Δ ≤ (1 + ε) * mass ψ := by
  obtain ⟨b, bump, p, c, a, b0, s⟩ := C.exists_bump d
  have o := IsOpenProfile.of_continuous p c
  have m0 := mass_pos p c b0
  obtain ⟨χ, w, -, big⟩ := o.exists_within (sub_pos.2 (div_lt_self m0 (show 1 < 1 + ε by linarith)))
  rw [← mass_adj, ← mass_adj, a, sub_sub_cancel] at big
  obtain ⟨n, t, t0, thin, m⟩ := eventually_thin w.adj.isOpen (big.trans' (by positivity)) d fun σ h => s σ fun z =>
    h (le_antisymm ((w.adj.le o.adj σ).trans_eq (by rw [a, z])) (w.adj.profile.nonneg σ))
  refine ⟨n, _, thin, m, fun h h0 => ?_⟩
  have w' : Within (t • χ) (t • b) := ⟨(w.isOpen.smul t0.le).profile, w.continuous.const_smul t, fun σ k =>
    mul_lt_mul_of_pos_left (w.lt σ (tsupport_mul_subset_right (f := fun _ => t) k)) t0⟩
  obtain ⟨δ', d', lead⟩ := Factor.leading C w' (o.smul t0.le)
  obtain ⟨k, α, -, thin', m'⟩ := exists_thin C d'
  obtain ⟨u, u0, wide⟩ := ((eventually_gt_atTop 0).and ((tendsto_const_div_atTop_nhds_zero_nat (h * t * mass b + C.genus * t * t)).eventually_le_const
    (mul_pos t0 (sub_pos.2 ((div_lt_iff₀ (by positivity)).1 big))))).exists
  obtain ⟨G, e, -⟩ := C.exists_factor_eq Set.countable_empty u0
  refine ⟨G, α, (tiles_K G thin'.profile e m').1, fun F d => ⟨F.Γ (G.K (t • b)), F.const_Γ _,
    by simpa [sup_comm, adj_smul] using lead d thin' .zero .zero, fun φ q r => ?_⟩⟩
  obtain ⟨bdl, low⟩ := G.ht_bump bump t0 G.width_pos.le le_rfl 1
  simp [G.T_width] at bdl low
  have r₁ := F.rk_Γ_K (G.K (t • b)) q le_rfl
  have r₂ := F.rk_K q
  have r₃ := (le_max_left ..).trans (G.rk_K (o.smul t0.le).profile).ge
  have r₄ := le_h0 (Y' := ⊥) ⟨Bdl.bot, bdl, bot_le⟩ bdl bot_le le_rfl h
  simp [F.T_width, r, h0] at r₁ r₂ r₃ r₄
  rw [← e, div_le_iff₀ G.width_pos] at wide
  rw [excess_eq_rank_sub_rank_inf₂, mul_sub, inf_comm, r₁, r₂, mass_smul]
  have := G.width_pos
  exact le_of_mul_le_mul_left (by linear_combination wide + low + h * r₃ + G.width * r₄) G.width_pos

omit [C.Wide] in
theorem sum_excess_le₃ {B B' Γ : L.Sub Unit} {T : ℕ → L.Sub Unit} {q} (l : B ≤ B') (m : Monotone T) (i : ∀ j, Indep B' (T j))
    (h : ∀ j < q, Γ ⊓ T (j + 1) ≤ T j ⊔ B') :
    ∑ j ∈ range q, exc (B ⊓ T (j + 1)) (Γ ⊔ T j) ≤ rk B' * rk (T q) - rk (Γ ⊓ T q) - (rk B' * rk (T 0) - rk (Γ ⊓ T 0)) := by
  rw [← sum_range_sub fun j => rk B' * rk (T j) - rk (Γ ⊓ T j)]; refine sum_le_sum fun j k => ?_
  have s := m j.le_succ
  have r (X) : rk (T j ⊔ X ⊓ T (j + 1)) = rk (T j) + rk (X ⊓ T (j + 1)) - rk (X ⊓ T j) := by
    rw [← rk_sup_add_inf, inf_left_comm, inf_eq_left.2 s]; ring
  refine (excess_mono₃ (c := T j ⊔ B' ⊓ T (j + 1)) (d := T j ⊔ Γ ⊓ T (j + 1)) (by order) (by order)).trans ?_
  rw [excess_of_ge₂ (sup_le le_sup_left ((le_inf (h j (mem_range.1 k)) inf_le_right).trans (sup_inf_assoc_of_le _ s).le)), r, r, (i _).rk_inf, (i _).rk_inf]; linarith

theorem framed_K (H : Factor C) {β} (el : C.Elementary β) : (ofSquare C).Framed (H.K β) := fun ε pos => by
  obtain ⟨δ, d, B₁, l₁, o₁, r₁, lead₁⟩ := exists_larger H el.isOpen pos
  obtain ⟨n, ψ, thin, m, diag⟩ := exists_diagonal (C := C) d pos
  have p := thin.profile
  have m0 : 0 < mass ψ := pos_of_mul_pos_right (m ▸ one_pos) n.cast_nonneg
  have subq : IsSubbundlePair ⊥ (H.K β) := ⟨Bdl.bot, H.subbundle_K_of_elementary el, bot_le⟩
  obtain ⟨h, hμ, tail⟩ := (tendsto_natCast_atTop_atTop.eventually ((eventually_ge_atTop (mass ψ)).and
    ((tendsto_h1 subq).eventually_le_const (show 0 < ε * mass ψ / 2 by positivity)))).exists
  obtain ⟨G, α', tiles, diag⟩ := diag h h.cast_nonneg
  refine ⟨_, h / mass ψ, tiles, fun η η0 => ?_⟩
  obtain ⟨u, hu, small⟩ := ((eventually_gt_atTop h).and ((tendsto_const_div_atTop_nhds_zero_nat (mass ψ)).eventually_le_const η0)).exists
  obtain ⟨F, e, off⟩ := C.exists_factor_eq (H.countable.union G.countable) (h.zero_le.trans_lt hu)
  obtain ⟨dH, dG⟩ := Set.disjoint_union_left.1 off
  have w := F.width_pos
  obtain ⟨Δ, const, le, big⟩ := diag F dG
  obtain ⟨tiles, r⟩ := tiles_K F p e m
  obtain ⟨δ, d, B₂, l₂, o₂, r₂, lead₂⟩ := exists_larger H el.isOpen (show 0 < ε * mass ψ / 2 / F.width by positivity)
  obtain ⟨k, α, el', thin', m'⟩ := exists_thin C d
  have P (j : ℕ) := (el'.isOpen.smul j.cast_nonneg).profile
  obtain ⟨q, last⟩ : ∃ q : ℕ, F.width - mass ((q : ℝ) • α) = h := ⟨(u - h) * k, by simp [e, mul_assoc, m', hu.le]⟩
  have r₀ : rk (F.K ((q : ℝ) • α)) = h / F.width := by rw [eq_div_iff w.ne', mul_comm, F.rk_K (P q), last]; simp
  have mono : Monotone fun j => F.K (((q - j : ℕ) : ℝ) • α) := fun _ _ l => F.K_anti (P _) (P _) fun σ =>
    mul_le_mul_of_nonneg_right (by gcongr) (thin'.profile.nonneg σ)
  refine ⟨F.sites, F.K ψ, F.Γ (H.K β), Δ, _, q, ⟨by member, by member⟩, F.on_K _, fun _ => F.on_K _, tiles, fun _ => F.alg_K _, ⟨F.const_Γ _, const⟩, mono,
    by simp, by rwa [r, e], r₀.trans_le (by rw [r]; field_simp; rfl), (eventually_mass_sup (P q) p).mono fun z s => eq_of_le_of_rk_le le_top ?_, ?_, ?_, le, ?_⟩
  · have a := F.rk_K (((P q).shift z).sup p)
    have b := rk_sup_add_inf (C.tr z (F.K ((q : ℝ) • α))) (F.K ψ)
    rw [s, ← sub_sub, last, max_eq_left (sub_nonneg.2 hμ), F.K_sup ((P q).shift z) p, ← F.tr_K (P q), mul_comm, ← eq_div_iff w.ne', sub_div] at a
    rw [(C.tr z).rk_eq (F.alg_K _), r₀, a] at b
    simp only [rk_top, Nat.card_unique, Nat.cast_one, Nat.sub_zero]; linarith only [b, r]
  · have i {B : L.Sub Unit} (o : On H.sites B) := (On.indep o (F.on_K ψ) dH).rk_sup
    have a : F.Γ (H.K β) ≤ B₁ ⊔ F.K ψ := by simpa [sup_comm] using lead₁ dH.symm thin .zero
    grw [a, excess_of_ge₂ (sup_le_sup_right l₁ _), i o₁, i (H.on_K _)]
    linarith only [mul_le_mul_of_nonneg_right r₁ (sub_nonneg.2 (rk_le_one (F.K ψ)))]
  · refine (sum_excess_le₃ l₂ mono (fun _ => On.indep o₂ (F.on_K _) dH) fun j l => (lead₂ dH.symm thin' (P _)).trans_eq ?_).trans ?_
    · rw [show q - j = q - (j + 1) + 1 by omega, Nat.cast_succ, add_smul, one_smul]
    have a := F.rk_Γ_K (H.K β) (P q) le_rfl
    have b := h0_sub_h1 ⊥ (H.K β) h
    have c := h0_sub_h1 ⊥ (H.K β) F.width
    simp only [F.T_width, last, inf_top_eq, rk_bot] at a b c
    simp only [Nat.sub_self, Nat.sub_zero, Nat.cast_zero, zero_smul, F.K_zero, inf_top_eq, rk_top, Nat.card_unique, Nat.cast_one, r₀, r]
    rw [le_div_iff₀ w] at r₂; field_simp
    linarith only [a, b, c, r₂, tail, F.rk_Γ (H.K β), h1_nonneg subq F.width, mul_le_mul_of_nonneg_right (rk_mono l₂) h.cast_nonneg]
  · rw [r, ← mul_div_assoc, le_div_iff₀' w]; exact big _ (P q) last

theorem exists_pad (s : Finset (L.Sub Unit)) (h : ∀ A ∈ s, C.Alg A ∧ Bdl A) {S : Set Site} (c : S.Countable) (pos : 0 < ε) :
    ∃ B, (ofSquare C).Tiles B ∧ (ofSquare C).Framed B ∧ On Sᶜ B ∧ ∀ A ∈ s, ∃ Γ, C.Const Γ ∧ rk A - ε ≤ rk Γ ∧ exc Γ (A ⊔ B) ≤ ε * (1 - rk B) := by
  choose T cT oT using fun X : L.Sub Unit => exists_on X
  obtain ⟨u, u0, wide⟩ := ((eventually_gt_atTop 0).and (s.eventually_all.2 fun A _ =>
    (tendsto_const_div_atTop_nhds_zero_nat (ht A)).eventually_le_const pos)).exists
  obtain ⟨F, e, off⟩ := C.exists_factor_eq (c.union (s.countable_toSet.biUnion fun A _ => cT A)) u0
  simp only [Set.disjoint_union_left, Set.disjoint_iUnion_left] at off
  have o (A) (m : A ∈ s) := On.mono (oT A) (off.2 A m).subset_compl_right
  have w := F.width_pos
  have : ∀ᶠ δ in 𝓝[>] 0, ∀ A ∈ s, ∀ α, Thin δ 1 α → exc (F.Γ A) (F.K α ⊔ A) ≤ ε / F.width * mass α := s.eventually_all.2 fun A m =>
    let ⟨_, d, v⟩ := F.values (h A m).1 (o A m) _ (div_pos pos w); mem_of_superset (Ioc_mem_nhdsGT d) fun _ l α t => v α (t.mono l.2)
  obtain ⟨δ, v, d⟩ := (this.and self_mem_nhdsWithin).exists
  obtain ⟨n, α, el, thin, m⟩ := exists_thin C d
  obtain ⟨tiles, r⟩ := tiles_K F thin.profile e m
  refine ⟨_, tiles, framed_K F el, On.mono (F.on_K _) off.1.subset_compl_left, fun A m => ⟨F.Γ A, F.const_Γ _, le_of_mul_le_mul_left ?_ w, ?_⟩⟩
  · have := le_h0 (Y' := ⊥) ⟨Bdl.bot, (h A m).2, bot_le⟩ (h A m).2 bot_le le_rfl F.width
    rw [F.rk_Γ A ⟨C.alg_reg (h A m).1, o A m⟩]; simp at this; linarith [(div_le_iff₀ w).1 (e ▸ wide A m)]
  · rw [sup_comm, r]; exact (v A m α thin).trans_eq (by ring)

end SteinbergForms.Descent.Transport

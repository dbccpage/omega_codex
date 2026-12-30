import Gln.GaussianModel.SteinbergForms.Canonical.Descent.Lemmas

noncomputable section
namespace SteinbergForms.Canonical
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filter Topology Filling
open SteinbergRankThree (Bop)

variable {n : ℕ} [n.AtLeastTwo] {ι : Type} [Finite ι] [Nonempty ι] {C : ι → Chart n} {Q : Common C} {X : Twigs Q} {θ ε η η' a a' : ℝ} {w : Fin 2 → ℝ} {U V : Set Site}

omit [Finite ι] [Nonempty ι] in
theorem Twigs.IsLine.mono {N q} {t a : Fin N → _} {B} (h : X.IsLine U θ η w q t a B) (l : η ≤ η') (d : Disjoint (allSites C) V) : X.IsLine (U ∪ V) θ η' w q t a B :=
  ⟨X.line_mono h.1 l, fun p y => let ⟨a, b, c⟩ := h.2.1 p y; ⟨On.inl a, On.inl b, (On.inl <| c ·)⟩, fun i => (h.2.2.1 i).mono l, fun p => (h.2.2.2 p).imp
    (·.union_right (d.mono_left (subset_allSites p))) <| .imp fun _ k => ⟨k.integral, by grw [← l, k.unit], ⟨k.narrow.1.mono fun _ => l, by grw [← l, k.narrow.2]⟩, k.form,
      k.near.trans l, by grw [← l, k.onto], k.kernel.trans l⟩⟩

theorem Twigs.Slow.all (slow : X.Slow) (pw : ∀ k, 0 < w k) {b} (pb : 0 < b) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ k > 0, ∀ᶠ u in 𝓝[>] (0 : ℝ),
    ∃ a' > 0, ∃ γ > 0, ∃ δ > 0, ∀ N, ∀ θ ≥ 1, ∀ ξ > 0, ξ ≤ 1 → ∀ᶠ η in 𝓝[>] 0, ∀ (U : Set Site) (q : Tuple C) (t a : Fin (N + 1) → Tuple C) (B), U.Countable →
      X.IsLine U θ η w q t a B → (∀ p, ∀ δ' ∈ Set.Icc δ δ⁻¹, (C p).Generates θ γ δ' w (a · p)) →
      ∀ (κ : Type) [Fintype κ] (G : Family C (Unit ⊕ κ)), Q.Near η G → (∀ p y, On U (G p y)) → ∀ r ∈ Set.Icc 0 θ,
      ∃ (V : Set Site) (h c s : Fin k → Tuple C), V.Countable ∧ Disjoint (allSites C) V ∧ (∀ j, Q.IsSection V θ ξ (θ * u) (fun _ => u) w q (h j) (c j) (s j)) ∧
        (∀ p, ((C p).mean fun y => clip θ (values (h · p) y) (related θ r (G p y))) ≤ b * θ) ∧
        ∀ p l, (C p).Holds θ a' l w (q p) (fun y => related θ r (G p y)) → l - 2 * b * θ ≤ (C p).reach θ (fun _ => ε - u) (w + fun _ => u) (s · p) := by
  let := Fintype.ofFinite ι
  obtain ⟨e, pe, small⟩ := exists_pos_mul_lt pb (Fintype.card ι * 4)
  filter_upwards [slow.stage pw pe, self_mem_nhdsWithin] with ε ⟨k, pk, h⟩ (pε : 0 < ε)
  refine ⟨Fintype.card (ι × Fin k), by simp [pk, Fintype.card_pos], (h.and (near_zero (f := fun u => u) (g := fun _ => e) pe)).mono fun u ⟨⟨a', pa, γ, pγ, δ, pδ, h⟩, ue⟩ =>
    ⟨a', pa, γ, pγ, δ, pδ, fun N θ θ₁ ξ pξ ξ₁ =>
    (h N θ θ₁ ξ pξ).mono fun η h U q t a B cU line gen κ _ G nG oG r hr => ?_⟩⟩
  have pθ := one_pos.trans_le θ₁
  replace h := h U q t a B cU line gen κ G nG oG r hr
  have best p : ∃ l, (C p).Holds θ a' l w (q p) (fun y => related θ r (G p y)) ∧ ∀ l', (C p).Holds θ a' l' w (q p) (fun y => related θ r (G p y)) → l' ≤ l + b * θ := by
    have z := (C p).holds_of_reach (θ := θ) (a := a') (q := q p) (I := fun y => related θ r (G p y)) (s := Fin.elim0) (v := 0) (w := w) nofun pw (by simp)
      (by simp [values, clip]; positivity)
    obtain ⟨l, m, lt⟩ := exists_lt_of_lt_csSup (s := {l | (C p).Holds θ a' l w (q p) fun y => related θ r (G p y)}) ⟨_, z⟩ (sub_lt_self _ (mul_pos pb pθ))
    refine ⟨l, m, fun l' m => (le_csSup ⟨θ * (C p).vol ((fun _ => ε - u) + (w + fun _ => u)) + 4 * e * θ, fun l m => ?_⟩ m).trans (sub_le_iff_le_add.1 lt.le)⟩
    obtain ⟨_, _, _, _, -, -, sec, -, big⟩ := h p l m
    exact sub_le_iff_le_add.1 (big.trans ((C p).reach_le (fun j => ((sec j).num p).1) pθ.le _))
  choose l holds best using best
  choose V f c s cV dV sec inside big using fun p => h p _ (holds p)
  let E := (Fintype.equivFin (ι × Fin k)).symm
  refine ⟨⋃ p, V p, f.uncurry ∘ E, c.uncurry ∘ E, s.uncurry ∘ E, Set.countable_iUnion cV, Set.disjoint_iUnion_right.2 dV, fun j => (sec ..).mono (Set.subset_iUnion V _) le_rfl,
    fun p => ?_, fun p l' m => le_trans ?_ ((C p).reach_comp (fun j => ((sec (E j).1 (E j).2).num p).1) fun j => E.symm (p, j))⟩
  · refine ((C p).mean.mono (g := fun y => ∑ o, clip θ (values (f o · p) y) (related θ r (G p y))) fun y => ?_).trans (by
      grw [Weight.map_sum, Finset.sum_le_sum fun o _ => inside o p, ue, ← small]; simp; linarith)
    have i o : values (f o · p) y ≤ ball (-1) := Finset.sup_le fun j _ => by grw [(sec o j).above p y, ξ₁]
    have l := ((nG.lattice oG hr).le p y).1
    have w := Finset.sup_le (s := .univ) fun o _ => i o
    have le : values (fun j => (f.uncurry ∘ E) j p) y ≤ Finset.univ.sup fun o => values (f o · p) y :=
      Finset.sup_le fun j _ => Finset.le_sup_of_le (Finset.mem_univ (E j).1) (Finset.le_sup_of_le (Finset.mem_univ (E j).2) le_rfl)
    simp only [clip_eq_len (le.trans w) l, clip_eq_len (i _) l]
    exact (len_mono_left le _ (torsion w l)).trans (len_finsetSup_le _ _ _ fun o _ => torsion (i o) l)
  · have : (1 : ℝ) ≤ Fintype.card ι := Nat.one_le_cast.2 Fintype.card_pos
    simp only [Equiv.apply_symm_apply]; linear_combination big p + best p l' m + θ * small + 4 * e * θ * this

omit [Finite ι] [Nonempty ι] in
theorem reaches [Q.Full] {k N} {q F : Tuple C} {h c s : Fin k → Tuple C} (pk : 0 < k) (l : k ≤ N) (near : ∀ j, Q.NearMap (η / 2) (fun p y => Bop.val (h j p y)) ∧ (h j).Above (-η) ∧ (h j).HasValuesOnCountablePart .univ)
    (form : ∀ p j, (C p).Narrow θ η (c j p) ∧ (C p).IsForm (w + fun _ => ε) (s j p) ∧ (C p).size θ (s j p - q p * h j p * c j p) ≤ η) (η₁ : η ≤ 1) (iF : F.Above 0)
    (inside : ∀ p, ((C p).mean fun y => clip θ (values (h · p) y) ((Bop.val (F p y)).submodulePreimage (ball θ))) ≤ a * θ)
    (big : ∀ p u r v, (C p).IsForm (fun _ => a') u ∧ θ - a' * θ ≤ (C p).size θ u → (C p).IsForm v r → (C p).length θ !![F p * u; r] ≤ (C p).size θ r + a' * θ →
      θ * (C p).vol w ≤ (C p).vol 1 * ((C p).image θ w (w + v) !![r] + a * θ) + (C p).reach θ (fun _ => ε) (w + fun _ => ε) (s · p)) (pw : ∀ k, 0 < w k) :
    Q.rational.Reaches θ η ε w N q F a a' := by
  let f (j : Fin N) : Fin k := ⟨j % k, Nat.mod_lt _ pk⟩
  have e j : f (Fin.castLE l j) = j := Fin.ext (Nat.mod_eq_of_lt j.2)
  refine ⟨h ∘ f, s ∘ f, c ∘ f, (near <| f ·), fun p => ⟨(form p <| f ·), ?_, fun u r v x y z => ?_⟩⟩
  · let := (C p).datum
    refine ((C p).length_eq ..).trans_le (((C p).mean.mono fun y => ?_).trans (inside p))
    have i : values (h · p) y ≤ ball (-1) := Finset.sup_le fun j _ => by grw [(near j).2.1 p y, η₁]
    have b := (act_mono _ i).trans (act_ball_le (iF p y) _)
    have l : values (fun j => F p * (h ∘ f) j p) y ≤ (Bop.val (F p y)).act (values (h · p) y) :=
      Finset.sup_le fun j _ => (act_comp ..).trans_le (act_mono _ (Finset.le_sup_of_le (Finset.mem_univ (f j)) le_rfl))
    rw [valueAt_row, act_rowAt, clip_eq_len (l.trans b) le_rfl, clip_eq_len i (act_le_iff.1 (act_ball_le (iF p y) θ)), ← len_image _ _ _ (torsion b le_rfl)]
    exact len_mono_left l _ (torsion b le_rfl)
  have pos := (C p).vol_pos (w := 1) (by simp)
  have m := (C p).reach_comp (θ := θ) (u := fun _ => ε) (fun j => (form p (f j)).2.1) (Fin.castLE l)
  have vol : (C p).vol w = (C p).vol 1 * (∏ k, w k) ^ (n - 1) := by
    let := (C p).datum
    simp only [Chart.vol, (C p).Y.rk_frame]
    simp [Chart.div, Divisor.volume, ((C p).scale_pos _).le, (mul_pos ((C p).scale_pos _) (pw _)).le, -Fin.prod_univ_two, Equiv.prod_comp (C p).swap w, Finset.prod_pow,
      Finset.prod_mul_distrib, mul_pow, mul_assoc]
  simp only [e] at m
  rw [(C p).image_eq (v := w + fun _ => ε) _ (by ext; simp; ring)]
  have := big p u r v x y z
  simp only [Function.comp]; field_simp; rw [vol] at this; linarith

set_option maxHeartbeats 600000 in
theorem Twigs.spans [Q.Full] (slow : X.Slow) (pure : X.Pure) : Q.rational.Spans := by
  intro w pw a pa
  obtain ⟨N, pure⟩ := pure w pw
  have pV p := (C p).vol_pos (w := 1) (by simp)
  have w₀ : 0 ≤ w := (pw · |>.le)
  obtain ⟨b, pb, b₁, hb⟩ := exists_small (p := fun b => 2 * b ≤ a ∧ ∀ p, 6 * b ≤ (C p).vol 1 * a)
    ((near_zero (by simpa)).and (eventually_all.2 fun p => near_zero (by simpa using mul_pos (pV p) pa)))
  have grow := eventually_all.2 fun p => near_zero (f := fun x => (C p).vol (w + fun _ => x) + x * (C p).vol w) (g := fun _ => (C p).vol w + b) (by simpa [← Pi.zero_def])
  obtain ⟨ε', pε₁, ⟨k₁, -, first⟩, hε₁⟩ := exists_small ((slow.all pw pb).and grow)
  obtain ⟨u₁, pu₁, ⟨a₁, pa₁, γ₁, pγ₁, δ₁, pδ₁, first⟩, hu₁⟩ := exists_small (first.and (Ioo_mem_nhdsGT pε₁))
  obtain ⟨a', pa', ha', half⟩ := exists_small (grow.and (near_zero (f := (2 * ·)) (g := fun _ => a₁) (by simpa using pa₁)))
  refine ⟨a', pa', fun θ θ₁ => Eventually.frequently ?_⟩
  have pθ := one_pos.trans_le θ₁
  filter_upwards [slow.all pw pb, Ioo_mem_nhdsGT one_pos] with ε ⟨k₂, pk₂, second⟩ ⟨pε, ε₁⟩
  refine ⟨k₂ + (N ε ε + 1), Eventually.frequently ?_⟩
  filter_upwards [(TendstoNhdsWithinIoi.mul_const (inv_pos.2 pθ) (tendsto_id (x := 𝓝[>] (0 : ℝ)))).eventually (by rw [zero_mul]; exact second), Ioo_mem_nhdsGT pε]
    with η ⟨a₂, pa₂, γ₂, pγ₂, δ₂, pδ₂, second⟩ ⟨pη, ηε⟩
  have η₁ := (ηε.trans ε₁).le
  obtain ⟨u, eu, pu, lu, θu⟩ : ∃ u, id η * θ⁻¹ = u ∧ 0 < u ∧ u ≤ η ∧ θ * u = η := ⟨η / θ, rfl, by positivity, div_le_self pη.le θ₁, by field_simp⟩
  rw [eu] at second
  obtain ⟨η₂, pη₂, second⟩ := exists_small (second (N γ₂ δ₂) θ θ₁ _ (half_pos pη) ((half_le_self pη.le).trans η₁))
  obtain ⟨ξ, pξ, ξ₁, ξ₂, ξ₃⟩ := exists_small (p := fun ξ => ξ ≤ 1 ∧ Fintype.card (Fin k₁) * ξ ≤ η₂ ∧ (Fintype.card (Fin k₁) + 1) * ξ ≤ a₂ * θ)
    ((near_zero one_pos).and ((near_zero (by simpa)).and (near_zero (by simpa using mul_pos pa₂ pθ))))
  obtain ⟨e, pe, first, e₁, e₂, e₃⟩ := exists_small ((first (N γ₁ δ₁) θ θ₁ ξ pξ ξ₁).and (q := fun e => e ≤ η₂ ∧ e ≤ η / 2 ∧ e ≤ a' * θ)
    ((near_zero pη₂).and ((near_zero (half_pos pη)).and (near_zero (by positivity)))))
  have eη := e₂.trans (half_le_self pη.le)
  refine ⟨e, pe, fun F S cS nF iF oF off => ?_⟩
  obtain ⟨W, cW, sW, dW, oF⟩ : ∃ W : Set Site, W.Countable ∧ W ⊆ S ∧ Disjoint (allSites C) W ∧ ∀ p y, (F p y).On W := by
    classical
    let := Fintype.ofFinite ι
    obtain ⟨W, s, -, o⟩ := oF
    refine ⟨S \ ⋃ p ∈ Finset.univ, (C p).sites, cS.mono Set.sdiff_subset, Set.sdiff_subset, by simp [allSites, -Set.disjoint_iUnion_left, Set.disjoint_sdiff_right], fun p y => ?_⟩
    induction (Finset.univ : Finset ι) using Finset.induction with
    | empty => exact On.mono (o p y) (by simpa)
    | insert r _ _ ih =>
      obtain ⟨W, s, -, o⟩ := off r
      exact On.mono (On.inter ih (On.mono (o p y) s)) (by rw [Finset.set_biUnion_insert]; tauto_set)
  obtain ⟨U, q, cU, dU, pure⟩ := pure θ θ₁ e pe {(γ₁, δ₁), (γ₂, δ₂), (ε, ε)} S cS
  obtain ⟨t₁, f₁, B₁, l₁, g₁⟩ := pure γ₁ pγ₁ δ₁ pδ₁ (by simp)
  obtain ⟨t₂, f₂, B₂, l₂, g₂⟩ := pure γ₂ pγ₂ δ₂ pδ₂ (by simp)
  obtain ⟨t, f, B, ⟨-, on, near, line⟩, gen⟩ := pure ε pε ε pε (by simp)
  choose c₀ line using (line · |>.2)
  have iq p y := ((line p).integral y).1
  refine ⟨q, fun p y => (iq p y).trans (by gcongr; linarith), ⟨U, dU.subset_compl_left, cU, (on · · |>.2.1)⟩, fun p => by grw [← eη, (line p).unit], ?_, ?_⟩
  · obtain ⟨V₁, h₁, c₁, s₁, cV₁, dV₁, sec₁, in₁, big₁⟩ := first _ q t₁ f₁ B₁ (cU.union cW) (l₁.mono le_rfl dW) g₁ Unit (fun p y => (Bop.val (F p y)).graph)
      (Common.Near.mono nF (half_le_self pe.le)) (On.inr <| oF · ·) θ ⟨pθ.le, le_rfl⟩
    obtain ⟨V, h, c, s, cV, -, sec, in₂, big₂⟩ := second _ q t₂ f₂ B₂ (cU.union cV₁) (l₂.mono e₁ dV₁) g₂ _ (fun p y => (rowAt (h₁ · p) y).graph.relSymm)
      (((near_rowAt fun j => (sec₁ j).near).comap _).mono ξ₂ fun _ _ => rfl) (fun p y => letI := (C p).datum; Class.comap _ (On.inr (on_rowAt fun j => (sec₁ j).on p y))) 0 ⟨le_rfl, pθ.le⟩
    replace sec j := θu ▸ sec j
    have sec' j := (sec j).mono subset_rfl (half_le_self pη.le)
    refine reaches (c := c) (s := s) pk₂ le_self_add (fun j => ⟨(sec j).near, (sec' j).above, V, by simp, cV, (sec j).on⟩)
      (fun p j => ⟨((sec j).denom p).imp_left (·.mono fun _ => lu), ((sec' j).num p).imp_left (·.mono (add_le_add le_rfl fun _ => lu.trans ηε.le))⟩) η₁ iF (fun p => ?_)
      (fun p x r v hx hr k => ?_) pw
    · let := (C p).datum
      have x := in₁ p; have y := in₂ p
      simp only [related_graph (iF p _), related_symm, act_rowAt] at x y
      grw [(C p).mean.mono fun y => clip_le_clip_sup_ball_add (M := values (h · p) y) (N := values (h₁ · p) y) (Finset.sup_le fun j _ => by grw [(sec' j).above p y, η₁])
        (Finset.sup_le fun j _ => by grw [(sec₁ j).above p y, ξ₁]) (act_le_iff.1 (act_ball_le (iF p y) θ)), Weight.map_add, x, y, ← b₁]
      linarith
    have a₁ := big₁ p _ (((C p).holds_of_kernel (U := W) pθ pw pa'.le (fun y => ⟨iq p y, On.mono (on p y).2.1 (by sites)⟩)
      (fun y => ⟨iF p y, oF p y⟩) (by grw [← e₃, (line p).unit]) hx hr k).mono (mul_le_mul_of_nonneg_right half pθ.le))
    have sum : ((fun _ => ε' - u₁) + (w + fun _ => u₁)) = w + fun _ => ε' := by ext; simp; ring
    have a₂ := big₂ p _ ((C p).holds_of_reach (fun j => ((sec₁ j).num p).1) (fun _ => sub_pos.2 hu₁.2) ((le_add_of_nonneg_right fun _ => pε₁.le).trans sum.ge)
      (((C p).near_values pθ pξ.le ξ₁ (iq p) (fun j => (sec₁ j).above p) (fun j => ((sec₁ j).denom p).1) fun j => (sec₁ j).num p).trans ξ₃))
    have a₃ := (C p).reach_mono (fun j => ((sec j).num p).1) (add_nonneg w₀ fun _ => pu.le) (add_le_add le_rfl fun _ => lu.trans ηε.le) (fun _ => sub_le_self ε pu.le) pθ
    have := (C p).vol_nonneg w
    rw [sum] at a₂
    linear_combination a₁ + a₂ + a₃ + θ * (hb p + ha' p + hε₁ p + (C p).vol w * pε₁.le)
  refine reaches (h := t) (c := fun _ => c₀) (s := f) (Nat.succ_pos _) le_add_self (fun j => ⟨(near j).mono e₂, fun p y => (((line p).integral y).2 j).trans (by gcongr; linarith),
    U, by simp, cU, (on · · |>.2.2 j)⟩) (fun p j => ⟨⟨(line p).narrow.1.mono fun _ => eη, by grw [← eη, (line p).narrow.2]⟩,
      ((line p).form j).mono (le_add_of_nonneg_right fun _ => pε.le), le_trans ?_ ((line p).near.trans eη)⟩) η₁ (by simp [Tuple.Above, Bop.lattice]) (fun p => ?_)
    (fun p x r v _ _ _ => ?_) pw <;> let := (C p).datum
  · rw [Chart.size_eq, Chart.length_eq]
    refine (C p).mean.mono fun y => len_mono_left (inf_le_inf_right _ ?_) _ (torsion inf_le_right le_sup_right)
    rw [valueAt_row, act_rowAt]; exact Finset.le_sup_of_le (Finset.mem_univ j) le_rfl
  · simp [clip, show (0 : (C p).K.Map Unit Unit).submodulePreimage (ball θ) = ⊤ from top_unique (act_le_iff.1 (by simp))]; positivity
  · have i : 0 ≤ (C p).image θ w (w + v) !![r] := div_nonneg (len_nonneg ..) (rk_nonneg _)
    have := pV p
    linear_combination (gen p ε ⟨le_rfl, ε₁.le.trans ((one_le_inv₀ pε).2 ε₁.le)⟩).le + (C p).vol 1 * i + θ * (C p).vol_mono (le_add_of_nonneg_right fun _ => pε.le : w ≤ _) +
      (C p).reach_mono (line p).form w₀ (le_add_of_nonneg_right fun _ => pε.le) (le_refl fun _ => ε) pθ

end SteinbergForms.Canonical

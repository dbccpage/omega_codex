import Gln.GaussianModel.SteinbergForms.Lifting.Toric.NearlySurjectivePower

noncomputable section
namespace SteinbergForms.Lifting.Toric
open CategoryTheory Limits RamanujanBound Finset Degrees Exp Scheme Filter Topology
open scoped NNRat

variable {n W q : ℕ} {Y : Scheme n} {C : LenCat ℚ} (N : Y.forms.Mod C) {S : Fin 2 → Finset (Fin n)} {t : ℚ≥0} {e m : Exp n} {a b : Weight}

variable (Y) in
def ratio (a b : Exp n) (d : Weight) : Set Y.B := {x | ∃ (e : Exp n) (c : Weight), ∃ s ∈ Y.sec c, a ≤ e + b ∧ e.deg + c = d ∧ x = Y.mono e * s}

variable (Y) in
abbrev ratios (ν : ℕ → Exp n) (h : Antitone ν) : Steps Y.forms where
  I i j d := .span ℚ (ratio Y (ν i) (ν j) d)
  le := @fun _ _ _ => Submodule.span_le.2 (by rintro _ ⟨e, c, s, m, -, rfl, rfl⟩; exact Y.forms.mul_mem (Y.mono_sec e) m)
  back l s m := Submodule.subset_span ⟨0, _, s, m, by simp [h l, Y.mono_zero]⟩
  mul_mem p q := by
    refine Submodule.span_mono ?_ ((Submodule.span_mul_span ..).le (Submodule.mul_mem_mul p q))
    rintro _ ⟨_, ⟨e, c, s, m, l, rfl, rfl⟩, _, ⟨e', c', t, m', l', rfl, rfl⟩, rfl⟩
    exact ⟨e + e', _, _, Y.forms.mul_mem m m', by grw [l', l, add_comm e e', add_assoc], by rw [deg_add, add_add_add_comm],
      Y.mono_add .. ▸ (Y.mono_comm e' s).symm.mul_mul_mul_comm ..⟩

theorem tame_ratios {ν : ℕ → Exp n} (h) (tame : Tame Y.sec 1) {i} (l : (ν i).deg ≤ b) (j) : Tame ((ratios Y ν h).I i j) (b + 1) := fun _ =>
  Submodule.span_le.2 <| by
    rintro _ ⟨e, c, s, m, le, rfl, rfl⟩
    obtain ⟨f, rfl⟩ := exists_add_of_le (tsub_le_iff_right.2 le)
    refine low_map (.mulLeft ℚ _) (tame _ m) fun e c t p m eq => ?_
    convert mul_mem_low (I := (ratios Y ν h).I i j) (e := f + e) (add_le_add (le_trans (fun _ => sum_le_sum fun _ _ => tsub_le_self) l) p)
      (Submodule.subset_span ⟨ν i - ν j, c, t, m, le_tsub_add, rfl, rfl⟩) (d := (ν i - ν j + f).deg + _) ?_ using 1
    · simp only [LinearMap.mulLeft_apply, ← mul_assoc, ← Y.mono_add, add_rotate (ν i - ν j)]
    · change _ + ((ν i - ν j).deg + c) = _; simp only [← eq, deg_add]; abel

abbrev images (ν : ℕ → Exp n) (h) : (ratios Y ν h).Chain N where
  Q i a := Abelian.coimage (N.act a (a + (ν i).deg) (Y.mono (ν i)))
  π _ _ := Abelian.coimage.π _
  epi _ _ := inferInstance
  desc {i j d s} a m := by
    refine ⟨_, cokernel.π_desc _ _ ?_⟩
    have mem {s} (m : s ∈ (ratios Y ν h).I i j d) : s ∈ Y.forms.hom a (a + d) := Forms.mem_hom ((ratios Y ν h).le m)
    induction m using Submodule.span_induction with
    | zero => simp
    | add _ _ p q u v => simp [N.act_add (mem p) (mem q), u, v]
    | smul c _ p u => simp [N.act_smul c (mem p), u]
    | mem _ m =>
      obtain ⟨e, c, s, m, l, rfl, rfl⟩ := m; obtain ⟨f, eq⟩ := exists_add_of_le l
      refine zero_of_comp_mono (Abelian.factorThruCoimage _) ?_
      rw [Category.assoc, Category.assoc, Abelian.coimage.fac, act_act N (Y.forms.mul_mem (Y.mono_sec e) m) (Y.mono_sec _) rfl rfl, ← mul_assoc,
        ← Y.mono_add, add_comm _ e, eq, Y.mono_add, mul_assoc, Y.mono_comm (ν i), ← act_act N (Y.mono_sec _) (Y.forms.mul_mem (Y.mono_sec f) m) rfl,
        kernel.condition_assoc, zero_comp]
      rw [← add_assoc, add_assoc a, ← deg_add, ← eq, deg_add]; abel

def reach (b : Weight) (e : Exp n) : ℝ := rank (N.act (b - e.deg) b (Y.mono e))

theorem reach_eq (h : a + e.deg = b) : reach N b e = rank (N.act a b (Y.mono e)) := by subst h; rw [reach, add_tsub_cancel_right]

theorem reach_le (l : (e + m).deg ≤ b) : reach N b (e + m) ≤ reach N b e := by
  obtain ⟨a, rfl⟩ := exists_add_of_le l
  have h : a + m.deg + e.deg = (e + m).deg + a := by rw [deg_add]; abel
  rw [reach_eq N (add_comm ..), reach_eq N h, Y.mono_add, ← act_act N (Y.mono_sec m) (Y.mono_sec e) rfl h]; exact rank_comp_le_right ..

theorem exists_scale (W) {θ} (pos : 0 < θ) : ∃ L, ∀ ⦃Y : Scheme n⦄ {C : LenCat ℚ} {N : Y.forms.Mod C} {χ}, Regular (W + (n + 1)) N χ →
    ∀ (e : ℕ → Exp n), (∀ j, e (j + 1) = e j + e j) → (∀ j ∈ range L, (e j + e j).deg ≤ 1) →
      ∃ j ∈ range L, ∀ b, weight b ≤ W → reach N (weight b + 1) (e j) - reach N (weight b + 1) (e j + e j) ≤ θ * χ (total n) := by
  obtain ⟨L, big⟩ := exists_lt_nsmul pos (bound (∑ b ∈ Nets.window (Fin 2) W, ch n (signed (weight b + 1))))
  refine ⟨L + 1, fun Y C N χ reg e two small => ?_⟩
  let f j := ∑ b ∈ Nets.window (Fin 2) W, reach N (weight b + 1) (e j)
  obtain ⟨j, m, l⟩ : ∃ j ∈ range (L + 1), f j - f (j + 1) ≤ θ * χ (total n) := exists_le_of_sum_le nonempty_range_add_one <| by
    have a : f 0 ≤ χ (∑ b ∈ Nets.window (Fin 2) W, ch n (signed (weight b + 1))) := (map_sum χ ..).ge.trans' (sum_le_sum fun b m =>
      (rank_le_tgt _).trans (reg.len (by push_cast; exact add_le_add (mem_window.1 m) le_add_self)).le)
    have p := reg.nonneg
    grw [sum_range_sub', sub_le_self _ (sum_nonneg fun _ _ => rank_nonneg _ : 0 ≤ f (L + 1)), a, (le_abs_self _).trans (reg.abs_le _), big]
    simp; nlinarith
  refine ⟨j, m, fun b p => le_trans ?_ l⟩
  simp only [f, two, ← sum_sub_distrib]
  exact single_le_sum (f := fun b => reach N (weight b + 1) (e j) - reach N (weight b + 1) (e j + e j))
    (fun _ _ => sub_nonneg.2 (reach_le N (le_add_left (small j m)))) (mem_window.2 p)

variable {N} in
theorem Stratum.mono {D : LenCat ℚ} {M : Y.forms.Mod D} {κ ε} (h : Stratum N q κ S ε) (a : ann N ≤ ann M) (l : ε ≤ t) : Stratum M q κ S t :=
  ⟨fun p i => (h.incident (l.trans p) i).imp fun _ => .imp_right (a _ ·), fun p => a _ ((h.dead p).mono fun _ _ => mul_le_mul_left l _)⟩

variable (W q S) in
def Small : Prop := ∀ κ r, ∀ η > 0, ∀ᶠ ε in 𝓝[>] 0, ∀ ⦃Y : Scheme n⦄ {C : LenCat ℚ} {N : Y.forms.Mod C} {χ}, Tame Y.sec 1 → Regular W N χ →
  Stratum N q κ S ε → |χ (r * β n q)| ≤ η * χ (total n)

theorem Small.eventually (h : Small W q S) : ∀ᶠ W in atTop, Small W q S :=
  (eventually_ge_atTop W).mono fun _ l κ r η p => (h κ r η p).mono fun _ h _ _ _ _ t reg => h t (reg.mono l)

variable (q S) in
theorem small [NeZero n] [NeZero q] : ∀ᶠ W in atTop, Small W q S := by
  induction S using WellFoundedLT.induction with | _ S ih
  by_cases! ne : ∃ k, S k = ∅
  · obtain ⟨k, e⟩ := ne
    refine Small.eventually (W := n * n + (n + 1)) fun κ r η _ => (eventually_small 1 (u := 1) fun _ => one_pos).mono fun ε l Y C N χ _ reg st => ?_
    suffices χ = 0 by simp [this]
    refine functional_ext fun a le => (reg.len (le_trans le (cast_le (W := n) (by omega)))).symm.trans ((len_nonneg _).antisymm' ?_)
    let y (i : Fin (n * n)) := Y.mono (pure (1 : ℕ) (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)
    have z i : y i ∈ ann N (1 : ℕ) := by
      have this (i j) : IsAnnihilatedByMonomial N (pure (1 : ℕ) i j) := (st.dead (k := k) (i := ![i, j] k) (by simp [e])).mono
        (smul_coord_le.2 (by fin_cases k <;> simpa [pure, coord] using l 0))
      simpa only [IsAnnihilatedByMonomial, deg_pure] using this ..
    have := N.rank_le_sum (isChain_of (A := Y.forms) (z · |>.1) (fun _ => Y.mono_comm _) a) (𝟙 _)
    rw [reg.segre 1 y le_self_add (by omega) (z · |>.1) (fun _ => Y.mono_comm _) (fun i j => ⟨finProdFinEquiv (i, j), by simp only [y, Equiv.symm_apply_apply]⟩) a
      (le_trans le (cast_le (W := n) (by omega))), zero_smul, add_zero, one_smul] at this
    simpa only [(z _).2, comp_zero, rank_zero, sum_const_zero, add_zero, rank_id] using! this
  obtain ⟨W₀, top⟩ := exists_top q ne
  have less {k i} (m : i ∈ S k) : Function.update S k ((S k).erase i) < S := update_lt_self_iff.2 (erase_ssubset m)
  obtain ⟨W, big, ih⟩ := ((eventually_ge_atTop (W₀ + (n + 1))).and (eventually_all.2 fun T => eventually_all.2 (ih T))).exists
  obtain ⟨W', U, K, unit, K₀, pieces⟩ := exists_pieces n W (n + 1) (by omega)
  refine Small.eventually (W := W₀ + W' + (n + 1)) fun κ r η pos => ?_
  obtain ⟨r, rfl⟩ := unit.dvd (a := r)
  obtain ⟨η', η₀, lt⟩ := exists_pos_mul_lt pos (2 * (bound (U * total n) + 1))
  obtain ⟨θ, θ₀, top⟩ := top κ r η' η₀; obtain ⟨θ', θ₁, lt'⟩ := exists_pos_mul_lt θ₀ K; obtain ⟨L, scale⟩ := exists_scale (n := n) (W₀ + W') θ₁
  have good := top.and ((eventually_all.2 fun T => eventually_all.2 fun l => ih T l κ r η' η₀).and
    ((eventually_small (all S + all S).deg (u := 1) fun _ => one_pos).and self_mem_nhdsWithin))
  obtain ⟨t, good⟩ := ((range L).eventually_all.2 fun j _ => Tendsto.eventually (f := fun t : ℚ≥0 => 2 ^ j * t) (l₁ := 𝓝[>] 0)
    ((Continuous.tendsto' (by fun_prop) _ _ (mul_zero _)).inf (by simp)) good).exists
  filter_upwards [(range L).eventually_all.2 fun j m => (good j m).1.and (nhdsWithin_le_nhds (eventually_le_nhds (good j m).2.2.2))]
    with ε top Y C N χ tame reg st
  obtain ⟨j, m, gap⟩ := scale reg (fun j => (2 ^ j * t) • all S) (fun _ => by module) fun j m => by simpa only [← smul_add, deg_smul] using (good j m).2.2.1
  obtain ⟨-, ih, le, -⟩ := good j m; obtain ⟨top, εt⟩ := top j m; generalize 2 ^ j * t = t at gap ih le top εt
  rw [← deg_smul, smul_add] at le
  let ν (j : ℕ) : Exp n := fun k i => if j ≤ finProdFinEquiv (k, i) then (t • all S) k i else 0
  have anti : Antitone ν := fun a b l k i => by simp only [ν]; split_ifs <;> first | omega | simp
  have first : ν 0 = t • all S := by ext; simp [ν]
  have last : ν (2 * n) = 0 := funext₂ fun _ _ => ite_eq_right (Fin.is_lt _).not_ge
  have next j : ∃ k, ∃ i ∈ S k, ν j ≤ t • coord k i + ν (j + 1) := by
    obtain ⟨k, i, m, h⟩ : ∃ k, ∃ i ∈ S k, ∀ a, a.2 ∈ S a.1 → j = finProdFinEquiv a → a = (k, i) := by
      by_cases! h : ∃ a, a.2 ∈ S a.1 ∧ j = finProdFinEquiv a
      · obtain ⟨a, m, rfl⟩ := h; exact ⟨_, _, m, fun _ _ e => finProdFinEquiv.injective (Fin.ext e.symm)⟩
      · exact ⟨0, (ne 0).imp fun _ m => ⟨m, fun a m e => (h a m e).elim⟩⟩
    refine ⟨k, i, m, fun l o => ?_⟩
    by_cases p : o ∈ S l; swap; · simp [ν, all, p]
    by_cases e : j = finProdFinEquiv (l, o)
    · cases h (l, o) p e; exact le_add_right (by simp only [ν]; split_ifs <;> simp [all, p, coord])
    · exact le_add_left (by simp only [ν]; split_ifs <;> first | omega | simp)
  clear_value ν
  obtain ⟨P⟩ := pieces (images N ν anti) (2 * n) (fun i j => Nat.cast_succ (R := Weight) n ▸ tame_ratios anti tame (fun k =>
    (sum_le_sum fun o _ => le_add_right (((anti i.zero_le).trans_eq first) k o)).trans ((le k).trans (Nat.one_le_cast.2 NeZero.one_le))) j)
    (fun a => (mono_iff_rank _).2 (by rw [rank_of_epi, len_coimage, last, deg_zero, add_zero, Y.mono_zero]; simp)) (Segre.mono reg.segre (by omega))
  have sum : start S t + (t • all S).deg + (t • all S).deg = 1 := by rw [add_assoc, ← deg_add, start, two_mul, add_smul, tsub_add_cancel_of_le le]
  have size := P.sum reg.mono (total n) ▸ (le_abs_self _).trans (reg.abs_le (U * total n))
  have p := reg.nonneg; have p' := P.top.nonneg; have p'' := sum_nonneg fun j (_ : j ∈ range (2 * n)) => (P.regular j).nonneg
  have a := top (s := (bound (U * total n) + 1) * χ (total n)) P.top.mono (st.mono P.ann_top le_rfl) (by linarith) fun b l => by
    refine (P.coker (c := θ' * χ (total n)) (Y.mono_sec _) rfl (le_trans ?_ (cast_le (W := W₀ + 1) (by omega))) fun x o => ?_).trans ?_
    · rw [add_assoc, Nat.cast_succ]; exact add_le_add l (le_self_add.trans sum.le)
    · have w : weight (b + x) = weight b + x := by ext1; simp
      have := gap _ (w.trans_le (by push_cast; exact add_le_add l (cast_le o)))
      rw [show weight (b + x) + 1 = weight b + start S t + (t • all S).deg + x + (t • all S).deg by rw [w, ← sum]; abel, reach_eq N rfl,
        reach_eq N (a := weight b + start S t + x) (by rw [deg_add]; abel), Y.mono_add] at this
      rwa [len_coimage, ← rank_comp_mono (_ ≫ _) (Abelian.factorThruCoimage _), Category.assoc, Abelian.coimage.fac, first,
        act_act N (Y.mono_sec _) (Y.mono_sec _) (add_right_comm ..) rfl]
    · grw [← mul_assoc, lt', ← bound_nonneg]; simp
  have b j : |P.ν j (r * β n q)| ≤ η' * P.ν j (total n) := by
    obtain ⟨k, i, m, l⟩ := next j; have st := st.mono (P.ann_le j) εt
    refine ih _ (less m) tame (P.regular j) ⟨st.incident, fun {k' i'} h => ?_⟩
    by_cases e : k' = k ∧ i' = i
    · rw [e.1, e.2]; exact P.kills j _ (Submodule.subset_span ⟨_, 0, 1, Y.forms.one_mem, l, by simp⟩)
    · exact st.dead (by clear * - h e; grind)
  grw [mul_assoc, P.sum reg.mono, abs_add_le, abs_sum_le_sum_abs, a, sum_le_sum fun j _ => b j, ← mul_sum, ← lt]; nlinarith

end SteinbergForms.Lifting.Toric

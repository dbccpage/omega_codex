import Gln.GaussianModel.RankTwo.Foundations.Cuts.Basic

namespace RankTwoForms.Samp
open GaussianFoundations GaussianFoundations.Galois Maass Hulls
variable {K : Lin} [Tensor K] {P P' : Type} {X Y Y' Y₁ Z Z₁ V : Samp K P} {w : Weight P} {n k : ℕ} {e : P → ℝ}
  {t τ η η' η₁ η₂ δ s s' s₁ s₂ x ρ : ℝ} {D D' : K.Sub Unit} {A : P → K.Sub Unit}

theorem Cuts.exists_le (h : Cuts V n e X Y) (w : Weight P) (l : k ≤ n) : ∃ (Q : Samp K P) (e' : P → ℝ), Q.IsSpectator ∧
    Q.size * V.size ^ k = V.size ^ n ∧ Cuts V k e' (X * Q) Y ∧ n * w e' ≤ k * w e := by
  induction n generalizing k e Y with
  | zero => obtain rfl := Nat.le_zero.1 l; exact ⟨1, e, by simpa⟩
  | succ n ih =>
    obtain rfl | l := l.eq_or_lt
    · exact ⟨1, e, by simpa⟩
    obtain _ | k := k
    · obtain ⟨Q, q, a, i⟩ := h.exists_isSub
      exact ⟨Q, _, q, by simpa, (Cuts.refl V _).isSub (.refl _) i, by simp⟩
    obtain _ | @⟨_, e₁, e₂, _, _, Y', _, h, s, d, le⟩ := h
    obtain ⟨⟨Q₁, a, q₁, s₁, c₁, m₁⟩, ⟨Q₂, b, q₂, s₂, c₂, m₂⟩, Q, q, s₃, i⟩ :=
      And.intro (ih h (by omega : k ≤ n)) (And.intro (ih h (by omega : k + 1 ≤ n)) s.exists_isSub)
    have := h.bdd; have := s.bdd; have := V.size_nonneg
    have m := w.mono le
    have p : (0 : ℝ) < n := by norm_cast; omega
    obtain ⟨j, j0, eq⟩ : ∃ j : ℝ, 0 ≤ j ∧ n = k + j := ⟨n - k, by simp; omega, by ring⟩
    obtain o | o := le_total (V.size * w a + w e₂) (w b * V.size)
    · refine ⟨Q₁, _, q₁, by linear_combination V.size * s₁, c₁.step s, le_of_mul_le_mul_left ?_ p⟩
      simp only [w.map_add, w.const_mul] at m ⊢; push_cast [eq] at m₁ m₂ ⊢
      linear_combination (k + j) * (j * o + (k + 1) * m) + V.size * ((k + 1) * m₁ + j * m₂)
    · refine ⟨_, _, q₂.mul q, by rw [size_mul, s₃]; linear_combination V.size * s₂, (c₂.mul_right Q).isSub (by rw [mul_assoc]) i, le_of_mul_le_mul_left ?_ p⟩
      simp only [w.map_add, w.const_mul, q _, w.mul_const, s₃] at m ⊢; push_cast [eq] at m₁ m₂ ⊢
      linear_combination (k + j) * ((k + 1) * o + (k + 1) * m) + V.size * ((k + 1) * m₁ + j * m₂)

theorem CutsTo.exists_exact (h : X.CutsTo w V t η Y s) : ∃ (Q : Samp K P) (e : P → ℝ), Q.IsSpectator ∧ 0 < Q.size ∧
    Cuts V ⌈t * V.size⌉₊ e (X * Q) Y ∧ Q.size * V.size ^ ⌈t * V.size⌉₊ = s ∧ V.size * w e ≤ ⌈t * V.size⌉₊ * s * η := by
  obtain ⟨p, -, Q, n, e, q, a, c, b, time, k⟩ := h
  obtain rfl | l := (Nat.ceil_le.2 time).eq_or_lt
  · exact ⟨Q, e, q, a, c, b, k⟩
  obtain ⟨Q', e', q', a', c, m⟩ := c.exists_le w l.le
  have : 0 < Q'.size := (mul_pos_iff_of_pos_right (pow_pos p _)).1 (a' ▸ pow_pos p _)
  refine ⟨_, e', q.mul q', by rw [size_mul]; positivity, by rwa [← mul_assoc], by rw [size_mul, mul_assoc, a', b],
    le_of_mul_le_mul_left (a := (n : ℝ)) ?_ (by norm_cast; omega)⟩
  linear_combination V.size * m + (⌈t * V.size⌉₊ : ℝ) * k

protected theorem CutsTo.comp {w : Weight P'} {f : P' → P} (h : X.CutsTo (w.map f) V t η Y s) : (X.comp f).CutsTo w (V.comp f) t η (Y.comp f) s := by
  obtain ⟨p, o, Q, n, e, q, a, c, b⟩ := h
  exact ⟨by simpa, o, Q.comp f, n, fun z => e (f z), fun z => by simp [q _], by simpa, by simpa using c.comp f, by simpa using b⟩

section
variable [HasLim A] {f : P' → P} {Y : Samp K P'}

theorem Cuts.sup {e₁ : P' → ℝ} (h : Cuts (V.comp f) n e₁ ((sampledSystem₂ D A).comp f) Y) (h' : Cuts V n e (sampledSystem₂ D' A) Y') : ∃ C ≤ D, ∃ C' ≤ D',
    (sampledSystem₂ C A).comp f = Y ∧ sampledSystem₂ C' A = Y' ∧ Cuts (V.comp f) n (fun z => e₁ z + e (f z)) ((sampledSystem₂ (D ⊔ D') A).comp f) ((sampledSystem₂ (C ⊔ C') A).comp f) := by
  have := HasLim.comp A f
  simp only [comp_sampled] at h ⊢
  induction n generalizing Y Y' e e₁ with
  | zero =>
    obtain ⟨i, d, p⟩ | _ := h; obtain ⟨i', d', p'⟩ | _ := h'
    obtain ⟨⟨C, l, rfl⟩, C', l', rfl⟩ := And.intro (isSub_iff.1 i) (isSub_iff.1 i')
    exact ⟨C, l, C', l', rfl, rfl, .zero (isSub_sampled_of_le (sup_le_sup l l')) (d.add (d'.comp f)) fun z => add_nonneg (p z) (p' _)⟩
  | succ n ih =>
    obtain _ | ⟨h, s, d, le⟩ := h; obtain _ | ⟨h', s', d', le'⟩ := h'
    obtain ⟨C, l, C', l', rfl, rfl, k⟩ := ih h' h
    obtain ⟨S, o, c, c', a⟩ := exists_common_sites₂ C C' A
    obtain ⟨M, B, T, t, j, m, b, -, rfl⟩ := V.exists_off o
    have := HasLim.of_on t b; have := HasLim.comp B f
    replace m := On.compl m j; replace b z := On.compl (b z) j
    simp only [comp_sampled, size_sampled] at s k le le' ⊢
    obtain ⟨E, i, -, r, rfl⟩ := s.exists_off c (fun _ => a _) m (fun _ => b _) Set.countable_empty (by simp) (by simp) (by simp) (by simp)
    obtain ⟨E', i', -, r', rfl⟩ := s'.exists_off c' a m b Set.countable_empty (by simp) (by simp) (by simp) (by simp)
    refine ⟨E, i.trans (inf_le_left.trans l), E', i'.trans (inf_le_left.trans l'), rfl, rfl,
      k.succ (step_sampled_excess_sup (Class.sup _ c c') (fun _ => a _) m (fun _ => b _) (sup_le (by grw [i, ← le_sup_left]) (by grw [i', ← le_sup_right])))
        (d.add (d'.comp f)) fun z => ?_⟩
    grw [excess_sup_le₂, size_sampled]; linarith [le z, le' (f z), r z, r' (f z)]

theorem CutsTo.sup_comp {w : Weight P'} (h : ((sampledSystem₂ D A).comp f).CutsTo w (V.comp f) t η Y s) (h' : (sampledSystem₂ D' A).CutsTo (w.map f) V t η' Y' s') :
    ∃ C ≤ D, ∃ (C' : _) (Q : Samp K P') (Q' : Samp K P) (S : ℝ), Q.IsSpectator ∧ Q'.IsSpectator ∧ s * Q.size = S ∧ s' * Q'.size = S ∧
      (sampledSystem₂ C A).comp f = Y * Q ∧ sampledSystem₂ C' A = Y' * Q' ∧ ((sampledSystem₂ (D ⊔ D') A).comp f).CutsTo w (V.comp f) t (η + η') ((sampledSystem₂ (C ⊔ C') A).comp f) S := by
  obtain ⟨⟨Q, e, q₀, a, c, b, k⟩, Q', e', q', a', c', b', k'⟩ := And.intro h.exists_exact h'.exists_exact
  obtain ⟨Q, q, rfl⟩ : ∃ Q₀ : Samp K P, Q₀.IsSpectator ∧ Q = Q₀.comp f := ⟨_, isNonzeroSpace_sampled_bot Q.source, by simpa using q₀.eq_sampled_source_bot⟩
  obtain ⟨S, o, d, d', i⟩ := exists_common_sites₂ D D' A
  obtain ⟨M, m, eq⟩ := (q.mul q').exists_off o
  have mul {D} (d : On S D) : sampledSystem₂ D A * (Q * Q') = sampledSystem₂ (D ⊓ M) A := by simp [eq, sampledSystem_mul d i m fun _ => Class.bot _]
  replace c := c.mul_right (Q'.comp f); replace c' := c'.mul_right Q
  rw [← mul_comp, ← mul_comp, mul_assoc, mul d, size_comp] at c
  rw [mul_right_comm, mul_assoc, mul d'] at c'
  obtain ⟨C, l, C', -, x, x', c⟩ := c.sup c'
  subst b b'
  refine ⟨C, l.trans inf_le_left, C', _, _, _, fun z => by simp [q' _], q, ?_, ?_, x, x', h.size_pos, add_nonneg h.nonneg h'.nonneg, (Q * Q').comp f, _, _,
    fun z => by simp [q _, q' _], by simpa using mul_pos a a', c.isSub ?_ (.refl _), rfl, by simpa using Nat.le_ceil _, ?_⟩
  · simp only [size_comp, size_mul]; ring
  · simp only [size_comp, size_mul]; ring
  · rw [← mul_comp, mul (Class.sup _ d d')]; exact (isSub_sampled_of_le (sup_le (inf_le_inf_right M le_sup_left) (inf_le_inf_right M le_sup_right))).comp f
  · simp only [size_comp, size_mul, rank_comp, q _, q' _, w.map_add, w.mul_const, Weight.map_apply] at k k' ⊢
    have := Q.size_nonneg
    linear_combination Q'.size * k + Q.size * k'

end

theorem CutsTo.sup (h : X.CutsTo w V t η Y s) (h' : X.CutsTo w V t η' Y' s') :
    ∃ (C C' A : _) (_ : HasLim A) (Q Q' : Samp K P) (S : ℝ), Q.IsSpectator ∧ Q'.IsSpectator ∧ s * Q.size = S ∧ s' * Q'.size = S ∧
      sampledSystem₂ C A = Y * Q ∧ sampledSystem₂ C' A = Y' * Q' ∧ X.CutsTo w V t (η + η') (sampledSystem₂ (C ⊔ C') A) S := by
  induction X using ind with | _ N A =>
  obtain ⟨C, -, C', k⟩ := sup_comp (f := id) (D := N) (by simpa only [comp_id] using h) h'
  exact ⟨C, C', A, ‹_›, by simpa only [comp_id, sup_idem] using k⟩

theorem CutsTo.cut_concat (h : X.CutsTo w V τ η Y s) (h' : X.CutsTo w V τ η' Y' s') (k : (Y * Z).CutsTo w V t (s * η₁) Y₁ s₁) (k' : Z.CutsTo w V t η₂ Z₁ s₂)
    (rx : X.RankLE w x) (rz : Z.RankLE w ρ) (l : (η + η') * ρ ≤ δ) (l' : η₁ + η₂ * x ≤ δ) (x0 : 0 ≤ x := by positivity) (ρ0 : 0 ≤ ρ := by positivity) :
    ∃ U S, (X * Z).CutsTo w V (τ + t) δ U S ∧ ∀ z, Y₁.rank z / s₁ / s + (Y'.rank z / s' - Y.rank z / s)⁺ * (Z₁.rank z / s₂) ≤ U.rank z / S := by
  obtain ⟨C, C', A, _, Q, Q', S, q, q', a, a', e, e', c⟩ := h.sup h'
  obtain ⟨T, o, d, d', i⟩ := exists_common_sites₂ C C' A
  obtain ⟨N, B, U, u, j, n, b, -, rfl⟩ := Z.exists_off o
  let f : P ⊕ P → P := Sum.elim id id
  let A' := Sum.elim A fun z => A z ⊔ C
  have i' : ∀ z, On T (A' z) := Sum.rec i fun z => Class.sup _ (i z) d
  have := HasLim.of_on u b; have := HasLim.comp B f; have := HasLim.of_on o i'
  have := c.pos; have := h.pos; have := h'.pos; have := k.pos; have := k'.pos; have := Q.size_nonneg
  have v : (V.comp f).comp Sum.inl = V := (comp_comp ..).trans V.comp_id
  have mul {C} (d : On T C) : (sampledSystem₂ (C ⊓ N) fun z => A' z ⊔ B (f z)).comp Sum.inl = sampledSystem₂ C A * sampledSystem₂ N B := by
    rw [comp_sampled, sampled_mul_of_disjoint j d i n b]; rfl
  have r : (sampledSystem₂ C' A').RankLE (w.map Sum.inl) (S * x) := by
    simpa [RankLE, surplus, A'] using (c.isPart.rankLE rx).sub (isSub_sampled_of_le le_sup_right)
  have c₁ := k.mul_right (HasRank.of_forall q).le
  have c₂ := (CutsTo.comp (w := w.map Sum.inl) (f := f) k').mul_left r
  rw [mul_right_comm Y, ← e, ← mul d, ← v] at c₁
  rw [comp_sampled, sampled_mul_of_disjoint j d' i' n fun _ => b _] at c₂
  obtain ⟨E, le, E', R, R', S', p, p', g, g', m, m', c'⟩ := c₁.sup_comp c₂
  have := c'.pos
  replace c' := c'.of_isPart ((isSub_sampled_of_le (N := (C ⊔ C') ⊓ N) (sup_le (inf_le_inf_right N le_sup_left) (inf_le_inf_right N le_sup_right))).comp _).isPart
    (one_mul _).ge
  rw [v, mul (Class.sup _ d d'), one_mul] at c'
  refine ⟨_, _, ((c.mul_right rz).mono le_rfl l).trans c' (by linear_combination S * l' + η₁ * a), fun z => ?_⟩
  replace m := congr(($m).rank z); replace m' := congr(($m').rank (.inr z)); replace e := congr(($e).rank z); replace e' := congr(($e').rank z)
  simp only [rank_comp, rank_sampledSystem, rank_mul, q _, q' _, p _, p' _, A', f, Sum.elim_inl, Sum.elim_inr, id] at m m' e e' ⊢
  have y : (Y'.rank z / s' - Y.rank z / s)⁺ ≤ exc C' (A z ⊔ C) / S := by
    refine max_le ?_ (div_nonneg (by simp) c.pos.le)
    calc _ = (exc C' (A z) - exc C (A z)) / S := by rw [e, e']; field_simp; linear_combination Y.rank z * s' * a - Y'.rank z * s * a'
      _ ≤ _ := by gcongr; linarith [excess_sup_eq_add₅ C' (A z) C, excess_mono₃ (le_sup_left : C' ≤ C' ⊔ C) (le_refl (A z))]
  have quot : exc E' (A z ⊔ C ⊔ B z) ≤ exc E' (A z ⊔ B z ⊔ E) := by rw [sup_right_comm]; gcongr; exact le.trans inf_le_left
  have := Z₁.rank_nonneg z
  grw [y, sup_comm E, excess_sup_eq_add₅ E', ← quot, m, m']
  apply le_of_eq; field_simp
  linear_combination -(Y₁.rank z * s₂ * (S * g + s₁ * R.size * a)) - s₁ * s * exc C' (A z ⊔ C) * Z₁.rank z * g'

end RankTwoForms.Samp

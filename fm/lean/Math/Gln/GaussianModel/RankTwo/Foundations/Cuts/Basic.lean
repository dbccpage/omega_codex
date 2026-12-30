import Gln.GaussianModel.RankTwo.Foundations.Cuts.Defs

namespace RankTwoForms.Samp
open GaussianFoundations GaussianFoundations.Galois Maass
variable {K K' : Lin} [Tensor K] [Tensor K'] {P : Type} {X Y Z X' Y' V V' Q : Samp K P} {w : Weight P} {n : ℕ} {e f : P → ℝ}
  {t t' u u' η η' δ δ' s s' x x' y r ε ε' Λ : ℝ}

theorem RankLE.mean_mul_le (h : Z.RankLE w r) (p : ∀ z, 0 ≤ f z) (b : Bdd f := by fun_prop) : (w fun z => f z * Z.rank z) ≤ w f * r := by
  have ⟨C, _, c⟩ := b.exists_pos
  have k : (w fun z => (Z.rank z - r)⁺) = 0 := h
  simpa [k] using w.mono (f := fun z => f z * Z.rank z) (g := fun z => f z * r + C * (Z.rank z - r)⁺) fun z => by
    nlinarith [p z, le_of_abs_le (c z), le_posPart (Z.rank z - r), posPart_nonneg (Z.rank z - r)]

theorem _root_.RankTwoForms.exists_common_sites₂ (N N' : K.Sub Unit) (A : P → K.Sub Unit) [HasLim A] :
    ∃ S : Set Site, S.Countable ∧ On S N ∧ On S N' ∧ ∀ z, On S (A z) :=
  let ⟨_, s, n, a⟩ := exists_common_sites N A; let ⟨_, t, j⟩ := exists_on N'; ⟨_, s.union t, On.inl n, On.inr j, fun z => On.inl (a z)⟩

theorem RankGE.le_mean_mul (h : Z.RankGE w r) (p : ∀ z, 0 ≤ f z) (b : Bdd f := by fun_prop) : w f * r ≤ w fun z => f z * Z.rank z := by
  have ⟨C, _, c⟩ := b.exists_pos
  have k : (w fun z => (r - Z.rank z)⁺) = 0 := h
  simpa [k] using w.mono (f := fun z => f z * r) (g := fun z => f z * Z.rank z + C * (r - Z.rank z)⁺) fun z => by
    nlinarith [p z, le_of_abs_le (c z), le_posPart (r - Z.rank z), posPart_nonneg (r - Z.rank z)]

theorem HasRank.mean_mul (h : Z.HasRank w r) (Y : Samp K P) : w (Y * Z).rank = w Y.rank * r := by
  rw [rank_mul']; exact (h.le.mean_mul_le Y.rank_nonneg).antisymm (h.ge.le_mean_mul Y.rank_nonneg)

theorem mean_rank_nonneg (X : Samp K P) (w : Weight P) : 0 ≤ w X.rank := w.nonneg X.rank_nonneg

theorem IsSpectator.eq_sampled_source_bot (h : Q.IsSpectator) : Q = sampledSystem₂ Q.source fun _ => ⊥ := by
  convert Q.sampled_source_kernel.symm with z
  exact (rk_eq_zero.1 (by linarith [h z, Q.rank_eq z])).symm

theorem IsSpectator.exists_off {S : Set Site} (h : Q.IsSpectator) (c : S.Countable) : ∃ M, On Sᶜ M ∧ Q = sampledSystem₂ M fun _ => ⊥ :=
  let ⟨g, o⟩ := exists_on_compl c Q.source; ⟨_, o, h.eq_sampled_source_bot.trans (by simpa using (sampled_perm g Q.source fun _ : P => ⊥).symm)⟩

theorem IsSpectator.hull_mul [Complete K] [IsRich K] (h : Q.IsSpectator) (X : Samp K P) (l : 0 ≤ Λ := by positivity) :
    (X * Q).hull w Λ = Q.size * X.hull w Λ := by rw [h.eq_sampled_source_bot, mul_comm X, hull_const_mul _ _ _ _ l]; simp

theorem IsSub.isPart (h : Y.IsSub X) : Y.IsPart X 1 := ⟨one_pos, 1, by simpa⟩

theorem IsSpectator.isPart (h : Q.IsSpectator) (p : 0 < Q.size) (X : Samp K P) : (X * Q).IsPart X Q.size := ⟨p, Q, h, rfl, .refl _⟩

theorem Step.isPart (h : Step V e X Y) (p : 0 < V.size) : Y.IsPart X V.size := ⟨p, h.exists_isSub⟩

theorem Cuts.isPart (h : Cuts V n e X Y) (p : 0 < V.size) : Y.IsPart X (V.size ^ n) := ⟨by positivity, h.exists_isSub⟩

namespace IsPart

protected theorem refl (X : Samp K P) : X.IsPart X 1 := (IsSub.refl X).isPart

theorem pos (h : Y.IsPart X s) : 0 < s := h.1

protected theorem trans (h : Z.IsPart Y s') (k : Y.IsPart X s) : Z.IsPart X (s * s') := by
  obtain ⟨⟨p', Q', q', rfl, i'⟩, p, Q, q, rfl, i⟩ := And.intro h k
  exact ⟨mul_pos p p', _, q.mul q', by simp, mul_assoc X Q Q' ▸ i'.trans (i.mul_right _)⟩

protected theorem mul (h : Y.IsPart X s) (k : Y'.IsPart X' s') : (Y * Y').IsPart (X * X') (s * s') := by
  obtain ⟨⟨p, Q, q, rfl, i⟩, p', Q', q', rfl, i'⟩ := And.intro h k
  exact ⟨mul_pos p p', _, q.mul q', by simp, mul_mul_mul_comm X Q X' Q' ▸ i.mul i'⟩

theorem mul_right (h : Y.IsPart X s) (Z : Samp K P) : (Y * Z).IsPart (X * Z) s := by simpa using h.mul (.refl Z)

theorem mul_left (h : Y.IsPart X s) (Z : Samp K P) : (Z * Y).IsPart (Z * X) s := by simpa using (IsPart.refl Z).mul h

theorem size_le (h : Y.IsPart X s) : Y.size ≤ s * X.size := by
  obtain ⟨-, Q, q, rfl, i⟩ := h; simpa [mul_comm] using i.size_le

theorem rank_le (h : Y.IsPart X s) (z) : Y.rank z ≤ s * X.rank z := by
  obtain ⟨-, Q, q, rfl, i⟩ := h; simpa [q z, mul_comm] using i.rank_le z

theorem mean_le (h : Y.IsPart X s) (w : Weight P) : w Y.rank ≤ s * w X.rank := by simpa using w.mono h.rank_le

theorem rankLE (h : Y.IsPart X s) (k : X.RankLE w x) : Y.RankLE w (s * x) := by
  obtain ⟨-, Q, q, rfl, i⟩ := h
  rw [mul_comm]; exact (k.mul (HasRank.of_forall q).le).sub i

theorem shortfall_le (h : Y.IsPart X s) (w : Weight P) (x : ℝ) : s * X.shortfall w x ≤ Y.shortfall w (s * x) := by
  rw [shortfall, ← w.const_mul]
  refine w.mono fun z => ?_
  simp only [posPart_def, mul_max_of_nonneg _ _ h.pos.le, mul_zero, mul_sub]; grw [h.rank_le]

theorem hull_le (h : Y.IsPart X s) (w : Weight P) (l : 0 ≤ Λ := by positivity) : Y.hull w Λ ≤ s * X.hull w Λ := by
  obtain ⟨p, Q, q, rfl, i⟩ := h
  rw [← div_le_iff₀' p]
  refine w.le_hull_of_le fun J j => ?_
  have k := (isSub_sampled_of_le (A := X.kernel) j).mul_right Q
  rw [sampled_source_kernel] at k
  grw [div_le_iff₀' p, i.hull_le w l, k.hull_le_add w l, hull_le_mul, excess_of_ge₂ j]
  simp only [rank_mul', q _, w.mul_const, size_mul, size_sampled, mean_rank_sampled]
  apply le_of_eq; unfold size; ring

end IsPart

namespace Generates

theorem le_mean (h : X.Generates w x ε) : (1 - ε) * x * w.mass ≤ w X.rank := by linarith [h.shortfall_le, h.rankLE.shortfall_eq]

theorem _root_.RankTwoForms.Samp.RankLE.generates (h : X.RankLE w x) (m : (1 - ε) * x * w.mass ≤ w X.rank) (p : 0 < x := by positivity)
    (q : 0 ≤ ε := by positivity) : X.Generates w x ε := ⟨p, q, h, by linarith [h.shortfall_eq]⟩

theorem _root_.RankTwoForms.Samp.HasRank.generates (h : X.HasRank w x) (p : 0 < x := by positivity) : X.Generates w x 0 :=
  h.le.generates (by linarith [h.mean_eq])

theorem mono (h : X.Generates w x ε) (l : ε ≤ ε') : X.Generates w x ε' :=
  ⟨h.pos, h.nonneg.trans l, h.rankLE, by have := h.pos; have := w.mass_nonneg; grw [h.shortfall_le, l]⟩

protected theorem mul (h : X.Generates w x ε) (k : Y.Generates w y ε') : (X * Y).Generates w (x * y) (ε + ε') := by
  have ⟨⟨_, _, a, b⟩, _, _, c, d⟩ := And.intro h k
  exact ⟨by positivity, by positivity, a.mul c, by grw [shortfall_mul_le X Y w x y, b, d]; linarith⟩

theorem of_isPart (h : Y.Generates w (s * x) ε) (i : Y.IsPart X s) (k : X.RankLE w x) : X.Generates w x ε :=
  ⟨(mul_pos_iff_of_pos_left i.pos).1 h.pos, h.nonneg, k, le_of_mul_le_mul_left (by linarith [h.shortfall_le, i.shortfall_le w x]) i.pos⟩

theorem mul_hull_le [Complete K] [IsRich K] (h : Y.Generates w y ε) (k : Z.RankLE w r) (l : 0 ≤ Λ := by positivity) (p : 0 ≤ r := by positivity) :
    y * Z.hull w Λ ≤ (Y * Z).hull w Λ + Λ * (ε * y * w.mass * r) := by
  grw [Samp.mul_hull_le Y Z w y l, k.mean_mul_le (fun _ => posPart_nonneg _) (by fun_prop), ← h.shortfall_le]; rfl

end Generates

theorem Cuts.cutsTo (h : Cuts V n e X Y) (time : t * V.size ≤ n) (k : V.size * w e ≤ n * V.size ^ n * η) (p : 0 < V.size := by positivity)
    (q : 0 ≤ η := by positivity) : X.CutsTo w V t η Y (V.size ^ n) := ⟨p, q, 1, n, e, by simp [h, time, k]⟩

theorem IsPart.cutsTo (h : Y.IsPart X s) (p : 0 < V.size := by positivity) (q : 0 ≤ η := by positivity) : X.CutsTo w V 0 η Y s := by
  obtain ⟨a, Q, b, rfl, i⟩ := h
  exact ⟨p, q, Q, 0, _, b, a, (Cuts.refl V _).isSub (.refl _) i, by simp⟩

namespace CutsTo

theorem size_pos (h : X.CutsTo w V t η Y s) : 0 < V.size := h.1

theorem nonneg (h : X.CutsTo w V t η Y s) : 0 ≤ η := h.2.1

theorem isPart (h : X.CutsTo w V t η Y s) : Y.IsPart X s := by
  obtain ⟨p, -, Q, n, e, q, a, c, rfl, -⟩ := h; exact (c.isPart p).trans (q.isPart a X)

theorem pos (h : X.CutsTo w V t η Y s) : 0 < s := h.isPart.pos

theorem mono (h : X.CutsTo w V t η Y s) (l : t' ≤ t) (m : η ≤ η' := by rfl) : X.CutsTo w V t' η' Y s := by
  have := h.pos
  obtain ⟨p, o, Q, n, e, q, a, c, b, time, k⟩ := h
  exact ⟨p, o.trans m, Q, n, e, q, a, c, b, by grw [l, time], by grw [k, m]⟩

theorem of_weight {w' : Weight P} (h : X.CutsTo w V t η Y s) (l : ∀ f, Bdd f → (∀ z, 0 ≤ f z) → w' f ≤ r * w f) (r0 : 0 ≤ r := by positivity) :
    X.CutsTo w' V t (r * η) Y s := by
  obtain ⟨p, o, Q, n, e, q, a, c, b, time, k⟩ := h
  exact ⟨p, by positivity, Q, n, e, q, a, c, b, time, by linear_combination r * k + V.size * l e c.bdd c.nonneg⟩

protected theorem trans (h : X.CutsTo w V t η Y s) (h' : Y.CutsTo w V t' η' Z s') (l : η' ≤ s * η := by linarith) : X.CutsTo w V (t + t') η Z (s * s') := by
  obtain ⟨-, -, Q', n', e', q', a', c', rfl, time', k'⟩ := h'.mono le_rfl l
  obtain ⟨p, o, Q, n, e, q, a, c, rfl, time, k⟩ := h
  refine ⟨p, o, _, _, _, q.mul q', by simp [*], mul_assoc X Q Q' ▸ (c.mul_right Q').trans c', by rw [size_mul]; ring, by push_cast; linarith, ?_⟩
  simp only [q' _, w.map_add, w.const_mul, w.mul_const]; push_cast
  linear_combination V.size ^ n' * Q'.size * k + k'

theorem isPart_trans (h : X.CutsTo w V t η Y s) (i : Z.IsPart Y s') : X.CutsTo w V t η Z (s * s') := by
  simpa using h.trans (i.cutsTo h.size_pos (mul_nonneg h.pos.le h.nonneg))

theorem of_isPart (h : Y.CutsTo w V t η' Z s') (i : Y.IsPart X s) (l : η' ≤ s * η := by linarith) : X.CutsTo w V t η Z (s * s') := by
  simpa using (i.cutsTo h.size_pos (nonneg_of_mul_nonneg_right (h.nonneg.trans l) i.pos)).trans h l

theorem mul_right (h : X.CutsTo w V t η Y s) (z : Z.RankLE w r) (r0 : 0 ≤ r := by positivity) : (X * Z).CutsTo w V t (η * r) (Y * Z) s := by
  obtain ⟨p, o, Q, n, e, q, a, c, b, time, k⟩ := h
  exact ⟨p, by positivity, Q, n, _, q, a, mul_right_comm X Q Z ▸ c.mul_right Z, b, time, by linear_combination r * k + V.size * z.mean_mul_le c.nonneg c.bdd⟩

theorem mul_left (h : X.CutsTo w V t η Y s) (z : Z.RankLE w r) (r0 : 0 ≤ r := by positivity) : (Z * X).CutsTo w V t (η * r) (Z * Y) s := by
  simpa only [mul_comm Z] using h.mul_right z

protected theorem mul (h : X.CutsTo w V t η Y s) (h' : X'.CutsTo w V t' η' Y' s') (k : X.RankLE w x) (k' : X'.RankLE w x')
    (l : η * x' ≤ δ := by linarith) (l' : η' * x ≤ δ := by linarith) (p : 0 ≤ x := by positivity) (p' : 0 ≤ x' := by positivity) :
    (X * X').CutsTo w V (t + t') δ (Y * Y') (s * s') :=
  have := h.pos
  ((h.mul_right k').mono le_rfl l).trans (h'.mul_left (h.isPart.rankLE k)) (by linear_combination s * l')

protected theorem map (h : X.CutsTo w V t η Y s) (σ : SitedFieldEmbedding K K') : (X.map σ.toPoint).CutsTo w (V.map σ.toPoint) t η (Y.map σ.toPoint) s := by
  obtain ⟨p, o, Q, n, e, q, a, c, b⟩ := h
  exact ⟨by simpa, o, Q.map σ.toPoint, n, e, fun z => by simp [q z], by simpa, by simpa using c.map σ, by simpa⟩

end CutsTo

theorem Generates.hasCut (h : X.Generates w x ε) (p : 0 < V.size := by positivity) : X.HasCut w V 0 x ε :=
  ⟨h.rankLE, X, 1, (IsPart.refl X).cutsTo p (mul_nonneg (mul_nonneg h.nonneg h.pos.le) (V.mean_rank_nonneg w)), by simpa⟩

namespace HasCut

theorem generates (h : X.HasCut w V t x ε) : X.Generates w x ε := let ⟨k, _, _, c, g⟩ := h; g.of_isPart c.isPart k

theorem size_pos (h : X.HasCut w V t x ε) : 0 < V.size := let ⟨_, _, _, c, _⟩ := h; c.size_pos

theorem mono (h : X.HasCut w V t x ε) (l : t' ≤ t) (m : ε ≤ ε' := by rfl) : X.HasCut w V t' x ε' := by
  have := h.generates.pos; have := V.mean_rank_nonneg w
  obtain ⟨k, Y, s, c, g⟩ := h
  exact ⟨k, Y, s, c.mono l (by gcongr), g.mono m⟩

theorem of_isPart (h : Y.HasCut w V t (s * x) ε) (i : Y.IsPart X s) (k : X.RankLE w x) : X.HasCut w V t x ε := by
  obtain ⟨-, Z, s', c, g⟩ := h
  exact ⟨k, Z, _, c.of_isPart i, by convert g using 1; ring⟩

theorem of_isSub (h : Y.HasCut w V t x ε) (i : Y.IsSub X) (k : X.RankLE w x) : X.HasCut w V t x ε := of_isPart (by simpa) i.isPart k

protected theorem mul (h : X.HasCut w V t x ε) (h' : X'.HasCut w V t' x' ε') : (X * X').HasCut w V (t + t') (x * x') (ε + ε') := by
  have ⟨⟨_, a, _, _⟩, _, a', _, _⟩ := And.intro h.generates h'.generates
  have := V.mean_rank_nonneg w
  obtain ⟨⟨k, Y, s, c, g⟩, k', Y', s', c', g'⟩ := And.intro h h'
  exact ⟨k.mul k', _, _, c.mul c' k k' (by linear_combination x * x' * w V.rank * a') (by linear_combination x * x' * w V.rank * a),
    by convert g.mul g' using 1; ring⟩

theorem mul_right (h : X.HasCut w V t x ε) (z : Z.HasRank w r) (p : 0 < r := by positivity) : (X * Z).HasCut w V t (x * r) ε := by
  simpa using h.mul (z.generates.hasCut h.size_pos)

theorem mul_left (h : X.HasCut w V t x ε) (z : Z.HasRank w r) (p : 0 < r := by positivity) : (Z * X).HasCut w V t (r * x) ε := by
  simpa using (z.generates.hasCut h.size_pos).mul h

protected theorem pow (h : X.HasCut w V t x ε) (m : ℕ) : (X ^ m).HasCut w V (m * t) (x ^ m) (m * ε) := by
  induction m with
  | zero => simpa using HasRank.one.generates.hasCut h.size_pos
  | succ m ih => simpa [add_mul, pow_succ] using ih.mul h

protected theorem map (h : X.HasCut w V t x ε) (σ : SitedFieldEmbedding K K') : (X.map σ.toPoint).HasCut w (V.map σ.toPoint) t x ε := by
  obtain ⟨k, Y, s, c, a, b, d, g⟩ := h
  exact ⟨k.map _, _, s, by simpa using c.map σ, a, b, d.map σ.toPoint, by simpa⟩

end HasCut

theorem HasCut.hasDoubleCut (h : X.HasCut w V t x ε) (p : 0 < V'.size := by positivity) : X.HasDoubleCut w V V' t 0 x ε :=
  let ⟨k, Y, s, c, g⟩ := h; ⟨k, Y, s, c, g.hasCut⟩

theorem HasCut.hasDoubleCut' (h : X.HasCut w V' t' x ε) (p : 0 < V.size := by positivity) : X.HasDoubleCut w V V' 0 t' x ε :=
  ⟨h.1, X, 1, (IsPart.refl X).cutsTo p (mul_nonneg (mul_nonneg h.generates.nonneg h.generates.pos.le) (V.mean_rank_nonneg w)), by simpa⟩

namespace HasDoubleCut

theorem left (h : X.HasDoubleCut w V V' t t' x ε) : X.HasCut w V t x ε := let ⟨k, Y, s, c, g⟩ := h; ⟨k, Y, s, c, g.generates⟩

theorem right (h : X.HasDoubleCut w V V' t t' x ε) : X.HasCut w V' t' x ε := let ⟨k, _, _, c, g⟩ := h; g.of_isPart c.isPart k

theorem mono (h : X.HasDoubleCut w V V' t t' x ε) (l : u ≤ t) (l' : u' ≤ t') (m : ε ≤ ε' := by rfl) : X.HasDoubleCut w V V' u u' x ε' := by
  have := h.left.generates.pos; have := V.mean_rank_nonneg w
  obtain ⟨k, Y, s, c, g⟩ := h
  exact ⟨k, Y, s, c.mono l (by gcongr), g.mono l' m⟩

theorem of_isPart (h : Y.HasDoubleCut w V V' t t' (s * x) ε) (i : Y.IsPart X s) (k : X.RankLE w x) : X.HasDoubleCut w V V' t t' x ε := by
  obtain ⟨-, Z, s', c, g⟩ := h
  exact ⟨k, Z, _, c.of_isPart i, by convert g using 1; ring⟩

protected theorem mul (h : X.HasDoubleCut w V V' t t' x ε) (h' : X'.HasDoubleCut w V V' u u' x' ε') :
    (X * X').HasDoubleCut w V V' (t + u) (t' + u') (x * x') (ε + ε') := by
  have ⟨⟨_, a, _, _⟩, _, a', _, _⟩ := And.intro h.left.generates h'.left.generates
  have := V.mean_rank_nonneg w
  obtain ⟨⟨k, Y, s, c, g⟩, k', Y', s', c', g'⟩ := And.intro h h'
  exact ⟨k.mul k', _, _, c.mul c' k k' (by linear_combination x * x' * w V.rank * a') (by linear_combination x * x' * w V.rank * a),
    by convert g.mul g' using 1; ring⟩

theorem mul_right (h : X.HasDoubleCut w V V' t t' x ε) (z : Z.HasRank w r) (p : 0 < r := by positivity) : (X * Z).HasDoubleCut w V V' t t' (x * r) ε := by
  simpa using h.mul ((z.generates.hasCut h.left.size_pos).hasDoubleCut h.right.size_pos)

end HasDoubleCut

theorem HasCut.mul_double (h : X.HasCut w V t x ε) (h' : X'.HasCut w V' t' x' ε') : (X * X').HasDoubleCut w V V' t t' (x * x') (ε + ε') := by
  simpa using (h.hasDoubleCut h'.size_pos).mul (h'.hasDoubleCut' h.size_pos)

namespace SurvivingShareLE

theorem mono (h : X.SurvivingShareLE w V t η δ) (l : t ≤ t') (m : η' ≤ η := by rfl) (d : δ ≤ δ' := by rfl) : X.SurvivingShareLE w V t' η' δ' :=
  fun Y s c => by have := c.pos; grw [h Y s (c.mono l m), d]

theorem isPart (h : X.SurvivingShareLE w V t η δ) (i : Y.IsPart X s) : Y.SurvivingShareLE w V t (s * η) (s * δ) := fun Z s' c => by linarith [h Z _ (c.of_isPart i)]

theorem cutsTo (h : X.SurvivingShareLE w V t η δ) (c : X.CutsTo w V u η Y s) : Y.SurvivingShareLE w V (t - u) (s * η) (s * δ) :=
  fun Z s' d => by linarith [h Z _ ((c.trans d).mono (by linarith))]

theorem of_mul (h : (X * Z).SurvivingShareLE w V t (η * r) (δ * r)) (z : Z.HasRank w r) (p : 0 < r := by positivity) : X.SurvivingShareLE w V t η δ := fun Y s c =>
  le_of_mul_le_mul_right (by linarith [h _ _ (c.mul_right z.le), z.mean_mul Y]) p

end SurvivingShareLE
end RankTwoForms.Samp

import Gln.GaussianModel.SteinbergForms.Lifting.Koszul.RingLevels

noncomputable section
namespace SteinbergForms.Lifting.Toric
open Finset Degrees Grid Submodule

variable {κ : Type} [Fintype κ] [DecidableEq κ] {n : ℕ} {A : Nets κ n} {S : A.Parts} {W i j k l m : ℕ} {a b c d : κ → ℕ} {s t : A.B}

theorem sec_split (big : ∀ k, n < d k) (f) : ∀ J : Submodule ℚ A.B, (∀ e, deg e = f → ∀ t ∈ A.sec d, A.grid.mono e * t ∈ J) → A.sec (d + f) ≤ J := by
  induction f using degree_induction with intro J h s m
  | zero => simpa using h 0 (map_zero _) s m
  | step f k ih =>
    obtain ⟨t, mem, rfl⟩ := A.generates (a := d + f) k (fun k => (big k).trans_le le_self_add) s (by rwa [add_assoc])
    refine sum_mem fun i _ => ih (J.comap (.mulLeft ℚ (A.x k i))) (fun e p t m => ?_) (mem i)
    have := h (Pi.single k (Pi.single i 1) + e) (by simp [p, add_comm]) t m
    rwa [mono_add, mono_single, pow_one, mul_assoc] at this

variable (W) in
def Between (a b : κ → ℕ) (m : ℕ) (s : A.B) : Prop := (a ≤ (fun _ => W) ∨ a ≤ b) ∧ ∃ d, s ∈ A.sec d ∧ ∀ k, a k + d k = b k + (W + n + 1) * m

omit [Fintype κ] in
theorem between (m : s ∈ A.sec d) : Between W a (a + d) 0 s := ⟨.inr le_self_add, d, m, fun _ => rfl⟩

omit [Fintype κ] in
theorem Between.mul : Between W b c l s → Between W a b m t → Between W a c (l + m) (s * t) := fun ⟨o, _, p, e⟩ ⟨o', _, q, f⟩ =>
  ⟨o'.elim .inl fun l => o.imp l.trans l.trans, _, A.mul_mem p q, fun k => by have := e k; have := f k; rw [Pi.add_apply, mul_add]; omega⟩

theorem Between.split (h : Between W a b (m + 2) s) (J : Submodule ℚ A.B)
    (k : ∀ e, (deg e = fun _ => W + n + 1) → ∀ t, Between W a b (m + 1) t → A.grid.mono e * t ∈ J) : s ∈ J := by
  obtain ⟨o, d, p, e⟩ := h; simp only [mul_add] at e
  have big k : W + n + 1 + n < d k ∨ a k ≤ b k := o.imp (fun h => by have := e k; have : a k ≤ W := h k; omega) (· k)
  refine sec_split (d := fun k => d k - (W + n + 1)) (fun k => by have := e k; have := big k; omega) _ J
    (fun f q t u => k f q t ⟨o, _, u, fun k => by have := e k; have := big k; rw [mul_add]; omega⟩) ?_
  convert p; ext k; have := e k; have := big k; rw [Pi.add_apply]; omega

variable (S W) in
def Moves (i j : ℕ) (a b : κ → ℕ) (m : ℕ) (x : A.B) : Prop := ∃ (e p q : ℕ) (c d : _) (s z t : _), Between W (c + d) b p s ∧ z ∈ A.sec d ∧
  Between W a c q t ∧ (j ≤ i + 2 * e ∨ j = i + 2 * e + 1 ∧ z ∈ S.ideal i.bodd d) ∧ p + q = m ∧ x = S.ϖ ^ e * (s * z * t)

omit [Fintype κ] in
theorem Between.moves (h : Between W a b m s) (e) (l : j ≤ i + 2 * e) : Moves S W i j a b m (S.ϖ ^ e * s) :=
  ⟨e, m, 0, a, 0, s, 1, 1, h, A.one_mem, between A.one_mem, .inl l, by simp⟩

omit [Fintype κ] in
theorem pow_mem_sec (e : ℕ) : S.ϖ ^ e ∈ A.sec 0 := by
  induction e with
  | zero => simpa using A.one_mem
  | succ e h => exact pow_succ S.ϖ e ▸ A.mul_mem h S.ϖ_mem

omit [Fintype κ] in
theorem Moves.between (h : Moves S W i j a b m s) : Between W a b m s := by
  obtain ⟨e, p, q, c, d, s, z, t, u, v, w, -, rfl, rfl⟩ := h
  simpa using (Toric.between (pow_mem_sec e)).mul ((u.mul (Toric.between v)).mul w)

omit [Fintype κ] in
theorem Moves.mul (h : Moves S W j k b c l s) (h' : Moves S W i j a b m t) : Moves S W i k a c (l + m) (s * t) := by
  obtain ⟨e, p, q, γ, d, s, z, t, u, v, w, o, rfl, rfl⟩ := h; obtain ⟨e', p', q', γ', d', s', z', t', u', v', w', o', rfl, rfl⟩ := h'
  rw [((S.ϖ_comm _).pow_left e').symm.mul_mul_mul_comm, ← pow_add]
  have left := (u.mul (Toric.between v)).mul w; have right := (u'.mul (Toric.between v')).mul w'
  obtain le | eq | eq : k ≤ i + 2 * (e + e') ∨ k = i + 2 * (e + e') + 1 ∨ k = i + 2 * (e + e' + 1) := by omega
  · exact (left.mul right).moves _ le
  · obtain o' | ⟨-, o'⟩ := o'
    · obtain rfl : j = i + 2 * e' := by omega
      exact ⟨_, _, _, _, _, _, _, _, u, v, w.mul right, .inr ⟨eq, by simpa using (o.resolve_left (by omega)).2⟩, by omega, by simp only [mul_assoc]⟩
    · exact ⟨_, _, _, _, _, _, _, _, left.mul u', v', w', .inr ⟨eq, o'⟩, by omega, by simp only [mul_assoc]⟩
  obtain ⟨rfl, o'⟩ := o'.resolve_left (by omega); obtain ⟨-, o⟩ := o.resolve_left (by omega)
  obtain ⟨-, f, mem, deg⟩ := w.mul u'
  obtain ⟨r, mem, cover⟩ := S.cover (t := z') (b := d') ((S.isIdeal _).mul_right o mem) (by simpa)
  have mid : Between W γ' (γ + d) (q + p') r := ⟨(((Toric.between v).mul (w.mul u')).mul (Toric.between v')).1, _, mem, fun k => by
    have := deg k; simp only [Pi.add_apply] at this ⊢; omega⟩
  convert ((u.mul mid).mul w').moves _ eq.le using 1; · omega
  rw [pow_succ, mul_assoc (_ ^ _), mul_assoc s r, (S.ϖ_comm s).left_comm, ← mul_assoc S.ϖ, ← cover]; simp only [mul_assoc]

theorem Moves.split (h : Moves S W i j a b (m + 1) s) (l : 2 ≤ m) (J : Submodule ℚ A.B)
    (k : ∀ e, (deg e = fun _ => W + n + 1) → ∀ t, Moves S W i j a b m t → A.grid.mono e * t ∈ J) : s ∈ J := by
  obtain ⟨e, p, q, c, d, s, z, t, u, v, w, o, eq, rfl⟩ := h
  obtain big | big : 2 ≤ p ∨ 2 ≤ q := by omega
  all_goals obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' big
  · refine u.split (J.comap (.mulLeft ℚ (S.ϖ ^ e) ∘ₗ .mulRight ℚ t ∘ₗ .mulRight ℚ z)) fun f g s u => ?_
    simpa [mul_assoc, (A.grid.mono_comm f _).left_comm] using k f g _ ⟨e, _, _, c, d, s, z, t, u, v, w, o, by omega, rfl⟩
  · refine w.split (J.comap (.mulLeft ℚ (S.ϖ ^ e) ∘ₗ .mulLeft ℚ (s * z))) fun f g t w => ?_
    simpa [mul_assoc, (A.grid.mono_comm f _).left_comm] using k f g _ ⟨e, _, _, c, d, s, z, t, u, v, w, o, by omega, rfl⟩

variable [NeZero n]

variable (S W) in
abbrev alternate : Levels (ℕ × (κ → ℕ)) (count κ n ((W + n + 1) * 2)) where
  B := A.B
  sec α β l := span ℚ {s | Moves S W α.1 β.1 α.2 β.2 (2 * l) s}
  one_mem α := subset_span (by simpa using (between (a := α.2) (W := W) A.one_mem).moves (S := S) (i := α.1) 0 le_rfl)
  mul_mem p q := by
    refine span_mono ?_ ((span_mul_span ..).le (mul_mem_mul p q))
    rintro _ ⟨_, u, _, v, rfl⟩; rw [mul_add]; exact Moves.mul u v
  x := A.grid.net _
  x_mem α i := subset_span <| by
    have : Between W α.2 α.2 2 (A.grid.net _ i) := ⟨.inr le_rfl, _, (A.hom_eq rfl).le (A.grid.net_mem _ 0 i), fun _ => rfl⟩
    simpa using this.moves (S := S) (i := α.1) 0 le_rfl
  x_comm _ := A.grid.mono_comm _
  generates {α β l} p s m := by
    refine (span_le (p := linearCombinations₂ (A.grid.net _) (span ℚ {s | Moves S W α.1 β.1 α.2 β.2 (2 * l) s}))).2 (fun s h => ?_) m
    refine Moves.split (m := 2 * l + 1) h (by omega) _ fun e u t h => ?_
    rw [← LinearMap.mulLeft_apply ℚ _ t, ← mem_comap]; refine h.split (by omega) _ fun f v t h => ?_
    obtain ⟨i, eq⟩ := A.grid.exists_net ((W + n + 1) * 2) (e := e + f) (by rw [map_add, u, v, mul_two]; rfl)
    exact ⟨Pi.single i t, fun j => by rw [Pi.single_apply]; exact ite_mem.2 ⟨fun _ => subset_span h, fun _ => zero_mem _⟩,
      by simp [Pi.single_apply, eq, mono_add, mul_assoc]⟩

theorem Between.mem (h : Between W a b (2 * l) s) (le : j ≤ i) : s ∈ (alternate S W).sec (i, a) (j, b) l :=
  subset_span (by simpa using h.moves (S := S) (i := i) 0 le)

theorem mem_alternate (m : s ∈ A.hom a b) (l : j ≤ i := by omega) : s ∈ (alternate S W).sec (i, a) (j, b) 0 := by
  obtain rfl | ⟨d, rfl, h⟩ := Forms.hom_cases m
  exacts [zero_mem _, (between h).mem l]

theorem side_mem (m : s ∈ S.ideal j.bodd d) : s ∈ (alternate S W).sec (j, a) (j + 1, a + d) 0 :=
  subset_span ⟨0, 0, 0, a, d, 1, s, 1, between A.one_mem, (S.isIdeal _).le _ m, between A.one_mem, .inr ⟨rfl, m⟩, by simp⟩

theorem alternate_back {i' j'} (le : j' ≤ i') : (alternate S W).sec (i, a) (j, b) l ≤ (alternate S W).sec (i', a) (j', b) l :=
  span_le.2 fun _ h => (Moves.between h).mem le

omit [NeZero n] in
theorem Between.hom (h : Between W a b (2 * l) s) (m) :
    s ∈ A.hom (A.grid.level ((W + n + 1) * 2) a m) (A.grid.level ((W + n + 1) * 2) b (m + l)) :=
  let ⟨_, _, p, e⟩ := h; Forms.mem_hom p (funext fun k => by change a k + _ + _ = b k + _; linarith [e k])

theorem alternate_hom {α β} (m : s ∈ (alternate S W).hom α β) :
    s ∈ A.hom (A.grid.level ((W + n + 1) * 2) α.1.2 α.2) (A.grid.level ((W + n + 1) * 2) β.1.2 β.2) := by
  obtain rfl | ⟨l, e, m⟩ := Levels.hom_cases (a := α.2) (b := β.2) m
  exacts [zero_mem _, e ▸ span_le.2 (fun _ h => (Moves.between h).hom α.2) m]

theorem alternate_isNet (i) (l : ∀ k, a k + n ≤ W) (k : κ) : (alternate S W).IsNet (fun j => (i, a + Pi.single k j)) (A.x k) := by
  refine ⟨fun o p => mem_alternate ((A.isChain a k).mem o p), fun _ _ => A.x_comm .., fun x => ?_⟩
  have h := deg_exps κ n _ x; simp only [net]; generalize exps κ n _ x = e at h
  obtain ⟨o, -, p⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ i, e k i ≠ 0 by simp [← deg_apply, h])
  obtain ⟨f, rfl⟩ : ∃ f : κ → Fin n → ℕ, e = Pi.single k (Pi.single o 1) + f := ⟨e - Pi.single k (Pi.single o 1), by
    ext l j; by_cases u : l = k <;> by_cases v : j = o <;> simp [u, v]; omega⟩
  refine ⟨fun j => if j = o then A.grid.mono f else 0, by simp [mono_add], fun _ _ => (A.x_comm ..).symm, fun _ j lt =>
    ite_mem.2 ⟨fun _ => Between.mem ⟨.inl fun c => ?_, _, (A.hom_eq rfl).le (A.grid.mono_mem 0 f), fun c => ?_⟩ le_rfl, fun _ => zero_mem _⟩⟩
  all_goals have := l c; have := congrFun h c; simp [Pi.single_apply] at this ⊢; split_ifs at this ⊢ <;> omega

end SteinbergForms.Lifting.Toric

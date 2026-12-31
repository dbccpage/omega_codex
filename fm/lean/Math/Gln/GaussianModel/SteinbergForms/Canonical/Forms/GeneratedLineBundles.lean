import Gln.GaussianModel.SteinbergForms.Canonical.Forms.GeneralConstants
import Gln.GaussianModel.SteinbergForms.Canonical.Forms.Limits

noncomputable section
namespace SteinbergForms.Canonical.Forms
open Matrix Finset Filter Topology GaussianFoundations GaussianFoundations.Laurent Pencil
open Fintype (card)

set_option linter.unusedSectionVars false

variable {m : ℕ} {A a b ι : Type} [Ring A] [Sited A] [Filtered A] [Space A m] [Constants A] [Common A] [Fintype a] [Fintype b] [Fintype ι] {S : Set Site}
  {u v w W : Width} {q e : (R A)ˣ} {ε δ x : ℝ}

variable (A) in
theorem exists_row_nearly_surjective (p : ∀ k, 0 < v k) (z : 0 ≤ u) : ∃ M : ℕ, ∀ {ι : Type} [Fintype ι] {s : ι → A} {w t}, (∀ i, s i ∈ form w) → v ≤ t + w →
    vol m (v + u) - M * (vol m (t + w) - ℓ.row t s) ≤ ℓ.row (t + u) s := by
  classical
  obtain ⟨M, x, h, l⟩ := ((Space.toric (A := A)).onto p z).exists
  refine ⟨M, fun {ι _ s w t} k n => ?_⟩
  obtain ⟨g, far⟩ := exists_apart_copy x s
  have i := ℓ.row_mul t (g • x) fun _ => k
  grw [← ℓ.row_mono _ n, row_smul, ← l, ℓ.row_le (w' := t + u) (x := s) (y := fun p : _ × _ => (g • x) p.1 * s p.2) (s := u) 1 (fun i p => if i = p.2 then g • x p.1 else 0)
    (fun _ _ => by split; exacts [smul_form g (h _), zero_mem _]) (fun p => by simpa using (Sited.commute ((far.apply p.1).symm.apply p.2)).eq) (add_comm ..).le] at i
  simp at i; linarith

def Gives (q : (R A)ˣ) (w v : Width) (x : ℝ) : Prop := ∃ (ι : Type) (_ : Fintype ι) (t : ι → A), (∀ i, t i ∈ sec q w) ∧ x ≤ ℓ.row v t

structure Dense (q : (R A)ˣ) (w : Width) : Prop where
  nef : 0 ≤ w
  gives {v : Width} : (∀ k, 0 < v k) → Gives q w v (vol m (v + w))

theorem Gives.smul (g : Laurent.Sym) : Gives q w v x → Gives (g • q) w v x := fun ⟨_, _, t, h, l⟩ => ⟨_, ‹_›, g • t, (smul_sec g <| h ·), by simpa⟩
theorem Dense.smul (h : Dense q w) (g : Laurent.Sym) : Dense (g • q) w := ⟨h.1, (h.2 · |>.smul g)⟩

theorem Gives.on (h : Gives q w v x) (s : S.Countable) (o : Lies Sᶜ q) : ∃ (ι : Type) (_ : Fintype ι) (t : ι → A), (∀ i, t i ∈ sec q w) ∧ x ≤ ℓ.row v t ∧ Lies Sᶜ t :=
  have ⟨_, _, t, h, l⟩ := h; have ⟨g, e, k⟩ := o.exists_copy s (Nominal.lies t); ⟨_, ‹_›, _, fun i => e ▸ smul_sec g (h i), (row_smul g v t).ge.trans' l, k⟩

theorem Dense.mul (h : Dense e v) (k : Dense q w) (p : q ⫫ e) : Dense (e * q) (v + w) := ⟨add_nonneg h.1 k.1, fun {u} z => by
  obtain ⟨S, c, l, r⟩ := p.exists_countable
  obtain ⟨_, _, s, hs, i⟩ := h.2 z
  obtain ⟨_, _, t, ht, j, o⟩ := (k.2 (v := u + v) fun k => add_pos_of_pos_of_nonneg (z k) (h.1 k)).on c l
  refine ⟨_, inferInstance, _, fun p : _ × _ => mul_sec (ht p.1) (hs p.2) (o.apply _) (by simpa), ?_⟩
  have := ℓ.row_mul u t fun _ j => (hs j).2
  grw [sum_const, ← i, ← j] at this; simpa [add_assoc] using this⟩

theorem dense_of_near (z : 0 ≤ w) (h : ∀ t > 0, ∀ ε > 0, Gives q w (dg t) (vol m (dg t + w) - ε)) : Dense q w := ⟨z, fun {v} p => by
  classical
  obtain ⟨M, x, hx, l⟩ := ((Space.toric (A := A)).onto p z).exists
  suffices ∀ ε > 0, ∃ t : Fin M → A, (∀ i, t i ∈ sec q (w + dg ε)) ∧ vol m (v + w) - 2 * ε ≤ ℓ.row v t by
    choose! t ht l using this
    obtain ⟨Λ, i, j, k⟩ := ((eventually_all.2 fun i => Lim.sec (ht · · i)).and <| (Lim.unit_const q).and <|
      Lim.len (x := fun ε => of fun _ : Unit => t ε) (fun ε p _ i => (ht ε p i).2) fun _ => v).exists
    exact ⟨_, inferInstance, _, j ▸ i, by simpa using k.above (Lim.pos l)⟩
  intro ε e
  obtain ⟨D, d, gen⟩ := eventually_general A (fun _ : Unit => Unit) (fun _ (_ : Fin M) => v) e
  obtain ⟨δ, d, lt, loss⟩ := ((small (f := id) (g := fun _ => D) d).and
    (small (f := fun δ => M * (vol m (v + dg δ) - vol m v * (1 - δ))) (g := fun _ => ε) (by simpa))).pos
  have V : 0 < vol m (dg δ) := vol_pos fun _ => d
  obtain ⟨ι, _, s, hs, full⟩ := h δ d _ (mul_pos V d)
  choose c hc u hu eq n using fun i => Space.solve (dg δ) (x i) (dg δ) s
  obtain ⟨k, hk, -, le⟩ := gen (fun _ => 0) (fun _ _ l (j : Fin M × ι) => if j.1 = l then s j.2 else 0) (u := fun _ j => u j.1 j.2) Set.countable_empty
    (fun _ _ => widen (hu ..) fun _ => lt.le) (by simpa using Nominal.lies _) fun _ => tame_of _ (hs ·.2 |>.1) fun _ _ _ => ite_eq_or_eq ..
  refine ⟨fun l => s ⬝ᵥ fun i => k (l, i), fun _ => (dot_sec hs fun _ => hk _).imp_right (Lim.wide · e), ?_⟩
  have i := ℓ.row_mul v x fun i (_ : Unit) => hc i
  replace le : (ℓ.row v fun p : _ × Unit => x p.1 * c p.1) ≤ ℓ.row v (fun l => s ⬝ᵥ fun i => k (l, i)) + ε :=
    le_trans (ℓ.sub id (·.1) (by simp [eval, eq, dotProduct, Fintype.sum_prod_type])) ((le ()).trans (by simp [eval, dotProduct, Fintype.sum_prod_type]))
  grw [← ℓ.row_mono x (w := v) (by widths), ← l, le, ← sum_le_sum (f := fun _ => vol m v * (1 - δ)) fun i _ => le_trans ?_ (Space.le_row ..)] at i
  · simp at i loss; linarith
  refine mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left ?_ V) (vol_nonneg ..)
  have := n i
  grw [ℓ.le_target (f := of fun (_ : Unit) (j : Option ι) => j.elim (x i) s) (u := fun _ => dg δ + w) fun _ j => by cases j; exacts [widen (hx i), widen (hs _).2]] at this
  simp at this; linarith⟩

theorem Dense.exists_sum (h : Dense q w) (d : ∀ k, 0 < v k) : ∃ (ι : Type) (_ : Fintype ι) (t : ι → A), (∀ i, t i ∈ sec q w) ∧
    ∀ y ∈ form (v + w), ∃ u : ι → A, (∀ i, u i ∈ form v) ∧ y = t ⬝ᵥ u := by
  obtain ⟨ι, _, t, ht, l⟩ := h.2 d
  refine ⟨ι, ‹_›, t, ht, fun y hy => ?_⟩
  choose c hc u hu e n using fun ε => Space.solve (0 + dg ε) y (v + dg ε) t
  replace hc ε (_ : ε > 0) := hc ε
  replace hu ε (_ : ε > 0) := hu ε
  obtain ⟨Λ, f, g, i, j, k, o⟩ := ((Lim.full hc fun ε p => by
    have := n ε
    grw [ℓ.le_target (f := of fun (_ : Unit) (j : Option ι) => j.elim y t) (u := fun _ => v + w + dg ε) fun _ j => by
      cases j; exacts [widen hy, widen (ht _).2]] at this
    obtain ⟨M, later⟩ := exists_row_nearly_surjective A (v := v + w) (u := dg ε) (fun k => add_pos_of_pos_of_nonneg (d k) (h.1 k)) (by widths)
    grw [← later (ht · |>.2) le_rfl, ← l] at this
    simp at this; nlinarith [vol_pos (m := m) (w := dg ε) fun _ => p]).and <| (Lim.form hc).and <| (Lim.form_const y).and <|
      (eventually_all.2 fun i => Lim.form (hu · · i)).and <| (eventually_all.2 fun i => Lim.form_const (t i)).and <|
      Lim.equation (fun _ => Lim.wide hy) hc (fun _ p i => Lim.wide (ht i).2 p) hu fun ε _ => e ε).exists
  obtain ⟨z, hz, inv, -⟩ := Common.inverse g.1 f
  exact ⟨_, fun i => mul_form (j i).1 hz, by simpa [mul_assoc, inv, i, k, Finset.sum_mul, dotProduct] using congr($o * z)⟩

theorem Dense.general (h : Dense q w) (s : S.Countable) (o : Lies Sᶜ q) {J : Type} [Fintype J] {a b : J → Type} [∀ j, Fintype (a j)] [∀ j, Fintype (b j)]
    (v : ∀ j, b j → Width) (B : ∀ j, Matrix (a j) (b j) A) (P : ∀ j, a j → b j → ι → A) {y : J → ι → A} (hy : ∀ j i, y j i ∈ form w) (off : Lies Sᶜ y) (z : 0 < ε)
    (on : ∀ j r, Lies S (B j r) ∧ P j r = 0 ∨ B j r = 0 ∧ Lies S (P j r)) :
    ∃ x : ι → A, (∀ i, x i ∈ sec q w) ∧ Lies Sᶜ x ∧ ∀ j, ℓ.len (v j) (eval (B j) (P j) (y j)) ≤ ℓ.len (v j) (eval (B j) (P j) x) + ε := by
  obtain ⟨δ, d, gen⟩ := eventually_general A a v z
  obtain ⟨κ, _, t, ht, k⟩ := h.exists_sum (v := dg δ) fun _ => d
  choose u hu e using fun j i => k _ (widen (hy j i))
  obtain ⟨g, f, l⟩ := (lies_prod.2 ⟨o, off⟩).exists_copy s (Nominal.lies (t, fun j (p : _ × _) => u j p.1 p.2))
  simp only [Prod.smul_mk, Prod.mk.injEq, lies_prod] at f l
  have conj {w} (k : Lies Sᶜ w) : Lies Sᶜ (q * w * q⁻¹.1) := (sited _ _).mul_mem (mul_mem ((lies_val _).2 o) k) ((lies_val _).2 (lies_inv o))
  obtain ⟨c, hc, r, le⟩ := gen B (fun j r s (p : ι × κ) => P j r s p.1 * g • t p.2) s (fun _ _ => smul_form g (hu ..)) l.2 fun j =>
    ⟨_, fun p => mem_ratio.1 (f.1 ▸ smul_sec g (ht p.2)).1, lies_pi.2 fun p => (sited _ _).mul_mem (mul_mem ((lies_val _).2 (lies_inv o)) (lies_emb (l.1.apply p.2))) (one_mem _),
      fun w o c r => (on j r).elim (fun h => ⟨w, fun s => ⟨commute_of (lies_emb (h.1.apply s)) o, by simp [h.2]⟩⟩) fun h => ⟨q * w * q⁻¹.1, fun s => ⟨by simp [h.1], fun p => by
        rw [map_mul]; exact SemiconjBy.mul_left (commute_of (lies_emb ((h.2.apply s).apply p.1)) (conj o)) (semiconj (c p))⟩⟩⟩
  have dot j (c : ι × κ → A) : eval (B j) (fun r s p => P j r s p.1 * g • t p.2) c = eval (B j) (P j) fun i => (g • t) ⬝ᵥ fun k => c (i, k) := by
    simp [eval, dotProduct, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]
  refine ⟨fun i => (g • t) ⬝ᵥ fun k => c (i, k), fun _ => dot_sec (fun k => f.1 ▸ smul_sec g (ht k)) fun _ => hc _,
    lies_pi.2 fun _ => (sited A _).sum_mem fun k _ => mul_mem (l.1.apply k) (r.apply _), fun j => ?_⟩
  rw [← dot]; convert le j using 2
  rw [dot, ← f.2]; congr 1; ext; simp [e, dotProduct, smul_sum]

def Reach (q : (R A)ˣ) (w v : Width) (r : A) (W : Width) (a x : ℝ) : Prop := ∃ (ι : Type) (_ : Fintype ι) (s : ι → A), (∀ i, s i ∈ sec q w) ∧ x ≤ ℓ.row v s ∧
  ∀ v, ℓ.row v (r * s ·) ≤ a * vol m (v + W)

theorem Reach.mono {r a a' x' w' v'} (h : Reach q w v r W a x) (k : x' ≤ x) (i : w ≤ w' := by widths) (j : v ≤ v' := by widths) (l : a ≤ a' := by linarith) :
    Reach q w' v' r W a' x' :=
  have ⟨_, _, s, p, q, n⟩ := h
  ⟨_, ‹_›, s, (p · |>.imp_right (widen · i)), k.trans (q.trans (ℓ.row_mono s j)), fun v => (n v).trans (mul_le_mul_of_nonneg_right l (vol_nonneg ..))⟩

theorem reach_zero : Reach q w v 0 0 0 x ↔ Gives q w v x :=
  exists₃_congr fun _ _ _ => and_congr_right' <| and_iff_left fun v => by simp only [zero_mul]; exact ℓ.zero.le

theorem Lim.reach {q : ℝ → (R A)ˣ} {r} {a f : ℝ → ℝ} {t : ℝ} (p : 0 < t) (z : 0 < δ) (h : ∀ᶠ ε in 𝓝[>] 0, Reach (q ε) (w + dg ε) (dg t) r W (a ε) (f ε))
    (ca : ContinuousAt a 0 := by fun_prop) (cf : ContinuousAt f 0 := by fun_prop) : ∀ᶠ Λ in lim, Reach (limUnit Λ q) w (dg t + dg δ) r W (a 0) (f 0 - δ) := by
  obtain ⟨N, few⟩ := exists_const_combinations_row_le A (dg t) (w + dg 1) (v := dg δ) (fun _ => z) z
  have : ∀ᶠ ε in 𝓝[>] 0, ∃ s : Fin N → sec (q ε) (w + dg ε), f ε - δ ≤ ℓ.row (dg t + dg δ) (s · |>.1) ∧ ∀ v, ℓ.row v (r * s ·) ≤ a ε * vol m (v + W) := by
    filter_upwards [h, Ioo_mem_nhdsGT one_pos] with ε ⟨_, _, s, hs, l, k⟩ ⟨_, e⟩
    obtain ⟨c, hc, i⟩ := few fun i => ⟨(hs i).1, widen (hs i).2⟩
    exact ⟨fun l => ⟨_, dot_sec hs (hc l)⟩, by linarith, fun v => (k v).trans' <|
      ℓ.row_le 1 (flip c) (fun _ _ => const_form (hc ..)) (by simp [flip, dotProduct, Finset.mul_sum, mul_assoc])⟩
  obtain ⟨s, h⟩ := Filter.skolem.1 this
  obtain ⟨u, hr⟩ := Filtered.exists_form r
  have mul ε (_ : ε > 0) i : r * s ε i ∈ form (u + w + dg ε) := mul_form hr (s ε i).2.2
  have one ε (p : ε > 0) := Lim.wide (Filtered.one_mem (A := A)) p
  filter_upwards [eventually_all.2 fun i => Lim.sec fun ε _ => (s ε i).2, Lim.len (x := fun ε => of fun (_ : Unit) i => (s ε i).1) (fun ε _ _ i => (s ε i).2.2) fun _ => dg t + dg δ,
    Lim.closed (l := lim) (P := fun Λ v => ℓ.row v (fun i => r * limForm Λ (s · i)) ≤ a 0 * vol m (v + W)) (fun v => by
      filter_upwards [Lim.len (x := fun ε => of fun (_ : Unit) i => r * s ε i) (fun ε p _ => mul ε p) fun _ => v, Lim.form_const r, Lim.form_const (1 : A),
        eventually_all.2 fun i => Lim.equation (fun _ => Lim.wide hr) (fun ε _ => (s ε i).2.2) (fun ε p (_ : Unit) => mul ε p i) (fun ε p _ => one ε p)
          (by simp [dotProduct])] with Λ i j k l
      simp only [j, k] at l; simpa [l] using i.below (h.mono fun _ h => h.2 v)) fun _ => isClosed_le (by fun_prop) (by fun_prop)] with Λ i j k
  exact ⟨_, inferInstance, _, i, j.above (h.mono fun _ h => h.1), k⟩

theorem Lim.dense {q : ℝ → (R A)ˣ} (z : 0 ≤ w) (h : ∀ t > 0, ∀ δ > 0, ∀ᶠ ε in 𝓝[>] 0, Gives (q ε) (w + dg ε) (dg (t + δ)) (vol m (dg t + w) - δ)) :
    ∀ᶠ Λ in lim, Dense (limUnit Λ q) w := by
  filter_upwards [eventually_countable_forall.2 fun t : {t : ℚ // 0 < (t : ℝ)} => eventually_countable_forall.2 fun δ : {t : ℚ // 0 < (t : ℝ)} =>
    Lim.reach (add_pos t.2 δ.2) δ.2 ((h _ t.2 _ δ.2).mono fun _ => reach_zero.2)] with Λ k
  refine dense_of_near z fun t p ε e => ?_
  obtain ⟨δ, d, i, j⟩ := ((small (f := (3 * ·)) (g := fun _ => t) (by simpa)).and
    (small (f := fun _ => vol m (dg t + w) - ε) (g := fun δ => vol m (dg (t - 3 * δ) + w) - 2 * δ) (by simpa))).pos
  obtain ⟨η, n, n'⟩ := exists_rat_btwn d
  obtain ⟨s, l, l'⟩ := exists_rat_btwn (show t - 3 * δ < t - 2 * δ by linarith)
  replace k := k ⟨s, by linarith⟩ ⟨η, n⟩
  exact reach_zero.1 (k.mono (by linarith [vol_mono (m := m) (w := dg (t - 3 * δ) + w) (w' := dg s + w) (by widths)]))

def Roughly (w : Width) (r : A) (W : Width) (a x ε : ℝ) : Prop := ∀ S : Set Site, S.Countable →
  ∃ q : (R A)ˣ, Lies Sᶜ q ∧ Reach q (w + dg ε) (dg ε) r W a x ∧ Gives q (w + dg ε) (dg ε) (vol m w - ε)

theorem Lim.gives {q : ℝ → (R A)ˣ} (p : ∀ k, 0 < w k) (g : ∀ᶠ ε in 𝓝[>] 0, Gives (q ε) (w + dg ε) (dg ε) (vol m w - ε)) : ∀ᶠ Λ in lim, Dense (limUnit Λ q) w :=
  Lim.dense (p · |>.le) fun t z δ d => by
    obtain ⟨M, later⟩ := exists_row_nearly_surjective A p (u := dg t) (by widths)
    filter_upwards [g, Ioo_mem_nhdsGT d, small (f := fun ε => M * (vol m (dg ε + (w + dg ε)) - (vol m w - ε))) (g := fun _ => δ) (by simpa)] with ε ⟨_, _, s, hs, n⟩ ⟨_, j⟩ l
    refine ⟨_, _, s, hs, le_trans ?_ ((later (t := dg ε) (hs · |>.2) (by widths)).trans (ℓ.row_mono s))⟩
    grw [← n, l, add_comm]

theorem exists_reach {r : A} {a} (p : ∀ k, 0 < w k) (s : S.Countable) (h : ∀ ε ∈ Set.Ioc 0 1, Roughly w r W (a + ε) (x - ε) ε) :
    ∃ q : (R A)ˣ, Lies Sᶜ q ∧ Dense q w ∧ ∀ ε > 0, Reach q w (dg ε) r W a (x - ε) := by
  choose! q o k g using fun ε (p : ε > 0) => h (min ε 1) (by simpa) S s
  obtain ⟨Λ, i, j, l⟩ := ((Lim.unit_lies o).and <| (Lim.gives p <| Eventually.mono (Ioo_mem_nhdsGT one_pos) fun ε h => by
    simpa only [min_eq_left h.2.le] using g ε h.1).and <| eventually_countable_forall.2 fun t : {t : ℚ // 0 < (t : ℝ)} =>
      Lim.reach (q := q) (w := w) (r := r) (W := W) (a := (a + ·)) (f := (x - ·)) t.2 t.2 (by
        filter_upwards [Ioo_mem_nhdsGT one_pos, Ioo_mem_nhdsGT t.2] with ε ⟨e, i⟩ ⟨_, j⟩
        have := k ε e; rw [min_eq_left i.le] at this; exact this.mono le_rfl)).exists
  refine ⟨_, i, j, fun ε e => ?_⟩
  obtain ⟨t, n, n'⟩ := exists_rat_btwn (half_pos e)
  exact (l ⟨t, n⟩).mono (by linarith)

end SteinbergForms.Canonical.Forms

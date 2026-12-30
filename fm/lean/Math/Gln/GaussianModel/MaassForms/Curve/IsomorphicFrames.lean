import Gln.GaussianModel.MaassForms.Curve.IsomorphicFrames.ExactIsomorphism
import Gln.GaussianModel.MaassForms.Curve.IsomorphicFrames.ThinDiagonal
import Gln.GaussianModel.MaassForms.Curve.Extension

noncomputable section

namespace Maass

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Function Copying

variable {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] {G : HaarGroup} {P P' : Type} [MulAction G P] [Points G P] [MulAction G P'] [Points G P'] {I : Type}
  {F : SubField Ω} {N N' N'' Q Q' D : Ω.Sub Unit} {X X' X'' : I → Ω.Sub Unit} {δ δ' : ℝ} {T T' T'' : Frame Ω G P}

def NearIso (F : SubField Ω) (δ : ℝ) (N : Ω.Sub Unit) (X : I → Ω.Sub Unit) (N' : Ω.Sub Unit) (X' : I → Ω.Sub Unit) : Prop :=
  ∀ R : Set Site, R.Countable → ∃ Q Q' Θ, F Q ∧ F Q' ∧ F Θ ∧ On Rᶜ Q ∧ On Rᶜ Q' ∧ Q ≠ ⊥ ∧ Q' ≠ ⊥ ∧ GraphIso Θ ⊥ (N ⊓ Q) ⊥ (N' ⊓ Q') ∧
    ∀ i, dist (Θ.relImage (X i ⊓ Q)) (X' i ⊓ Q') ≤ δ * rk (N ⊓ Q)

theorem nearIso_iff : NearIso F δ N X N' X' ↔ ∀ R : Set Site, R.Countable → ∃ Q Q' Θ, On Rᶜ Q ∧ On Rᶜ Q' ∧ Witness F δ N X N' X' Q Q' Θ :=
  forall₂_congr fun _ _ => exists₃_congr fun _ _ _ =>
    ⟨fun ⟨a, b, c, d, e, f, g, h, i⟩ => ⟨d, e, ⟨a, b, c⟩, ⟨f, g⟩, h, i⟩, fun ⟨d, e, ⟨a, b, c⟩, ⟨f, g⟩, h, i⟩ => ⟨a, b, c, d, e, f, g, h, i⟩⟩

theorem NearIso.exists_witness (h : NearIso F δ N X N' X') {S A : Set Site} (c : S.Countable) (o : On S N ∧ ∀ i, On S (X i))
    (o' : On S N' ∧ ∀ i, On S (X' i)) (a : A.Infinite) (d : Disjoint S A) : ∃ Q Q' Θ, On A Q ∧ On A Q' ∧ On (S ∪ A) Θ ∧ Witness F δ N X N' X' Q Q' Θ :=
  have ⟨_, _, _, q, q', w⟩ := nearIso_iff.1 h S c
  w.into c o o' q q' a d

theorem NearIso.comp {J : Type} (h : NearIso F δ N X N' X') (f : J → I) : NearIso F δ N (X ∘ f) N' (X' ∘ f) := nearIso_iff.2 fun R c =>
  have ⟨_, _, _, q, q', w⟩ := nearIso_iff.1 h R c
  ⟨_, _, _, q, q', w.mem, w.ne, w.iso, fun _ => w.near _⟩

theorem NearIso.mono (h : NearIso F δ N X N' X') (l : δ ≤ δ') : NearIso F δ' N X N' X' := nearIso_iff.2 fun R c =>
  have ⟨_, _, _, q, q', w⟩ := nearIso_iff.1 h R c
  ⟨_, _, _, q, q', w.mem, w.ne, w.iso, fun i => (w.near i).trans (mul_le_mul_of_nonneg_right l (rk_nonneg _))⟩

namespace Frame

private theorem rk_whole (T : Frame Ω G P) (p : 0 ≤ T.width) : rk (T.K 0) = T.unit * T.width := by simp [T.rk_K, p]
private theorem K_of_nonpos (T : Frame Ω G P) (p : T.width ≤ 0) (E) : T.K E = ⊥ := T.K_eq_bot.2 (p.trans E.mass_nonneg)

@[simps] def times (T : Frame Ω G P) (Q : Ω.Sub Unit) (n : Q ≠ ⊥) {R : Set Site} (c : R.Countable) (o : On R Q) (d : Disjoint T.sites R) : Frame Ω G P :=
  ⟨fun E => T.K E ⊓ Q, T.width, T.unit * rk Q, T.sites ∪ R, mul_pos T.unit_pos ((rk_nonneg Q).lt_of_ne' (by simpa)), T.countable.union c,
    fun E => (On _).inf (On.inl (T.on_K E)) (On.inr o), fun E => by rw [(On.indep (T.on_K E) o d).rk_inf, T.rk_K]; ring,
    fun E E' => by rw [T.K_sup, inf_inf_distrib_right]⟩

structure IsCopy (T T' : Frame Ω G P) : Prop where
  width : T'.width = T.width
  near (n : ℕ) (E : Fin n → Divisor G P) {δ : ℝ} : 0 < δ → NearIso ⊤ δ (T.K 0) (fun i => T.K (E i)) (T'.K 0) fun i => T'.K (E i)

end Frame

variable [Complete Ω] [Complete Ω']

theorem NearIso.symm (h : NearIso F δ N X N' X') (l : ∀ i, X i ≤ N) (l' : ∀ i, X' i ≤ N') [Finite I] : NearIso F δ N' X' N X := nearIso_iff.2 fun R c =>
  have ⟨_, _, _, q, q', w⟩ := nearIso_iff.1 h R c
  have _ := l'; ⟨_, _, _, q', q, w.symm l⟩

theorem NearIso.trans (h : NearIso F δ N X N' X') (h' : NearIso F δ' N' X' N'' X'') (l' : ∀ i, X' i ≤ N') [Finite I] : NearIso F (δ + δ') N X N'' X'' := by
  refine nearIso_iff.2 fun R r => have _ := l'; ?_
  have k (N : Ω.Sub Unit) (X : I → Ω.Sub Unit) := (eventually_on N).and (eventually_all.2 fun i => eventually_on (X i))
  obtain ⟨S, c, s, o, o', o''⟩ := Site.exists_large ((Site.eventually_subset r).and ((k N X).and ((k N' X').and (k N'' X''))))
  obtain ⟨A, a, i, d⟩ := exists_infinite c
  obtain ⟨B, -, j, e⟩ := exists_infinite (c.union a)
  obtain ⟨Q, Q', Θ, _, _, _, w⟩ := h.exists_witness c o o' i d
  obtain ⟨Z, Z', Ψ, _, _, _, w'⟩ := h'.exists_witness c o' o'' j (by sites)
  have u := w.times w'.mem.1 w'.ne.1 (by sites) (by sites) (by sites) (by sites [o.2]) (by sites [o'.2])
  have u' := w'.times w.mem.2.1 w.ne.2 (by sites) (by sites) (by sites) (by sites [o'.2]) (by sites [o''.2])
  exact ⟨Q ⊓ Z, Z' ⊓ Q', _, by sites, by sites, u.comp (inf_comm Z Q' ▸ u')⟩

theorem NearIso.of_sends [Finite I] (r : F.Rich) (b t : I) (h : Sends F (δ * rk (X t ⊓ Q)) (X · ⊓ Q) (X' · ⊓ Q')) (m : F (X t) ∧ F (X' t) ∧ F Q ∧ F Q')
    (x : ∀ j, X j ≤ X t ∧ Indep (X j) Q ∧ old F (X j)) (x' : ∀ j, X' j ≤ X' t ∧ Indep (X' j) Q' ∧ old F (X' j)) (z : X b = ⊥ ∧ X' b = ⊥)
    (n : X t ⊓ Q ≠ ⊥) (n' : X' t ⊓ Q' ≠ ⊥) (p : 0 < δ) (a : |rk (X t ⊓ Q) - rk (X' t ⊓ Q')| ≤ δ * rk (X t ⊓ Q)) : NearIso F (100 * δ) (X t) X (X' t) X' :=
  nearIso_iff.2 fun _ => h.witness r m x x' z n n' p a

theorem NearIso.of_congruent [Finite I] (r : F.Rich) (m : F N ∧ F N' ∧ F Q ∧ F Q' ∧ F D) (n : N ⊓ Q ≠ ⊥) (n' : N' ⊓ Q' ≠ ⊥) (i : Indep N Q) (i' : Indep N' Q')
    (x : ∀ i, X i ≤ N ∧ Indep (X i) Q) (x' : ∀ i, X' i ≤ N' ∧ Indep (X' i) Q') (o : ∀ i, old F (X i) ∧ old F (X' i)) (p : 0 < δ)
    (a : rk (N ⊓ Q ⊓ D) ≤ δ * rk (N ⊓ Q)) (a' : rk (N' ⊓ Q' ⊓ D) ≤ δ * rk (N ⊓ Q)) (b : dist (N ⊓ Q ⊔ D) (N' ⊓ Q' ⊔ D) ≤ δ * rk (N ⊓ Q))
    (h : ∀ i, dist (X i ⊓ Q ⊔ D) (X' i ⊓ Q' ⊔ D) ≤ δ * rk (N ⊓ Q)) : NearIso F (200 * δ) N X N' X' := by
  obtain ⟨f, f', q, q', d⟩ := m
  let Y (N : Ω.Sub Unit) (X : I → Ω.Sub Unit) : I ⊕ Bool → Ω.Sub Unit := Sum.elim X (cond · N ⊥)
  have y : ∀ j, Y N X j ≤ N ∧ Indep (Y N X j) Q ∧ old F (Y N X j) := by simp [Y, x, o, i, le_baseConstantPart f]
  have y' : ∀ j, Y N' X' j ≤ N' ∧ Indep (Y N' X' j) Q' ∧ old F (Y N' X' j) := by simp [Y, x', o, i', le_baseConstantPart f']
  have near : ∀ j, dist (Y N X j ⊓ Q ⊔ D) (Y N' X' j ⊓ Q' ⊔ D) ≤ δ * rk (N ⊓ Q) := by simp [Y, h, b, p]
  refine ((of_sends (δ := 2 * δ) (X := Y N X) (X' := Y N' X') r (.inr false) (.inr true) ?_ ⟨f, f', q, q'⟩ y y' ⟨rfl, rfl⟩ n n' (by positivity) ?_).comp
    Sum.inl).mono (by linarith)
  · refine (Sends.of_congruent d (F.inf f' q') (fun j => inf_le_inf_right Q' (y' j).1) near).mono ?_
    simp only [Y, Sum.elim_inr, cond, inf_comm D]; linarith
  · have := abs_le.1 ((abs_rk_sub_le ..).trans b)
    simp only [Y, Sum.elim_inr, cond, abs_le]
    constructor <;> linarith [rk_sup_add_inf (N ⊓ Q) D, rk_sup_add_inf (N' ⊓ Q') D, rk_nonneg (N ⊓ Q ⊓ D), rk_nonneg (N' ⊓ Q' ⊓ D)]

theorem Frame.nearIso_of_sends [Finite I] (r : F.Rich) (w : T'.width = T.width) (m : F (T.K 0) ∧ F (T'.K 0)) (o : ∀ E, old F (T.K E) ∧ old F (T'.K E))
    (E : I → Divisor G P) (p : 0 < δ) (h : 0 < T.width → ∀ (J : Type) [Finite J] (E : J → Divisor G P), ∀ δ > 0, ∃ Q Q' : Ω.Sub Unit, F Q ∧ F Q' ∧ Q ≠ ⊥ ∧
      T.unit * rk Q = T'.unit * rk Q' ∧ (∀ E, Indep (T.K E) Q ∧ Indep (T'.K E) Q') ∧ Sends F (δ * rk Q) (fun j => T.K (E j) ⊓ Q) fun j => T'.K (E j) ⊓ Q') :
    NearIso F δ (T.K 0) (fun i => T.K (E i)) (T'.K 0) fun i => T'.K (E i) := by
  obtain z | z := le_or_gt T.width 0
  · obtain ⟨Θ, f, i⟩ := r.exists_graphIso (ι := Unit) (κ := Unit) F.bot F.bot F.bot F.bot le_rfl le_rfl rfl
    simp only [T.K_of_nonpos z, T'.K_of_nonpos (w ▸ z)]
    exact fun R _ => ⟨⊤, ⊤, Θ, by simp [f, i, i.relImage_kernel, ← rk_eq_zero (a := (⊤ : Ω.Sub Unit))]⟩
  obtain ⟨ψ, big⟩ := exists_profile_mass G z.le
  obtain ⟨x⟩ := Points.nonempty G (P := P)
  let A : I ⊕ Bool → Divisor G P := Sum.elim E (cond · 0 (ψ.about x))
  have := T.unit_pos
  obtain ⟨Q, Q', q, q', n, u, i, s⟩ := h z _ A (δ / 100 * (T.unit * T.width)) (by positivity)
  have e : rk (T.K 0 ⊓ Q) = T.unit * T.width * rk Q := by rw [(i 0).1.rk_inf, T.rk_whole z.le]
  have e' : rk (T'.K 0 ⊓ Q') = T.unit * T.width * rk Q := by rw [(i 0).2.rk_inf, T'.rk_whole (w ▸ z.le), w]; linear_combination -T.width * u
  have pos : 0 < T.unit * T.width * rk Q := by have := rk_pos.2 n; positivity
  exact ((NearIso.of_sends (δ := δ / 100) (X := fun j => T.K (A j)) (X' := fun j => T'.K (A j)) r (.inr false) (.inr true)
    (s.mono (by simp [A, e, mul_assoc])) ⟨m.1, m.2, q, q'⟩ (fun _ => ⟨T.K_le _, (i _).1, (o _).1⟩) (fun _ => ⟨T'.K_le _, (i _).2, (o _).2⟩)
    (by simp [A, K_eq_bot, big, w]) (rk_pos.1 (pos.trans_eq e.symm)) (rk_pos.1 (pos.trans_eq e'.symm)) (by positivity)
    (by simp only [A, Sum.elim_inr, cond, e, e', sub_self, abs_zero]; positivity)).comp Sum.inl).mono (by linarith)

private theorem whole_ne_bot {Ω : Lin} [Tensor Ω] : (⊤ : Ω.Sub Unit) ≠ ⊥ := rk_pos.1 (by simp)

theorem Frame.nearIso_move [Finite I] (r : F.Rich) (m : F (T.K 0)) (o : ∀ E, old F (T.K E)) (g) (E : I → Divisor G P) (p : 0 < δ) :
    NearIso F δ (T.K 0) (fun i => T.K (E i)) ((T.move g).K 0) fun i => (T.move g).K (E i) :=
  nearIso_of_sends (T := T) (T' := T.move g) r rfl ⟨m, F.perm_mem g m⟩ (fun E => ⟨o E, (old F).perm_mem g (o E)⟩) E p fun _ _ _ E _ p =>
    ⟨⊤, ⊤, F.top, F.top, whole_ne_bot, rfl, by simp, by simpa using Sends.perm r (fun j => o (E j)) g p⟩

variable [IsRich Ω] [IsRich Ω']

namespace Frame.IsCopy

omit [Complete Ω] [IsRich Ω] in
theorem nearIso [Finite I] (h : T.IsCopy T') (E : I → Divisor G P) (p : 0 < δ) : NearIso ⊤ δ (T.K 0) (fun i => T.K (E i)) (T'.K 0) fun i => T'.K (E i) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin I
  simpa [comp_def] using (h.near n (E ∘ e.symm) p).comp e

theorem exists_iso [Finite I] (h : T.IsCopy T') (z : 0 < T.width) (E : I → Divisor G P) (p : 0 < δ) {R : Set Site} (c : R.Countable) :
    ∃ A Q Q' Θ, A.Countable ∧ Disjoint (T.sites ∪ T'.sites ∪ R) A ∧ On A Q ∧ On A Q' ∧ On (T.sites ∪ T'.sites ∪ A) Θ ∧ (Q ≠ ⊥ ∧ Q' ≠ ⊥) ∧
      T.unit * rk Q = T'.unit * rk Q' ∧ GraphIso Θ ⊥ (T.K 0 ⊓ Q) ⊥ (T'.K 0 ⊓ Q') ∧ ∀ i, dist (Θ.relImage (T.K (E i) ⊓ Q)) (T'.K (E i) ⊓ Q') ≤ δ * rk Q := by
  have s := T.countable.union T'.countable
  have pos := mul_pos T.unit_pos z
  obtain ⟨A, a, i, d⟩ := exists_infinite (s.union c)
  obtain ⟨Q, Q', Θ, q, q', θ, w⟩ := (h.nearIso E (div_pos p pos)).exists_witness s ⟨On.inl (T.on_K _), fun _ => On.inl (T.on_K _)⟩
    ⟨On.inr (T'.on_K _), fun _ => On.inr (T'.on_K _)⟩ i (by sites)
  have e : rk (T.K 0 ⊓ Q) = T.unit * T.width * rk Q := by rw [Indep.rk_inf (by sites [T.on_K 0]), T.rk_whole z.le]
  refine ⟨A, Q, Q', Θ, a, d, q, q', θ, w.ne, mul_right_cancel₀ z.ne' ?_, w.iso, fun i => (w.near i).trans_eq ?_⟩
  · rw [← w.rk_eq, Indep.rk_inf (by sites [T'.on_K 0]), T'.rk_whole (h.width ▸ z.le), h.width] at e; linarith
  · rw [e, ← mul_assoc, div_mul_cancel₀ _ pos.ne']

theorem of_sends (w : T'.width = T.width) (h : 0 < T.width → ∀ (J : Type) [Finite J] (E : J → Divisor G P), ∀ δ > 0, ∃ Q Q' : Ω.Sub Unit, Q ≠ ⊥ ∧
    T.unit * rk Q = T'.unit * rk Q' ∧ (∀ E, Indep (T.K E) Q ∧ Indep (T'.K E) Q') ∧ Sends ⊤ (δ * rk Q) (fun j => T.K (E j) ⊓ Q) fun j => T'.K (E j) ⊓ Q') :
    T.IsCopy T' := ⟨w, fun _ E _ p => nearIso_of_sends rich_top w (by simp) (by simp) E p (by simpa only [SubField.top_apply, true_and])⟩

theorem refl (T : Frame Ω G P) : T.IsCopy T := of_sends rfl fun _ _ _ _ _ p => ⟨⊤, ⊤, whole_ne_bot, rfl, by simp, .of_dist (by simp [p.le])⟩
theorem symm (h : T.IsCopy T') : T'.IsCopy T := ⟨h.width.symm, fun n E _ p => (h.near n E p).symm (fun _ => T.K_le _) fun _ => T'.K_le _⟩
theorem trans (h : T.IsCopy T') (h' : T'.IsCopy T'') : T.IsCopy T'' :=
  ⟨h'.width.trans h.width, fun n E δ p => add_halves δ ▸ (h.near n E (half_pos p)).trans (h'.near n E (half_pos p)) fun _ => T'.K_le _⟩
theorem sub (h : T.IsCopy T') (E) : (T.sub E).IsCopy (T'.sub E) := of_sends (by simp [h.width]) fun z _ _ B _ p => by
  obtain ⟨A, Q, Q', Θ, -, d, q, q', -, n, u, -, s⟩ := h.exists_iso (z.trans_le (by simp)) (E + B ·) p Set.countable_empty
  exact ⟨Q, Q', n.1, u, fun _ => ⟨On.indep (T.on_K _) q (by sites), On.indep (T'.on_K _) q' (by sites)⟩, Θ, trivial, s⟩
theorem translate (h : T.IsCopy T') (g) : (T.translate g).IsCopy (T'.translate g) := ⟨h.width, fun n E _ => h.near n (g • E ·)⟩
theorem move (T : Frame Ω G P) (g) : T.IsCopy (T.move g) := ⟨rfl, fun _ E _ => nearIso_move rich_top trivial (by simp) g E⟩
theorem map (h : T.IsCopy T') (j : SitedFieldEmbedding Ω Ω') : (T.map j).IsCopy (T'.map j) := ⟨h.width, fun n E _ p => nearIso_iff.2 fun R c =>
  have ⟨_, _, _, q, q', w⟩ := nearIso_iff.1 (h.near n E p) R c
  ⟨_, _, _, j.on q, j.on q', w.map j.toEmb fun _ => trivial⟩⟩
theorem times (T : Frame Ω G P) (Q n) {R} (c o) (d : Disjoint T.sites R) : T.IsCopy (T.times Q n c o d) := of_sends rfl fun _ _ _ _ _ p =>
  ⟨Q, ⊤, n, by simp, fun _ => ⟨On.indep (T.on_K _) o d, by simp⟩, .of_dist (by simp [p])⟩
theorem of_iso {Θ} (w : T'.width = T.width) (o : On T.sitesᶜ Q) (h : GraphIso Θ ⊥ (T.K 0 ⊓ Q) ⊥ (T'.K 0)) (e : ∀ E, T'.K E = Θ.relImage (T.K E ⊓ Q)) :
    T.IsCopy T' := of_sends w fun z _ _ _ _ p => by
  have i (E) := On.indep_compl (T.on_K E) o
  have r := h.rk_sub
  rw [(i 0).rk_inf, T.rk_whole z.le, T'.rk_whole (w ▸ z.le), w] at r
  have u : T.unit * rk Q = T'.unit := mul_right_cancel₀ z.ne' (by linarith)
  exact ⟨Q, ⊤, fun n => T'.unit_pos.ne (by simpa [n] using u), by simpa, by simpa, Θ, trivial, by simp [e, p]⟩
theorem relabel {G' : HaarGroup} {P' : Type} [MulAction G' P'] [Points G' P'] (h : T.IsCopy T') {U U' : Frame Ω G' P'} (f : Divisor G' P' → Divisor G P)
    (z : f 0 = 0) (w : U'.width = U.width) (e : ∀ E, U.K E = T.K (f E)) (e' : ∀ E, U'.K E = T'.K (f E)) : U.IsCopy U' :=
  ⟨w, fun n E _ p => by simpa only [e, e', z] using h.near n (fun i => f (E i)) p⟩

theorem of_near (w : T'.width = T.width) (h : ∀ (s : Finset (Divisor G P)), ∀ δ > 0, ∃ U, T.IsCopy U ∧ ∀ E ∈ s, dist (U.K E) (T'.K E) ≤ δ) : T.IsCopy T' := by
  classical
  obtain z | z := le_or_gt T.width 0
  · exact of_sends w (absurd · z.not_gt)
  have r : 0 < rk (T'.K 0) := by simpa [rk_pos, K_eq_bot, w]
  refine symm ⟨w.symm, fun n E δ p => ?_⟩
  obtain ⟨U, c, d⟩ := h (insert 0 (Finset.univ.image E)) (min (δ / 400 * rk (T'.K 0)) (rk (T'.K 0) / 2)) (by positivity)
  simp only [Finset.forall_mem_insert, Finset.forall_mem_image, Finset.mem_univ, forall_const, le_min_iff, dist_comm (U.K _)] at d
  have n (e : U.K 0 = ⊥) : False := by have := d.1.2; rw [e, dist_bot] at this; linarith
  have pos : 0 ≤ δ / 400 * rk (T'.K 0) := by positivity
  exact ((NearIso.of_congruent (δ := δ / 400) (Q := ⊤) (Q' := ⊤) (D := ⊥) rich_top (by simp) (by simpa using rk_pos.1 r) (by simpa) (by simp) (by simp)
    (by simp [K_le]) (by simp [K_le]) (by simp) (by positivity) (by simpa) (by simpa) (by simpa using d.1.1) fun i => by simpa using (@d.2 i).1).trans
    (c.symm.nearIso E (half_pos p)) fun _ => U.K_le _).mono (by linarith)

theorem rk_poly (h : T.IsCopy T') {f : (I → Ω.Sub Unit) → Ω.Sub Unit} (p : LatPoly f) (E : I → Divisor G P) {Z : I → Ω.Sub Unit} {R : Set Site}
    (c : R.Countable) (o : ∀ a, On R (Z a)) (d : Disjoint T.sites R) (d' : Disjoint T'.sites R) :
    rk (f fun a => T'.K (E a) ⊓ Z a) / T'.unit = rk (f fun a => T.K (E a) ⊓ Z a) / T.unit := by
  obtain z | z := le_or_gt T.width 0
  · simp [T.K_of_nonpos z, T'.K_of_nonpos (h.width ▸ z), bot_unique (p.le fun _ => le_rfl)]
  obtain ⟨s, k, near⟩ := p.abs_rk_sub
  have key (δ) (q : 0 < δ) : |rk (f fun a => T.K (E a) ⊓ Z a) - rk (f fun a => T'.K (E a) ⊓ Z a) / T'.unit * T.unit| ≤ k * δ := by
    obtain ⟨A, Q, Q', Θ, -, _, _, _, _, n, u, i, e⟩ := h.exists_iso z (fun a : s => E a) q c
    have := near (fun a => T.K (E a)) (fun a => T'.K (E a)) Z i (fun _ => T.K_le _) (fun a => by sites [T.on_K (E a)]) (Q' := Q')
      (fun a => by sites [T'.on_K (E a)]) (by sites) fun a m => e ⟨a, m⟩
    refine le_of_mul_le_mul_right ?_ (rk_pos.2 n.1)
    rwa [mul_assoc, ← abs_of_nonneg (rk_nonneg Q), ← abs_mul, abs_of_nonneg (rk_nonneg Q), sub_mul, mul_assoc, u, ← mul_assoc, div_mul_cancel₀ _ T'.unit_pos.ne']
  have t : Tendsto (k * ·) (𝓝[>] (0 : ℝ)) (𝓝 0) := ((continuous_const_mul k).tendsto' 0 0 (mul_zero k)).mono_left nhdsWithin_le_nhds
  exact eq_div_of_mul_eq T.unit_pos.ne' (eq_of_abs_sub_nonpos (ge_of_tendsto t (eventually_nhdsWithin_of_forall key))).symm

theorem rk_poly₂ {U U' : Frame Ω G P} (h : T.IsCopy U) (h' : T'.IsCopy U') (d : Disjoint T.sites T'.sites) (d' : Disjoint U.sites U'.sites)
    {f : (Divisor G P × Divisor G P → Ω.Sub Unit) → Ω.Sub Unit} (p : LatPoly f) :
    rk (f fun a => U.K a.1 ⊓ U'.K a.2) / (U.unit * U'.unit) = rk (f fun a => T.K a.1 ⊓ T'.K a.2) / (T.unit * T'.unit) := by
  obtain ⟨g, e⟩ := Site.exists_disjoint T.countable (T'.countable.union U'.countable)
  obtain ⟨e, e'⟩ := Set.disjoint_union_left.1 e
  have a := (move T g).rk_poly p Prod.fst T'.countable (T'.on_K ·.2) d e.symm
  have b := h'.rk_poly p Prod.snd (T.move g).countable ((T.move g).on_K ·.1) e e'
  have c := ((move T g).symm.trans h).rk_poly p Prod.fst U'.countable (U'.on_K ·.2) e'.symm d'
  simp only [inf_comm _ ((T.move g).K _)] at b
  rw [← div_div, c, div_right_comm, b, div_right_comm, a, div_div]

theorem excess_kernel_inf_div_unit_eq_of_copy {U U' : Frame Ω G P} (h : T.IsCopy U) (h' : T'.IsCopy U') (d : Disjoint T.sites T'.sites) (d' : Disjoint U.sites U'.sites)
    {f g : (Divisor G P × Divisor G P → Ω.Sub Unit) → Ω.Sub Unit} (p : LatPoly f) (q : LatPoly g) :
    exc (f fun a => U.K a.1 ⊓ U'.K a.2) (g fun a => U.K a.1 ⊓ U'.K a.2) / (U.unit * U'.unit) =
      exc (f fun a => T.K a.1 ⊓ T'.K a.2) (g fun a => T.K a.1 ⊓ T'.K a.2) / (T.unit * T'.unit) := by
  rw [exc, exc, sub_div, sub_div, h.rk_poly₂ h' d d' q, h.rk_poly₂ h' d d' (p.sup q)]

theorem rk_boxes {U U' : Frame Ω G P} (h : T.IsCopy U) (h' : T'.IsCopy U') (d : Disjoint T.sites T'.sites) (d' : Disjoint U.sites U'.sites)
    (s : Finset (Divisor G P × Divisor G P)) : rk (U.K 0 ⊓ U'.K 0 ⊓ s.inf fun p => U.box U' p.1 p.2) / (U.unit * U'.unit) =
      rk (T.K 0 ⊓ T'.K 0 ⊓ s.inf fun p => T.box T' p.1 p.2) / (T.unit * T'.unit) :=
  h.rk_poly₂ h' d d' ((LatPoly.var (0, 0)).finsetInf s fun p => (LatPoly.var (p.1, 0)).sup (.var (0, p.2)))

section

variable {U U' : Frame Ω G P} (h : T.IsCopy U) (h' : T'.IsCopy U') (d : Disjoint T.sites T'.sites) (d' : Disjoint U.sites U'.sites)
  {f g : (Divisor G P × Divisor G P → Ω.Sub Unit) → Ω.Sub Unit}
include h h' d d'

theorem excess_sup_diagonal_div_unit_eq_of_copy (p : LatPoly f) (ψ ψ') : exc (f fun a => U.K a.1 ⊓ U'.K a.2) (U.D U' ψ ⊔ U.D U' ψ') / (U.unit * U'.unit) =
    exc (f fun a => T.K a.1 ⊓ T'.K a.2) (T.D T' ψ ⊔ T.D T' ψ') / (T.unit * T'.unit) := by
  refine eq_of_boxes (f := fun D => exc _ (D ⊔ _) / _) (g := fun D => exc _ (D ⊔ _) / _) (fun s => ?_) (by fun_prop) (by fun_prop) ψ
  refine eq_of_boxes (f := fun D => exc _ (_ ⊔ D) / _) (g := fun D => exc _ (_ ⊔ D) / _) (fun t => ?_) (by fun_prop) (by fun_prop) ψ'
  obtain ⟨_, a, e⟩ := latPoly_boxes (Ω := Ω) s; obtain ⟨_, b, e'⟩ := latPoly_boxes (Ω := Ω) t
  simpa only [e, e'] using h.excess_kernel_inf_div_unit_eq_of_copy h' d d' p (a.sup b)

theorem excess_inf_diagonal_div_unit_eq_of_copy (p : LatPoly f) (q : LatPoly g) (ψ) :
    exc ((f fun a => U.K a.1 ⊓ U'.K a.2) ⊓ U.D U' ψ) (g fun a => U.K a.1 ⊓ U'.K a.2) / (U.unit * U'.unit) =
      exc ((f fun a => T.K a.1 ⊓ T'.K a.2) ⊓ T.D T' ψ) (g fun a => T.K a.1 ⊓ T'.K a.2) / (T.unit * T'.unit) := by
  refine eq_of_boxes (f := fun D => exc (_ ⊓ D) _ / _) (g := fun D => exc (_ ⊓ D) _ / _) (fun s => ?_) (by fun_prop) (by fun_prop) ψ
  obtain ⟨_, a, e⟩ := latPoly_boxes (Ω := Ω) s
  simpa only [e] using h.excess_kernel_inf_div_unit_eq_of_copy h' d d' (p.inf a) q

theorem excess_box_div_unit (A B ψ ψ') :
    exc (U.box U' A B) (U.D U' ψ ⊔ U.D U' ψ') / (U.unit * U'.unit) = exc (T.box T' A B) (T.D T' ψ ⊔ T.D T' ψ') / (T.unit * T'.unit) := by
  simpa only [box] using h.excess_sup_diagonal_div_unit_eq_of_copy h' d d' ((LatPoly.var (A, 0)).sup (.var (0, B))) ψ ψ'

end

theorem compatible {C : Curve Ω G P} {U U' : Frame Ω G P} (h : T.IsCopy U) (h' : T'.IsCopy U') (m : T ∈ C.frames) (m' : T' ∈ C.frames)
    (d' : Disjoint U.sites U'.sites) : U.Compatible C.bound C.nhd U' := by
  wlog d : Disjoint T.sites T'.sites generalizing T'
  · obtain ⟨g, d⟩ := Site.exists_disjoint T'.countable T.countable
    exact this ((move T' g).symm.trans h') (C.move_mem m' g) d
  refine fun ψ => ⟨U.D U' ψ, fun E E' l l' => ?_⟩
  obtain ⟨D, r⟩ := C.compatible m m' d ψ
  rw [h.width] at l; rw [h'.width] at l'
  have u := mul_pos U.unit_pos U'.unit_pos
  have k {f : (Divisor G P × Divisor G P → Ω.Sub Unit) → _} (p : LatPoly f) {c} (l₀ : exc (f fun a => T.K a.1 ⊓ T'.K a.2) D ≤ T.unit * T'.unit * c) :
      exc (f fun a => U.K a.1 ⊓ U'.K a.2) (U.D U' ψ) ≤ U.unit * U'.unit * c := by
    have e := h.excess_sup_diagonal_div_unit_eq_of_copy h' d d' p ψ ψ
    rw [sup_idem, sup_idem] at e
    rw [← div_le_iff₀' u, e, div_le_iff₀' (mul_pos T.unit_pos T'.unit_pos)]
    have r := r 0 0 (by simpa using E.mass_nonneg.trans_lt l) (by simpa using E'.mass_nonneg.trans_lt l')
    rw [sub_zero, sub_zero] at r
    exact (excess_mono₃ (le_inf le_rfl (p.le fun _ => inf_le_inf (T.K_le _) (T'.K_le _))) ((inf_comm ..).le.trans ((T.le_D T').2 @r.le_box))).trans
      ((excess_inf_right_le ..).trans l₀)
  obtain ⟨-, r, r'⟩ := r E E' l l'
  refine ⟨fun {A B} i => ?_, ?_, fun {B A} => ?_⟩ <;> try simp only [sub_width, h.width, h'.width]
  · have e := h.excess_inf_diagonal_div_unit_eq_of_copy h' d d' (.var (E, E')) ((LatPoly.var (E + A, E')).sup (.var (E, E' + B))) ψ
    have z := (T.sub E).D_le_box (T'.sub E') i
    rw [Curve.D_sub m m' d, inf_comm] at z
    simp only [box, sub_K, add_zero] at z e ⊢
    rwa [excess_eq_zero₂.2 z, zero_div, div_eq_iff u.ne', zero_mul, excess_eq_zero₂] at e
  · exact k (.var (E + 0, E' + 0)) r
  · exact fun s w w' a c => k ((LatPoly.var (E + B, E' + 0)).sup (.var (E + 0, E' + B))) (r' s w w' a c)

theorem exists_down {S : Set Site} (c : Cancel S ⊥ N) (s : S.Countable) (l : T.K 0 ≤ N) (d : Disjoint c.new T.sites) :
    ∃ U, T.IsCopy U ∧ U.unit = T.unit / rk N ∧ ∀ E, U.K E = c.down (T.K E) := by
  have p : 0 < rk N := by simpa using c.pos
  refine ⟨⟨fun E => c.down (T.K E), T.width, T.unit / rk N, _, div_pos T.unit_pos p, (s.union c.countable).union T.countable,
    fun E => c.on_down (T.on_K E), fun E => ?_, fun E E' => by rw [T.K_sup, c.down_inf (by simp)]⟩, of_sends rfl fun _ _ _ E δ q => ?_, rfl, fun _ => rfl⟩
  · simp [c.rk_down_of_le (On.compl (T.on_K E) d) (by simp) (by simpa using (T.K_le E).trans l), T.rk_K, div_mul_eq_mul_div]
  obtain ⟨R, Δ, -, o, r, e⟩ := exists_sends_down rich_top c ⟨trivial, trivial⟩ s ((s.union c.countable).union T.countable)
  refine ⟨c.Q, R, fun n => by simpa [n] using c.scale, by rw [r]; field_simp,
    fun E => ⟨On.indep (T.on_K E) c.on_Q d.symm, On.indep_compl (c.on_down (T.on_K E)) o⟩, Δ, trivial, fun j => ?_⟩
  simp [e _ (On.inr (T.on_K _)), q]

theorem exists_near [Finite I] {i : P' →[G] P} {h : Injective i} {U : Frame Ω G P'} (c : (T.restrict i h).IsCopy U) (E : I → Divisor G P') (p : 0 < δ) :
    ∃ V, T.IsCopy V ∧ V.unit = U.unit ∧ ∀ j, dist (V.K ((E j).push i h)) (U.K (E j)) ≤ δ := by
  obtain z | z := le_or_gt T.width 0
  · exact ⟨{ T with unit := U.unit, unit_pos := U.unit_pos, rk_K := fun E => by simp [T.K_of_nonpos z, z.trans E.mass_nonneg] },
      of_sends rfl (absurd · z.not_gt), rfl, by simp [T.K_of_nonpos z, U.K_of_nonpos (c.width ▸ z), p.le]⟩
  have := T.unit_pos; have := U.unit_pos
  obtain ⟨A, Q, Q', Θ, a, d, q, q', θ, n, u, iso, near⟩ := c.exists_iso (δ := δ * T.unit / U.unit) z E (by positivity) Set.countable_empty
  simp only [restrict_K, restrict_sites, restrict_unit, Divisor.push_zero] at d θ u iso near
  let W := T.times Q n.1 a q (by sites)
  let V : Frame Ω G P := ⟨fun E => Θ.relImage (T.K E ⊓ Q), T.width, W.unit, T.sites ∪ U.sites ∪ A, W.unit_pos, (T.countable.union U.countable).union a,
    fun E => by sites [T.on_K E], fun E => by rw [iso.rk_relImage, inf_eq_left.2 (inf_le_inf_right Q (T.K_le E))]; simpa using! W.rk_K E,
    fun E E' => by rw [T.K_sup, inf_inf_distrib_right, iso.relImage_inf bot_le]⟩
  have v : T.IsCopy V := of_iso (Θ := Θ) (Q := Q) rfl (by sites) (by simpa only [V, iso.relImage_source]) fun _ => rfl
  have l (E) : V.K E ≤ Q' := iso.relImage_le.trans inf_le_right
  obtain ⟨k, new : Disjoint k.new (T.sites ∪ U.sites ∪ A)⟩ := exists_cancel n.2.bot_lt a (On _).bot q' V.countable
  obtain ⟨V', v', u', e⟩ := exists_down k a (l 0) new
  have r := rk_pos.2 n.2
  refine ⟨V', v.trans v', u'.trans (div_eq_of_eq_mul r.ne' u), fun j => ?_⟩
  rw [e, k.dist_down_off (On.compl (V.on_K _) new) (by sites [U.on_K (E j)])]
  simp only [Copying.pow_unit, sup_bot_eq, inf_eq_left.2 (l _), rk_bot, _root_.sub_zero, div_le_iff₀ r]
  exact (near j).trans_eq (by field_simp; linarith)

end Frame.IsCopy

namespace Curve

variable (C : Curve Ω G P)

theorem Ground.nearIso {C : Curve Ω G P} (F : C.Ground) (m : T ∈ F.frames) (m' : T' ∈ F.frames) (w : T'.width = T.width) {s : Set (Divisor G P)}
    (f : s.Finite) (p : 0 < δ) : NearIso F.const δ (T.K 0) (fun E : s => T.K E) (T'.K 0) fun E => T'.K E := by
  have := f.to_subtype
  have o {T} (m : T ∈ F.frames) (E) : old F.const (T.K E) :=
    have h (y) := (F.adjoin_le.1 (F.adjoin_le_overfield_const y)).2 T m
    (h F.base).K fun y _ => h y
  obtain ⟨g, d⟩ := Site.exists_disjoint T.countable T'.countable
  refine add_halves δ ▸ (T.nearIso_move F.rich m.2.K_zero (o m) g _ (half_pos p)).trans ?_ fun _ => Frame.K_le ..
  replace m := move_mem m g; replace d : Disjoint (T.move g).sites T'.sites := d.symm; change _ = (T.move g).width at w
  generalize T.move g = U at m d w
  refine Frame.nearIso_of_sends F.rich w ⟨m.2.K_zero, m'.2.K_zero⟩ (fun E => ⟨o m E, o m' E⟩) _ (half_pos p) fun z J _ E η p => ?_
  obtain ⟨Z, r, e, -⟩ := F.exists_div 0 z.le
  obtain ⟨α, c, a, b, near⟩ := exists_congruent C (e ▸ z) (Set.finite_range E) (div_pos p U.unit_pos)
  have q {V : Frame Ω G P} (w : V.width = U.width) : rk (V.K (c • Z)) = V.unit * α.mass := by simp [V.rk_K, w, b, e, a.le]
  have i (A B) := On.indep (U.on_K A) (T'.on_K B) d
  refine ⟨_, _, const_K m' (r.smul c), const_K m (r.smul c), rk_pos.1 (q w ▸ mul_pos T'.unit_pos a), by rw [q w, q rfl]; ring,
    fun _ => ⟨i .., (i ..).symm⟩, (Sends.of_congruent (M := U.K (c • Z)) (const_D m m' d α) (const_K m (r.smul c)) (fun _ => inf_le_right)
      fun j => near U m.1 T' m'.1 d e.symm (e ▸ w) _ ⟨j, rfl⟩).mono ?_⟩
  have := U.unit_pos
  rw [← Frame.D_symm, Frame.D_inf_K d.symm (by simp [b, e]), rk_bot, q w]; exact le_of_eq (by field_simp; ring)

theorem isCopy (m : T ∈ C.frames) (m' : T' ∈ C.frames) (w : T'.width = T.width) : T.IsCopy T' := ⟨w, fun _ E _ p =>
  (Points.nonempty G (P := P)).elim fun x =>
    ((C.ground x).nearIso ⟨m, fun _ => trivial⟩ ⟨m', fun _ => trivial⟩ w (Set.finite_range E) p).comp (Set.rangeFactorization E)⟩

theorem dist_K_le_of_orbit (w : ℝ) (x : P) (E : Divisor G P) (p : 0 < δ) : ∃ (s : Finset (Divisor G P)) (k : ℝ),
    (∀ A ∈ s, support A ⊆ MulAction.orbit G x) ∧ ∀ T ∈ C.frames, ∀ U ∈ C.frames, T.width = w → U.width = w →
      ∀ e, (∀ A ∈ s, dist (T.K A) (U.K A) ≤ e) → dist (T.K E) (U.K E) ≤ δ * (T.unit + U.unit) + k * e :=
  rigid (fun _ m _ m' _ u _ u' w w' => (C.isCopy m u w).rk_boxes (C.isCopy m' u' w')) x E p

@[simps] def full : Curve Ω G P := ⟨{T' | ∃ T ∈ C.frames, T.IsCopy T'}, C.bound, C.nhd, C.bound_nonneg, C.nhd_mem,
  fun w => (C.unbounded w).imp fun T h => ⟨⟨T, h.1, .refl T⟩, h.2⟩, fun ⟨_, m, h⟩ E => ⟨_, C.sub_mem m E, h.sub E⟩,
  fun ⟨_, m, h⟩ g => ⟨_, C.translate_mem m g, h.translate g⟩, fun ⟨_, m, h⟩ g => ⟨_, m, h.trans (.move _ g)⟩,
  fun ⟨_, m, h⟩ ⟨_, m', h'⟩ => h.compatible h' m m'⟩

def IsFull : Prop := ∀ T ∈ C.frames, ∀ T', T.IsCopy T' → T' ∈ C.frames

theorem isFull_full : C.full.IsFull := fun _ ⟨T, m, h⟩ _ h' => ⟨T, m, h.trans h'⟩

@[simps emb pt frame] def Ext.ofFull : C.Ext C.full := { Ext.refl C with mem := fun m => ⟨_, m, .refl _⟩ }

theorem exists_extend (i : P' →[G] P) (h : Injective i) (m : T ∈ C.frames) {U : Frame Ω G P'} (c : (T.restrict i h).IsCopy U) :
    ∃ T' ∈ C.full.frames, T'.restrict i h = U := by
  let l : Filter (Frame Ω G P) := Filter.comap (fun V => (V.restrict i h).K) (𝓝 U.K) ⊓ 𝓟 {V | T.IsCopy V ∧ V.unit = U.unit}
  have v : ∀ᶠ V in l, T.IsCopy V ∧ V.unit = U.unit := mem_inf_of_right (mem_principal_self _)
  have t (A : Divisor G P') : Tendsto (·.K (A.push i h)) l (𝓝 (U.K A)) := 
    (tendsto_pi_nhds.1 (tendsto_comap.mono_left (inf_le_left : l ≤ _)) A :)
  have : l.NeBot := by
    simp only [l, nhds_pi]
    refine (((hasBasis_pi_same_index (fun _ => Metric.nhds_basis_closedBall) fun s k f p => ?_).comap _).inf_principal _).neBot_iff.2 fun {s} p => ?_
    · obtain ⟨δ, p, q⟩ := (f.eventually_all.2 fun A m => eventually_le_nhds (p A m)).exists_gt
      exact ⟨δ, p, fun A m => Metric.closedBall_subset_closedBall (q A m)⟩
    have := p.1.to_subtype
    obtain ⟨V, a, b, d⟩ := c.exists_near (Subtype.val : s.1 → _) p.2
    exact ⟨V, fun A m => d ⟨A, m⟩, a, b⟩
  obtain ⟨x⟩ := Points.nonempty G (P := P')
  have := U.unit_pos
  have this (E) : ∃ X, Tendsto (·.K E) l (𝓝 X) := cauchy_map_iff_exists_tendsto.1 <| cauchy_map_iff'.2 <| Metric.uniformity_basis_dist_le.tendsto_right_iff.2 fun ε p => by
    obtain ⟨s, k, o, d⟩ := C.full.dist_K_le_of_orbit (δ := ε / 4 / U.unit) T.width (i x) E (by positivity)
    obtain ⟨e, q, small⟩ := exists_pos_mul_lt (half_pos p) k
    have : ∀ᶠ V in l ×ˢ l, ∀ A ∈ s, dist (V.1.K A) (V.2.K A) ≤ e := s.eventually_all.2 fun A m => by
      obtain ⟨B, rfl⟩ := Divisor.exists_push i h ((o A m).trans (Set.range_subset_iff.2 fun g => ⟨g • x, by simp⟩))
      exact (((t B).comp tendsto_fst).dist ((t B).comp tendsto_snd)).eventually_le_const (by simpa)
    filter_upwards [this, v.prod_mk v] with V n ⟨a, b⟩
    refine (d _ ⟨T, m, a.1⟩ _ ⟨T, m, b.1⟩ a.1.width b.1.width e n).trans ?_
    rw [a.2, b.2, mul_add, div_mul_cancel₀ _ U.unit_pos.ne']; linarith
  choose K k using this
  refine ⟨⟨K, U.width, U.unit, U.sites, U.unit_pos, U.countable, fun E => (on_iff U.countable).2 fun g f => ?_, fun E => ?_, fun E E' => ?_⟩,
    ⟨T, m, .of_near c.width fun s δ p => ?_⟩, Frame.ext (funext fun A => tendsto_nhds_unique (k _) (t A)) rfl rfl rfl⟩
  · have : Tendsto (·.move g) l l := tendsto_inf.2 ⟨tendsto_comap_iff.2 <| tendsto_pi_nhds.2 fun A =>
      ((perm g).continuous.tendsto' _ _ (On.fixed (U.on_K A) f)).comp (t A), tendsto_principal.2 (v.mono fun V a => ⟨a.1.trans (.move V g), a.2⟩)⟩
    exact tendsto_nhds_unique (((perm g).continuous.tendsto _).comp (k E)) ((k E).comp this)
  · exact tendsto_nhds_unique_of_eventuallyEq ((continuous_rk.tendsto _).comp (k E)) tendsto_const_nhds
      (v.mono fun V a => by simp [V.rk_K, a.2, a.1.width, c.width])
  · exact tendsto_nhds_unique ((k _).congr fun V => V.K_sup E E') ((k E).inf_nhds (k E'))
  · exact ((v.mono fun _ a => a.1).and (s.eventually_all.2 fun E _ => k E (Metric.closedBall_mem_nhds _ p))).exists

theorem Ground.exists_frame_unit {C : Curve Ω G P} (F : C.Ground) (f : C.IsFull) {w u : ℝ} (p : 0 < w) (q : 0 < u) (l : u * w ≤ 1) {R : Set Site}
    (c : R.Countable) : ∃ T ∈ F.frames, T.width = w ∧ T.unit = u ∧ Disjoint T.sites R := by
  obtain ⟨T, m, rfl, -⟩ := F.exists_frame w Set.countable_empty
  obtain ⟨k, i, d⟩ := F.rich.exists_cancel (old _).bot m.2.K_zero (by simpa [bot_lt_iff_ne_bot, Frame.K_eq_bot]) T.countable (On _).bot (T.on_K 0) T.countable
  obtain ⟨U, h, v, e⟩ := Frame.IsCopy.exists_down k T.countable le_rfl d
  obtain ⟨Q, a, o, r⟩ := F.rich.ample.exists_rk U.countable (mul_pos q p).le l
  obtain ⟨A, s, b, o⟩ := On.exists_countable o
  have h := h.trans (.times U Q (rk_pos.1 (r ▸ mul_pos q p)) b o (by sites))
  obtain ⟨g, d⟩ := Site.exists_disjoint (U.countable.union b) c
  refine ⟨_, move_mem ⟨f T m.1 _ h, fun ψ => F.const.inf (e _ ▸ i.down F.const.bot (m.2 ψ)) a⟩ g, h.width, ?_, d.symm⟩
  have := T.unit_pos
  simp only [Frame.move_unit, Frame.times_unit, v, r, T.rk_whole p.le]; field_simp

end Curve

variable {𝒰 : Ultrafilter I} {K : I → Lin} [∀ i, Tensor (K i)] [∀ i, Complete (K i)] [∀ i, IsRich (K i)] {T U : ∀ i, Frame (K i) G P}
  {T' U' : Frame (FieldUltraproduct 𝒰 K) G P'}

theorem Frame.IsCopy.isCopy_of_ultralimit (h : ∀ᶠ i in 𝒰, (T i).IsCopy (U i)) (c : (⋃ i, (T i).sites).Countable) (c' : (⋃ i, (U i).sites).Countable)
    (w : Tendsto (fun i => (T i).width) 𝒰 (𝓝 T'.width)) (w' : Tendsto (fun i => (U i).width) 𝒰 (𝓝 U'.width))
    (u : Tendsto (fun i => (T i).unit) 𝒰 (𝓝 T'.unit)) (u' : Tendsto (fun i => (U i).unit) 𝒰 (𝓝 U'.unit))
    (e : ∀ E', ∃ E : I → Divisor G P, T'.K E' = ulim 𝒰 (fun i => (T i).K (E i)) ∧ U'.K E' = ulim 𝒰 fun i => (U i).K (E i)) : T'.IsCopy U' := by
  refine of_sends (tendsto_nhds_unique_of_eventuallyEq w' w (h.mono fun _ h => h.width)) fun z J _ B δ p => ?_
  choose E e e' using e
  obtain ⟨S, s, t, t', _, _⟩ := Site.exists_large ((Site.eventually_subset c).and ((Site.eventually_subset c').and
    ((Site.eventually_subset T'.countable).and (Site.eventually_subset U'.countable))))
  have o (i E) : On S ((T i).K E) := On.mono (on_K ..) (Set.iUnion_subset_iff.1 t i)
  have o' (i E) : On S ((U i).K E) := On.mono (on_K ..) (Set.iUnion_subset_iff.1 t' i)
  obtain ⟨A, a, n, d⟩ := exists_infinite s
  have this (i) : ∃ (Q Q' : (K i).Sub Unit) (Δ : _), On A Q ∧ On A Q' ∧ On (S ∪ A) Δ ∧ ((T i).IsCopy (U i) ∧ 0 < (T i).width →
      (T i).unit * rk Q = (U i).unit * rk Q' ∧ 1 / 2 ≤ rk Q + rk Q' ∧ ∀ j, dist (relImage Δ ((T i).K (E (B j) i) ⊓ Q)) ((U i).K (E (B j) i) ⊓ Q') ≤ δ * rk Q) := by
    by_cases h : (T i).IsCopy (U i) ∧ 0 < (T i).width
    swap; exact ⟨⊤, ⊤, ⊤, by simp [h]⟩
    obtain ⟨A', Q, Q', Θ, -, _, _, _, -, q, u, -, near⟩ := h.1.exists_iso h.2 (fun j => E (B j) i) p s
    obtain ⟨R, R', r, r', u, l, Δ, -, near⟩ := Sends.large rich_top ⟨Θ, trivial, near⟩ s (fun _ => o ..) (fun _ => o' ..) ⟨trivial, by sites⟩ ⟨trivial, by sites⟩ q.1 u
    obtain ⟨_, b, x, y, z⟩ := Site.exists_large ((eventually_on R).and ((eventually_on R').and (eventually_on Δ)))
    obtain ⟨g, f, m⟩ := exists_into (Ω := K i) s b n d
    refine ⟨_, _, _, (m x).2 r.2, (m y).2 r'.2, (m z).1, fun _ => ⟨by simpa, by simpa only [Emb.rk_eq], fun j => ?_⟩⟩
    simpa only [Hom.map_relImage, Hom.map_inf, On.fixed (o ..) f, On.fixed (o' ..) f, Emb.rk_eq] using ((perm g).dist_eq ..).trans_le (near j)
  choose Q Q' Δ q q' θ k using this
  replace k := (h.and (w.eventually_const_lt z)).mono k
  have := HasLim.of_on a q; have := HasLim.of_on a q'; have := HasLim.of_on (s.union a) θ
  have r := tendsto_rk_ultralimit 𝒰 Q; have r' := tendsto_rk_ultralimit 𝒰 Q'
  have v := tendsto_nhds_unique_of_eventuallyEq (u.mul r) (u'.mul r') (k.mono fun _ k => k.1)
  refine ⟨ulim 𝒰 Q, ulim 𝒰 Q', fun z => ?_, v, fun _ => ⟨On.indep (on_K ..) (on_ultralimit (.of_forall q)) (by sites),
    On.indep (on_K ..) (on_ultralimit (.of_forall q')) (by sites)⟩, ulim 𝒰 Δ, trivial, fun j => ?_⟩
  · have := ge_of_tendsto (r.add r') (k.mono fun _ k => k.2.1)
    rw [z, rk_bot] at this v; nlinarith [U'.unit_pos]
  have := HasLim.of_on s fun i => o i (E (B j) i); have := HasLim.of_on s fun i => o' i (E (B j) i)
  obtain ⟨_, x⟩ := ultralimit_natural₂ 𝒰 Δ (fun i => (T i).K (E (B j) i) ⊓ Q i) relImage (by simp)
  simp only [e, e', ← ultralimit_inf, ← x]
  exact le_of_tendsto_of_tendsto (tendsto_dist_ultralimit ..) (r.const_mul δ) (k.mono fun _ k => k.2.2 j)

theorem Points.Ultra.Lim.isCopy {Λ : Points.Ultra G P P' 𝒰} (t : Λ.Lim T T') (u : Λ.Lim U U') (h : ∀ᶠ i in 𝒰, (T i).IsCopy (U i)) : T'.IsCopy U' :=
  .isCopy_of_ultralimit h (t.sites ▸ T'.countable) (u.sites ▸ U'.countable) t.width u.width t.unit u.unit fun E => by
    obtain ⟨n, ψ, y, -, rfl⟩ := E.exists_cells univ_mem
    obtain ⟨x, rfl⟩ := Λ.surjective.comp_left y
    exact ⟨_, t.K_sum ψ x, u.K_sum ψ x⟩

end Maass

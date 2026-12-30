import Gln.GaussianModel.SteinbergRankThree.Surface.Frames
import Gln.GaussianModel.MaassForms.Curve.IsomorphicFrames
noncomputable section
namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Maass.Copying Filter Topology Function

variable {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] {G : HaarGroup} {P P' I : Type} [MulAction G P] [MulAction G P'] {F : SubField Ω} {N Q : Ω.Sub Unit}
  {δ : ℝ} {S A R : Set Site} {T T' T'' : Frame Ω G P}

namespace Frame

structure IsCopy (T T' : Frame Ω G P) : Prop where
  width : T'.width = T.width
  near (n : ℕ) (x : Fin n → P) (ψ : Fin n → Profile G) {δ : ℝ} : 0 < δ →
    NearIso ⊤ δ T.space (fun i => T.K (x i) (ψ i)) T'.space fun i => T'.K (x i) (ψ i)

variable (G P) in
inductive Key
  | K (x : P) (ψ : Profile G)
  | space
  | zero

def term (T : Frame Ω G P) : Key G P → Ω.Sub Unit
  | .K x ψ => T.K x ψ
  | .space => T.space
  | .zero => ⊥

@[simp] theorem term_K (x ψ) : T.term (.K x ψ) = T.K x ψ := rfl
@[simp] theorem term_space : T.term .space = T.space := rfl
@[simp] theorem term_zero : T.term .zero = ⊥ := rfl
@[simp] theorem term_le (T : Frame Ω G P) (k) : T.term k ≤ T.space := by cases k <;> simp
theorem on_term (T : Frame Ω G P) (k) : On T.sites (T.term k) := by cases k <;> simp [T.on_K, T.on_space]
@[simp] theorem move_term (g k) : (T.move g).term k = perm g (T.term k) := by cases k <;> simp
@[simp] theorem map_term (j : SitedFieldEmbedding Ω Ω') (k) : (T.map j).term k = j (T.term k) := by cases k <;> simp

@[simps] def push (T : Frame Ω G P) (f : Ω.Sub Unit → Ω'.Sub Unit) {r : ℝ} (p : 0 < r) (c : S.Countable) (o : ∀ X, On T.sites X → On S (f X))
    (i : ∀ X Y, f (X ⊓ Y) = f X ⊓ f Y) (e : ∀ X ≤ T.space, On T.sites X → rk (f X) = rk X * r) : Frame Ω' G P where
  space := f T.space
  K x ψ := f (T.K x ψ)
  width := T.width
  unit := T.unit * r
  sites := S
  width_pos := T.width_pos
  unit_pos := mul_pos T.unit_pos p
  countable := c
  on_space := o _ T.on_space
  on_K _ _ := o _ (T.on_K ..)
  rk_space := by rw [e _ le_rfl T.on_space, T.rk_space]; ring
  K_zero x := by rw [T.K_zero]
  K_sup x ψ φ := by rw [T.K_sup, i]
  K_smul g x ψ := by rw [T.K_smul]
  exc_le x ψ φ l := by
    rw [excess_eq_rank_sub_rank_inf₂, ← i, ← T.K_sup, e _ (T.K_le ..) (T.on_K ..), e _ (T.K_le ..) (T.on_K ..), ← sub_mul, T.K_sup, ← excess_eq_rank_sub_rank_inf₂, mul_right_comm]
    exact mul_le_mul_of_nonneg_right (T.exc_le x l) p.le

@[simps! space K width unit sites] def times (T : Frame Ω G P) (Q : Ω.Sub Unit) (n : Q ≠ ⊥) (c : R.Countable) (o : On R Q) (d : Disjoint T.sites R) :
    Frame Ω G P :=
  T.push (· ⊓ Q) (Copying.rk_pos.2 n) (T.countable.union c) (fun _ x => (On _).inf (On.inl x) (On.inr o)) (fun _ _ => inf_inf_distrib_right ..)
    fun _ _ x => (On.indep x o d).rk_inf

private theorem whole_ne_bot : (⊤ : Ω.Sub Unit) ≠ ⊥ := Copying.rk_pos.1 (by simp)

theorem IsCopy.nearIso [Finite I] (h : T.IsCopy T') (E : I → Key G P) (p : 0 < δ) :
    NearIso ⊤ δ T.space (fun i => T.term (E i)) T'.space fun i => T'.term (E i) := by
  obtain ⟨n, f, e⟩ := ((Set.finite_range E).preimage (f := fun k : P × Profile G => Key.K k.1 k.2) (by intro; simp [Prod.ext_iff])).fin_embedding
  refine nearIso_iff.2 fun R c => ?_
  obtain ⟨Q, Q', Θ, q, q', w⟩ := nearIso_iff.1 (h.near n (fun i => (f i).1) (fun i => (f i).2) p) R c
  refine ⟨Q, Q', Θ, q, q', w.mem, w.ne, w.iso, fun i => ?_⟩
  cases k : E i with
  | K x ψ => obtain ⟨a, e⟩ := (Set.ext_iff.1 e (x, ψ)).2 ⟨i, k⟩; simpa only [e, term_K] using w.near a
  | space => simp [w.iso.relImage_source, p]
  | zero => simp [w.iso.relImage_kernel, p]

theorem IsCopy.exists_iso [Finite I] (h : T.IsCopy T') (E : I → Key G P) (p : 0 < δ) (c : R.Countable) :
    ∃ A Q Q' Θ, A.Countable ∧ Disjoint (T.sites ∪ T'.sites ∪ R) A ∧ On A Q ∧ On A Q' ∧ On (T.sites ∪ T'.sites ∪ A) Θ ∧ (Q ≠ ⊥ ∧ Q' ≠ ⊥) ∧
      T.unit * rk Q = T'.unit * rk Q' ∧ GraphIso Θ ⊥ (T.space ⊓ Q) ⊥ (T'.space ⊓ Q') ∧
        ∀ i, dist (Θ.relImage (T.term (E i) ⊓ Q)) (T'.term (E i) ⊓ Q') ≤ δ * rk Q := by
  have s := T.countable.union T'.countable
  obtain ⟨A, a, i, d⟩ := exists_infinite (s.union c)
  obtain ⟨Q, Q', Θ, q, q', θ, w⟩ := (h.nearIso E (div_pos p T.rk_pos)).exists_witness s ⟨On.inl T.on_space, fun _ => On.inl (T.on_term _)⟩
    ⟨On.inr T'.on_space, fun _ => On.inr (T'.on_term _)⟩ i (by sites)
  have e : rk (T.space ⊓ Q) = rk T.space * rk Q := Indep.rk_inf (by sites [T.on_space])
  refine ⟨A, Q, Q', Θ, a, d, q, q', θ, w.ne, mul_right_cancel₀ (pow_pos T.width_pos 2).ne' ?_, w.iso, fun i => (w.near i).trans_eq ?_⟩
  · rw [← w.rk_eq, Indep.rk_inf (by sites [T'.on_space]), T'.rk_space, T.rk_space, h.width] at e; linarith
  · rw [e, ← mul_assoc, div_mul_cancel₀ _ T.rk_pos.ne']

theorem IsCopy.translate (h : T.IsCopy T') (g) : (T.translate g).IsCopy (T'.translate g) := ⟨h.width, fun n x ψ _ => h.near n x (g • ψ ·)⟩

theorem IsCopy.map (h : T.IsCopy T') (j : SitedFieldEmbedding Ω Ω') : (T.map j).IsCopy (T'.map j) := ⟨h.width, fun n x ψ _ p => nearIso_iff.2 fun R c =>
  have ⟨_, _, _, q, q', w⟩ := nearIso_iff.1 (h.near n x ψ p) R c
  ⟨_, _, _, j.on q, j.on q', w.map j.toEmb fun _ => trivial⟩⟩

theorem IsCopy.relabel {G' : HaarGroup} {P' : Type} [MulAction G' P'] (h : T.IsCopy T') {U U' : Frame Ω G' P'} (w : U'.width = U.width)
    (s : U.space = T.space) (s' : U'.space = T'.space) (e : ∀ x ψ, ∃ y φ, U.K x ψ = T.K y φ ∧ U'.K x ψ = T'.K y φ) : U.IsCopy U' := by
  choose y φ e e' using e
  exact ⟨w, fun n x ψ _ p => by simpa only [e, e', s, s'] using h.near n (fun i => y (x i) (ψ i)) (fun i => φ (x i) (ψ i)) p⟩

variable [Complete Ω]

theorem nearIso_of_sends [Finite I] (r : F.Rich) (w : T'.width = T.width) (m : F T.space ∧ F T'.space) (o : ∀ k, old F (T.term k) ∧ old F (T'.term k))
    (E : I → Key G P) (p : 0 < δ) (h : ∀ (J : Type) [Finite J] (E : J → Key G P), ∀ δ > 0, ∃ Q Q' : Ω.Sub Unit, F Q ∧ F Q' ∧ Q ≠ ⊥ ∧
      T.unit * rk Q = T'.unit * rk Q' ∧ (∀ k, Indep (T.term k) Q ∧ Indep (T'.term k) Q') ∧
        Sends F (δ * rk Q) (fun j => T.term (E j) ⊓ Q) fun j => T'.term (E j) ⊓ Q') :
    NearIso F δ T.space (fun i => T.term (E i)) T'.space fun i => T'.term (E i) := by
  let A : I ⊕ Bool → Key G P := Sum.elim E (cond · .space .zero)
  have := T.rk_pos
  obtain ⟨Q, Q', q, q', n, u, i, s⟩ := h _ A (δ / 100 * rk T.space) (by positivity)
  have e : rk (T.space ⊓ Q) = rk T.space * rk Q := (i .space).1.rk_inf
  have e' : rk (T'.space ⊓ Q') = rk T.space * rk Q := (i .space).2.rk_inf.trans <| by
    rw [term_space, T.rk_space, T'.rk_space, w]; linear_combination -T.width ^ 2 * u
  have pos : 0 < rk T.space * rk Q := mul_pos this (Copying.rk_pos.2 n)
  exact ((NearIso.of_sends (δ := δ / 100) (X := fun j => T.term (A j)) (X' := fun j => T'.term (A j)) r (.inr false) (.inr true)
    (s.mono (by simp [A, e, mul_assoc])) ⟨m.1, m.2, q, q'⟩ (fun _ => ⟨T.term_le _, (i _).1, (o _).1⟩) (fun _ => ⟨T'.term_le _, (i _).2, (o _).2⟩)
    ⟨rfl, rfl⟩ (Copying.rk_pos.1 (pos.trans_eq e.symm)) (Copying.rk_pos.1 (pos.trans_eq e'.symm)) (by positivity)
    (by simp only [A, Sum.elim_inr, cond, term_space, e, e', sub_self, abs_zero]; positivity)).comp Sum.inl).mono (by linarith)

theorem nearIso_move [Finite I] (r : F.Rich) (m : F T.space) (o : ∀ k, old F (T.term k)) (g) (E : I → Key G P) (p : 0 < δ) :
    NearIso F δ T.space (fun i => T.term (E i)) (T.move g).space fun i => (T.move g).term (E i) :=
  nearIso_of_sends (T := T) (T' := T.move g) r rfl ⟨m, F.perm_mem g m⟩ (fun k => ⟨o k, by rw [move_term]; exact (old F).perm_mem g (o k)⟩) E p
    fun _ _ E _ p => ⟨⊤, ⊤, F.top, F.top, whole_ne_bot, rfl, by simp, by simpa using Sends.perm r (fun j => o (E j)) g p⟩

namespace IsCopy

theorem symm (h : T.IsCopy T') : T'.IsCopy T := ⟨h.width.symm, fun n x ψ _ p => (h.near n x ψ p).symm (fun _ => T.K_le ..) fun _ => T'.K_le ..⟩

theorem trans (h : T.IsCopy T') (h' : T'.IsCopy T'') : T.IsCopy T'' :=
  ⟨h'.width.trans h.width, fun n x ψ δ p => add_halves δ ▸ (h.near n x ψ (half_pos p)).trans (h'.near n x ψ (half_pos p)) fun _ => T'.K_le ..⟩

variable [IsRich Ω]

theorem of_sends (w : T'.width = T.width) (h : ∀ (J : Type) [Finite J] (E : J → Key G P), ∀ δ > 0, ∃ Q Q' : Ω.Sub Unit, Q ≠ ⊥ ∧
    T.unit * rk Q = T'.unit * rk Q' ∧ (∀ k, Indep (T.term k) Q ∧ Indep (T'.term k) Q') ∧
      Sends ⊤ (δ * rk Q) (fun j => T.term (E j) ⊓ Q) fun j => T'.term (E j) ⊓ Q') : T.IsCopy T' :=
  ⟨w, fun _ x ψ _ p => nearIso_of_sends rich_top w (by simp) (by simp) (fun i => .K (x i) (ψ i)) p (by simpa only [SubField.top_apply, true_and])⟩

theorem move (T : Frame Ω G P) (g) : T.IsCopy (T.move g) := ⟨rfl, fun _ x ψ _ => nearIso_move rich_top trivial (by simp) g fun i => .K (x i) (ψ i)⟩

theorem refl (T : Frame Ω G P) : T.IsCopy T := by simpa using move T 1

theorem of_iso {Θ} (w : T'.width = T.width) (o : On T.sitesᶜ Q) (h : GraphIso Θ ⊥ (T.space ⊓ Q) ⊥ T'.space)
    (e : ∀ x ψ, T'.K x ψ = Θ.relImage (T.K x ψ ⊓ Q)) : T.IsCopy T' := of_sends w fun _ _ E _ p => by
  have i (k) := On.indep_compl (T.on_term k) o
  have r := h.rk_sub
  rw [Indep.rk_inf (R := T.space) (i .space), T.rk_space, T'.rk_space, w] at r
  have u : T.unit * rk Q = T'.unit := mul_right_cancel₀ (pow_pos T.width_pos 2).ne' (by linarith)
  refine ⟨Q, ⊤, fun n => T'.unit_pos.ne (by simpa [n] using u), by simpa, by simpa, Θ, trivial, fun j => ?_⟩
  beta_reduce; cases E j <;> simp [e, p, h.relImage_source, h.relImage_kernel]

theorem times (T : Frame Ω G P) (Q n c o) (d : Disjoint T.sites R) : T.IsCopy (T.times Q n c o d) := of_sends rfl fun _ _ E _ p =>
  ⟨Q, ⊤, n, by simp, fun _ => ⟨On.indep (T.on_term _) o d, by simp⟩, .of_dist fun j => by cases E j <;> simp [p]⟩

theorem exists_image {Θ} (h : GraphIso Θ ⊥ T.space ⊥ N) (c : S.Countable) (o : On S Θ) :
    ∃ U, T.IsCopy U ∧ U.unit = T.unit ∧ U.sites = T.sites ∪ S ∧ U.space = N ∧ ∀ x ψ, U.K x ψ = Θ.relImage (T.K x ψ) :=
  ⟨T.push Θ.relImage one_pos (T.countable.union c) (fun _ x => (On _).relImage (On.inr o) (On.inl x)) (fun _ => h.relImage_inf bot_le)
    fun X l _ => by simp [h.rk_relImage, l], of_iso (Θ := Θ) (Q := ⊤) rfl (by simp) (by simpa [h.relImage_source]) (by simp), mul_one _, rfl,
    h.relImage_source, fun _ _ => rfl⟩

theorem of_near (w : T'.width = T.width) (h : ∀ s : Finset (Key G P), ∀ δ > 0, ∃ U, T.IsCopy U ∧ ∀ k ∈ s, dist (U.term k) (T'.term k) ≤ δ) :
    T.IsCopy T' := by
  classical
  have r := T'.rk_pos
  refine symm ⟨w.symm, fun n x ψ δ p => ?_⟩
  have pos : 0 < δ / 400 * rk T'.space := by positivity
  obtain ⟨U, c, d⟩ := h (insert .space (Finset.univ.image fun i => .K (x i) (ψ i))) _ pos
  simp only [Finset.forall_mem_insert, Finset.forall_mem_image, Finset.mem_univ, forall_const, dist_comm (U.term _)] at d
  exact ((NearIso.of_congruent (δ := δ / 400) (Q := ⊤) (Q' := ⊤) (D := ⊥) rich_top (by simp) (by simpa using T'.space_ne_bot)
    (by simpa using U.space_ne_bot) (by simp) (by simp) (by simp) (by simp) (by simp) (by positivity) (by simpa using pos.le) (by simpa using pos.le)
    (by simpa using d.1) fun i => by simpa using @d.2 i).trans (c.symm.near n x ψ (half_pos p)) fun _ => U.K_le ..).mono (by linarith)

theorem of_tendsto {α : Type*} {l : Filter α} [l.NeBot] {U : α → Frame Ω G P} (h : ∀ᶠ a in l, T.IsCopy (U a)) (w : T'.width = T.width)
    (s : Tendsto (fun a => (U a).space) l (𝓝 T'.space)) (t : ∀ x ψ, Tendsto (fun a => (U a).K x ψ) l (𝓝 (T'.K x ψ))) : T.IsCopy T' :=
  have t : ∀ k, Tendsto (fun a => (U a).term k) l (𝓝 (T'.term k)) | .K x ψ => t x ψ | .space => s | .zero => tendsto_const_nhds
  of_near w fun s _ p => have ⟨a, h⟩ := (h.and (s.eventually_all.2 fun k _ => t k (Metric.closedBall_mem_nhds _ p))).exists; ⟨U a, h⟩

theorem exists_down (c : Cancel S ⊥ N) (s : S.Countable) (l : T.space ≤ N) (d : Disjoint c.new T.sites) :
    ∃ U, T.IsCopy U ∧ U.unit = T.unit / rk N ∧ U.sites = S ∪ c.new ∪ T.sites ∧ ∀ k, U.term k = c.down (T.term k) := by
  have p : 0 < rk N := by simpa using c.pos
  let U := T.push c.down (inv_pos.2 p) ((s.union c.countable).union T.countable) (fun _ => c.on_down) (fun _ => c.down_inf (by simp))
    fun X m x => by simp [c.rk_down_of_le (On.compl x d) (by simp) (by simpa using m.trans l), div_eq_mul_inv]
  have u (k) : U.term k = c.down (T.term k) := by cases k <;> simp [U]
  refine ⟨U, of_sends rfl fun _ _ E δ q => ?_, rfl, rfl, u⟩
  obtain ⟨R, Δ, -, o, r, e⟩ := exists_sends_down rich_top c ⟨trivial, trivial⟩ s U.countable
  refine ⟨c.Q, R, fun n => by simpa [n] using c.scale, by rw [r, push_unit]; field_simp,
    fun k => ⟨On.indep (T.on_term k) c.on_Q d.symm, On.indep_compl (U.on_term k) o⟩, Δ, trivial, fun j => ?_⟩
  simp [e _ (On.inr (T.on_term _)), q, u]

theorem exists_rk_over (f : F.Rich) (m : F T.space) {r : ℝ} (p : 0 < r) (l : r ≤ 1) (c : R.Countable) :
    ∃ U, T.IsCopy U ∧ rk U.space = r ∧ Disjoint U.sites R ∧ ∀ F' ≥ F, ∀ k, F' (T.term k) → F' (U.term k) := by
  obtain ⟨k, i, d⟩ := f.exists_cancel (old _).bot m T.space_ne_bot.bot_lt T.countable (On _).bot T.on_space T.countable
  obtain ⟨U, h, -, -, e⟩ := exists_down k T.countable le_rfl d
  obtain ⟨Q, a, o, q⟩ := f.ample.exists_rk U.countable p.le l
  obtain ⟨A, s, b, o⟩ := On.exists_countable o
  obtain ⟨g, d⟩ := Site.exists_disjoint (U.countable.union b) c
  have t : U.space = ⊤ := (e .space).trans (by simpa using k.down_source (κ := Unit))
  refine ⟨_, (h.trans (times U Q (Copying.rk_pos.1 (q ▸ p)) b o (by sites))).trans (move _ g), by simp [t, q], d.symm, fun F' l n x => ?_⟩
  have : F' (U.term n ⊓ Q) := F'.inf (e n ▸ (i.mono (P' := F'.toClass) l).down F'.bot x) (l a)
  rw [move_term]; apply F'.perm_mem; cases n <;> simpa using this

theorem exists_rk (T : Frame Ω G P) {r : ℝ} (p : 0 < r) (l : r ≤ 1) (c : R.Countable) : ∃ U, T.IsCopy U ∧ rk U.space = r ∧ Disjoint U.sites R :=
  have ⟨U, a, b, d, _⟩ := exists_rk_over (T := T) rich_top trivial p l c; ⟨U, a, b, d⟩

theorem exists_unit (T : Frame Ω G P) {u : ℝ} (p : 0 < u) (l : u * T.width ^ 2 ≤ 1) (c : R.Countable) :
    ∃ U, T.IsCopy U ∧ U.unit = u ∧ Disjoint U.sites R :=
  have w := pow_pos T.width_pos 2
  have ⟨U, a, b, d⟩ := exists_rk T (mul_pos p w) l c
  ⟨U, a, mul_right_cancel₀ w.ne' (by rw [← b, U.rk_space, a.width]), d⟩

end IsCopy
end Frame
end SteinbergRankThree

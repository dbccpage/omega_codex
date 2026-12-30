import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.SubmoduleSemistability

noncomputable section

namespace FormsAsCovers.Labels
open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples Lin.Sub Filter Topology
open GaussianFoundations.Galois (SitedFieldEmbedding)
open GaussianFoundations.Nullstellensatz (SeparablyClosed)

section
variable {k N : Lin} [Tensor k] [Complete k] [Products k] [Sited N] {ι : Type} (M : Kron k ι) (j : SitedFieldEmbedding k N)

def Kron.Over (m : ℝ) (A B : N.Sub Unit) : Prop :=
  ∃ Z Z', On (M.sites ∪ M.spare)ᶜ Z ∧ On (M.sites ∪ M.spare)ᶜ Z' ∧ B ≤ Z' ∧ B ⊓ Z ≤ A ∧ exc Z' Z ≤ m

structure Kron.IsFirm (W : N.Sub Unit → Prop) (d : Op k) (t : N.Sub Unit → N.Sub Unit → ℝ) (n₀ : ℕ) (γ η α : ℝ) (m₀ : ℝ := 0) : Prop where
  inf {X Y} : W X → W Y → W (X ⊓ Y)
  sup {X Y} : W X → W Y → W (X ⊔ Y)
  value {Z} : On (M.sites ∪ M.spare)ᶜ Z → W Z
  rational {Y} : M.IsWild j (j Y) → W (j Y)
  moved {g : Laurent.Sym} {X} : (∀ s ∈ M.sites ∪ M.spare, g s = s) → W X → W (perm g X)
  bound {A B} : W A → W B → A ≤ B → |t A B| ≤ γ * (rk B - rk A)
  add {A B C} : W A → W B → W C → A ≤ B → B ≤ C → t A B + t B C ≤ t A C
  robust {n : ℕ} {X X' : ℕ → N.Sub Unit} {R : N.Sub (Fin n ⊕ Fin n)} {m : ℝ} : n ≤ n₀ → m₀ < m → Monotone X → Monotone X' → (∀ l, W (X l)) → (∀ l, W (X' l)) →
    M.Over m (X 0) (X n) → M.Over m (X' 0) (X' n) → ∑ l ∈ .range n, irregularity (d.map j.toHom) (X l) (X (l + 1)) ≤ η * m →
    ∑ l ∈ .range n, irregularity (d.map j.toHom) (X' l) (X' (l + 1)) ≤ η * m →
    Relates (fun i => (M.letter i).map j.toHom) (η * m) X X' R → t (X' 0) (X' n) ≤ t (X 0) (X n) + α * m

variable {M j} {W : N.Sub Unit → Prop} {R : Set Site} {b t : N.Sub Unit → N.Sub Unit → ℝ} {n n₀ : ℕ} {d : Op k} {γ η η' α : ℝ} {g : Laurent.Sym}

theorem on_moved {κ : Type} [Finite κ] {Z : N.Sub κ} (f : ∀ s ∈ R, g s = s) (o : On Rᶜ Z) : On Rᶜ (perm g Z) :=
  On.mono (On.image o g) (by rintro _ ⟨s, m, rfl⟩ n; exact m (g.injective (f _ n) ▸ n))

theorem Kron.Over.moved {m} {A B : N.Sub Unit} (f : ∀ s ∈ M.sites ∪ M.spare, g s = s) : M.Over m A B → M.Over m (perm g A) (perm g B)
  | ⟨Z, Z', a, b, c, d, e⟩ =>
    ⟨perm g Z, perm g Z', on_moved f a, on_moved f b, (perm g).mono c, by rw [← Hom.map_inf]; exact (perm g).mono d, by simpa using e⟩

theorem Kron.IsFirm.piece (h : M.IsFirm j W d t n₀ γ η α) (gp : 0 ≤ γ) {P Z Z'} (w : W P) (z : On (M.sites ∪ M.spare)ᶜ Z) (z' : On (M.sites ∪ M.spare)ᶜ Z') (l : Z ≤ Z') :
    |t (P ⊓ Z) (P ⊓ Z')| ≤ γ * (rk Z' - rk Z) := by
  grw [h.bound (h.inf w (h.value z)) (h.inf w (h.value z')) (inf_le_inf_left _ l), ← excess_of_ge₂ l, ← excess_of_ge₂ (inf_le_inf_left _ l), excess_inf_inf, excess_self₃, zero_add]

theorem Kron.IsFirm.isGain (h : M.IsFirm j W d t n₀ γ η α) (gp : 0 ≤ γ) {P} (w : W P) (sub : M.sites ∪ M.spare ⊆ R) (gain : IsGain R b) :
    IsGain R fun Z Z' => M.growth j (P ⊓ Z) - M.growth j (P ⊓ Z') - t (P ⊓ Z) (P ⊓ Z') + b Z Z' := by
  have o {Z : N.Sub Unit} (z : On Rᶜ Z) := On.mono z (Set.compl_subset_compl.2 sub)
  have v {Z} (z : On Rᶜ Z) := h.inf w (h.value (o z))
  obtain ⟨C, c⟩ := gain.bounded
  refine ⟨⟨4 + γ + C, fun {Z Z'} z z' l => ?_⟩, fun x y z l m => by
    linarith [h.add (v x) (v y) (v z) (inf_le_inf_left _ l) (inf_le_inf_left _ m), gain.le_add x y z l m]⟩
  have e a : 0 ≤ rk (img a (P ⊓ Z')) - rk (img a (P ⊓ Z)) ∧ rk (img a (P ⊓ Z')) - rk (img a (P ⊓ Z)) ≤ rk Z' - rk Z := by
    rw [← excess_of_ge₂ l, ← excess_of_ge₂ (img_mono (inf_le_inf_left _ l))]
    exact ⟨exc_nonneg .., by grw [Stable.exc_img_img_le, excess_inf_inf, excess_self₃, zero_add]⟩
  obtain ⟨p, p'⟩ := e (M.p.map j.toHom); obtain ⟨q, q'⟩ := e (M.q.map j.toHom)
  obtain ⟨r, r'⟩ := abs_le.1 (h.piece gp w (o z) (o z') l); obtain ⟨s, s'⟩ := abs_le.1 (c z z' l)
  rw [abs_le, Kron.growth, Kron.growth]; constructor <;> linarith [mul_nonneg M.l_mem.1 p, mul_le_mul_of_nonneg_right M.l_mem.2 p]

theorem Degeneration.Side.eventually_stable_bound [Finite ι] {Δ : Degeneration j R b} (acts : Acts j) (sub : M.sites ∪ M.spare ⊆ R) (s s' : Δ.Side M n)
    (h : M.IsFirm j W d t n₀ γ η α) (short : n ≤ n₀) (w : W s.P ∧ ∀ l, W (s.D l)) (w' : W s'.P ∧ ∀ l, W (s'.D l)) (m : d ∈ M.ring) (l : Lies (M.sites ∪ M.spare) d)
    (pos : 0 < rk s.Z) (ep : 0 ≤ η) (lt : η' < η * rk s.Z) {Θ} (rel : Relates (n := n) (fun x => up Δ.emb (M.letter x)) η' s.step s'.step Θ)
    (reg : ∑ l ∈ .range n, irregularity (up Δ.emb d) (s.step l) (s.step (l + 1)) ≤ η')
    (reg' : ∑ l ∈ .range n, irregularity (up Δ.emb d) (s'.step l) (s'.step (l + 1)) ≤ η') :
    ∀ᶠ i in Δ.𝒰, ∀ g : Laurent.Sym, (∀ s ∈ M.sites ∪ M.spare, g s = s) → t (perm g (s'.P ⊓ (Δ.Q i).bot)) (perm g (s'.P ⊓ (Δ.Q i).raise (s'.V i))) ≤
      t (perm g (s.P ⊓ (Δ.Q i).bot)) (perm g (s.P ⊓ (Δ.Q i).raise (s.V i))) + α * ((Δ.Q i).size * max (rk (s.V i)) (rk (s'.V i))) := by
  obtain ⟨c, lo, hi⟩ := exists_between lt
  have z := Δ.Λ.tendsto_rk s.V
  rw [s.lim, Emb.rk_eq] at z
  have late (s : Δ.Side M n) (reg : ∑ l ∈ .range n, irregularity (up Δ.emb d) (s.step l) (s.step (l + 1)) ≤ η') :=
    (tendsto_finsetSum (.range n) fun l _ => tendsto_irregularity Δ.Λ (Δ.graph_lim d) (s.term · l) (s.term · (l + 1))).eventually_le_const (u := c)
      (by simpa only [← s.e_step, irregularity_map] using reg.trans_lt lo)
  replace rel := rel.map Δ.e
  simp only [Side.e_step] at rel
  filter_upwards [z.eventually_const_lt pos, (z.const_mul η).eventually_const_le hi, late s reg, late s' reg',
    rel.eventually Δ.Λ (fun _ => Δ.graph_lim _) s.term_mono s'.term_mono lo] with i pos hi reg reg' ⟨_, rel⟩ g f
  have p := (Δ.Q i).size_pos
  have small : (Δ.Q i).size * c ≤ η * ((Δ.Q i).size * max (rk (s.V i)) (rk (s'.V i))) := by grw [hi, ← le_max_left, mul_left_comm]
  have o {Z : N.Sub Unit} (o : On Δ.sites Z) := On.compl o (Δ.disjoint.mono_left sub)
  have size (s : Δ.Side M n) {r} (l : rk (s.V i) ≤ r) : M.Over ((Δ.Q i).size * r) (s.P ⊓ (Δ.Q i).raise (s.term i 0)) (s.P ⊓ (Δ.Q i).raise (s.term i n)) := by
    have e : (Δ.Q i).bot ≤ (Δ.Q i).raise (s.V i) := by simpa using (Δ.Q i).le_raise (s.V i)
    suffices M.Over ((Δ.Q i).size * r) (s.P ⊓ (Δ.Q i).bot) (s.P ⊓ (Δ.Q i).raise (s.V i)) by simp only [s.pull_eq]; simpa [s.zero, s.last]
    exact ⟨_, _, o (Δ.on_bot i), s.value i, inf_le_right, inf_le_inf_right _ inf_le_left, by rw [excess_of_ge₂ e, Subquot.rk_raise]; simpa [p]⟩
  have good (s : Δ.Side M n) (w : W s.P ∧ ∀ l, W (s.D l)) l : W (perm g (s.P ⊓ (Δ.Q i).raise (s.term i l))) := h.moved f <| by
    rw [s.pull_eq]
    simpa [Subquot.raise_lax] using h.inf w.1 (h.inf (h.value (s.value i)) (h.sup (h.inf (w.2 l) (h.value (o (Δ.on_top i)))) (h.value (o (Δ.on_bot i)))))
  have fixed {a} (l : Lies (M.sites ∪ M.spare) a) : (Op.map j.toHom a).map (perm g).toHom = a.map j.toHom := (smul_map j g a).trans (by rw [l.fixed f])
  have irr (s : Δ.Side M n) x y := (fixed l ▸ irregularity_map (perm g) _ _ _ :).trans <|
    (Δ.induces acts sub l i).irregularity (s.wild.keeps m l) (s.term_le i x) (s.term_le i y)
  have mono (s : Δ.Side M n) : Monotone fun l => perm g (s.P ⊓ (Δ.Q i).raise (s.term i l)) := fun _ _ l =>
    (perm g).mono (inf_le_inf_left _ ((Δ.Q i).raise_le_iff.2 (s.term_mono i l)))
  have r := (Piece.relates rel (fun x => Δ.induces acts sub (M.letter_lies x) i) (fun x => s.wild.keeps (M.letter_mem x) (M.letter_lies x))
    (fun x => s'.wild.keeps (M.letter_mem x) (M.letter_lies x)) (s.term_le i) (s'.term_le i) small).map (perm g)
  simp only [fixed (M.letter_lies _)] at r
  have := h.robust short (by positivity) (mono s) (mono s') (good s w) (good s' w') ((size s (le_max_left ..)).moved f) ((size s' (le_max_right ..)).moved f)
    (by simp only [irr]; grw [← Finset.mul_sum, reg, small]) (by simp only [irr]; grw [← Finset.mul_sum, reg', small]) r
  simp only [Side.pull_eq] at this
  simpa [Side.zero, Side.last] using this

end

theorem exists_bad_piece (k₀ : Lin) [Ranked k₀] [RamanujanBound.IsHard k₀] (ι : Type) [Fintype ι] {C η : ℝ} (cp : 0 < C) (pos : 0 < η) :
    ∃ n₀, ∃ γ₀ > 0, ∀ γ ∈ Set.Ioc 0 γ₀, ∀ {k N : Lin} [Tensor k] [Complete k] [Products k] [Sited N] (_ : Emb k₀ k) (j : SitedFieldEmbedding k N),
      SeparablyClosed k → Acts j → j.range.Swaps ⊤ → ∀ (M : Kron k ι) {W d} {t b : N.Sub Unit → N.Sub Unit → ℝ} {α c : ℝ} {P U},
      d ∈ M.ring → Lies (M.sites ∪ M.spare) d → d * d = 0 → M.growth j ⊤ ≤ γ →
      (∀ Y, M.IsWild (.id k) Y → -γ ≤ M.growth j (j Y) ∧ irregularity d ⊥ Y ≤ C * (M.growth j (j Y) + γ)) → M.IsFirm j W d t n₀ γ η α →
      U.Countable → Disjoint (M.sites ∪ M.spare) U → W P → On (M.sites ∪ U) P → (∀ a ∈ off M.ring U, Keeps (a.map j.toHom) P) →
      letI R := M.sites ∪ M.spare ∪ U
      IsGain R b → (∀ Z Z', On Rᶜ Z → On Rᶜ Z' → Z ≤ Z' → b Z Z' ≤ 0) → 0 < c → M.growth j P + t ⊥ P + c < b ⊥ ⊤ →
      ∃ Y Z Z', M.IsWild j (j Y) ∧ M.growth j (j Y) ≤ γ ∧ M.IsPiece (j Y) Z Z' ∧ On Rᶜ Z ∧ On Rᶜ Z' ∧ rk Z < rk Z' ∧
        (M.growth j (j Y) + c - α) * (rk Z' - rk Z) + t (j Y ⊓ Z) (j Y ⊓ Z') < 0 ∧
        ∃ g : Laurent.Sym, (∀ s ∈ R, g s = s) ∧ -(3 * γ) * (rk Z' - rk Z) ≤ b (perm g Z) (perm g Z') := by
  obtain ⟨ε, ep, less⟩ := exists_pos_mul_lt pos (4 * C + 1)
  obtain ⟨γ₀, gp₀, H⟩ := exists_pure_steps k₀ ι ep
  obtain ⟨depth, H⟩ := H 0 le_rfl
  refine ⟨⌈ε / γ₀⌉₊, γ₀, gp₀, fun γ ⟨gp, gl⟩ k N _ _ _ _ e j closed acts swaps M W d t b α c P U md ld zd top pure firm cU dU wP oP keeps gain neg c0 bad => ?_⟩
  obtain ⟨c', lo, hi⟩ := exists_between (show c < -M.growth j P - t ⊥ P + b ⊥ ⊤ by linarith)
  have w : M.IsWild j P := ⟨U, cU, dU, oP, keeps⟩
  have sub : M.sites ∪ M.spare ⊆ M.sites ∪ M.spare ∪ U := Set.subset_union_left
  have cR := (M.countable.union M.spare_countable).union cU
  have oR := On.mono oP (Set.union_subset_union_left U (Set.subset_union_left (t := M.spare)))
  obtain ⟨Δ⟩ := (firm.isGain gp.le wP sub gain).nonempty_degeneration cR acts swaps
  have far := On.mono oR Δ.disjoint.subset_compl_right
  have bot i := On.compl (Δ.on_bot i) Δ.disjoint
  have above i (V : (Δ.Q i).lin.Sub Unit) : (Δ.Q i).bot ≤ (Δ.Q i).raise V := by simpa using (Δ.Q i).le_raise V
  have size g i (V : (Δ.Q i).lin.Sub Unit) : rk (perm g ((Δ.Q i).raise V)) - rk (perm g (Δ.Q i).bot) = (Δ.Q i).size * rk V := by simp [Subquot.rk_raise]
  have large {V Z} (o : ∀ i, On (M.sites ∪ M.spare ∪ U)ᶜ ((Δ.Q i).raise (V i))) (lim : Δ.Λ.lim V = Δ.e Z) (p : 0 < rk Z) :
      ∀ᶠ i in Δ.𝒰, ∃ g : Laurent.Sym, (∀ s ∈ M.sites ∪ M.spare ∪ U, g s = s) ∧
        letI x := t (perm g (P ⊓ (Δ.Q i).bot)) (perm g (P ⊓ (Δ.Q i).raise (V i)))
        letI y := b (perm g (Δ.Q i).bot) (perm g ((Δ.Q i).raise (V i)))
        x ≥ -(γ * ((Δ.Q i).size * rk (V i))) ∧ y ≤ 0 ∧ c' * ((Δ.Q i).size * rk (V i)) < M.growth j (P ⊓ (Δ.Q i).bot) - M.growth j (P ⊓ (Δ.Q i).raise (V i)) - x + y := by
    filter_upwards [Δ.large (c := c') o (ne_of_apply_ne rk (by rw [lim, Emb.rk_eq, rk_bot]; exact p.ne')) (by simpa [Kron.growth] using hi)] with i ⟨g, f, h⟩
    have e Z : P ⊓ perm g Z = perm g (P ⊓ Z) := by rw [Hom.map_inf, On.fixed oR f]
    have s := Set.compl_subset_compl.2 sub
    have l := (perm g).mono (above i (V i))
    exact ⟨g, f, by simpa only [e, size] using (abs_le.1 (firm.piece gp.le wP (On.mono (on_moved f (bot i)) s) (On.mono (on_moved f (o i)) s) l)).1,
      neg _ _ (on_moved f (bot i)) (on_moved f (o i)) l, by simpa only [e, Kron.growth_moved fun s m => f s (sub m)] using h⟩
  have tight : M.tilt Δ.emb (Δ.φ P) ≤ γ := by
    rw [← inf_top_eq (Δ.φ P)]
    refine le_of_tendsto (Δ.tendsto_growth (V := fun _ => ⊤) acts sub w far (by simp)) ?_
    filter_upwards [large (V := fun _ => ⊤) (Z := ⊤) (fun i => by simpa using On.compl (Δ.on_top i) Δ.disjoint) (by simp) (by simp)] with i ⟨g, f, x, y, h⟩
    rw [div_le_iff₀ (Δ.Q i).size_pos]
    simp only [show rk (⊤ : (Δ.Q i).lin.Sub Unit) = 1 by simp] at h x
    linarith [mul_pos (c0.trans lo) (Δ.Q i).size_pos]
  have d₁ := Set.disjoint_left.1 M.disjoint; have d₂ := Set.disjoint_right.1 dU; have d₃ := Set.disjoint_right.1 Δ.disjoint
  have same := M.tilt_eq_growth' j Δ.emb
  have wφ : M.IsWild Δ.emb (Δ.φ P) := ⟨U, cU, dU, Δ.φ_on oP, fun a m => (Δ.img_φ ..).trans (Δ.φ.mono (keeps a m))⟩
  have loose : 0 ≤ M.tilt Δ.emb (Δ.φ P) + γ := by
    have := irregularity_le (d := up Δ.emb d) (by rw [← map_mul, zd, map_zero]) (Δ.φ P) (Δ.φ P)
    rw [irregularity, excess_eq_zero₂.2 (show img (up Δ.emb d) _ ≤ _ from wφ.keeps md ld)] at this
    exact nonneg_of_mul_nonneg_right (by linarith [wφ.irregularity_le' md ld fun Y h => same Y ▸ (pure Y h).2]) cp
  have inv {Y} (h : ∀ a ∈ (M.pad cU).ring, Keeps a Y) : M.IsWild (.id k) Y :=
    have h a (m : a ∈ off M.ring U) := h a ⟨m.1, m.2.mono Set.subset_union_right⟩; .rational cU dU (Steps.on_of_keeps cU h) h
  obtain ⟨T, Y, n, D, D', Z, Z', cT, dT, -, oY, kY, equal, ch, ch', oZ, oZ', ⟨S, sY, sZ⟩, zp, zz, small, steps, steps', iso⟩ :=
    H e Δ.emb closed (M.enlarge cU Δ.countable (by clear * - d₁ d₂ d₃; grind (splits := 30))) (Δ.φ P) (fun Y h => ((neg_le_neg gl).trans (pure Y (inv h)).1).trans (same Y).ge)
      (show M.tilt Δ.emb ⊤ ≤ γ₀ by simpa using (same ⊤).trans_le (by simpa using top.trans gl))
      ⟨Δ.φ_on oP, fun m => (Δ.img_φ ..).trans (Δ.φ.mono (keeps _ ⟨m.1, Lies.mono m.2 (by clear * - d₂; grind (splits := 30))⟩))⟩ (tight.trans gl)
  replace equal : M.growth j (j Y) ≤ M.tilt Δ.emb (Δ.φ P) := (same Y).ge.trans (equal.trans (add_zero _).le)
  have d₄ : ∀ ⦃s⦄, s ∈ T → s ∉ (M.sites ∪ U) ∪ (M.spare ∪ Δ.sites) := Set.disjoint_right.1 dT
  have wild {N : Lin} [Sited N] (j : SitedFieldEmbedding k N) {X} (o : On (M.sites ∪ U ∪ T) X) (h : ∀ a ∈ off (M.pad cU).ring T, Keeps a X) : M.IsWild j (j X) :=
    .rational (cU.union cT) (by clear * - d₂ d₄; grind (splits := 30)) (Set.union_assoc .. ▸ o) fun a m =>
      h a ⟨⟨m.1, Lies.mono m.2 fun _ n => .inr fun m => n (.inl m)⟩, Lies.mono m.2 fun _ n m => n (.inr m)⟩
  have away {X : k.Sub Unit} (o : On (M.sites ∪ U ∪ T) X) : On Δ.sitesᶜ (j X) := j.on (On.mono o (by clear * - d₃ d₄; grind (splits := 30)))
  obtain ⟨V, oV, lim⟩ := Δ.lift cR Δ.disjoint (On.mono oZ (by clear * - d₄; grind (splits := 30)))
  obtain ⟨V', oV', lim'⟩ := Δ.lift (S := M.sites ∪ M.spare ∪ U ∪ T ∩ S) (cR.union (cT.mono Set.inter_subset_left))
    (Δ.disjoint.union_left (Set.disjoint_left.2 fun _ m n => d₄ m.1 (.inr (.inr n)))) (On.mono (On.inter oZ' sZ) (by clear * - d₄; grind (splits := 30)))
  have oR' i := On.mono (oV' i) (Set.compl_subset_compl.2 Set.subset_union_left)
  let s : Δ.Side M n := ⟨P, w, far, (j <| D ·), fun _ _ l => j.mono (ch.mono l), by simp [ch.zero], by simp [ch.last], fun l => wild j (ch.lies l) (ch.keeps l),
    fun l => away (ch.lies l), Z, V, fun i => On.mono (oV i) (Set.compl_subset_compl.2 sub), lim⟩
  let s' : Δ.Side M n := ⟨j Y, wild j oY kY, away oY, (j <| D' ·), fun _ _ l => j.mono (ch'.mono l), by simp [ch'.zero], by simp [ch'.last],
    fun l => wild j (ch'.lies l) (ch'.keeps l), fun l => away (ch'.lies l), Z', V', fun i => On.mono (oR' i) (Set.compl_subset_compl.2 sub), lim'⟩
  have e₁ : s.step = fun l => Δ.φ P ⊓ Z ⊓ Δ.emb (D l) := funext fun _ => congrArg _ (Δ.φ_emb _)
  have e₂ : s'.step = fun l => Δ.emb Y ⊓ Z' ⊓ Δ.emb (D' l) := funext fun _ => by simp only [Degeneration.Side.step, s', Δ.φ_emb]
  have outside : T ⊆ (M.sites ∪ M.spare)ᶜ := by clear * - d₄; grind
  have value {Z} (o : On T Z) : M.IsWild Δ.emb Z := .value (fun _ _ _ _ _ _ => rk_tens) (On.mono o outside)
  have w₁ l := (wφ.inf (value oZ)).inf (wild _ (ch.lies l) (ch.keeps l))
  have w₂ l := ((wild Δ.emb oY kY).inf (value oZ')).inf (wild _ (ch'.lies l) (ch'.keeps l))
  have bound : ε * rk Z ≤ (4 * C + 1) * ε * rk Z ∧ 4 * C * ε * rk Z ≤ (4 * C + 1) * ε * rk Z :=
    ⟨by linarith [show 0 ≤ C * ε * rk Z by positivity], by linarith [mul_pos ep zp]⟩
  obtain ⟨Θ, rel⟩ := (iso.mono bound.1).relates (fun x l => (w₁ l).keeps (M.letter_mem x) (M.letter_lies x)) fun x l => (w₂ l).keeps (M.letter_mem x) (M.letter_lies x)
  have reg {X Z} := Kron.sum_irregularity_le' (j := Δ.emb) (X := X) (Z := Z) md ld zd cp.le ep.le (fun Y h => by grw [same, ← gl]; exact (pure Y h).2) small
  have compare := s.eventually_stable_bound acts sub s' firm (Nat.lt_ceil.2 ((lt_div_iff₀ gp₀).2 (by linarith))).le ⟨wP, fun l => firm.rational (s.wild_step l)⟩
    ⟨firm.rational s'.wild, fun l => firm.rational (s'.wild_step l)⟩ md ld zp pos.le (mul_lt_mul_of_pos_right less zp) (Θ := Θ) (by rwa [e₁, e₂])
    (by rw [e₁]; exact (reg w₁ (On.mono oZ outside) (fun _ => inf_le_left.trans inf_le_right) steps).trans bound.2)
    (by rw [e₂]; exact (reg w₂ (On.mono oZ' outside) (fun _ => inf_le_left.trans inf_le_right) (zz ▸ steps')).trans (zz ▸ bound.2))
  have z := Δ.Λ.tendsto_rk V; have z' := Δ.Λ.tendsto_rk V'
  simp only [lim, lim', Emb.rk_eq, zz] at z z'
  have grows := Δ.tendsto_growth acts sub w far lim; have grows' := Δ.tendsto_growth acts sub w far lim'
  rw [Kron.tilt_inf_spectator _ Set.subset_union_left (Δ.φ_on oP) (On.mono ‹On T _› (by clear * - d₄; grind (splits := 30)))] at grows grows'
  obtain ⟨i, compare, ⟨g, f, -, y, h⟩, ⟨g', f', x', -, h'⟩, p, a, a'⟩ := (compare.and <| (large oV lim zp).and <| (large oR' lim' (zz ▸ zp)).and <|
    (z'.eventually_const_lt zp).and <| (((((z.max z').const_mul α).add (z'.const_mul (M.growth j (j Y) + c - α))).sub (z.const_mul c')).eventually_lt grows
      (by rw [max_self]; nlinarith)).and ((z'.const_mul (-(2 * γ))).eventually_lt grows' (by rw [zz]; nlinarith))).exists
  have q := (Δ.Q i).size_pos
  rw [lt_div_iff₀ q] at a a'
  have f₀ s m := f s (sub m)
  have e := Kron.growth_moved (j := j) f₀ (j Y)
  replace compare := compare g f₀
  dsimp only [s, s'] at compare
  refine ⟨perm g Y, perm g (Δ.Q i).bot, perm g ((Δ.Q i).raise (V' i)), ?_⟩
  simp only [j.map_perm, e, ← Hom.map_inf, size]
  refine ⟨(wild j oY kY).moved f₀, equal.trans tight, .moved f₀ ⟨above .., M.sites ∪ M.spare ∪ U ∪ T ∩ S, sub.trans Set.subset_union_left, j.on (On.mono (On.inter oY sY) fun _ m => m.1.imp (Or.imp_left .inl) (⟨·, m.2⟩)),
    On.mono (Δ.on_bot i) fun _ n m => m.elim (d₃ n) fun m => d₄ m.1 (.inr (.inr n)), oV' i⟩, on_moved f (bot i), on_moved f (oR' i),
    sub_pos.1 (size .. ▸ mul_pos q p), by linarith, g' * g⁻¹, fun s m => by rw [Equiv.Perm.mul_apply, g.inv_eq_iff_eq.2 (f s m).symm, f' s m], ?_⟩
  simp only [← perm_mul, inv_mul_cancel_right]
  linarith [mul_pos (c0.trans lo) (mul_pos q p)]

end FormsAsCovers.Labels

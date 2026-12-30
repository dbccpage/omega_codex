import Gln.GaussianModel.FormsAsCovers.QuantitativeTransport.Matching.Systems

noncomputable section
namespace FormsAsCovers.Rate.Match
open GaussianFoundations GaussianFoundations.Laurent GaussianFoundations.Laurent.Converse Lin.Sub
open Grand.Transport (join mem_join)
open scoped Pointwise

variable {F K c : Type} [OpField F] [OpField K] [Fintype c] {Z Z' : (lin K).Sub (c ⊕ Unit)} {ψ : c → K} {ε δ : ℝ}

def turn (ψ : c → K) (Z : (lin K).Sub (c ⊕ Unit)) := (dg (Sum.elim ψ 1)).preimage Z

theorem elim_mul {ι κ : Type} (a b : ι → K) (x y : κ → K) : Sum.elim a x * Sum.elim b y = Sum.elim (a * b) (x * y) := by ext (_ | _) <;> rfl

theorem rel_turn {y : c → K} {x : Unit → K} : (turn ψ Z).Rel y x ↔ Z.Rel (ψ * y) x := by
  rw [Lin.Sub.Rel, turn, Lin.Map.mem_preimage, operator_coe_apply_eq, elim_mul, one_mul]; rfl

theorem kernel_turn : (turn ψ Z).relPreimage ⊥ = (dg ψ).preimage (Z.relPreimage ⊥) := by
  ext; rw [mem_kernel, Lin.Map.mem_preimage, mem_kernel, rel_turn]; rfl

theorem slack_turn : (turn ψ Z).relImage ⊥ = Z.relImage ⊥ := by ext; rw [mem_slack, mem_slack, rel_turn, mul_zero]

theorem Describes.turn {g P} (h : Describes Z g P) (u : IsUnit ψ) : Describes (turn ψ Z) g ((dg (ψ ∘ Prod.snd)).preimage P) := by
  refine ⟨fun {y x} r => ?_, fun q m => (h.good _ (Lin.Map.mem_preimage.1 m)).imp fun _ k => ⟨rel_turn.2 k.1, rel_turn.2 k.2⟩⟩
  obtain ⟨q, m, e⟩ := h.total (rel_turn.1 r)
  obtain ⟨q, rfl⟩ := (Pi.isUnit_iff.2 fun v : Bool × c => Pi.isUnit_iff.1 u v.2).dvd (a := q)
  exact ⟨q, Lin.Map.mem_preimage.2 m, u.mul_left_cancel e⟩

theorem norm_le_snd {w : c ⊕ Unit → K} (m : w ∈ Z) : ‖w (.inr ())‖ ≤ rk (Z.map .snd) :=
  (rk_line (w ∘ .inr)).ge.trans (rk_mono (line_le.2 ⟨w, m, by simp; rfl⟩))

theorem excess_kernel (l : Z.relPreimage ⊥ ≤ Z'.relPreimage ⊥) (code : rk (Z'.map .fst) ≤ rk (Z.map .fst) + δ) (slack : rk (Z'.relImage ⊥) ≤ ε)
    (onto : 1 - ε ≤ rk (Z'.map .snd)) : exc (Z'.relPreimage ⊥) (Z.relPreimage ⊥) ≤ δ + 2 * ε := by
  linarith [excess_of_ge₂ l, rk_kernel Z, rk_kernel Z', rk_nonneg (Z.relImage ⊥), rk_le_one (Z.map .snd)]

theorem on_preimage {ι : Type} [Finite ι] {T} {u : ι → K} {X} (h : ∀ i, Lies T (u i)) (o : On T X) : On T ((dg u).preimage X) :=
  (On T).relPreimage (Grand.Transport.on_diag fun i => (toOp K).lies_iff.2 (h i)) o

structure Joins (x y : K) (J : ℕ) (N G : Set K) (Λ : Bool → K) (X : (lin K).Sub Bool) (η ζ : ℝ) : Prop where
  onto (b) : 1 - η ≤ rk (X.map (.pull fun _ : Unit => b))
  graph : rk (times ((fun (t : K × ℕ) b => t.1 * ((Λ b * x) ^ t.2 * y ^ (J - t.2))) '' N ×ˢ Set.Iic J) X) ≤ 1 + η
  keeps : ∀ g ∈ G, exc ((dg fun _ => g).image X) X ≤ ζ

namespace Stage
variable {A : Stage F K} {Λ : K} {U U' : Set (F × K)} {d d' : ℕ}

theorem In.rel_mul (h : A.In (.centralizer {Λ})) (sub : U' ⊆ ↑(A.terms (.centralizer {Λ}) ⊓ A.plain)) {s} (m : s ∈ U ×ˢ Set.Iic d) {y : _ → K} {x : _ → K}
    (r : (A.rel Λ U' d').Rel y x) : (A.rel Λ (U * U') (d + d')).Rel (A.val (s.1.1, s.2) * y) ((fun _ => A.op Λ d s) * x) := by
  rw [Lin.Sub.Rel, ← elim_mul]; exact h.times_rel sub (mem_times ⟨s, m, rfl⟩ r)

variable (A) in
structure Step (G : Set K) (R : ℕ) (ε δ : ℝ) where
  (B V N N' W : Set (F × K))
  (b d : ℕ)
  port : Fin R → ℤ
  T : Set Site
  countable : T.Countable
  finite : (B ∪ V ∪ N ∪ W).Countable
  plain : B ∪ V ∪ N ∪ W ∪ .range A.t ⊆ A.plain
  degree : d + (A.J + (b + A.J)) < A.z
  new : ∀ t ∈ V ∪ N', ∀ v, Lies T (A.p v t.1)
  old : B ∪ N ⊆ A.terms (lying K Tᶜ)
  lies : A.In (lying K Tᶜ)
  ends : ∀ g ∈ G, Lies Tᶜ g ∧ Commute g A.x ∧ Commute g A.y ∧ Commute g A.σ ∧ ∀ t ∈ B, Commute g t.2
  keeps : ∀ g ∈ G, B * .range A.t ⊆ A.terms (.centralizer {g})
  one : 1 ∈ Prod.fst '' V
  onto : ∃ t₂ ∈ V, ∃ t₁ ∈ N, ∃ t₀ ∈ B, 1 - ε ≤ ‖t₂.2 * A.y ^ d * (t₁.2 * A.y ^ A.J * (t₀.2 * A.y ^ b * A.σ))‖
  sub : N' ⊆ W
  common : ∃ c, {(1, c)} * N ⊆ W
  onto_W : ∃ t₁ ∈ W, ∃ t₀ ∈ B, 1 - ε ≤ ‖t₁.2 * A.y ^ A.J * (t₀.2 * A.y ^ b * A.σ)‖
  rank_slack_N_le : rk (A.slack (W * (B * .range A.t))) ≤ ε
  rank_slack_V_le : rk (A.slack (V * (N * (B * .range A.t)))) ≤ ε
  code_N : rk (A.code (Prod.fst '' (W * (B * .range A.t))) (A.J + (b + A.J))) ≤ rk (A.code (Prod.fst '' (N * (B * .range A.t))) (A.J + (b + A.J))) + δ
  code_V : rk (A.code (Prod.fst '' (V * (N * (B * .range A.t)))) (d + (A.J + (b + A.J)))) ≤ rk (A.code (Prod.fst '' (N * (B * .range A.t))) (A.J + (b + A.J))) + δ
  words : ∀ a, ∀ g ∈ G, exc (times ((· ∘ Prod.snd) '' A.vals (Prod.fst '' V) d) (A.words (port a) (Prod.fst '' B) b g)) (A.words (port a) (Prod.fst '' B) b g) ≤ δ

namespace Step
variable [Algebra ℚ K] {G : Set K} {R : ℕ} (s : A.Step G R ε δ)

structure In (C : Subring K) : Prop where
  stage : A.In C
  terms : s.B ∪ s.V ∪ s.N ∪ s.W ⊆ A.terms C
  ends : G ⊆ C

abbrev kernel (Λ : K) := (A.rel Λ (s.N * (s.B * .range A.t)) (A.J + (s.b + A.J))).relPreimage ⊥

abbrev big (Λ : K) := A.rel Λ (s.W * (s.B * .range A.t)) (A.J + (s.b + A.J))

abbrev small (Λ : K) := times (A.sys Λ s.B s.b) (line (A.base Λ))

variable {s}

omit [Algebra ℚ K] in
theorem In.subset {C} (h : s.In C) : letI M : Set _ := ↑(A.terms C ⊓ A.plain); s.B ⊆ M ∧ s.V ⊆ M ∧ s.N ⊆ M ∧ s.W ⊆ M ∧ .range A.t ⊆ M := by
  have := Set.subset_inter (Set.union_subset h.terms (Set.range_subset_iff.2 h.stage.t)) s.plain
  simpa only [Set.union_subset_iff, and_assoc] using! this

omit [Algebra ℚ K] in
theorem In.kernel_le (h : s.In (.centralizer {Λ})) : s.kernel Λ ≤ (s.big Λ).relPreimage ⊥ := fun y m => by
  obtain ⟨B, -, N, -, U⟩ := h.subset
  obtain ⟨c, sub⟩ := s.common
  have := h.stage.rel_mul (Submonoid.mul_subset N (Submonoid.mul_subset B U)) (U := {(1, c)}) (d := 0) (s := ((1, c), 0)) ⟨rfl, le_refl 0⟩ (mem_kernel.1 m)
  rw [val_one, one_mul, mul_zero, zero_add, ← mul_assoc] at this
  exact mem_kernel.2 (rel_mono (Set.mul_subset_mul_right sub) this)

theorem In.bounds (h : s.In (.centralizer {Λ})) (u : IsUnit Λ) : 1 - ε ≤ rk ((s.small Λ).map .snd) ∧ rk ((s.big Λ).relImage ⊥) ≤ ε ∧
    exc ((s.big Λ).relPreimage ⊥) (s.kernel Λ) ≤ δ + 2 * ε ∧ exc (times (A.vals (Prod.fst '' s.V) s.d) (s.kernel Λ)) (s.kernel Λ) ≤ δ + 2 * ε := by
  obtain ⟨B, V, N, W, U⟩ := h.subset
  have BU := Submonoid.mul_subset B U
  have NU := Submonoid.mul_subset N BU
  have le : s.small Λ ≤ _ := (times_mono le_rfl (line_le.2 base_mem)).trans (h.stage.times_rel U)
  have step {U : Set (F × K)} {d : ℕ} {t : F × K} {z : K} {Z Z' : (lin K).Sub _} (m : t ∈ U) (l : times (A.sys Λ U d) Z ≤ Z') (k : ∃ w ∈ Z, w (.inr ()) = z) :
      ∃ w ∈ Z', w (.inr ()) = t.2 * A.y ^ d * z := by
    obtain ⟨w, k, rfl⟩ := k
    exact ⟨_, l (mem_times ⟨(t, 0), ⟨m, Nat.zero_le _⟩, rfl⟩ k), by simp [vec, op]⟩
  have last {z} {Z : (lin K).Sub (A.Cell ⊕ Unit)} : (∃ w ∈ Z, w (.inr ()) = z) → ‖z‖ ≤ rk (Z.map .snd) := fun ⟨_, m, e⟩ => e ▸ norm_le_snd m
  have first : ∃ w ∈ line (A.base Λ), w (.inr ()) = A.σ := (u.pow A.J).exists_right_inv.elim fun z e =>
    ⟨_, Converse.mul_mem self_mem_line z, by simp [base_inr h.stage, mul_assoc, e]⟩
  obtain ⟨t₂, m₂, t₁, m₁, t₀, m₀, onto⟩ := s.onto
  obtain ⟨u₁, k₁, u₀, k₀, one⟩ := s.onto_W
  have slack : rk ((s.big Λ).relImage ⊥) ≤ ε := (rk_mono (h.stage.slack_rel (Submonoid.mul_subset W BU) (by have := s.degree; omega))).trans s.rank_slack_N_le
  have sub : times (A.vals (Prod.fst '' s.V) s.d) (s.kernel Λ) ≤ (A.rel Λ (s.V * (s.N * (s.B * .range A.t))) (s.d + (A.J + (s.b + A.J)))).relPreimage ⊥ := by
    refine times_le.2 ?_
    rintro _ ⟨⟨_, i⟩, ⟨⟨t, m, rfl⟩, l⟩, rfl⟩ y k
    exact mem_kernel.2 (by simpa only [mul_zero] using h.stage.rel_mul NU (s := (t, i)) ⟨m, l⟩ (mem_kernel.1 k))
  exact ⟨(one.trans (rank_mul_le_right ..)).trans (last (step k₀ le_rfl first)), slack,
    excess_kernel h.kernel_le (by simpa only [fst_rel] using s.code_N) slack (one.trans (last (step k₁ (h.stage.times_rel BU) (step k₀ le first)))),
    (excess_mono₃ sub le_rfl).trans (excess_kernel ((le_times (one_mem_vals s.one)).trans sub) (by simpa only [fst_rel] using s.code_V)
      ((rk_mono (h.stage.slack_rel (Submonoid.mul_subset V NU) s.degree)).trans s.rank_slack_V_le)
      (onto.trans (last (step m₂ (h.stage.times_rel NU) (step m₁ (h.stage.times_rel BU) (step m₀ le first))))))⟩

theorem joins {Λ : Bool → K} {ψ : Bool → A.Cell → K} (h : ∀ b, s.In (.centralizer {Λ b})) (u : ∀ b, IsUnit (Λ b)) (o : ∀ b, Lies s.Tᶜ (Λ b))
    (unit : ∀ b, IsUnit (ψ b)) (off : ∀ b v, Lies s.Tᶜ (ψ b v)) (one : 1 ∈ G)
    (words : ∀ g ∈ G, letI P b := (dg (ψ b ∘ Prod.snd)).preimage (A.words (Λ b) (Prod.fst '' s.B) s.b g); dist (P true) (P false) ≤ 5 * δ)
    (ker : letI P b := (dg (ψ b)).preimage (s.kernel (Λ b)); exc (P true) (P false) ≤ 5 * δ + 8 * ε) :
    ∃ X, On s.Tᶜ X ∧ Joins A.x A.y A.J (Prod.snd '' s.N') G Λ X (6 * δ + 13 * ε) (5 * δ) := by
  have BU b := Submonoid.mul_subset (h b).subset.1 (h b).subset.2.2.2.2
  have le b : s.small (Λ b) ≤ A.rel (Λ b) (s.B * .range A.t) (s.b + A.J) :=
    (times_mono le_rfl (line_le.2 base_mem)).trans ((h b).stage.times_rel (h b).subset.2.2.2.2)
  have des g (m : g ∈ G) b := ((h b).stage.describes (d := s.b) (s.ends g m).2.1 (s.ends g m).2.2.1 (s.ends g m).2.2.2.1
    (mem_centralizer_singleton_iff_commute.1 ((h b).ends m)).symm (s.ends g m).2.2.2.2).turn (unit b)
  have ε0 := (rk_nonneg _).trans s.rank_slack_N_le
  have δ0 := dist_nonneg.trans (words 1 one)
  refine ⟨join (fun b => turn (ψ b) (s.small (Λ b))) ⊔ (A.slack (s.B * .range A.t)).pow Bool, ?_, fun b => ?_, ?_, fun g m => ?_⟩
  · refine (On _).sup (Grand.Transport.join_mem fun b => on_preimage (Sum.forall.2 ⟨off b, fun _ => (lying K _).one_mem⟩) <|
      on_times (Set.forall_mem_image.2 fun t m => s.lies.vec (o b) (s.old (.inl m.1))) (on_line (s.lies.base (o b)))) <| (On _).pow <|
      (On _).relImage (on_times (Set.forall_mem_image.2 fun t m => ?_) (on_line fun _ => (lying K _).one_mem)) (by simp)
    have := mem_terms.1 (Submonoid.mul_subset (Set.subset_union_left.trans s.old) (Set.range_subset_iff.2 s.lies.t) m)
    exact Sum.forall.2 ⟨this.1, fun _ => this.2⟩
  · have a : _ ≤ 5 * δ := (exc_join_projection_le (des 1 one) b).trans ((excess_le_dist₂ ..).trans (by cases b; exacts [(dist_comm ..).trans_le (words 1 one), words 1 one]))
    have k : (s.small (Λ b)).map .snd ≤ (turn (ψ b) (s.small (Λ b))).map .snd := fun x m => by
      obtain ⟨y, r⟩ := mem_map_snd.1 m
      obtain ⟨y, rfl⟩ := (unit b).dvd (a := y)
      exact mem_map_snd.2 ⟨y, rel_turn.2 r⟩
    have := (((h b).bounds (u b)).1.trans (rk_mono k)).trans ((rk_le_rk_add_excess _ _).trans (add_le_add le_rfl a))
    refine le_trans ?_ (rk_mono (Lin.Sub.map_mono _ le_sup_left))
    linarith
  · refine (rk_mono (b := join (fun b => turn (ψ b) (s.big (Λ b))) ⊔ (A.slack (s.W * (s.B * .range A.t))).pow Bool) (times_le.2 ?_)).trans ?_
    · rintro _ ⟨⟨_, i⟩, ⟨⟨t, m, rfl⟩, l⟩, rfl⟩ _ k
      obtain ⟨x, k', z, n, rfl⟩ := Lin.Sub.mem_sup.1 k
      obtain ⟨y, r⟩ := mem_join.1 k'
      refine Lin.Sub.mem_sup.2 ⟨_, mem_join.2 ⟨A.val (t.1, i) * y, fun b => rel_turn.2 ?_⟩, _, Lin.Sub.mem_pow.2 fun b => ?_, (mul_add _ x z).symm⟩
      · rw [Commute.left_comm (a := ψ b) (b := A.val (t.1, i)) (funext fun v =>
          ((off b v).apart (s.new t (.inr m) v.1) disjoint_compl_left).commute.mul_right (Nat.commute_cast ..))]
        exact (h b).stage.rel_mul (BU b) (s := (t, i)) ⟨s.sub m, l⟩ (le b (rel_turn.1 (r b)))
      simpa only [Pi.mul_apply, mul_assoc] using mul_mem_slack (s.sub m)
        (slack_keeps (fun _ k => (h b).stage.commute (BU b k) i (A.J - i)) (Lin.Sub.mem_pow.1 n b))
    grw [rk_sup_le, Grand.Transport.rk_join_le, rk_pow, s.rank_slack_N_le, slack_turn, kernel_turn, kernel_turn, ((h _).bounds (u _)).2.1]
    have a := ((dg (ψ true)).excess_preimage_le₄ ..).trans ((h true).bounds (u _)).2.2.1
    have b := (excess_mono₃ le_rfl ((dg (ψ false)).preimage_mono (h false).kernel_le)).trans ker
    have := (excess_triangle₄ ..).trans (add_le_add a b)
    simp only [Nat.card_eq_fintype_card, Fintype.card_bool]; push_cast; linarith
  obtain ⟨-, x, y, -, B⟩ := s.ends g m
  exact (exc_image_diag_join_le (des g m) (fun b => slack_turn.trans_le <| (relImage_mono (le b) le_rfl).trans <|
    (h b).stage.slack_rel (BU b) (by have := s.degree; omega)) fun _ => slack_keeps (s.keeps g m)).trans ((excess_le_dist₂ ..).trans (words g m))

variable (s) in
theorem exists_joins [Finite G] {η} (h : Pigeons (A.vals (Prod.fst '' s.V) s.d) (Option G) R η) (small : η * (Fintype.card A.Cell * ‖A.γ‖) ≤ δ) (one : 1 ∈ G)
    (ne : ∀ a, s.port a ≠ 0) {S : Set Site} (cS : S.Countable) : ∃ (e : Bool → (Fin R → ℤ) →+* K) (I : Bool → Finset (Fin R)) (X : _), Disjoint (I true) (I false) ∧
      (∀ b f, (∀ a ∈ I b, f a = 0) → e b f = 0) ∧ (∀ b f, Lies (S ∪ s.T)ᶜ (e b f)) ∧ On s.Tᶜ X ∧
      Joins A.x A.y A.J (Prod.snd '' s.N') G (e · s.port) X (6 * δ + 13 * ε) (5 * δ) := by
  have := s.finite.to_subtype
  obtain ⟨Y, cY, oY⟩ := exists_lies (A.x, A.y, A.γ, A.coeff, (fun a v => A.p v (A.t a).1), (fun a => (A.t a).2),
    (fun (t : ↥(s.B ∪ s.V ∪ s.N ∪ s.W)) v => A.p v t.1.1), (fun t : ↥(s.B ∪ s.V ∪ s.N ∪ s.W) => t.1.2), fun g : G => g.1)
  simp only [lies_prod, lies_pi] at oY
  have all {D : Set K} (o : ∀ z ∈ D, Lies ((Y ∪ S) ∪ s.T)ᶜ z) : s.In (.centralizer D) := by
    have k {x : K} (l : Lies Y x) : x ∈ Subring.centralizer D := fun z m => ((o z m).apart l (Set.disjoint_left.2 fun _ a b => a (.inl (.inl b)))).commute
    obtain ⟨a, b, c, d, e, f, g, i, j⟩ := oY
    exact ⟨⟨k a, k b, k c, (k <| d ·), fun a => mem_terms.2 ⟨(k <| e a ·), k (f a)⟩⟩, fun t m => mem_terms.2 ⟨(k <| g ⟨t, m⟩ ·), k (i ⟨t, m⟩)⟩, fun g m => k (j ⟨g, m⟩)⟩
  have int {n : ℤ} (z : n ≠ 0) : IsUnit (n : K) := by simpa using (Ne.isUnit (a := (n : ℚ)) (by simpa)).map (algebraMap ℚ K)
  let P (Λ : K) (j : Option G) : (lin K).Sub (Bool × A.Cell) := j.elim ((s.kernel Λ).map (.pull Prod.snd)) fun g => A.words Λ (Prod.fst '' s.B) s.b g
  obtain ⟨oB, oN⟩ := Set.union_subset_iff.1 s.old
  obtain ⟨e, I, φ, dis, zero, off, unit, near⟩ := h A.γ (fun a => P (s.port a)) (Y ∪ S) s.T (cY.union cS) s.countable
    (by rintro _ ⟨⟨_, i⟩, ⟨⟨t, m, rfl⟩, -⟩, rfl⟩ v; exact (lying K s.T).mul_mem (s.new t (.inl m) _) (natCast_mem ..)) s.lies.γ
    (by
      rintro a (_ | g)
      · exact (On _).map ((On _).relPreimage (on_times (Set.forall_mem_image.2 fun t m => s.lies.vec (intCast_mem ..)
          (Submonoid.mul_subset oN (Submonoid.mul_subset oB (Set.range_subset_iff.2 s.lies.t)) m.1)) (on_line fun _ => s.lies.γ)) (by simp))
      refine on_times ?_ (on_line fun q => (lying K _).mul_mem (s.lies.base (intCast_mem ..) _) (by cases q.1; exacts [one_mem _, (s.ends _ g.2).1]))
      rintro _ ⟨_, ⟨⟨_, i⟩, ⟨⟨t, m, rfl⟩, -⟩, rfl⟩, rfl⟩ q
      exact s.lies.vec (d := 0) (s := (t, i)) (one_mem _) (oB m) (.inl q.2))
    (by
      rintro a (_ | g); swap; exact words_le
      rintro _ ⟨y, m, rfl⟩
      rw [Mat.pull_app]
      exact mem_pow_line.2 fun q => mem_pow_line.1 (code_le (fst_rel.le (mem_map_fst.2 ⟨_, mem_kernel.1 m⟩))) q.2)
  have mem (X : (lin K).Sub A.Cell) (q : Bool × A.Cell → K) : q ∈ X.map (.pull Prod.snd) ↔ (fun v => q (true, v)) ∈ X ∧ ∀ v, q v = q (true, v.2) :=
    ⟨by rintro ⟨y, m, rfl⟩; rw [Mat.pull_app]; exact ⟨m, fun _ => rfl⟩, fun k => ⟨_, k.1, (Mat.pull_app ..).trans (funext k.2).symm⟩⟩
  have mix j b : Mixes (e b) (fun a => P (s.port a) j) (P (e b s.port) j) := by
    have k := all (Set.forall_mem_range.2 (off b))
    obtain ⟨B, -, N, -, U⟩ := k.subset
    obtain _ | g := j
    · have m := mixes_times (e := e b) (U := (s.N * (s.B * .range A.t)) ×ˢ Set.Iic (A.J + (s.b + A.J))) (x := fun _ => A.γ) (y := fun _ _ => A.γ) fun t m v =>
        (mixed _).mul_mem (k.stage.mixed_vec (d := A.J + (s.b + A.J)) s.port (Submonoid.mul_subset N (Submonoid.mul_subset B U) m.1).1 v) (mixed_const k.stage.γ)
      intro q
      simp only [P, Option.elim_none, mem, forall_and, mem_kernel]
      refine and_congr ((m _).trans (forall_congr' fun a => iff_of_eq (congrArg _ (by ext (_ | _) <;> simp)))) ⟨fun h a v => by rw [← h], fun h v => ?_⟩
      rw [← sum_events (e := e b) q]; simp only [Finset.sum_apply]; exact Finset.sum_congr rfl fun a _ => h a v
    simp only [P, Option.elim_some, Stage.words, Set.image_image]
    refine mixes_times ?_
    rintro ⟨_, i⟩ ⟨⟨t, m, rfl⟩, -⟩ q
    exact (mixed _).mul_mem (k.stage.mixed_vec (d := 0) (s := (t, i)) s.port (B m).1 (.inl q.2)) ((mixed _).mul_mem (k.stage.mixed_base s.port _)
      (mixed_const (z := cond q.1 g.1 1) (by cases q.1; exacts [one_mem _, k.ends g.2])))
  have triv {ι : Type} [Finite ι] (X : (lin K).Sub ι) : (dg 1).preimage X = X := by ext; simp
  obtain ⟨X, o, k⟩ := s.joins (Λ := (e · s.port)) (ψ := (cond · 1 φ)) (fun b => all (by simpa using off b _))
    (fun b => by
      obtain ⟨f, k⟩ : s.port ∣ (∏ a, s.port a : ℤ) := pi_dvd_iff.2 fun a => Finset.dvd_prod_of_mem _ (Finset.mem_univ a)
      refine (((Commute.all _ f).map (e b)).isUnit_mul_iff.1 ?_).1
      rw [← map_mul, ← k, map_intCast]; exact int (Finset.prod_ne_zero_iff.2 fun a _ => ne a))
    (fun b => (off b _).mono (Set.compl_subset_compl.2 Set.subset_union_right)) (Bool.forall_bool.2 ⟨Pi.isUnit_iff.2 (unit · |>.1), isUnit_one⟩)
    (Bool.forall_bool.2 ⟨(unit · |>.2), fun _ => (lying K _).one_mem⟩) one
    (fun g m => (congrArg (dist · _) (triv _)).trans_le ((near (some ⟨g, m⟩) δ _ (mix _) (s.words · g m)).trans (by linarith))) (by
      have := near none (δ + 2 * ε) _ (mix _) fun a => by
        simp only [P, Option.elim_none]
        rw [← map_times]
        exact (excess_map_le₃ ..).trans ((all (D := {(s.port a : K)}) (by rintro _ rfl; exact intCast_mem (lying K _) _)).bounds (int (ne a))).2.2.2
      refine le_trans (excess_mono₃ ?_ ?_) (((excess_comap_le₄ (.pull Prod.snd) ..).trans ((excess_le_dist₂ ..).trans this)).trans (by linarith))
      · exact (triv _).trans_le fun y m => mem_comap.2 ⟨y, m, rfl⟩
      exact fun y m => Lin.Map.mem_preimage.2 (by simpa using! ((mem ..).1 (Lin.Map.mem_preimage.1 (mem_comap.1 m))).1))
  exact ⟨e, I, X, dis, zero, fun b f => (off b f).mono (Set.compl_subset_compl.2 (Set.union_subset_union_left _ Set.subset_union_right)), o, k⟩

end Step
end Stage
end FormsAsCovers.Rate.Match

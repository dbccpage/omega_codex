import Gln.GaussianModel.RankTwo.Algebraicity.DeFinetti.ConstantPieces
import Gln.GaussianModel.MaassForms.RemoteFields.DeFinetti.FlatPoints

noncomputable section
namespace RankTwoForms.Algebraicity₂.DeFinettiTheory
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz GaussianFoundations.Nullstellensatz.DeFinettiTheory Maass Equiv Filter Topology GaussianFoundations.Flag Set Lin.Sub
open Remote.DeFinettiTheory (steps rk_tens_piece)

variable {K L N : Lin} [Tensor K] [Tensor L] [Sited N] {ι κ : Type} [Finite ι] [Finite κ] {P : Shape} {e : SitedFieldEmbedding K L} {Θ : L.Sub (Unit ⊕ Unit)} {M : Model P L}

theorem isClosed_turn (Θ S) : IsClosed {X : N.Sub Unit | On S (turn Θ X)} := (On.closed S Unit).preimage (f := turn Θ) (by unfold turn; fun_prop)

variable (e Θ M) in
def Over : Prop := typeOver M.i (steps (M.Y (some 1))) ∈ lowTypes e (P.sites {0}) ∧ ∀ t, On (P.sites {0})ᶜ (turn (M.i Θ) (M.Y (some 1) t))

theorem isClosed_over : IsClosed {M : Model P L | Over e Θ M} := by
  refine .and (isClosed_closure.preimage (((TermValueList.continuous_restrict (.id L) fun _ t => (some 1, t)).comp Model.inducing.continuous.fst).congr
    fun M : Model P L => restrict_typeOver M.i M.family ..)) ?_
  rw [ofPred_forall]; refine isClosed_iInter fun t => ?_
  have x : IsExpr univ fun M : Model P L => turn (M.i Θ) (M.Y (some 1) t) :=
    .map _ (.inf (.inter fun _ => .comap _ (.const Θ)) (.comap _ (.inter fun _ => .comap _ (.var t trivial))))
  obtain ⟨S, s, o⟩ := x.exists_on
  have q M := Iff.trans (a := On (P.sites {0})ᶜ _) ⟨On.inter (o M), (On.mono · inter_subset_right)⟩ (on_iff (s.mono inter_subset_left))
  simp only [q, ofPred_forall]
  refine isClosed_iInter fun g => isClosed_iInter fun _ => ?_
  convert isClosed_le x.continuous ((x.copy g).inf x).continuous using 3
  exact ⟨fun h => by rw [h, inf_idem], fun h => (eq_of_le_of_rk_le inf_le_left (by rwa [Emb.rk_eq])).symm.trans (eq_of_le_of_rk_le inf_le_right h)⟩

theorem Chart.low (U : Chart e M.i) (h : ∀ t, U.has (M.Y (some 1) t)) : typeOver M.i (steps (M.Y (some 1))) ∈ lowTypes e (P.sites {0}) :=
  U.mem (fun _ t => Class.pow _ (h t)) fun _ t => Class.pow _ (M.on_Y t)

variable [Complete K] [Complete L]

theorem Over.chart (h : Over e Θ M) : ∃ U : Chart e M.i, U.has.Closed ∧ ∀ t, U.has (M.Y (some 1) t) :=
  (exists_chart h.1 (P.countable_sites _)).imp fun U k => ⟨k.1, fun t => by
    simpa only [steps, pow_reindex, pow_unit] using U.has.reindex (e := finOneEquiv) (k.2 1 t)⟩

theorem Over.norm (h : Over e Θ M) : Over e Θ M.norm :=
  let ⟨U, c, m⟩ := h.chart; ⟨Chart.low (M := M.norm) U ((M.near _).isIn (c _) m), (M.near _).isIn (isClosed_turn _ _) h.2⟩

variable [IsRich K] [IsRich L]

theorem exists_cut (pk : IsPacking Θ) (old : Over e Θ M) (h : M.IsModule) {X : M.N.Sub κ} (x : M.thin.submodules h.mean X) (hb : X ≠ ⊥) (ht : X ≠ ⊤) : ∃ c : M.Cut,
    (∀ {ι : Type} [Finite ι] {A : M.N.Sub ι}, Indep A X → rk (A.tens X) = rk (c.ψ true A) * rk X) ∧
    ∀ U : Chart e M.i, (∀ t, U.has (M.Y (some 1) t)) → U.has X → ∀ b, Over e Θ (c.Q b) := by
  obtain ⟨R, r, ox⟩ := exists_on X
  obtain ⟨T, t, x⟩ := x
  obtain ⟨V, v, oΘ⟩ := exists_on Θ
  obtain ⟨g, off⟩ := Site.exists_disjoint (r.union t) ((P.countable_sites univ).union v)
  obtain ⟨off, d⟩ := disjoint_union_left.1 off
  have away A : Disjoint (g '' R) (P.sites A) := off.symm.mono (image_mono subset_union_left) (P.sites_mono (subset_univ A))
  obtain ⟨o, l⟩ := x g fun s m k => disjoint_left.1 off (P.sites_mono (subset_univ _) k) ⟨s, .inr m, rfl⟩
  replace ox := On.image ox g
  let S (b : Bool) : Subquot M.N κ := bif b then ⟨⊥, perm g X, bot_lt_iff_ne_bot.2 fun e => hb ((perm g).eq_iff.1 (by simpa))⟩
    else ⟨perm g X, ⊤, lt_top_iff_ne_top.2 fun e => ht ((perm g).eq_iff.1 (by simpa))⟩
  choose p part using fun b =>
    exists_piece e M.flat (r.image g) (S b) (by cases b; exacts [ox, Class.bot _]) (by cases b; exacts [Class.top _, ox])
  have pos : (0 : ℝ) < Nat.card κ := (rk_bot.symm.trans_lt (rk_strictMono hb.bot_lt)).trans_le (rk_le_card X)
  refine ⟨⟨fun b => ⟨(p b).N, (p b).i, (p b).flat, fun o => (M.y o).map (p b).χ, fun o t => (p b).χ (M.Y o t),
    fun o _ _ l => ⟨(p b).χ.mono (M.near o l).1, (p b).χ.mono (M.near o l).2⟩, fun o t => (p b).on (On.inr (M.on o t)), fun o => (M.modelLawSupportedInIcc o).map _,
    fun r => by simpa using Flag.map_mono (p b).χ (M.rel r), fun Y y => ?_⟩, fun b => (S b).size / Nat.card κ, fun b => (p b).ψ,
    fun b => div_pos (S b).size_pos pos, fun C => ?_, fun b => (p b).ψ_perm, fun b => (p b).const,
    fun b o t => ((p b).off (On.compl (M.on_y o t) (away _))).symm, fun b o t => ((p b).off (On.compl (M.on o t) (away _))).symm⟩,
    fun {ι _ A} i => ?_, fun U y x b => ?_⟩
  · refine ((p b).meanOn_le (P.countable_sites _) (away _) (fun t => On.inr (M.on_one t)) (fun Z z _ _ => ?_) y).trans (one_mul _).le
    rw [one_mul]; exact sub_le_sub (M.thin.le z) (by cases b; exacts [l, by simp [S]])
  · obtain ⟨k, o⟩ := exists_on_compl (r.image g) C
    have e b := (p b).rk_ψ o; simp only [Piece.ψ_perm, Emb.rk_eq] at e
    simp only [Fintype.sum_bool, div_mul_eq_mul_div, e, ← add_div]; simp [S, pos.ne']
  · exact rk_tens_piece (p true) rfl rfl (r.image g) i
  replace x := U.has_perm g x
  obtain ⟨⟨V, v⟩, k⟩ := part b U (by cases b; exacts [x, Class.bot _]) (by cases b; exacts [Class.top _, x])
  exact ⟨V.low fun t => v _ (y t), fun t => k (y t) pk (On.compl oΘ (d.symm.mono_left (image_mono subset_union_left))) (old.2 t)⟩

omit [Complete K] [Complete L] [IsRich K] [IsRich L] in
theorem exists_stable {Z : Set (Model P L)} (face : IsFace Model.cut Z) (m : M ∈ Z) (h : Over e Θ M) {f : Model P L → ℝ} (r : Rising f) :
    ∃ M' ∈ Z, Over e Θ M' ∧ f M ≤ f M' ∧ ∀ c : M'.Cut, (∀ b, Over e Θ (c.Q b)) →
      ∀ {ι : Type} [Finite ι] {x : ∀ M : Model P L, M.N.Sub ι}, IsExpr univ x → rk (c.ψ true (x M')) = rk (x M') := by
  let C (M : Model P L) := {c : M.Cut // ∀ b, Over e Θ (c.Q b)}
  replace face : IsFace (fun M M₁ M₂ s => ∃ c : C M, c.1.Q true = M₁ ∧ c.1.Q false = M₂ ∧ c.1.w true = s) (Z ∩ {M | Over e Θ M}) :=
    ⟨face.closed.inter isClosed_over, by rintro _ _ _ _ ⟨c, rfl, rfl, rfl⟩ m; exact (face.mem ⟨c.1, rfl, rfl, rfl⟩ m.1).imp (⟨·, c.2 _⟩) (⟨·, c.2 _⟩)⟩
  obtain ⟨Z, l, ⟨M₀, m₀, le⟩, face, min⟩ := face.exists_minimal (f := f)
    (by rintro _ _ _ _ ⟨⟨c, _⟩, -, -, rfl⟩; exact ⟨c.pos _, by linarith [c.pos false, c.w_false]⟩)
    ⟨r.1, by rintro _ _ _ _ ⟨⟨c, _⟩, rfl, rfl, rfl⟩; simpa [c.w_false] using r.le c⟩ ⟨m, h⟩
  have mem {M} (m : M ∈ Z) (c : C M) b : c.1.Q b ∈ Z := by have := face.mem ⟨c, rfl, rfl, rfl⟩ m; cases b <;> tauto
  have key {ι : Type} [Finite ι] {e : ∀ M : Model P L, M.N.Sub ι} (x : IsExpr univ e) (s : ℝ)
      (k : ∀ M ∈ Z, ∀ (c : C M) b, s * rk (c.1.ψ b (e M)) ≤ s * rk (e (c.1.Q b))) {M} (m : M ∈ Z) (c : C M) b :
      s * rk (e (c.1.Q b)) ≤ s * rk (c.1.ψ b (e M)) := by
    have q b : s * rk (e (c.1.Q b)) = s * rk (e M) := min (fun M => s * rk (e M)) ⟨continuous_const.mul x.continuous, by
      rintro M _ _ _ ⟨m, c, rfl, rfl, rfl⟩
      rw [← c.1.rk_eq, Fintype.sum_bool, ← c.1.w_false]; nlinarith [k M m c true, k M m c false, c.1.pos true, c.1.pos false]⟩ _ (mem m c b) _ m
    refine (mul_left_cancel₀ (c.1.pos b).ne'
      ((Finset.sum_eq_sum_iff_of_le fun b _ => mul_le_mul_of_nonneg_left (k M m c b) (c.1.pos b).le).1 ?_ b (Finset.mem_univ b))).ge
    simp only [q, mul_left_comm _ s, ← Finset.mul_sum, c.1.rk_eq, ← Finset.sum_mul, c.1.sum, one_mul]
  have comm {ι : Type} [Finite ι] {e : ∀ M : Model P L, M.N.Sub ι} (x : IsExpr univ e) : ∀ M ∈ Z, ∀ (c : C M) b, c.1.ψ b (e M) = e (c.1.Q b) := by
    have up {ι : Type} [Finite ι] {e : ∀ M : Model P L, M.N.Sub ι} (x : IsExpr univ e) (k : ∀ M ∈ Z, ∀ (c : C M) b, c.1.ψ b (e M) ≤ e (c.1.Q b)) M m c b :=
      eq_of_le_of_rk_le (k M m c b) (by simpa using key x 1 (fun M m c b => by simpa using rk_mono (k M m c b)) m c b)
    induction x with
    | const X => exact fun _ _ c b => c.1.const b X
    | var t _ => exact fun _ _ c b => c.1.Y b _ t
    | inf x x' a a' => exact up (x.inf x') fun M m c b => ((c.1.ψ b).inf_le _ _).trans (inf_le_inf (a M m c b).le (a' M m c b).le)
    | comap f x a => exact up (x.comap f) fun M m c b => ((c.1.ψ b).comap_le _ f).trans (Lin.Sub.comap_mono f (a M m c b).le)
    | copy g _ a => exact fun M m c b => by simp [c.1.map_perm, a M m]
    | map f x a =>
      have k M m c b := (Lin.Sub.map_mono f (a M m c b).ge).trans (Lax.map_le _ _ f)
      exact fun M m c b => (eq_of_le_of_rk_le (k M m c b) (by simpa using key (x.map f) (-1) (fun M m c b => by simpa using rk_mono (k M m c b)) m c b)).symm
  refine ⟨M₀, (l m₀).1, (l m₀).2, le, fun c o ι _ e x => ?_⟩
  rw [comm x _ m₀ ⟨c, o⟩, min (fun M => rk (e M)) ⟨x.continuous, ?_⟩ _ (mem m₀ ⟨c, o⟩ true) _ m₀]
  rintro M _ _ _ ⟨m, c, rfl, rfl, rfl⟩
  simp [← c.1.rk_eq (e M), comm x M m, c.1.w_false]

end RankTwoForms.Algebraicity₂.DeFinettiTheory

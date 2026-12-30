import Gln.GaussianModel.Foundations.Lines.Isomorphisms.Ultrapower
import Gln.GaussianModel.Foundations.Lines.Isomorphisms.TripodGrading

noncomputable section
namespace GaussianFoundations.Lines.Isom
open Space.Sub Galois Filter Topology ENNReal
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {E F : Space Ω} {α : Type} {A A' : Flags Ω} {δ : ℝ}

theorem _root_.GaussianFoundations.Lines.Space.HasRank.map {q : ℝ} (h : E.HasRank q) {Ω' : Lin} [Tensor Ω'] [Complete Ω'] (j : SitedFieldEmbedding Ω Ω') : (E.map j).HasRank q :=
  ⟨h.1.map j, by rw [← Space.Sub.map_top j, rank_map, h.2]⟩

theorem exists_spectator {U : F.Sub} (h : U.IsSpace) (n : U ≠ ⊥) (E : Space Ω) : ∃ S : Space Ω, S.IsSpectator ∧ (⊤ : S.Sub).rank = U.rank ∧
    ∀ {α : Type} [Finite α] {X : α → E.Sub}, (∀ a, (X a).IsSpace) →
      Covers 0 (fun a => (X a).tens U) (fun a => (X a).tens (⊤ : S.Sub)) ∧ Covers 0 (fun a => (X a).tens (⊤ : S.Sub)) fun a => (X a).tens U := by
  obtain ⟨S, e, _, p⟩ : ∃ (S : Space Ω) (e : S.I → F.I), Finite S.I ∧ Presents S e F.bot U.1 := by
    obtain ⟨s, fit⟩ := (eventually_fits h).exists
    have e (X : Ind Ω F.I) : (X.pull (Subtype.val : s → _)).push Subtype.val = .of Subtype.val (⊤ : Ω.Sub s) ⊓ X := by
      rw [← top_inf_eq (X.pull _), Ind.push_inf_pull, ← Ind.of_top Function.surjective_id, Ind.push_of]; rfl
    refine ⟨⟨s, F.bot.pull Subtype.val, U.1.pull Subtype.val, Ind.pull_mono _ U.2.1⟩, Subtype.val, inferInstance, Subtype.val_injective, ?_, ?_⟩
    · rw [e, e, inf_assoc, inf_eq_right.2 U.2.1]
    · rwa [e, ← sup_inf_assoc_of_le _ U.2.1, inf_eq_right]
  have r : (⊤ : S.Sub).rank = U.rank := (p.excess ⊤ ⊥).symm.trans (by rw [val_top, p.sup, val_bot, ← p.inf, sup_eq_left.2 inf_le_right]; rfl)
  refine ⟨S, ⟨‹_›, fun e => n (rank_eq_zero.1 (r ▸ rank_eq_zero.2 (ext e.symm)))⟩, r, fun {α _ X} x => ?_⟩
  have low : E.bot.tens U.1 ⊔ E.top.tens F.bot ≤ (E.tens F).bot := sup_le_sup_right (Ind.tens_mono le_rfl U.2.2) _
  have v (X : E.Sub) : (X.tens (⊤ : S.Sub)).1.push (Prod.map id e) ⊔ (E.tens F).bot = (X.tens U).1 := by
    have := (Presents.refl E).push_tens p X ⊤
    rw [val_top, p.sup, Ind.push_id, sup_eq_right.2 X.2.1] at this
    rw [show (X.tens U).1 = (E.tens F).bot ⊔ X.1.tens U.1 from val_tens .., sup_comm, ← sup_eq_left.2 low, sup_assoc, this, ← sup_assoc]
  refine ⟨covers_mod (E := E.tens S) (F := E.tens F) (Prod.map id e) id (E.tens F).bot ⊤ (by simp) ?_ (by simp) (fun a => ?_) fun a => (x a).tens h,
    covers_mod (E := E.tens F) (F := E.tens S) id (Prod.map id e) (E.tens F).bot ⊤ (Ind.push_le_iff.1 (((Presents.refl E).bot_le p).trans low))
      (by simp) (by simp) (fun a => (Ind.push_id _).trans_le (v _).ge) fun a => (x a).tens (isSpace_of_finite _)⟩
  · rw [val_top, ← Ind.pull_push ((Presents.refl E).tens p).injective (E.tens S).bot, ← Ind.push_le_iff, Ind.push_inf_pull]
    simp only [Space.tens, Ind.push_sup, Ind.push_tens, Ind.push_id, ← p.inf]
    exact le_trans (by gcongr <;> simp) ((tens_inf_sup E.top E.bot (S.top.push e) F.bot).trans (by simp [E.le]))
  · rw [Ind.push_id, ← v]; exact le_sup_of_le_left le_sup_left

theorem covers_multiple [Finite α] (h : A.IsTripod) (h' : A'.IsTripod) {X : α → A.space.Sub} {Y : α → A'.space.Sub} (x : ∀ a, (X a).IsSpace)
    (y : ∀ a, (Y a).IsSpace) (p : 0 < δ) (c : Covers 0 (fun a => (A.deg δ).tens (Y a)) fun a => (X a).tens (A'.deg δ)) (k : ℕ) :
    Covers 0 (fun a => (A.deg ((k + 1) * δ)).tens (Y a)) fun a => (X a).tens (A'.deg ((k + 1) * δ)) := by
  induction k with
  | zero => simpa
  | succ k ih =>
    rw [Nat.cast_succ, add_one_mul (_ + 1)]
    have q : 0 ≤ (k + 1) * δ := by positivity
    generalize (k + 1) * δ = s at *
    have l : s ≤ s + δ := by linarith
    have a := isCompl_piece h q l; have b := isCompl_piece h' q l
    have a₀ := isCompl_piece h le_rfl p.le; have b₀ := isCompl_piece h' le_rfl p.le
    simp only [add_sub_cancel_left] at a b
    simp only [piece, h.flag_x.top le_rfl, h'.flag_x.top le_rfl, inf_top_eq, sub_zero] at a₀ b₀
    simp only [← deg_sup h q l, ← deg_sup h' q l, Space.Sub.sup_tens, Space.Sub.tens_sup]
    refine ih.sup (T := (A.deg s).tens ⊤) (T' := (A.x s).tens ⊤) (.trans (ε := 0) (η := 0) ?_ (c.trans (η := 0) ?_))
      (by simp [disjoint_iff, Space.Sub.tens_inf_tens, (disjoint_deg h q).eq_bot]) (fun _ => tens_mono le_rfl le_top)
      (fun _ => tens_mono inf_le_right le_top) fun i => (x i).tens ((h'.isSpace _).mono inf_le_left)
    · refine covers_proj (T := (A.deg δ).tens ⊤) (K := (A.m δ).tens ⊤) (by simp [disjoint_iff, Space.Sub.tens_inf_tens, a₀.inf_eq_bot])
        (fun _ => tens_mono le_rfl le_top) (fun i => ?_) fun i => ((h.isSpace _).mono inf_le_left).tens (y i)
      grw [← le_top (a := Y i), ← Space.Sub.sup_tens, a.sup_eq_top]; exact tens_mono le_top le_rfl
    · refine covers_proj (T := tens ⊤ (piece A' s (s + δ))) (K := tens ⊤ (A'.m δ)) (by simp [disjoint_iff, Space.Sub.tens_inf_tens, b.inf_eq_bot])
        (fun _ => tens_mono le_top le_rfl) (fun i => ?_) fun i => (x i).tens (h'.isSpace _)
      grw [← le_top (a := X i), ← Space.Sub.tens_sup, b₀.sup_eq_top]; exact tens_mono le_rfl le_top

theorem sup_eq_of_le {Γ X Y : E.Sub} (d : Disjoint Γ X) (l : X ≤ Γ ⊔ Y) (r : X.rank = Y.rank) (f : X.rank ≠ ∞) :
    Γ ⊔ X = Γ ⊔ Y ∧ Γ ⊓ Y = ⊥ := by
  have k : Γ ⊔ X ≤ Γ ⊔ Y := sup_le le_sup_left l
  have a := isExcess.add k le_sup_left
  have b := isExcess.split Y (bot_le (a := Γ))
  have c Z : (Γ ⊔ Z).excess Γ = Z.excess Γ := by rw [sup_comm, isExcess.sup_left]
  rw [c, c, ← isExcess.inf_right X, d.symm.eq_bot] at a
  simp only [a, ← rank_eq, ← r] at b
  rw [add_right_comm, eq_comm, ← zero_add X.rank, ← add_assoc, add_zero, ENNReal.add_left_inj f, add_eq_zero, isExcess.eq_zero, rank_eq_zero] at b
  exact ⟨k.antisymm b.1, inf_comm Y Γ ▸ b.2⟩

def Shifts (A A' : Flags Ω) (L : ℝ → (A.space.tens A'.space).Sub) : Prop :=
  ∀ δ > 0, ∀ s t, (piece A s t).tens (A'.deg δ) ≤ (A.deg δ).tens (piece A' (s - δ) (t + δ)) ⊔ L δ

variable (rich : (⊤ : SubField Ω).Rich) (h : A.IsTripod) (h' : A'.IsTripod) {L : ℝ → (A.space.tens A'.space).Sub}
  (d : ∀ δ > 0, Disjoint (tens ⊤ (A'.deg δ)) (L δ))
include rich h h' d

theorem exists_covers : ∃ S S' : Space Ω, (S.IsSpectator ∧ S'.IsSpectator) ∧ (⊤ : S.Sub).rank = .ofReal A'.unit ∧ (⊤ : S'.Sub).rank = .ofReal A.unit ∧
    ∀ {α : Type} [Finite α] {X : α → A.space.Sub} {Y : α → A'.space.Sub}, (∀ a, (X a).IsSpace) → (∀ a, (Y a).IsSpace) →
      (∀ a, ∀ᶠ δ in 𝓝 0, 0 < δ → (X a).tens (A'.deg δ) ≤ (A.deg δ).tens (Y a) ⊔ L δ) →
        ∀ ε > 0, Covers ε (fun a => (Y a).tens (⊤ : S'.Sub)) fun a => (X a).tens (⊤ : S.Sub) := by
  obtain ⟨S, s, r, c⟩ := exists_spectator (h'.isSpace 1) (by simp [← rank_eq_zero, rank_deg h', h'.unit_pos]) A.space
  obtain ⟨S', s', r', c'⟩ := exists_spectator (h.isSpace 1) (by simp [← rank_eq_zero, rank_deg h, h.unit_pos]) A'.space
  refine ⟨S, S', ⟨s, s'⟩, by simp [r, rank_deg h'], by simp [r', rank_deg h], fun {α _ X Y} x y l ε p => ?_⟩
  obtain ⟨n, l⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (eventually_all.2 l)).exists
  have q : (0 : ℝ) < 1 / (n + 1) := by positivity
  have := covers_multiple h h' x y q (covers_proj (d _ q) (fun _ => tens_mono le_top le_rfl) (l · q) fun a => (h.isSpace _).tens (y a)) n
  rw [mul_one_div_cancel (by positivity)] at this
  exact ((c' y).2.trans (covers_swap rich p (fun _ => h.isSpace 1) y) rfl).trans (this.trans (c x).1 rfl)

theorem isomorphic_of_shifts (x : Shifts A A' L) (m : Shifts (flip A) (flip A') L) : A.StrictlyIsomorphic A' := by
  obtain ⟨S, S', s, r, r', c⟩ := exists_covers rich h h' d
  let B (A : Flags Ω) (b : Bool) := A.about (cond b A.x A.m) (cond b A.m A.x)
  have tripod {A} (h : A.IsTripod) b : (B A b).IsTripod := by cases b; exacts [isTripod_flip h, h]
  have shifts b : Shifts (B A b) (B A' b) L := by cases b; exacts [m, x]
  let P (A : Flags Ω) b s t : A.space.Sub := piece (B A b) s t
  have space {A} (h : A.IsTripod) {b s t} : (P A b s t).IsSpace := (h.isSpace t).mono inf_le_left
  obtain ⟨Ω', _, _, j, Γ, ultra, inj, l⟩ := exists_injection (α := Bool × {q : (ℚ × ℚ) × ℚ × ℚ // q.2.1 < q.1.1 ∧ q.1.2 < q.2.2})
    (X := fun a => (P A a.1 a.2.1.1.1 a.2.1.1.2).tens (⊤ : S.Sub)) (Y := fun a => (P A' a.1 a.2.1.2.1 a.2.1.2.2).tens (⊤ : S'.Sub))
    (fun _ => have := s.1.1; (space h).tens (isSpace_of_finite _)) (fun _ => have := s.2.1; (space h').tens (isSpace_of_finite _))
    fun _ => c (fun _ => space h) (fun _ => space h') fun ⟨⟨b, ⟨⟨s, t⟩, s', t'⟩, p, q⟩, _⟩ => by
      filter_upwards [eventually_lt_nhds (sub_pos.2 (Rat.cast_lt (K := ℝ).2 p)), eventually_lt_nhds (sub_pos.2 (Rat.cast_lt (K := ℝ).2 q))] with δ p q o
      exact (shifts b δ o s t).trans (sup_le_sup_right (tens_mono le_rfl (piece_mono (tripod h' b) (by linarith) (by linarith))) _)
  let φ (X : A.space.Sub) := ((X.tens ⊤).inl : ((A.space.tens S).sum (A'.space.tens S')).Sub).map j
  let ψ (Y : A'.space.Sub) := ((Y.tens ⊤).inr : ((A.space.tens S).sum (A'.space.tens S')).Sub).map j
  have sup {σ : Type} (X : σ → _) : φ (⨆ i, X i) = ⨆ i, φ (X i) := by simp only [φ, iSup_tens, inl_iSup, Space.Sub.map_iSup]
  have sup' {σ : Type} (X : σ → _) : ψ (⨆ i, X i) = ⨆ i, ψ (X i) := by simp only [ψ, iSup_tens, inr_iSup, Space.Sub.map_iSup]
  have mono : Monotone φ := fun _ _ l => by simpa [φ] using tens_mono l le_rfl
  have mono' : Monotone ψ := fun _ _ l => by simpa [ψ] using tens_mono l le_rfl
  have key b s t : Γ ⊔ φ (P A b s t) = Γ ⊔ ψ (P A' b s t) ∧ Γ ⊓ ψ (P A' b s t) = ⊥ := by
    have k {A} (h : A.IsTripod) : (P A b s t).rank = .ofReal A.unit * .ofReal (t - max s 0) := by
      have := rank_piece (tripod h b) (le_max_right s 0) t
      rwa [piece, x_max (tripod h b), ofReal_mul (tripod h b).unit_pos.le] at this
    have u X : (φ X).rank = X.rank * .ofReal A'.unit := by rw [rank_map, rank_eq, ← inl_bot, excess_inl, ← rank_eq, rank_tens, r]
    have u' X : (ψ X).rank = X.rank * .ofReal A.unit := by rw [rank_map, rank_eq, ← inr_bot, excess_inr, ← rank_eq, rank_tens, r']
    refine sup_eq_of_le (inj.mono_right (by simp [φ])) ?_ (by rw [u, u', k h, k h']; ring) (by rw [u, k h]; finiteness)
    refine le_trans (mono (piece_le (tripod h b) fun s' p t' q => ?_)) ((sup fun X : {X // φ X ≤ _} => X.1).trans_le (iSup_le (·.2)))
    obtain ⟨s₁, p, p₁⟩ := exists_rat_btwn p; obtain ⟨s₂, p₂, p⟩ := exists_rat_btwn p
    obtain ⟨t₁, q₁, q⟩ := exists_rat_btwn q; obtain ⟨t₂, q, q₂⟩ := exists_rat_btwn q
    exact le_iSup_of_le ⟨_, (l (b, ⟨((s₁, t₁), s₂, t₂), mod_cast p, mod_cast q⟩)).trans
      (sup_le_sup_left (mono' (piece_mono (tripod h' b) p₂.le q₂.le)) _)⟩ (piece_mono (tripod h b) p₁.le q₁.le)
  have deg t : Γ ⊔ φ (A.deg t) = Γ ⊔ ψ (A'.deg t) ∧ Γ ⊓ ψ (A'.deg t) = ⊥ := by
    have e {A} (h : A.IsTripod) : P A true 0 t = A.deg t := inf_eq_left.2 (le_top.trans (h.flag_x.top le_rfl).ge)
    simpa only [e h, e h'] using key true 0 t
  have union {X : ℝ → _} {Y : ℝ → _} (e : ∀ t, Γ ⊔ φ (X t) = Γ ⊔ ψ (Y t)) {U V} (u : ⨆ t, X t = U) (v : ⨆ t, Y t = V) : Γ ⊔ φ U = Γ ⊔ ψ V := by
    simp only [← u, ← v, sup, sup', sup_iSup, e]
  have top : Γ ⊔ (inl ⊤).map j = Γ ⊔ (inr ⊤).map j := by simpa [φ, ψ] using union (deg · |>.1) h.union h'.union
  have all : Γ ⊔ (inl ⊤).map j = ⊤ := by
    have := congrArg (map · j) (isCompl_inl_inr (E := A.space.tens S) (F := A'.space.tens S')).sup_eq_top
    simp only [Space.Sub.map_sup, Space.Sub.map_top] at this
    exact top_unique (this ▸ sup_le le_sup_right (top ▸ le_sup_right))
  have inj' : Γ ⊓ ψ ⊤ = ⊥ := by
    rw [← h'.union, sup', inf_iSup (Y := fun t => ψ (A'.deg t)) (mono'.comp h'.mono).directed_le]; exact iSup_eq_bot.2 (deg · |>.2)
  obtain ⟨g, e⟩ := exists_iso_map j Γ (.of_eq inj.eq_bot all) (.of_eq (by simpa [ψ] using inj') (top ▸ all))
  have flag b c := (e ..).2 (union (key b c · |>.1) (iSup_deg_inf h _) (iSup_deg_inf h' _))
  exact ⟨Ω', inferInstance, inferInstance, j, ⟨⟨_, _, ⟨s.1.map j, s.2.map j⟩, g, fun t => (e ..).2 (deg t).1⟩, flag true, flag false⟩, ultra,
    ultra.rich rich, A'.unit_map j ▸ Space.HasRank.map ⟨s.1, r⟩ j, A.unit_map j ▸ Space.HasRank.map ⟨s.2, r'⟩ j⟩

end GaussianFoundations.Lines.Isom

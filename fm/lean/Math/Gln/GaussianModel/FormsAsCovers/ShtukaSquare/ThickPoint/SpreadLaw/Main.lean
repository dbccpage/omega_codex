import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickPoint.SpreadLaw.RuleFailure
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickPoint.SpreadLaw.InnerLimit

noncomputable section

namespace FormsAsCovers.Blur.Thick
open Grand GaussianFoundations.Galois Maass Filter Topology 𝔸 FormsAsCovers.Blur.Gauss Lines Slides GaussianFoundations.Lin.Sub
open GaussianFoundations hiding Spot red
open Far hiding res
open GaussianFoundations.Laurent (lin Op OpHom)
open FormsAsCovers.Blur.Contact (red mirror)
open FormsAsCovers.Blur.Dense (legFunctions legFunctions_flow)
open FormsAsCovers.Blur.True (special)

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {σ ι J : Type} [Fintype ι] [Fintype σ] [DecidableEq σ] [Nonempty σ] {β : Set (GL (Fin n) 𝔸)} {γ : GL (Fin n) 𝔸} {C : ℝ}

namespace Slides

omit [NeZero n] in
theorem flow_null (t : ℝ) (a : ι → Op (Sht (matrices L) n)) : Sht.flow _ n t.log (Op.null fun _ : Unit => a) = Op.null fun (_ : Unit) i => Thick.flow t (a i) := by
  simp [Op.null, Thick.flow]

theorem sized_flow {𝓖 : Setting L n} {c u t : ℝ} {U} (h : Sized 𝓖 c u U) (u0 : 0 < u) (t0 : 0 < t) : Sized 𝓖 c (t * u) (Thick.flow t '' U) := by
  rwa [Sized, Set.image_image, Set.image_congr' fun a => show Thick.flow _ (Thick.flow t a) = Thick.flow u⁻¹ a from Op.graph_inj.1 (by
    simp [Thick.flow, Sht.flow_flow, Real.log_mul, u0.ne', t0.ne'])]

omit [NeZero n] in
theorem on_kernel (r : Rule L n) : On r.sites r.kernel := Op.null_mem fun _ i => Op.lies_iff.1 (r.lies.apply i)

theorem sum_word_le {α : Type} {f : Option J → ℝ} {D : ℝ} (z : 0 ≤ D) (h : ∀ j, f (some j) ≤ D) :
    ∀ w : List (Option J × α), (w.map (f ·.1)).sum ≤ w.length * D + w.countP (·.1.isNone) * f none
  | [] => by simp
  | (none, _) :: w => by simp; linarith [sum_word_le z h w]
  | (some j, _) :: w => by simp; linarith [sum_word_le z h w, h j]

set_option maxHeartbeats 400000 in
theorem isSpread (card : Fintype.card σ + 1 = frank n) (𝓖 : Setting L n) (compact : IsCompact β) (lin : γ ∈ linearGL n) (det : absDet γ = 1) (C0 : 0 < C) {μ : Law L n}
    (law : ∀ x U V δ, Surrounds V U → δ < μ.prob U → ∃ᶠ R in atTop, ∃ᶠ b in batchFilter L σ (β ∩ special n) γ C R, δ < share b x V) : μ.IsSpread 𝓖 := by
  intro J _ B ε e0 δ d0
  obtain ⟨η, η0, η1, η2⟩ : ∃ η > (0 : ℝ), η < 1 / 8 ∧ (2 + 3 / 2 * ε) * η ≤ ε / 2 :=
    ((eventually_lt_nhds (by simp)).and (((continuous_const_mul _).tendsto' 0 0 (mul_zero _)).eventually_le_const (half_pos e0))).exists_gt
  choose! F gap using fun (X : Lin.Sub _ Unit) (p : 0 < exc ⊤ X) => Sht.exists_gap_lt (mirror L n X) (mul_pos η0 p)
  let deg (X) := (weight (F X).toLayout + 1) / (7 / 8 * exc ⊤ X)
  obtain ⟨D, D0, le⟩ := ((eventually_ge_atTop 0).and (eventually_all.2 fun j => eventually_ge_atTop (deg (B j)))).exists
  obtain ⟨c, c0, fails⟩ := exists_fails (β := β ∩ special n) (D := 2 * (D + 1)) card 𝓖 lin det C0 d0 (by positivity)
  have less : c / 2 ^ Fintype.card σ ≤ c := div_le_self c0.le (one_le_pow₀ one_le_two)
  refine ⟨c / 2 ^ Fintype.card σ, by positivity, fun θ B₀ r on likely => ?_⟩
  let X (j : Option J) := j.elim B₀ B; let φ := Sht.flow (matrices L) n θ.1.log
  have θ0 := θ.2
  have spans (j) : exc ⊤ (φ (r j).p ⊔ φ (X j)) < ε * exc ⊤ (X j) := by_contra fun no => by
    obtain ⟨_, h⟩ := (law (Classical.arbitrary _) _ ∅ δ (fun _ _ t m => (no (by
      have := (le_add_of_nonneg_left (exc_nonneg ..)).trans_lt (m j)
      rw [show (t.y.comp φ).toPoint (r j).p = _ from t.same (legFunctions_flow (r j).const_p _), excess_top_map_sup, t.isContact.right] at this
      simpa [exc, X, φ] using this)).elim) likely).exists
    simp [share, d0.not_gt] at h
  have pos (j) : 0 < exc ⊤ (X j) := pos_of_mul_pos_right ((exc_nonneg ..).trans_lt (spans j)) e0.le
  have top (j) : exc ⊤ (φ (X j)) = exc ⊤ (X j) := by simp [exc]
  choose S T off spells using fun j => exists_letter σ (X := X j) (r j).countable (on j) (F (X j)) θ
  have kernel (j) : On (T j)ᶜ (φ (r j).kernel) := φ.on (On.mono (on_kernel _) (off j).subset_compl_right)
  have m1 : (1 : ℝ) ≤ Fintype.card σ := Nat.one_le_cast.2 Fintype.card_pos
  obtain ⟨x₁, words⟩ := exists_words (r := fun j => 7 / 8 * exc ⊤ (X j)) (ε := 1 / (128 * Fintype.card σ)) spells (by simpa using pos) (by positivity) (by grw [← m1]; norm_num)
  choose x₂ shallow using fun j => exists_shallow (σ := σ) compact θ ((spells j).surrounds_miss θ (legFunctions_flow (r j).const_p θ.1.log) (c := 2 * ε * (7 / 8 * exc ⊤ (X j)))
    (by grw [gap _ (pos j), show η ≤ ε / 2 by nlinarith]; exacts [by linarith [spans j, mul_pos e0 (pos j)], (pos j).le]) _)
  obtain ⟨x, l₁, l₂⟩ := ((eventually_ge_atTop x₁).and (eventually_all.2 fun j => eventually_ge_atTop (x₂ j))).exists
  let V : Set (Datum L n) := {z | ∀ j, cost (z.v.depth θ).red (3 / 2 * ε) (z.read (val (φ (r j).kernel))) (z.read (val (φ (r j).C))) (z.read (val (φ (r j).p))) (S j z.T) ≤ 0 ∧
    7 / 8 * exc ⊤ (φ (X j)) ≤ exc ⊤ (S j z.T)}
  have near : Surrounds V {t | ∀ j, (r j).Holds θ ε (t.y.comp φ).toPoint (t.x (φ (X j)))} := fun 𝒰 z t m k => eventually_all.2 fun j =>
    (spells j).surrounds (Y := φ (r j).C) (P := φ (r j).p) θ e0.le (by simpa [exc] using! (excess_null_le_one (r j).row).1)
    (On.indep_compl (φ.on (on_kernel _)) (φ.on (on j))) (kernel j) (by rw [top]; nlinarith [gap _ (pos j), pos j])
    (by grw [top, gap _ (pos j), ← mul_assoc, η2]; exact (pos j).le) 𝒰 z t (sub_neg.2 (m j)) k
  have often := law x _ V δ near likely
  refine ⟨⋃ j, T j, Set.countable_iUnion (spells · |>.countable), ⌈deg B₀⌉₊ + 1, ((tendsto_pow_atTop (NeZero.ne n)).atTop_div_const two_pos).frequently ((often.and_eventually (eventually_ge_atTop 1)).mono ?_)⟩
  rintro R ⟨often, R1⟩ k big w Q short once apart one size ⟨N, N', Λ, Λ0, kN, kN', oN, oN', sub, few, many⟩
  have inside (j) : T j ⊆ (⋃ j, T j) \ (r j).sites := Set.subset_sdiff.2 ⟨Set.subset_iUnion .., (off j).symm⟩
  rw [List.pairwise_cons, List.forall_mem_map, List.pairwise_map] at apart
  have away : Disjoint Q.sites (⋃ l ∈ w, l.2 '' T l.1) := Set.disjoint_iUnion₂_right.2 fun l m => (apart.1 l m).mono_right (Set.image_mono (inside _))
  replace apart : (w.map fun l => l.2 '' T l.1).Pairwise Disjoint := List.pairwise_map.2 (apart.2.imp (.mono (Set.image_mono (inside _)) (Set.image_mono (inside _))))
  obtain ⟨U, out, count, oP⟩ := On.exists_countable Q.on_p
  have free {Y : Lin.Sub _ Q.ι} (o : On Q.sites Y) := φ.on (On.mono o (away.union_right (Set.subset_compl_iff_disjoint_left.1 out)).subset_compl_right)
  obtain ⟨f, g, e, vA, vC, vP, fails⟩ := fails ⟨_, half_pos θ0⟩ R R1 k (Nat.one_le_cast.2 (by omega)) Q.ι (Thick.flow θ <| Q.row ·) (φ N) (φ N') (φ Q.C) (φ Q.p) Λ Λ0
    (one.imp fun _ e => by simp [e]) (by simpa only [← Set.range_comp', div_mul_eq_mul_div, mul_div_assoc] using sized_flow (Powers.Smallness.TinySet.mono less size) (by positivity) θ0)
    ⟨legFunctions_flow kN _, legFunctions_flow kN' _, legFunctions_flow Q.const_C _, legFunctions_flow Q.const_p _⟩ (fun Y m l => by
      have e : φ (Sht.flow _ n (-θ.1.log) Y) = Y := by simp [φ, Sht.flow_flow]
      rw [← e, Emb.excess_hom_eq] at l
      grw [← flow_null, ← e, Emb.excess_hom_eq, ← less]; exact many _ (legFunctions_flow m _) l)
    (by simpa using φ.mono sub) (by
      rw [← card, Nat.add_sub_cancel, ← mul_div_assoc, div_pow, ← mul_div_assoc, div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by positivity)] at few; rwa [Emb.rk_eq])
    _ ((w.finite_toSet.countable.biUnion fun l _ => (spells l.1).countable.image l.2).union count) ⟨flow_null _ Q.row ▸ free (on_kernel Q), free oN, free oN', φ.on (On.inr oP)⟩
  rw [← flow_null] at vA
  obtain ⟨h, h0, ρ, ρ0, words⟩ := words w apart
  obtain ⟨𝒰, E, _, π, y, lim, good, all, tends, exact⟩ := exists_inner (x := x) (P := fun z => z ∈ V ∧ 0 ≤ cost (z.v.depth ⟨_, half_pos θ0⟩).red (1 / 2) (z.read f) (z.read g) (z.read e) (word w (S · z.T)))
      card lin <| (often.and_eventually ((words _ γ C R).and (fails h h0 ρ ρ0))).mono fun b ⟨likely, words, fails⟩ => by
    obtain ⟨ω, fair, m⟩ : ∃ ω, PairMeetsCondition b x ω ∧ pair b ω ∈ V := by_contra fun no => by simp [share, not_exists.1 no, d0.not_gt] at likely
    obtain ⟨𝒢, q, l, ample, good, thin⟩ := words ω (fair.mono l₁) fun j => top j ▸ (m j).2
    refine (fails 𝒢 _ q l ample good (thin.mono Set.subset_union_left le_rfl (mul_le_mul_of_nonneg_right ?_ (by positivity)) le_rfl le_rfl)
      (fun ω => PairMeetsCondition b x ω ∧ pair b ω ∈ V) (by unfold share at likely; convert likely)).imp fun _ => and_assoc.1
    simp only [mul_div_assoc θ.1, List.sum_map_mul_left]
    grw [sum_word_le (f := fun j => deg (X j)) D0 le w, show deg (X none) ≤ k from Nat.ceil_le.1 (Nat.le_of_succ_le big), short, once]; simp; linarith
  have _ (j) : HasLim fun z : Datum L n => S j z.T := .of_on (spells j).countable (spells j).on
  have sites (j) : On (T j) (ulim 𝒰 fun z => S j z.T) := on_ultralimit (.of_forall (spells j).on)
  obtain ⟨z, eq⟩ : ∃ z : Galois.Point (Sht (matrices L) n) (Laurent.lin E), ∀ {ι : Type} [Finite ι] (X : Lin.Sub _ ι), z X = π (y (φ X)) := ⟨π.after (y.comp φ), fun _ => rfl⟩
  refine ⟨E, inferInstance, θ, z, fun j => π (ulim 𝒰 fun z => S j z.T), ?_⟩
  simp only [Rule.Holds, eq]
  refine ⟨fun s _ _ X Y a b => (exact s (φ X) (φ Y) (legFunctions_flow a _) (legFunctions_flow b _)).trans (φ.excess_hom_eq ..), fun j => ?_, fun holds => ?_⟩
  · have b := tends_ultralimit (𝒰 := 𝒰) fun z => S j z.T
    have rank : 7 / 8 * exc ⊤ (X j) ≤ exc ⊤ (π (ulim 𝒰 fun z => S j z.T)) :=
      (ge_of_tendsto (Tends.top.exc b) (good.mono fun _ m => top j ▸ (m.1 j).2)).trans_eq (by simp [exc])
    have holds := le_of_tendsto (Tends.cost lim θ (3 / 2 * ε) (tends (hasValues_val (φ (r j).kernel))) (tends (hasValues_val (φ (r j).C))) (tends (hasValues_val (φ (r j).p))) b
      (On.indep_compl (sites j) (y.on (kernel j))).symm) (good.mono fun _ m => (m.1 j).1)
    refine ⟨π.on (On.mono (sites j) (inside j)), (sub_nonpos.1 holds).trans_lt (by nlinarith [mul_pos e0 (pos j)]), fun θ' => ?_⟩
    obtain ⟨s, l, k⟩ := shallow j γ C R θ'
    have miss := le_of_tendsto (Tends.miss lim s (tends (hasValues_val (φ (r j).p))) b) 
      ((all (fun z => (z.v.depth s).miss (z.read (val (φ (r j).p))) (S j z.T) ≤ 2 * ε * (7 / 8 * exc ⊤ (X j))) (k.mono fun b k ω fair => k ω (fair.mono (l₂ j)))).mono fun _ => (corank_eq_exc_top _).ge.trans)
    grw [← rank, ← miss, excess_top_map_sup, excess_top_map_sup]; exact sub_le_sub_left (Contact.excess_reduction_mono _ _ l) _
  have := ge_of_tendsto (Tends.cost lim ⟨_, half_pos θ0⟩ (1 / 2) (tends vA) (tends vC) (tends vP) (tends_word 𝒰 (fun j z => S j z.T) w)
    (On.indep (y.on (φ.on (on_kernel Q))) (on_word sites w) away)) (good.mono fun _ => And.right)
  rw [map_word π sites w apart] at this
  exact holds.not_ge (sub_nonneg.1 this)

end Slides

theorem exists_isSpread (two : 2 ≤ frank n) (𝓖 : Setting L n) {β : Set (Diagonal.Label n)} (cell : β ∈ 𝓝 1) : ∃ μ : Law L n, μ.Within β ∧ μ.IsSpread 𝓖 := by
  obtain ⟨U, u, sub⟩ := (mem_nhds_subtype ..).1 cell
  obtain ⟨K, m, le, compact⟩ := local_compact_nhds u
  have : NeZero (frank n - 1) := ⟨by omega⟩
  have card : Fintype.card (Fin (frank n - 1)) + 1 = frank n := by simp; omega
  obtain ⟨γ, lin, det, C, C0, most⟩ := exists_most L card m compact
  obtain ⟨μ, within, law⟩ := exists_law (B := β) fun x V near => most x V fun 𝒰 z t m => near 𝒰 z t (sub (le m))
  exact ⟨μ, within, isSpread card 𝓖 compact lin det C0 law⟩

end FormsAsCovers.Blur.Thick

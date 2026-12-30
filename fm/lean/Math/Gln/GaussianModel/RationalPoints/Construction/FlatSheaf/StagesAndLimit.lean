import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.NeutralBundle
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Basic

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat.Stages
open Lin.Sub Filter Topology
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.spectrum.Growth] {U I ι : Type} [AddCommGroup U]
  [Module ℝ U] [ShiftRightModule c.spectrum U] [FiniteDimensional ℝ U] [Finite ι] {k : Type} [Field k] [Module k L.M] [Scalars k L]
  {W : Stages c U I} {𝒰 : Ultrafilter I} {K : Lin} [Ranked K] [Module k K.M] [Linear k K] {X X' : W.Family ι} {x : U} {B : Set U} {C t : ℝ}

theorem price_slopeTail_bot_le_defect (n x) : (W n).price x (W.bot n : _ → L.Sub ι) 0 ≤ Nat.card ι * (W n).defect x := by
  gather_sums; refine (W n).sum_le fun j => ?_
  have := (W n j).fin_bot.h1_nonneg (ι := ι) (W n j).fin_top (W n j).bot_le_top x 0
  rw [Piece.price, neg_zero, Piece.h1_eq _ x (W n j).bot, h1_self ((W n j).fin_bot.bundle_stage_eval x)]; linarith [(W n j).defect_pow (ι := ι) x]

theorem price_slopeTail_top_le_defect (n x) : (W n).price x (W.top n : _ → L.Sub ι) 0 ≤ Nat.card ι * (W n).defect x := by
  gather_sums; refine (W n).sum_le fun j => ?_
  have := (W n j).fin_bot.h0_nonneg (ι := ι) (W n j).fin_top (W n j).bot_le_top x 0
  rw [Piece.price, Piece.h0_eq _ x (W n j).top, h0_self ((W n j).fin_top.bundle_stage_eval x)]; linarith [(W n j).defect_pow (ι := ι) x]

private theorem bestOn_of_le (N : W.Neutral 𝒰) (h : ∀ n x, (W n).price x (X n) 0 ≤ Nat.card ι * (W n).defect x) : W.BestOn 𝒰 X B := fun q p => by
  obtain ⟨t, tp, l⟩ := exists_pos_mul_lt one_pos (Nat.card ι : ℝ)
  refine ⟨0, (N.defect (t • q) fun v n => mul_pos tp (p v n)).mono fun n d x _ => ?_⟩
  have := p.nonneg x
  grw [zero_mul, h, d, Form.smul_apply, ← mul_assoc, l, one_mul]

theorem Neutral.bestOn_bot (N : W.Neutral 𝒰) : W.BestOn 𝒰 (W.bot : W.Family ι) B := bestOn_of_le N price_slopeTail_bot_le_defect
theorem Neutral.bestOn_top (N : W.Neutral 𝒰) : W.BestOn 𝒰 (W.top : W.Family ι) B := bestOn_of_le N price_slopeTail_top_le_defect
theorem Neutral.best_bot (N : W.Neutral 𝒰) : W.Best 𝒰 (W.bot : W.Family ι) x := N.bestOn_bot.best (Set.mem_univ x)
theorem Neutral.best_top (N : W.Neutral 𝒰) : W.Best 𝒰 (W.top : W.Family ι) x := N.bestOn_top.best (Set.mem_univ x)

theorem Fin.price_max_slopeTail_inf_sup_le (h' : W.Fin X') (h : W.Fin X) (n x) (p : 0 ≤ t) :
    max ((W n).price x (fun j => X' n j ⊓ X n j) t) ((W n).price x (fun j => X' n j ⊔ X n j) t) ≤
      2 * ((W n).price x (X' n) t + (W n).price x (X n) t + 2 * t * (W n).exc (X' n) (X n)) := by
  have a : (W n).dist (fun j => X' n j ⊓ X n j) (X' n) = (W n).exc (X' n) (X n) := (W n).sum_congr fun j => (dist_of_le inf_le_left).trans (excess_eq_rank_sub_rank_inf₂ ..).symm
  have b : (W n).dist (X n) (fun j => X' n j ⊔ X n j) = (W n).exc (X' n) (X n) := (W n).sum_congr fun j => dist_of_le le_sup_right
  have a' := ((W n).dist_comm ..).trans a; have b' := ((W n).dist_comm ..).trans b
  have := h'.ht_sup_add_inf h n x
  exact max_le (by linarith [a ▸ (h'.inf h).price_stageDegreeExcess_le h' n x p, b ▸ h.price_height_le_add_stageDegreeExcess (h'.sup h) n x t])
    (by linarith [b' ▸ (h'.sup h).price_stageDegreeExcess_le h n x p, a' ▸ h'.price_height_le_add_stageDegreeExcess (h'.inf h) n x t])

theorem BestOn.inf_sup (b' : W.BestOn 𝒰 X' B) (b : W.BestOn 𝒰 X B) (h' : W.Fin X') (h : W.Fin X) (e : Tendsto (fun n => (W n).exc (X' n) (X n)) 𝒰 (𝓝 0)) :
    W.BestOn 𝒰 (fun n j => X' n j ⊓ X n j) B ∧ W.BestOn 𝒰 (fun n j => X' n j ⊔ X n j) B := by
  suffices s : ∀ q : Form U, q.PosDef → ∃ t : ℝ, ∀ᶠ n in 𝒰, ∀ x ∈ B,
      max ((W n).price x (fun j => X' n j ⊓ X n j) (t * q x)) ((W n).price x (fun j => X' n j ⊔ X n j) (t * q x)) ≤ q x by
    constructor <;> refine fun q p => (s q p).imp fun _ h => h.mono fun _ h x m => le_trans ?_ (h x m) <;> simp
  intro q p
  have p' : ((8⁻¹ : ℝ) • q).PosDef := fun v n => mul_pos (by simp) (p v n)
  obtain ⟨s', b'⟩ := b' _ p'; obtain ⟨s, b⟩ := b _ p'
  refine ⟨|s'| + |s|, ?_⟩
  filter_upwards [b', b, (e.const_mul (|s'| + |s|)).eventually_le_const (u := 8⁻¹) (by simp)] with n b' b e x m
  have z := p.nonneg x
  have l {r : ℝ} (l : r * 8⁻¹ ≤ |s'| + |s|) : r * (8⁻¹ * q x) ≤ (|s'| + |s|) * q x := by rw [← mul_assoc]; gcongr
  have u' := (h'.price_stageDegreeExcess_antitone n x (l (by linarith [le_abs_self s', abs_nonneg s', abs_nonneg s]))).trans (b' x m)
  have u := (h.price_stageDegreeExcess_antitone n x (l (by linarith [le_abs_self s, abs_nonneg s', abs_nonneg s]))).trans (b x m)
  rw [Form.smul_apply] at u u'
  refine (h'.price_max_slopeTail_inf_sup_le h n x (by positivity)).trans ?_
  linarith [mul_le_mul_of_nonneg_right e z]

namespace Limit.Gives
variable {Λ : W.Limit 𝒰 k K} {F : FlatSheaf k U K} (g : Λ.Gives F) {Y Y' : K.Sub ι}
include g

theorem fin_of_best (h : Λ.To X Y) (f : W.Fin X) (b : W.Best 𝒰 X x) : F.Fin x Y := (b.bounded f g.neutral.size).elim fun _ l => (g.ht_le h f l).1

theorem ht_le_of_tendsto {a : I → ℝ} (h : Λ.To X Y) (f : W.Fin X) (l : ∀ᶠ n in 𝒰, (W n).ht x (X n) ≤ a n) (e : Tendsto a 𝒰 (𝓝 C)) :
    F.Fin x Y ∧ F.ht x Y ≤ C :=
  have key (D) (p : C < D) := g.ht_le h f (EventuallyLE.trans l (e.eventually_le_const p))
  ⟨(key _ (lt_add_one C)).1, le_of_forall_gt_imp_ge_of_dense fun D p => (key D p).2⟩

theorem neutral_of_tendsto {a : I → ℝ} (h : Λ.To X Y) (f : W.Fin X) (l : ∀ᶠ n in 𝒰, (W n).ht x (X n) ≤ a n) (e : Tendsto a 𝒰 (𝓝 0)) : F.Neutral x Y :=
  F.neutral_iff_le.2 (g.ht_le_of_tendsto h f l e)

theorem eventually_lt (h : Λ.To X Y) (f : W.Fin X) (l : F.Fin x Y → C < F.ht x Y) : ∀ᶠ n in 𝒰, C < (W n).ht x (X n) :=
  (Ultrafilter.eventually_not.2 fun e => have e := g.ht_le h f e; (l e.1).not_ge e.2).mono fun _ => not_le.1

theorem tendsto_ht (h : Λ.To X Y) (f : W.Fin X) (b : W.Best 𝒰 X x) : Tendsto (fun n => (W n).ht x (X n)) 𝒰 (𝓝 (F.ht x Y)) := by
  refine tendsto_order.2 ⟨fun _ l => g.eventually_lt h f fun _ => l, fun u p => ?_⟩
  obtain ⟨t, e⟩ := b _ (half_pos (sub_pos.2 p))
  have s := F.isBundleQuotientAlong_bot (g.fin_of_best h f b)
  have a := F.h0_sub_h1 s t; rw [F.ht_bot, rk_bot] at a
  filter_upwards [e, ((h.tendsto_rk.const_mul t).sub (g.tendsto_h0 Λ.to_bot h W.fin_bot f g.neutral.best_bot b (fun n j => (f.has n j).bot_le) t)
    ).eventually_lt_const (u := (u + F.ht x Y) / 2) (by linarith [F.h1_nonneg s t])] with n _ _
  have : (W n).h1 x (W.bot n) (X n) t ≤ (W n).price x (X n) t :=
    (W n).sum_le fun j => le_add_of_nonneg_left ((f.piece n j).h0_nonneg (Piece.fin_top _) (f.has n j).le_top ..)
  have e := W.has_bot.h0_sub_h1 f.1 n x t
  rw [(W n).ht_bot, (W n).rk_bot] at e; linarith

theorem tendsto_h1 (h' : Λ.To X' Y') (h : Λ.To X Y) (f' : W.Fin X') (f : W.Fin X) (b' : W.Best 𝒰 X' x) (b : W.Best 𝒰 X x) (l : X' ≤ X) (t : ℝ) :
    Tendsto (fun n => (W n).h1 x (X' n) (X n) t) 𝒰 (𝓝 (F.h1 x Y' Y t)) := by
  have := (g.tendsto_h0 h' h f' f b' b l t).sub (((g.tendsto_ht h' f' b').sub (g.tendsto_ht h f b)).add ((h.tendsto_rk.sub h'.tendsto_rk).const_mul t))
  simpa only [← f'.1.h0_sub_h1 f.1, ← F.h0_sub_h1 ⟨g.fin_of_best h' f' b', g.fin_of_best h f b, h'.le h l⟩, sub_sub_cancel] using this

theorem exists_best_at (y : F.Fin x Y) : ∃ X, Λ.To X Y ∧ W.Fin X ∧ W.Best 𝒰 X x := (g.exists_best Y).imp fun _ h => ⟨h.1, h.2.1, h.2.2.best y⟩

theorem best_of_le {a : I → ℝ} (h : Λ.To X Y) (f : W.Fin X) (l : ∀ᶠ n in 𝒰, (W n).ht x (X n) ≤ a n) (e : Tendsto a 𝒰 (𝓝 (F.ht x Y))) :
    W.Best 𝒰 X x := fun ε p => by
  obtain ⟨X', h', f', b'⟩ := g.exists_best_at (g.ht_le_of_tendsto h f l e).1
  obtain ⟨t, b⟩ := b' (ε / 4) (by positivity)
  refine ⟨|t|, ?_⟩
  filter_upwards [l, b, ((e.sub (g.tendsto_ht h' f' b')).add ((h.dist_zero h').const_mul |t|)).eventually_le_const (u := ε / 4) (by simpa)] with n _ _ _
  linarith [f.price_stageDegreeExcess_le f' n x (abs_nonneg t), f'.price_stageDegreeExcess_antitone n x (le_abs_self t)]

theorem exists_best_le (h : Λ.To X Y) (f : W.Fin X) (b : W.BestOn 𝒰 X B) (l : Y' ≤ Y) (y : ∀ x ∈ B, F.Fin x Y') :
    ∃ X' ≤ X, Λ.To X' Y' ∧ W.Fin X' ∧ W.BestOn 𝒰 X' B :=
  let ⟨_, h', f', b'⟩ := g.exists_best Y'
  ⟨_, fun _ _ => inf_le_right, inf_eq_left.2 l ▸ h'.inf h, f'.inf f, ((b'.mono y).inf_sup b f' f ((h'.le_iff h).1 l)).1⟩

theorem exists_best_ge (h' : Λ.To X' Y') (f' : W.Fin X') (b' : W.BestOn 𝒰 X' B) (l : Y' ≤ Y) (y : ∀ x ∈ B, F.Fin x Y) :
    ∃ X ≥ X', Λ.To X Y ∧ W.Fin X ∧ W.BestOn 𝒰 X B :=
  let ⟨_, h, f, b⟩ := g.exists_best Y
  ⟨_, fun _ _ => le_sup_left, sup_eq_right.2 l ▸ h'.sup h, f'.sup f, (b'.inf_sup (b.mono y) f' f ((h'.le_iff h).1 l)).2⟩

theorem exists_best_pair (s : F.IsBundleQuotientAlong x Y' Y) : ∃ X' X, Λ.To X' Y' ∧ Λ.To X Y ∧ W.Fin X' ∧ W.Fin X ∧ W.Best 𝒰 X' x ∧ W.Best 𝒰 X x ∧ X' ≤ X := by
  obtain ⟨X, h, f, b⟩ := g.exists_best Y
  obtain ⟨X', l, h', f', b'⟩ := g.exists_best_le (B := {x}) h f (b.mono (by simpa using s.2)) s.3 (by simpa using s.1)
  exact ⟨X', X, h', h, f', f, b'.best rfl, b.best s.2, l⟩

theorem exists_best_chain {Y : ℕ → K.Sub ι} (m : Monotone Y) (y : ∀ i, ∀ x ∈ B, F.Fin x (Y i)) :
    ∃ X : ℕ → W.Family ι, Monotone X ∧ ∀ i, Λ.To (X i) (Y i) ∧ W.Fin (X i) ∧ W.BestOn 𝒰 (X i) B := by
  choose X h f b using fun i => g.exists_best (Y i)
  refine ⟨partialSups X, (partialSups X).mono, fun i => ?_⟩
  induction i with
  | zero => rw [partialSups_zero]; exact ⟨h 0, f 0, (b 0).mono (y 0)⟩
  | succ i a =>
    rw [partialSups_add_one]
    exact ⟨sup_eq_right.2 (m i.le_succ) ▸ a.1.sup (h _), a.2.1.sup (f _), (a.2.2.inf_sup ((b _).mono (y _)) a.2.1 (f _) ((a.1.le_iff (h _)).1 (m i.le_succ))).2⟩

theorem sup_le_iff {a : K.Sub ι → ℝ} {b : ∀ n, ((W n).J → L.Sub ι) → ℝ} (e : ∀ {X Y}, Λ.To X Y → Tendsto (fun n => b n (X n)) 𝒰 (𝓝 (a Y))) :
    (∀ Y, F.Fin x Y → a Y - F.ht x Y ≤ C) ↔
      ∀ ε > 0, ∀ᶠ n in 𝒰, ∀ X, (∀ j, (W n j).Fin (X j) ∧ On W.sites (X j)) → b n X - (W n).ht x X ≤ C + ε := by
  refine ⟨fun l ε p => ?_, fun l Y y => le_of_forall_pos_le_add fun ε p => ?_⟩
  · have ex (n : I) : ∃ A : (W n).J → L.Sub ι, (∀ j, (W n j).Fin (A j) ∧ On W.sites (A j)) ∧ (b n A - (W n).ht x A ≤ C + ε →
        ∀ X, (∀ j, (W n j).Fin (X j) ∧ On W.sites (X j)) → b n X - (W n).ht x X ≤ C + ε) := by
      by_contra! h
      obtain ⟨X, f, l⟩ := (h (W.bot n) fun j => ⟨Piece.fin_bot _, W.has_bot.on n j⟩).2
      exact l.not_ge (h X f).1
    choose A f all using ex
    have f := Fin.of (fun n j => (f n j).1) fun n j => (f n j).2
    obtain ⟨Y, h⟩ := Λ.exists_lim f.1
    filter_upwards [g.eventually_lt (x := x) (C := a Y - C - ε / 2) h f fun y => by linarith [l Y y],
      (e h).eventually_le_const (lt_add_of_pos_right _ (half_pos p))] with n _ _ using all n (by linarith)
  · obtain ⟨X, h, f, b⟩ := g.exists_best_at y
    exact le_of_tendsto ((e h).sub (g.tendsto_ht h f b)) ((l ε p).mono fun n l => l _ fun j => ⟨f.piece n j, f.on n j⟩)

end Limit.Gives
end GaussianFoundations.Points.Construction.Flat.Stages

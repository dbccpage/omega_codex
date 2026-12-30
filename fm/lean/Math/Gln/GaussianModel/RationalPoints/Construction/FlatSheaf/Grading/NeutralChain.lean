import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Grading.FlatPieces
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.SlopesAlongProbes
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.StagesAndLimit

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat
open Lin.Sub Filter Topology
open scoped NNReal ENNReal
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.spectrum.Growth] {U I ι : Type} [AddCommGroup U]
  [Module ℝ U] [ShiftRightModule c.spectrum U] [FiniteDimensional ℝ U] [Finite ι] {k : Type} [Field k] [Module k L.M] [Scalars k L] [c.C.toClass.HasScalars k]
  {W : Stages c U I} {𝒰 : Ultrafilter I} {K : Lin} [Ranked K] [Module k K.M] [Linear k K] {Λ : W.Limit 𝒰 k K} {F : FlatSheaf k U K} {x : U}

namespace Piece
variable {P : Piece c U} {Q : Mixture U} {b : ℝ}

theorem IsSmoothing₂.sup_of_le {X X' Y Y' : L.Sub ι} (h : P.IsSmoothing₂ Q X b Y) (h' : P.IsSmoothing₂ Q X' b Y') (p : 0 ≤ b) (l : Y ≤ Y') : P.IsSmoothing₂ Q (X ⊔ X') b Y' := by
  refine ⟨h.fin.sup h'.fin, fun a => le_trans ?_ (h'.le a)⟩
  have m := Q.eval_mono (h.fin.ht_sup_add_inf h'.fin)
  have d : dist (X ⊔ X') Y' + dist (X ⊓ X') Y ≤ dist X Y + dist X' Y' := by
    simp only [dist_eq_rk]
    linarith [GaussianFoundations.rk_sup_add_inf (X ⊔ X') Y', GaussianFoundations.rk_sup_add_inf (X ⊓ X') Y, GaussianFoundations.rk_sup_add_inf X Y, GaussianFoundations.rk_sup_add_inf X' Y', GaussianFoundations.rk_sup_add_inf X X',
      GaussianFoundations.rk_sup_add_inf (X ⊓ Y) (X' ⊓ Y'), GaussianFoundations.rk_mono (by order : X ⊓ Y ⊔ X' ⊓ Y' ≤ (X ⊔ X') ⊓ Y'), GaussianFoundations.rk_mono (by order : X ⊓ Y ⊓ (X' ⊓ Y') ≤ X ⊓ X' ⊓ Y)]
  have i := h.le (h.fin.inf h'.fin)
  simp only [Mixture.eval_fun_add, mix] at m i ⊢
  linear_combination m + b * d + i

theorem exists_isSmoothing₂_chain {S} {Y : ℕ → L.Sub ι} (m : Monotone Y) (p : 0 ≤ b) (h : ∀ l, ∃ X, On S X ∧ P.IsSmoothing₂ Q X b (Y l)) :
    ∃ X : ℕ → L.Sub ι, Monotone X ∧ ∀ l, On S (X l) ∧ P.IsSmoothing₂ Q (X l) b (Y l) := by
  choose X h using h
  refine ⟨partialSups X, (partialSups X).mono, fun l => ?_⟩
  induction l with
  | zero => simpa using h 0
  | succ l k => rw [partialSups_add_one]; exact ⟨Class.sup _ k.1 (h _).1, k.2.sup_of_le (h _).2 p (m l.le_succ)⟩

theorem IsSmoothing₂.boundedSecondMoments_of_isSmoothing {X Y : L.Sub Unit} {e : ℝ} (h : P.IsSmoothing₂ Q X b Y) (p : 0 ≤ b) (he : 0 ≤ e) (l : shiftedSlopeSecondMoment P.vars P.probe Q P.lo P.hi (Q.eval P.form) ≤ .ofReal e) :
    P.HasBoundedSecondMoments Q X (4 * b ^ 2 * P.size + e) := by
  have n : P.Nearly Q X b 0 := by simpa using h.nearly p le_rfl X
  have z : P.Nearly Q X 0 (b * P.size) := fun A a => (n A a).trans (by simpa using mul_le_mul_of_nonneg_left (h.fin.toHas.dist_le a.toHas) p)
  refine ⟨Q.eval P.form, fun i => (h.fin.secondMoment_half_le (u := .id) (R := Q) Function.surjective_id (fun _ => rfl) p p z n n i).trans ?_⟩
  rw [ENNReal.ofReal_add (by positivity [P.size_nonneg]) he]
  exact add_le_add (le_of_eq (by congr 1; ring)) (le_of_eq_of_le (by simp; rfl) l)

end Piece

namespace Stages

def Chain.Keeps (C : W.Chain) (𝒰 : Ultrafilter I) : Prop := ∀ (N) (r : ℝ≥0) (q : Form U), q.PosDef → ∃ q' : Form U, q'.PosDef ∧
  ∀ᶠ n in 𝒰, ∀ E : (W n).Cover, E.IsWeaklyRegularCover W.sites q' → ∃ E' : (C.stage N r n).Cover, E'.IsWeaklyRegularCover W.sites q ∧ E'.Inherits E r ∧
    ∀ p, (E'.member (E'.index p).1).bot = (E.member (E.index p.1).1).bot ∧ (E'.member (E'.index p).1).top = (E.member (E.index p.1).1).top

private theorem posDef_smul {q : Form U} {δ : ℝ} (d : q.PosDef) (p : 0 < δ) : (δ • q).PosDef := fun x n => mul_pos p (d x n)

private theorem exists_defect_le [Unbounded (𝒰 : Filter I)] (h : W.Neutral 𝒰) :
    ∃ (q : Form U) (ε : I → ℝ), Tendsto ε 𝒰 (𝓝 0) ∧ ∀ᶠ n in 𝒰, ∀ x, (W n).defect x ≤ ε n * q x :=
  let ⟨q, d⟩ := Form.exists_posDef U
  let ⟨ε, _, t⟩ := exists_slow_pos fun _ p => h.defect _ (posDef_smul d p)
  ⟨q, ε, t⟩

theorem Limit.Gives.exists_neutral_chain [Unbounded (𝒰 : Filter I)] (g : Λ.Gives F) (sw : c.C.HasSwaps) {G : ℕ → K.Sub Unit} (mono : Monotone G)
    (neutral : ∀ l x, F.Neutral x (G l)) :
    ∃ C : W.Chain, C.Keeps 𝒰 ∧ (∀ l, (G l = ⊥ → C.step l = W.bot) ∧ (G l = ⊤ → C.step l = W.top)) ∧
      ∀ l, Λ.To (C.step l) (G l) ∧ ∀ x, W.Best 𝒰 (C.step l) x := by
  obtain ⟨Q, pos⟩ := Mixture.exists_positive U
  obtain ⟨X, m, hX⟩ := g.exists_best_chain (B := .univ) mono fun l x _ => (neutral l x).1
  obtain ⟨q, ε, tε, defect⟩ := exists_defect_le g.neutral
  have small l : Tendsto (fun n => (W n).mix Q (X l n) + ε n * Q.eval q) 𝒰 (𝓝 0) := by
    have := tendsto_finsetSum Q.support fun x _ => (g.tendsto_ht (hX l).1 (hX l).2.1 ((hX l).2.2.best (Set.mem_univ x))).const_mul (Q x : ℝ)
    simpa [Stage.mix, Mixture.eval_eq, fun x => F.ht_of_neutral (neutral l x)] using this.add (tε.mul_const (Q.eval q))
  obtain ⟨N, tN, slow⟩ := exists_slow fun i => (eventually_all_finset (.Iic i)).2 fun l _ => (small l).eventually_le_const (u := (1 / (i + 1 : ℝ)) ^ 2) (by positivity)
  let b n : ℝ := 1 / (N n + 1)
  have hb n : 0 < b n := by positivity
  have tb : Tendsto b 𝒰 (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.comp tN
  choose Y up hY using fun n j => Piece.exists_isSmoothing₂_chain (Y := (X · n j)) (fun _ _ l => m l n j) (hb n).le fun l =>
    Piece.exists_smooths pos (hb n).le (W.subset n j) W.countable (W.on_lo n j) (W.on_hi n j) ((hX l).2.1.on n j)
  let C : W.Chain := ⟨fun l n j => if (W n).weight j = 0 then (W n j).lo else Y n j l,
    fun l => .of (fun n j => by split; exacts [(W n j).fin_lo, (hY n j l).2.fin]) fun n j => by split; exacts [W.on_lo n j, (hY n j l).1],
    fun _ _ l n j => by dsimp only; split; exacts [le_rfl, up n j l]⟩
  classical
  let C' : W.Chain := ⟨fun l => if G l = ⊥ then W.bot else if G l = ⊤ then W.top else C.step l, fun l => by split_ifs; exacts [W.fin_bot, W.fin_top, C.fin l],
    fun i l h => by
      have a l : W.bot ≤ C.step l := fun n j => ((C.fin l).has n j).bot_le
      have b l : C.step l ≤ W.top := fun n j => ((C.fin l).has n j).le_top
      have := mono h; have := C.mono h; have := a i; have := b l
      dsimp only; split_ifs <;> order⟩
  have ne : (⊤ : K.Sub Unit) ≠ ⊥ := fun e => by simpa using rk_eq_zero.2 e
  refine ⟨C', fun N r q d => ?_, by simp +contextual [C', ne], fun l => ?_⟩
  · obtain ⟨δ, hδ, cover⟩ := C'.exists_cover sw pos d N r
    obtain ⟨R, whole⟩ := exists_instability_le_variance c Q
    obtain ⟨η, ⟨hη, le⟩, lt⟩ : ∃ η ∈ Set.Ioo 0 δ, 4 * η ^ 2 * R.eval (q · ^ 2) < δ ^ 2 := (Eventually.and (Ioo_mem_nhdsGT hδ) (nhdsWithin_le_nhds
      (Tendsto.eventually_lt_const (pow_pos hδ 2) (Continuous.tendsto' (by fun_prop) _ _ (by simp))))).exists
    refine ⟨_, posDef_smul d hη, ?_⟩
    filter_upwards [((((tb.pow 2).const_mul 4).mul Λ.tendsto_size).add_const (4 * η ^ 2 * R.eval (q · ^ 2))).eventually_le_const (u := δ ^ 2) (by simpa)] with n k E h
    have p j : 0 ≤ R.eval fun x => (W n j).sq x (W n j).lo (W n j).hi ((W n j).form x) := R.eval_nonneg fun _ => Piece.sq_nonneg ..
    have o x : 0 ≤ (η • q) x := mul_nonneg hη.le (d.nonneg x)
    have w x : (η • q) x ≤ (δ • q) x := mul_le_mul_of_nonneg_right le.le (d.nonneg x)
    refine cover (e := fun j => 4 * b n ^ 2 * (W n j).size + R.eval fun x => (W n j).sq x (W n j).lo (W n j).hi ((W n j).form x))
      ⟨⟨fun x => (h.var x).trans (pow_le_pow_left₀ (o x) (w x) 2), fun x v => (h.disc x v).trans (mul_le_mul (w x) (w v) (o v) ((o x).trans (w x)))⟩,
        h.fair, h.on, fun x => (h.centre x).trans (pow_le_pow_left₀ (o x) (w x) 2), h.low⟩ (le_trans ?_ k)
      (fun j => add_nonneg (by positivity [(W n j).size_nonneg]) (p j)) fun j l => ?_
    · rw [Stage.sum_add, Stage.sum_const_mul]; refine add_le_add le_rfl ?_
      simp only [Stage.sum, ← Mixture.eval_const_mul, ← Mixture.eval_fun_sum]
      exact R.eval_mono fun x => (h.sum_sq_le x).2.trans_eq (by rw [Form.smul_apply]; ring)
    · dsimp only [C']; split_ifs
      · simp
      · simp
      dsimp only [C]; split
      exacts [.inl rfl, .inr (.inr ⟨‹_›, (hY n j l).2.boundedSecondMoments_of_isSmoothing (hb n).le (p j) (whole (W n j).subq (fun x => (h.sum_sq_le x).1 j) _)⟩)]
  dsimp only [C']; split_ifs with bot top
  · exact ⟨bot ▸ Λ.to_bot, fun _ => g.neutral.best_bot⟩
  · exact ⟨top ▸ Λ.to_top, fun _ => g.neutral.best_top⟩
  have le n : (W n).mix Q (C.step l n) + b n * (W n).dist (C.step l n) (X l n) ≤ (W n).mix Q (X l n) := by
    rw [Stage.mix_eq, Stage.mix_eq]; gather_sums
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases z : (W n).weight j = 0
    exacts [by simp only [z, zero_mul, le_rfl], mul_le_mul_of_nonneg_left (by simpa [C, z] using (hY n j l).2.le ((hX l).2.1.piece n j)) ((W n).nonneg j)]
  have low : ∀ᶠ n in 𝒰, ∀ x, 0 ≤ (W n).ht x (C.step l n) + ε n * q x := defect.mono fun n h x => by
    have := (C.fin l).le_ht n x
    simp at this; linarith [h x]
  have t : Λ.To (C.step l) (G l) := (hX l).1.congr (C.fin l).toHas <| squeeze_zero' (.of_forall fun _ => Stage.dist_nonneg ..) (by
    filter_upwards [low, slow, tN.eventually_ge_atTop l] with n a s k
    have a := Q.eval_nonneg a
    rw [Mixture.eval_fun_add, Mixture.eval_const_mul, ← Stage.mix] at a
    have s : _ ≤ b n ^ 2 := s _ le_rfl l (Finset.mem_Iic.2 k)
    exact le_of_mul_le_mul_left (by linarith [le n]) (hb n)) tb
  refine ⟨t, fun x => ?_⟩
  obtain ⟨A, hA, bound⟩ := pos.exists_bound (.dirac x)
  refine g.best_of_le t (C.fin l) (a := fun n => A * ((W n).mix Q (X l n) + ε n * Q.eval q) - ε n * q x) (low.mono fun n h => ?_)
    (by simpa [F.ht_of_neutral (neutral l x)] using ((small l).const_mul A).sub (tε.mul_const (q x)))
  have k := bound _ (by convert ((W n).htForm (C.step l n) + ε n • q).mem; simp [(C.fin l).htForm_apply]) h
  rw [Mixture.eval_dirac, Mixture.eval_fun_add, Mixture.eval_const_mul, ← Stage.mix] at k
  linear_combination k + A * (le n + mul_nonneg (hb n).le ((W n).dist_nonneg (C.step l n) (X l n)))

namespace Chain.Keeps
variable {C : W.Chain} (h : C.Keeps 𝒰) (N : ℕ) (r : ℝ≥0) {B : ℝ≥0∞}
include h

theorem moments {g : Form U} (k : ∀ q : Form U, q.PosDef → ∀ᶠ n in 𝒰, ∃ E : (W n).Cover, E.Good W.sites q ∧ .ofReal E.size ≤ B ∧ E.Moments g) (q : Form U)
    (d : q.PosDef) : ∀ᶠ n in 𝒰, ∃ E : (C.stage N r n).Cover, E.Good W.sites q ∧ .ofReal E.size ≤ r * B ∧ E.Moments ((1 + r : ℝ) • g) := by
  obtain ⟨q', d', h⟩ := h N r q d
  filter_upwards [h, k q' d'] with n h ⟨E, good, size, m⟩
  obtain ⟨E', f, i, -⟩ := h E good.weaklyRegularCover_of_good
  exact ⟨E', ⟨f.toSmall, i.regular good.regular, f.on, f.centre⟩, by grw [i.size, ENNReal.ofReal_mul r.coe_nonneg, size, ENNReal.ofReal_coe_nnreal], i.moments m⟩

variable {N r} (size : Tendsto (fun n => (C.stage N r n).size) 𝒰 (𝓝 1))
include size

theorem isFlat (k : W.IsFlat 𝒰 B) : (C.stages N r).IsFlat 𝒰 (r * B) := ⟨size, k.moments.elim fun _ k => ⟨_, h.moments N r k⟩⟩

theorem isWeaklyFlat_chain_stages (k : W.IsWeaklyFlat 𝒰) : (C.stages N r).IsWeaklyFlat 𝒰 := ⟨size, fun q d => let ⟨q', d', h⟩ := h N r q d
  (h.and (k.cover q' d')).mono fun _ ⟨h, E, f⟩ => (h E f).imp fun _ => And.left⟩

end Chain.Keeps
end Stages
end GaussianFoundations.Points.Construction.Flat

import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Grading.Refinement
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Grading.Stage
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.EnsembleRefinement

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat
open Lin.Sub MeasureTheory Finset
open scoped NNReal
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.spectrum.Growth] {U I ι : Type} [AddCommGroup U]
  [Module ℝ U] [ShiftRightModule c.spectrum U] [FiniteDimensional ℝ U] [Finite ι] {Q : Mixture U} {q : Form U}

def Piece.HasBoundedSecondMoments (P : Piece c U) (Q : Mixture U) (X : L.Sub Unit) (e : ℝ) : Prop := ∃ k, ∀ b, shiftedSlopeSecondMoment P.vars P.probe Q (P.lower X b) (P.upper X b) k ≤ .ofReal e

theorem Piece.HasBoundedSecondMoments.mono {P : Piece c U} {X e e'} (h : P.HasBoundedSecondMoments Q X e) (l : e ≤ e') : P.HasBoundedSecondMoments Q X e' := h.imp fun _ h b => (h b).trans (ENNReal.ofReal_le_ofReal l)

theorem Piece.smallInstability_lo_and_hi {P : Piece c U} {k e} (h : shiftedSlopeSecondMoment P.vars P.probe Q P.lo P.hi k ≤ .ofReal e) : P.HasBoundedSecondMoments Q P.lo e ∧ P.HasBoundedSecondMoments Q P.hi e := by
  have z (A : L.Sub Unit) : shiftedSlopeSecondMoment P.vars P.probe Q A A k = 0 := SlopeInstability.pieceMeanSquareSlope_self
  constructor <;> exact ⟨k, by simpa [lower, upper, z]⟩

variable (c) in
theorem Ensemble.exists_refinement (sw : c.C.HasSwaps) (pos : Q.Positive (forms U)) (d : q.PosDef) (N : ℕ) : ∃ K ≥ 0,
    ∀ {W : Stage c U} {E : W.Cover} {S δ ε} (s : ∀ m, (E.member m).T → ℕ → L.Sub Unit) (e : ∀ m, (E.member m).T → ℝ), E.IsWeaklyRegularCover S (δ • q) → δ ^ 2 ≤ ε →
      (∀ m t, 0 ≤ e m t ∧ s m t 0 = (E.member m).lo t ∧ s m t N = (E.member m).hi t) →
      (∀ m t l, ((E.member m).own t).Fin (s m t l) ∧ s m t l ≤ s m t (l + 1) ∧ ((E.member m).own t).HasBoundedSecondMoments Q (s m t l) (e m t)) → ∑ m, E.weight m * ∑ t, e m t ≤ ε →
      ∃ R : ∀ m, (E.member m).Refinement N, (∀ m, (R m).step = s m) ∧ ∀ x, ∑ m, E.weight m * ∑ p, (R m).sq x p ≤ K * ε * q x ^ 2 := by
  obtain ⟨K, hK, split⟩ := Ensemble.split c U Unit sw pos d
  refine ⟨N * 2 * K, by positivity, fun {W E S δ ε} s e h le a b total => ?_⟩
  have k l := split .id E.toEnsemble (fun m t => s m t l) e h.fair h.low (fun m t => (b m t l).1) (fun m t => (a m t).1) (fun m t => (b m t l).2.2) total
    (fun x => (h.var x).trans (by rw [Form.smul_apply, mul_pow]; gcongr))
    fun x v => (h.disc x v).trans (by simp only [Form.smul_apply]; linarith [mul_le_mul_of_nonneg_right le (mul_nonneg (d.nonneg x) (d.nonneg v))])
  have between m t l x := (b m t l).1.sq_between (b m t (l + 1)).1 (b m t l).2.1 ((k l x).1 m t true) ((k (l + 1) x).1 m t false)
  refine ⟨fun m => ⟨s m, fun t l => (b m t l).1, fun t l => (b m t l).2.1, fun t => (a m t).2.1, fun t => (a m t).2.2, fun t l x => (between m t l x).1⟩,
    fun _ => rfl, fun x => le_trans ?_ ((sum_le_sum fun (l : Fin N) (_ : l ∈ univ) => add_le_add (k l x).2 (k (l + 1) x).2).trans_eq (by simp; ring))⟩
  simp only [← sum_add_distrib, ← mul_add]
  rw [sum_comm]; refine sum_le_sum fun m _ => ?_
  rw [← mul_sum, Fintype.sum_prod_type_right]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun l _ => sum_le_sum fun t _ => (between m t l x).2.trans ?_) (E.nonneg m)
  rw [Fintype.sum_bool]
  exact add_le_add (le_add_of_nonneg_right (Piece.sq_nonneg ..)) (le_add_of_nonneg_left (Piece.sq_nonneg ..))

def Grade.pad {α : Type*} (A B : α) (N : ℕ) (s : ℕ → α) : ℕ → α
  | 0 => A
  | l + 1 => if l ≤ N then s l else B

theorem Grade.pad_mem {α : Type*} {A B : α} {N} {s : ℕ → α} {p : α → Prop} (a : p A) (b : p B) (h : ∀ l, p (s l)) : ∀ l, p (pad A B N s l)
  | 0 => a
  | l + 1 => by rw [pad]; split <;> simp [*]

theorem Grade.pad_le {α : Type*} [Preorder α] {A B : α} {N} {s : ℕ → α} (m : Monotone s) (a : A ≤ s 0) (b : ∀ l, s l ≤ B) : ∀ l, pad A B N s l ≤ pad A B N s (l + 1)
  | 0 => by simpa [pad]
  | l + 1 => by simp only [pad]; split_ifs; exacts [m l.le_succ, b l, by omega, le_rfl]

structure Stage.Cover.Inherits {W W' : Stage c U} (E' : W'.Cover) (E : W.Cover) (r : ℝ) : Prop where
  size : E'.size = r * E.size
  regular : (∀ m, (E.member m).Regular) → ∀ m, (E'.member m).Regular
  moments {g} : E.Moments g → E'.Moments ((1 + r) • g)

theorem Stages.Chain.exists_cover {W : Stages c U I} (C : W.Chain) (sw : c.C.HasSwaps) (pos : Q.Positive (forms U)) (d : q.PosDef) (N : ℕ) (r : ℝ≥0) :
    ∃ δ > (0 : ℝ), ∀ {n} {E : (W n).Cover} {e : (W n).J → ℝ}, E.IsWeaklyRegularCover W.sites (δ • q) → (W n).sum e ≤ δ ^ 2 → (∀ j, 0 ≤ e j) →
      (∀ j l, C.step l n j = (W n j).lo ∨ C.step l n j = (W n j).hi ∨ (W n).weight j ≠ 0 ∧ (W n j).HasBoundedSecondMoments Q (C.step l n j) (e j)) →
      ∃ E' : (C.stage N r n).Cover, E'.IsWeaklyRegularCover W.sites q ∧ E'.Inherits E r ∧
        ∀ p, (E'.member (E'.index p).1).bot = (E.member (E.index p.1).1).bot ∧ (E'.member (E'.index p).1).top = (E.member (E.index p.1).1).top := by
  obtain ⟨K, hK, refine⟩ := Ensemble.exists_refinement c sw pos d (N + 2)
  obtain ⟨R, whole⟩ := exists_instability_le_variance c Q
  set A := R.eval fun x => q x ^ 2
  have hA : 0 ≤ A := R.eval_nonneg fun _ => sq_nonneg _
  obtain ⟨δ, hδ, small⟩ : ∃ δ > (0 : ℝ), r * (2 + 2 * (K * (A + 1))) * δ ^ 2 < 1 :=
    let ⟨t, p, l⟩ := exists_pos_mul_lt one_pos (r * (2 + 2 * (K * (A + 1)))); ⟨√t, Real.sqrt_pos.2 p, by rwa [Real.sq_sqrt p.le]⟩
  refine ⟨δ, hδ, fun {n E e} h total nonneg calm => ?_⟩
  let f := Function.extend E.index (fun j => if (W n).weight j = 0 then 0 else e j) 0
  let s := Function.extend E.index (fun j l => C.step l n j) fun p _ => (E.member p.1).lo p.2
  let V m t := R.eval fun x => (E.member m).var x t
  have hV m t : 0 ≤ V m t := R.eval_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
  have hf p : 0 ≤ f p := Function.extend_nonneg (fun j => ite_nonneg le_rfl (nonneg j)) le_rfl p
  have ends m t := Piece.smallInstability_lo_and_hi (P := (E.member m).own t) (e := V m t + f ⟨m, t⟩)
    ((whole ((E.member m).subq t) ((E.member m).memLp t) ((E.member m).chern t)).trans (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (hf _))))
  let good (p : Σ m, (E.member m).T) (X : L.Sub Unit) := ((E.member p.1).own p.2).Fin X ∧ On W.sites X ∧ ((E.member p.1).own p.2).HasBoundedSecondMoments Q X (V p.1 p.2 + f p)
  have lo p : good p ((E.member p.1).lo p.2) := ⟨((E.member p.1).own p.2).fin_lo, (h.on _).lo _, (ends ..).1⟩
  have hi p : good p ((E.member p.1).hi p.2) := ⟨((E.member p.1).own p.2).fin_hi, (h.on _).hi _, (ends ..).2⟩
  have hs p : Monotone (s p) ∧ ∀ l, good p (s p l) := by
    by_cases k : ∃ j, E.index j = p
    swap; · simp only [s, Function.extend_apply' _ _ _ k]; exact ⟨monotone_const, fun _ => lo p⟩
    obtain ⟨j, rfl⟩ := k
    simp only [s, E.index.injective.extend_apply]
    refine ⟨fun _ _ l => C.mono l n j, fun l => ?_⟩
    have a := (C.fin l).piece n j
    have b := calm j l
    rw [E.piece_eq j] at a b
    rcases b with b | b | ⟨z, b⟩
    · exact b ▸ lo _
    · exact b ▸ hi _
    · exact ⟨⟨⟨a.sh, a.bot_le, a.le_top⟩, a.fin⟩, (C.fin l).on n j, b.mono (by simp [f, E.index.injective.extend_apply, z, hV])⟩
  have all p := Grade.pad_mem (N := N) (lo p) (hi p) (hs p).2
  obtain ⟨T, step, sq⟩ := refine (ε := (A + 1) * δ ^ 2) (fun m t => Grade.pad ((E.member m).lo t) ((E.member m).hi t) N (s ⟨m, t⟩)) (fun m t => V m t + f ⟨m, t⟩) h
    (by nlinarith) (fun m t => ⟨add_nonneg (hV ..) (hf _), rfl, by simp [Grade.pad]⟩)
    (fun m t l => ⟨(all ⟨m, t⟩ l).1, Grade.pad_le (hs _).1 (by simpa using ((hs ⟨m, t⟩).2 0).1.bot_le) (fun l => by simpa using ((hs ⟨m, t⟩).2 l).1.le_top) l,
      (all ⟨m, t⟩ l).2.2⟩) (by
      simp only [sum_add_distrib, mul_add, add_mul, one_mul]
      refine add_le_add ?_ (le_of_eq_of_le ?_ total)
      · simp only [V, A, ← Mixture.eval_const_mul, ← Mixture.eval_fun_sum, ← Mixture.eval_mul_const]
        exact R.eval_mono fun x => (h.var x).trans_eq (by rw [Form.smul_apply]; ring)
      · simp only [mul_sum]
        refine (Fintype.sum_sigma fun p => E.weight p.1 * f p).symm.trans (Fintype.sum_of_injective _ E.index.injective _ _ (fun p k => ?_) fun j => ?_).symm
        · simp [f, Function.extend_apply' _ _ _ k]
        · simp only [f, E.index.injective.extend_apply]
          split_ifs with z; exacts [by simp [z], by rw [(E.weight_eq j).resolve_left z]])
  have bounds := E.toEnsemble.refine_le T r d sq
  have key j (l : ℕ) (k : l ≤ N) : (T (E.index j).1).step (E.index j).2 (l + 1) = C.step l n j := by simp [step, Grade.pad, k, s, E.index.injective.extend_apply]
  let E' : (C.stage N r n).Cover :=
    { toEnsemble := E.toEnsemble.refine T r
      index := ⟨fun p => ⟨(E.index p.1).1, (E.index p.1).2, p.2 + 1, by omega⟩, fun p p' k =>
        Prod.ext (E.index.injective (congrArg (fun a => (⟨a.1, a.2.1⟩ : Σ m, (E.member m).T)) k)) (Fin.ext (Nat.succ_injective (congrArg (·.2.2.1) k)))⟩
      piece_eq p := by
        have k := E.piece_eq p.1
        have ext {P P' : Piece c U} : P.vars = P'.vars → P.probe = P'.probe → P.lo = P'.lo → P.hi = P'.hi → P.form = P'.form → P = P' := by
          cases P; cases P'; simp +contextual
        exact ext (congrArg Piece.vars k :) (congrArg Piece.probe k :) (key p.1 p.2 p.2.2.le).symm (key p.1 _ p.2.2).symm rfl
      weight_eq p := (E.weight_eq p.1).imp (mul_eq_zero_of_right _) (congrArg _) }
  have p₁ : 0 ≤ r * δ ^ 2 := by positivity
  have p₂ : 0 ≤ r * (K * (A + 1)) * δ ^ 2 := by positivity
  refine ⟨E', ⟨⟨fun x => (bounds x x).1.trans ?_, fun x v => (bounds x v).2.1.trans ?_⟩, h.fair, fun m => ?_, fun x => ?_, h.low⟩, ⟨E.size_refine T r,
    fun k m => ⟨(k m).1, (k m).2⟩, fun ⟨g, k⟩ => ⟨g, fun x => ?_⟩⟩, fun _ => ⟨rfl, rfl⟩⟩
  · linear_combination q x ^ 2 * (small.le + 2 * p₁ + p₂)
  · grw [h.disc x v]; simp only [Form.smul_apply]
    linarith [mul_le_mul_of_nonneg_right (by linarith : r * (1 + K * (A + 1)) * δ ^ 2 ≤ 1) (mul_nonneg (d.nonneg x) (d.nonneg v))]
  · have on t l : On W.sites ((T m).step t l) := step m ▸ (all ⟨m, t⟩ l).2.1
    exact ⟨(h.on m).1, (h.on m).2, (h.on m).3, fun _ => on .., fun _ => on ..⟩
  · have a := (E'.sum_index_le (fun m p => (T m).member.size p * (T m).mean p x ^ 2) fun m p => mul_nonneg ((T m).size_nonneg p) (sq_nonneg _)).trans (bounds x x).2.2
    have b := (C.sum_size_le N r n fun j => sq_nonneg ((W n j).form x - E.chern j x)).trans (mul_le_mul_of_nonneg_left (h.centre x) r.2)
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left (add_le_add a b) zero_le_two).trans (by rw [Form.smul_apply]; linear_combination q x ^ 2 * small.le))
    rw [← Stage.sum_add, ← Stage.sum_const_mul]
    have k {s : ℝ} (p : 0 ≤ s) (a b c : ℝ) : s * (a - (b + c)) ^ 2 ≤ 2 * (s * c ^ 2 + s * (a - b) ^ 2) := by linarith [mul_nonneg p (sq_nonneg (a - b + c))]
    exact Stage.sum_le _ fun p => (k (Piece.size_nonneg _) _ _ _).trans_eq (by rw [congrArg Piece.size (E'.piece_eq p)]; rfl)
  · refine (C.sum_size_le N r n (f := fun j => ((W n j).form x - g (E.index j).1 x) ^ 4) fun _ => by positivity).trans ?_
    grw [k x, Form.smul_apply, mul_pow]; gcongr
    exact (le_add_of_nonneg_left zero_le_one).trans (le_self_pow₀ (by simp) four_ne_zero)

end GaussianFoundations.Points.Construction.Flat

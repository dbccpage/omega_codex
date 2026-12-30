import Gln.GaussianModel.LanglandsGroup.PrimeDivisors.DivisorImage
import Gln.GaussianModel.Foundations.Motives.Crossings.Main

namespace LanglandsGroupTheory.Primes
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Places GaussianFoundations.Sheaf GaussianFoundations.Graphs Lin.Sub Filter Topology MeasureTheory Set

variable {L K : Lin} [World L] [Sheaves L] [Places L] [World K] [Sheaves K] [Places K] {Z : Flow} {P : Class L} {O : (Z → L.Sub Unit) → Prop}
  {p : Nat.Primes} {C : Set Z} {J : L.Place → ℝ} {J' : K.Place → ℝ} {ε δ : ℝ} {X Y : ℝ → L.Sub Unit}

theorem steady_mono {ℓ} (s : Crossings.Steady J ℓ δ X Y) (l : δ ≤ ε) : Crossings.Steady J ℓ ε X Y :=
  ⟨s.bdl, s.sup_eq, s.ht_lt.trans_le (by gcongr; exact sub_nonneg.2 (rk_le_one _)), s.crosses, fun h => s.apart (l.trans <| h ·)⟩

theorem steady_map (s : Crossings.Steady J (Real.log p) ε X Y) (e : PartialRankEmbedding P K) (x : ∀ t, P (X t)) (y : ∀ t, P (Y t))
    (heights : ∀ {X : L.Sub Unit}, P X → Bdl X → Bdl (e X) ∧ ht (e X) = ht X)
    (h : ∀ {X Y : L.Sub Unit}, P X → P Y → Bdl X → Bdl Y → ∀ {t : ℝ}, 0 ≤ t → excMod (t • J') (e X) (e Y) = excMod (t • J) X Y) :
    Crossings.Steady J' (Real.log p) ε (fun t => e (X t)) fun t => e (Y t) where
  bdl t := ⟨(heights (x t) (s.bdl t).1).1, (heights (y t) (s.bdl t).2).1⟩
  sup_eq := by simp [← e.map_sup (x 0) (y 0), s.sup_eq]
  ht_lt := by
    rw [← e.map_inf (x 0) (y 0), (heights (x 0) (s.bdl 0).1).2, (heights (y 0) (s.bdl 0).2).2,
      (heights (P.inf (x 0) (y 0)) (Bdl.inf (s.bdl 0).1 (s.bdl 0).2)).2, e.rk_eq (y 0)]
    exact s.ht_lt
  crosses t := (h (x t) (y t) (s.bdl t).1 (s.bdl t).2 (by positivity)).trans (s.crosses t)
  apart {t} far := by simpa [s.apart far, y] using h (y t) (y 0) (s.bdl t).2 (s.bdl 0).2 zero_le_one

variable (P O p C J) in
structure IsEven : Prop extends DegreeOne J where
  isOver ⦃t : ℝ⦄ : 0 ≤ t → Over P (t • J)
  steady : ∀ ε > 0, ∃ X Y, O (X <| Z.pos ·) ∧ O (Y <| Z.pos ·) ∧ Crossings.Steady J (Real.log p) ε X Y
  sigmaCompact : IsSigmaCompact Cᶜ
  periods : ∃ B : ℕ → Z → L.Sub Unit, (∀ n, O (B n)) ∧ (∀ n, Continuous (B n)) ∧ (∀ n u, Bdl (B n u)) ∧
    ∀ᵐ v, 0 < J v → ∀ u, (∀ n, val v (B n u) = val v (B n 1)) → u ∈ C

structure IsAut (e : Emb L L) : Prop where
  heights {X : L.Sub Unit} : Bdl X → Bdl (e X) ∧ ht (e X) = ht X
  excAt_eq {X Y : L.Sub Unit} : Bdl X → Bdl Y → ∀ v a, excessAtDepth (e X) (e Y) v a = excessAtDepth X Y v a

theorem IsAut.dist_val {e : Emb L L} (h : IsAut e) {X Y : L.Sub Unit} (x : Bdl X) (y : Bdl Y) (v : L.Place) :
    dist (val v (e X)) (val v (e Y)) = dist (val v X) (val v Y) := by
  refine congrFun (((continuous_dist_val ..).ae_eq_iff_eq volume (continuous_dist_val X Y)).1 ?_) v
  filter_upwards [ae_excAt_zero X Y, ae_excAt_zero Y X, ae_excAt_zero (e X) (e Y), ae_excAt_zero (e Y) (e X)] with v a b c d
  rw [dist_eq_excess_add_excess, dist_eq_excess_add_excess, ← a, ← b, ← c, ← d, h.excAt_eq x y, h.excAt_eq y x]

namespace IsEven
variable (h : IsEven P O p C J)
include h

theorem map {M : SubField L} {j : PartialFieldEmb M K} {Q : Class K} {O' : (Z → K.Sub Unit) → Prop} (i : IsImage j J J')
    (m : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, P X → M X ∧ Q (j X)) (o : ∀ {A}, O A → (∀ u, M (A u)) ∧ O' (j <| A ·)) : IsEven Q O' p C J' where
  toDegreeOne := i.target
  isOver _ l := i.isOver m l (h.isOver l)
  steady ε e := have ⟨X, Y, x, y, s⟩ := h.steady ε e
    ⟨(j <| X ·), (j <| Y ·), (o x).2, (o y).2, steady_map s j.toPartialRankEmbedding (by simpa using (o x).1 <| Z.real ·) (by simpa using (o y).1 <| Z.real ·)
      (i.heights ·) i.excMod_eq⟩
  sigmaCompact := h.sigmaCompact
  periods := have ⟨B, m, c, b, ae⟩ := h.periods
    ⟨_, fun n => (o (m n)).2, fun n => j.continuous (o (m n)).1 (c n), fun n u => (i.heights ((o (m n)).1 u) (b n u)).1,
      i.ae_mem (fun n u => ⟨(o (m n)).1 u, b n u⟩) c h.sigmaCompact ae⟩

theorem eventually {T : Type*} {l : Filter T} [CountableInterFilter l] {Q : T → Class L} {O' : T → (Z → L.Sub Unit) → Prop}
    (m : ∀ {J}, Over P J → ∀ᶠ s in l, Over (Q s) J)
    (o : ∀ {α : Type} [Countable α] (B : α → Z → L.Sub Unit), (∀ n, O (B n)) → ∃ e : Emb L L, IsAut e ∧ ∀ n, ∀ᶠ s in l, O' s (e <| B n ·)) :
    ∀ᶠ s in l, IsEven (Q s) (O' s) p C J := by
  have steady (n : ℕ) : ∀ᶠ s in l, ∃ X Y, O' s (X <| Z.pos ·) ∧ O' s (Y <| Z.pos ·) ∧ Crossings.Steady J (Real.log p) (1 / (n + 1)) X Y := by
    obtain ⟨X, Y, x, y, s⟩ := h.steady (1 / (n + 1)) (by positivity)
    obtain ⟨e, a, m⟩ := o (cond · (X <| Z.pos ·) (Y <| Z.pos ·)) (Bool.rec y x)
    filter_upwards [m true, m false] with _ x y
    exact ⟨(e <| X ·), (e <| Y ·), x, y, steady_map s (e.toPartialRankEmbedding ⊤) (fun _ => trivial) (fun _ => trivial) (fun _ => a.heights)
      fun _ _ x y _ _ => by simp [excMod, excessUpToDepth, a.excAt_eq x y]⟩
  obtain ⟨B, k, c, b, ae⟩ := h.periods
  obtain ⟨e, a, k⟩ := o B k
  filter_upwards [eventually_countable_forall.2 fun q : ℚ => m (h.isOver (abs_nonneg (q : ℝ))), eventually_countable_forall.2 steady,
    eventually_countable_forall.2 k] with s rat steady k
  refine ⟨h.1, fun _ => .of_rat h.nonneg rat, fun ε pos => ?_, h.sigmaCompact, _, k, fun n => e.continuous.comp (c n), fun n u => (a.heights (b n u)).1, ?_⟩
  · obtain ⟨n, lt⟩ := exists_nat_one_div_lt pos
    obtain ⟨X, Y, x, y, s⟩ := steady n
    exact ⟨X, Y, x, y, steady_mono s lt.le⟩
  · exact ae.mono fun v h pos u k => h pos u fun n => by rw [← dist_eq_zero, ← a.dist_val (b ..) (b ..), k, dist_self]

end IsEven

def Translates (P : Class L) (ρ : Z → L.Sub Unit → L.Sub Unit) (A : Z → L.Sub Unit) : Prop := P (A 1) ∧ ∀ u, ρ u (A 1) = A u

theorem isEven_ord (c : Curve L Z) [Crossings.Arith c] {v₀ : L.Place} (l : Z.HasLength (c.stab v₀) (Real.log p)) :
    IsEven c.Alg (Translates c.Alg (c.tr · ·)) p {u | Z.pos u = Real.log p → u ∈ Cross.classes (c.stab v₀) (Real.log p)} (c.ord p) where
  nonneg := c.ord_nonneg p
  integral := c.integral_ord p
  isOver _ l := Over.mono c.reg_le_alg (c.regular_ord p l)
  steady ε e := by
    obtain ⟨w, ψ, α, a, b, -, -, s⟩ := c.exists_steady p e
    have tr {ψ : ℝ → ℝ} (o : Rules.IsOpenProfile (ψ ∘ Z.pos)) : Translates c.Alg (c.tr · ·) fun u => c.kernel w fun z => ψ (Z.pos z - Z.pos u) :=
      ⟨(c.factor w).alg_K _, fun u => by
        simp only [Z.pos_one, sub_zero]
        exact ((c.factor w).tr_K o.profile u).trans (congrArg _ (funext fun z => by simp [Flow.shift, sub_eq_add_neg]))⟩
    exact ⟨_, _, tr a, tr b, s⟩
  sigmaCompact := by
    have : IsLocallyClosed {u | Z.pos u = Real.log p → u ∈ Cross.classes (c.stab v₀) (Real.log p)}ᶜ :=
      ⟨_, _, (Cross.isCompact_classes (c.isClosed_stab v₀) (Real.log p)).isClosed.isOpen_compl, (Crossings.isCompact_level (Real.log p)).isClosed,
        by ext; simp [and_comm]⟩
    have := this.locallyCompactSpace
    exact isSigmaCompact_iff_sigmaCompactSpace.2 inferInstance
  periods := by
    choose B δ m _ pos near _ using fun n : ℕ => c.exists_near_recurrence (show (0 : ℝ) < 1 / (n + 1) by positivity)
    refine ⟨fun n u => c.tr u (B n), fun n => by simp [Translates, c.alg_of_expr (m n)], by fun_prop, fun n u => c.isBundle_of_expr (c.expr_tr u (m n)), ?_⟩
    filter_upwards [Crossings.ae_over c p, Crossings.ae_conj_period l one_ne_zero] with v above conj q u h
    simpa using conj (above q) u ((c.isClosed_stab v).closure_subset (Metric.mem_closure_iff.2 fun r pr =>
      have ⟨n, lt⟩ := exists_nat_one_div_lt pr
      (near n v 1 u (by simpa [h n] using (pos n).le)).imp fun _ => .imp_right fun d => by simpa [dist_comm] using d.trans lt))

end LanglandsGroupTheory.Primes

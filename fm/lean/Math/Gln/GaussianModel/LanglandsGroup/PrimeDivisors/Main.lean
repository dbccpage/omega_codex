import Gln.GaussianModel.LanglandsGroup.PrimeDivisors.SmallFields

namespace LanglandsGroupTheory.Primes
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places Filter MeasureTheory
open SteinbergRankThree (SmallField)

variable {L D : Lin} [World L] [Integers.Large L] [Sheaves L] [Places L] [World D] [Sheaves D] [Places D] {Θ : Integers.Theta L} {Z Y : Flow}
  {N : Cover Θ Z} {𝔽 : SmallField N} {p : Nat.Primes} {J : L.Place → ℝ} (H : Host 𝔽)

theorem IsPrime.exists_image (h : IsPrime N p 𝔽.field J) {M : Cover H.Θ Y} (R : Realisation M D) [MovingDivisors R.curve] [Graphs R.curve]
    [GraphBoxes R.curve] : ∃ J', IsImage (R.ext.toFieldEmbedding.compPartialFieldEmb H.emb) J J' ∧ J' =ᵐ[volume] R.curve.ord p := by
  obtain ⟨C, -, h⟩ := h
  have := arith R
  let j := R.ext.toFieldEmbedding.compPartialFieldEmb H.emb
  obtain ⟨J', i⟩ := Primes.exists_image (j := j) (fun _ _ _ m b => have k := H.heights m b; ⟨R.ext.bdl_iff.2 k.1, (R.ext.ht_eq k.1).trans k.2⟩)
    𝔽.packings 𝔽.swaps h.1 h.isOver
  refine ⟨J', i, R.curve.ord_eq i.target.nonneg i.target.integral fun ε e => ?_⟩
  have along {X : ℝ → L.Sub Unit} (h : Translates 𝔽.field.toClass (N.act · ·) (X <| Z.pos ·)) :
      (∀ t, 𝔽.field (X t)) ∧ R.curve.Alg (j (X 0)) ∧ ∀ u, R.curve.tr u (j (X 0)) = j (X (Y.pos u)) := by
    obtain ⟨x, t⟩ : 𝔽.field (X 0) ∧ ∀ u, N.act u (X 0) = X (Z.pos u) := by simpa only [Translates, Z.pos_one] using h
    have act u : H.N.act u (H.emb (X 0)) = H.emb (X (H.Z.pos u)) := by rw [H.contains.act u x, t, H.contains.pos]
    have k : H.Θ.field (H.emb (X 0)) := H.N.fixed (H.contains.mem x) fun g e => by rw [act, e]
    refine ⟨fun s => by simpa [t] using 𝔽.act_mem (Z.real s) x, R.alg (M.le k), fun u => (R.tr_ext (M.le k) u).trans (congrArg (R.ext ·) ?_)⟩
    rw [M.apply_eq H.N.toAbove (u' := H.Z.real (Y.pos u)) (by simp) k, act, Flow.pos_real]
  obtain ⟨A, B, a, b, s⟩ := h.steady ε e
  replace a := along a
  replace b := along b
  exact ⟨(j <| A ·), (j <| B ·), a.2.1, b.2.1, fun u => ⟨a.2.2 u, b.2.2 u⟩, steady_map s j.toPartialRankEmbedding a.1 b.1 (i.heights ·) i.excMod_eq⟩

theorem definesPrimes (h : ∀ p, ∃ J, IsPrime N p 𝔽.field J) : DefinesPrimes H.Θ H.emb.range := fun Y M D _ _ _ R _ _ _ p t l => by
  obtain ⟨J, h⟩ := h p
  obtain ⟨J', i, e⟩ := h.exists_image H R
  obtain ⟨_, -, h⟩ := h
  exact (i.isOver (Q := (H.emb.range.image R.ext.toFieldEmbedding).toClass) (fun _ _ X m => ⟨m, _, ⟨X, m, rfl⟩, rfl⟩) l (h.isOver l)).imp fun _ =>
    .imp_right (·.congr (e.const_smul t))

theorem IsPrime.exists_frobenius (h : IsPrime N p 𝔽.field J) : ∃ z, IsFrobenius H.N p z ∧ IsFrobenius N p (H.hom z) := by
  obtain ⟨D, _, _, _, ⟨R⟩⟩ := CoversAreCurves.out H.N
  have := arith R
  obtain ⟨J', i, e⟩ := h.exists_image H R
  obtain ⟨C, frob, h⟩ := h
  obtain ⟨B, m, c, b, ae⟩ := h.periods
  obtain ⟨v, pos, e, above, k⟩ := ((Crossings.frequently_ord R.curve p).and_eventually (e.and ((Crossings.ae_over R.curve p).and
    (i.ae_mem (fun n u => ⟨(m n).2 u ▸ 𝔽.act_mem u (m n).1, b n u⟩) c h.sigmaCompact ae)))).exists
  have l := (above pos).length
  obtain ⟨z, s, q⟩ := l.mem
  refine ⟨z, isFrobenius_of_stab R l s q, frob _ (k (e ▸ pos) _ fun n => ?_) ((H.contains.pos z).trans q)⟩
  have := Motives.GaloisCurveConstruction.stab_val R s _ _ (H.contains.mem (m n).1)
  rw [H.contains.act z (m n).1] at this
  exact (m n).2 (H.hom z) ▸ this

instance : KeepsPrimes where
  out {L _ _ Θ Z N} _ _ := by
    choose J h using exists_isPrime N
    filter_upwards [eventually_countable_forall.2 fun p => (h p).eventually] with 𝔽 h H
    exact ⟨definesPrimes H fun p => ⟨_, h p⟩, .of_exists H.contains.pos (.of_forall fun p => (h p).exists_frobenius H)⟩

end LanglandsGroupTheory.Primes

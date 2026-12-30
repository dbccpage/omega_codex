import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Matrices.Main
import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Copies.Dense.Intersections
import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Copies.Dense.TwistedValues

namespace SteinbergRankThree.Descent

open GaussianFoundations GaussianFoundations.Galois Maass Hodge Filter Topology Copy

variable {G : HaarGroup} {A : Base G} {F : A.Over} {𝓕 : Family F.V} {S U : Set Site}

structure Copy.Probes (B : A.Over) (Y : B.Ω.Sub Unit) (S : Set Site) (P : ℕ → Set Site) (C : ℕ → B.k.Sub Unit) : Prop where
  mem : B.v.field Y
  pos : 0 < exc ⊤ Y
  «on» : On S Y
  on_C (n) : On (S ∪ P n) (C n)
  countable : S.Countable
  countable_P (n) : (P n).Countable
  pairwise : Pairwise (Function.onFun Disjoint P)
  disjoint (n) : Disjoint (P n) S
  probe (n) : ∃ O K, A.v.field K ∧ Probe A.v.const (P n) (2⁻¹ ^ n) O K ∧ letI φ := B.incl.fn.emb
    φ O ≤ B.const (C n) ∧ Sections (2⁻¹ ^ n) (φ O) (φ K) Y (B.const (C n))

theorem Copy.Spot.IsSupportedOn₃.off {L : Lin} [Tensor L] {d : Spot L} {P} (h : d.IsSupportedOn₃ U) (j : Disjoint P U) : d.IsSupportedOn₃ Pᶜ :=
  ⟨GaussianFoundations.On.compl h.1 j, GaussianFoundations.On.compl h.2.1 j, GaussianFoundations.On.compl h.2.2 j⟩

namespace Base.Twist

variable (t : Twist F 𝓕)

theorem flatCopy_of_dense {d : ℕ → Spot F.k} {R P : Set Site} {Q : ℕ → Set Site} {X : ℕ → ℕ → F.k.Sub Unit} (h : ∀ ε > 0, ∀ᶠ n in 𝓕.𝒰, (d n).Sparse F.base.range S ε)
    (u : ∀ n, (d n).IsSupportedOn₃ U) (r : Disjoint R U) (p : Disjoint P U) (s : (S ∪ R).Countable) (inf : R.Infinite) (c : P.Countable) (inf' : P.Infinite)
    (j : Disjoint (S ∪ R) P)
    (x : ∀ k, IsDense 𝓕.𝒰 F.base.range d (X k)) (sub : ∀ k, Q k ⊆ P) (o : ∀ k n, On (S ∪ R ∪ Q k) (X k n)) (j₀) :
    ∃ φ : FlatCopy (SitedFieldEmbedding.uprod 𝓕.𝒰 t.emb) (S ∪ R) P (fun k => ulim 𝓕.𝒰 (X k)) j₀, ∀ k, On (S ∪ R ∪ Q k) (φ.copy k) := by
  apply Descent.exists_flatCopy 𝓕.𝒰 t.emb X (s := s) (inf := inf.mono Set.subset_union_right) (p := c) (inf' := inf')
    (d := j) (sub := sub) (o := o)
  intro f ε e
  filter_upwards [h ε e, f.eventually_all.2 fun k _ => x k ε e] with n h x
  obtain ⟨σ, k⟩ := Spot.Sparse.exists_spread (d := d n) (S := S ∪ R) { h with on_Q := Set.compl_union .. ▸ On.inter h.on_Q ((u n).off r).1 }
    ((u n).off p)
  rw [t.range_emb]
  exact ⟨σ, k _ (Class.top _) ⟨_, h.mem, h.top⟩, fun i m => k _ (On.mono (o i n) (Set.union_subset_union_right _ (sub i))) (x i m)⟩

theorem exists_hull_eq_hull_pad_mul {Y : t.lim.Ω.Sub Unit} {Z : ℕ → F.Ω.Sub Unit} (y : t.lim.v.field Y) (z : ∀ n, F.v.field (Z n))
    (e : t.terms Y = ulim 𝓕.𝒰 Z) (s : S.Countable) (o : ∀ n, On S (Z n))
    (h : ∀ ε > 0, ∀ᶠ n in 𝓕.𝒰, ∃ d : Spread F.consts S ∅ ε, F.v.const d.Q ∧ F.v.const d.map.graph ∧ d.Dense F.consts ⊤ ∧ d.Dense F.fns (Z n))
    {T α} (f : t.lim.v.tower.Fits T α) (pos : 0 < exc ⊤ Y) : ∃ W S P C, Probes t.lim W S P C ∧
      (∀ j₀, ∃ φ : FlatCopy (SitedFieldEmbedding.uprod 𝓕.𝒰 t.emb) S (⋃ n, P n) C j₀, ∀ n, On (S ∪ P n) (φ.copy n)) ∧ ∀ M : Sys t.lim.Ω, M.Over t.lim.v.const ⊤ → ∀ Λ ≥ 0,
        (sys ⊤ W * M).hull t.lim.v.const Λ = (t.lim.v.pad T α * sys ⊤ Y * M).hull t.lim.v.const Λ := by
  obtain ⟨d, h⟩ := exists_diagonal_pos (fun ε e => (h ε e).mono fun n ⟨d, a, b, c, e⟩ => exists_spot d a b c e (o n))
    fun l ⟨s, W, w, h⟩ => ⟨s.mono l, W, w, h.trans (mul_le_mul_of_nonneg_right l (rk_nonneg _))⟩
  obtain ⟨U, u, su, od⟩ : ∃ U : Set Site, U.Countable ∧ S ⊆ U ∧ ∀ n, (d n).IsSupportedOn₃ U := Site.exists_large <| (Site.eventually_subset s).and <|
    eventually_countable_forall.2 fun n => (eventually_on _).and ((eventually_on _).and (eventually_on _))
  obtain ⟨R, _, K, r, dr, inf, _, k, _, _, ok, _, ρ, eq⟩ := exists_pad t.lim f u
  have oy : On S Y := on_of_emb t.terms y (e ▸ on_ultralimit (.of_forall o))
  have ok' := t.lim.incl.fn.emb.on k ok
  have off := On.compl oy (dr.mono_right su)
  have w := Class.sup _ y (t.lim.incl.fn.field k)
  have ow := Class.sup _ (On.inl oy) (On.inr ok')
  have pw : 0 < exc ⊤ (Y ⊔ t.lim.incl.fn.emb K) := by
    rw [exc_sup_eq_mul (Class.top _) off ok', (excess_top_fn_emb _ t.lim.incl k).trans ρ]
    exact mul_pos (mul_pos T.unit_pos (Divisor.area_pos.2 f.ne_zero)) pos
  have sub := Set.union_subset_union_left R su
  obtain ⟨P, dj, H⟩ := exists_disjoint_seq (u.union r) fun n V v l => exists_countable_disjoint_site_set t.lim w pw v (On.mono ow (sub.trans l)) (ε := 2⁻¹ ^ n)
    (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
  choose p dp inf' O L l probe H using H
  replace H n := H n _ (by
    rw [sup_assoc, ← t.lim.incl.fn.emb.map_sup k (l n)]
    exact t.hasValues y z e o h (fun i => (od i).off (dr.union_left ((dp n).mono_right Set.subset_union_left))) (Class.sup _ k (l n))
      (Class.sup _ (On.inl ok) (On.inr (probe n).on_K)))
  simp only [Set.exists_mem_image, ← Set.union_assoc] at H
  choose X x H using H
  have du := Set.disjoint_iUnion_left.2 dp
  refine ⟨_, S ∪ R, P, fun n => ulim 𝓕.𝒰 (X n), ⟨w, pw, ow, fun n => on_ultralimit (.of_forall (x n).2), s.union r, p, dj, fun n => (dp n).mono_right sub,
    fun n => ⟨_, _, l n, probe n, H n⟩⟩, t.flatCopy_of_dense (fun ε e => (h ε e).mono fun _ => And.left) od dr (du.mono_right Set.subset_union_left)
      (s.union r) inf (Set.countable_iUnion p) ((inf' 0).mono (Set.subset_iUnion P 0)) (du.mono_right sub).symm (fun n => (x n).1)
      (Set.subset_iUnion P) fun n => (x n).2, fun M m Λ q => ?_⟩
  rw [mul_assoc, ← eq _ (.mul (Sys.over_sys.2 ⟨Class.top _, trivial, pos⟩) m) Λ q, ← mul_assoc, Maass.sys_mul (Class.top _) ok' (Class.top _) off,
    inf_idem, sup_comm]

end Base.Twist

end SteinbergRankThree.Descent

import Gln.GaussianModel.Ramanujan.Lattice.Plucker

noncomputable section

namespace RamanujanBound

open Submodule Module Minors Pair RamanujanBound.Lat

variable {F : Local} {k : Type} [Field k] [IsAlgClosed k] [Algebra F.𝔽 k] {n d a b : ℕ} {z w : Pair F k n}

theorem Pair.Near.level_inf (h : z.Near w) (M : Lat F.O F.K n) :
    (w.lower ⊓ M.extend k).level ≤ (z.lower ⊓ M.extend k).level ∧ (w.upper ⊓ M.extend k).level ≤ (z.upper ⊓ M.extend k).level := by
  by_cases l : w.upper ⊓ M.extend k ≤ w.lower
  · obtain ⟨A, e⟩ := exists_extend (L := w.upper ⊓ M.extend k) <|
      le_inf (((map_le_map _).2 l).trans w.frob_le) (((map_le_map _).2 inf_le_right).trans (frob_extend M).le)
    have := le_inf (e ▸ (h.between ⟨e ▸ l, w.between.2⟩).1) inf_le_right
    exact ⟨level_mono ((inf_le_inf_right _ w.le).trans this), level_mono (this.trans (inf_le_inf_right _ z.le))⟩
  · have u := (sup_eq_of_level w.le inf_le_left (by simp) l).ge.trans (sup_le_sup_left inf_le_right _)
    obtain ⟨B, e⟩ := exists_extend (L := w.lower ⊔ M.extend k) <| by
      rw [frob, Lat.map_sup]; exact sup_le (w.frob_le.trans u) (le_sup_of_le_right (frob_extend M).le)
    have := sup_le (e ▸ (h.between ⟨w.between.1, e ▸ u⟩).2) le_sup_right
    have p := level_mono ((sup_le_sup_right z.le _).trans this)
    have q := level_mono (this.trans (sup_le_sup_right w.le _))
    simp only [eq_sub_of_add_eq (level_sup_add_inf ..), level_lower, level_upper] at p q
    omega

namespace Plucker

variable (k) in
abbrev ext (W : Set (Fin n → F.𝔽)) : Submodule k (Fin n → k) := span k ((algebraMap F.𝔽 k ∘ ·) '' W)

variable {W : Set (Fin n → F.𝔽)} {U V : Submodule k (Fin n → k)} {v : Fin d → Fin n → k} {g : GL (Fin n) F.K}

theorem ext_span : ext k (span F.𝔽 W : Set (Fin n → F.𝔽)) = ext k W := by
  change span k ((span F.𝔽 W).map ((Algebra.linearMap F.𝔽 k).compLeft (Fin n)) : Set (Fin n → k)) = _
  rw [map_span, span_span_of_tower]; rfl

theorem exists_complement {Y} (l : W ⊆ Y) (h : Disjoint U (ext k W)) : ∃ X, W ⊆ X ∧ X ⊆ Y ∧ Disjoint U (ext k X) ∧ ext k Y ≤ U ⊔ ext k X := by
  obtain ⟨X, p, ⟨q, h⟩, m⟩ := Finite.exists_le_maximal (p := fun X => X ⊆ Y ∧ Disjoint U (ext k X)) ⟨l, h⟩
  refine ⟨X, p, q, h, span_le.2 (Set.image_subset_iff.2 fun y i => by_contra fun n => n (mem_sup_right (subset_span ⟨y, ?_, rfl⟩)))⟩
  refine m ⟨Set.insert_subset i q, ?_⟩ (Set.subset_insert ..) (.inl rfl)
  rw [ext, Set.image_insert_eq, span_insert, sup_comm]
  exact h.disjoint_sup_right_of_disjoint_sup_left (disjoint_span_singleton_of_notMem n)

theorem exists_alt (i : LinearIndependent k v) (W : Set (Fin n → F.𝔽)) : ∃ (X : _) (P : Alt k n d),
    (Disjoint (span k (.range v)) (ext k W) → W ⊆ X) ∧ Disjoint (span k (.range v)) (ext k X) ∧
      ∀ w, LinearIndependent k w → (P w ≠ 0 ↔ Disjoint (span k (.range w)) (ext k X)) := by
  wlog h : Disjoint (span k (.range v)) (ext k W) generalizing W
  · exact (this ∅ (by simp [ext])).imp fun _ => .imp fun _ => .imp_left fun _ d => (h d).elim
  obtain ⟨X, l, -, h, t⟩ := exists_complement W.subset_univ h
  replace t : ⊤ ≤ span k (.range v) ⊔ ext k X := le_trans ((Pi.basisFun k (Fin n)).span_eq.ge.trans
    (span_mono (Set.range_subset_iff.2 fun i => by exact ⟨Pi.single i 1, trivial, by ext; simp [Pi.single_apply]⟩))) t
  let b := Basis.mk (i.map (f := (ext k X).mkQ) (by simpa)) (by rwa [Set.range_comp, span_image, top_le_iff, map_mkQ_eq_top, sup_comm, eq_top_iff])
  refine ⟨X, b.det.compLinearMap (mkQ _), fun _ => l, h, fun w j => ?_⟩
  rw [← isUnit_iff_ne_zero, AlternatingMap.compLinearMap_apply, ← b.is_basis_iff_det]
  refine ⟨fun h => by simpa using range_ker_disjoint (f := (ext k X).mkQ) (v := w) h.1, fun h => ?_⟩
  have := j.map (f := (ext k X).mkQ) (by simpa)
  exact ⟨this, this.span_eq_top_of_card_eq_finrank' (finrank_eq_card_basis b).symm⟩

theorem disjoint_of_level (h : Disjoint U (ext k W))
    (l : ∀ M : Lat F.O F.K n, (.ofSub _ (F.extendGL k g) V ⊓ M.extend k).level ≤ (.ofSub _ (F.extendGL k g) U ⊓ M.extend k).level) :
    Disjoint V (ext k W) := by
  have := l (.ofSub _ g (span F.𝔽 W))
  rw [extend_ofSub, ← ext, ext_span, ← ofSub_inf, ← ofSub_inf, h.eq_bot] at this
  exact disjoint_iff.2 (ofSub_inj.1 (eq_of_level_le (ofSub_le_ofSub.2 bot_le) this)).symm

end Plucker

open Plucker in
theorem Pair.exists_boundary (l : a < b) (l' : b < F.q * a) (z : Pair F k n) : ∃ (e : ℕ) (f : Marked F k n → k),
    IsForm {w | w.LiesOnComponent₂ z.top} (F.p ^ e * a) (F.p ^ e * b) f ∧ ∀ m, m.pair.Near z → (f m ≠ 0 ↔ z.Near m.pair) := by
  obtain ⟨g, top⟩ := MulAction.exists_smul_eq (GL (Fin n) F.K) (std ..) z.top
  have o := top ▸ z.on_top
  obtain ⟨d, lev⟩ := Int.le.dest (Finset.mem_Icc.1 o.level_mem).2
  obtain ⟨⟨t, rfl⟩, r, _⟩ := And.intro (Nat.exists_eq_add_of_lt l) (Nat.exists_eq_add_of_lt l')
  have sum : a + (r + 1) + (t + 1) = F.q * a := by omega
  obtain ⟨v, w, lo, up⟩ := exists_bases lev o
  choose X P x x' p using exists_alt (F := F) (independent_lower lev lo)
  choose Y Q y y' q using exists_alt (F := F) (independent_upper lev up)
  have _ := Fintype.ofFinite (Set (Fin n → F.𝔽))
  have form W := isForm_basic lev sum (P := fun _ => P W) (Q := fun _ => Q W)
  obtain ⟨j, e⟩ := exists_add_of_le (Nat.lt_pow_self (n := Fintype.card (Set (Fin n → F.𝔽))) F.p_prime.one_lt).le
  refine ⟨Fintype.card (Set (Fin n → F.𝔽)), _, top ▸ ((IsForm.prod (I := .univ) form).mul ((form ∅).pow j)).of_eq
    (by simp [e, add_mul]) (by simp [e, add_mul, add_assoc]), fun m near => ?_⟩
  obtain ⟨v', w', lo', up'⟩ := exists_bases lev (near.between o)
  obtain ⟨κ, ne, h⟩ := basic_eq lev sum (near.between o) lo' up'
  trans ∀ W, Disjoint (span k (.range v')) (ext k (X W)) ∧ Disjoint (span k (.range w')) (ext k (Y W))
  · simp +contextual [← p _ _ (independent_lower lev lo'), ← q _ _ (independent_upper lev up'), h, ne, Finset.prod_eq_zero_iff]
  refine ⟨fun h => ?_, fun h W => ⟨disjoint_of_level (g := g) (x' W) fun M => by simpa only [lo, lo'] using (h.level_inf M).1,
    disjoint_of_level (g := g) (y' W) fun M => by simpa only [up, up'] using (h.level_inf M).2⟩⟩
  have i := between_iff.1 (near.between o)
  have b := m.pair.between
  obtain ⟨⟨A, eA⟩, B, eB⟩ := And.intro (exists_ofSub F.𝔽 i.1 (b.le.trans i.2)) (exists_ofSub F.𝔽 (i.1.trans b.le) i.2)
  simp only [Near, Between, ← eA, ← eB, extend_ofSub, lo, up, lo', up', ofSub_le_ofSub] at b ⊢
  constructor
  · refine span_le.2 (Set.image_subset_iff.2 fun u a => by_contra fun n => n ?_)
    have := disjoint_def.1 (h {u}).1 _ (b.1 (subset_span ⟨u, a, rfl⟩))
      (subset_span ⟨u, x {u} (by simpa [Plucker.ext] using disjoint_span_singleton_of_notMem n) rfl, rfl⟩)
    simp [this]
  · obtain ⟨W, -, l, c, s⟩ := exists_complement (U := span k (.range w)) (Set.empty_subset (B : Set (Fin n → F.𝔽))) (by simp [Plucker.ext])
    have c' : Disjoint _ (Plucker.ext k W) := (h W).2.mono_right (span_mono (Set.image_mono (y W c)))
    have u := sup_le b.2 (span_mono (Set.image_mono l))
    refine le_sup_left.trans ((eq_of_le_of_finrank_le (u.trans s) ?_).ge.trans u)
    have p := finrank_sup_add_finrank_inf_eq (span k (.range w)) (Plucker.ext k W)
    have q := finrank_sup_add_finrank_inf_eq (span k (.range w')) (Plucker.ext k W)
    rw [c.eq_bot, finrank_span_eq_card (independent_upper lev up)] at p
    rw [c'.eq_bot, finrank_span_eq_card (independent_upper lev up')] at q
    exact (add_right_cancel (p.trans q.symm)).le

end RamanujanBound

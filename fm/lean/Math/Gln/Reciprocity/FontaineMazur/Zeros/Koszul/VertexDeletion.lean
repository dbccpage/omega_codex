import Gln.Reciprocity.FontaineMazur.Zeros.Koszul.ConfigurationComplex

open MetricLattice Finset

namespace FontaineMazurTheory.Zeros.Koszul.Setting.Fit

open Cover

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {G : Ground Λ} {Q : Form K} {ι : Type} [DecidableEq ι] [Fintype ι]
  {A B e : ℝ} {s J : Finset ι} {j : ι} {P D D' : ι → Pt K → ℝ} {Ψ : Pt K → ℝ} {L L' T : Finset (ι × Bool)} {a : ι × Bool}
  {w : ℤ → ℝ} {m : ℤ} {S : Setting G Q ι}

theorem of_base (h : S.Fit 0 0 L s P 0) (he : 0 < e) (hj : j ∈ s) (free : ∀ a ∈ L, a.1 ≠ j)
    (base : S.Fit S.β S.β L (s.erase j) P (S.E j) → #(s.erase j) * S.β < 1 - deg (P j) →
      S.excess w (1 - deg (P j)) m L (s.erase j) P (S.E j) (S.E j) ≤ 0) : S.excess w e m L s P 0 0 ≤ 0 := by
  have each := fun T mem => RiemannRoch.to_base S.edges S.toCurves (h.ample T mem) hj
  have fit : S.Fit S.β S.β L (s.erase j) P (S.E j) := ⟨mt mem_of_mem_erase h.spare, fun T mem => (each T mem).1⟩
  have room := (RiemannRoch.to_base S.edges S.toCurves h.top hj).2.1
  have pos := S.edges.pos
  rw [h.excess_nonpos_iff_val_cycles_le he, weighted_congr fun T mem => by rw [rank, S.χ.rank_eq_chi hj, S.shift_of_free free mem]]
  refine le_trans ?_ ((fit.excess_iff room).1 (base fit room))
  refine S.val_le_of_leads (j := j) (h.top.test j) (sub_pos.1 (room.trans_le' (by positivity))) (S.coords.neutral S.neutral_terms _)
    ((inf_le_inf_left _ (S.coords.sub_mono cycles_le)).trans ((h.total_le hj free).trans inf_le_left))
    (S.coords.finDeg (fit.off P) _) (S.coords.leads (h.ne hj) (h.off P) cycles_le fun T mem => ?_)
  simpa only [terms_self, S.shift_of_free free (mem_cells.1 mem).1] using (each T (mem_cells.1 mem).1).2.2

theorem far_jets (h : S.Fit A B L s P D) (hw : Alternates w) (he : #s * B < e) (hj : j ∈ s) (free : ∀ a ∈ L, a.1 ≠ j)
    (spare : ∀ a ∈ L, a.1 ≠ S.spare) (hΨ : IsTestDivisor Ψ) (hD : ∀ l, Bounded Q A B ((D + Pi.single j Ψ : ι → Pt K → ℝ) l))
    (fibre : ∀ A B D e, S.Fit A B L (s.erase j) P D → #(s.erase j) * B < e → S.excess w e m L (s.erase j) P D D ≤ 0) :
    S.excess w e m (insert (S.spare, true) L) s P D (D + Pi.single j Ψ) ≤ 0 := by
  have h' := h.change hD
  have ne := h.ne hj
  have slight : IsSlight (D j + Ψ) := by simpa using h'.slight j hj
  have eq : ∀ T ∈ faces L, S.terms s P (D + Pi.single j Ψ) (D + Pi.single j Ψ) T =
      S.terms s P D D T ⊓ (S.old j (P j) ⊓ S.far j (D j + Ψ)) := fun T mem => by
    rw [terms_self, terms_self, S.space_add_far hj (h.slight j hj).1 hΨ.nonneg slight, S.shift_of_free free mem]
  refine S.coords.excess_jets (L' := L) (S.off_terms h.spare h.slight h'.slight P) hw (mem_insert_self ..)
    (erase_insert fun mem => spare _ mem rfl) (by ext a; have := spare a; simp; grind)
    (((S.onSingleton j (P j)).inf (S.on_far j _)).mono (by simpa using ne.symm)) ((S.degGE_zero_copy ..).1.inf (S.finDeg_far j slight))
    (fun T mem => ⟨(S.terms_cone h.spare spare mem).1, (S.terms_cone h.spare spare mem).2.trans (eq T mem)⟩) ?_
  rw [weighted_congr fun T mem => by rw [← eq T mem, h.sections_eq he T mem, h'.sections_eq he T mem]]
  simp only [weighted, mul_sum, ← mul_assoc]
  refine S.sections_jets_le S.edges S.χ h.top hj he hΨ (by simpa using hD j) rfl (h.total_le hj free)
    ((S.coords.on_sub _).mono (by simpa)) (S.coords.finDeg (h.off P) _) (S.coords.degGE _).1
    (fun x => S.coords.finDeg ((h.fibre hj x).off P) (supp (cells (faces L) m)))
    (fun x => S.coords.leads ne (h.off P) le_rfl fun T mem => ?_) _ _ _ (fun T => S.shift_of_free free) fun x e room => ?_
  · simpa only [terms_self, S.shift_of_free free (mem_cells.1 mem).1] using
      S.leads_far S.edges (h.ample T (mem_cells.1 mem).1) hj x
  · simpa only [weighted, mul_sum, ← mul_assoc, cycles, map_inf, inf_assoc] using
      ((h.fibre hj x).excess_iff room).1 (fibre _ _ _ _ (h.fibre hj x) room)

theorem raise (h : S.Fit A B L s P D) (hw : Alternates w) (spare : ∀ a ∈ L, a.1 ≠ S.spare) (hD : ∀ l, Bounded Q A B (D' l))
    (le : D ≤ D') : S.excess w e m L s P D' D' ≤
      S.excess w e m L s P D D + S.excess w e (m + 1) (insert (S.spare, true) L) s P D D' := by
  have := S.coords.excess_link_le (e := e) (m := m) (S.off_terms h.spare h.slight (h.change hD).slight P) hw (h.antitone hD le)
    (mem_insert_self (S.spare, true) L)
  rwa [erase_insert fun mem => spare _ mem rfl, show away (insert (S.spare, true) L) S.spare = L by ext a; have := spare a; simp; grind,
    S.coords.excess_congr fun T mem => (S.terms_cone h.spare spare mem).2,
    S.coords.excess_congr (V := S.terms s P D D') fun T mem => (S.terms_cone h.spare spare mem).1] at this

theorem excess_nonpos_of_fibre_erase (h : S.Fit 0 0 L s P 0) (hw : Alternates w) (ha : a ∈ L) (hj : a.1 ∈ s) (erase : L.erase a = L')
    (alone : away L a.1 = L') (fibre : ∀ x, S.excess w 1 m L' (s.erase a.1) (P + fun l => left x (S.E a.1 l)) 0 0 ≤ 0) :
    S.excess w 1 m L s P 0 0 ≤ 0 := by
  subst alone
  have ne := h.ne hj
  have h' : S.Fit 0 0 (away L a.1) s P 0 := h.mono away_subset
  have free : ∀ b ∈ away L a.1, b.1 ≠ a.1 := fun _ h => (mem_away.1 h).2
  have test := S.test_shift h.top.test
  have eq : ∀ T ∈ faces (away L a.1), S.terms s P 0 0 (insert a T) = S.terms s P 0 0 T ⊓ S.old a.1 (P a.1 + S.div a) := fun T mem => by
    rw [terms_self, terms_self, S.shift_insert (insert_mem_faces ha mem).2, S.space_add_single_eq_inf hj (test _ _) (S.test a),
      S.shift_of_free free mem]
  refine S.coords.excess_jets (h.off P) hw ha erase rfl ((S.onSingleton a.1 (P a.1 + S.div a)).mono (by simpa using ne.symm)) (S.degGE_zero_copy ..).1
    (fun T mem => ⟨rfl, eq T mem⟩) ?_
  rw [weighted_congr fun T mem => by
    rw [← eq T mem, h'.sections_terms_eq_mul_rank zero_le_one T mem, h.sections_terms_eq_mul_rank zero_le_one _ (insert_mem_faces ha mem).1, one_mul, one_mul,
      S.shift_insert (insert_mem_faces ha mem).2, S.rank_add hj (test T) (S.test a), sub_sub_cancel],
    weighted_mul, mul_left_comm, sections_neutral (S.degGE_zero_copy ..) (neutral_inf (neutral_sup (S.coords.neutral S.neutral_terms _)
      (S.degGE_zero_copy ..)) (neutral_sup (S.coords.degGE _) (S.degGE_zero_copy ..))) (le_inf le_sup_right le_sup_right) zero_le_one, one_mul,
    ← relVal_of_ge (le_inf le_sup_right le_sup_right)]
  refine S.relVal_jets_le (h.top.test _) (S.test a) rfl ((h'.total_le hj free).trans inf_le_left)
    ((S.coords.on_sub _).mono (by simpa)) (fun x => S.coords.leads
      (Y := S.terms (s.erase a.1) (P + fun l => left x (S.E a.1 l)) 0 0) ne (h.off P) le_rfl fun T mem => ?_) fun x => ?_
  · rw [terms_self, terms_self, shift_add, ← S.shift_of_free (P := P) free (mem_cells.1 mem).1]
    exact S.baseCurveFlag_leads_space_erase S.edges (h'.ample T (mem_cells.1 mem).1) hj x
  · have fit := (h'.fibre hj x).specialise
    simp only [Pi.zero_apply, zero_add] at fit
    simpa only [cycles, map_inf, inf_assoc, rank, shift_add, Pi.add_apply, deg_left, sub_sub,
      (test _ _).deg_add ((S.edges.bounded ..).toIsTestDivisor.left x)] using (fit.excess_nonpos_iff_val_cycles_le one_pos).1 (fibre x)

theorem excess_both (h : S.Fit 0 0 L s P 0) (hw : Alternates w) (he : 0 ≤ e) (hj : j ∈ s) (letters : ∀ b, (j, b) ∈ L)
    (dim : ∀ T ∈ faces (away L j), sections ⊥ (S.terms s (P + Pi.single j (S.both j)) 0 0 T) e =
      e * S.rank s (S.shift (P + Pi.single j (S.both j)) T)) :
    S.excess w e m L s P 0 0 ≤ S.excess w e (m - 1) (away L j) s (P + Pi.single j (S.both j)) 0 0 := by
  refine S.coords.excess_le_inf (h.off P) hw letters (fun T mem => ?_) fun T mem => ?_
  · have test := S.test_shift h.top.test T j
    simp only [terms_self, S.shift_insert (insert_mem_faces (letters _) mem).2, shift_add, S.space_add_single_eq_inf hj test (S.test _),
      S.space_add_single_eq_inf hj test (S.test_both _)]
    rw [← inf_inf_distrib_left, ← S.mapSupEqInf j (test.add (S.test _)) (test.add (S.test _)), ← add_sup, both,
      ← inf_add_sup (S.div _), S.apart, zero_add]
  · simp only [h.sections_terms_eq_mul_rank he _ (insert_mem_faces (letters _) mem).1, h.sections_terms_eq_mul_rank he T (faces_mono away_subset mem),
      dim T mem, ← mul_add, S.rank_both hj h.top.test letters mem]

end FontaineMazurTheory.Zeros.Koszul.Setting.Fit

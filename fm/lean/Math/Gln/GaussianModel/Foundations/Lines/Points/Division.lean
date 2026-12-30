import Gln.GaussianModel.Foundations.Lines.Points.Field

noncomputable section
namespace GaussianFoundations.Lines.Line
open Points
variable {N L ι : Type} [CompleteLattice L] [Legs (N × Fin 8) L] {r r' r'' : N} {A : Line L r} {A' : Line L r'} {A'' : Line L r''}
  {k l : Fin 8} {P : Set (N × Fin 8)} {D : ℝ → L} {Y : L} {c u v w : ℝ}

def Spare (i : N × Fin 8) (P : Set (N × Fin 8)) : Prop := i ∉ P ∧ ∃ l, i.2 ≠ l ∧ (i.1, l) ∉ P

theorem Spare.empty (i : N × Fin 8) : Spare i ∅ := ⟨id, (exists_ne i.2).imp fun _ h => ⟨h.symm, id⟩⟩
theorem Spare.one {i j : N × Fin 8} (h : i ≠ j) : Spare i {j} := ⟨h, (exists_column i.2 j.2 0).imp (by grind)⟩
theorem Spare.of (l : Fin 8) (h : k ≠ l := by legs) (hk : (r, k) ∉ P := by legs) (hl : (r, l) ∉ P := by legs) : Spare (r, k) P :=
  ⟨hk, l, h, hl⟩

macro "spare" : tactic => `(tactic| first | assumption | exact Spare.empty _ | exact Spare.one (by legs) | exact Spare.of 7)

theorem exists_acts_id (A : Line L r) (ne : k ≠ l) (hk : (r, k) ∉ P) (hl : (r, l) ∉ P) :
    ∃ g : Corr L (r, k) (r, l) P, Acts g fun a : A.Point => a :=
  funext (HasGraph.equiv_refl (HasGraph.refl A)) ▸ HasGraph.exists_acts (HasGraph.refl A) k l P

theorem HasGraph.exists_acts_self {A' : Line L r} (h : A.HasGraph A') (k P) (hP : Spare (r, k) P := by spare) :
    ∃ g : Corr L (r, k) (r, k) P, Acts g (equiv h) := by
  obtain ⟨hk, l, ne, hl⟩ := hP
  obtain ⟨g, hg⟩ := exists_acts h k l P (by simpa) hk hl
  obtain ⟨f, hf⟩ := A'.exists_acts_id ne.symm hl hk
  exact ⟨_, hg.trans hf⟩

theorem exists_symmetry [Infinite A.Point] {α : A.Point} (hα : α ≠ 0) (β : A.Point) (k P) (hP : Spare (r, k) P := by spare) :
    ∃ g : Corr L (r, k) (r, k) P, Acts g fun z => α * z + β := by
  have n : β ≠ α + β := by simpa
  have h : A.HasGraph (A.about _ _ n) := HasGraph.symm (A.hasGraph_about _ _ n)
  obtain ⟨D, d⟩ := h.graph 0 1
  refine (h.exists_acts_self k P).imp fun g hg => ⟨hg.deg, fun z => ?_⟩
  have := hg.step z
  rwa [(h.box_iff d (b := A.aboutEquiv _ _ n (α * z + β))).1 (box_symm ((box_affine_iff (z' := α * z + β) d.symm).2 (by simp)))] at this

theorem reciprocal {e} (he : e ∈ A.symmetries) (e₀ : e 0 = 0) {a} (ea : e a = 1) (ne : k ≠ l) :
    Corr.Reciprocal (A.tripod k) (A.tripod l) (a.step k) ((e 1).step l) :=
  have n : 0 ≠ a := ne_of_apply_ne e (by simp [e₀, ea])
  have m := he n zero_ne_one e₀ ea ne 1
  ⟨(A.about 0 a n).tripod k, (A.about 0 (e 1) (e₀ ▸ e.injective.ne zero_ne_one)).tripod l, _, rfl, rfl, rfl, rfl, m.isGraph, m.box⟩

theorem exists_reversal (A : Line L r) [Infinite A.Point] (w : ℝ) (k P) (hP : Spare (r, k) P := by spare) :
    ∃ g : Corr L (r, k) (r, k) P, g.Reverses (A.tripod k) (A.tripod k) w ∧
      ∀ a : A.Point, a ≠ 0 → ∀ c, g ((A.tripod k).deg w ⊓ a.step k c) ((A.tripod k).deg w ⊓ a⁻¹.step k c) := by
  obtain ⟨hk, l, ne, hl⟩ := hP
  obtain ⟨g, hg⟩ := Corr.exists_reversal P (A.tripod k) (A.tripod l) w (by simpa) hk hl
  obtain ⟨f, hf⟩ := A.exists_acts_id ne.symm hl hk
  refine ⟨g.trans f, ⟨?_, fun hs ht => ⟨_, hg.piece hs ht, f.inf (hf.deg _) (hf.step 0 _)⟩, ?_⟩,
    fun a n c => ⟨_, hg.flag ?_ c, f.inf (hf.deg w) (hf.step a⁻¹ c)⟩⟩
  · simp [hg.ratio, hf.ratio, A.unit_eq, A.unit_pos.ne']
  · rintro _ _ ⟨_, _, _, -, -, -, -, d, -⟩
    exact (d.ne rfl).elim
  · obtain ⟨e, he, ez⟩ := affine_mem_symmetries (inv_ne_zero n) 0
    simpa [ez] using reciprocal he (by simp [ez]) (a := a) (by simp [ez, n]) ne

structure Point.Shifts (a : A.Point) (g : Corr L (r, k) (r, k) P) (c : ℝ) : Prop where
  ratio : g.ratio = 1
  top : g ⊤ (a.step k c)
  deg (t) : g ((A.tripod k).deg t) (a.step k c ⊓ (A.tripod k).deg (t + c))
  self (s) : g (a.step k s) (a.step k c ⊓ a.step k (s + c))
  other {b} : b ≠ a → ∀ s, g (b.step k s) (a.step k c ⊓ b.step k s)

theorem exists_shift_zero (A : Line L r) (hc : 0 ≤ c) (hP : Spare (r, k) P) : ∃ g : Corr L (r, k) (r, k) P, (0 : A.Point).Shifts g c := by
  obtain ⟨hk, l, ne, hl⟩ := hP
  obtain ⟨m, mk, ml, -⟩ := exists_column k l l
  obtain ⟨g, hg⟩ := Corr.exists_shift P (A.tripod k) (A.tripod l) (A.tripod m) ⟨_, A.isGraph ml.symm⟩ hc (by simpa) (by legs) hk hl
  obtain ⟨f, hf⟩ := A.exists_acts_id ne.symm hl hk
  have x {s} (h : 0 ≤ s) : g.trans f ((A.tripod k).x s) ((A.tripod k).x (s + c)) := ⟨_, hg.x h, hf.step 0 _⟩
  have flag := (A.tripod k).flag_x
  have top : g.trans f ⊤ ((A.tripod k).x c) := by simpa [flag.top] using x le_rfl
  refine ⟨g.trans f, by simp [hg.ratio, hf.ratio, A.unit_eq, A.unit_pos.ne'], top,
    fun t => ⟨_, hg.deg t, inf_comm (α := L) _ ((A.tripod k).x c) ▸ f.inf (hf.deg _) (hf.step 0 _)⟩, fun s => ?_, fun {b} n s => ?_⟩
  · rw [Point.zero_step]
    obtain h | h := le_total s 0
    · rwa [flag.top h, inf_of_le_left (flag.anti (by linarith))]
    · rw [inf_of_le_right (flag.anti (by linarith))]; exact x h
  · have this {k} (ne : k ≠ m) := reciprocal (e := (A.aboutEquiv 0 b n.symm).trans (HasGraph.equiv (hasGraph_about_zero n.symm)))
      (IsInduced.trans (isInduced_about _) (HasGraph.isInduced _)) (by simp) (a := b) (by simp) ne
    exact ⟨_, hg.flag (this mk.symm) (this ml.symm) s, f.inf (hf.step 0 _) (hf.step b _)⟩

theorem Point.exists_shift (a : A.Point) (hc : 0 ≤ c) (k P) (hP : Spare (r, k) P := by spare) :
    ∃ g : Corr L (r, k) (r, k) P, a.Shifts g c := by
  obtain ⟨b, n⟩ := exists_ne a
  exact ((A.about a b n.symm).exists_shift_zero hc hP).imp fun g h =>
    ⟨h.ratio, h.top, h.deg, h.self, fun m => h.other ((A.aboutEquiv a b n.symm).injective.ne m)⟩

theorem Point.step_max (a : A.Point) (k c) : a.step k (max c 0) = a.step k c := by
  obtain h | h := le_total c 0 <;> simp [h, (a.flag k).top]

theorem Point.Shifts.steps {b : A.Point} {g : Corr L (r, k) (r, k) P} (h : b.Shifts g u) {s : Finset ι} {a : ι → A.Point}
    (hb : ∀ n ∈ s, a n ≠ b) (c : ι → ℝ) : g (⨅ n ∈ s, (a n).step k (c n)) (b.step k u ⊓ ⨅ n ∈ s, (a n).step k (c n)) := by
  nth_rw 1 [← top_inf_eq (⨅ n ∈ s, (a n).step k (c n))]
  exact g.inf_iInf h.top fun n => g.inf_iInf h.top fun m => by simpa using h.other (hb n m) (c n)

theorem Point.step_sup_step {a b : A.Point} (n : a ≠ b) (k u v) : a.step k u ⊔ b.step k v = ⊤ :=
  a.step_max k u ▸ ((((A.about a b n).tripod k).isCompl_piece (le_max_right u 0) v).codisjoint.mono_left inf_le_right).eq_top

section
variable (k) (s : Finset ι) (a : ι → A.Point) (c : ι → ℝ)

theorem rank_steps (w : ℝ) (inj : Set.InjOn a s) (hc : ∀ n ∈ s, 0 ≤ c n) :
    rank {(r, k)} ((A.tripod k).deg w ⊓ ⨅ n ∈ s, (a n).step k (c n)) = .ofReal (A.unit * (w - ∑ n ∈ s, c n)) := by
  classical
  induction s using Finset.induction_on generalizing w with
  | empty => simp [Graded.rank_deg, A.unit_eq]
  | insert m s ms ih =>
    obtain ⟨g, hg⟩ := (a m).exists_shift (hc m (by simp)) k ∅
    have := g.excess_one (g.inf (hg.deg (w - c m)) (hg.steps (s := s) (a := a) (fun n h => inj.ne (by simp [h]) (by simp) (by grind)) c)) g.bot
    rw [hg.ratio, ENNReal.ofReal_one, one_mul, ← inf_inf_distrib_left, sub_add_cancel, inf_left_comm] at this
    rw [Finset.iInf_insert, Finset.sum_insert ms, ← sub_sub]
    exact this.trans (ih _ (inj.mono (by simp)) (by grind))

theorem isCompl_steps (inj : Set.InjOn a s) (hc : ∀ n ∈ s, 0 ≤ c n) :
    IsCompl ((A.tripod k).deg (∑ n ∈ s, c n)) (⨅ n ∈ s, (a n).step k (c n)) := by
  have H := fun w => rank_steps k s a c w inj hc
  have hI : Lies {(r, k)} (⨅ n ∈ s, (a n).step k (c n)) := by legs
  have hu := Finset.sum_nonneg hc
  generalize ⨅ n ∈ s, (a n).step k (c n) = I, ∑ n ∈ s, c n = u at *
  have d : Disjoint ((A.tripod k).deg u) I := disjoint_iff.2 ((rank_eq_zero {(r, k)}).1 (by simp [H]))
  refine ⟨d, codisjoint_iff_le_sup.2 ((A.tripod k).union.ge.trans (iSup_le fun t => ((A.tripod k).mono (le_max_left t u)).trans ?_))⟩
  rw [← eq_of_rank_le {(r, k)} (X := (A.tripod k).deg u ⊔ (A.tripod k).deg (max t u) ⊓ I)
    (sup_le ((A.tripod k).mono (le_max_right t u)) inf_le_left) ?_]
  · exact sup_le_sup_left inf_le_right _
  rw [rank_sup_of_disjoint _ (d.mono_right (inf_le_right (a := (A.tripod k).deg (max t u)))), H, Graded.rank_deg, Graded.rank_deg, A.unit_eq]
  exact le_trans (by ring_nf; rfl) ENNReal.ofReal_add_le

theorem corank_steps (inj : Set.InjOn a s) (hc : ∀ n ∈ s, 0 ≤ c n) :
    excess {(r, k)} ⊤ (⨅ n ∈ s, (a n).step k (c n)) = .ofReal (A.unit * ∑ n ∈ s, c n) := by
  rw [corank_of_isCompl _ (isCompl_steps k s a c inj hc), Graded.rank_deg, A.unit_eq]

theorem step_sup_steps (inj : Set.InjOn a s) {b : A.Point} (hb : ∀ n ∈ s, a n ≠ b) (u : ℝ) :
    b.step k u ⊔ ⨅ n ∈ s, (a n).step k (c n) = ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert m s ms ih =>
    obtain ⟨g, hg⟩ := (a m).exists_shift (le_max_right (c m) 0) k ∅
    have n := (hb m (by simp)).symm
    have := g.sup (hg.other n u) (hg.steps (s := s) (a := a) (fun n h => inj.ne (by simp [h]) (by simp) (by grind)) c)
    rw [ih (inj.mono (by simp)) (by grind)] at this
    rw [← Point.step_sup_step n k u (max (c m) 0), g.unique hg.top this, Point.step_max, Finset.iInf_insert, ← sup_assoc,
      sup_of_le_left (inf_le_right (b := b.step k u))]

theorem sum_orders_le (inj : Set.InjOn a s) (ne : Y ≠ ⊥) (hw : Y ≤ (A.tripod k).deg w) (h : ∀ n ∈ s, Y ≤ (a n).step k (c n)) :
    ∑ n ∈ s, c n ≤ w := by
  contrapose! ne
  exact le_bot_iff.1 ((isCompl_steps k s a (fun n => max (c n) 0) inj (by simp)).disjoint
    (hw.trans ((A.tripod k).mono (ne.le.trans (Finset.sum_le_sum (by simp))))) (by simpa [Point.step_max]))
end

end GaussianFoundations.Lines.Line

import Gln.GaussianModel.Foundations.Lines.Points.BoxRule

noncomputable section
namespace GaussianFoundations.Lines.Line
open Points
variable {N L ι : Type} [CompleteLattice L] [Legs (N × Fin 8) L] {r r' r'' : N} {A : Line L r} {A' : Line L r'} {A'' : Line L r''}
  {k l : Fin 8} {P : Set (N × Fin 8)} {D : ℝ → L} {Y : L} {c u v w : ℝ}

theorem unit_pos (A : Line L r) : 0 < A.unit := A.unit_eq 0 ▸ (A.tripod 0).unit_pos
theorem diag_comm (A : Line L r) (h : k ≠ l) : A.diag k l = A.diag l k := (A.isGraph h).unique (A.isGraph h.symm).symm

instance : Zero A.Point := ⟨fun k => (A.tripod k).x, fun k => (A.tripod k).flag_x, fun k => (A.tripod k).lies_x,
  fun k _ _ => A.unit_eq k ▸ (A.tripod k).corank_x _, fun h => (A.isGraph h).box_x⟩
instance : One A.Point := ⟨fun k => (A.tripod k).m, fun k => (A.tripod k).flag_m, fun k => (A.tripod k).lies_m,
  fun k _ _ => A.unit_eq k ▸ (A.tripod k).corank_m _, fun h => (A.isGraph h).box⟩

instance : NeZero (1 : A.Point) := ⟨fun e => by
  have h := (A.tripod 0).rank_eq 2 zero_le_one zero_le_one
  rw [show (A.tripod 0).m = (A.tripod 0).x from congrArg (·.step 0) e, inf_right_idem, (A.tripod 0).rank_piece 2 zero_le_one] at h
  norm_num [(A.tripod 0).unit_pos.not_ge] at h⟩

instance : Nontrivial A.Point := ⟨1, 0, one_ne_zero⟩

theorem _root_.GaussianFoundations.Lines.Points.exists_column (k l n : Fin 8) : ∃ m, m ≠ k ∧ m ≠ l ∧ m ≠ n := by revert k l n; decide

namespace Point
variable (a : A.Point) {b : A.Point} (k)

@[simp] theorem zero_step : (0 : A.Point).step k = (A.tripod k).x := rfl
@[simp] theorem one_step : (1 : A.Point).step k = (A.tripod k).m := rfl

theorem uniform : Uniform (r, k) (A.tripod k).unit (a.step k) := ⟨a.flag k, a.lies k, fun h => A.unit_eq k ▸ a.corank k h⟩

variable {k} in
theorem matching (h : k ≠ l) : Matches (A.tripod k) (A.tripod l) (a.step k) (a.step l) :=
  .of (A.isGraph h) (a.uniform k) (a.uniform l) (a.box h)

theorem step_ne_top (h : 0 < c) : a.step k c ≠ ⊤ := (a.uniform k).ne_top h

theorem excess_step (h : 0 ≤ u) (l : u ≤ v) : excess {(r, k)} (a.step k u) (a.step k v) = .ofReal (A.unit * (v - u)) :=
  (a.flag k).excess_eq (a.corank k) h l

theorem iSup_step (c : ℝ) : ⨆ ε > 0, a.step k (c + ε) = a.step k c :=
  le_antisymm (iSup₂_le fun _ _ => (a.flag k).anti (by linarith))
    ((a.flag k).le_of_forall_gt (a.corank k) (le_iSup₂ (f := fun ε _ => a.step k (c + ε))))

theorem iInf_step (c : ℝ) : ⨅ ε > 0, a.step k (c - ε) = a.step k c :=
  le_antisymm ((a.flag k).le_of_forall_lt (a.corank k) iInf₂_le) (le_iInf₂ fun _ _ => (a.flag k).anti (by linarith))

theorem step_injective : Function.Injective fun a : A.Point => a.step k := fun a b (e : a.step k = b.step k) =>
  Point.ext <| funext fun l => by
    obtain rfl | h := eq_or_ne l k
    exacts [e, (a.matching h).unique (e ▸ b.matching h)]

end Point

section
variable (A k l)
def swap (A : Line L r) (k l : Fin 8) : Relabel (N × Fin 8) L := (A.copy (.swap k l)).choose

@[simp] theorem swap_leg (n) : (A.swap k l).leg (r, n) = (r, Equiv.swap k l n) := (A.copy _).choose_spec.1 n

theorem swap_leg_of_ne {i} (hk : i ≠ (r, k) := by legs) (hl : i ≠ (r, l) := by legs) : (A.swap k l).leg i = i := by
  obtain ⟨s, n⟩ := i
  obtain rfl | h := eq_or_ne s r
  · rw [swap_leg, Equiv.swap_apply_of_ne_of_ne (by simpa using hk) (by simpa using hl)]
  · exact (A.copy _).choose_spec.2.1 _ h

theorem swap_fixed (Y : L) (h : Lies {(r, k), (r, l)}ᶜ Y := by legs) : (A.swap k l).map Y = Y :=
  (A.swap k l).fixed (h.mono' fun _ m => A.swap_leg_of_ne k l (by grind) (by grind))

@[simp] theorem swap_deg (n t) : (A.swap k l).map ((A.tripod n).deg t) = (A.tripod (Equiv.swap k l n)).deg t :=
  ((A.copy _).choose_spec.2.2 n t).1
@[simp] theorem swap_x (n t) : (A.swap k l).map ((A.tripod n).x t) = (A.tripod (Equiv.swap k l n)).x t :=
  ((A.copy _).choose_spec.2.2 n t).2.1
@[simp] theorem swap_m (n t) : (A.swap k l).map ((A.tripod n).m t) = (A.tripod (Equiv.swap k l n)).m t :=
  ((A.copy _).choose_spec.2.2 n t).2.2

variable {A} in
theorem _root_.GaussianFoundations.Lines.Points.Matches.swap {j n n'} {T : Tripod L j} {p q} (h : Matches (A.tripod n) T p q) (hk : j ≠ (r, k))
    (hl : j ≠ (r, l)) (e : Equiv.swap k l n = n') : Matches (A.tripod n') T (fun c => (A.swap k l).map (p c)) q := by
  subst e
  have := h.left.lies
  have fixed {X : L} (h : Lies {j} X) : (A.swap k l).map X = X := A.swap_fixed k l X
  refine .of (h.isGraph.relabel (A.swap k l) (by simp) (A.swap_leg_of_ne k l) (by simp)
    fun t => ⟨fixed (T.lies_deg t), fixed (T.lies_x t), fixed (T.lies_m t)⟩)
    ⟨Relabel.isFlag _ h.left.flag, fun c => Relabel.lies _ (this c) (by simp), fun hc => ?_⟩ h.right ?_
  · rw [A.unit_eq, ← A.unit_eq n, ← h.left.corank hc, ← (A.swap k l).excess_map (S := {(r, n)}) (T := {(r, Equiv.swap k l n)}) (by simp), map_top]
  · simpa only [fixed (h.right.lies _)] using (A.swap k l).box_iff.2 h.box

@[simp] theorem swap_step (a : A.Point) (n t) : (A.swap k l).map (a.step n t) = a.step (Equiv.swap k l n) t := by
  obtain ⟨m, hk, hl, hn⟩ := exists_column k l n
  exact congrFun (((a.matching hn.symm).swap k l (by simpa) (by simpa) rfl).unique (a.matching (by grind))) t

theorem swap_diag {m n} (h : m ≠ n) (t) : (A.swap k l).map (A.diag m n t) = A.diag (Equiv.swap k l m) (Equiv.swap k l n) t :=
  congrFun (((A.isGraph h).relabel (A.swap k l) (by simp) (by simp) (by simp) (by simp)).unique
    (A.isGraph ((Equiv.swap k l).injective.ne h))) t
end

theorem _root_.GaussianFoundations.Lines.Points.Matches.exists_point {p q} (h : Matches (A.tripod k) (A.tripod l) p q) :
    ∃ a : A.Point, a.step k = p ∧ a.step l = q := by
  have ne : k ≠ l := by simpa using h.isGraph.ne
  have this (m) : ∃ s, Uniform (r, m) (A.tripod m).unit s ∧ (m = l → s = q) ∧ (m ≠ l → Matches (A.tripod m) (A.tripod l) s q) := by
    obtain rfl | n := eq_or_ne m l
    · exact ⟨q, h.right, by simp⟩
    · have := h.swap k m h.isGraph.ne.symm (by simpa using n.symm) (Equiv.swap_apply_left _ _)
      exact ⟨_, this.left, by simp [n], fun _ => this⟩
  choose s hu hl hm using this
  refine ⟨⟨s, fun m => (hu m).flag, fun m => (hu m).lies, fun m _ hc => A.unit_eq m ▸ (hu m).corank hc, fun {m n} mn => ?_⟩,
    (hm k ne).unique h, hl l rfl⟩
  refine Matches.box_of ?_ (A.isGraph mn)
  obtain rfl | ml := eq_or_ne m l
  · exact hl m rfl ▸ (hm n mn.symm).symm
  obtain rfl | nl := eq_or_ne n l
  · exact hl n rfl ▸ hm m mn
  · exact (hm m ml).trans (hm n nl) ⟨_, A.isGraph mn⟩

theorem exists_point {p q : ℝ → L} (h : k ≠ l) (box : Box (A.diag k l) p q) (fp : IsFlag p) (fq : IsFlag q)
    (lp : ∀ c, Lies {(r, k)} (p c)) (lq : ∀ c, Lies {(r, l)} (q c))
    (cp : ∀ c ≥ 0, excess {(r, k)} ⊤ (p c) = .ofReal (A.unit * c)) (cq : ∀ c ≥ 0, excess {(r, l)} ⊤ (q c) = .ofReal (A.unit * c)) :
    ∃ a : A.Point, a.step k = p ∧ a.step l = q :=
  (Matches.of (A.isGraph h) ⟨fp, lp, fun h => A.unit_eq k ▸ cp _ h⟩ ⟨fq, lq, fun h => A.unit_eq l ▸ cq _ h⟩ box).exists_point

theorem _root_.GaussianFoundations.Lines.Points.Matches.move {a : A.Point} {b : A'.Point} (h : Matches (A.tripod k) (A'.tripod l) (a.step k) (b.step l))
    (k' l') (ne : (r, k') ≠ (r', l')) : Matches (A.tripod k') (A'.tripod l') (a.step k') (b.step l') := by
  have one {r j k q} {A : Line L r} {a : A.Point} {T : Tripod L j} (h : Matches (A.tripod k) T (a.step k) q) (m) (ne : j ≠ (r, m)) :
      Matches T (A.tripod m) q (a.step m) := by
    simpa using (h.swap k m h.isGraph.ne.symm ne (Equiv.swap_apply_left _ _)).symm
  obtain ⟨m, _, _, -⟩ := exists_column l l' l
  exact (one (one (one h m (by grind)) l' (by grind)) k' ne.symm).symm

namespace Point
variable (a : A.Point) {ε s : ℝ}

theorem near_zero (ne : k ≠ l) (e : 0 < ε) (h : (A.tripod l).x s ≤ a.step l ε) (hc : 0 ≤ c) :
    excess {(r, k)} ((A.tripod k).x c) (a.step k c) ≤ .ofReal ((A.tripod k).unit * ε) := by
  obtain ⟨v, hv⟩ : ∃ v, ¬(A.tripod l).x v ≤ (A.tripod l).x (v + ε) ⊔ a.step l ε := by
    by_contra! H
    have (n : ℕ) : ⊤ ≤ (A.tripod l).x (n * ε) ⊔ a.step l ε := by
      induction n with
      | zero => simp [(A.tripod l).flag_x.top]
      | succ n ih => exact ih.trans (sup_le (by simpa [add_mul] using H _) le_sup_right)
    obtain ⟨n, hn⟩ := exists_nat_ge (s / ε)
    exact a.step_ne_top l e (top_unique ((this n).trans (sup_le (((A.tripod l).flag_x.anti ((div_le_iff₀ e).1 hn)).trans h) le_rfl)))
  have d := A.isGraph ne
  obtain ⟨W, hW, Wx, Wa, cover⟩ : ∃ W, Lies {(r, k)} W ∧ W ≤ (A.tripod k).x c ∧ W ≤ a.step k c ∧
      A.diag k l (c + ε) ⊓ (A.tripod l).x v ≤ W ⊔ ((A.tripod l).x (v + ε) ⊔ a.step l ε) := by
    refine ⟨_, ?_, span_le ?_, span_le ?_, le_span_sup {(r, l)} _ _⟩
    · legs
    · exact (d.inf_x_le _ _).trans ((total_le_sup (A.tripod k).flag_x.anti (A.tripod l).flag_x.anti (by linarith)).trans
        (sup_le_sup_left le_sup_left _))
    · exact inf_le_left.trans ((a.box ne _ _).trans (sup_le_sup_left le_sup_right _))
  refine (excess_mono _ le_rfl Wa).trans (((0 : A.Point).uniform k).excess_le hc Wx ?_ hW)
  refine ((Exact.inf_le_sup_iff {(r, k)}).1 ?_).resolve_right hv
  rw [top_inf_eq, sup_assoc]
  exact ((proj_le_self_iff (d.isCompl (c + ε))).1 ((proj_mono le_sup_right).trans (d.rem_x _ v))).trans
    (sup_le_sup inf_le_right (by rwa [inf_comm]))

variable {a}

theorem eventually_not_le (h : a ≠ 0) (l) : ∀ᶠ ε in nhdsWithin 0 (.Ioi 0), ∀ s, ¬(A.tripod l).x s ≤ a.step l ε := by
  obtain ⟨k, ne⟩ := exists_ne l
  contrapose! h
  refine step_injective k (funext fun c => ?_)
  obtain hc | hc := le_total c 0
  · simp only [(Point.flag _ k).top hc]
  refine (eq_of_corank_le {(r, k)} (X := (A.tripod k).x c) (Y := a.step k c) ((excess_eq_zero {(r, k)}).1 (le_zero_iff.1 ?_))
    (((0 : A.Point).corank k hc).trans (a.corank k hc).symm).le (by simp [a.corank k hc])).symm
  refine ge_of_tendsto_of_frequently ?_ ((h.and_eventually self_mem_nhdsWithin).mono fun ε ⟨⟨s, h⟩, e⟩ => a.near_zero ne e h hc)
  exact ((ENNReal.continuous_ofReal.comp (by fun_prop)).tendsto' _ _ (by simp)).mono_left nhdsWithin_le_nhds

theorem piece_sup_step (h : a ≠ 0) (k) (hs : 0 ≤ s) (c) : (A.tripod k).deg (s + c) ⊓ (A.tripod k).x s ⊔ a.step k c = ⊤ := by
  obtain ⟨l, ne⟩ := exists_ne k
  refine top_unique (le_of_excess_le_fun {(r, k)} (A.unit * ·) ?_)
  filter_upwards [eventually_not_le h l, self_mem_nhdsWithin] with ε H (e : 0 < ε)
  have : ⊤ ≤ a.step k (c - ε) ⊔ (A.tripod k).deg (s + c) ⊓ (A.tripod k).x s := by
    refine ((Exact.inf_le_sup_iff {(r, k)}).1 ?_).resolve_right (H (s + c))
    rw [← (A.tripod k).flag_x.top le_rfl, sup_comm (a.step k _), sup_assoc]
    exact (le_total_of_eq _ _ (zero_add _)).trans (((A.isGraph ne.symm).total_le_piece_sup hs c).trans
      (sup_le_sup_left (by simpa using a.box ne.symm (c - ε) ε) _))
  rw [← top_unique this, sup_comm _ (a.step k c)]
  exact (excess_sup_sup_le _ _ _ _).trans (by simpa using (a.flag k).excess_le (a.corank k) (sub_le_self c e.le))

theorem rank_piece_step (h : a ≠ 0) (k) (t) (hs : 0 ≤ s) (hc : 0 ≤ c) :
    rank {(r, k)} ((A.tripod k).deg t ⊓ (A.tripod k).x s ⊓ a.step k c) = .ofReal ((A.tripod k).unit * (t - s - c)) := by
  have := A.unit_pos
  have large {t} (l : s + c ≤ t) :
      rank {(r, k)} ((A.tripod k).deg t ⊓ (A.tripod k).x s ⊓ a.step k c) = .ofReal ((A.tripod k).unit * (t - s - c)) := by
    have e : (A.tripod k).deg t ⊓ (A.tripod k).x s ⊔ a.step k c = ⊤ :=
      top_unique ((piece_sup_step h k hs c).ge.trans (by gcongr; exact (A.tripod k).mono l))
    have H := excess_add_rank_inf {(r, k)} ((A.tripod k).deg t ⊓ (A.tripod k).x s) (a.step k c)
    rw [← excess_sup_self {(r, k)}, e, a.corank k hc, (A.tripod k).rank_piece t hs] at H
    rw [mul_sub _ _ c, ENNReal.ofReal_sub _ (mul_nonneg (A.tripod k).unit_pos.le hc), ← H, A.unit_eq]
    simp
  obtain l | l := le_total (s + c) t
  · exact large l
  rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (A.tripod k).unit_pos.le (by linarith)), ← le_zero_iff]
  exact (rank_mono _ (inf_le_inf_right _ (inf_le_inf_right _ ((A.tripod k).mono l)))).trans (by simp [large le_rfl])

variable (a) (k)

@[simps deg x] def graded : Graded L (r, k) :=
  { (A.tripod k).toGraded with
    x := a.step k, flag_x := a.flag k, lies_x := a.lies k
    rank_piece := fun t c hc => by
      obtain rfl | h := eq_or_ne a 0
      · exact (A.tripod k).rank_piece t hc
      · simpa [(A.tripod k).flag_x.top] using rank_piece_step h k t le_rfl hc }

@[simp] theorem graded_unit : (a.graded k).unit = A.unit := A.unit_eq k
@[simp] theorem graded_zero : (0 : A.Point).graded k = (A.tripod k).toGraded := rfl

end Point
end GaussianFoundations.Lines.Line

import Gln.GaussianModel.Foundations.Motives.FlagGeometry.FiniteFlagDensity
import Gln.GaussianModel.MaassForms.HardSubspace.OrthogonalCopies.TransposeDefects
import Gln.GaussianModel.MaassForms.HardSubspace.OrthogonalCopies.NearlySemistable
import Gln.GaussianModel.MaassForms.HardSubspace.OrthogonalCopies.SiteSelection
import Gln.GaussianModel.MaassForms.HardSubspace.CompatibleFlags

noncomputable section
namespace Maass.HardSubspace₂.Copies
open GaussianFoundations GaussianFoundations.Flag Lin.Sub Function
variable {L : Lin} [Ranked L] {ι κ α S I : Type} [Fintype ι] [Finite κ] [Finite α] [Fintype S] [DecidableEq S]

def widen (e : ι × ι ≃ κ) (a : GaussianFoundations.Flag (L.Sub (ι × α))) : GaussianFoundations.Flag (L.Sub (κ × α)) :=
  (a.map (repeats ι)).map (relabel ((Equiv.prodAssoc ..).symm.trans (e.prodCongr (.refl α))))

theorem mem_widen (e : ι × ι ≃ κ) (a : GaussianFoundations.Flag (L.Sub (ι × α))) (t x) : x ∈ widen e a t ↔ ∀ j, (fun p => x (e (j, p.1), p.2)) ∈ a t := by
  simp [widen]

theorem exists_tight [DecidableEq ι] {T : Letters ι} (h : T.Spans) : ∃ l > (0 : ℝ), ∀ {L : Lin} [Ranked L] {N} {s : Fin N} {y : GaussianFoundations.Flag (L.Sub _)},
    (∀ p ∈ T, Lowers (atSite s (ofMatrix p.1)) p.2 y y) → Tight s y l := by
  choose m w using h
  obtain ⟨l, b⟩ := Finite.exists_le (uncurry m)
  refine ⟨l + 1, by positivity, fun {L _ N s y} o i j t => ?_⟩
  have {g k} (w : T.Word g k) : Lowers (atSite s (ofMatrix g)) k y y := by
    induction w with
    | one => exact fun t x m => by simpa [Matrix.one_apply] using m
    | mul p _ ih =>
      intro t x m; have := o _ p _ (mem_comap.1 (ih t m))
      simp only [mem_comap, atSite_app, ofMatrix_app, update_self, update_idem, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul] at this ⊢
      convert this using 2; exacts [by push_cast; ring, Finset.sum_comm]
  exact (this (w i j) t).trans (by gcongr; exact_mod_cast Nat.le_succ_of_le (b (i, j)))

variable [Nonempty ι] {y z : GaussianFoundations.Flag (L.Sub (S → ι))} {s t : S} {P : Class L} {T : Letters ι} {B c l ε : ℝ}

theorem d2_widen (n : s ≠ t) (h : Plain t y) (k : Plain s z) :
    d2 (widen (.refl _) (expose s y)) (widen (.prodComm ..) (expose t z)) ^ 2 = Nat.card ι * (Nat.card ι * d2 y z ^ 2) := by
  obtain ⟨σ, e⟩ : ∃ σ : Equiv.Perm ((ι × ι) × (S → ι)), ∀ p, σ p = ((p.1.1, p.2 s), update p.2 s p.1.2) :=
    ⟨Involutive.toPerm (fun p => ((p.1.1, p.2 s), update p.2 s p.1.2)) fun _ => by simp, fun _ => rfl⟩
  have a : widen (.refl _) (expose s y) = (widen (.prodComm ..) (expose t y)).map (relabel σ) := by
    ext u x
    have (i : ι) := SetLike.ext_iff.1 (DFunLike.congr_fun h.expose_eq u) fun p => x ((p.1, p.2 s), update p.2 s i)
    simp [mem_widen, e, n, n.symm] at this ⊢; simpa only [this] using forall_comm
  have b : widen (.prodComm ..) (expose t z) = (widen (.prodComm ..) (expose t z)).map (relabel σ) := by
    ext u x
    have (j : ι) := SetLike.ext_iff.1 (DFunLike.congr_fun k.expose_eq u) fun p => x ((p.2 t, p.1), update p.2 t j)
    simp [mem_widen, e, n, n.symm, update_comm n] at this ⊢; exact forall_comm.trans ((forall_congr' this).symm.trans forall_comm)
  rw [a, b, (isEmb_relabel _).d2, widen, widen, (isEmb_relabel _).d2, d2_repeats, d2_expose]

variable [Complete L]

structure IsStar (P : Class L) (T : Letters ι) (c l ε : ℝ) (M : GaussianFoundations.Flag (L.Sub α)) (a : I → GaussianFoundations.Flag (L.Sub (ι × α))) : Prop where
  mem_centre (t : ℝ) : P (M t)
  mem (s : I) (t : ℝ) : P (a s t)
  bounded : ∃ u v, M.LawSupportedIn (.Icc u v)
  obeys (s : I) : ∀ p ∈ T, Lowers (Subquot.mat α (ofMatrix p.1)) p.2 (a s) (a s)
  near (s : I) : a s ≤ (M.map (repeats ι)).shift l ∧ M.map (repeats ι) ≤ (a s).shift l
  far (s : I) : c * (Nat.card ι * Nat.card α) ≤ depth (a s)
  centre (s : I) : d2 (a s) (M.map (repeats ι)) ^ 2 ≤ depth (a s) + ε * (Nat.card ι * Nat.card α)
  right {s t : I} : s ≠ t → d2 (widen (.refl _) (a s)) (widen (.prodComm ..) (a t)) ^ 2 ≤
    Nat.card ι * (depth (a s) + depth (a t) + 4 * ε * (Nat.card ι * Nat.card α))

omit [Complete L] in
theorem d2_le_of_near {y z : GaussianFoundations.Flag (L.Sub α)} (p : 0 ≤ l) (h : y ≤ z.shift l ∧ z ≤ y.shift l) : d2 y z ≤ l * √(Nat.card α) := by
  simpa using d2_le_of_shift (y := y) (z := z) p (fun t => by simpa using le_def.1 h.1 (t + l)) fun t => by simpa using le_def.1 h.2 (t + l)

theorem depth_expose : depth (expose s y) = Nat.card ι * defect s y := by
  rw [depth, ← project, ← (plain_project s y).expose_eq, d2_expose, defect]

structure ProjectionInvariants (P : Class L) (T : Letters ι) (B : ℝ) (y : GaussianFoundations.Flag (L.Sub (S → ι))) : Prop where
  mem (t : ℝ) : P (y t)
  bounded : .const (-B) ≤ y ∧ y ≤ .const B
  obeys (s : S) : ∀ p ∈ T, Lowers (atSite s (ofMatrix p.1)) p.2 y y

theorem ProjectionInvariants.foldr (h : ProjectionInvariants P T B y) (c : P.Closed) (w : List S) : ProjectionInvariants P T B (w.foldr project y) := by
  induction w with
  | nil => exact h
  | cons s w h =>
    have {y z : GaussianFoundations.Flag (L.Sub (S → ι))} (l : y ≤ z) : project s y ≤ project s z := by simpa using project_le (l := 0) (by simpa) s
    exact ⟨project_mem c h.mem s, by simpa using h.bounded.imp this this, fun u p m => (h.obeys u p m).project (by positivity) s⟩

theorem defect_foldr (w : List S) : defect s (w.foldr project y) ≤ defect s y := by
  induction w with
  | nil => rfl
  | cons u w h => exact (defect_project ..).trans h

variable {v : I → S}

variable (v y) in
def projects (u : List I) := (u.map v).foldr project y

theorem plain_projects {u : List I} {s} (m : s ∈ u) : Plain (v s) (projects y v u) := by
  induction m with
  | head => exact plain_project (v s) (projects y v _)
  | tail _ _ h => exact h.project _

theorem projects_erase [DecidableEq I] (R : GaussianFoundations.Flag (L.Sub (S → ι)) → _ → Prop) {u : List I} {s} (m : s ∈ u)
    (h : ∀ w : List S, R (w.foldr project y) (project (v s) (w.foldr project y))) (k : ∀ t a b, R a b → R (project t a) (project t b)) :
    R (projects y v (u.erase s)) (projects y v u) := by
  induction u with
  | nil => cases m
  | cons t u ih =>
    obtain rfl | n := eq_or_ne t s
    · rw [List.erase_cons_head]; exact h _
    · rw [List.erase_cons_tail (by simpa)]; exact k _ _ _ (ih (by grind))

theorem ProjectionInvariants.star [DecidableEq ι] [DecidableEq I] (f : ProjectionInvariants P T B y) (cl : P.Closed) (tight : ∀ {s} {y : GaussianFoundations.Flag (L.Sub (S → ι))}, ProjectionInvariants P T B y → Tight s y l)
    {w : List I} (all : ∀ s, s ∈ w) (nd : w.Nodup) (pos : 0 < c) (big : ∀ s, (c + ε) * Nat.card (S → ι) ≤ defect (v s) y)
    (h : ∀ s u, (s :: u).Nodup → defect (v s) y - ε * Nat.card (S → ι) ≤ defect (v s) (projects y v u)) :
    IsStar P T c l ε (projects y v w) fun s => expose (v s) (projects y v (w.erase s)) := by
  have F u : ProjectionInvariants P T B (projects y v u) := f.foldr cl _
  have side {s u} (m : s ∈ u) : d2 (projects y v (u.erase s)) (projects y v u) ^ 2 ≤ defect (v s) y :=
    projects_erase (d2 · · ^ 2 ≤ _) m defect_foldr fun _ _ _ => (d2_project ..).trans
  have e s := (plain_projects (y := y) (v := v) (all s)).expose_eq
  have low s := h s (w.erase s) (by simp [nd.erase, nd.mem_erase_iff])
  refine ⟨(F _).mem, fun s t => P.reindex (P.right ((F _).mem t)), ⟨-B, B, lawSupportedIn_Icc_iff.2 ⟨?_, fun t l => ?_⟩⟩,
    fun s p m => ((F _).obeys _ p m).expose, fun s => ?_, fun s => ?_, fun s => ?_, fun {s t} n => ?_⟩
  · simpa [GaussianFoundations.Flag.const_apply] using le_def.1 (F w).bounded.1 (-B)
  · simpa [GaussianFoundations.Flag.const_apply, l.not_ge] using le_def.1 (F w).bounded.2 t
  · have := projects_erase (y := y) (v := v) (fun a b => a ≤ b.shift l ∧ b ≤ a.shift l) (all s) (fun w => (tight (f.foldr cl w)).near)
      fun t _ _ k => ⟨project_le k.1 t, project_le k.2 t⟩
    rw [← e s]; simp only [expose, ← map_shift]; exact this.imp (fun _ => by gcongr) fun _ => by gcongr
  · rw [depth_expose]; linear_combination (Nat.card ι : ℝ) * (low s + big s)
  · rw [← e s, d2_expose, depth_expose]; linear_combination (Nat.card ι : ℝ) * (low s + side (all s))
  have ms : s ∈ w.erase t := (List.mem_erase_of_ne n).2 (all s)
  have mt : t ∈ w.erase s := (List.mem_erase_of_ne n.symm).2 (all t)
  have ne : v s ≠ v t := fun e => by
    have := (h s [t] (by simpa)).trans ((e ▸ plain_project (v t) y : Plain (v s) (projects y v [t])).defect_le _)
    rw [d2_self] at this; linarith [big s, mul_pos pos (Nat.cast_pos.2 (Nat.card_pos (α := S → ι)))]
  rw [d2_widen ne (plain_projects mt) (plain_projects ms), depth_expose, depth_expose]
  have s₁ := side ms; rw [List.erase_comm] at s₁
  set u := (w.erase s).erase t
  have nu : (t :: s :: u).Nodup := by simp [u, (nd.erase s).erase, (nd.erase s).mem_erase_iff, nd.mem_erase_iff, n.symm]
  have q := quadrilateral (projects y v u) (projects y v (w.erase s)) (projects y v w) (projects y v (w.erase t))
  rw [d2_comm (projects y v w), d2_comm _ (projects y v u)] at q
  have o : defect (v s) (projects y v u) + d2 (projects y v (s :: u)) _ ^ 2 ≤ _ := (plain_projects (y := y) (all s)).obtuse _
  linear_combination (Nat.card ι : ℝ) ^ 2 * (q + s₁ + side mt + side (all s) + side (all t) + o + h s u nu.of_cons + h t _ nu +
    (plain_projects (y := y) (v := v) (all t)).defect_le (projects y v (s :: u)) + low s + low t)

theorem exists_star [DecidableEq ι] (sp : T.Spans) {D : ℝ} (pos : 0 < D) : ∃ l > 0, ∀ n, ∀ ε ∈ Set.Ioo 0 (D / 100), ∃ N > 0,
    ∀ {L : Lin} [Ranked L] [Complete L] {P : Class L} {y : GaussianFoundations.Flag (L.Sub (Fin N → ι))}, P.Closed → (∀ t, P (y t)) → IsFar (T.power N) (D * N) y →
      ∃ (M : GaussianFoundations.Flag (L.Sub (Fin N → ι))) (a : Fin n → _), IsStar P T (D / 100) l ε M a := by
  obtain ⟨l, pl, tight⟩ := exists_tight sp
  refine ⟨l, pl, fun n ε m => ?_⟩
  obtain ⟨J, window⟩ := exists_window n (c := D / 32) (by positivity) (pow_pos pl 2) m.1
  obtain ⟨N, large⟩ := exists_nat_gt (16 * (J * l) ^ 2 / D)
  have pN : 0 < N := Nat.cast_pos.1 (large.trans_le' (by positivity))
  have : NeZero N := ⟨pN.ne'⟩
  rw [div_lt_iff₀ pos] at large
  refine ⟨N, pN, fun {L _ _ P y} cl mem ⟨⟨B, top, bot⟩, o, far⟩ => ?_⟩
  have f : ProjectionInvariants P T B y := by
    refine ⟨mem, ⟨le_def.2 fun t => ?_, le_def.2 fun t => ?_⟩, fun s p k t x j => ?_⟩
    · rw [GaussianFoundations.Flag.const_apply]; split_ifs with h; exacts [top ▸ y.antitone h, bot_le]
    · rw [GaussianFoundations.Flag.const_apply]; split_ifs with h; exacts [le_top, bot ▸ y.antitone (not_le.1 h).le]
    rw [mem_comap]; convert o (Letters.onSite s p.1, p.2) ⟨s, _, k, rfl⟩ t x j with w
    simp only [atSite_app, ofMatrix_app]
    exact Fintype.sum_of_injective (update w s) (update_injective ..) _ _
      (fun u h => by simp [Letters.onSite, show ¬∀ t, ¬t = s → w t = u t from fun e => h ⟨u s, by grind⟩]) fun i => by simp +contextual [Letters.onSite]
  have p : (0 : ℝ) < Nat.card (Fin N → ι) := mod_cast Nat.card_pos
  have step w s := d2_le_of_near pl.le (tight ((f.foldr cl w).obeys s)).near
  have path (w : List (Fin N)) : d2 y (w.foldr project y) ≤ w.length * l * √(Nat.card (Fin N → ι)) := by
    induction w with
    | nil => simp
    | cons s w h => refine (d2_triangle _ (w.foldr project y) _).trans ((add_le_add h (step w s)).trans_eq (by simp; ring))
  obtain ⟨w, v, h⟩ := window (Fin N) (fun w s => defect s (w.foldr project y) / Nat.card (Fin N → ι))
    (fun w s => ⟨div_nonneg (sq_nonneg _) p.le, by
      rw [div_le_iff₀ p, ← Real.sq_sqrt p.le, ← mul_pow]; exact pow_le_pow_left₀ (d2_nonneg ..) (step w s) 2⟩)
    (fun u w s => by rw [List.foldr_append]; gcongr; exact defect_foldr u) fun w k => by
      have := pow_le_pow_left₀ (d2_nonneg ..) ((path w).trans (by gcongr : _ ≤ J * l * √(Nat.card (Fin N → ι)))) 2
      rw [mul_pow, Real.sq_sqrt p.le] at this
      rw [← Finset.sum_div, le_div_iff₀ p, Fintype.card_fin]
      linear_combination displacement_le y (w.foldr project y) / 8 + this + (Nat.card (Fin N → ι) : ℝ) * (far / 8 + large.le / 16)
  refine ⟨_, _, (f.foldr cl w).star (v := v) cl (fun f => tight (f.obeys _)) List.mem_finRange (List.nodup_finRange n) (by positivity)
    (fun s => (le_div_iff₀ p).1 (by linarith [(h s).1, m.2])) fun s u k => ?_⟩
  have := (h s).2 u (by simpa using k.of_cons.length_le_card) (List.nodup_cons.1 k).1
  rwa [le_div_iff₀ p, sub_mul, div_mul_cancel₀ _ p.ne', List.foldr_append] at this

end Maass.HardSubspace₂.Copies

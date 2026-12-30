import Gln.GaussianModel.Varieties.Descent.ThreeBundles
import Gln.GaussianModel.Varieties.Descent.SmoothingKernel
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2000
noncomputable section
namespace GaussianVarieties.Descent
open GaussianCohomology Formula GaussianFoundations.Laurent Filter Topology
open GaussianFoundations (Site)
open Heart (Bundle Probes)
variable {F R N J V ι : Type} [OpField F] [Algebra Qbar F] [OpField R] [Ring N] {S : Blocks} {𝒰 : Ultrafilter ℕ}

abbrev imposed (m : Option J → Submodule N N) (j : ι → Option J) (c : ι → N) := ⨅ k, pre ((j k).elim ⊥ (m <| some ·)) (c k)

instance instFiniteSubtypeMemSubmoduleElimBot (m : J → Submodule N N) [h : ∀ j, Module.Finite N (m j)] (j : Option J) : Module.Finite N ↥(j.elim ⊥ m) :=
  j.rec (inferInstanceAs (Module.Finite N (⊥ : Submodule N N))) fun _ => h _

namespace Flat
variable [Fintype ι] [DecidableEq ι] (j : ι → Option J) (c : ι → N)

abbrev problem : Flat J N := ⟨(Option.bind · j), fun k a => a.elim (k.elim 1 c) fun a => if k = some a ∧ j a ≠ none then -1 else 0⟩

theorem map_problem {N' : Type} [Ring N'] (φ : N →+* N') : (problem j c).map φ = problem j (φ <| c ·) :=
  congrArg (Flat.mk _) (by ext (_ | k) (_ | a) <;> simp [apply_ite φ])

private theorem exists_unknowns [AddCommGroup V] [Module N V] (m : Option J → Submodule N V) (x : V) (f : V → ι → V) :
    (∃ v : Option ι → V, (∀ a, v a ∈ m (a.bind j)) ∧ (∀ k, f (v none) k = if j k = none then 0 else v k) ∧ v none = x) ↔ x ∈ m none ∧ ∀ k, f x k ∈ (j k).elim ⊥ (m <| some ·) := by
  refine ⟨fun ⟨v, a, b, e⟩ => e ▸ ⟨a none, fun k => ?_⟩, fun h => ⟨(·.elim x (f x)), Option.forall.2 ⟨h.1, fun k => ?_⟩, fun k => ?_, rfl⟩⟩
  · have := a k; cases e : j k <;> simp_all
  all_goals have := h.2 k; cases e : j k <;> simp only [e, Option.elim, Submodule.mem_bot] at this <;> simp [e, this]

theorem eval_problem (m) : (problem j c).eval m = m none ⊓ imposed m j c := Submodule.ext fun x => by
  simpa [eval, mem_solve, Fintype.sum_option, ite_and, add_eq_zero_iff_eq_neg, neg_ite] using exists_unknowns j m x (· * c ·)

theorem val_problem [AddCommGroup V] [Module R V] (x : Marked R N J V) : x.val (problem j c).formula = x.sol (.range fun k => (j k, fun _ : Unit => c k)) := by
  ext v
  trans v () ∈ x.part none ∧ ∀ k, x.act (.op (c k)) (v ()) ∈ (j k).elim ⊥ (x.part <| some ·)
  · rw [← exists_unknowns j x.part (v ()) fun v k => x.act (.op (c k)) v]
    refine exists_congr fun w => (and_congr_left' (mem_sol ..)).trans ?_
    simp [Fintype.sum_option, apply_ite MulOpposite.op, apply_ite x.act, DFunLike.ite_apply, ite_and, add_eq_zero_iff_eq_neg, neg_ite, funext_iff, and_assoc, Unique.forall_iff (α := Unit)]
  rw [Marked.mem_sol, Set.forall_mem_range, Unique.forall_iff (α := Unit)]
  exact and_congr_right fun t => forall_congr' fun k => by cases j k <;> simp [x.act_top _ t]
end Flat

theorem Shows.dim_eq [AddCommGroup V] [Module R V] {e : R} {N ρ} {h : Unfolds V e N} {x : Marked R R J V} {m} (s : Shows ρ h x m) (t : Flat J R) :
    rdim R (x.val t.formula) = N * rdim R ((t.map ρ).eval m) := by rw [s.val, Unfolds.rdim_push_eq_mul _ (s.eval_le t)]

variable [Algebra Qbar R] [Nonempty S.ι]

namespace Rig
variable {γ : Germs F R} {K : Probes R S.width} {L : ℕ} (P : Rig K γ.n L) {C : ℝ} {grid : Finset ℤ} [Fintype ι] [DecidableEq ι]
local notation "𝕌" => UltraPower R γ.filter

omit [Nonempty S.ι] [Fintype ι] [DecidableEq ι] in
private theorem defects_eq {n} (pos : 0 < n) (j : ι → Option S.Spot) (c : ι → R) : Heart.defects n (.range fun k => (j k, fun _ : Unit => c k)) grid =
    ∑ a ∈ grid, Problem.homology (.range fun k => ((j k).elim .zero (·.mark), fun _ : Unit => c k)) (S.units n) (rounded (fun _ => (a : ℝ)) n) := by
  refine Finset.sum_congr rfl fun a _ => .trans ?_ (homology_problem ..).symm
  refine homology_congr (z := fun j => Heart.times (1 ⊗ₜ axis S n j)) (Y := ⊥)
    (X := fun k => ((S.lineSpace R (S.units n) fun i => (a + k) * unit S n i).reindex Blocks.Spot.mark).sol (.range fun k => (j k, fun _ : Unit => c k))) fun k _ => ⟨?_, rfl⟩
  rw [show rounded (fun _ => (a : ℝ)) n + (k : ℤ) • unit S n = fun i => (a + k) * unit S n i from funext fun i =>
    (congrArg (· + _) (.trans (congrArg Int.ceil (by rw [Int.cast_mul, Int.cast_natCast])) (Int.ceil_intCast (R := ℝ) (a * unit S n i)))).trans (add_mul ..).symm]
  ext v
  rw [Marked.mem_sol, Problem.mem_sol, Set.forall_mem_range, Set.forall_mem_range]
  exact and_congr .rfl (forall_congr' fun k => by cases j k <;> simp [Blocks.Mark.map_zero (S.units_pos pos)])

set_option maxHeartbeats 1000000 in
theorem balances (B : K.Balances S L C grid) (pos : 0 < C) (j : ι → Option S.Spot) {c : ι → 𝕌} (lc : Lies P.sitesᶜ c) (t : Flat S.Spot 𝕌) (lt : Lies P.sitesᶜ t.coef) :
    letI x := P.src.marks γ.filter 0; letI y := P.tgt.marks γ.filter 0; letI M := P.mid.marks γ.filter; letI W := Flat.problem j c
    letI ε := C / P.C * ∑ a ∈ grid, γ.all.defect (.range fun k => ((j k).elim .zero (·.mark), fun _ : Unit => c k)) fun _ => (a : ℝ)
    rdim 𝕌 (t.eval x) ≤ 2 * rdim 𝕌 (t.eval y) ∧ exc (W.eval y) (t.eval y) ≤ 2 * exc (W.eval x) (t.eval x) + ε ∧
      |∑ a ∈ .range (L + 1), rdim 𝕌 (W.eval (M a)) - rdim 𝕌 (W.eval x) - rdim 𝕌 (W.eval y)| ≤ ε ∧
      ∀ a : ℕ, a + S.width < L → homology (act <| (P.mid.v.var γ.filter).x ·) (fun k => W.eval (M (a + k))) ⊥ ≤ ε := by
  choose c₀ ec oc using fun k => exists_lift P.countable (lc.apply k)
  choose t₀ et ot using fun k p => exists_lift P.countable ((lt.apply k).apply p)
  obtain ⟨D, d, cD, l⟩ := Lies.exists_countable (show Lies P.sitesᶜ (c₀, t₀) by simpa only [lies_prod, lies_pi] using ⟨oc, ot⟩)
  obtain ⟨H, h, fix⟩ := exists_adapted R P.countable cD (Set.subset_compl_iff_disjoint_left.1 d)
  simp only [lies_prod, lies_pi] at l
  have hM := h.mono (D := P.mid.sites) fun _ => .inr
  let W i := Flat.problem j (c₀ · i)
  let T i : Flat S.Spot R := ⟨t.mark, (t₀ · · i)⟩
  have eW (m : Option S.Spot → ℕ → Submodule R R) [∀ j i, Module.Finite R (m j i)] : (Flat.problem j c).eval (lim γ.filter <| m ·) = lim γ.filter fun i => (W i).eval (m · i) := by
    rw [← funext ec, ← Flat.map_problem, ← Flat.lim_eval]; exact congrArg _ (funext fun i => congrArg (Flat.eval · _) (Flat.map_problem j c₀ (Pi.evalRingHom _ i)))
  have eT (m : Option S.Spot → ℕ → Submodule R R) [∀ j i, Module.Finite R (m j i)] : t.eval (lim γ.filter <| m ·) = lim γ.filter fun i => (T i).eval (m · i) :=
    ((Flat.lim_eval ⟨t.mark, t₀⟩ γ.filter m).trans (by simp only [Flat.map, et])).symm
  have lim := (tendsto_finsetSum grid fun a _ => γ.all.tendsto_defect (fun k => (j k).elim .zero (·.mark)) (fun k (_ : Unit) => c k) (fun k _ => c₀ k) (fun k _ => ec k)
    fun _ => (a : ℝ)).const_mul (C / P.C)
  generalize he : (fun i : ℕ => C / P.C * _) = ε at lim
  have ev : ∀ᶠ i in γ.filter, letI x := (P.src.marksAt 0 · i); letI y := (P.tgt.marksAt 0 · i); letI M a := (P.mid.marksAt a · i)
      rdim R ((T i).eval x) ≤ 2 * rdim R ((T i).eval y) ∧ exc ((W i).eval y) ((T i).eval y) ≤ 2 * exc ((W i).eval x) ((T i).eval x) + ε i ∧
      |∑ a ∈ .range (L + 1), rdim R ((W i).eval (M a)) - rdim R ((W i).eval x) - rdim R ((W i).eval y)| ≤ ε i ∧
      ∀ a : ℕ, a + S.width < L → homology (act <| (P.mid.v.varAt i).x ·) (fun k => (W i).eval (M (a + k))) (fun _ => ⊥) ≤ ε i := by
    classical
    obtain ⟨s, _, us⟩ := t.exists_uses
    refine (γ.tendsto.eventually (B (s ∪ (Finset.univ.image j).eraseNone))).mono fun i B => ?_
    obtain ⟨one, B⟩ := B (stage S (γ.n i) H) Unit (T i).formula ((us _).1.mono (by simp))
    obtain ⟨two, three, four⟩ := B (.range fun k => (j k, fun _ => c₀ k i)) ⟨Set.finite_range _, by rintro p _ ⟨k, e⟩; simpa using .inr ⟨k, congr($e.1)⟩⟩
    have x := P.src.shows' P.src_eq (h.mono fun _ m => .inl (.inl m)) i le_rfl
    have y := P.tgt.shows' P.tgt_eq (h.mono fun _ m => .inl (.inr m)) i le_rfl
    rw [Nat.cast_zero] at x y
    have fW : (W i).map (Heart.odd (moveBy H)) = W i := (Flat.map_problem j _ (Heart.odd (moveBy H)).toRingHom).trans (congrArg _ (funext fun k => fix _ (l.1 k i)))
    have fT : (T i).map (Heart.odd (moveBy H)) = T i := congrArg (Flat.mk _) (funext₂ fun k p => fix _ (l.2 k p i))
    obtain ⟨size, vol⟩ := P.size_eq i H
    have := P.pos
    have e : C * Fintype.card (stage (R := R) S (γ.n i) H).μ * Heart.defects (γ.n i) (.range fun k => (j k, fun _ : Unit => c₀ k i)) grid = Probe.size S P.C (γ.n i) * ε i := by
      have := γ.vol_pos S i
      rw [defects_eq (γ.pos i), size, ← he]; simp only [Germs.scaled, ← Finset.sum_div, Heart.Stage.vol]; field_simp
    have p : (0 : ℝ) < Probe.size S P.C (γ.n i) := by rw [size]; positivity
    replace two := two 0 L.zero_le
    have dim {V : Type} [AddCommGroup V] [Module R V] (x : Marked R R S.Spot V) : x.dim (.range fun k => (j k, fun _ : Unit => c₀ k i)) = rdim R (x.val (W i).formula) := by
      rw [Flat.val_problem]; rfl
    simp only [e, dim, ← Flat.val_problem] at two three four
    rw [x.dim_eq, y.dim_eq, fT, mul_left_comm] at one
    rw [x.exc, y.exc, (P.mid.shows' P.mid_eq hM i L.zero_le).exc, fW, fT, mul_left_comm 2, ← mul_add] at two
    rw [Finset.sum_congr rfl fun a l => (P.mid.shows' P.mid_eq hM i (Finset.mem_range_succ_iff.1 l)).dim_eq _, x.dim_eq, y.dim_eq, fW, ← Finset.mul_sum, ← mul_sub, ← mul_sub,
      abs_mul, Nat.abs_cast] at three
    refine ⟨le_of_mul_le_mul_left one p, le_of_mul_le_mul_left (le_of_add_le_of_nonneg_left two (mul_nonneg (by positivity) (mul_nonneg p.le (relDim_nonneg₃ ..)))) p,
      le_of_mul_le_mul_left three p, fun a l => le_of_mul_le_mul_left (le_of_eq_of_le ?_ (four a (by omega))) p⟩
    let Z : Flat S.Spot R := @Flat.mk _ _ Empty Empty _ _ Empty.elim 0
    have z m : (Z.map (Heart.odd (moveBy H))).eval m = ⊥ := eq_bot_iff.2 fun _ ⟨_, _, _, e⟩ => e.symm
    have z' {V : Type} [AddCommGroup V] [Module R V] (x : Marked R R S.Spot V) : x.val Z.formula = ⊥ := eq_bot_iff.2 fun _ ⟨_, _, e⟩ => e.symm
    have := P.mid.defect_eq (i := i) (a := a) hM (by omega) (by omega) (W i) Z
    simp only [z, z'] at this
    rw [fW, (P.mid.unfolds i).card.symm.trans (P.mid.scaled P.mid_eq i).card] at this
    exact this.symm
  simp only [← relDim_bot] at ev ⊢
  simp only [eW, eT, Pi.bot_def, ← lim_bot]
  exact ⟨le_of_tendsto_of_tendsto (tendsto_excess₂ ..) ((tendsto_excess₂ ..).const_mul 2) (ev.mono fun _ => (·.1)),
    le_of_tendsto_of_tendsto (tendsto_excess₂ ..) (((tendsto_excess₂ ..).const_mul 2).add lim) (ev.mono fun _ => (·.2.1)),
    le_of_tendsto_of_tendsto (((tendsto_finsetSum _ fun _ _ => tendsto_excess₂ ..).sub (tendsto_excess₂ ..)).sub (tendsto_excess₂ ..)).abs lim (ev.mono fun _ => (·.2.2.1)),
    fun a l => le_of_tendsto_of_tendsto (tendsto_homology γ.filter (fun j i => (P.mid.v.varAt i).x j) ..) lim (ev.mono fun _ => (·.2.2.2 a l))⟩
end Rig

namespace Probe
variable {K : Bundle R S.width} {n : ℕ → ℕ} {L : ℕ} (P : Probe K n L) {T : Set Site}

variable (𝒰) in
abbrev total (j : Option S.Spot) := lim 𝒰 P.totalAt ⊓ lim 𝒰 fun i => (P.v.real i).cond (spot (n i) j)

omit [Nonempty S.ι] in
theorem total_none : P.total 𝒰 none = lim 𝒰 P.totalAt := inf_of_le_left (lim_mono fun _ _ _ => (Real.mem_cond _).2 fun _ => trivial)

omit [Nonempty S.ι] in
theorem marks_eq (a j) : P.marks 𝒰 a j = P.total 𝒰 j ⊓ (P.v.var 𝒰).deg a := by rw [marks, lim_inf, lim_inf, lim_span, inf_right_comm]; rfl

omit [Nonempty S.ι] in
theorem lies_total : Lies P.sites (P.total 𝒰) := lies_pi.2 fun _ => lies_of_keeps P.countable fun _ l => let ⟨_, e, l⟩ := exists_lift P.countable l
  e ▸ keeping_inf (keeps_lim fun i => (P.off_keeps (l i)).1) (keeps_lim fun i => Real.keeps_cond _ ((l i).mono fun _ m k => m (.inl (.inl k))))

theorem actions_keep (d : Disjoint P.sites T) (j) : P.v.actions T 𝒰 ≤ keeping (P.total 𝒰 j) := fun x m => by
  have t : x ∈ keeping (lim 𝒰 P.totalAt) := sup_le (α := Subring _) (limRing_le (keeping <| P.totalAt ·) (fun _ => Set.union_subset P.forms_keep fun _ l =>
    (P.off_keeps (Lies.mono l d.subset_compl_left)).1) fun _ => keeps_lim) (Subring.closure_le.2 (by
      rintro _ (⟨j, rfl⟩ | ⟨j, rfl⟩); exacts [keeps_lim fun _ => P.forms_keep ⟨_, _, axis_mem .., rfl⟩, keeps_lim fun _ => P.e_keeps])) m
  obtain _ | p := j
  exacts [P.total_none ▸ t, keeping_inf t (P.v.actions_keep (d.mono_left fun _ k => .inl (.inl k)) p.mark m)]

theorem sum_degrees {x} (m : x ∈ lim 𝒰 P.totalAt) : ∑ a ∈ .range (L + 1), x * (P.v.var 𝒰).e a = x := by
  refine .trans ?_ ((projects_lim fun i => projects_span (P.v.real i).top_idem).mul (lim_mono (fun _ => inf_le_left.trans inf_le_left) m))
  rw [← Finset.mul_sum]
  refine congrArg _ ((map_sum ..).symm.trans (congrArg _ (funext fun i => (Finset.sum_apply ..).trans ((map_sum (P.v.op i) ..).symm.trans
    ((P.v.op_congr (ψ := .id) fun s m v k => ?_).trans (Real.op_id _))))))
  lift s to ℕ using (Finset.mem_Icc.1 m).1
  simp [P.v.proj_apply k, show s ≤ L by simpa [P.L_eq] using m, P.v.cut_apply k, P.L_eq]

omit [Nonempty S.ι] in
theorem sol_eq (j : ι → Option S.Spot) {c : ι → UltraPower R 𝒰} (l : ∀ k, Lies P.sitesᶜ (c k)) :
    lim 𝒰 P.totalAt ⊓ P.v.sol id (.range fun k => ((j k).elim .zero (·.mark), fun _ => c k)) = P.total 𝒰 none ⊓ imposed (P.total 𝒰) j c := by
  have z : lim 𝒰 P.totalAt ⊓ P.v.mark 𝒰 .zero = ⊥ := by
    rw [← lim_inf, ← lim_bot]
    exact congrArg _ (funext fun i => eq_bot_iff.2 fun x m => (Real.vector_eq_zero _ m.1.1.1).1 (by simpa [Real.cond_eq, markSpace, Blocks.Mark.map_zero (S.units_pos (P.v.n_pos i))] using m.2))
  rw [total_none]
  refine Submodule.ext fun x => and_congr_right fun t => (P.v.mem_sol.trans Set.forall_mem_range).trans (.trans (forall_congr' fun k => ?_) (Submodule.mem_iInf _).symm)
  replace t := (keeps_apart ((P.lies_total.apply none).apart (l k) disjoint_compl_right) x (P.total_none.ge t)).1
  cases j k
  exacts [(and_iff_right t).symm.trans (SetLike.ext_iff.1 z _), (and_iff_right t).symm]
end Probe
end GaussianVarieties.Descent

import Gln.GaussianModel.LanglandsGroup.Group.FrobeniusClasses
import Gln.GaussianModel.LanglandsGroup.PrimeDivisors.DivisorsOnCover

namespace LanglandsGroupTheory
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places GaussianFoundations.Graphs Filter Topology MeasureTheory Set
open Maass.Legs (CoverPoint)
open GaussianFoundations.Motives.GaloisCurveConstruction (toBase)

variable {L D : Lin} [World L] [World D] [Sheaves D] [Places D] {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z} {p : Nat.Primes} {z : Z} {ℓ : ℝ}

namespace Group

theorem ae_val_ne {J : D.Place → ℝ} {X Y : D.Sub Unit} (one : Primes.DegreeOne J) (h : excMod J X Y = 1 - rk Y) (r : rk Y < 1) :
    ∀ᵐ v, 0 < J v → val v X ≠ val v Y := by
  have le v a : excessAtDepth X Y v a ≤ 1 - rk Y := (excessAt_le_excess ..).trans (sub_le_sub_right (rk_le_one _) _)
  have := (integral_eq_iff_of_ae_le (integrable_excessUpToDepth X Y one.integrable) (one.integrable.mul_const (1 - rk Y)) (.of_forall fun v =>
    (excessUpToDepth_le_mul X Y v (one.nonneg v)).trans (mul_le_mul_of_nonneg_left (le ..) (one.nonneg v)))).1 (by rwa [integral_mul_const, one.integral, one_mul])
  filter_upwards [this, ae_excAt_zero X Y] with v e zero pos same
  obtain ⟨b, small, b0, l⟩ := ((((continuousWithinAt_excessAtDepth X Y v 0).mono Ioi_subset_Ici_self).eventually
    (gt_mem_nhds (a := 1 - rk Y) (by simpa [zero, same]))).and (Ioo_mem_nhdsGT pos)).exists
  have full := (integral_eq_iff_of_ae_le (μ := volume.restrict (Ioc 0 (J v))) ((monotone_excAt X Y v).intervalIntegrable (μ := volume) (a := 0) (b := J v)).1
    (integrable_const (1 - rk Y)) (.of_forall (le v))).1 (e.trans (by simp [pos.le]))
  obtain ⟨a, m, k⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae (by simpa) (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right l.le) full)
  exact ((monotone_excAt X Y v m.2).trans_lt small).ne k

def periodic {c : Curve D .line} {v} (l : Flow.line.HasLength (c.stab v) ℓ) : c.Periodic :=
  ⟨v, Flow.line.real ℓ, l.pos, le_antisymm (fun u m => (l.dvd u m).imp fun n e => Flow.line.ext (by simp [e]))
    (Subgroup.zpowers_le.2 (l.mem.elim fun _ h => h.2 ▸ h.1))⟩

theorem exists_val_eq {c : Curve D Z} {v v' : c.Periodic} (h : v ≈ v') : ∃ θ, ∀ X Y : D.Sub Unit, c.Alg X → c.Alg Y →
    val v.place X = val v.place Y → val v'.place (c.tr θ X) = val v'.place (c.tr θ Y) := h.imp fun θ h X Y x y e => by
  have key (P : D.Sub Unit × D.Sub Unit) (m : P ∈ closure ({X | c.Expr X} ×ˢ {X | c.Expr X})) :
      rk (val v.place P.1 ⊔ val v.place P.2) = rk (val v'.place (c.tr θ P.1) ⊔ val v'.place (c.tr θ P.2)) := by
    have a : closure ({X | c.Expr X} ×ˢ {X | c.Expr X}) ⊆ {X : D.Sub Unit | c.Alg X} ×ˢ {X : D.Sub Unit | c.Alg X} := closure_prod_eq.le
    have k : ContinuousOn (fun X : D.Sub Unit => val v'.place (c.tr θ X)) {X | c.Alg X} := (val _).continuous.comp_continuousOn (c.tr θ).continuousOn
    have k₁ := k.comp (f := Prod.fst) continuousOn_fst fun _ m => (a m).1
    have k₂ := k.comp (f := Prod.snd) continuousOn_snd fun _ m => (a m).2
    have k' := continuous_rk.comp_continuousOn (k₁.sup k₂)
    have k₀ : Continuous fun P : D.Sub Unit × D.Sub Unit => rk (val v.place P.1 ⊔ val v.place P.2) :=
      continuous_rk.comp ((val _).continuous.fst'.sup (val _).continuous.snd')
    suffices h : _ by have := EqOn.of_subset_closure h k₀.continuousOn k' subset_closure le_rfl m; simpa only [Function.comp_apply] using this
    rintro ⟨X, Y⟩ m
    obtain ⟨g, o⟩ := exists_on_compl c.σ.countable (X.prod Y)
    rw [Lax.map_prod] at o
    have := h ⟨Bool, fun b => perm g (bif b then X else Y), fun b => c.C.expr_perm g (b.rec m.2 m.1), fun b => by
      cases b
      · convert (On _).comap (f := .inr) o; ext; simp
      · convert (On _).comap (f := .inl) o; ext; simp⟩ 1
    simpa [Curve.Family.share, Curve.Family.span, val_perm, ← Hom.map_sup, c.alg_of_expr m.1, c.alg_of_expr m.2] using this
  have := key (X, Y) (closure_prod_eq.ge ⟨x, y⟩)
  have r : rk X = rk Y := by simpa using congrArg rk e
  simp only [e, sup_idem] at this
  exact (eq_of_le_of_rk_le le_sup_left (by simp [← this, r])).trans (eq_of_le_of_rk_le le_sup_right (by simp [← this])).symm

variable [Integers.Large L]

theorem exists_even [Sheaves L] [Places L] (N : Cover Θ Z) (p) :
    ∃ C J, Primes.IsEven N.field.toClass (Primes.Translates N.field.toClass (N.act · ·)) p C J :=
  have ⟨_, _, _, _, ⟨R⟩⟩ := CoversAreCurves.out N
  have ⟨_, l, _⟩ := Maass.Legs.Frozen.exists_place (Motives.GaloisCurveConstruction.arithmetic R) p
  ⟨_, Primes.exists_isEven R l⟩

theorem exists_moves {c : Curve D .line} (a : c.Arithmetic) (ψ : Ext L D)
    (h : ∀ X : L.Sub Unit, Θ.field X → c.Alg (ψ X) ∧ ∀ u, c.tr u (ψ X) = ψ (Θ.cover.act u X)) {v} (l : Flow.line.HasLength (c.stab v) (Real.log p)) :
    ∃ X : L.Sub Unit, Θ.field X ∧ ∃ u, val v (ψ (Θ.cover.act u X)) ≠ val v (ψ X) := by
  have := Crossings.arith a
  obtain ⟨C, J, even⟩ := exists_even Θ.cover p
  let j := ψ.toFieldEmbedding.toPartialFieldEmb Θ.field
  obtain ⟨J', i⟩ := Primes.exists_image (j := j) (fun _ _ _ _ b => ⟨ψ.bdl_iff.2 b, ψ.ht_eq b⟩) (hasPackings (le_inf Θ.constants_le le_rfl))
    ((SubField.Swaps.of_hasSwaps (k := constants L) HasCopies.swaps).mono (le_inf Θ.constants_le le_rfl) le_top) even.1 even.isOver
  have steady ε (e : 0 < ε) : ∃ X Y : ℝ → L.Sub Unit, (∀ A ∈ [X, Y], Θ.field (A 0) ∧ ∀ u, Θ.cover.act u (A 0) = A (Flow.line.pos u)) ∧
      Crossings.Steady J' (Real.log p) ε (ψ <| X ·) (ψ <| Y ·) :=
    have ⟨X, Y, x, y, s⟩ := even.steady ε e
    have mem {A : ℝ → L.Sub Unit} (k : Primes.Translates Θ.field.toClass (Θ.cover.act · ·) (A <| Flow.line.pos ·)) t : Θ.field (A t) :=
      (congrArg (Θ.field ·) (k.2 (Flow.line.real t))).mp (Θ.cover.act.mem _ k.1)
    ⟨X, Y, by simpa using ⟨x, y⟩, Primes.steady_map s j.toPartialRankEmbedding (mem x) (mem y) (i.heights ·) i.excMod_eq⟩
  have eq := c.ord_eq (p := p) i.target.nonneg i.target.integral fun ε e => by
    obtain ⟨X, Y, k, s⟩ := steady ε e
    have x := k X (by simp)
    have y := k Y (by simp)
    exact ⟨_, _, (h _ x.1).1, (h _ y.1).1, fun u => ⟨by rw [(h _ x.1).2, x.2], by rw [(h _ y.1).2, y.2]⟩, s⟩
  have P := log_prime_pos p
  obtain ⟨X, Y, k, s⟩ := steady _ (half_pos P)
  obtain ⟨y, act⟩ := k Y (by simp)
  have apart := s.apart (t := Real.log p / 2) fun n => le_abs.2 <| (le_or_gt n 0).imp
    (fun h => by nlinarith [show (n : ℝ) ≤ 0 from mod_cast h]) fun h => by nlinarith [show 1 ≤ (n : ℝ) from mod_cast h]
  obtain ⟨w, pos, lies, e, ne⟩ := ((Crossings.frequently_ord c p).and_eventually ((Crossings.ae_over c p).and (eq.and
    (ae_val_ne i.target apart (by nlinarith [s.ht_lt, ht_inf_le (s.bdl 0).1 (s.bdl 0).2]))))).exists
  obtain ⟨θ, k⟩ := exists_val_eq (a.zeros.orbit (periodic l) (periodic (lies pos).length) rfl)
  have m u := h _ (Θ.cover.act.mem u y)
  refine ⟨_, Θ.cover.act.mem θ⁻¹ y, Flow.line.real (Real.log p / 2), fun same => ne (e ▸ pos) ?_⟩
  rw [Θ.cover.act.apply_apply _ _ y, mul_comm'] at same
  have := k _ _ (m _).1 (m _).1 same
  rwa [(m _).2, (m _).2, Θ.cover.act.apply_apply _ _ y, Θ.cover.act.apply_apply _ _ y, inv_mul_cancel_right, inv_mul_cancel, act, act] at this

def point (N : Cover Θ Z) (ψ : Ext L D) (v : D.Place) : CoverPoint N (Fib v) :=
  ⟨fun X => val v (ψ X), N.act.constants_le, by simp, fun _ _ l => (val v).le_comap (ψ.le_comap l), fun g _ _ => by rw [ψ.map_perm, val_perm],
    fun f _ n => by rw [ψ.map_map, val_map v f (ψ.neutral_iff.2 n)]⟩

theorem hasLength_point (R : Realisation N D) {v} (l : Z.HasLength (R.curve.stab v) (Real.log p)) :
    Z.HasLength (point N R.ext v).periods (Real.log p) := by
  obtain ⟨z, m, pos⟩ := l.mem
  obtain ⟨X, k, u, ne⟩ := exists_moves (Motives.GaloisCurveConstruction.arithmetic (toBase R)) R.ext (fun _ m => ⟨(toBase R).alg m, (toBase R).tr_ext m⟩) (v := v)
    ⟨l.pos, ⟨_, Motives.GaloisCurveConstruction.mem_base_stab R m, pos⟩, fun u m => (R.exists_mem_stab (t := Flow.line.pos u) m).elim fun z h => h.2 ▸ l.dvd z h.1⟩
  rw [← N.apply_eq Θ.cover.toAbove (Z.pos_real _) k] at ne
  exact hasLength_of_moves pos (point N R.ext v) (Motives.GaloisCurveConstruction.stab_val R m) k ne

end Group

variable [Integers.Large L]

theorem isFrobenius_of_stab (R : Realisation N D) {v} (l : Z.HasLength (R.curve.stab v) (Real.log p)) (m : z ∈ R.curve.stab v)
    (pos : Z.pos z = Real.log p) : IsFrobenius N p z := ⟨pos, _, _, Group.point N R.ext v, Motives.GaloisCurveConstruction.stab_val R m, Group.hasLength_point R l⟩

theorem exists_frobenius (N : Cover Θ Z) (p) : ∃ z, IsFrobenius N p z :=
  have ⟨_, _, _, _, ⟨R⟩⟩ := CoversAreCurves.out N
  have ⟨_, l, _⟩ := Maass.Legs.Frozen.exists_place (Motives.GaloisCurveConstruction.arithmetic R) p
  l.mem.imp fun _ h => isFrobenius_of_stab R l h.1 h.2

noncomputable def frob (N : Cover Θ Z) (p : Nat.Primes) : Z := (exists_frobenius N p).choose

theorem isFrobenius_frob (N : Cover Θ Z) (p) : IsFrobenius N p (frob N p) := (exists_frobenius N p).choose_spec

end LanglandsGroupTheory

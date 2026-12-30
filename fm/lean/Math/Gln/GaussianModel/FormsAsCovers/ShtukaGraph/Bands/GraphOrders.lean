import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Bands.RankOneFrames
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Horoball.BallRealPoints

namespace FormsAsCovers.Graph
open Grand Grand.𝔸 Grand.Chain Real Set FormsAsCovers.Tube NumberField IsDedekindDomain GraphBandOrders Filter Topology
open Matrix hiding vec diag
variable {n : ℕ} {c : Chain n} {σ t z z' : ℝ} {g h : GL (Fin n) 𝔸}

namespace GraphBandOrders

theorem densityTime_mirror (z : densityTime c σ ≠ 0) : densityTime c.mirror (-σ) ≠ 0 := by
  obtain ⟨t, m⟩ := densityTime_ne_zero.1 z
  obtain ⟨a, det, e⟩ := exists_stays m
  have s := Horoball.stays_dual (stays_join m.1 m.2.1 e)
  have := (densityTime_zero s).trans_ne s.duration_pos.ne'
  rw [← densityTime_join (Horoball.dual a) 1, smul_inv_smul] at this
  simpa [← det, Horoball.dual] using this

def Drops (c : Chain n) (g : GL (Fin n) 𝔸) : Prop := ∀ r, c.Atomic r → ∃ a < r, ∀ x ∈ c.fwd.stab r, g.1 *ᵥ x ∈ c.fwd.stab a

theorem Drops.conj (k : Drops c g) (h) : Drops (h⁻¹ • c) (h⁻¹ * g * h) := fun r R => (k r (atomic_smul.1 R)).imp fun a => .imp_right fun k x m => by
  rw [mem_stab_inv, Units.val_mul, Units.val_mul, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_inv]; exact k _ (mem_stab_inv.1 m)

theorem exists_not_inside {A} (p : Fixes c g z z') (i : IsInt g A) (s : c.z = 0) (pos : 0 < z) (k : ∀ r, c.Atomic r → ∀ x ∈ c.fwd.stab r, real x = 0) :
    ∃ r, c.Atomic r ∧ ¬Inside (c.fwd.stab r) g := by
  by_contra! all
  obtain ⟨t, m⟩ := c.nonempty_times 1
  have up (j : ℕ) : t + j * z ∈ c.times 1 := by
    induction j with
    | zero => simpa
    | succ j m =>
      obtain ⟨r, R, e⟩ := m
      obtain ⟨r', m⟩ := p.exists_next R
      exact ⟨r', m.atomic'.2 R, by rw [p.time_next m R, (all r R).hour i s R, e]; push_cast; ring⟩
  have dense := c.dense_iUnion_group 1 s (eq_univ_of_forall fun a => have ⟨j, l⟩ := exists_lt_nsmul pos (a - t); c.isLowerSet_times 1 (by grind) (up j))
  have := closure_minimal (t := {x | real x = 0}) (iUnion_subset fun a x m => by
    obtain ⟨j, l⟩ := exists_lt_nsmul pos (a - t)
    exact k _ (c.atomic_radius (up j)) x (c.group_of_mem (up j) ▸ c.group_mono 1 (by grind) m)) (isClosed_eq continuous_real continuous_const) (dense 1)
  simpa using congrArg (· ⟨0, Nat.pos_of_ne_zero c.dim_ne_zero⟩) this.out

variable [HasField n] {a : 𝓞 (Fld n)} {b : (Fld n)ˣ} {e : (Fin (frank n) → 𝓞 (Fld n)) ≃+ (Fin n → ℤ)} {v : HeightOneSpectrum (𝓞 (Fld n))}

theorem drops (f : c.IsFixed) (s : c.z = 0) (o : b.1 = a) (ne : c.fieldAnomaly b ≠ 0) : Drops c (multGL n b) := fun r R => by
  have i : IsIntegral ℤ b.1 := o ▸ a.2
  have T := R.time_mem 1
  have S := f.shift_mem 1 b T
  refine ⟨_, (c.strictMonoOn_radius 1 S T ((Period.shift_le 1 f s T i).lt_of_ne fun e => ne ?_)).trans_eq (R.radius_time 1),
    fun x m => c.group_of_mem S ▸ (f.mem_group_shift 1 b T).2 (R.group_time 1 ▸ m)⟩
  refine tendsto_const_nhds_iff.1 (((c.tendsto_upto_atBot (φ := (multGL n b)⁻¹ • origin n - origin n) (by simp)).comp (c.tendsto_radius 1)).congr' ?_)
  filter_upwards [c.eventually_mem_times 1] with t m
  simp [← c.before_eq_upto 1 m, f.before_shift 1 b m, Period.shift_eq_self 1 f s T i e m, ↓map_sub]

theorem step_pos : 0 < step v := log_pos (mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v)

theorem sharp_of_pos (h : 0 < c.zFin v) : c.z = 0 := c.z_nonneg.eq_or_lt'.resolve_right fun z => h.ne' (c.zFin_of_z_pos z v)

variable [IsPrincipalIdealRing (𝓞 (Fld n))]

variable (v) in
theorem exists_generator : ∃ (a : 𝓞 (Fld n)) (b : (Fld n)ˣ), b.1 = a ∧ Prime a ∧ v.asIdeal = .span {a} ∧
    ∀ {c : Chain n}, c.IsFixed → c.z = 0 → c.fieldAnomaly b = c.zFin v * step v := by
  obtain ⟨a, e : v.asIdeal = .span {a}⟩ := (IsPrincipalIdealRing.principal v.asIdeal).1
  have z : a ≠ 0 := by simpa [e] using v.ne_bot
  refine ⟨a, .mk0 a (by simpa), rfl, (Ideal.span_singleton_prime z).1 (e ▸ v.isPrime), e, fun {c} f s => ?_⟩
  rw [f.fieldAnomaly_of_sharp s, Units.val_mk0, FinitePlace.mk_apply]
  obtain rfl | ne := eq_or_ne v c.prime
  · rw [FinitePlace.norm_embedding_int, c.prime.intValuation_singleton z e, WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
    simp [step, WithZero.toAdd_unzero_eq_log]
  · rw [(FinitePlace.norm_eq_one_iff_notMem _ c.prime a).2 fun m => ne (HeightOneSpectrum.ext (v.isMaximal.eq_of_le c.prime.isPrime.ne_top (by simpa [e])))]
    simp [c.zFin_of_ne ne]

theorem drops_mirror (k : Drops c.fieldMirror (multGL n b)) (m : h ∈ linearGL n) : Drops (view c h).mirror (dualGL (reframe.symm (multGL n b))⁻¹) := by
  have := (k.conj (twist n)).conj (dualGL (h * ratGL (coords n).mat))
  have e : twist n * multGL n b * twist n = dualGL (multGL n b)⁻¹ := by
    conv_lhs => rw [← inv_inv (multGL n b), ← map_inv, ← inverseTransposeOverField_multGL, inverseTransposeOverField_eq]
    simp only [← mul_assoc, twist_mul_self, one_mul]; rw [mul_assoc, twist_mul_self, mul_one, map_inv]
  rw [twist_inv, twist_fmirror, e, ← map_inv dualGL, ← map_mul, ← map_mul, ← map_inv (multGL n), conj_mult m, map_inv (multGL n), map_inv reframe.symm] at this
  simpa only [Drops, Atomic, view, FormsAsCovers.Tube.mirror_stab] using this

variable [RankOne n]

omit [IsPrincipalIdealRing (𝓞 (Fld n))] in
theorem det_toInt : (toInt e (a • 1)).det = Algebra.norm ℤ a := by
  let : Unique (Fin (frank n)) := uniqueOfSubsingleton 0
  let E : 𝓞 (Fld n) ≃ₗ[ℤ] Fin n → ℤ := ((AddEquiv.funUnique (Fin (frank n)) (𝓞 (Fld n))).symm.trans e).toIntLinearEquiv
  rw [Algebra.norm_apply, ← LinearMap.det_conj _ E, ← LinearMap.det_toLin']
  refine congrArg _ (LinearMap.ext (E.surjective.forall.2 fun x => ?_))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, E.symm_apply_apply]
  exact FormsAsCovers.Tube.scalar_mulVec a _

theorem maximal (p : Prime a) {I : Submodule (𝓞 (Fld n)) (Fin (frank n) → 𝓞 (Fld n))} (h : ∀ y, a • y ∈ I) {x} (m : x ∈ I) : (∃ y, a • y = x) ∨ ∀ y, y ∈ I := by
  refine (p.irreducible.isCoprime_or_dvd (x 0)).symm.imp (fun ⟨y, e⟩ => ⟨fun _ => y, funext fun i => Subsingleton.elim 0 i ▸ e.symm⟩) fun ⟨u, w, e⟩ y => ?_
  convert add_mem (h (u • y)) (I.smul_mem (w * y 0) m)
  ext1 i; rw [Subsingleton.elim i 0]; dsimp; linear_combination -y 0 * e

theorem Drops.previous (d : Drops c g) (s : Stays c) (k : Acts c e) (i : IsInt g (toInt e (a • 1))) (p : Prime a) (gen : v.asIdeal = .span {a}) :
    densityTime c (-step v) ≠ 0 ∧ ∀ σ < 0, densityTime c σ ≠ 0 → σ ≤ -step v := by
  have T := s.start_mem.1
  obtain ⟨r, l, d⟩ := d _ (c.atomic_radius T)
  have R := (c.atomic_radius T).mono l.le
  have lt : c.time 1 r < start c := c.time_radius T ▸ (time_lt s.sharp R (c.atomic_radius T)).2 l
  have mem {t} (l : c.time 1 r ≤ t) (lt : t < start c) : t ∈ timesAt c (-step v) := by
    have M := c.isLowerSet_times 1 lt.le T
    have sub (y) : a • y ∈ k.vectors M := points_mono c l <| have ⟨x, m, r, w⟩ := s.start_mem.2.ge (ι_mem (e y))
      ⟨_, R.group_time 1 ▸ d x (c.group_of_mem T ▸ m), (i.real.2 r).trans (by rw [FormsAsCovers.Tube.scalar_mulVec]), i.mem w⟩
    refine ⟨s.sharp, M, (toInt e (a • 1)).map Int.cast, ?_, Subset.antisymm (fun u m => ?_) (range_subset_iff.2 (e.surjective.forall.2 fun y => ?_))⟩
    · rw [neg_neg, step, exp_log (mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v).le), ← Int.cast_det, det_toInt, gen]; simp
    · obtain ⟨x, rfl⟩ := s.points_le (lt.trans s.start_lt) m
      obtain ⟨x, rfl⟩ := e.surjective x
      obtain ⟨y, rfl⟩ := (maximal p sub (x := x) m).resolve_right fun h => lt.not_ge (k.start_le s M fun _ => h _)
      exact ⟨e y, by simp only [cast_mulVec, FormsAsCovers.Tube.scalar_mulVec]⟩
    · rw [cast_mulVec, FormsAsCovers.Tube.scalar_mulVec]; exact sub y
  refine ⟨densityTime_ne_zero.2 ⟨_, mem le_rfl lt⟩, fun σ neg z => ?_⟩
  obtain ⟨t, m⟩ := densityTime_ne_zero.1 z
  exact (timesAt_le m (mem (le_max_right t _) (max_lt (lt_of_not_ge fun l => neg.not_ge
    (timesAt_le ((timesAt_zero s).ge ⟨le_rfl, s.start_lt⟩) m l).1) lt)) (le_max_left ..)).1

theorem graph_down (f : c.IsFixed) (pos : 0 < c.zFin v) (z : graph c σ ≠ 0) : graph c (σ - step v) ≠ 0 ∧ ∀ s < σ, graph c s ≠ 0 → s ≤ σ - step v := by
  obtain ⟨a, b, o, p, gen, k⟩ := exists_generator v
  obtain ⟨h, m, rfl, s⟩ := exists_frame f z
  have d := (drops f s.sharp_view.1 o (k f s.sharp_view.1 ▸ (mul_pos pos step_pos).ne')).conj (h * ratGL (coords n).mat)
  have := Drops.previous (c := view c h) (conj_mult m b ▸ d) s (s.acts f m) (isInt_mult o) p gen
  simp only [densityTime_view f m, neg_add_eq_sub] at this
  exact this.imp_right fun k s l z => by linarith [k (s - position h) (by linarith) (by simpa)]

theorem graph_up (f : c.IsFixed) (pos : 0 < c.fieldMirror.zFin v) (z : graph c σ ≠ 0) : graph c (σ + step v) ≠ 0 := by
  obtain ⟨a, b, o, p, gen, k⟩ := exists_generator v
  obtain ⟨h, m, rfl, s⟩ := exists_frame f z
  have d := drops_mirror (drops f.isFixed_fieldMirror (sharp_of_pos pos) o (k f.isFixed_fieldMirror (sharp_of_pos pos) ▸ (mul_pos pos step_pos).ne')) m
  have := densityTime_mirror (d.previous s.mirror (s.acts_mirror f m) (by simpa [transpose_toInt] using (isInt_mult o).transpose) p gen).1
  rwa [mirror_mirror, neg_neg, densityTime_view f m, add_comm] at this

theorem graph_mass (f : c.IsFixed) (z : graph c σ ≠ 0) (v) : min (c.zFin v * step v) (exp (-σ) * (c.fieldMirror.zFin v * step v)) ≤ graph c σ ∧
    (min (c.zFin v * step v) (exp (-σ) * (c.fieldMirror.zFin v * step v)) < graph c σ → exp (-σ) * (c.fieldMirror.zFin v * step v) = c.zFin v * step v) := by
  obtain ⟨a, b, o, p, -, k⟩ := exists_generator v
  obtain ⟨h, m, rfl, s⟩ := exists_frame f z
  rw [graph_position f m s, position, neg_neg, exp_log (absDet_pos _), ← k f s.sharp_view.1, ← k f.isFixed_fieldMirror (by simpa using s.sharp_view.2)]
  exact ⟨s.corner f m o p (i := 0) (fun _ n => (n (Subsingleton.elim ..)).elim) fun _ n => (n (Subsingleton.elim ..)).elim, s.fieldAnomaly_mirror f m o⟩

variable [IsGauss (Fld n)]

theorem exists_graph (f : c.IsFixed) (pos : 0 < c.zFin v) (pos' : 0 < c.fieldMirror.zFin v) : ∃ σ, graph c σ ≠ 0 := by
  have := HasField.neZero n
  by_contra! none
  rw [← densityTime_square] at none
  have none' (σ) : densityTime (square c).mirror σ = 0 := by_contra fun k => densityTime_mirror k (none _)
  have s := sharp_of_pos pos
  have s' : c.mirror.z = 0 := by simpa using sharp_of_pos pos'
  obtain ⟨a, b, o, p, -, k⟩ := exists_generator v
  have F : Fixes (view c 1) _ _ _ := (fixes_mult f s s' o).conj (1 * ratGL (coords n).mat)
  rw [conj_mult (one_mem _), k f s, k f.isFixed_fieldMirror (sharp_of_pos pos')] at F
  have i := isInt_mult o
  generalize reframe.symm (multGL n b) = g at F i
  obtain ⟨J, e⟩ : ∃ J : GL (Fin n) 𝔸, view c 1 = J⁻¹ • square c := ⟨_, by rw [square_eq, inv_smul_smul]⟩
  obtain ⟨r, R, out⟩ := exists_not_inside F i (by simpa) (mul_pos pos step_pos) fun r R x m => by
    rw [e] at R m; exact FormsAsCovers.Tube.real_eq_zero.1 ((turns f).real_eq_zero (by simpa) none (atomic_smul.1 R) (mem_stab_inv.1 m))
  obtain ⟨ρ, R', out'⟩ := exists_not_inside F.mirror i.transpose (by simpa [view_mirror_z]) (mul_pos (absDet_pos _) (mul_pos pos' step_pos)) fun r R x m => by
    rw [e] at R m; rw [FormsAsCovers.Tube.mirror_stab, map_inv] at m
    exact FormsAsCovers.Tube.real_eq_zero.1 ((turns_mirror f).real_eq_zero (by simpa) none' (by simpa using R) (mem_stab_inv.1 m))
  obtain ⟨r', m⟩ := F.exists_next R
  have l : ρ < -r' := R'.lt (by simpa [e] using (turns f).not_atomic (by simpa) none (atomic_smul.1 (e ▸ m.atomic'.2 R)))
  refine out fun x mem re int => by_contra fun no => out' fun y mem' re' int' => ?_
  obtain ⟨u, near⟩ := (coords n).vec.surjective.exists.1 (i.dense int)
  have all := (maximal p (I := ((acts_view f s (one_mem _)).pairs (R.time_mem 1) i).comap (.inr ..)) (x := u)
    (fun y => ⟨0, zero_mem _, by simp, by simpa [FormsAsCovers.Tube.scalar_mulVec, -toInt_mulVec] using i.diag_mem ((coords n).vec y)⟩)
    ⟨x, R.group_time 1 ▸ mem, by simpa, near⟩).resolve_left fun ⟨y, e⟩ => no (by
      simpa [FormsAsCovers.Tube.scalar_mulVec, -toInt_mulVec, e] using add_mem near (i.diag_mem ((coords n).vec y)))
  rw [mem_window_iff_mem_lattice, ← inv_one (G := ℚ), mem_lattice_inv one_ne_zero]
  intro w int
  obtain ⟨u, near⟩ := (coords n).vec.surjective.exists.1 (i.dense (x := vec 0 w) int)
  obtain ⟨x, mem, -, near'⟩ := all u
  have one := orthogonal l (m.mem.2 ((mulVec_inv g x).symm ▸ R.group_time 1 ▸ mem)) mem'
  have two : psi (y ⬝ᵥ g⁻¹.1 *ᵥ (vec 0 w - x)) = 1 := by
    rw [psi_dotProduct, re', (mem_lattice_inv one_ne_zero).1 (by simpa) _ (mem_window_iff_mem_lattice.1 (by simpa using sub_mem near near'))]; simp
  rw [mulVec_sub, dotProduct_sub, AddChar.map_sub_eq_div, one, div_one, dotProduct_mulVec, ← mulVec_transpose, ← val_dualGL, psi_dotProduct] at two
  simpa using two

end GraphBandOrders

variable [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [RankOne n]

theorem graph_cases (f : c.IsFixed) (z : graph c σ ≠ 0) : (∃ v, 0 < c.zFin v ∧ 0 < c.fieldMirror.zFin v) ∨
    (∀ v, c.zFin v = 0 ∧ c.fieldMirror.zFin v = 0) ∧ ∀ s ≠ σ, graph c s = 0 := by
  refine or_iff_not_imp_left.2 fun no => ?_
  have none (v) : c.zFin v = 0 ∧ c.fieldMirror.zFin v = 0 := by
    have k := (graph_mass f z v).2
    have pos := (graph_nonneg c σ).lt_of_ne' z
    obtain e | l := (c.zFin_nonneg v).eq_or_lt'
    · simpa [e, pos, step_pos.ne'] using k
    · simpa [(c.fieldMirror.zFin_nonneg v).eq_or_lt'.resolve_right fun k => no ⟨v, l, k⟩, pos, step_pos.ne'] using k
  have le {a b} (p : graph c a ≠ 0) (q : graph c b ≠ 0) : a ≤ b := by
    obtain ⟨h, m, rfl, s⟩ := exists_frame f p
    obtain ⟨t, T⟩ := densityTime_ne_zero.1 ((densityTime_view f m (b - position h)).trans_ne (by simpa))
    refine sub_nonneg.1 (timesAt_le ((timesAt_zero s).ge ⟨le_rfl, s.start_lt⟩) T (le_of_not_gt fun l => l.not_ge ((s.acts f m).start_le s T.2.1 fun i => ?_))).1
    have := HasField.neZero n
    obtain ⟨u, mem, ne⟩ := (AddSubgroup.bot_or_exists_ne_zero _).resolve_left (points_ne_bot T)
    obtain ⟨x, rfl⟩ := (coords n).vec.surjective.exists.1 (s.points_le (l.trans s.start_lt) mem)
    obtain ⟨a, rfl⟩ : ∃ a : 𝓞 (Fld n), a • Pi.single i 1 = x := ⟨x i, by ext1 j; simp [Subsingleton.elim j i]⟩
    obtain ⟨b, o⟩ : IsUnit (a : Fld n) := by simpa using ne
    have zero : c.fieldAnomaly b = 0 := by simp [f.fieldAnomaly_of_sharp s.sharp_view.1, none]
    rw [s.mem_points (by simpa using ne), s.age_smul f m o (zero ▸ s.duration_pos) (by simp), zero, add_zero] at mem
    exact (s.mem_points (by simp)).2 mem
  exact ⟨none, fun s ne => by_contra fun k => ne ((le k z).antisymm (le z k))⟩

variable [IsGauss (Fld n)]

theorem isProgression (f : c.IsFixed) {v} (a : 0 < c.zFin v) (b : 0 < c.fieldMirror.zFin v) :
    IsProgression (graph c) (step v) (c.zFin v * step v) (c.fieldMirror.zFin v * step v) := by
  obtain ⟨s, z⟩ := exists_graph f a b
  have all (j : ℤ) : graph c (s + j * step v) ≠ 0 := by
    induction j with
    | zero => simpa
    | succ j k => convert graph_up f b k using 2; push_cast; ring
    | pred j k => convert (graph_down f a k).1 using 2; push_cast; ring
  refine ⟨⟨s, fun σ => ⟨fun k => ?_, fun ⟨j, e⟩ => e ▸ all j⟩⟩, fun z => (graph_mass f z v).1, fun l => (graph_mass f (ne_of_gt ?_) v).2 l⟩
  · obtain ⟨j, ⟨p, q⟩, -⟩ := existsUnique_add_zsmul_mem_Ico (step_pos (v := v)) s σ
    rw [zsmul_eq_mul] at p q
    exact ⟨j, p.eq_or_lt.resolve_right fun l => by linarith [(graph_down f a (all j)).2 σ l k]⟩
  · have := step_pos (v := v); exact lt_trans (by positivity) l

theorem summable_graph {ψ : ℝ → ℝ} (f : c.IsFixed) {C : ℝ} (l : ∀ σ, |ψ σ| ≤ C * exp (σ / 2)) : Summable fun σ => graph c σ * ψ σ := by
  by_cases! z : ∀ σ, graph c σ = 0
  · simp [z]
  obtain ⟨σ, z⟩ := z
  obtain ⟨-, k⟩ | ⟨v, a, b⟩ := (graph_cases f z).symm
  · exact (hasSum_single σ fun s n => by rw [k s n, zero_mul]).summable
  obtain ⟨⟨s, e⟩, -, k⟩ := isProgression f a b
  have L := step_pos (v := v)
  have A := mul_pos a L
  generalize c.zFin v * step v = x at k A; generalize c.fieldMirror.zFin v * step v = y at k
  have inj : Function.Injective fun j : ℤ => s + j * step v := fun _ _ => by simp [L.ne']
  have ev : ∀ᶠ σ in cofinite, graph c σ ≤ min x (exp (-σ) * y) := Set.Subsingleton.finite fun p P q Q => by
    have P := k (not_le.1 P); have Q := k (not_le.1 Q)
    simpa using mul_right_cancel₀ (right_ne_zero_of_mul (P.trans_ne A.ne')) (P.trans Q.symm)
  have C0 : 0 ≤ C := by simpa using (abs_nonneg _).trans (l 0)
  have geo : Summable fun j : ℕ => exp (j * -(step v / 2)) := summable_exp_nat_mul_iff.2 (by linarith)
  have ev := inj.tendsto_cofinite.eventually ev
  refine (inj.summable_iff fun σ n => mul_eq_zero_of_left (by_contra fun z => n (((e σ).1 z).imp fun _ => Eq.symm)) _).1 (.of_nat_of_neg
    ((geo.mul_left (y * C * exp (-s / 2))).of_norm_bounded_eventually ((Nat.cast_injective.tendsto_cofinite.eventually ev).mono fun j h => ?_))
    ((geo.mul_left (x * C * exp (s / 2))).of_norm_bounded_eventually (((neg_injective.comp Nat.cast_injective).tendsto_cofinite.eventually ev).mono fun j h => ?_)))
  all_goals simp only [Function.comp_apply, norm_mul, norm_eq_abs, abs_of_nonneg (graph_nonneg ..), le_min_iff] at h ⊢
  · grw [mul_le_mul_of_nonneg_left (l _) (graph_nonneg ..), h.2, mul_comm (exp _), mul_mul_mul_comm, ← exp_add, mul_assoc (y * C), ← exp_add]; push_cast; ring_nf; rfl
  · grw [mul_le_mul_of_nonneg_left (l _) (graph_nonneg ..), h.1, mul_assoc (x * C), ← exp_add]; push_cast; ring_nf; rfl

end FormsAsCovers.Graph

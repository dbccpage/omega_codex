import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.HodgeClass.Generic
import Gln.GaussianModel.AllRanks.RestrictionOfScalars.LocalComponents

noncomputable section
namespace FormsAsCovers.Blur.Hodge
open Grand Chain 𝔸 MeasureTheory Set Filter Topology NumberField
open Matrix hiding vec
open GaussianFoundations.Ideles (Adele Place)
open scoped Pointwise
variable {n : ℕ} [HasField n] {c : Chain n} {φ ψ : Test (Fin n) ℝ} {x : Fin n → 𝔸} {s : ℝ} (v : Place (Fld n))

abbrev Vectors := Fin (frank n) → v.adicCompletion (Fld n)

def component : (Fin n → 𝔸) →+ Vectors v := .mk' (fun x j => GaussianFoundations.Ideles.ev v ((adelicCoordinates n).symm x j)) fun x y => by funext j; simp

theorem component_acoord (x) : component v (adelicCoordinates n x) = fun j => GaussianFoundations.Ideles.ev v (x j) := by simp [component]

theorem continuous_component : Continuous (component v) :=
  continuous_pi fun j => (GaussianFoundations.Ideles.continuous_ev v).comp ((continuous_apply j).comp (continuous_adelicCoordinates_symm n))

theorem component_resGL (g x) : component v ((resGL n g).1 *ᵥ x) = (RamanujanBound.Cusp.comp v g).1 *ᵥ component v x := by
  obtain ⟨x, rfl⟩ := (adelicCoordinates n).surjective x
  rw [restrictScalarsGL_adelicCoordinates, component_acoord, component_acoord]; funext j; exact RingHom.map_mulVec ..

theorem component_multIn (a x) : component v (multIn n 𝔸 a *ᵥ x) = FinitePlace.embedding v a • component v x := by
  obtain ⟨x, rfl⟩ := (adelicCoordinates n).surjective x
  rw [multIn_adelicCoordinates, component_acoord, component_acoord]; funext j; exact map_mul (GaussianFoundations.Ideles.ev v) _ _

theorem component_congr {y} (e : finite x = finite y) : component v x = component v y := funext fun j => finite_adelicCoordinates_eq.1 (by simpa using e) j v

def IsAt (x : Fin n → 𝔸) : Prop := real x = 0 ∧ ∀ w ≠ v, component w x = 0

def HasFactor (Λ : Set (Vectors v)) (φ : Test (Fin n) ℝ) : Prop := ∀ x, IsAt v x → φ x = φ 0 * Λ.indicator 1 (component v x)

def lam (c : Chain n) (Λ : Set (Vectors v)) : ℝ := omega c + ∫ x in {x | real x = 0}, Λ.indicator 1 (component v x) - origin n x ∂c.fwd.early (edge c)

variable {v} {Λ Λ' : Set (Vectors v)}

structure IsLattice (Λ : Set (Vectors v)) : Prop where
  isCompact : IsCompact Λ
  isOpen : IsOpen Λ
  group : ∃ H : AddSubgroup (Vectors v), H = Λ

theorem IsLattice.inter : IsLattice Λ → IsLattice Λ' → IsLattice (Λ ∩ Λ')
  | ⟨a, b, H, e⟩, ⟨c, d, K, f⟩ => ⟨a.inter c, b.inter d, H ⊓ K, by simp [e, f]⟩

theorem IsLattice.smul {a : v.adicCompletion (Fld n)} (z : a ≠ 0) : IsLattice Λ → IsLattice (a • Λ)
  | ⟨k, o, H, e⟩ => ⟨k.smul a, o.smul₀ z, a • H, e ▸ rfl⟩

theorem HasFactor.smul (h : HasFactor v Λ φ) (r : ℝ) : HasFactor v Λ (r • φ) := fun x m => by simp [h x m, mul_assoc]

theorem HasFactor.act (h : HasFactor v Λ φ) (g) : HasFactor v (((RamanujanBound.Cusp.comp v g).1 *ᵥ ·) '' Λ) (resGL n g • φ) := fun x m => by
  obtain ⟨y, rfl⟩ : ∃ y, (resGL n g).1 *ᵥ y = x := (mulEquiv (resGL n g)).surjective x
  have k : IsAt v y := ⟨(real_mulVec_eq_zero _).1 m.1, fun w o => by rw [← inv_mulVec_mulVec (resGL n g) y, ← map_inv, component_resGL, m.2 w o, mulVec_zero]⟩
  rw [Test.act_apply, Test.act_apply, inv_mulVec_mulVec, mulVec_zero, component_resGL, indicator_image (mulVec_injective_of_isUnit (Units.isUnit _))]; exact h y k

theorem HasFactor.mult (h : HasFactor v Λ φ) (a : (Fld n)ˣ) : HasFactor v (FinitePlace.embedding v a.1 • Λ) (multGL n a • φ) := fun x m => by
  rw [Test.act_apply, Test.act_apply, mulVec_zero, ← map_inv, h _ ⟨(real_mulVec_eq_zero _).2 m.1, fun w o => by rw [val_multGL, component_multIn, m.2 w o, smul_zero]⟩,
    val_multGL, component_multIn, Units.val_inv_eq_inv_val, map_inv₀, ← preimage_smul_inv₀ ((map_ne_zero _).2 a.ne_zero)]; rfl

theorem IsAt.mem_integral {u} (m : IsAt v (adelicCoordinates n u)) (l : ‖component v (adelicCoordinates n u)‖ ≤ 1) (j w) : ‖GaussianFoundations.Ideles.ev w (u j)‖ ≤ 1 := by
  rw [← congrFun (component_acoord w u) j]; refine (norm_le_pi_norm _ j).trans ?_
  obtain rfl | o := eq_or_ne w v
  exacts [l, by simp [m.2 w o]]

theorem hasFactor_bell (good : (latticeDenominator n : 𝓞 (Fld n)) ∉ v.asIdeal) {R} (z : R ≠ 0) : HasFactor v {y | ‖y‖ ≤ 1} (widen R (bell n)) := fun x m => by
  suffices finite x ∈ lattice (Fin n) 1 ↔ ‖component v x‖ ≤ 1 by by_cases l : ‖component v x‖ ≤ 1 <;> simp [widen_bell z, this, l, m.1]
  obtain ⟨u, rfl⟩ := (adelicCoordinates n).surjective x
  have g {p : ℕ} (k : ↑p ∈ v.asIdeal) : ¬p ∣ latticeDenominator n := fun d => good (Ideal.mem_of_dvd _ (Nat.cast_dvd_cast d) k)
  refine ⟨fun l => ?_, fun l => mem_lattice_one.2 fun i => mem_Zhat_iff.2 fun p _ => ?_⟩
  · obtain ⟨p, k⟩ := exists_prime_mem v
    rw [component_acoord, pi_norm_le_iff_of_nonneg zero_le_one]
    exact fun j => (norm_ev_adelicCoordinates (g k)).1 (fun i => mem_Zhat_iff.1 (mem_lattice_one.1 l i) p) j v k
  by_cases k : ↑p ∈ v.asIdeal
  · exact (norm_ev_adelicCoordinates (g k)).2 (fun j w _ => m.mem_integral l j w) i
  rw [finite_apply, (ev_adelicCoordinates_eq (v := 0)).2 (fun j w o => by simpa [component_acoord] using congrFun (m.2 w fun e => k (e ▸ o)) j) i]; simp

theorem IsLattice.exists_factor (h : IsLattice Λ) : ∃ φ, φ 0 = 1 ∧ HasFactor v Λ φ := by
  obtain ⟨k, o, H, rfl⟩ := h
  obtain ⟨φ, one⟩ : ∃ φ : Test (Fin n) ℝ, ∀ x, IsAt v x → component v x ∈ H → φ x = 1 := by
    obtain ⟨R, p, b⟩ := k.isBounded.exists_pos_norm_le
    obtain ⟨a, m, z⟩ := (Submodule.ne_bot_iff _).1 v.ne_bot
    obtain ⟨j, l⟩ := exists_pow_lt_of_lt_one (inv_pos.2 p) ((FinitePlace.norm_lt_one_iff_mem (Fld n) v a).2 m)
    have d : (latticeDenominator n : ℚ) ≠ 0 := NeZero.ne _
    refine ⟨(multGL n (.mk0 ((a : Fld n) ^ j) (by simp [z])))⁻¹ • shrink (latticeDenominator n) (bell n), fun x i m => ?_⟩
    obtain ⟨u, e⟩ := (adelicCoordinates n).surjective (multIn n 𝔸 ((a : Fld n) ^ j) *ᵥ x)
    have i : IsAt v (adelicCoordinates n u) := e ▸ ⟨by rw [real_mulVec, i.1, map_zero], fun w o => by rw [component_multIn, i.2 w o, smul_zero]⟩
    have l := adelicCoordinates_mem_lattice (u := u) fun j => GaussianFoundations.Ideles.mem_integral.2 <| i.mem_integral (by
      rw [e, component_multIn, norm_smul, map_pow, norm_pow]; exact (mul_le_mul l.le (b _ m) (norm_nonneg _) (by positivity)).trans inv_mul_le_one) j
    rw [← mul_one (latticeDenominator n : ℚ)⁻¹, ← smul_mem_lattice_iff d] at l
    rw [Test.act_apply, inv_inv, val_multGL, Units.val_mk0, ← e, shrink_apply d, bell_apply, ite_eq_left_of_eq_true _ _ (eq_true (by exact l))]; simp [i.1]
  have t : Test.IsTest fun x => (H : Set _).indicator (1 : Vectors v → ℝ) (component v x) * φ x := by
    refine ⟨?_, fun y => ⟨(H : Set _).indicator (1 : Vectors v → ℝ) (component v (vec 0 y)) • φ.slice y, fun u => by rw [component_congr v (x := vec u y) (y := vec 0 y) rfl]; rfl⟩⟩
    obtain ⟨N, l, s⟩ := (φ.hasLevel.eventually.and (eventually_lattice_subset (U := {y | component v (vec 0 y) ∈ H})
      ((o.preimage ((continuous_component v).comp (continuous_vec continuous_const continuous_id))).mem_nhds (by simp)))).exists
    refine ⟨N, l.ne_zero, fun e => l.support (right_ne_zero_of_mul e), fun {x y} r m => ?_⟩
    have : component v x - component v y ∈ H := by rw [← map_sub, component_congr v (x := x - y) (y := vec 0 (finite x - finite y)) rfl]; exact s _ m
    rw [l.periodic r m]; congr 1
    classical exact if_congr (by simpa using H.add_mem_cancel_left (y := component v y) this) rfl rfl
  have z := one 0 ⟨rfl, by simp⟩ (by simp)
  refine ⟨⟨_, t⟩, by simp [z], fun x m => ?_⟩
  by_cases k : component v x ∈ H <;> simp [z, k, one x m]

structure HasLeg (c : Chain n) (v : Place (Fld n)) : Prop extends IsProper c where
  fixed : c.IsFixed
  prime : c.prime = v

theorem measurableSet_on : MeasurableSet {x : Fin n → 𝔸 | real x = 0} := (isClosed_singleton.preimage continuous_real).measurableSet

namespace HasLeg
variable (h : HasLeg c v)
include h

theorem isAt (A : c.Atomic s) (m : x ∈ c.fwd.stab s) (r : real x = 0) : IsAt v x := ⟨r, fun w o => by
  obtain ⟨a, p, q⟩ := SetLike.not_le_iff_exists.1 fun l => o (IsDedekindDomain.HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isPrime.ne_top l).symm)
  have t := h.fixed.tendsto_of_mem_group 1 h.sharp (A.time_mem 1) ((A.group_time 1).symm ▸ m) r (a := a) (h.prime ▸ (v.valuation_lt_one_iff_mem a).2 p)
  have t := (((continuous_component w).comp (continuous_vec (continuous_const (y := 0)) continuous_id)).norm.tendsto' _ 0 (by simp)).comp t
  refine norm_eq_zero.1 (tendsto_const_nhds_iff.1 (t.congr fun k => ?_))
  simp only [Function.comp_apply, id]
  rw [component_congr w (y := multIn n 𝔸 ((a : Fld n) ^ k) *ᵥ x) (by rw [finite_mulVec, ← map_multIn n (.snd ℝ 𝔸f)]; rfl), component_multIn, norm_smul, map_pow, norm_pow,
    (FinitePlace.norm_eq_one_iff_notMem (Fld n) w a).2 q, one_pow, one_mul]⟩

theorem ae_eq (f : HasFactor v Λ φ) : ∀ᵐ x ∂(c.fwd.early (edge c)).restrict {x | real x = 0}, φ x = φ 0 * Λ.indicator 1 (component v x) :=
  (ae_restrict_iff' measurableSet_on).2 (h.ae_early_edge.mono fun x ⟨_, A, m⟩ r => f x (h.isAt A m r))

theorem period_eq (f : HasFactor v Λ φ) : period c φ = φ 0 * lam v c Λ := by
  have := period_of_zero c (φ := φ - φ 0 • origin n) (by simp)
  rw [h.period_sub, h.period_smul, sub_eq_iff_eq_add'] at this
  rw [this, lam, mul_add, ← integral_const_mul]; congr 1
  exact integral_congr_ae ((h.ae_eq f).mono fun x e => by simp [e, mul_sub])

theorem lam_smul (l : IsLattice Λ) (a : (Fld n)ˣ) : lam v c (FinitePlace.embedding v a.1 • Λ) = lam v c Λ - c.fieldAnomaly a := by
  obtain ⟨φ, z, f⟩ := l.exists_factor
  have := period_act c (multGL n a) (multGL n a • φ)
  rw [h.period_same (h.fixed.same a).symm, inv_smul_smul, h.period_eq f, h.period_eq (f.mult a)] at this
  simpa [z, fieldAnomaly] using this

theorem lam_sub (l : IsLattice Λ) (k : IsLattice Λ') (s : Λ ⊆ Λ') :
    lam v c Λ ≤ lam v c Λ' ∧ .ofReal (lam v c Λ' - lam v c Λ) = c.fwd.early (edge c) (component v ⁻¹' (Λ' \ Λ) ∩ {x | real x = 0}) := by
  obtain ⟨φ, a, f⟩ := l.exists_factor
  obtain ⟨ψ, b, g⟩ := k.exists_factor
  have z : (ψ - φ) 0 = 0 := by simp [a, b]
  have m := ((k.isOpen.sdiff l.isCompact.isClosed).preimage (continuous_component v)).measurableSet
  have e : ⇑(ψ - φ) =ᵐ[(c.fwd.early (edge c)).restrict {x | real x = 0}] (component v ⁻¹' (Λ' \ Λ)).indicator 1 := by
    filter_upwards [h.ae_eq f, h.ae_eq g] with x f g
    by_cases p : component v x ∈ Λ
    · simp [f, g, a, b, p, s p]
    · by_cases q : component v x ∈ Λ' <;> simp [f, g, a, b, p, q]
  have p : 0 ≤ᵐ[_] ⇑(ψ - φ) := e.mono fun x e => (indicator_nonneg (fun _ _ => zero_le_one) x).trans e.ge
  have := period_of_zero c z
  rw [h.period_sub, h.period_eq f, h.period_eq g, a, b, one_mul, one_mul] at this
  rw [← sub_nonneg, this, ofReal_integral_eq_lintegral_ofReal (c.fwd.integrable_early z _).restrict p, ← Measure.restrict_apply m, ← lintegral_indicator_one m]
  refine ⟨integral_nonneg_of_ae p, lintegral_congr_ae (e.mono fun x e => ?_)⟩
  simp only [e, indicator]; split_ifs <;> simp

theorem lam_mono (l : IsLattice Λ) (k : IsLattice Λ') (s : Λ ⊆ Λ') : lam v c Λ ≤ lam v c Λ' := (h.lam_sub l k s).1

theorem green_le (l : IsLattice Λ) {a : (Fld n)ˣ} (u : ‖FinitePlace.embedding v a.1‖ < 1) (i : FinitePlace.embedding v a.1 • Λ ⊆ Λ) (A : c.Atomic s)
    (m : x ∈ c.fwd.stab s) (r : real x = 0) (o : component v x ∉ Λ) : c.fwd.green s (edge c) (component v ⁻¹' Λ ∩ {x | real x = 0}) ≤ .ofReal (c.fieldAnomaly a) := by
  have z := (map_ne_zero (FinitePlace.embedding v)).2 a.ne_zero
  have e := h.lam_smul l a⁻¹
  rw [h.fixed.fieldAnomaly_inv, sub_neg_eq_add, ← sub_eq_iff_eq_add', Units.val_inv_eq_inv_val, map_inv₀] at e
  rw [← e, (h.lam_sub l (l.smul (inv_ne_zero z)) ((smul_set_subset_iff₀ z).1 i)).2]
  obtain ⟨H, rfl⟩ := l.group
  obtain ⟨j, p, q⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists (p := fun j => FinitePlace.embedding v a.1 ^ j • component v x ∈ H) (by simpa using o)
    (((tendsto_pow_atTop_nhds_zero_of_norm_lt_one u).smul_const _).eventually_mem (l.isOpen.mem_nhds (by simp))).exists
  have k : multIn n 𝔸 (a.1 ^ j) *ᵥ x ∈ c.fwd.stab s := A.group_time 1 ▸ h.fixed.mult_mem_group 1 h.sharp (by
    rw [h.prime, map_pow]; exact pow_le_one' (Period.mk_le_one.1 u.le) _) (A.group_time 1 ▸ m)
  refine le_trans ?_ (c.fwd.green_le_early (a := s) le_rfl _)
  conv_rhs => rw [← k s (edge c) le_rfl, (measurableEmbedding_addLeft _).map_apply]
  refine measure_mono fun y ⟨b, (d : real y = 0)⟩ => ⟨?_, show real (_ + y) = 0 by rw [map_add, real_mulVec, r, d, map_zero, add_zero]⟩
  rw [mem_preimage, map_add, component_multIn, map_pow]
  exact ⟨(mem_inv_smul_set_iff₀ z ..).2 (by rw [smul_add, smul_smul, ← pow_succ']; exact add_mem q (i (smul_mem_smul_set b))), fun e => p ((add_mem_cancel_right b).1 e)⟩

theorem min_lam_le (l : IsLattice Λ) (k : IsLattice Λ') {a : (Fld n)ˣ} (u : ‖FinitePlace.embedding v a.1‖ < 1)
    (i : FinitePlace.embedding v a.1 • Λ ⊆ Λ) (j : FinitePlace.embedding v a.1 • Λ' ⊆ Λ') : min (lam v c Λ) (lam v c Λ') ≤ lam v c (Λ ∩ Λ') + c.fieldAnomaly a := by
  let In (Λ : Set (Vectors v)) (s) := ∀ x ∈ c.fwd.stab s, real x = 0 → component v x ∈ Λ
  wlog first : ∀ s, In Λ s → In Λ' s generalizing Λ Λ'
  · rw [min_comm, inter_comm]
    refine this k l j i fun s p => by_contra fun q => first fun t r => ?_
    exact (le_total s t).elim (fun o => (q fun x m => r x (c.stab_mono o m)).elim) fun o x m => p x (c.stab_mono o m)
  refine min_le_of_left_le ?_
  rw [← sub_le_iff_le_add', ← ENNReal.ofReal_le_ofReal_iff (h.fixed.fieldAnomaly_nonneg h.sharp (h.prime ▸ Period.mk_le_one.1 u.le)), (h.lam_sub (l.inter k) l inter_subset_left).2]
  have m := ((l.isOpen.sdiff (l.inter k).isCompact.isClosed).preimage (continuous_component v)).measurableSet.inter measurableSet_on
  refine le_of_tendsto (tendsto_early c _ m) ((eventually_le_atBot (edge c)).mono fun r b => ?_)
  rw [m.measure_eq_iSup_isCompact]; refine iSup₂_le fun K sub => iSup_le fun compact => ?_
  set S := {s | r ≤ s ∧ c.fwd.green s (edge c) K ≤ .ofReal (c.fieldAnomaly a)}
  have mem : edge c ∈ S := ⟨b, by simp [c.fwd.eq_zero]⟩
  have bdd : BddBelow S := ⟨r, fun _ => And.left⟩
  have z : c.fwd.green r (sInf S) K = 0 := c.green_eq_zero_of_lt compact fun s o => by
    obtain p | p := le_total s r
    · simp [c.fwd.eq_zero p]
    have A := h.atomic_iff.2 (o.trans_le (csInf_le bdd mem))
    have := first s fun x m e => by_contra fun q => notMem_of_lt_csInf o bdd ⟨p, (h.green_le l u i A m e q).trans' (measure_mono fun y k => ⟨(sub k).1.1, (sub k).2⟩)⟩
    exact measure_mono_null (fun x p q => (sub p).1.2 ⟨(sub p).1.1, this x q (sub p).2⟩) (ae_iff.1 ((c.beginsSharp h.sharp).ae_mem A r))
  obtain ⟨β, bump⟩ := exists_bump compact isOpen_univ (subset_univ K)
  have t : Tendsto (fun s => ENNReal.ofReal (c.upto s β - c.upto (sInf S) β) + .ofReal (c.fieldAnomaly a)) (𝓝[>] sInf S) (𝓝 (.ofReal (c.fieldAnomaly a))) :=
    (((ENNReal.continuous_ofReal.comp ((c.continuous_upto β).sub continuous_const)).add continuous_const).tendsto' _ _ (by simp)).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto t (eventually_nhdsWithin_of_forall fun s o => ?_)
  obtain ⟨t, p, q⟩ := exists_lt_of_csInf_lt ⟨_, mem⟩ o
  refine (c.fwd.green_mono le_rfl (le_max_right t _) K).trans ?_
  rw [← c.fwd.add p.1 (le_max_left ..), ← c.fwd.add (le_csInf ⟨_, mem⟩ fun _ => And.left) (csInf_le bdd p), Measure.add_apply, Measure.add_apply, z, zero_add, c.upto_sub o.le]
  refine add_le_add ((c.fwd.green_mono le_rfl q.le K).trans (bump.measure_le (c.fwd.integrable ..))) ?_
  obtain e | e := max_choice t (edge c) <;> simp [e, c.fwd.eq_zero, p.2]

end HasLeg
end FormsAsCovers.Blur.Hodge

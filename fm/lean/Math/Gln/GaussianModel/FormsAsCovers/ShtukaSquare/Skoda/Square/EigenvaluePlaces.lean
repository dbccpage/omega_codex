import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Skoda.Square.FunctionField
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Skoda.Square.StructureModule

noncomputable section
namespace FormsAsCovers.Blur.Skoda
open Grand Grand.Place GaussianFoundations.Laurent QuaternionForms Filter Topology MeasureTheory Diagonal
open GaussianFoundations GaussianFoundations.Galois
open Grand.Variety (late Consts)

theorem generic_special {R : Type} [CField R] {y : Pt (Entire R)} {a b : R} {γ : Const R} (g : QuaternionForms.IsGeneric (Const.incl R).toNHom {a, b} γ) (m : a ∈ (special y).finite)
    (k : b ∈ (special y).finite) : ∃ γ' : 𝒪 y.Field, special y γ = γ' ∧ QuaternionForms.IsGeneric (𝒪.incl _) {special y a, special y b} γ' :=
  ⟨_, special_coe ((entire R).ofConst γ), (QuaternionForms.IsGeneric.of_map (c := (special y).finite.ofConst) (A := {.mk a m, .mk b k}) (φ := (special y).finite.incl)
    (fun _ _ => CSubring.Ty.ext) (by rw [Set.image_pair]; exact g)).transport (y.hom.comp (entire R).ofConst) ((special y).restrict le_rfl)
      (fun c => (special_coe ((entire R).ofConst c)).symm) (by rw [Set.image_pair]; exact subset_rfl)⟩

variable {L : GaussianFoundations.Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {S : Square L n} {𝓖 : Setting L n} {𝔞 : ℝ → ℝ × ℝ → Set S.R} {D D' : ℝ × ℝ} {θ θ' t t' : ℝ}
  {s c b : S.R} {K : Type} [OpField K] [Consts K S.F]

variable (𝔞) in
def Has (θ : ℝ) (D : ℝ × ℝ) (s : S.R) : Prop := S.theta D * s ∈ 𝔞 θ D

theorem has_of_mem (m : s ∈ 𝔞 θ D) : Has 𝔞 θ D (S.theta (-D) * s) := by simpa [Has]

theorem theta_cancel (m : s ∈ S.sec D) : S.theta D * (S.theta (-D) * s) ∈ S.sec D := by simpa

namespace IsFiltration
variable (f : IsFiltration S 𝔞)
include f

theorem has_mul (a : Has 𝔞 θ D s) (b : Has 𝔞 θ' D' c) : Has 𝔞 (θ + θ') (D + D') (s * c) := by
  simpa [Has, ← (commute_theta _ s).left_comm, mul_assoc] using f.mul a b

theorem has_mono (a : Has 𝔞 θ D s) (l : θ' ≤ θ) (k : D ≤ D') : Has 𝔞 θ' D' s :=
  f.anti _ l (by simpa using f.mul (f.zero _ (theta_mem (sub_nonneg.2 k))) a)

theorem has_const (h : Facts S 𝓖 K) (m : c ∈ h.field.const) : Has 𝔞 0 0 c := by simpa [Has] using f.zero _ (h.const_sec m)

theorem has_pow (h : Facts S 𝓖 K) {k : ℕ} (a : Has 𝔞 θ D s) (p : IsPow s k c) : Has 𝔞 (k * θ) ((k : ℝ) • D) c := by
  let _ := h.field
  induction p with
  | zero => simpa using f.has_const h (one_mem _)
  | succ g _ _ ih =>
    obtain ⟨γ, x, γ', y, e⟩ := exists_conj g s
    simpa [e, add_mul, add_smul] using f.has_mul ih (f.has_mul (f.has_mul (f.has_const h x) a) (f.has_const h y))

theorem isFunction (a : Has 𝔞 θ D s) : IsFunction S s := fun _ p =>
  have l : D ≤ (‖D‖, ‖D‖) := ⟨(le_abs_self _).trans (norm_fst_le D), (le_abs_self _).trans (norm_snd_le D)⟩
  ⟨‖D‖, norm_nonneg _, _, f.le _ _ (f.has_mono a le_rfl l), _, theta_mem ⟨norm_nonneg _, norm_nonneg _⟩, isUnit_theta _, by simp [(commute_theta _ s).eq, p.le]⟩

end IsFiltration

theorem isFiltration_sec (S : Square L n) : IsFiltration S fun _ D => S.sec D := ⟨fun _ _ => le_rfl, fun _ => le_rfl, fun _ _ => le_rfl, S.mul_mem, S.root_mem⟩

theorem isFunction_of_mem (m : s ∈ S.sec D) : IsFunction S (S.theta (-D) * s) := (isFiltration_sec S).isFunction (θ := 0) (has_of_mem m)

theorem exists_scale (p : 0 < D.1) (q : 0 < D.2) : ∃ C > (0 : ℝ), ∀ t ≥ 0, (t, t) ≤ (C * t) • D :=
  ⟨D.1⁻¹ + D.2⁻¹, by positivity, fun t o => by constructor <;> (dsimp; field_simp; nlinarith)⟩

variable (S) in
def fixedHom : Op (Sht (matrices L) n) →ₒ S.F₁ := (ofOp S.F₁).comp (.ofFEmb S.emb)

@[simp] theorem coe_fixedHom : ⇑(fixedHom S) = S.fixed := rfl

theorem Facts.isFactor (h : Facts S 𝓖 K) : ∀ ι ∈ [S.y, S.x], IsFactor S 𝓖 (ι.comp (fixedHom S)) := fun ι m => by
  obtain ⟨Q, q, z, pos, below⟩ := h.polytope
  refine ⟨fun a c => ⟨a, c, ι, m, rfl⟩, Q, q, z, pos, 1, one_pos, fun t p c l => ?_⟩
  have k := below t p c l
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  obtain rfl | rfl := m
  · exact (isFiltration_sec S).has_mono (θ := 0) (D := (t, 0)) (by simpa [Has, Square.theta] using! k.1) le_rfl (by simp [p.le])
  · exact (isFiltration_sec S).has_mono (θ := 0) (D := (0, t)) (by simpa [Has, Square.theta] using! k.2) le_rfl (by simp [p.le])

variable (S) in
structure IsSymmetry (φ : S.F →ₒ S.F) : Prop where
  const (a : Op (Sht (matrices L) n)) : Sht.consts _ n a.graph → ∀ ι ∈ [S.y, S.x],
    ∃ a' : Op (Sht (matrices L) n), Sht.consts _ n a'.graph ∧ ∃ j ∈ [S.y, S.x], j (S.fixed a') = φ (ι (S.fixed a))
  onto : ∀ γ ∈ S.sec 0, ∃ γ' ∈ S.sec 0, UltraPower.map late φ γ' = γ
  degree : ∃ C > (0 : ℝ), ∀ t ≥ 0, ∀ s, S.theta (t, t) * s ∈ S.sec (t, t) → S.theta (C * t, C * t) * UltraPower.map late φ s ∈ S.sec (C * t, C * t)

theorem IsSymmetry.isFunction {φ} (h : IsSymmetry S φ) (m : IsFunction S s) : IsFunction S (UltraPower.map late φ s) := fun ε p => by
  obtain ⟨C, C0, k⟩ := h.degree
  obtain ⟨t, o, β, a, σ, b, u, l⟩ := m ε p
  refine ⟨C * t, by positivity, _, k t o _ (theta_cancel a), _, k t o _ (theta_cancel b),
    (isUnit_theta _).mul (((isUnit_theta _).mul u).map _), ?_⟩
  rwa [← (commute_theta _ _).left_comm, ← mul_sub, rank_unit_mul (isUnit_theta _), ← map_mul, ← map_sub, OpHom.rank_map, ← (commute_theta _ s).left_comm, ← mul_sub,
    rank_unit_mul (isUnit_theta _)]

@[reducible] def Places.comap (P : Places S 𝓖) {φ} (h : IsSymmetry S φ) : Places S 𝓖 where
  Index := P.Index
  μ := P.μ
  Field := P.Field
  val x a := P.val x (UltraPower.map late φ a)
  one x := by simp [P.one]
  copy x g a := by rw [map_smul, P.copy]
  add a b := by simpa only [map_add] using P.add (h.isFunction a) (h.isFunction b)
  mul a b := by simpa only [map_mul] using P.mul (h.isFunction a) (h.isFunction b)
  rank_le a := by simpa only [OpHom.rank_map] using P.rank_le (h.isFunction a)
  measurable _ := P.measurable _
  moderate := by
    obtain ⟨C, C0, k⟩ := h.degree
    obtain ⟨C', C0', l⟩ := P.moderate
    refine ⟨C' * C, by positivity, fun t o s m => ?_⟩
    have := l _ (by positivity) _ (k t o _ (theta_cancel m))
    rw [theta_mul, neg_add_cancel, theta_zero, one_mul, ← mul_assoc] at this
    exact this.imp_right fun l u => l ((isUnit_theta _).mul (((isUnit_theta _).mul u).map _))
  generic a b := by
    obtain ⟨γ, m, k⟩ := P.generic (h.isFunction a) (h.isFunction b)
    obtain ⟨γ, m', rfl⟩ := h.onto γ m
    exact ⟨γ, m', k⟩
  marginal ι i := by
    obtain ⟨C, C0, k⟩ := h.degree
    obtain ⟨Q, q, z, pos, C', C0', l⟩ := i.polytope
    obtain ⟨p, m, e⟩ := P.marginal (φ.comp ι) ⟨fun a c => let ⟨a', c, j, m, e⟩ := i.const a c; by simpa only [e] using! h.const a' c j m,
      Q, q, z, pos, C * C', by positivity, fun t p c b => by simpa only [mul_assoc, UltraPower.map_mk] using! k _ (by positivity) _ (l t p c b)⟩
    exact ⟨p, m, fun c t => ⟨((P.marginal ι i).choose_spec.2 c t).1, by simpa only [UltraPower.map_mk] using! (e c t).2⟩⟩

set_option maxHeartbeats 500000 in
theorem Exceeds.exists_rules (ex : Exceeds S 𝓖 𝔞 D b) (h : Facts S 𝓖 K) (f : IsFiltration S 𝔞) (p₁ : 0 < D.1) (p₂ : 0 < D.2) (mem : b ∈ S.sec D) :
    ∃ (R : Type) (_ : CField R) (j : InPower K S.F R late) (b' : R), j.hom b' = S.theta (-D) * b ∧ (∀ a, IsFunction S a → ∃ s, j.hom s = a) ∧
      letI sec (q : ℝ) (s : R) := ∃ t ∈ Set.Ico 0 q, Has 𝔞 0 (t • D) (j.hom s)
      Fractions (fun s => ∃ q, sec q s) ∧ Rules sec (fun i a => {s | Has 𝔞 i ((i + a : ℝ) • D) (j.hom s)}) b' := by
  let _ := h.field
  have D0 : 0 ≤ D := ⟨p₁.le, p₂.le⟩
  obtain ⟨R, hR⟩ := h.exists_functions
  obtain ⟨C, C0, scale⟩ := exists_scale p₁ p₂
  have lift (a) (m : IsFunction S a) : ∃ s, R.incl s = a := R.exists_incl ((hR a).2 m)
  obtain ⟨b', eb⟩ := lift _ (isFunction_of_mem mem)
  have secs {s t} (o : 0 ≤ t) (m : s ∈ S.sec (t, t)) : ∃ s', R.incl s' = S.theta (-(t, t)) * s ∧ Has 𝔞 0 ((C * t) • D) (R.incl s') :=
    (lift _ (isFunction_of_mem m)).imp fun _ e => ⟨e, e ▸ f.has_mono (has_of_mem (f.zero _ m)) le_rfl (scale t o)⟩
  have unit {s' s D} (e : R.incl s' = S.theta D * s) (u : IsUnit s) : IsUnit s' := (SubAux.isUnit_map R.incl).1 (e ▸ (isUnit_theta _).mul u)
  have dense : Fractions fun s => ∃ q : ℝ, ∃ t ∈ Set.Ico 0 q, Has 𝔞 0 (t • D) (R.incl s) := fun a ε p => by
    obtain ⟨t, o, β, m, σ, k, u, l⟩ := (hR (R.incl a)).1 (by simp) ε p
    obtain ⟨β', e, m⟩ := secs o m
    obtain ⟨σ', e', k⟩ := secs o k
    refine ⟨β', σ', ⟨_, _, ⟨by positivity, lt_add_one _⟩, m⟩, ⟨_, _, ⟨by positivity, lt_add_one _⟩, k⟩, unit e' u, ?_⟩
    rwa [← R.incl.rank_map, map_sub, map_mul, e, e', ← (commute_theta _ _).left_comm, ← mul_sub, rank_unit_mul (isUnit_theta _)]
  refine ⟨R.Field, inferInstance, ⟨R.incl, fun m => h.mem_consts.1 (R.incl_mem_consts.2 m)⟩, b', eb, lift, dense, fun μ _ heights low => ?_⟩
  have fin (a : R.Field) : ∀ᵐ y ∂μ.fst, a ∈ (special y).finite := ae_finite_of_closure <| Metric.mem_closure_iff.2 fun ε p => by
    obtain ⟨β, σ, ⟨q, m⟩, ⟨r, n⟩, u, d⟩ := dense a _ (half_pos p)
    exact ⟨β * Ring.inverse σ, (((height_mul_le ..).trans (add_le_add (heights _ _ m).1 ((heights _ _ n).2 u))).trans_lt (by finiteness)).ne,
      by rw [dist_eq_norm, rank_sub_fraction u]; linarith⟩
  have pull {p : Pt (Entire R.Field) → Prop} (h : ∀ᵐ y ∂μ.fst, p y) : ∀ᵐ y ∂μ, p y.1 := ae_of_ae_map measurable_fst.aemeasurable h
  have real {θ t : ℝ} {s} (a : 0 ≤ θ) (b : 0 ≤ t) (m : Has 𝔞 θ ((θ + t) • D) (R.incl s)) : ∀ᵐ x ∂μ, (θ * x.2 - 5 * t : ℝ) ≤ v (special x.1 s) := by
    have pow (k : ℕ) := low ⌊k * θ⌋₊ (⌈k * t⌉₊ + 1) (standardTensorPower default k s) (f.has_mono (f.has_pow h m ((isPow_tensorPower ..).map R.incl)) (Nat.floor_le (by positivity)) (by
      rw [smul_smul]; exact smul_le_smul_of_nonneg_right (by push_cast; linarith [Nat.lt_floor_add_one (k * θ), Nat.le_ceil (k * t)]) D0))
    filter_upwards [ae_all_iff.2 pow, pull (fin s)] with x l m
    refine le_v_iff_rks.2 fun r lt => ?_
    obtain ⟨k, z, big⟩ := ((eventually_gt_atTop 0).and ((tendsto_const_div_atTop_nhds_zero_nat (11 : ℝ)).eventually_lt_const (sub_pos.2 lt))).exists
    have p : IsPow (special x.1 s) k (special x.1 (standardTensorPower default k s)) := by
      convert (isPow_tensorPower default k (CSubring.Ty.mk s m)).map ((special x.1).restrict le_rfl)
      exacts [rfl, congrArg (special x.1) (map_tensorPower default (special x.1).finite.incl (a := .mk s m)).symm]
    refine rks_eq_zero_of_le (le_v_of_isPow p z (le_v_of_le (l k) ?_)) (lt_sub_comm.1 big)
    rw [mul_sub, mul_div_cancel₀ _ (by positivity)]
    push_cast
    nlinarith [Nat.lt_floor_add_one (k * θ), Nat.floor_le (a := k * θ) (by positivity), Nat.ceil_lt_add_one (a := k * t) (by positivity), x.2.2.2]
  obtain ⟨val, hval, junk⟩ : ∃ val : ∀ y : Pt (Entire R.Field), S.R → y.Field, (∀ y s, val y (R.incl s) = special y s) ∧ ∀ a, (∃ s, R.incl s = a) ∨ ∀ y (g : 𝔖), val y (g • a) = 0 :=
    ⟨fun y => Function.extend R.incl (special y) 0, fun _ _ => R.incl.injective.extend_apply .., fun a => or_iff_not_imp_left.2 fun no y g =>
      Function.extend_apply' _ _ _ fun ⟨s, e⟩ => no ⟨g⁻¹ • s, by simp [e]⟩⟩
  have obj540 {a} (e : ∀ y (g : 𝔖), val y (g • a) = 0) (y) : val y a = 0 := by simpa using e y 1
  refine (ex ⟨_, μ, (·.1.Field), (val ·.1), fun x => by simpa using hval x.1 1, fun x g a => ?_, fun {a b} m k => ?_, fun {a b} m k => ?_, fun {a} m => ?_, fun a r => ?_,
    ⟨10 * C, by positivity, fun t o s m => ?_⟩, fun ι m => ?_, fun {a b} m k => ?_⟩ (·.2) (measurable_subtype_coe.comp measurable_snd) fun θ o c m => ?_).mono
    fun x l => by simpa only [← eb, hval] using l
  · obtain ⟨s, rfl⟩ | e := junk a
    · rw [← map_smul, hval, hval, Special.map_smul]
    · simp [e, obj540 e]
  · obtain ⟨⟨a, rfl⟩, b, rfl⟩ := And.intro (lift a m) (lift b k)
    exact (pull ((fin a).and (fin b))).mono fun x k => by simp only [← map_add, hval, (special x.1).map_add k.1 k.2]
  · obtain ⟨⟨a, rfl⟩, b, rfl⟩ := And.intro (lift a m) (lift b k)
    exact (pull ((fin a).and (fin b))).mono fun x k => by simp only [← map_mul, hval, (special x.1).map_mul k.1 k.2]
  · obtain ⟨a, rfl⟩ := lift a m
    simpa [hval] using pull (ae_rank_sub_le fin a 0)
  · obtain ⟨s, rfl⟩ | e := junk a
    · simpa only [hval, Function.comp_def] using (lawMeasurable_special s r).comp measurable_fst
    · simp [obj540 e]
  · obtain ⟨s', e, k⟩ := secs o m
    simp only [← e, hval]
    refine ⟨(real le_rfl (mul_nonneg C0.le o) (by rwa [zero_add])).mono fun _ l => le_v_of_le l (by nlinarith), fun u => ?_⟩
    replace u := unit e u
    have eq : ∫⁻ x, len (special x.1 s') ∂μ = Place.height μ.fst (Ring.inverse s') := by
      rw [height_eq (fin _), Measure.fst, lintegral_map (lawMeasurable_special _).pole measurable_fst]
      refine lintegral_congr_ae ((pull ((fin s').and (fin (Ring.inverse s')))).mono fun x k => ?_)
      have i := Special.Place.map_eq_one (special x.1) k.1 k.2 (Ring.mul_inverse_cancel _ u)
      exact (Valued.LengthLaw.pole_inverse (.of_mul_eq_one _ i)).symm.trans (congrArg _ (Special.Place.inverse_eq i))
    rw [eq, mul_assoc]
    exact ge_of_tendsto (x := 𝓝[>] (C * t)) (((ENNReal.continuous_ofReal.comp (continuous_const_mul 10)).tendsto _).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun q l => (heights q s' ⟨_, ⟨by positivity, l⟩, k⟩).2 u)
  · obtain ⟨Q, q, z, pos, C', C0', below⟩ := m.polytope
    obtain ⟨x, mod, k⟩ := exists_marginal 𝓖.isUnits 𝓖.stable (K' := K) R.incl
      (fun x => have m := h.mem_consts.2 ⟨x, rfl⟩; (R.exists_incl (R.const_mem m)).imp fun s (e : R.incl s = _) => ⟨R.incl_mem_consts.1 (e ▸ m), e.symm⟩) q z pos
      ι (fun a c => by
        obtain ⟨a', c, j, m, e⟩ := m.const a c
        simp only [List.mem_cons, List.not_mem_nil, or_false] at m
        obtain rfl | rfl := m; exacts [e ▸ (h.fixed_const c).1, e ▸ (h.fixed_const c).2]) fin (C := 20 * C * C') (by positivity) fun {y t} p l => by
        have o : (0 : ℝ) < t := mod_cast p
        have k := f.has_mono (f.zero _ (below t p y (Volume.points_smul p Q ▸ l))) le_rfl (scale _ (by positivity))
        obtain ⟨s, e⟩ := lift _ (f.isFunction k)
        exact ⟨s, e.symm, by
          rw [show 20 * C * C' * t = 10 * (2 * (C * (C' * t))) by ring]; exact heights _ s ⟨_, ⟨by positivity, lt_two_mul_self (by positivity)⟩, e ▸ k⟩⟩
    refine ⟨x, mod, fun c m => ?_⟩
    obtain ⟨s, e : UltraPower.mk late (ι ∘ c) = _, k⟩ := k c m
    exact e ▸ ⟨(hR _).1 (by simp), fun y => (k y).trans (hval ..).symm⟩
  · obtain ⟨⟨a, rfl⟩, b, rfl⟩ := And.intro (lift a m) (lift b k)
    obtain ⟨γ, g⟩ := (CField.serves R.Field).exists_generic (Set.to_countable {a, b})
    exact ⟨R.incl γ, h.const_sec (R.incl_mem_consts.2 γ.mem), (pull ((fin a).and (fin b))).mono fun x k => by simpa only [hval] using generic_special g k.1 k.2⟩
  · obtain ⟨s, e⟩ := lift _ (f.isFunction (has_of_mem m))
    simpa only [← e, hval, mul_zero, sub_zero] using real (s := s) o le_rfl (by simpa only [e, add_zero] using has_of_mem m)

end FormsAsCovers.Blur.Skoda

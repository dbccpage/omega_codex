import Gln.GaussianModel.QuaternionForms.ValuedFieldLimits.Rescaling.Theorems
import Gln.GaussianModel.QuaternionForms.ValuedField.Main
import Gln.GaussianModel.QuaternionForms.ValuedFieldLimits.Subfield.Main

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology

variable {E F K : Type} [VField E] [VField F] [VField K] {φ : E →ᵥ F} {c d : ℝ} {α γ : Type*} {l : Filter α} [MulAction 𝔖 γ] {z : γ} {x : F}

namespace Completing

def meas (f : E →+* F) : Meas E →+* Meas F := f

theorem isometry_meas (φ : E →ᵥ F) : Isometry (meas φ.toRingHom) := .of_dist_eq fun (a b : E) =>
  show dist (toMeas (φ a)) (toMeas (φ b)) = dist (toMeas a) (toMeas b) by rw [dist_toMeas, dist_toMeas, ← map_sub, φ.distInMeasureFromZero_map]

theorem tendstoM {a : ℕ → F} (l : ∀ n : ℕ, (n : ℝ) ≤ v (x - a n)) : TendstoM a atTop x :=
  tendstoM_of_v fun s => (tendsto_natCast_atTop_atTop.eventually_ge_atTop s).mono fun n k => v_sub_comm x _ ▸ le_v_of_le (l n) k

theorem exists_extension {A B C : Type} [Ring A] [Ring B] [Ring C] [MetricSpace A] [MetricSpace B] [MetricSpace C] [IsUniformAddGroup A]
    [IsUniformAddGroup C] [IsTopologicalRing B] [IsTopologicalRing C] [CompleteSpace C] (i : A →+* B) (h : Isometry i) (d : DenseRange i)
    (f : A →+* C) (c : Continuous f) : ∃ g : B →+* C, Continuous g ∧ ∀ a, g (i a) = f a :=
  have u := uniformContinuous_addMonoidHom_of_continuous c
  ⟨IsDenseInducing.extendRingHom h.isUniformInducing d u, (uniformContinuous_uniformly_extend h.isUniformInducing d u).continuous,
    uniformly_extend_of_ind h.isUniformInducing d u⟩

theorem exists_inverse {a : ℕ → E} (t : TendstoM (fun n => φ (a n)) atTop x) :
    ∃ b : ℕ → E, TendstoM (fun n => φ (b n)) atTop (Ring.inverse x) := by
  by_cases u : IsUnit x
  swap; exact ⟨0, by simpa [Ring.inverse_non_unit _ u] using tendstoM_const⟩
  choose b w e using fun n => exists_unit_regular (a n)
  have near : Tendsto (fun n => Ring.inverse (b n) - a n) atTop (𝓝 0) := NormedAddGroup.tendsto_nhds_zero.2 fun ε p => by
    obtain ⟨s, l⟩ := ((tendsto_rks_atTop x).eventually_const_lt (u := 1 - ε) (by simpa [isUnit_iff_rank.1 u])).exists
    filter_upwards [(t.rks s).eventually_const_lt l] with n l
    rw [← rank_mul_unit (w n), sub_mul, Ring.inverse_mul_cancel _ (w n), rank_one_sub (by rw [← mul_assoc, e]), rank_mul_unit (w n)]
    linarith [rks_le_rank s (φ (a n)), φ.rank_map (a n)]
  refine ⟨b, (((t.add ((tendstoM_of_rank near).map φ)).inverse (by simpa) (.of_forall fun n => by simpa using (w n).ringInverse.map φ)).congr
    (g := fun n => φ (b n)) (.of_forall fun n => ?_)) |> (by simpa using ·)⟩
  simpa [Ring.inverse_inverse (w n)] using (Completing.map_inverse φ.toOpHom (Ring.inverse (b n))).symm

end Completing

theorem ValuedFieldHom.exists_le_v_sub (φ : E →ᵥ F) (h : ∀ s, ∀ ε > 0, ∃ a, rks s (x - φ a) < ε) (s : ℝ) : ∃ a, s ≤ v (x - φ a) := by
  obtain ⟨a, -, k⟩ := exists_of_improvements (f := fun a => rks s (x - φ a)) 2 isClosed_univ
    ((continuous_rks s).comp (continuous_const.sub φ.toOpHom.continuous)) univ_nonempty fun a _ ε p l => by
    obtain ⟨b, k⟩ := h s _ (half_pos p)
    have := rks_sub_le s (x - φ a) (x - φ b)
    rw [sub_sub_sub_cancel_left, ← map_sub, φ.rks_map] at this
    obtain ⟨n, q, r⟩ := exists_of_rks_lt (s := s) (a := b - a) (ε := 2 * ε) (by linarith)
    refine ⟨b - n, trivial, ?_, by rw [dist_eq_norm', sub_right_comm]; exact r.le⟩
    rwa [map_sub, ← sub_add, rks_add_of_rks_eq_zero (by simpa using rks_eq_zero q)]
  exact ⟨a, le_v_of_rks (k.antisymm (by simp))⟩

theorem ValuedFieldHom.dense_of_rks (h : ∀ x s, ∀ ε > 0, ∃ a, rks s (x - φ a) < ε) : φ.Dense := fun x => φ.exists_le_v_sub (h x)

theorem ValuedFieldHom.exists_of_tendstoM [VComplete E] [l.NeBot] (φ : E →ᵥ F) {f : α → E} (h : TendstoM (fun i => φ (f i)) l x) : ∃ a, φ a = x :=
  (exists_tendstoM (l := l) (f := f) (φ.tendstoM_map.1 (by simpa using (h.comp tendsto_fst).sub (h.comp tendsto_snd)))).imp
    fun _ t => (t.map φ).unique h

namespace ValuedFieldHom.Dense

theorem comp {ψ : F →ᵥ K} (k : ψ.Dense) (h : φ.Dense) : (ψ.comp φ).Dense := fun x s =>
  let ⟨b, p⟩ := k x s; (h b s).imp fun a q => by simpa using le_v_add p (q.trans (ψ.v_map _).ge)
theorem exists_tendstoM (h : φ.Dense) (x : F) : ∃ a : ℕ → E, TendstoM (fun n => φ (a n)) atTop x := by
  choose a l using fun n : ℕ => h x n
  exact ⟨a, Completing.tendstoM l⟩
theorem exists_apart (h : φ.Dense) (k : x ⫫ z) (s : ℝ) : ∃ a, s ≤ v (x - φ a) ∧ a ⫫ z :=
  let ⟨a, l⟩ := h x s; let ⟨g, e, p⟩ := k.exists_copy a; ⟨g • a, by rwa [← e, map_smul, ← smul_sub, v_smul], p⟩

theorem exists_int (h : φ.Dense) (x : 𝒪 F) (s : ℝ) : ∃ a : 𝒪 E, s ≤ v ((x : F) - φ a) :=
  let ⟨a, l⟩ := h x (max s 0)
  ⟨.mk a (by simpa using le_v_sub x.v_nonneg (le_v_of_le l (le_max_right ..))), le_v_of_le l (le_max_left ..)⟩

theorem denseRange_int (h : φ.Dense) : DenseRange φ.int := fun x => by
  choose a l using fun n : ℕ => h.exists_int x n
  exact mem_closure_of_tendsto (f := fun n => φ.int (a n)) (𝒪.tendsto_iff.2 (Completing.tendstoM l)) (by simp)
theorem surjective [VComplete E] (h : φ.Dense) : Surjective φ := fun x => (h.exists_tendstoM x).elim fun _ => φ.exists_of_tendstoM

theorem ext (h : φ.Dense) {ψ χ : F →ₒ K} (p : Scales c ψ) (q : Scales d χ) (e : ∀ a, ψ (φ a) = χ (φ a)) : ψ = χ :=
  OpHom.ext fun x => let ⟨_, t⟩ := h.exists_tendstoM x; (p.tendstoM_iff.2 t).unique (by simpa only [e] using q.tendstoM_iff.2 t)

theorem hom_ext (h : φ.Dense) {ψ χ : F →ᵥ K} (e : ∀ a, ψ (φ a) = χ (φ a)) : ψ = χ :=
  ValuedFieldHom.ext fun a => congr($(h.ext ψ.scales χ.scales e) a)

theorem exists_scales [VComplete K] (h : φ.Dense) {ψ : E →ₒ K} (p : Scales c ψ) : ∃ χ : F →ₒ K, Scales c χ ∧ ∀ a, χ (φ a) = ψ a := by
  obtain ⟨f, co, e⟩ := Completing.exists_extension _ (Completing.isometry_meas φ)
    (fun x => let ⟨a, t⟩ := h.exists_tendstoM (toMeas.symm x); mem_closure_of_tendsto (tendstoM_iff.1 t) (.of_forall fun n => ⟨toMeas (a n), rfl⟩))
    (Completing.meas ψ.toRingHom) (continuous_iff_continuousAt.2 fun a =>
      (tendstoM_iff (E := K)).1 (p.tendstoM_iff.2 ((tendstoM_iff (f := toMeas.symm) (a := toMeas.symm a)).2 tendsto_id)))
  let χ : F →+* K := f
  have lim {a : ℕ → E} {x} (t : TendstoM (fun n => φ (a n)) atTop x) : TendstoM (fun n => ψ (a n)) atTop (χ x) :=
    tendstoM_iff.2 (((co.tendsto _).comp (tendstoM_iff.1 t)).congr fun n => e (toMeas (a n)))
  refine ⟨⟨χ, fun g x => ?_, rank_ringHom χ⟩, .of_rks p.pos fun x s => ?_, e⟩ <;> obtain ⟨a, t⟩ := h.exists_tendstoM x
  · exact (lim (a := (g • a ·)) (by simpa using t.smul g)).unique (by simpa using (lim t).smul g)
  · exact tendsto_nhds_unique ((lim t).rks _) (by simpa [p.rks_map, p.pos.ne'] using t.rks s)

theorem exists_hom [VComplete K] (h : φ.Dense) (ψ : E →ᵥ K) : ∃ χ : F →ᵥ K, ∀ a, χ (φ a) = ψ a :=
  let ⟨_, p, e⟩ := h.exists_scales ψ.scales; ⟨p.toVHom, e⟩

theorem exists_point [VComplete K] (h : φ.Dense) (y : 𝒪 E →ᵣ 𝒪 K) (p : y.depth ≠ 0) : ∃! x : 𝒪 F →ᵣ 𝒪 K, x.comp φ.int = y := by
  obtain ⟨f, co, (e : ∀ a, f (φ.int a) = y a)⟩ :=
    Completing.exists_extension φ.int.toRingHom φ.isometry_int h.denseRange_int y.toRingHom (y.continuous_depth p)
  refine ⟨⟨f, fun g x => ?_⟩, NHom.ext e, ?_⟩
  · exact h.denseRange_int.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) fun a => by rw [← map_smul, e, e, map_smul]
  · rintro x rfl
    rw [NHom.depth_comp _ _ (by simp)] at p
    exact DFunLike.coe_injective (h.denseRange_int.equalizer (x.continuous_depth (by simpa using p)) co (funext e).symm)

theorem tendstoM (h : φ.Dense) {ψ : α → F →ₒ K} {k : α → ℝ} (p : ∀ i, Scales (k i) (ψ i)) (o : 0 < d) (b : ∀ᶠ i in l, d ≤ k i) {χ : F →ₒ K}
    (q : Scales c χ) (t : ∀ a, TendstoM (fun i => ψ i (φ a)) l (χ (φ a))) (x : F) : TendstoM (fun i => ψ i x) l (χ x) := by
  intro s
  obtain ⟨r, r0, r1, r2⟩ := ((eventually_gt_atTop 0).and ((eventually_gt_atTop (s / c)).and (eventually_gt_atTop (s / d)))).exists
  obtain ⟨a, n⟩ := h x r
  refine (t a s).congr' (b.mono fun i b => ?_)
  beta_reduce
  rw [show ψ i x - χ x = ψ i (φ a) - χ (φ a) + ψ i (x - φ a) + -χ (x - φ a) by simp only [map_sub]; abel,
    rks_add_of_rks_eq_zero, rks_add_of_rks_eq_zero]
  · rw [(p i).rks_map]
    exact rks_eq_zero_of_le n ((div_lt_iff₀ (p i).pos).2 (((div_lt_iff₀ o).1 r2).trans_le (by gcongr)))
  · rw [rks_neg, q.rks_map, rks_eq_zero_of_le n r1]

end ValuedFieldHom.Dense

variable (E) in
theorem exists_completed : ∃ (F : Type) (_ : VField F) (φ : E →ᵥ F), VComplete F ∧ φ.Dense ∧ ∀ x, x ∈ consts F ↔ ∃ a ∈ consts E, φ a = x := by
  obtain ⟨K, _, _, ⟨ψ⟩⟩ : ∃ (K : Type) (_ : VField K), VComplete K ∧ Nonempty (E →ᵥ K) := ⟨HyperfilterUltrapower E, _, inferInstance, ⟨Ultra.diag _⟩⟩
  let S : Subring K := (toMeas.toRingHom.comp ψ.toRingHom).range.topologicalClosure.comap toMeas.toRingHom
  have mem {x} : x ∈ S ↔ ∃ a : ℕ → E, TendstoM (fun n => ψ (a n)) atTop x := by
    refine (mem_closure_iff_seq_limit (X := Meas K)).trans ⟨fun ⟨y, m, t⟩ => ?_, 
      fun ⟨a, t⟩ => ⟨fun n => toMeas (ψ (a n)), fun n => ⟨a n, rfl⟩, tendstoM_iff.1 t⟩⟩
    choose a e using m
    exact ⟨a, tendstoM_iff.2 (t.congr fun n => (e n).symm)⟩
  have le (a) : ψ a ∈ S := mem.2 ⟨fun _ => a, tendstoM_const⟩
  obtain ⟨F, _, j, r, cs⟩ := exists_valuedSubfield (ψ.int.comp (𝒪.ofConst E)) S (isClosed_closure.preimage continuous_toMeas)
    (fun g x m => let ⟨a, t⟩ := mem.1 m; mem.2 ⟨(g • a ·), by simpa using t.smul g⟩)
    (fun x m => (mem.1 m).elim fun _ t => mem.2 (Completing.exists_inverse t)) (fun _ => le _)
    (fun g T x n f m => by
      choose a t using fun n => mem.1 (m n)
      refine (CField.serves E g T (fun n => a n.unpair.1 n.unpair.2) n f).imp fun θ h => ⟨h.1, h.2.1, fun n => ?_⟩
      refine (tendstoM_const.mul (t n)).unique ((((t n).smul g).mul tendstoM_const).congr (.of_forall fun i => ?_))
      simpa using congr(ψ $((h.2.2 (n.pair i)).symm)))
    fun ε p => let ⟨a, w⟩ := exists_within E (half_lt_self p); ⟨_, le a, _, half_pos p, by simpa⟩
  choose f e using fun a => r.superset (le a)
  have i : Injective j := j.toOpHom.injective
  refine ⟨F, _, ⟨⟨.mk' ⟨⟨f, i (by simp [e])⟩, fun _ _ => i (by simp [e])⟩ fun _ _ => i (by simp [e]),
    fun g a => (i (by simp [e]) : f _ = g • f a), fun a => (by rw [← j.rank_map, e, ψ.rank_map] : ‖f a‖ = _)⟩,
    fun a => (by rw [← j.v_map, e, ψ.v_map] : v (f a) = _)⟩, ?_, ValuedFieldHom.dense_of_rks fun x s ε p => ?_, fun x => ?_⟩
  · rw [vComplete_iff, completeSpace_iff_isComplete_range (Completing.isometry_meas j).isUniformInducing,
      show range (Completing.meas j.toRingHom) = closure _ from r]
    exact isClosed_closure.isComplete
  · obtain ⟨a, t⟩ := mem.1 (r.subset (mem_range_self x))
    obtain ⟨n, l⟩ := ((t s).eventually_lt_const p).exists
    exact ⟨a n, by beta_reduce at l; rwa [← e, ← map_sub, j.rks_map, rks_sub_comm] at l⟩
  · exact (cs x).trans ⟨fun ⟨b, h⟩ => ⟨b, b.mem, i ((e _).trans h.symm)⟩, fun ⟨a, m, h⟩ => ⟨.mk a m, h ▸ e a⟩⟩

variable (E) in
def Completed : Type := (exists_completed E).choose

namespace Completed

instance field : VField (Completed E) := (exists_completed E).choose_spec.choose

variable (E) in
def of : E →ᵥ Completed E := (exists_completed E).choose_spec.choose_spec.choose

instance complete : VComplete (Completed E) := (exists_completed E).choose_spec.choose_spec.choose_spec.1

variable (E) in
theorem dense : (of E).Dense := (exists_completed E).choose_spec.choose_spec.choose_spec.2.1

theorem mem_consts {x : Completed E} : x ∈ consts _ ↔ ∃ a ∈ consts E, of E a = x := (exists_completed E).choose_spec.choose_spec.choose_spec.2.2 x
@[simp] theorem of_mem_consts {a : E} : of E a ∈ consts _ ↔ a ∈ consts E := by
  simp [mem_consts, (show Injective (of E) from (of E).toOpHom.injective).eq_iff]

variable (E) in
def ofConst : Const E →ₒ Const (Completed E) :=
  ⟨⟨⟨⟨fun a => .mk (of E a) (by simp), by ext; simp⟩, fun _ _ => by ext; simp⟩, by ext; simp, fun _ _ => by ext; simp⟩,
    fun _ _ => by ext; simp, fun a => (of E).rank_map a⟩

@[simp] theorem coe_ofConst (a : Const E) : (ofConst E a : Completed E) = of E a := rfl
theorem bijective_ofConst : Bijective (ofConst E) :=
  ⟨OpHom.injective _, fun x => let ⟨a, m, e⟩ := mem_consts.1 x.mem; ⟨.mk a m, Const.ext e⟩⟩

def lift [VComplete K] (ψ : E →ᵥ K) : Completed E →ᵥ K := ((dense E).exists_hom ψ).choose
@[simp] theorem lift_of [VComplete K] (ψ : E →ᵥ K) (a : E) : lift ψ (of E a) = ψ a := ((dense E).exists_hom ψ).choose_spec a

theorem mem_range_lift [VComplete K] {ψ : E →ᵥ K} {x : K} : x ∈ range (lift ψ) ↔ ∀ s, ∀ ε > 0, ∃ a, rks s (x - ψ a) < ε := by
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨y, rfl⟩ s ε p
    exact (dense E y (s + 1)).imp fun a l => by rwa [← lift_of ψ, ← map_sub, ValuedFieldHom.rks_map, rks_eq_zero_of_le l (by simp)]
  · choose a l using fun n : ℕ => ψ.exists_le_v_sub h n
    exact (lift ψ).exists_of_tendstoM (l := atTop) (f := fun n => of E (a n)) (by simpa using Completing.tendstoM l)

def map (ψ : E →ᵥ K) : Completed E →ᵥ Completed K := lift ((of K).comp ψ)
@[simp] theorem map_of (ψ : E →ᵥ K) (a : E) : map ψ (of E a) = of K (ψ a) := lift_of ..

def extend {ψ : E →ₒ K} (p : Scales c ψ) : Completed E →ₒ Completed K := ((dense E).exists_scales ((of K).scales.comp p)).choose

theorem scales_extend {ψ : E →ₒ K} (p : Scales c ψ) : Scales c (extend p) := by
  have : Scales (1 * c) (extend p) := ((dense E).exists_scales ((of K).scales.comp p)).choose_spec.1
  rwa [one_mul] at this
@[simp] theorem extend_of {ψ : E →ₒ K} (p : Scales c ψ) (a : E) : extend p (of E a) = of K (ψ a) :=
  ((dense E).exists_scales ((of K).scales.comp p)).choose_spec.2 a

end Completed

theorem vComplete_of_v (h : ∀ a : ℕ → E, (∀ n : ℕ, (n : ℝ) ≤ v (a (n + 1) - a n)) → ∃ b, TendstoM a atTop b) : VComplete E := by
  refine vComplete_iff.2 (Metric.complete_of_cauchySeq_tendsto fun u k => ?_)
  have i := Completing.isometry_meas (Completed.of E)
  obtain ⟨x, t⟩ := cauchySeq_tendsto_of_complete (i.uniformContinuous.comp_cauchySeq k)
  choose a l using fun n : ℕ => Completed.dense E (toMeas.symm x) n
  obtain ⟨b, m⟩ := h a fun n => by simpa [← map_sub] using le_v_sub (l n) (le_v_of_le (l (n + 1)) (by simp))
  obtain rfl : Completing.meas (Completed.of E).toRingHom (toMeas b) = x := ((m.map (Completed.of E)).unique (Completing.tendstoM l) :)
  exact ⟨_, i.tendsto_nhds_iff.2 t⟩

end QuaternionForms

import Gln.GaussianModel.QuaternionForms.ValuedFieldLimits.Basic.TightLimits
import Gln.GaussianModel.QuaternionForms.ValuedFieldLimits.Ultraproduct.Field
import Gln.GaussianModel.Foundations.Laurent.Series.Ultrapower

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology

variable {ι : Type} (U : Ultrafilter ι) {E E' E'' : ι → Type} [∀ i, VField (E i)] [∀ i, VField (E' i)] [∀ i, VField (E'' i)]
  {F K L : Type} [VField F] [VField K] [VField L] {γ : Type*} [MulAction 𝔖 γ] {z : γ} {s : ℝ}

theorem HasPure.of_hom [HasPure K] (φ : K →ᵥ F) : HasPure F := ⟨fun s => let ⟨a, h⟩ := HasPure.out (F := K) s; ⟨φ a, by simpa⟩⟩

theorem HasPure.exists_apart [HasPure F] [Nominal γ] (s : ℝ) (z : γ) : ∃ a : F, Within s s a ∧ a ⫫ z :=
  let ⟨a, h⟩ := HasPure.out (F := F) s; let ⟨g, k⟩ := exists_apart_copy a z; ⟨_, h.smul g, k⟩

variable {U} in
theorem Lim.hasPure [GaussianFoundations.Unbounded (U : Filter ι)] (Λ : Lim U E F) : HasPure F := ⟨fun s => by
  obtain ⟨ε, p, t, -⟩ := GaussianFoundations.exists_slow_pos (l := U.1) (p := fun _ _ => True) (by simp)
  obtain ⟨a, l, w⟩ := Family.choice_on countable_empty (fun i => exists_within (E i) (lt_add_of_pos_right s (p i))) fun g _ _ _ w => w.smul g
  exact ⟨Λ a, (Λ.lawTo (.of_v (fun i => (w i).le) l)).within_of_forall fun δ q =>
    (t.eventually_le_const q).mono fun i _ => (w i).mono (by linarith) (by linarith)⟩⟩

variable {U} in
theorem Lim.complete_of_onto [GaussianFoundations.Unbounded (U : Filter ι)] (Λ : Lim U E F) (o : ∀ x, ∃ a, Tight U a ∧ Λ a = x) : VComplete F := ⟨fun x c => by
  choose a t e using fun n => o (x n)
  obtain ⟨m, k, h⟩ := Limit.exists_diag t fun s ε p => (eventually_atTop_curry ((c s).eventually_lt_const p)).mono fun n h => h.mono fun m h =>
    (Λ.lawTo ((t n).sub (t m))).lt (by simpa [Λ.map_sub, t, e] using h)
  refine ⟨Λ fun i => a (m i) i, fun s => Limit.tendsto_rks_zero_iff.2 fun ε p => (h (s + 1) _ (half_pos p)).mono fun n h => ?_⟩
  rw [← e, ← Λ.map_sub (t n) k]
  exact ((Λ.lawTo ((t n).sub k)).rks_le (lt_add_one s) h).trans_lt (half_lt_self p)⟩

variable {U} in
theorem Ultraproduct.lim_mem_consts (P : Ultraproduct U E) {a : ∀ i, E i} (h : ∀ i, a i ∈ consts (E i)) :
    letI := P.field; P.lim a ∈ consts P.carrier :=
  letI := P.field
  by_cases (fun t : Tight U a => P.mem_consts.2 ⟨fun i => .mk _ (h i), Family.lies_of t.lies fun _ _ e => Const.ext e, rfl⟩)
    fun t => P.lim.junk t ▸ zero_mem _

variable (E) in
theorem exists_lim : ∃ (F : Type) (_ : VField F) (Λ : Lim U E F), VComplete F ∧ HasPure F ∧
    ∀ a, (∀ i, a i ∈ consts (E i)) → Λ a ∈ consts F := by
  let V := Ultrafilter.of (U.1 ×ˢ (atTop : Filter ℕ))
  have : GaussianFoundations.Unbounded V.1 := .of_tendsto (tendsto_snd.mono_left (Ultrafilter.of_le _))
  have P := Limit.Hull.ultraproduct V fun j => E j.1
  let _ := P.field
  obtain ⟨Λ, e⟩ := P.lim.exists_reindex (U := U) (tendsto_fst.mono_left (Ultrafilter.of_le _))
  exact ⟨_, _, Λ, P.lim.complete_of_onto P.onto, P.lim.hasPure, fun a h =>
    by_cases (fun t => e a t ▸ P.lim_mem_consts fun j => h j.1) fun t => Λ.junk t ▸ zero_mem _⟩

variable [GaussianFoundations.Unbounded (U : Filter ι)]

variable (E) in
theorem nonempty_ultraproduct : Nonempty (Ultraproduct U E) := ⟨Limit.Hull.ultraproduct U E⟩

variable (E) in
def Ultra : Type := (nonempty_ultraproduct U E).some.carrier

instance Ultra.field : VField (Ultra U E) := (nonempty_ultraproduct U E).some.field
instance Ultra.complete : VComplete (Ultra U E) := Lim.complete_of_onto (F := Ultra U E) _ (nonempty_ultraproduct U E).some.onto
instance Ultra.hasPure : HasPure (Ultra U E) := Lim.hasPure (F := Ultra U E) (nonempty_ultraproduct U E).some.lim

def ulim : Lim U E (Ultra U E) := (nonempty_ultraproduct U E).some.lim

variable (K) in
abbrev HyperfilterUltrapower : Type := Ultra (hyperfilter ℕ) fun _ => K

variable {U}

theorem Lim.exists_lift (Λ : Lim U E F) : ∃ φ : Ultra U E →ᵥ F, ∀ a, φ (ulim U a) = Λ a := by
  have o (x : Ultra U E) : ∃ a, Tight U a ∧ ulim U a = x := (nonempty_ultraproduct U E).some.onto x
  choose a t e using o
  have k {b x} (h : Tight U b) (p : ulim U b = x) : Λ (a x) = Λ b := (Λ.eq_iff (t x) h).2 (((ulim U).eq_iff (t x) h).1 (by rw [e, p]))
  have law x := (Λ.lawTo (t x)).rks_eq (y := x) (by simpa only [e] using (ulim U).lawTo (t x))
  refine ⟨⟨⟨.mk' ⟨⟨fun x => Λ (a x), (k .one (by simp)).trans Λ.map_one⟩, fun x y => ?_⟩ fun x y => ?_, fun g x => ?_,
    fun x => Limit.rank_eq (law x)⟩, fun x => Limit.v_eq (law x)⟩, fun b => by_cases (k · rfl) fun n => ?_⟩
  · exact (k ((t x).mul (t y)) (by simp [Lim.map_mul, t, e])).trans (Λ.map_mul (t x) (t y))
  · exact (k ((t x).add (t y)) (by simp [Lim.map_add, t, e])).trans (Λ.map_add (t x) (t y))
  · exact (k ((t x).smul g) (by simp [e])).trans (Λ.map_smul g _)
  · exact (k .zero (by simp [Lim.junk _ n])).trans (by simp [Λ.junk n])

def Lim.lift (Λ : Lim U E F) : Ultra U E →ᵥ F := Λ.exists_lift.choose
@[simp] theorem Lim.lift_ultralimit (Λ : Lim U E F) (a) : Λ.lift (ulim U a) = Λ a := Λ.exists_lift.choose_spec a

namespace Ultra

variable {x : Ultra U E}

theorem exists_eq (x : Ultra U E) : ∃ a, Tight U a ∧ ulim U a = x := (nonempty_ultraproduct U E).some.onto x

theorem mem_consts : x ∈ consts (Ultra U E) ↔ ∃ c : ∀ i, Const (E i), Lies univ c ∧ ulim U (fun i => (c i : E i)) = x :=
  (nonempty_ultraproduct U E).some.mem_consts

theorem ultralimit_mem_consts {a : ∀ i, E i} (h : ∀ i, a i ∈ consts (E i)) : ulim U a ∈ consts (Ultra U E) :=
  (nonempty_ultraproduct U E).some.lim_mem_consts h

theorem exists_apart (h : x ⫫ z) : ∃ a, Tight U a ∧ a ⫫ z ∧ ulim U a = x := by
  obtain ⟨a, t, rfl⟩ := x.exists_eq
  obtain ⟨T, c, l, k⟩ := h.exists_countable
  obtain ⟨g, e, o⟩ := l.exists_copy c t.lies
  exact ⟨_, t.smul g, .symm ⟨T, k, o⟩, by simpa⟩

theorem of_near {a b : ∀ i, E i} (t : Tight U a) (l : Lies univ b) (h : Tendsto (fun i => ‖a i - b i‖) U (𝓝 0)) :
    Tight U b ∧ ulim U b = ulim U a := by
  have k s : Tendsto (fun i => rks s (b i - a i)) U (𝓝 0) := squeeze_zero (by simp) (fun _ => (rks_le_rank ..).trans (norm_sub_rev ..).le) h
  have u : Tight U b := .of_near (fun _ p => ⟨a, 0, t, (k 0).eventually_le_const p⟩) l
  exact ⟨u, ((ulim U).eq_iff u t).2 k⟩

theorem exists_cut {a : ∀ i, E i} (t : Tight U a) {s : ι → ℝ} (h : Tendsto (fun i => rks (s i) (a i)) U (𝓝 0)) :
    ∃ b : ∀ i, E i, Tight U b ∧ (∀ i, s i ≤ v (b i)) ∧ ulim U b = ulim U a := by
  obtain ⟨b, l, k⟩ := Family.choice t.lies (fun i => exists_le_v_rank (s i) (a i))
    fun g i x e h => ⟨by simp [h], by simp [h], by rw [← h.2.2, ← rank_smul g (a i - x), smul_sub, e]⟩
  have e := of_near t l (h.congr fun i => (k i).2.2.symm)
  exact ⟨b, e.1, fun i => (k i).1, e.2⟩

theorem exists_le_v (h : s < v x) : ∃ a : ∀ i, E i, Tight U a ∧ (∀ i, s ≤ v (a i)) ∧ ulim U a = x := by
  obtain ⟨a, t, rfl⟩ := x.exists_eq
  exact exists_cut t (Limit.tendsto_rks_zero_iff.2 fun _ p => ((ulim U).lawTo t).lt ((rks_eq_zero h).trans_lt p))

theorem exists_fraction (x : 𝒪 (Ultra U E)) :
    ∃ a d : ∀ i, 𝒪 (E i), Lies univ a ∧ Lies univ d ∧ IsUnit ((ulim U).int d) ∧ x * (ulim U).int d = (ulim U).int a := by
  obtain ⟨a, t, e⟩ := exists_eq (x : Ultra U E)
  obtain ⟨ε, p, z, h⟩ := GaussianFoundations.exists_slow_pos (l := U.1) (p := fun ε i => rks (-ε) (a i) < ε) fun ε p =>
    ((ulim U).lawTo t).lt ((rks_eq_zero_of_le (r := 0) (by simp [e]) (by simpa)).trans_lt p)
  obtain ⟨b, u, k, f⟩ := exists_cut t (s := (-ε ·)) (squeeze_zero' (by simp) (h.mono fun _ => le_of_lt) z)
  obtain ⟨d, l, w⟩ := Family.choice_on countable_empty (fun i => exists_within (E i) (lt_two_mul_self (p i))) fun g _ _ _ w => w.smul g
  have n i := le_v_of_le (w i).le (p i).le
  have o : Tight U d := .of_v n l
  exact ⟨fun i => .mk (b i * d i) (le_v_mul_of_le (r := 0) (k i) (w i).le (by simp)), fun i => .mk (d i) (n i),
    Family.lies_of (u.mul o).lies fun _ _ e => 𝒪.ext e, Family.lies_of l fun _ _ e => 𝒪.ext e,
    𝒪.isUnit_iff_within.2 (((ulim U).lawTo o).within_of_forall fun δ q =>
      (z.eventually_le_const (half_pos q)).mono fun i _ => (w i).mono (by linarith [p i]) (by linarith)),
    𝒪.ext ((Lim.map_mul _ u o).trans (by rw [f, e]; rfl)).symm⟩

theorem exists_unit (h : IsUnit x) :
    ∃ a : ∀ i, E i, Tight U a ∧ Tight U (fun i => Ring.inverse (a i)) ∧ (∀ i, IsUnit (a i)) ∧ ulim U a = x := by
  obtain ⟨a, t, rfl⟩ := x.exists_eq
  obtain ⟨b, l, k⟩ := Family.choice t.lies (P := fun i b => IsUnit b ∧ ‖a i - b‖ = 1 - ‖a i‖)
    (fun i => by
      obtain ⟨_, ⟨u, rfl⟩, e⟩ := exists_unit_regular (a i)
      refine ⟨(u⁻¹).1, by simp, ?_⟩
      rw [norm_sub_rev, ← rank_mul_unit u.isUnit, sub_mul, u.inv_mul, rank_one_sub (by rw [← mul_assoc, e]), rank_mul_quasi e])
    fun g i x e h => ⟨by simp [h], by rw [← h.2, ← rank_smul g (a i - x), smul_sub, e]⟩
  obtain ⟨u, e⟩ := of_near t l <| tendsto_order.2 ⟨fun _ p => .of_forall fun _ => p.trans_le (norm_nonneg _), fun ε p =>
    (((ulim U).lawTo t).eventually_lt_rank (sub_lt_self _ p)).mono fun i _ => by linarith [(k i).2, isUnit_iff_rank.1 h]⟩
  exact ⟨b, u, ((ulim U).tight_of_isUnit (e ▸ h)).2, fun i => (k i).1, e⟩

theorem exists_idempotent (h : x * x = x) : ∃ a : ∀ i, E i, Tight U a ∧ (∀ i, a i * a i = a i) ∧ ulim U a = x := by
  obtain ⟨c, l, k⟩ := Family.choice_on countable_empty (fun i => GaussianFoundations.Laurent.exists_idempotent (Const (E i)) (norm_nonneg x) (rank_le_one x))
    fun g _ _ _ h => ⟨by rw [← smul_mul', h.1], by simp [h]⟩
  have t : Tight U _ := .ofConst c l
  have j i : (c i : E i) * c i = c i := congrArg Const.val (k i).1
  obtain ⟨y, u, e⟩ := exists_conjugate (f := ulim U fun i => (c i : E i)) h (by simp [← Lim.map_mul _ t t, j])
    (tendsto_nhds_unique (by simp [k]) (((ulim U).lawTo t).tendsto_rank_idem (.of_forall j)))
  obtain ⟨a, p, q, w, rfl⟩ := exists_unit u
  refine ⟨_, (p.mul t).mul q, fun i => ?_, ?_⟩
  · simp only [← mul_assoc, Ring.inverse_mul_cancel_right _ _ (w i)]; rw [mul_assoc (a i), j]
  · rw [Lim.map_mul _ (p.mul t) q, Lim.map_mul _ p t, ((ulim U).map_inverse p q (.of_forall w)).2, ← e, Ring.mul_inverse_cancel_right _ _ u]

theorem hom_ext {φ ψ : Ultra U E →ᵥ F} (h : ∀ a, Tight U a → φ (ulim U a) = ψ (ulim U a)) : φ = ψ :=
  ValuedFieldHom.ext fun x => let ⟨a, t, e⟩ := x.exists_eq; e ▸ h a t

variable (U)

def map (φ : ∀ i, E i →ᵥ E' i) : Ultra U E →ᵥ Ultra U E' := ((ulim U).restrict φ).lift

def diag : K →ᵥ Ultra U fun _ => K := (ulim U).emb fun _ => .id K

variable {U}

@[simp] theorem map_ultralimit (φ : ∀ i, E i →ᵥ E' i) (a) : map U φ (ulim U a) = ulim U fun i => φ i (a i) := Lim.lift_ultralimit ..
@[simp] theorem map_id : map U (fun i => .id (E i)) = .id _ := hom_ext (by simp)

@[simp] theorem map_map (ψ : ∀ i, E' i →ᵥ E'' i) (φ : ∀ i, E i →ᵥ E' i) : map U ψ (map U φ x) = map U (fun i => (ψ i).comp (φ i)) x := by
  obtain ⟨a, -, rfl⟩ := x.exists_eq; simp

theorem map_mem_consts {φ : ∀ i, E i →ᵥ E' i} (h : ∀ i, ∀ c ∈ consts (E i), φ i c ∈ consts (E' i)) (m : x ∈ consts _) :
    map U φ x ∈ consts _ := by
  obtain ⟨c, -, rfl⟩ := mem_consts.1 m
  rw [map_ultralimit]; exact ultralimit_mem_consts fun i => h i _ (c i).mem

theorem map_eq_self {φ : ∀ i, E i →ᵥ E i} (h : ∀ i, ∀ c ∈ consts (E i), φ i c = c) (m : x ∈ consts _) : map U φ x = x := by
  obtain ⟨c, -, rfl⟩ := mem_consts.1 m; simp [h]

@[simp] theorem ultralimit_const₃ (c : K) : ulim U (fun _ => c) = diag U c := rfl
@[simp] theorem map_diag (φ : K →ᵥ L) (c : K) : map U (fun _ => φ) (diag U c) = diag U (φ c) := map_ultralimit _ _

@[simp] theorem diag_mem_consts {c : K} : diag U c ∈ consts _ ↔ c ∈ consts K := by
  refine ⟨fun m => ?_, fun m => ultralimit_mem_consts fun _ => m⟩
  obtain ⟨d, l, e⟩ := mem_consts.1 m
  refine CField.isClosed_const.mem_of_tendsto (f := fun i => (d i : K)) (b := U) (tendsto_iff_norm_sub_tendsto_zero.2 <|
    (((ulim U).eq_iff (.ofConst d l) (.const c)).1 e 0).congr fun i => ?_) (.of_forall fun i => (d i).mem)
  rw [← (diag U).rks_map, ← (diag U).rank_map, map_sub]
  exact rks_const (sub_mem (ultralimit_mem_consts fun _ => (d i).mem) m) le_rfl

theorem ulim_eq_diag_iff_tendstoM {a : ι → K} {c : K} (h : Tight U a) : ulim U a = diag U c ↔ TendstoM a U c :=
  (ulim U).eq_iff h (.const c)

theorem exists_of_map_eq_diag [VComplete K] {φ : K →ᵥ L} {x : Ultra U fun _ => K} {c : L} (h : map U (fun _ => φ) x = diag U c) :
    ∃ b, diag U b = x ∧ φ b = c := by
  obtain ⟨a, t, rfl⟩ := x.exists_eq
  rw [map_ultralimit, ulim_eq_diag_iff_tendstoM (t.map _)] at h
  obtain ⟨b, k⟩ := exists_tendstoM (l := U.1) (f := a) (φ.tendstoM_map.1 (by simpa using (h.comp tendsto_fst).sub (h.comp tendsto_snd)))
  exact ⟨b, ((ulim_eq_diag_iff_tendstoM t).2 k).symm, (k.map φ).unique h⟩

variable (U K) in
theorem exists_ofConsts [Countable ι] : ∃ φ : UltraPower (Const K) U →ₒ Const (Ultra U fun _ => K),
    Bijective φ ∧ ∀ c, (φ (UltraPower.mk U c)).val = ulim U fun i => (c i : K) := by
  obtain ⟨f, k⟩ : ∃ f : (ι → Const K) →+* Const (Ultra U fun _ => K), ∀ c, (f c).val = ulim U fun i => (c i : K) :=
    ⟨⟨⟨⟨fun c => .mk _ (ultralimit_mem_consts fun i => (c i).mem), by ext; simp⟩, fun c d => by ext; simp [Lim.map_mul _ (.ofConst c) (.ofConst d)]⟩,
      by ext; simp, fun c d => by ext; simp [Lim.map_add _ (.ofConst c) (.ofConst d)]⟩, fun _ => rfl⟩
  have n (c : ι → Const K) : ‖f c‖ = ‖UltraPower.mk U c‖ := by
    have t := ((ulim U).lawTo (Tight.ofConst (E := fun _ => K) c)).tendsto_rank_consts (by simp)
    rw [← Const.rank_coe, k]
    exact tendsto_nhds_unique t (UltraPower.tendsto_rank U c)
  obtain ⟨φ, e⟩ := OpHom.exists_extension (i := UltraPower.mk U) (UltraPower.denseRange_mk U) (fun g x => (UltraPower.smul_mk U g x).symm) f
    (fun g c => by ext; simp [k]) n
  refine ⟨φ, ⟨φ.injective, fun x => ?_⟩, by simp [e, k]⟩
  obtain ⟨c, -, h⟩ := mem_consts.1 x.mem
  exact ⟨.mk U c, by ext; rwa [e, k]⟩

variable (U K) in
def ofConsts [Countable ι] : UltraPower (Const K) U →ₒ Const (Ultra U fun _ => K) := (exists_ofConsts U K).choose

theorem bijective_ofConsts [Countable ι] : Bijective (ofConsts U K) := (exists_ofConsts U K).choose_spec.1

@[simp] theorem coe_ofConsts [Countable ι] (c : ι → Const K) : (ofConsts U K (UltraPower.mk U c)).val = ulim U fun i => (c i : K) :=
  (exists_ofConsts U K).choose_spec.2 c

end Ultra

end QuaternionForms

import Gln.GaussianModel.QuaternionForms.Cover.SymmetryLifts
import Gln.GaussianModel.QuaternionForms.Galois.UltrapowerClosed
import Gln.GaussianModel.QuaternionForms.Specialisation.Subfield.Main

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology

variable {F L M N E : Type} [VField F] [VField L] [VField M] [VField N] [VField E] {t t' : ℝ}

def ValuedFieldHom.Spans (j : L →ᵥ N) : Prop := ∀ (x : N) (s : ℝ), ∃ a ∈ ConstSubfield.adjoin (range j), s ≤ v (x - a)

theorem ValuedFieldHom.Dense.spans {j : L →ᵥ N} (h : j.Dense) : j.Spans := fun x s => let ⟨a, l⟩ := h x s; ⟨_, ConstSubfield.subset_adjoin ⟨a, rfl⟩, l⟩

instance Covering.small_adjoin (j : L →ᵥ N) : (ConstSubfield.adjoin (range j)).Small := .of_hom j fun a => ConstSubfield.subset_adjoin ⟨a, rfl⟩

namespace ValuedFieldHom.Spans
variable {j : L →ᵥ N} (h : j.Spans)
include h

theorem dense : (ConstSubfield.adjoin (range j)).vIncl.Dense := fun x s => let ⟨_, m, l⟩ := h x s; (ConstSubfield.exists_incl _ m).imp fun _ e => by rwa [← e] at l

theorem ext {ψ χ : N →ₒ E} (p : Scales t ψ) (q : Scales t' χ) (c : ∀ a ∈ consts N, ψ a = χ a) (e : ∀ a, ψ (j a) = χ (j a)) : ψ = χ :=
  h.dense.ext p q fun a => ConstSubfield.mem_equalizer.1 (ConstSubfield.adjoin_le (K := .equalizer ψ χ c) |>.2 (range_subset_iff.2 (by simpa using e)) (ConstSubfield.incl_mem _ a))

theorem mem_range [VComplete M] {ψ : N →ₒ E} (p : Scales t ψ) (i : M →ᵥ E) (c : ∀ a ∈ consts N, ψ a ∈ range i) (e : ∀ a, ψ (j a) ∈ range i) (x : N) :
    ψ x ∈ range i := by
  obtain ⟨f, l⟩ := h.dense.exists_tendstoM x
  have m n : ψ ((ConstSubfield.adjoin (range j)).vIncl (f n)) ∈ range i := by
    refine ConstSubfield.adjoin_induction (P := (ψ · ∈ range i)) ?_ c ?_ ?_ ?_ (i.isometry.isClosedEmbedding.isClosed_range.preimage ψ.continuous) (ConstSubfield.incl_mem _ _)
    · rintro _ ⟨a, rfl⟩ g; simpa using e (g • a)
    · exact fun _ _ ⟨a, p⟩ ⟨b, q⟩ => ⟨a + b, by simp [p, q]⟩
    · exact fun _ _ ⟨a, p⟩ ⟨b, q⟩ => ⟨a * b, by simp [p, q]⟩
    rintro a u ⟨b, q⟩
    have w : IsUnit b := by rwa [isUnit_iff_rank, ← i.rank_map, q, ψ.rank_map, ← isUnit_iff_rank]
    exact ⟨Ring.inverse b, (u.map ψ).mul_left_cancel (by rw [← map_mul, ← q, ← map_mul]; simp [Ring.mul_inverse_cancel, u, w])⟩
  choose g k using m
  exact i.exists_of_tendstoM (l := atTop) (f := g) (by simpa only [k] using p.tendstoM_iff.2 l)

theorem dense_of_le [VComplete N] (i : M →ᵥ N) (c : ∀ a ∈ consts N, a ∈ range i) (e : ∀ a, j a ∈ range i) : i.Dense :=
  have l : range i ⊆ range (Completed.lift i) := range_subset_iff.2 fun a => ⟨_, Completed.lift_of i a⟩
  ValuedFieldHom.dense_of_rks fun x => Completed.mem_range_lift.1 (h.mem_range .id _ (fun a m => l (c a m)) (fun a => l (e a)) x)

theorem tendstoM {α : Type*} {l : Filter α} {ψ : α → N →ₒ E} {k : α → ℝ} (p : ∀ i, Scales (k i) (ψ i)) (o : 0 < t') (b : ∀ᶠ i in l, t' ≤ k i) {χ : N →ₒ E}
    (q : Scales t χ) (c : ∀ i, ∀ a ∈ consts N, ψ i a = χ a) (e : ∀ a, TendstoM (fun i => ψ i (j a)) l (χ (j a))) (x : N) : TendstoM (fun i => ψ i x) l (χ x) := by
  refine h.dense.tendstoM p o b q (fun a => ConstSubfield.adjoin_induction (P := fun x => TendstoM (fun i => ψ i x) l (χ x)) ?_ ?_ ?_ ?_ ?_ ?_ (ConstSubfield.incl_mem _ a)) x
  · rintro _ ⟨a, rfl⟩ g; simpa using e (g • a)
  · intro a m; simpa only [c _ a m] using tendstoM_const
  · intro _ _ p q; simpa using p.add q
  · intro _ _ p q; simpa using p.mul q
  · rintro _ ⟨a, rfl⟩ p
    have i (ψ : N →ₒ E) : ψ (Ring.inverse a) = Ring.inverse (ψ a) := (congrArg ψ (Ring.inverse_unit a)).trans (Ring.inverse_unit (a.map (ψ : N →* E))).symm
    simpa only [i] using p.inverse (a.isUnit.map χ) (.of_forall fun i => a.isUnit.map (ψ i))
  simp only [tendstoM_iff]
  refine Equicontinuous.isClosed_setOfPred_tendsto (F := fun i x => toMeas (ψ i x)) (Metric.equicontinuous_of_continuity_modulus id tendsto_id _ fun x y i => ?_) (by fun_prop)
  rw [dist_toMeas, ← map_sub]; simpa only [OpHom.rank_map, id, dist_eq_norm] using distInMeasureFromZero_le_rank (ψ i (x - y))

end ValuedFieldHom.Spans

variable (L) in
theorem Covering.exists_hat : ∃ (N : Type) (_ : VField N) (j : L →ᵥ N) (i : N →ᵥ HyperfilterUltrapower L), VComplete N ∧ j.Spans ∧ (∀ a, i (j a) = Ultra.diag _ a) ∧
    ∀ x, x ∈ consts (HyperfilterUltrapower L) ↔ ∃ a ∈ consts N, i a = x := by
  let K := ConstSubfield.adjoin (range (Ultra.diag (K := L) (hyperfilter ℕ)))
  obtain ⟨j, e⟩ := (Ultra.diag (K := L) (hyperfilter ℕ)).toOpHom.exists_comp_eq K.incl fun a => K.exists_incl (ConstSubfield.subset_adjoin ⟨a, rfl⟩)
  replace e a : K.incl (j a) = Ultra.diag _ a := DFunLike.congr_fun e a
  let j' := (Completed.of K.Field).comp ⟨j, fun a => by rw [← K.v_incl, e, ValuedFieldHom.v_map]⟩
  refine ⟨_, _, j', Completed.lift K.vIncl, inferInstance, fun x s => ?_, by simp [j', e], fun x => ?_⟩
  · obtain ⟨a, l⟩ := Completed.dense _ x s
    refine ⟨_, (ConstSubfield.mem_preimage (φ := (Completed.of _).toOpHom) (h := fun c m => ConstSubfield.const_mem _ (Completed.of_mem_consts.2 m))).1
      (ConstSubfield.adjoin_le.2 ?_ (ConstSubfield.adjoin_preimage_incl.ge (ConstSubfield.mem_top (a := a)))), l⟩
    rintro b ⟨a, q⟩
    exact ConstSubfield.mem_preimage.2 (ConstSubfield.subset_adjoin ⟨a, congrArg (Completed.of _) (K.incl.injective ((e a).trans q))⟩)
  simp only [Completed.mem_consts, exists_exists_and_eq_and, Completed.lift_of]
  exact ⟨fun m => let ⟨a, q⟩ := K.exists_incl (K.const_mem m); ⟨a, K.incl_mem_consts.1 (q ▸ m), q⟩, fun ⟨a, m, q⟩ => q ▸ K.incl_mem_consts.2 m⟩

variable (L) in
def Hat : Type := (Covering.exists_hat L).choose

namespace Hat

instance field : VField (Hat L) := (Covering.exists_hat L).choose_spec.choose

variable (L) in
def of : L →ᵥ Hat L := (Covering.exists_hat L).choose_spec.choose_spec.choose

variable (L) in
def incl : Hat L →ᵥ HyperfilterUltrapower L := (Covering.exists_hat L).choose_spec.choose_spec.choose_spec.choose

instance complete : VComplete (Hat L) := (Covering.exists_hat L).choose_spec.choose_spec.choose_spec.choose_spec.1

variable (L) in
theorem spans : (of L).Spans := (Covering.exists_hat L).choose_spec.choose_spec.choose_spec.choose_spec.2.1

@[simp] theorem incl_of : ∀ a, incl L (of L a) = Ultra.diag _ a := (Covering.exists_hat L).choose_spec.choose_spec.choose_spec.choose_spec.2.2.1
theorem consts_iff : ∀ x, x ∈ consts (HyperfilterUltrapower L) ↔ ∃ a ∈ consts (Hat L), incl L a = x := (Covering.exists_hat L).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2

@[simp] theorem incl_inj {a b : Hat L} : incl L a = incl L b ↔ a = b := (incl L).toOpHom.injective.eq_iff
@[simp] theorem incl_mem_consts {a} : incl L a ∈ consts _ ↔ a ∈ consts _ := by simp [consts_iff]
@[simp] theorem of_mem_consts {a} : of L a ∈ consts _ ↔ a ∈ consts _ := by rw [← incl_mem_consts]; simp

variable (L) in
theorem exists_ofConsts : ∃ φ : UltraPower (Const L) (hyperfilter ℕ) →ₒ Const (Hat L), ∀ c, incl L (φ c) = Ultra.ofConsts _ L c :=
  (((Const.incl _).comp (Ultra.ofConsts _ L)).exists_comp_eq ((incl L).toOpHom.comp (Const.incl _)) fun c =>
    let ⟨a, m, e⟩ := (consts_iff _).1 (Ultra.ofConsts _ L c).mem; ⟨.mk a m, e⟩).imp fun _ => DFunLike.congr_fun

variable (L) in
def ofConsts : UltraPower (Const L) (hyperfilter ℕ) →ₒ Const (Hat L) := (exists_ofConsts L).choose

variable (L) in
def seq : (ℕ → Const L) →+* Const (Hat L) := (ofConsts L).toRingHom.comp (UltraPower.mk _)

@[simp] theorem incl_seq (c : ℕ → Const L) : incl L (seq L c) = ulim _ fun n => (c n : L) := ((exists_ofConsts L).choose_spec _).trans (Ultra.coe_ofConsts c)

theorem seq_surjective : Surjective (seq L) := fun a =>
  (Ultra.mem_consts.1 (incl_mem_consts.2 a.mem)).imp fun c e => Const.ext (incl_inj.1 ((incl_seq c).trans e.2))

theorem ofConsts_surjective : Surjective (ofConsts L) := .of_comp (g := UltraPower.mk _) seq_surjective
@[simp] theorem seq_const (c : Const L) : (seq L fun _ => c : Hat L) = of L c := incl_inj.1 (by simp)

theorem forall_consts {P : Hat L → Prop} : (∀ a ∈ consts (Hat L), P a) ↔ ∀ c, P (seq L c) :=
  ⟨fun h _ => h _ (Const.mem _), fun h a m => seq_surjective.forall (p := fun c : Const _ => P c) |>.2 h (.mk a m)⟩

instance closed [AlgClosed (Const L)] : AlgClosed (Const (Hat L)) := .of_surjective ofConsts_surjective

theorem ext {ψ χ : Hat L →ₒ E} (p : Scales t ψ) (q : Scales t' χ) (c : ∀ a, ψ (seq L a) = χ (seq L a)) (e : ∀ a, ψ (of L a) = χ (of L a)) : ψ = χ :=
  (spans L).ext p q (forall_consts.2 c) e

theorem exists_extend {x : L →ₒ E} (p : Scales t x) :
    ∃ y : Hat L →ₒ HyperfilterUltrapower E, Scales t y ∧ ∀ a f, incl L a = ulim _ f → y a = ulim _ fun n => x (f n) :=
  let ⟨ψ, q, e⟩ := Ultra.exists_scales (U := hyperfilter ℕ) fun _ => p
  ⟨ψ.comp (incl L).toOpHom, by simpa using q.comp (incl L).scales, by simp +contextual [e]⟩

def extend {x : L →ₒ E} (p : Scales t x) : Hat L →ₒ HyperfilterUltrapower E := (exists_extend p).choose

section
variable {x : L →ₒ E} (p : Scales t x)

theorem scales_extend : Scales t (extend p) := (exists_extend p).choose_spec.1
theorem extend_eq {a f} : incl L a = ulim _ f → extend p a = ulim _ fun n => x (f n) := (exists_extend p).choose_spec.2 a f
@[simp] theorem extend_of (a) : extend p (of L a) = Ultra.diag _ (x a) := by simpa using extend_eq p (a := of L a) (f := fun _ => a)
@[simp] theorem extend_seq (c) : extend p (seq L c) = ulim _ fun n => x (c n) := extend_eq p (incl_seq c)

theorem exists_map (c : ∀ a ∈ consts L, x a ∈ consts E) : ∃ y : Hat L →ₒ Hat E, Scales t y ∧ ∀ a, incl E (y a) = extend p a := by
  obtain ⟨y, e⟩ := (extend p).exists_comp_eq (incl E).toOpHom <| (spans L).mem_range (scales_extend p) (incl E)
    (forall_consts.2 fun a => ((consts_iff _).1 (by simpa using Ultra.ultralimit_mem_consts fun n => c _ (a n).mem)).imp fun _ => And.right) fun a => ⟨of E (x a), by simp⟩
  exact ⟨y, by simpa using (incl E).scales.of_comp (e ▸ scales_extend p), DFunLike.congr_fun e⟩

end

variable (φ : L →ᵥ M) (c : ∀ a ∈ consts L, φ a ∈ consts M)

def map : Hat L →ᵥ Hat M := (exists_map φ.scales c).choose_spec.1.toVHom

@[simp] theorem incl_map (a) : incl M (map φ c a) = Ultra.map _ (fun _ => φ) (incl L a) := by
  obtain ⟨f, -, e⟩ := Ultra.exists_eq (incl L a)
  rw [← e, Ultra.map_ultralimit]; exact ((exists_map φ.scales c).choose_spec.2 a).trans (extend_eq _ e.symm)

@[simp] theorem map_of (a) : map φ c (of L a) = of M (φ a) := incl_inj.1 (by simp)
@[simp] theorem map_seq (a) : map φ c (seq L a) = seq M fun n => .mk (φ (a n)) (c _ (a n).mem) := incl_inj.1 (by simp)
theorem map_mem_consts : ∀ a ∈ consts (Hat L), map φ c a ∈ consts (Hat M) := forall_consts.2 (by simp)
@[simp] theorem map_id {c} (a : Hat L) : map (.id L) c a = a := incl_inj.1 (by simp)
@[simp] theorem map_map (ψ : M →ᵥ N) (d) (a) : map ψ d (map φ c a) = map (ψ.comp φ) (fun a m => d _ (c a m)) a :=
  incl_inj.1 (.trans (by simp) (incl_map ..).symm)

theorem mem_consts_of_le (h : ∀ a ∈ consts M, ∃ b ∈ consts L, φ b = a) : ∀ a ∈ consts (Hat M), ∃ b ∈ consts (Hat L), map φ c b = a := forall_consts.2 fun a => by
  choose b m e using fun n => h _ (a n).mem
  exact ⟨seq L fun n => .mk _ (m n), Const.mem _, incl_inj.1 (by simp [e])⟩

end Hat

namespace Scaling
variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] (S : Scaling L D)

theorem exists_hat : ∃ S' : Scaling (Hat L) D, ∀ σ a, S' σ (Hat.of L a) = Hat.of L (S σ a) := by
  choose f p e using fun σ => Hat.exists_map (x := S σ) ⟨expPosition_pos σ, S.v_apply σ⟩ fun a m => by rwa [S.const σ m]
  have o σ a : f σ (Hat.of L a) = Hat.of L (S σ a) := Hat.incl_inj.1 (by simp [e])
  have c σ a : f σ (Hat.seq L a) = Hat.seq L a := Hat.incl_inj.1 (by simp [e])
  refine ⟨⟨f, DFunLike.congr_fun (Hat.ext (p 1) .id (c 1) (by simp [o, S.one_apply])),
    fun σ τ => DFunLike.congr_fun (Hat.ext (p _) ((p τ).comp (p σ)) (by simp [c]) (by simp [o, S.mul_apply])),
    fun σ a => (Hat.forall_consts (P := fun a => f σ a = a)).2 (c σ) a, fun σ => (p σ).v_map, fun a σ => ?_,
    fun σ h => S.faithful σ fun a => (Hat.of L).toOpHom.injective ((o ..).symm.trans (h _))⟩, o⟩
  exact (Hat.spans L).tendstoM p (half_pos (expPosition_pos σ)) ((continuous_expMap₂.tendsto σ).eventually_const_le (half_lt_self (expPosition_pos σ))) (p σ)
    (fun _ => Hat.forall_consts.2 (by simp [c])) (fun a => by simpa only [o] using (S.continuous a σ).map (Hat.of L)) a

def hat : Scaling (Hat L) D := S.exists_hat.choose

@[simp] theorem hat_of : ∀ σ a, S.hat σ (Hat.of L a) = Hat.of L (S σ a) := S.exists_hat.choose_spec

theorem extend_hat {x : L →ₒ E} (p : Scales t x) (σ : D) (q : Scales t' (x.comp (S σ))) (a) : Hat.extend p (S.hat σ a) = Hat.extend q a :=
  DFunLike.congr_fun (Hat.ext ((Hat.scales_extend p).comp ⟨expPosition_pos σ, S.hat.v_apply σ⟩) (Hat.scales_extend q) (by simp) (by simp)) a

end QuaternionForms.Scaling

import Gln.GaussianModel.Foundations.Laurent.Residue.Unramified
import Gln.GaussianModel.Foundations.CompactLieGroups.SubgroupChains

noncomputable section
namespace GaussianFoundations.Laurent
open Set Function MeasureTheory Label Ser GaussianFoundations.Lie

variable {F F' : Type} [OpField F] [OpField F'] {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [CGroup G]
  {Y : Cover (Ser F) G} {φ : F →ₒ F'} {Γ H : Subgroup G} {ε : ℝ}

theorem Label.IsAct.exists_layer {T : Type*} [MeasurableSpace T] [TopologicalSpace T] [PolishSpace T] [BorelSpace T] [MulAction G T]
    [ContinuousSMul G T] {c : Label F G} {s s' : Label F T} (h : c.IsAct s s') (g : T) {B} (b : MeasurableSet B) (p : 0 < ε) :
    ∃ L N U, ‖c L‖ < ε ∧ IsOpen N ∧ g ∈ N ∧ (s N * c ((· • g) ⁻¹' B) - s' U * s N) * (1 - c L) = 0 := by
  have m : MeasurableSet ((· • g) ⁻¹' B : Set G) := b.preimage (by fun_prop)
  have z := (ENNReal.ofReal_pos.2 (half_pos p)).ne'
  obtain ⟨K, k, o, l⟩ := m.exists_isCompact_sdiff_lt (measure_ne_top c.law _) z
  obtain ⟨K', k', o', l'⟩ := m.compl.exists_isCompact_sdiff_lt (measure_ne_top c.law _) z
  have co : Continuous (· • g : G → T) := by fun_prop
  obtain ⟨U, U', u, u', e, e', d⟩ := SeparatedNhds.of_isCompact_isCompact (o.image co) (o'.image co)
    (disjoint_compl_right.mono (image_subset_iff.2 k) ((image_subset_iff (t := Bᶜ)).2 k'))
  have tube {K : Set G} {U} (o : IsCompact K) (u : IsOpen U) (e : (· • g) '' K ⊆ U) : ∀ᶠ y in nhds g, ∀ x ∈ K, x • y ∈ U :=
    o.eventually_forall_of_forall_eventually fun x m => (u.preimage (continuous_snd.smul continuous_fst)).mem_nhds (e ⟨x, m, rfl⟩)
  obtain ⟨N, t, n, i⟩ := eventually_nhds_iff.1 ((tube o u e).and (tube o' u' e'))
  have j := (o.union o').measurableSet
  refine ⟨(K ∪ K')ᶜ, N, U, ?_, n, i, ?_⟩
  · rw [c.rank j.compl]
    refine ENNReal.toReal_lt_of_lt_ofReal (((measure_mono ?_).trans (measure_union_le ..)).trans_lt ((ENNReal.add_lt_add l l').trans_eq ?_))
    exacts [by grind, by rw [← ENNReal.ofReal_add (half_pos p).le (half_pos p).le, add_halves]]
  · obtain ⟨P, rfl, rfl, rfl⟩ := h.exists_joint
    have n := n.measurableSet
    have u := u.measurableSet
    have a := u.preimage (f := fun p : G × T => p.1 • p.2) (by fun_prop)
    rw [Label.compl _ j, sub_sub_cancel, sub_mul, sub_eq_zero, map_apply _ n, map_apply _ m, map_apply _ u, map_apply _ j,
      P.mul (measurable_snd n) (measurable_fst m), P.mul a (measurable_snd n), P.mul ((measurable_snd n).inter (measurable_fst m)) (measurable_fst j),
      P.mul (a.inter (measurable_snd n)) (measurable_fst j)]
    congr 1; ext ⟨x, y⟩; have := @k x; have := @k' x; have := d.notMem_of_mem_left (a := x • y); simp at *; grind

theorem Ser.Val.exists_kernel {E : Ser (Ser F)} (h : E ∈ Val 0) (n : ℕ) : ∃ e ∈ Val 0, ‖1 - e‖ ≤ n * ‖E‖ ∧ E * C e ∈ Val n := by
  induction n with
  | zero => exact ⟨1, by simpa⟩
  | succ n q =>
    obtain ⟨e, v, l, k⟩ := q
    have k : E * C e ∈ Val (n : ℤ) := by simpa
    obtain ⟨y, r, -, -, w⟩ := exists_quasi_inverse (coeff n (E * C e))
    refine ⟨e * (1 - y * coeff n (E * C e)), by val, ?_, ?_⟩
    · have := (rk_succ k).ge.trans ((rk_le_rank ..).trans (rank_mul_le_left ..))
      rw [mul_one_sub, ← sub_add, ← mul_assoc]
      grw [norm_add_le, rank_mul_le_right (e * y), l, this]; simp [add_mul]
    · rw [map_mul, ← mul_assoc]
      simpa only [Int.cast_natCast, Nat.cast_succ] using mem_val_succ.2 ⟨Val.mul_right k (Val.C (x := 1 - y * coeff n (E * C e))),
        by rw [coeff_mul_C (Val.series k), mul_one_sub, ← mul_assoc, r, sub_self]⟩

namespace Cover
variable [Gauss]

theorem IsSection.transport_point [IsClosed (H : Set G)] {s : Frame →[Sym] Label (Ser F') (G ⧸ H)} (h : (Y.image (Ser.map φ)).IsSection s)
    (c : Y.Connected) {D : ℕ} (p : Y.Poles D) {a b : Frame} (ab : a ⫫ b) (g : G ⧸ H) {B} (m : MeasurableSet B) :
    (C.scalar (t F) + t (Ser F)) ^ D • Y.between shift C a b ((· • g) ⁻¹' B) ∈ Val₂ (-(4 * D)) 0 := by
  have v := Link.poles_zero_iff.1 (Y.poles_between deforms_shift deforms_C) a b
  have q := h.poles (p.map φ)
  have sh {F : Type} [OpField F] (X : Ser F) := deforms_shift.val X
  set x := algebraMap _ (Ser F) (t F ^ D)
  rw [← shift_t, ← map_pow, Algebra.smul_def, OpHom.algebraMap_scalar]
  set X := shift x * Y.between shift C a b ((· • g) ⁻¹' B)
  have i : X ∈ Val 0 := Val.mul_left (sh x) (v _)
  refine ⟨i, fun n => Val.of_approx fun ε pos => ?_⟩
  obtain ⟨L, N, U, l, o, z, w⟩ := (h.between deforms_shift deforms_C ab).exists_layer g m (ε := ε / (n.toNat + 1 : ℕ)) (by positivity)
  simp only [← map_between_shift, Link.image_apply, Label.image_apply, OpHom.rank_map] at l w
  obtain ⟨e, j, r, k⟩ := Val.exists_kernel (v L) (n.toNat + 1)
  refine ⟨coeff n X * e, (Gauss.out p).coset φ b c h o ⟨g, z⟩ ?_, ?_⟩
  · set X' := shift (Ser.map φ x * s a U)
    have i' : X' ∈ Val₂ 0 0 := Val₂.shift (Val.mul_le (Val.map Val.scalar) (q a U) (by simp))
    have := i'.1
    set W := C (s b N) * Ser.map (Ser.map φ) X - X' * C (s b N)
    have small : W * C (Ser.map φ e) ∈ Val (n.toNat + 1 : ℕ) := by
      have cm : Ser.map (Ser.map φ) (shift x) = shift (Ser.map φ x) := DFunLike.congr_fun (shift_comp_map φ).symm x
      have : W * (1 - Ser.map (Ser.map φ) (Y.between shift C a b L)) = 0 := by
        rw [← mul_zero (shift (Ser.map φ x)), ← w]
        simp only [W, X, X', map_mul, cm]
        simp only [x, ← OpHom.algebraMap_scalar, ← Algebra.smul_def, mul_smul_comm, smul_mul_assoc, ← smul_sub]
      rw [mul_one_sub, sub_eq_zero] at this
      rw [this, mul_assoc, ← map_C, ← map_mul]
      exact Val.mul_left (by unfold W; val) (Val.map k)
    have := Val.coeff_eq_zero small (n := n) (by norm_cast; omega)
    simp (disch := is_series) only [W, coeff_mul_C, map_sub, coeff_C_mul, coeff_map] at this
    rw [sub_mul, sub_eq_zero] at this
    rw [map_mul, ← mul_assoc, this]
    exact Val.mul_le (Val.mul (i'.2 n) (q b N)) (Val.map j)
  · rw [← mul_one_sub]
    exact ((rank_mul_le_right ..).trans r).trans_lt ((lt_div_iff₀' (by positivity)).1 l)

namespace Meromorphic
variable [IsLie G] (m : Y.Meromorphic)
include m

theorem exists_unramified (c : Y.Connected) (h : (Y.image (Ser.map φ)).Reduces H) :
    ∃ (N : Subgroup G) (_ : N.Normal) (_ : IsClosed (N : Set G)), N ≤ H ∧ (Y.push (quotHom N)).Unramified := by
  obtain ⟨cl, s, h⟩ := h
  have := H.normalCore_isClosed cl
  refine ⟨H.normalCore, inferInstance, this, H.normalCore_le, ReachesOrigin.unramified ?_ (m.push _)⟩
  obtain ⟨a, b, ab⟩ := Frame.exists_two
  obtain ⟨D, p⟩ := m.exists_nat
  obtain ⟨S, k⟩ := exists_finset_inf (fun g : G ⧸ H => MulAction.stabilizer G g) fun g => isClosed_eq (by fun_prop) (continuous_const (y := g))
  obtain ⟨r, mr, e⟩ := exists_representatives H.normalCore
  let V (a : ℝ) : AddSubgroup (Ser (Ser F)) := if 0 ≤ a then ofShift.dom ⌊a⌋₊ else ⊥
  have := in_of_separating (u := (Y.between shift C).push (quotHom H.normalCore) a b) V ?_ (by simpa [V] using ofShift.one_mem 0) ?_
    (f := fun (g : S) y => r y • g.1) (by fun_prop) (fun x y q => ?_) (a := fun _ => (4 * D : ℕ)) fun g => in_of_measurable fun B mB => ?_
  · rw [ReachesOrigin, between_push deforms_shift deforms_C]
    exact Link.bounded_of ab ⟨_, by rwa [show V _ = _ from ite_eq_left (by positivity)] at this⟩
  · intro a; unfold V; split_ifs; exacts [ofShift.closed _, by simp]
  · intro a b x y; unfold V
    by_cases p : 0 ≤ a; swap; · simp +contextual [p]
    by_cases q : 0 ≤ b; swap; · simp +contextual [q]
    rw [ite_eq_left p, ite_eq_left q, ite_eq_left (add_nonneg p q)]
    exact fun h k => ofShift.mono (ofShift.mul_mem h k) (Nat.le_floor (by push_cast; grw [Nat.floor_le p, Nat.floor_le q]))
  · rw [← e x, ← e y, QuotientGroup.eq]
    refine H.normalCore_eq_ker.ge (Equiv.ext (k _ fun g i => ?_))
    simp [mul_smul, ← show r x • g = r y • g from q ⟨g, i⟩]
  · have (x : G) : r x • g.1 = x • g.1 := by
      have : ((r x)⁻¹ * x) • g.1 = g := Equiv.congr_fun (H.normalCore_eq_ker.le (QuotientGroup.eq.1 (e x))) g
      rwa [mul_smul, inv_smul_eq_iff, eq_comm] at this
    simp only [V, Nat.cast_nonneg, ite_true, Nat.floor_natCast, Link.push_apply, Label.map_map, quotHom_apply, this, map_apply _ mB]
    rw [SetLike.mem_coe, mem_dom_ofShift, show 4 * D = 3 * D + D by ring, pow_add, mul_smul, Algebra.smul_def, map_pow]
    nth_rw 1 [← shift_t]
    exact Val₂.mono (Val₂.mul (Val₂.pow (Val₂.shift (Z := algebraMap _ _ (t F)) (by val))) (h.transport_point c p ab g.1 mB)) (by push_cast; linarith)

theorem exists_normal (g : Y.HasGroup Γ) (φ : F →ₒ F') : ∃ H ≤ Γ, (Y.image (Ser.map φ)).HasGroup H ∧ ∃ N ≤ H, (∀ g ∈ Γ, ∀ x ∈ N, g * x * g⁻¹ ∈ N) ∧
    ∃ (E : Type) (_ : OpField E) (k : F →ₒ E), k.IsGalois ∧ (Y.image (Ser.map k)).Reduces N := by
  have := g.isClosed
  obtain ⟨Z, m, c, i⟩ := m.exists_reduction g
  obtain ⟨H, h⟩ := (Z.image (Ser.map φ)).exists_group
  obtain ⟨N, n, _, l, u⟩ := m.exists_unramified c h.reduces
  obtain ⟨E, _, k, o, j⟩ := u.exists_galois (m.push _)
  rw [image_push, quotient_iso_one] at j
  refine ⟨_, Subgroup.map_subtype_le H, (h.push (subHom Γ)).of_iso (by simpa using i.image _), _, Subgroup.map_mono l, ?_, E, _, k, o,
    (j.push (subHom Γ)).of_iso (by simpa using i.image _)⟩
  rintro g a _ ⟨x, b, rfl⟩
  exact ⟨_, n.conj_mem x b ⟨g, a⟩, rfl⟩

theorem reduces_map_iff [AlgClosed F] : (Y.image (Ser.map φ)).Reduces H ↔ Y.Reduces H := by
  refine ⟨fun h => ?_, (·.image _)⟩
  obtain ⟨Γ, g⟩ := Y.exists_group
  obtain ⟨K, -, g, N, l, -, E, _, k, o, r⟩ := m.exists_normal g φ
  obtain ⟨τ, e⟩ := o.exists_lift (.id F)
  exact Reduces.of_conjLE (by simpa [e] using r.image (Ser.map τ)) ((ConjLE.of_le l).trans (g.conjLE h)) h.isClosed

theorem hasGroup_map_iff [AlgClosed F] : (Y.image (Ser.map φ)).HasGroup H ↔ Y.HasGroup H := hasGroup_image_iff fun _ => m.reduces_map_iff.1
theorem connected_map_iff [AlgClosed F] : (Y.image (Ser.map φ)).Connected ↔ Y.Connected := m.hasGroup_map_iff

end Meromorphic
end Cover
end GaussianFoundations.Laurent

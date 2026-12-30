import Gln.GaussianModel.SteinbergForms.TrueCovers.Defs
import Gln.GaussianModel.LanglandsGroup.PrimeLabels.Uniqueness
import Gln.GaussianModel.Foundations.SlidingFunctions.Packets.Torus
import Gln.GaussianModel.RankTwo.Automorphic.Covers.CharacterExtension

noncomputable section
namespace SteinbergForms.Actual.Patch
open GaussianFoundations GaussianFoundations.Integers LanglandsGroupTheory Filter Topology MeasureTheory ComplexConjugate
open Automorphic (U trace_conj)

variable {G : Type} [Group G] {n : ℕ}

theorem exists_intertwiner [NeZero n] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] (ρ σ : G →ₜ* U n) (h : ∀ g, (σ g).1.trace = (ρ g).1.trace) :
    ∃ A ≠ 0, ∀ g, (σ g).1 * A * star (ρ g).1 = A := by
  borelize G
  have c (ρ : G →ₜ* U n) (i j) : Continuous fun g => (ρ g).1 i j := ρ.continuous.subtype_val.matrix_elem i j
  have int (a i b j) : Integrable (fun g => (σ g).1 a i * conj ((ρ g).1 b j)) .haar :=
    ((c σ a i).mul (c ρ b j).star).integrable_of_hasCompactSupport (.of_compactSpace _)
  let A (i j) : Matrix (Fin n) (Fin n) ℂ := .of fun a b => ∫ g, (σ g).1 a i * conj ((ρ g).1 b j) ∂.haar
  have sum {f : Fin n → Fin n → G → ℂ} (h : ∀ j i, Integrable (f j i) .haar) : ∫ g, ∑ j, ∑ i, f j i g ∂.haar = ∑ j, ∑ i, ∫ g, f j i g ∂.haar :=
    (integral_finsetSum _ fun j _ => integrable_finsetSum _ fun i _ => h j i).trans (Finset.sum_congr rfl fun j _ => integral_finsetSum _ fun i _ => h j i)
  obtain ⟨i, j, ne⟩ : ∃ i j, A i j ≠ 0 := by
    by_contra! z
    have e := (sum fun j i => int i i j j).trans (Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun i _ => congr($(z i j) i j))
    have k (g) : ∑ j, ∑ i, (σ g).1 i i * conj ((ρ g).1 j j) = Complex.normSq (ρ g).1.trace := by
      rw [← Complex.mul_conj]; nth_rw 1 [← h]; simp [Matrix.trace, Finset.mul_sum, Finset.sum_mul]
    simp only [k, integral_complex_ofReal, Complex.ofReal_eq_zero] at e
    exact ((Complex.continuous_normSq.comp ρ.continuous.subtype_val.matrix_trace).integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 1) (μ := .haar)
      (.of_compactSpace _) (fun _ => Complex.normSq_nonneg _) (by simp [NeZero.ne n])).ne' e
  refine ⟨_, ne, fun g => Matrix.ext fun a b => .trans ?_ (integral_mul_left_eq_self (fun g => (σ g).1 a i * conj ((ρ g).1 b j)) g)⟩
  refine .trans ?_ ((sum fun y x => ((int x i y j).const_mul ((σ g).1 a x)).mul_const (conj ((ρ g).1 b y))).symm.trans (congrArg _ (funext fun k => ?_)))
  · simp only [integral_mul_const, integral_const_mul, Matrix.mul_apply, Finset.sum_mul]; rfl
  · simp only [map_mul, Submonoid.coe_mul, Matrix.mul_apply, map_sum]
    rw [Finset.sum_mul_sum, Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem isClosed_traces : IsClosed {x : U n × U n | x.2.1.trace = x.1.1.trace} :=
  isClosed_eq continuous_snd.subtype_val.matrix_trace continuous_fst.subtype_val.matrix_trace

open scoped ComplexOrder in
theorem exists_conj [NeZero n] (ρ σ : G →* U n) (h : ∀ g, (σ g).1.trace = (ρ g).1.trace) (irr : ∀ M, (∀ g, Commute M (ρ g).1) → ∃ c : ℂ, M = c • 1) :
    ∃ u, ∀ g, σ g = u * ρ g * u⁻¹ := by
  let K := (ρ.prod σ).range.topologicalClosure
  have : CompactSpace K := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
  let ι : K →ₜ* U n × U n := ⟨K.subtype, continuous_subtype_val⟩
  obtain ⟨A, ne, e⟩ := exists_intertwiner (.comp (.fst ..) ι) (.comp (.snd ..) ι) fun g => closure_minimal (Set.range_subset_iff.2 h) isClosed_traces g.2
  replace e (g) : (σ g).1 * A = A * (ρ g).1 := by
    simpa [mul_assoc] using congr($(show (σ g).1 * A * star (ρ g).1 = A from e ⟨_, subset_closure ⟨g, rfl⟩⟩) * (ρ g).1)
  obtain ⟨c, k⟩ := irr (star A * A) fun g => by
    have : star A * (σ g).1 = (ρ g).1 * star A := by simpa using congrArg star (e g⁻¹)
    rw [commute_iff_eq, mul_assoc, ← e, ← mul_assoc, this, mul_assoc]
  obtain ⟨r, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 (show 0 ≤ c by
    simpa [← Matrix.star_eq_conjTranspose, k] using (Matrix.posSemidef_conjTranspose_mul_self A).diag_nonneg (i := 0))
  have z : r ≠ 0 := by rintro rfl; exact ne (Matrix.conjTranspose_mul_self_eq_zero.1 (k.trans (by simp)))
  refine ⟨⟨r⁻¹ • A, Matrix.mem_unitaryGroup_iff'.2 ?_⟩, fun g => eq_mul_inv_of_mul_eq (Subtype.ext (by simp [e]))⟩
  simp [k, smul_smul, z]

variable {L : Lin} [World L] {Θ : Integers.Theta L} {Z : GaussianFoundations.Flow} {N : Cover Θ Z} {a : Nat.Primes → ℂ} {S T V : Subgroup Z} {ρ σ : Z → U n}

theorem exists_pow_mem (o : IsOpen (S : Set Z)) : ∃ k : ℕ, 0 < k ∧ ∀ z, z ^ k ∈ S :=
  have := RayClassTheory.finiteIndex o
  ⟨_, Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero, fun z => S.normalCore_le (S.normalCore.pow_index_mem z)⟩

variable (N a S ρ) in
structure IsPiece : Prop where
  isOpen : IsOpen (S : Set Z)
  mul {x y} : x ∈ S → y ∈ S → ρ (x * y) = ρ x * ρ y
  continuous : ContinuousOn ρ S
  strong : IsStrong ρ
  trace : ∀ᶠ p : Nat.Primes in cofinite, ∀ θ ∈ S, IsFrobenius N p θ → (ρ θ).1.trace = a p

namespace IsPiece
variable (h : IsPiece N a S ρ)
include h

def hom : S →ₜ* U n := ⟨.mk' (ρ ·) fun x y => h.mul x.2 y.2, h.continuous.comp_continuous continuous_subtype_val Subtype.prop⟩

theorem mono (o : IsOpen (T : Set Z)) (le : T ≤ S) : IsPiece N a T ρ :=
  ⟨o, fun x y => h.mul (le x) (le y), h.continuous.mono le, h.strong, h.trace.mono fun _ e θ m => e θ (le m)⟩

theorem congr (e : ∀ z ∈ S, σ z = ρ z) : IsPiece N a S σ :=
  have ⟨j, pos, mem⟩ := exists_pow_mem h.isOpen
  ⟨h.isOpen, fun x y => by rw [e _ x, e _ y, e _ (mul_mem x y), h.mul x y], h.continuous.congr e,
    fun k p M c => h.strong (k * j) (mul_pos p pos) M fun g => by rw [pow_mul, ← e _ (mem _), pow_right_comm]; exact c _, h.trace.mono fun _ t θ m => e θ m ▸ t θ m⟩

theorem outer (u : U n) : IsPiece N a S (u * ρ · * u⁻¹) := by
  refine ⟨h.isOpen, fun x y => by simp [h.mul x y], (continuousOn_const.mul h.continuous).mul continuousOn_const, fun k p M c => ?_,
    h.trace.mono fun _ t θ m f => .trans (by simpa only [inv_inv] using trace_conj u⁻¹ (ρ θ)) (t θ m f)⟩
  let φ := Unitary.conjStarAlgAut ℂ _ u
  obtain ⟨M, rfl⟩ := EquivLike.surjective φ M
  obtain ⟨x, rfl⟩ := h.strong k p M fun g => Commute.of_map (EquivLike.injective φ) (c g)
  exact ⟨x, by rw [map_smul, map_one]⟩

theorem inner [k : S.Normal] (g : Z) : IsPiece N a S fun z => ρ (g * z * g⁻¹) :=
  ⟨h.isOpen, fun x y => by rw [← h.mul (k.conj_mem _ x g) (k.conj_mem _ y g), conj_mul], h.continuous.comp (by fun_prop) fun _ m => k.conj_mem _ m g,
    fun k p M c => h.strong k p M fun z => by simpa only [← conj_pow, show g * (g⁻¹ * z * g) * g⁻¹ = z by group] using c (g⁻¹ * z * g),
    h.trace.mono fun _ t _ m f => t _ (k.conj_mem _ m g) (f.conj g)⟩

variable [Integers.Large L]

theorem trace_eq (k : IsPiece N a S σ) (z : S) : (σ z).1.trace = (ρ z).1.trace := by_contra fun ne => by
  let π := h.hom.prod k.hom
  obtain ⟨A, a, B, b, mul⟩ := mem_nhds_prod_iff.1 (continuous_mul.tendsto' (π z, 1) _ (mul_one _) (isClosed_traces.isOpen_compl.mem_nhds ne))
  have dense := dense_in_subgroup (N := N) (Q := (π · ∈ {x : U n × U n | x.2.1.trace = x.1.1.trace})) h.isOpen
    ((h.trace.and k.trace).mono fun _ e u f => (e.2 u u.2 f).trans (e.1 u u.2 f).symm) (π.continuous.tendsto z a)
  obtain ⟨j, near, y, m, e⟩ := (((mapClusterPt_one_atTop_pow (π ⟨_, RayClassTheory.real_mem h.isOpen 1⟩)).frequently b).and_eventually dense).exists
  rw [map_mul, map_pow] at e
  exact mul (Set.mk_mem_prod m near) e

variable [NeZero n]

theorem exists_conj (k : IsPiece N a T σ) : ∃ u, ∀ z ∈ S ⊓ T, σ z = u * ρ z * u⁻¹ :=
  have o : IsOpen (↑(S ⊓ T) : Set Z) := h.isOpen.inter k.isOpen
  have ⟨j, pos, mem⟩ := exists_pow_mem o
  have h := h.mono o inf_le_left
  have k := k.mono o inf_le_right
  (Patch.exists_conj h.hom.1 k.hom.1 (h.trace_eq k) fun M c => h.strong j pos M fun z => c ⟨_, mem z⟩).imp fun _ e z m => e ⟨z, m⟩

theorem unique (k : IsPiece N a T σ) (o : IsOpen (V : Set Z)) (e : ∀ z ∈ V, σ z = ρ z) : ∀ z ∈ S ⊓ T, σ z = ρ z := fun z m => by
  obtain ⟨u, same⟩ := h.exists_conj k
  obtain ⟨j, pos, mem⟩ := exists_pow_mem (S := S ⊓ T ⊓ V) ((h.isOpen.inter k.isOpen).inter o)
  obtain ⟨c, k⟩ := h.strong j pos u fun z => congrArg Subtype.val (mul_inv_eq_iff_eq_mul.1 ((same _ (mem z).1).symm.trans (e _ (mem z).2)))
  exact (same z m).trans (mul_inv_eq_iff_eq_mul.2 (Subtype.ext (by simp [k])))

theorem patch [normal : S.Normal] (k : IsPiece N a T σ) (top : ∀ z, ∃ s ∈ S, s⁻¹ * z ∈ T) : ∃ τ : Z →ₜ* U n, IsPiece N a S τ ∧ IsPiece N a T τ := by
  obtain ⟨ρ, h, e⟩ : ∃ ρ, IsPiece N a S ρ ∧ ∀ z ∈ S ⊓ T, σ z = ρ z := have ⟨u, e⟩ := h.exists_conj k; ⟨_, h.outer u, e⟩
  have comm {s t} (x : s ∈ S) (y : t ∈ T) : ρ (t * s * t⁻¹) = σ t * ρ s * (σ t)⁻¹ :=
    (h.outer (σ t)).unique (V := S ⊓ T) (h.inner t) (h.isOpen.inter k.isOpen) (fun z m => eq_mul_inv_of_mul_eq <| by
      have w := mul_mem (mul_mem y m.2) (inv_mem y)
      rw [← e z m, ← e _ ⟨normal.conj_mem _ m.1 t, w⟩, ← k.mul w y, inv_mul_cancel_right, k.mul y m.2]) s ⟨x, x⟩
  obtain ⟨τ, val⟩ : ∃ τ : Z → U n, ∀ {s t}, s ∈ S → t ∈ T → τ (s * t) = ρ s * σ t := by
    choose f l r using top
    refine ⟨fun z => ρ (f z) * σ ((f z)⁻¹ * z), fun {s t} x y => ?_⟩
    have m : (f (s * t))⁻¹ * s ∈ S ⊓ T := ⟨S.mul_mem (S.inv_mem (l _)) x, (T.mul_mem_cancel_right y).1 (mul_assoc _ s t ▸ r _)⟩
    dsimp only; rw [← mul_assoc, k.mul m.2 y, e _ m, ← mul_assoc, ← h.mul (l _) m.1, mul_inv_cancel_left]
  have left (s) (m : s ∈ S) : τ s = ρ s := by simpa [show σ 1 = 1 from map_one k.hom] using val m T.one_mem
  have right (t) (m : t ∈ T) : τ t = σ t := by simpa [show ρ 1 = 1 from map_one h.hom] using val S.one_mem m
  have split (z) : ∃ s ∈ S, ∃ t ∈ T, s * t = z := have ⟨s, x, y⟩ := top z; ⟨s, x, _, y, by simp⟩
  let φ : Z →* U n := .mk' τ fun z z' => by
    obtain ⟨s, x, t, y, rfl⟩ := split z
    obtain ⟨s', x', t', y', rfl⟩ := split z'
    have c := normal.conj_mem _ x' t
    rw [show s * t * (s' * t') = s * (t * s' * t⁻¹) * (t * t') by group, val (mul_mem x c) (mul_mem y y'), val x y, val x' y', h.mul x c, k.mul y y', comm x' y]
    group
  exact ⟨⟨φ, continuous_of_continuousAt_one φ ((h.congr left).continuous.continuousAt (h.isOpen.mem_nhds S.one_mem))⟩, h.congr left, k.congr right⟩

omit h in
theorem third {τ : Z →ₜ* U n} (j : IsPiece N a V ρ) (h : IsPiece N a S τ) (k : IsPiece N a T τ) (top : ∀ z, ∃ s ∈ S, s⁻¹ * z ∈ T)
    (apart : ∀ z, ∃ v ∈ V, v⁻¹ * z ∈ S ⊓ T) : IsPiece N a V τ := by
  obtain ⟨ρ, j, e⟩ : ∃ ρ, IsPiece N a V ρ ∧ ∀ z ∈ V ⊓ S, τ z = ρ z := have ⟨u, e⟩ := j.exists_conj h; ⟨_, j.outer u, e⟩
  refine j.congr fun z m => ?_
  obtain ⟨s, x, y⟩ := top z
  obtain ⟨v, l, r⟩ := apart s
  have t : v⁻¹ * z ∈ V ⊓ T := ⟨V.mul_mem (V.inv_mem l) m, by simpa [mul_assoc] using T.mul_mem r.2 y⟩
  rw [← mul_inv_cancel_left v z, map_mul, j.mul l t.1, j.unique k (j.isOpen.inter h.isOpen) e _ t, e v ⟨l, S.inv_mem_iff.1 ((S.mul_mem_cancel_right x).1 r.1)⟩]

end IsPiece
end SteinbergForms.Actual.Patch

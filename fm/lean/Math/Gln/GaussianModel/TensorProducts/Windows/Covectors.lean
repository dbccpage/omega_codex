import Gln.GaussianModel.TensorProducts.Windows.Dual
import Gln.GaussianModel.FormsAsCovers.Boundary.TriangularPlaces.FinitePlaces
import Gln.GaussianModel.FormsAsCovers.Boundary.TriangularPlaces.AdelicInvariance
import Mathlib.Geometry.Manifold.PartitionOfUnity

noncomputable section
namespace GaussianTensorProducts.Window
open Grand Grand.𝔸 MeasureTheory Filter Topology Set FormsAsCovers.Boundary
open Chain (box)
open Chain.Blocks (perp)
open FormsAsCovers.Boundary.Bars (bumpMass cube triangularExceptionalSet slack Whole)
open scoped Matrix

variable {n j : ℕ} {c : Chain n} {a b r s ε η R D : ℝ} {ξ u : Fin n → 𝔸} {φ : Test (Fin n) ℝ} {S : Set (Fin n → 𝔸)} {k : Fin n}

variable (n) in
def reverse : GL (Fin n) 𝔸 :=
  let M := LinearMap.toMatrix' (.funLeft 𝔸 𝔸 (Fin.rev (n := n)))
  have : M * M = 1 := Matrix.mulVec_injective (funext fun _ => funext fun _ => by simp [M, ← Matrix.mulVec_mulVec])
  ⟨M, M, this, this⟩

@[simp] theorem reverse_mulVec : (reverse n).1 *ᵥ u = fun i => u i.rev := LinearMap.toMatrix'_mulVec ..

variable (c) in
def turned : Chain n := (reverse n)⁻¹ • c.mirror

theorem mem_turned (h : ξ ∈ c.mirror.fwd.stab r) : (ξ ·.rev) ∈ Bars.points (turned c) r := Bars.points_of_stab (FormsAsCovers.Tube.mem_stab_inv.2 (by simpa))

theorem exists_thick (h : S ⊆ cube n R) (p : 0 < η) : ∃ φ : Test (Fin n) ℝ, φ.level ∣ 2 ∧ (∀ x, 0 ≤ φ x) ∧
    (∀ u ∈ S, ∀ x, x - u ∈ box (η / 2) 2 → φ x = 1) ∧ ∀ x, φ x ≠ 0 → ∃ u ∈ S, x - u ∈ box η 2 := by
  let T (t : Fin n → ZMod 2) := real '' {u ∈ S | finite u - Test.cellPoint 1 t ∈ lattice _ 2}
  have : ∀ t, ∃ f : SchwartzMap (Euc (Fin n)) ℝ, (∀ v, 0 ≤ f v) ∧ Function.support f = Metric.thickening η (T t) ∧
      ∀ v ∈ Metric.cthickening (η / 2) (T t), f v = 1 := fun t => by
    obtain ⟨f, d, r, e, o⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤) Metric.isOpen_thickening Metric.isClosed_cthickening
      (Metric.cthickening_subset_thickening' p (half_lt_self p) (T t))
    have k : HasCompactSupport f := Bornology.IsBounded.isCompact_closure <| e ▸
      (((Bars.isCompact_cube R).image continuous_real).isBounded.subset (image_mono fun _ m => h m.1)).thickening
    exact ⟨k.toSchwartzMap d, fun v => (r ⟨v, rfl⟩).1, e, fun v => (o v).1⟩
  choose f pos supp one using this
  have val {x t} (m : finite x - Test.cellPoint 1 t ∈ lattice _ 2) : Test.ofCells 1 f x = f t (real x) := Test.ofCells_apply f one_ne_zero (by simpa)
  have ex {x} (m : x ∈ integralVectors₃ n) : ∃ t : Fin n → ZMod 2, finite x - Test.cellPoint 1 t ∈ lattice _ 2 := by
    simpa using (existsUnique_cellPoint one_ne_zero (Bars.mem_integers_iff₂.1 m) 2).exists
  have ne {x} (z : Test.ofCells 1 f x ≠ 0) := ex (x := x) (not_not.1 (mt (Test.ofCells_eq_zero f) z))
  refine ⟨_, Test.level_ofCells_one f, fun x => ?_, fun u m x e => ?_, fun x z => ?_⟩
  · exact (eq_or_ne _ 0).elim Eq.ge fun z => let ⟨t, m⟩ := ne z; val m ▸ pos ..
  · obtain ⟨t, k⟩ := ex (h m).1
    rw [val (t := t) (by simpa using add_mem e.2 k)]
    exact one _ _ (Metric.mem_cthickening_of_dist_le _ _ _ _ ⟨u, ⟨m, k⟩, rfl⟩ (by simpa [dist_eq_norm] using e.1))
  obtain ⟨t, k⟩ := ne z
  obtain ⟨_, ⟨u, m, rfl⟩, l⟩ := Metric.mem_thickening_iff.1 ((Set.ext_iff.1 (supp t) (real x)).1 ((val k).symm.trans_ne z))
  exact ⟨u, m.1, by simpa [dist_eq_norm] using l.le, by simpa using sub_mem k m.2⟩

theorem beyond_sub (a b φ) : beyond c a φ - beyond c b φ = (turned c).upto (-a) ((reverse n)⁻¹ • φ) - (turned c).upto (-b) ((reverse n)⁻¹ • φ) := by
  simp only [turned, FormsAsCovers.Tube.upto_smul, inv_smul_smul, beyond]; ring

theorem exists_detector (h : S ⊆ cube n R) (p : 0 < η) : ∃ φ : Test (Fin n) ℝ, φ.level ∣ 2 ∧ (∀ x, 0 ≤ φ x) ∧ (∀ x, φ x ≠ 0 → ∃ u ∈ S, x - u ∈ box η 2) ∧
    ∀ (c : Chain n) a b, a ≤ b → ∀ u ∈ S, (u ·.rev) ∈ Bars.points (turned c) (-b) → bumpMass c b - bumpMass c a ≤ beyond c a φ - beyond c b φ := by
  obtain ⟨φ, lev, pos, one, supp⟩ := exists_thick h p
  obtain ⟨C, C0, near⟩ := Bars.exists_le_near (O := (fun (x : Fin n → 𝔸) (i : Fin n) => x i.rev) ⁻¹' box (η / 2) 2)
    ((continuous_pi fun i : Fin n => continuous_apply (A := fun _ => 𝔸) i.rev).tendsto' 0 0 rfl (Chain.box_mem_nhds (half_pos p) two_ne_zero))
  obtain ⟨K, K0, lip⟩ := Bars.exists_lipschitz ((reverse n)⁻¹ • Test.mirror (Bars.standardBump n))
  refine ⟨(K / C) • φ, (Test.level_smul_dvd ..).trans lev, fun x => mul_nonneg (by positivity) (pos x), fun x z => supp x (right_ne_zero_of_mul z),
    fun c a b l u m k => ?_⟩
  have le := neg_le_neg l
  have x := le_of_abs_le (lip (turned c) (-b) (-a))
  rw [← beyond_sub, beyond_mirror, beyond_mirror, sub_sub_sub_cancel_left, abs_of_nonneg (sub_nonneg.2 (Bars.bumpMass_mono _ le))] at x
  have i := (turned c).fwd.integrates (-b) (-a) ((reverse n)⁻¹ • φ)
  have z (x) : 0 ≤ ((reverse n)⁻¹ • φ) x := by rw [Test.act_apply]; exact pos _
  have y := (near le k).trans (i.measure_le_integral (.of_forall z) fun x e => by
    rw [Test.act_apply, inv_inv, reverse_mulVec]
    exact (one u m _ (by simpa only [mem_preimage, neg_add_eq_sub, Pi.sub_def, Fin.rev_rev] using e)).ge)
  rw [ENNReal.ofReal_le_ofReal_iff (integral_nonneg z), ← Chain.upto_sub _ le, ← beyond_sub] at y
  rw [LinearMap.map_smul, LinearMap.map_smul, ← smul_sub, smul_eq_mul, div_mul_eq_mul_div, mul_div_assoc, bumpMass, bumpMass]
  exact x.trans (mul_le_mul_of_nonneg_left ((le_div_iff₀' C0).2 y) K0.le)

theorem of_mem_box (h : ξ - u ∈ box η 2) : (u ∈ integralVectors₃ n → ξ ∈ integralVectors₃ n) ∧ ∀ i, |real ξ i - real u i| ≤ η ∧ finite ξ i - finite u i ∈ multiples 2 :=
  ⟨fun m => by simpa [Bars.mem_integers_iff₂] using add_mem (lattice_le_one (N := 2) h.2) m, fun i => ⟨(Bars.abs_real_le (ξ - u) i).trans h.1, mem_lattice.1 h.2 i⟩⟩

structure IsCovector (ε R : ℝ) (k : Fin n) (ξ : Fin n → 𝔸) : Prop where
  int : ξ ∈ integralVectors₃ n
  high : ∀ i > k, |real ξ i| ≤ R
  low : ∀ i ≤ k, |real ξ i - if i = k then 1 else 0| ≤ ε
  residue : ∀ i ≤ k, (finite ξ i - if i = k then 1 else 0) ∈ multiples 2

theorem IsCovector.row (h : IsCovector ε R k ξ) (e : ε ≤ 1) (r : R ≤ 2) : CoRow ε k (real ξ) :=
  have b (i) : |real ξ i| ≤ 2 := by have := h.high i; have := h.low i; grind
  ⟨fun _ => b _, by simpa using h.low k le_rfl, fun {i} (l : i.ofDual < k) => by simpa [l.ne] using h.low _ l.le⟩

structure IsWrong (k : Fin n) (ξ : Fin n → 𝔸) : Prop where
  mem : ξ ∈ cube n (2 * n + 2)
  low : ∀ i ≤ k, |real ξ i| ≤ 4 / 5
  out : ∃ i ≤ k, 1 / 5 ≤ |real ξ i| ∨ finite ξ i ∉ multiples 2

variable (c) in
def Clean (j : ℕ) (r : ℝ) : Prop := Disjoint (Bars.points (turned c) (-r)) (triangularExceptionalSet n (n - j))

theorem Clean.le (h : Clean c (k + 1) r) (m : ξ ∈ c.mirror.fwd.stab (-r)) (b : ξ ∈ cube n (2 * n)) (l : ∀ i ≤ k, |real ξ i| < 3 / 4) : |real ξ k| ≤ 4⁻¹ :=
  not_lt.1 fun big => disjoint_left.1 h (mem_turned m) ⟨mem_lattice.2 fun _ => mem_lattice.1 b.1 _, fun i => by
    split; exacts [(b.2 i.rev).trans_lt (lt_add_one _), l i.rev (by grind)], k.rev, le_rfl, .inl (by simpa using big)⟩

variable (n) in
structure Bumps (ε : ℝ) where
  (ψ χ : Fin n → Test (Fin n) ℝ)
  ψ_spec (k : Fin n) : (ψ k).level ∣ 2 ∧ (∀ ξ, 0 ≤ ψ k ξ) ∧ ∀ ξ, ψ k ξ ≠ 0 → IsCovector ε (7 / 8) k ξ
  ψ_le : ∀ k (c : Chain n) a b, a ≤ b → beyond c a (ψ k) - beyond c b (ψ k) ≤ bumpMass c b - bumpMass c a
  le_ψ (k : Fin n) : ∃ C, ∀ (c : Chain n) a b, a ≤ b → ∀ ξ ∈ c.mirror.fwd.stab (-b), IsCovector (ε / 2) (3 / 4) k ξ →
    bumpMass c b - bumpMass c a ≤ C * beyond c a (ψ k)
  χ_spec (k : Fin n) : (χ k).level ∣ 2 ∧ (∀ ξ, 0 ≤ χ k ξ) ∧ ∀ ξ, χ k ξ ≠ 0 → IsWrong k ξ
  clean : ∀ (k : Fin n) (c : Chain n) a b, beyond c a (χ k) < bumpMass c b - bumpMass c a → Clean c (k + 1) b

theorem not_isCovector (e : ε < 1) : ¬IsCovector ε R k 0 := fun h => e.not_ge (by simpa using h.low k le_rfl)

theorem not_isWrong : ¬IsWrong k 0 := fun ⟨_, _, _, _, h⟩ => by norm_num at h

theorem nonempty_bumps (p : 0 < ε) (e : ε ≤ 1 / 4) : Nonempty (Bumps n ε) := by
  choose ψ lev pos supp le using fun k : Fin n => exists_detector (S := {ξ | IsCovector (ε / 2) (3 / 4) k ξ}) (R := 2)
    (fun ξ h => ⟨h.int, fun i => (h.row (by linarith) (by norm_num)).le (OrderDual.toDual i)⟩) (half_pos p)
  have bound {m} {u : Fin n → 𝔸} (h : (u ·.rev) ∈ triangularExceptionalSet n m) (i : Fin n) : |real u i| < if i.rev < m then (2 * n + 1 : ℝ) else 3 / 4 := by
    simpa only [real_apply, Fin.rev_rev] using h.2.1 i.rev
  have sub (m) : {u : Fin n → 𝔸 | (u ·.rev) ∈ triangularExceptionalSet n m} ⊆ cube n (2 * n + 1) := fun u h =>
    ⟨mem_lattice.2 fun i => by simpa using mem_lattice.1 h.1 i.rev, fun i => by have := bound h i; have := n.cast_nonneg (α := ℝ); grind⟩
  choose χ lev' pos' supp' le' using fun k : Fin n => exists_detector (sub k.rev) (η := 1 / 20) (by simp)
  choose C C0 lip using fun k => Bars.exists_lipschitz (Test.mirror (ψ k))
  have co (k ξ) (z : ψ k ξ ≠ 0) : IsCovector ε (7 / 8) k ξ := by
    obtain ⟨u, h, m⟩ := supp k ξ z
    obtain ⟨x, y⟩ := of_mem_box m
    exact ⟨x h.int, fun i l => by have := h.high i l; have := (y i).1; grind only [abs, max_def],
      fun i l => by linarith [h.low i l, (y i).1, abs_sub_le (real ξ i) (real u i) (if i = k then 1 else 0)],
      fun i l => by simpa using add_mem (y i).2 (h.residue i l)⟩
  have wrong (k ξ) (z : χ k ξ ≠ 0) : IsWrong k ξ := by
    obtain ⟨u, h, m⟩ := supp' k ξ z
    obtain ⟨x, y⟩ := of_mem_box m
    have d (i) := abs_le.1 ((abs_abs_sub_abs_le_abs_sub ..).trans (y i).1)
    obtain ⟨i, l, o⟩ := h.2.2
    refine ⟨⟨x (sub _ h).1, fun i => by linarith [(sub _ h).2 i, d i]⟩, fun i l => ?_, i.rev, by grind,
      o.imp (fun (b : _ < |real u i.rev|) => by linarith [d i.rev]) (mt fun b => by simpa using sub_mem b (y i.rev).2)⟩
    have := bound h i
    rw [ite_eq_right (by grind)] at this; linarith [d i]
  refine ⟨fun k => (C k)⁻¹ • ψ k, χ, fun k => ⟨(Test.level_smul_dvd ..).trans (lev k), fun ξ => mul_nonneg (inv_pos.2 (C0 k)).le (pos k ξ),
    fun ξ z => co k ξ (right_ne_zero_of_mul z)⟩, fun k c a b l => ?_, fun k => ⟨C k, fun c a b l ξ m h => ?_⟩, fun k => ⟨lev' k, pos' k, wrong k⟩,
    fun k c a b lt => disjoint_left.2 fun u m h => ?_⟩
  · have := le_of_abs_le (lip k c a b)
    rw [abs_of_nonneg (sub_nonneg.2 (Bars.bumpMass_mono c l))] at this
    rwa [map_smul, map_smul, ← smul_sub, smul_eq_mul, inv_mul_le_iff₀ (C0 k), beyond_eq, beyond_eq, sub_sub_sub_cancel_left]
  · rw [map_smul, smul_eq_mul, mul_inv_cancel_left₀ (C0 k).ne']
    exact (le k c a b l ξ h (mem_turned m)).trans (sub_le_self _ (beyond_nonneg (not_not.1 (mt (co k 0) (not_isCovector (by linarith)))) (pos k)))
  have z (r) : 0 ≤ beyond c r (χ k) := beyond_nonneg (not_not.1 (mt (wrong k 0) not_isWrong)) (pos' k)
  linarith [le' k c a b ((Bars.strictMono_reparam c).le_iff_le.1 (by linarith [z a])) (u ·.rev) (by simpa using h) (by simpa), z b]

namespace Bumps
variable (B : Bumps n ε)

theorem ψ_zero (e : ε < 1) (k) : B.ψ k 0 = 0 := not_not.1 (mt ((B.ψ_spec k).2.2 0) (not_isCovector e))

theorem χ_zero (k) : B.χ k 0 = 0 := not_not.1 (mt ((B.χ_spec k).2.2 0) not_isWrong)

theorem χ_nonneg (c : Chain n) (r k) : 0 ≤ beyond c r (B.χ k) := beyond_nonneg (B.χ_zero k) (B.χ_spec k).2.1

theorem exists_covectors (small : ε < slack n) (w : Whole c) (z : c.mirror.z = 0) {e : Fin n → ℝ}
    (h : ∀ k : Fin n, j ≤ k → bumpMass c (e k) - bumpMass c s ∈ Ioo (beyond c s (B.χ k)) (beyond c s (B.ψ k))) :
    (∀ k : Fin n, j ≤ k → ∃ ξ ∈ c.mirror.fwd.stab (-e k), IsCovector ε (7 / 8) k ξ) ∧ ∀ r, Clean c j r → Sharp c r := by
  have sharp {i r} (le : j ≤ i) (ex : ∀ k : Fin n, i ≤ k → ∃ ξ ∈ c.mirror.fwd.stab (-e k), IsCovector ε (7 / 8) k ξ) (no : Clean c i r) :
      Sharp c.mirror (-r) := fun a => by
    choose! ξ m co using ex
    have l {k : Fin n} (l : k < n - i) : i ≤ k.rev := by grind
    have := (Bars.isBall_of_clean (c := turned c) (t := fun k i => ξ k.rev i.rev) (y := (-e ·.rev)) (w.mirror.smul _) (by simpa [turned]) (fun k lt =>
      have o := co _ (l lt)
      ⟨mem_lattice.2 fun _ => mem_lattice.1 o.int _, fun i b => (o.high i.rev (by simpa)).trans_lt (by norm_num),
        fun i b => by simpa using (o.low i.rev (by simpa)).trans_lt small, fun i b => by simpa using o.residue i.rev (by simpa)⟩)
      (fun k lt => mem_turned (m _ (l lt))) (fun k lt => by
        have := B.clean _ _ _ _ (h _ (le.trans (l lt))).1
        rwa [Clean, ← Fin.val_rev, Fin.rev_rev] at this) no le_rfl).1 a
    rw [show (turned c).fwd.green a (-r) = _ from (c.mirror.carries_smul (reverse n)⁻¹ a (-r)).symm] at this
    exact (ae_of_ae_map (Continuous.aemeasurable (by fun_prop)) this).mono fun x m => by
      simpa only [FormsAsCovers.Tube.mulVec_inv] using FormsAsCovers.Tube.mem_stab_inv.1 m
  suffices ex : _ from ⟨ex, fun r no => by simpa using (sharp le_rfl ex no).mirror⟩
  intro k le
  induction k using WellFoundedGT.induction with | _ k ih
  by_contra! no
  have zero : beyond c (e k) (B.ψ k) = 0 := upto_eq_zero (B.ψ_zero (by linarith [Bars.slack_le' n]) k) fun a =>
    (sharp (i := k + 1) (by omega) (fun i l => ih i l (by omega)) (B.clean _ _ _ _ (h k le).1) a).mono fun ξ m =>
      not_not.1 (mt ((B.ψ_spec k).2.2 ξ) (no ξ m))
  linarith [B.ψ_le k c s (e k) ((Bars.strictMono_reparam c).le_iff_le.1 (by linarith [B.χ_nonneg c s k, (h k le).1])), (h k le).2]

end Bumps
end GaussianTensorProducts.Window

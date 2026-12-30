import Gln.GaussianModel.SteinbergForms.Theta.ManySolutions.Defs
import Gln.GaussianModel.SteinbergForms.Theta.ManySolutions.Neighbour

noncomputable section
namespace SteinbergForms.Theta.Many
open Abelian NumberField Matrix Finset Filter Legs.Heights
open scoped Classical Matrix.Norms.Operator

section
variable {V ι : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι] {A : Torus V ι}

theorem vol_cls {Λ Λ' : Submodule ℤ V} [Λ.IsLattice ℚ] [Λ'.IsLattice ℚ] {φ : A.Hom A} (b : Function.Bijective φ.map) (l : ∀ a ∈ Λ', φ.map a ∈ Λ) (L) :
    A.vol Λ' (φ.cls L) = Λ'.toAddSubgroup.relIndex (Λ.toAddSubgroup.comap φ.map.toAddMonoidHom) * A.vol Λ L := by
  classical
  let u := LinearEquiv.ofBijective _ b
  have := isLattice_comap Λ u
  rw [Torus.vol, Torus.covol_of_le (Λ := Λ.comap (u.restrictScalars ℤ).toLinearMap) l, mul_assoc]; congr 1
  have k {n} (c : Module.Basis (Fin n) ℚ V) : A.covol (.span ℤ (Set.range c)) = MeasureTheory.volume.real (ZSpan.fundamentalDomain (A.realBasis c)) := by
    refine .trans ?_ (ZLattice.covolume_eq_measure_fundamentalDomain _ _ (ZSpan.isAddFundamentalDomain _ _))
    rw [Torus.covol, Submodule.map_span, ← Set.range_comp, show A.emb.restrictScalars ℤ ∘ c = A.realBasis c from funext fun i => by simp]
  obtain ⟨n, c, e, -⟩ := A.exists_basis (Λ.comap (u.restrictScalars ℤ).toLinearMap)
  have f : Λ = .span ℤ (Set.range (c.map u)) := by
    rw [← Submodule.map_comap_eq_of_surjective (f := (u.restrictScalars ℤ).toLinearMap) b.2 Λ, e, Submodule.map_span, ← Set.range_comp]; rfl
  have g : ⇑(A.realBasis (c.map u)) = (φ.mat.map toC).toLin'.restrictScalars ℝ ∘ A.realBasis c := funext fun i => by simpa using! φ.emb_map (c i)
  rw [Torus.vol, e, congrArg A.covol f, k, k, ZSpan.measureReal_fundamentalDomain (A.realBasis (c.map u)) _ (A.realBasis c), g, Module.Basis.det_comp,
    Module.Basis.det_self, LinearMap.det_restrictScalars, LinearMap.det_toLin', Algebra.norm_complex_apply, mul_one, abs_of_nonneg (Complex.normSq_nonneg _), Torus.Hom.cls,
    Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, mul_right_comm (star _), Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.re_ofReal_mul]
  ring

theorem vol_of_isogeny {y z : Polarised A} (φ : y.Isogeny z) (b : Function.Bijective φ.map) (h : ∀ a, φ.map a ∈ z.Λ → a ∈ y.Λ) : A.vol y.Λ y.pol = A.vol z.Λ z.pol := by
  rw [← φ.pol, vol_cls b φ.lattice, AddSubgroup.relIndex_eq_one.2 h, Nat.cast_one, one_mul]

end

variable [Datum] (O : Submodule ℤ D) {N : ℕ} {σ : ℝ}

namespace Far

def Stable (x : Far) : Prop := ∀ d ∈ O, ∀ a ∈ x.Λ, d * a ∈ x.Λ

structure Reduced (N : ℕ) (σ : ℝ) (x : Far) : Prop where
  mem : O ≤ x.Λ ∧ ∀ d ∈ x.Λ, N • d ∈ O
  stable : x.Stable O
  round : ∃ c > (0 : ℝ), ∃ g ∈ rounds (2 * N), x.g = c • g
  size : x.toPol.size = σ

structure Iso (z x : Far) : Prop where
  l : z.l = x.l
  s : z.s = x.s
  iso : ∃ φ : z.toPol.Isogeny x.toPol, Function.Bijective φ.map ∧ ∀ a, φ.map a ∈ x.Λ → a ∈ z.Λ

def SizeLe (x : Far) (R : Finset Qbar) (S : ℝ) : Prop := ∀ w i j, x.B w i j ∈ Subring.closure R ∧ ∀ e : Qbar →+* ℂ, ‖e (x.B w i j)‖ ≤ S

def Plain (x : Far) (S : Finset Col) : Prop := ∀ c ∈ S, ∀ j, x.B c.1 c.2 j = 0 ∨ x.B c.1 c.2 j = 1

theorem iso_move (x : Far) {d : D} (z : d ≠ 0) {N : ℕ} (p : N ≠ 0) : (x.move z p).Iso x :=
  ⟨rfl, rfl, x.isogeny z p, by convert mulRight_bijective₀ d z; simp [isogeny], by simp [isogeny]⟩

end Far

variable [O.IsLattice ℚ]

theorem eventually_norm_le (f : D →+ ℂ) : ∀ᶠ C in atTop, ∀ d ∈ O, ‖f d‖ ≤ C * ‖mats d‖ := by
  let e := O.equivMapOfInjective ((point ∅).emb.restrictScalars ℤ) (point ∅).emb_injective
  let b := Module.Free.chooseBasis ℤ ((point ∅).lattice O)
  let g := (b.ofZLatticeBasis ℝ).constr ℝ fun i => f (e.symm (b i))
  have eq : g.restrictScalars ℤ ∘ₗ Submodule.subtype _ = f.toIntLinearMap ∘ₗ O.subtype ∘ₗ e.symm.toLinearMap :=
    b.ext fun i => (congrArg g (b.ofZLatticeBasis_apply ℝ _ i)).symm.trans (Module.Basis.constr_basis ..)
  obtain ⟨C, -, h⟩ := SemilinearMapClass.bound_of_continuous _ (g ∘ₗ (coords ∅).toLinearMap).continuous_of_finiteDimensional
  filter_upwards [eventually_ge_atTop C] with _ l d m
  grw [← l, ← h, ← show g ((point ∅).emb d) = f d by simpa using! congr($eq (e ⟨d, m⟩))]; rfl

theorem exists_ring : ∃ (R : Finset Qbar) (N : ℕ), 0 < N ∧ (∀ x ∈ R, IsIntegral ℤ x) ∧ ∀ d ∈ O, ∀ w i j, matsQ (N • d) w i j ∈ Subring.closure R := by
  obtain ⟨s, e⟩ := Submodule.IsLattice.fg (A := ℚ) (M := O)
  obtain ⟨f, ef⟩ : ∃ f : s × Ix → Qbar, ∀ d w i j, f (d, (w, j), i) = matsQ d w i j := ⟨fun x => matsQ x.1 x.2.1.1 x.2.2 x.2.1.2, by simp⟩
  obtain ⟨N, p, int⟩ := exists_den f
  obtain ⟨R, eR⟩ := (Set.finite_range fun x => (N : Qbar) * f x).exists_finset_coe
  refine ⟨R, N, p, fun x m => let ⟨i, e⟩ := eR.le m; e ▸ int i, fun d m w i j => ?_⟩
  rw [map_nsmul, Pi.smul_apply, Matrix.smul_apply, nsmul_eq_mul, eR]
  rw [← e] at m
  induction m using Submodule.span_induction with
  | mem d m => exact Subring.subset_closure ⟨(⟨d, m⟩, (w, j), i), by simp only [ef]⟩
  | zero => simp
  | add _ _ _ _ a b => simpa [mul_add] using add_mem a b
  | smul k _ _ h => rw [map_zsmul, Pi.smul_apply, Matrix.smul_apply, mul_smul_comm]; exact zsmul_mem h k

theorem norm_inv_le {δ : D} (z : δ ≠ 0) {g : Mats} {c C : ℝ} (pc : 0 < c) (pC : 0 ≤ C) (r : g ∈ rounds C) (h : ‖mats δ * c • g‖⁻¹ • (mats δ * c • g) ∈ rounds C) :
    ‖mats δ⁻¹‖ * ‖mats δ‖ ≤ C ^ 2 := by
  have a := h.2 (mats δ⁻¹)
  have pos : 0 < ‖mats δ * g‖ := norm_pos_iff.2 ((z.isUnit.map _).mul (isUnit_of_rounds r)).ne_zero
  simp only [mul_smul_comm, ← mul_assoc, ← map_mul, inv_mul_cancel₀ z, map_one, one_mul, norm_smul, norm_inv, norm_mul, norm_norm, Real.norm_of_nonneg pc.le] at a
  grw [a, r.1, r.2 (mats δ)]; exact le_of_eq (by field)

theorem exists_size : ∃ (R : Finset Qbar) (N : ℕ), 0 < N ∧ (∀ x ∈ R, IsIntegral ℤ x) ∧ ∃ C > 0, ∀ (x : Far) (B : QMats), (∀ w i j, B w i j = 0 ∨ B w i j = 1) →
    ∀ d ∈ O, x.B = B * matsQ (N • d) → x.SizeLe R (C * ‖mats d‖) := by
  obtain ⟨R, N, p, int, ring⟩ := exists_ring O
  obtain ⟨C, pC, house⟩ := ((eventually_gt_atTop 0).and <| eventually_all.2 fun e : M →+* ℂ => eventually_all.2 fun i : Fin n × Fin n =>
    eventually_norm_le O (.mk' (fun d => e (matM d i.1 i.2)) (by simp))).exists
  refine ⟨R, N, p, int, n * (C * N), by positivity, fun x B bit d m e w i j => ?_⟩
  rw [e, Pi.mul_apply, mul_apply]
  refine ⟨sum_mem fun l _ => mul_mem (by obtain e | e := bit w i l <;> simp [e]) (ring d m w l j), fun e => ?_⟩
  rw [map_sum]
  refine (norm_sum_le_of_le _ (n := fun _ => 1 * (C * ‖mats (N • d)‖)) fun l _ => ?_).trans ?_
  · rw [map_mul, matsOf_apply]
    exact norm_mul_le_of_le (by obtain e | e := bit w i l <;> simp [e]) (house (e.comp (embeddingQbar w)) (l, j) (N • d) (nsmul_mem m N))
  · grw [sum_const, map_nsmul, norm_nsmul_le]; exact le_of_eq (by simp; ring)

theorem exists_next : ∃ N > 0, ∃ R : Finset Qbar, (∀ x ∈ R, IsIntegral ℤ x) ∧ (∀ x : Far, x.Stable O → ∃ z : Far, z.Reduced O N x.toPol.size ∧ z.Iso x) ∧
    ∃ C, ∀ {x y : Far} {σ} {p : ℕ}, x.Reduced O N σ → y.Stable O → y.Plain y.S → y.g = x.g → y.Λ ≤ x.Λ → 0 < p → (∀ a ∈ x.Λ, p • a ∈ y.Λ) →
      ∃ z : Far, z.Reduced O N y.toPol.size ∧ z.Iso y ∧ z.SizeLe R (C * p) := by
  obtain ⟨N, pN, red⟩ := exists_reduced O
  obtain ⟨R, N₂, p₂, int, C, pC, size⟩ := exists_size O
  replace red (x : Far) (s : x.Stable O) : ∃ δ ∈ x.Λ, ∃ z : δ ≠ 0, ‖mats δ * x.g‖⁻¹ • (mats δ * x.g) ∈ rounds (2 * N) ∧ ∀ k (p : k ≠ 0), (x.move z p).Reduced O N x.toPol.size := by
    obtain ⟨δ, m, z, round, le⟩ := red x.Λ s x.g x.unit
    have pos : 0 < ‖mats δ * x.g‖ := norm_pos_iff.2 ((z.isUnit.map _).mul x.unit).ne_zero
    exact ⟨δ, m, z, round, fun k p => ⟨⟨fun d i => s d i δ m, le⟩, fun d i a j => show d * a * δ ∈ x.Λ from mul_assoc d a δ ▸ s d i _ j,
      ⟨_, pos, _, round, (smul_inv_smul₀ pos.ne' _).symm⟩, (x.iso_move z p).iso.elim fun φ h => congrArg (· * _) (vol_of_isogeny φ h.1 h.2)⟩⟩
  refine ⟨N, pN, R, int, fun x s => let ⟨_, _, z, _, h⟩ := red x s; ⟨_, h 1 one_ne_zero, x.iso_move ..⟩, ?_⟩
  obtain ⟨N₁, p₁, one⟩ := Abelian.exists_nsmul_mem O 1
  obtain ⟨d, -, z, short⟩ := exists_shortest O isUnit_one
  have pd : 0 < ‖mats d‖ := norm_pos_iff.2 (z.isUnit.map _).ne_zero
  refine ⟨C * (N * N₁ * (4 * N ^ 3 / ‖mats d‖)), fun {x y σ p} h s plain eg le pp mem => ?_⟩
  obtain ⟨B, u, ideal, long, rest⟩ := y.exists_short
  obtain ⟨δ, m, z, round, red⟩ := red { y with B, inv := u } s
  have k : N₂ * (N * (p * N₁)) ≠ 0 := by positivity
  obtain ⟨φ, iso⟩ := (Far.iso_move { y with B, inv := u } z k).iso
  refine ⟨_, red _ k, ⟨rfl, rfl, ⟨φ.1, φ.2, φ.3, fun ν f => by rw [← ideal]; exact φ.4 ν f⟩, iso⟩, fun w i j => ?_⟩
  have small : ‖mats δ⁻¹‖ ≤ 4 * N ^ 3 / ‖mats d‖ := by
    obtain ⟨c, pc, g, r, e⟩ := h.round
    have a := norm_inv_le z pc (by positivity) r (by rw [← e, ← eg]; exact round)
    have b := short _ (h.mem.2 δ (le m)) (by simp [z, pN.ne'])
    grw [mul_one, mul_one, map_nsmul, norm_nsmul_le] at b
    grw [le_div_iff₀ pd, b, mul_left_comm, a]; exact le_of_eq (by ring)
  have inO : (N * (p * N₁)) • δ⁻¹ ∈ O := mul_smul N _ δ⁻¹ ▸ (red _ k).mem.2 _ (show _ * δ ∈ y.Λ by rw [smul_mul_assoc, inv_mul_cancel₀ z, mul_smul]; exact mem _ (h.mem.1 one))
  refine (size _ B (fun w i l => if m : (w, i) ∈ y.S then (long _ m).symm ▸ plain _ m l else rest _ m l) _ inO (by rw [← mul_smul]; rfl) w i j).imp_right fun h e => ?_
  grw [h, map_nsmul, norm_nsmul_le, small]; exact le_of_eq (by push_cast; ring)

end SteinbergForms.Theta.Many

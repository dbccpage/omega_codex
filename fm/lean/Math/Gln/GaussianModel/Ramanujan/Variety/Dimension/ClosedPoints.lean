import Gln.GaussianModel.Ramanujan.Variety.Points.Ample
import Gln.GaussianModel.Ramanujan.Variety.Dimension.Catenary
import Gln.GaussianModel.Ramanujan.Variety.Constructions

noncomputable section
namespace RamanujanBound.Variety

section
variable {k : Type} [CommRing k] {X Y : Variety k} {K : Type} [Field K] [Algebra k K] {g : X.G} {a : X.A}

def scale {L : Type} [CommRing L] [Algebra k L] (φ : X.A →ₐ[k] L) (χ : AddChar X.G L) : X.A →ₐ[k] L :=
  (DirectSum.toAlgebra k (fun g => X.deg g) (fun g => χ g • φ.toLinearMap ∘ₗ (X.deg g).subtype) (by simp) fun a b => by
    simp [χ.map_add_eq_mul]; ring).comp (DirectSum.decomposeAlgEquiv X.deg).toAlgHom

theorem scale_apply {L : Type} [CommRing L] [Algebra k L] (φ : X.A →ₐ[k] L) (χ : AddChar X.G L) (h : a ∈ X.deg g) : scale φ χ a = χ g * φ a := by
  simp [scale, DirectSum.decomposeAlgEquiv_apply, DirectSum.decompose_of_mem _ h]
  exact DirectSum.toSemiring_of ..

theorem Point.exists_add_mem_cone [X.Projective] (x : X.Point) (g : X.G) : ∃ l ∈ x.cone, g + l ∈ x.cone := by
  obtain ⟨h, hh⟩ := X.exists_ample
  obtain ⟨n, a, b⟩ := ((hh x 0).and (hh x g)).exists
  exact ⟨_, by simpa using a, b⟩

variable (X K) in
@[ext] structure Coords where
  eval : X.A →ₐ[k] K
  relevant : ¬ X.irr ≤ RingHom.ker eval

namespace Coords
variable (v w : X.Coords K)

def pt : X.Point := haveI := RingHom.ker_isPrime v.eval; .of _ v.relevant

theorem mem_pt (h : a ∈ X.deg g) : a ∈ v.pt.ideal ↔ v.eval a = 0 := mem_core h
theorem mem_zeros {I : Ideal X.A} [X.Homog I] : v.pt ∈ X.zeros I ↔ ∀ a ∈ I, v.eval a = 0 := le_core

@[simps] def map (f : Map X Y) [f.Linear] : Y.Coords K :=
  ⟨v.eval.comp f.alg, fun h => v.relevant (f.irr_le.trans ((RingHom.ker_isPrime v.eval).radical_le_iff.2 (Ideal.map_le_iff_le_comap.2 h)))⟩

@[simp] theorem pt_map (f : Map X Y) [f.Linear] : (v.map f).pt = f.pt v.pt :=
  Point.ext_forms fun s => by rw [mem_pt _ s.mem, f.mem_pt s.mem, mem_pt _ (f.map_mem s.mem)]; rfl

theorem exists_scale (χ : AddChar X.G K) : ∃ w : X.Coords K, w.pt = v.pt ∧ ∀ g, ∀ a ∈ X.deg g, w.eval a = χ g * v.eval a := by
  have e (s : X.Form) : scale v.eval χ s.val = 0 ↔ v.eval s.val = 0 := by simp [scale_apply _ _ s.mem, (χ.val_isUnit _).ne_zero]
  refine ⟨⟨scale v.eval χ, fun h => v.relevant (le_of_forms fun s m => (e s).1 (h m))⟩, Point.ext_forms fun s => ?_, fun _ _ => scale_apply _ _⟩
  simp only [mem_pt _ s.mem, e]

end Coords

@[simps] def Point.coords (x : X.Point) : X.Coords x.ideal.ResidueField :=
  ⟨IsScalarTower.toAlgHom .., fun h => x.relevant fun _ m => Ideal.algebraMap_residueField_eq_zero.1 (h m)⟩

@[simp] theorem Point.pt_coords (x : X.Point) : x.coords.pt = x :=
  Point.ext_forms fun s => (x.coords.mem_pt s.mem).trans Ideal.algebraMap_residueField_eq_zero

theorem Point.isMax_iff_isClosed {x : X.Point} : IsMax x ↔ IsClosed {x} := by
  rw [← closure_subset_iff_isClosed, x.closure_singleton]
  exact ⟨fun h _ l => h.eq_of_ge l, fun h _ l => (h l).le⟩

theorem Point.exists_isMax (x : X.Point) : ∃ y, x ≤ y ∧ IsMax y := by
  simpa only [isMax_iff_isClosed, Set.mem_Ici] using (isClosed_Ici (a := x)).exists_closed_singleton Set.nonempty_Ici

end

variable {k : Type} [Field k] {X : Variety k} [X.Projective] {x : X.Point} {g : X.G} {a b : X.A}

theorem Coords.isMax_of_ratios {K : Type} [Field K] [Algebra k K] (v : X.Coords K)
    (H : ∀ g, ∀ a ∈ X.deg g, ∀ b ∈ X.deg g, IsIntegral k (v.eval a / v.eval b)) : IsMax v.pt := by
  refine fun y l => le_of_forms fun s m => (v.mem_pt s.mem).2 (by_contra fun n => ?_)
  obtain ⟨g, ⟨c, hc, nc⟩, b, hb, nb⟩ := y.exists_add_mem_cone s.deg
  have ha := X.mul_mem s.mem hc rfl
  have n : v.eval (s.val * c) ≠ 0 := by simpa [n] using fun z => nc (l ((v.mem_pt hc).2 z))
  have m := y.ideal.mul_mem_right c m
  generalize s.val * c = a at ha n m
  obtain ⟨p, monic, root⟩ := H _ b hb a ha
  have : ∑ i ∈ .range (p.natDegree + 1), p.coeff i • (b ^ i * a ^ (p.natDegree - i)) ∈ y.ideal := by
    refine l ((v.mem_pt (g := p.natDegree • (s.deg + g)) (sum_mem fun i h => Submodule.smul_mem _ _ ?_)).2 ?_)
    · exact X.mul_mem (X.pow_mem hb _) (X.pow_mem ha _) (by rw [← add_smul, Nat.add_sub_cancel' (Finset.mem_range_succ_iff.1 h)])
    rw [← zero_mul (v.eval a ^ p.natDegree), ← root, Polynomial.eval₂_eq_sum_range, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i h => ?_
    simp [pow_sub₀ _ n (Finset.mem_range_succ_iff.1 h), Algebra.smul_def]
    ring
  rw [Finset.sum_range_succ, Ideal.add_mem_iff_right _ (sum_mem fun i h => Submodule.smul_of_tower_mem _ _
    (Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ m _ (by simpa using h))))] at this
  exact nb (y.isPrime.mem_of_pow_mem p.natDegree (by simpa [monic] using this))

theorem Coords.isMax_pt {K : Type} [Field K] [Algebra k K] [Algebra.IsAlgebraic k K] (v : X.Coords K) : IsMax v.pt :=
  v.isMax_of_ratios fun _ _ _ _ _ => Algebra.IsIntegral.isIntegral _

theorem Point.exists_finite_coords (h : a ∉ x.ideal) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (_ : Module.Finite k K) (v : X.Coords K), x ≤ v.pt ∧ v.eval a ≠ 0 := by
  obtain ⟨s, i, n⟩ := x.exists_form
  obtain ⟨m, l, _, n⟩ := Dim.exists_maximal k (x.isPrime.mul_notMem h n)
  let := Ideal.Quotient.field m
  exact ⟨X.A ⧸ m, _, _, finite_of_finite_type_of_isJacobsonRing k _,
    ⟨Ideal.Quotient.mkₐ k m, fun c => n (m.mul_mem_left _ (Ideal.Quotient.eq_zero_iff_mem.1 (c i)))⟩,
    le_core.2 fun _ c => Ideal.Quotient.eq_zero_iff_mem.2 (l c), fun c => n (m.mul_mem_right _ (Ideal.Quotient.eq_zero_iff_mem.1 c))⟩

theorem Point.exists_isMax_notMem (h : a ∉ x.ideal) : ∃ y, x ≤ y ∧ IsMax y ∧ a ∉ y.ideal := by
  obtain ⟨K, _, _, _, v, l, n⟩ := exists_finite_coords h
  exact ⟨_, l, v.isMax_pt, fun m => n (core_le m)⟩

theorem Point.exists_isMax_mem {U : Set X.Point} (hU : IsOpen U) (h : x ∈ U) : ∃ y, x ≤ y ∧ IsMax y ∧ y ∈ U := by
  obtain ⟨s, -, n, l⟩ := exists_chart hU h
  exact (exists_isMax_notMem n).imp fun _ h => ⟨h.1, h.2.1, l h.2.2⟩

theorem Coords.pt_eq_iff {v w : X.Coords k} : w.pt = v.pt ↔ ∃ χ : AddChar X.G k, ∀ g, ∀ a ∈ X.deg g, w.eval a = χ g * v.eval a := by
  refine ⟨fun e => ?_, fun ⟨χ, e⟩ => Point.ext_forms fun s => by simp [mem_pt _ s.mem, e _ _ s.mem, (χ.val_isUnit _).ne_zero]⟩
  have zero {g a} (h : a ∈ X.deg g) : w.eval a = 0 ↔ v.eval a = 0 := by rw [← w.mem_pt h, e, v.mem_pt h]
  have (g : X.G) : ∃ c ≠ 0, ∀ a ∈ X.deg g, w.eval a = c * v.eval a := by
    by_cases! h : ∀ a ∈ X.deg g, v.eval a = 0
    · exact ⟨1, one_ne_zero, fun a m => by simp [h a m, zero m]⟩
    obtain ⟨b, hb, n⟩ := h
    refine ⟨_, div_ne_zero ((zero hb).not.2 n) n, fun a m => ?_⟩
    have := (zero (sub_mem m (Submodule.smul_mem _ (v.eval a / v.eval b) hb))).2 (by simp [n])
    simp only [map_sub, map_smul, smul_eq_mul] at this
    linear_combination this
  choose ρ n hρ using this
  have mul {g l} (a : g ∈ v.pt.cone) (b : l ∈ v.pt.cone) : ρ (g + l) = ρ g * ρ l := by
    obtain ⟨a, ha, na⟩ := a
    obtain ⟨b, hb, nb⟩ := b
    have m := X.mul_mem ha hb rfl
    refine mul_right_cancel₀ ((v.mem_pt m).not.1 (v.pt.isPrime.mul_notMem na nb)) ?_
    rw [← hρ _ _ m, map_mul, map_mul, hρ _ _ ha, hρ _ _ hb]; ring
  choose l hl hl' using v.pt.exists_add_mem_cone
  have key {g m} (a : m ∈ v.pt.cone) (b : g + m ∈ v.pt.cone) : ρ (g + l g) / ρ (l g) = ρ (g + m) / ρ m := by
    rw [div_eq_div_iff (n _) (n _), ← mul (hl' g) a, ← mul b (hl g), add_right_comm]
  refine ⟨⟨fun g => ρ (g + l g) / ρ (l g), by simp [n], fun g m => ?_⟩, fun g a h => ?_⟩
  · rw [key (add_mem (hl g) (hl m)) (add_add_add_comm g .. ▸ add_mem (hl' g) (hl' m)), add_add_add_comm, mul (hl' g) (hl' m), mul (hl g) (hl m),
      div_mul_div_comm]
  by_cases z : v.eval a = 0
  · simp [z, zero h]
  · simp [hρ g a h, mul ⟨a, h, (v.mem_pt h).not.2 z⟩ (hl g), n]

variable [IsAlgClosed k]

theorem Point.exists_coords_ne (h : a ∉ x.ideal) : ∃ v : X.Coords k, x ≤ v.pt ∧ v.eval a ≠ 0 := by
  obtain ⟨K, _, _, _, v, l, n⟩ := exists_finite_coords h
  refine ⟨⟨(IsAlgClosed.lift : K →ₐ[k] k).comp v.eval, fun c => v.relevant fun _ m => by simpa using c m⟩, le_core.2 fun _ m => ?_, by simpa⟩
  simpa using core_le (l m)

theorem Point.exists_coords (h : IsMax x) : ∃ v : X.Coords k, v.pt = x :=
  (exists_coords_ne x.ideal.one_notMem).imp fun _ l => h.eq_of_ge l.1

theorem Point.exists_ratio (h : IsMax x) (ha : a ∈ X.deg g) (hb : b ∈ X.deg g) (n : b ∉ x.ideal) : ∃ c : k, a - c • b ∈ x.ideal := by
  obtain ⟨v, rfl⟩ := exists_coords h
  exact ⟨v.eval a / v.eval b, (v.mem_pt (sub_mem ha (Submodule.smul_mem _ _ hb))).2 (by simp [(v.mem_pt hb).not.1 n])⟩

end RamanujanBound.Variety

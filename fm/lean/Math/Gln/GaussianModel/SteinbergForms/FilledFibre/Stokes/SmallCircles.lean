import Gln.GaussianModel.SteinbergForms.FilledFibre.Stokes.GreenWeights
import Gln.GaussianModel.SteinbergForms.Leaf.Lists.Main

noncomputable section
namespace SteinbergForms.Filling.Stokes
open Filter Topology Set SteinbergForms.Leaf Matrix
open SteinbergRankThree.Datum (ℓ)
open Potential (lg)
open scoped NNReal
variable [SteinbergRankThree.Datum] {A : Leaf.Annulus} {c : Fin 2 → Rim} {y : Roots ℂ_[ℓ]}

namespace Geometry
variable (g : Geometry A c)

theorem exists_length : ∃ k : ℕ, 2 ≤ k ∧ (g.value + k).det ≠ 0 := by
  obtain ⟨k, l⟩ := exists_nat_ge (2 + |g.value 0 0| + |g.value 1 1| + |g.value 0 1|)
  refine ⟨k, by rify; grind, ne_of_gt ?_⟩
  simpa [det_fin_two, Matrix.natCast_apply, g.symm] using mul_lt_mul'' (show |g.value 0 1| < g.value 0 0 + k by grind) (show |g.value 0 1| < g.value 1 1 + k by grind)

def length : ℕ := g.exists_length.choose

def H : Matrix (Fin 2) (Fin 2) ℝ := g.value + g.length

theorem inverse : g.H * g.H⁻¹ = 1 ∧ g.H⁻¹ 1 0 = g.H⁻¹ 0 1 ∧ g.H⁻¹ 0 1 ≠ 0 := by
  have : g.H.det ≠ 0 := g.exists_length.choose_spec.2
  refine ⟨mul_nonsing_inv _ this.isUnit, ?_⟩
  simp [inv_def, adjugate_fin_two, this]; simp [H, Matrix.natCast_apply, g.symm, g.ne]

def hi (u : Fin 2 × Bool → ℝ) : Fin 2 → ℝ := g.H⁻¹ *ᵥ fun i => u (i, false)
def lo (u : Fin 2 × Bool → ℝ) (i : Fin 2) : ℝ := u (i, true) - u (i, false)
def mass (u : Fin 2 × Bool → ℝ) (p : Fin 2 × Bool) : ℝ := cond p.2 (lo u p.1) (g.hi u p.1 - lo u p.1)

end Geometry

structure SmallCircleFamily (g : Geometry A c) where
  M : ℕ
  pos : 0 < M
  centre : Fin 2 → Fin M → Roots ℂ_[ℓ]
  general (i j) : ∀ x ∈ g.special, ‖centre i j - x‖₊ = (c i).size x
  far {i j i' j'} : ‖centre i j - centre i' j'‖₊ < pw (c i).depth → i = i' ∧ j = j'

def corner (lo hi t : ℝ) : ℝ := (hi - lo) * min t 0 + lo * t

def inward (c : Rim) (y : Roots ℂ_[ℓ]) : ℝ := -lg ‖y - c.centre‖₊ - c.depth

def circleNeighbourhood (c : Rim) (r : ℝ) : Set (Roots ℂ_[ℓ]) := {y | ‖y - c.centre‖₊ ∈ Icc (pw (c.depth + r)) (pw (c.depth - r))}

theorem nnnorm_sub_centre_of_mem_annulus {c r} (h : y ∈ circleNeighbourhood c r) : ‖y - c.centre‖₊ = pw (c.depth + inward c y) := by
  simp [inward, Potential.powNeg_neg_log ((negPower_pos _).trans_le h.1).ne']

theorem abs_inward {c r} (h : y ∈ circleNeighbourhood c r) : |inward c y| ≤ r := by
  have := h; simp only [circleNeighbourhood, mem_ofPred, nnnorm_sub_centre_of_mem_annulus h, mem_Icc, negPower_le_negPower] at this; grind

theorem circleNeighbourhood_mono (c) : Monotone (circleNeighbourhood c) := fun _ _ _ _ h => ⟨h.1.trans' (negPower_anti (by linarith)), h.2.trans (negPower_anti (by linarith))⟩

namespace SmallCircleFamily
variable {g : Geometry A c} (s : SmallCircleFamily g) (u : Fin 2 × Bool → ℝ) {i : Fin 2} {j : Fin s.M}

def rim (p : Fin 2 × Bool) (j : Fin s.M) : Rim := ⟨s.centre p.1 j, (c p.1).depth + (g.length + p.2.toNat) * s.M, by have := (c p.1).pos; positivity⟩

theorem lt_depth (p j) : (c p.1).depth < ((s.rim p j).depth - s.M : ℝ) := by
  have a := s.pos; have b : 2 ≤ g.length := g.exists_length.choose_spec.1
  simp only [rim]; rify at a b ⊢; nlinarith [p.2.toNat.cast_nonneg (α := ℝ)]

theorem radius_lt (p j) : pw (s.rim p j).depth < pw (c p.1).depth := powNeg_lt_powNeg_iff.2 ((s.lt_depth p j).trans_le (by simp))

theorem apart_smallCircle_of_ne {a b : _ × Fin s.M} (n : a ≠ b) : (s.rim a.1 a.2).Apart (s.rim b.1 b.2) := fun e => lt_of_not_ge fun l => n <| by
  obtain ⟨⟨i, p⟩, j⟩ := a; obtain ⟨⟨i', q⟩, j'⟩ := b
  obtain ⟨rfl, rfl⟩ := s.far (l.trans_lt (s.radius_lt ..))
  cases p <;> cases q <;> simp [rim, s.pos.ne'] at e ⊢

theorem smallCircle_injective : (Function.uncurry s.rim).Injective := fun _ _ (e : s.rim .. = s.rim ..) => by_contra fun n => by simpa [e, Rim.Apart] using s.apart_smallCircle_of_ne n

def smallCircles : Finset Rim := Finset.univ.map ⟨_, s.smallCircle_injective⟩

theorem apart : (s.smallCircles : Set Rim).Pairwise Rim.Apart := by
  rw [smallCircles, Finset.coe_map]; rintro _ ⟨a, -, rfl⟩ _ ⟨b, -, rfl⟩ n; exact s.apart_smallCircle_of_ne (ne_of_apply_ne _ n)

theorem near (h : ‖y - s.centre i j‖₊ < pw (c i).depth) : y ∈ A.set g.margin ∧ ∀ k, g.const k + level y (.single (c k) 1 + g.charge k) = g.value i k :=
  g.general fun x m => (norm_far (h.trans_le (s.general i j x m ▸ le_sup_right))).trans (s.general i j x m)

theorem centre_mem (i j) : s.centre i j ∈ A.set g.margin := (s.near (i := i) (j := j) (by simp)).1

theorem holds : ∀ r ∈ s.smallCircles, A.Holds g.margin r := Finset.forall_mem_map.2 fun a _ => by
  obtain ⟨y, e⟩ := Grids.exists_place (s.rim a.1 a.2) (t := 1) (by simp)
  have d : ‖y - s.centre a.1.1 a.2‖₊ = pw (s.rim a.1 a.2).depth := eq_of_div_eq_one ((Grids.nnnorm_place (s.rim a.1 a.2) y).symm.trans (by simp [e]))
  have h := s.centre_mem a.1.1 a.2
  exact ⟨max_le ((nnnorm_swap ..).trans_le h.1) (d.ge.trans (by simpa using nn_sub_le (s.near (d.trans_lt (s.radius_lt ..))).1.1 h.1)),
    fun x m => le_sup_of_le_left ((h.2 x m).trans_eq (nnnorm_swap ..))⟩

theorem not_misses (p j) : ¬A.Misses (s.rim p j) := fun h => by simpa [rim] using h _ (set_anti A g.pos.le (s.centre_mem p.1 j))

def charge : Rim →₀ ℝ := ∑ i, g.hi u i • g.charge i + ∑ a : _ × _, .single (s.rim a.1 a.2) (g.mass u a.1 / s.M)

theorem flat_eq_zero {r} (h : ¬A.Misses r) (i) : g.charge i r = 0 := (Finsupp.mem_supported' ..).1 (g.misses i) r h

theorem mass_smallCircle_eq_div (p j) : s.charge u (s.rim p j) = g.mass u p / s.M := by
  classical
  have (a : _ × _) : s.rim a.1 a.2 = s.rim p j ↔ a = (p, j) := s.smallCircle_injective.eq_iff (b := (p, j))
  simp [charge, flat_eq_zero (s.not_misses p j), Finsupp.single_apply, this]

theorem charge_support {r} (h : s.charge u r ≠ 0) : r ∈ s.smallCircles ∨ A.Misses r := by
  contrapose! h
  have (a : _ × _) : s.rim a.1 a.2 ≠ r := fun e => h.1 (Finset.mem_map.2 ⟨a, by simp, e⟩)
  simp [charge, flat_eq_zero h.2, this]

def weight (y : Roots ℂ_[ℓ]) : ℝ := ∑ i, g.hi u i * g.const i + level y (s.charge u)

theorem weight_eq (y) : s.weight u y = ∑ i, g.hi u i * (g.const i + level y (.single (c i) 1 + g.charge i)) +
    ∑ i, ∑ j, ∑ p, g.mass u (i, p) / s.M * (lg ((c i).size y) - lg ((s.rim (i, p) j).size y)) := by
  have := s.pos
  simp [weight, charge, Fintype.sum_prod_type, Finset.sum_add_distrib, ← Finset.mul_sum, Geometry.mass]; field_simp; ring

theorem size_eq (i j y) : (c i).size y = max ‖y - s.centre i j‖₊ (pw (c i).depth) := by
  rw [Rim.size, nnnorm_swap y, nnnorm_swap y]; exact (max_near (by simp [s.general i j _ (g.mem i), Rim.size])).symm

theorem size_far (h : pw (c i).depth ≤ ‖y - s.centre i j‖₊) (p) : (s.rim (i, p) j).size y = (c i).size y := by
  rw [s.size_eq i j, max_eq_left h]; exact max_eq_left ((s.radius_lt ..).le.trans h)

theorem eventually_abs_weight_le_near_edges {η : ℝ} (p : 0 < η) : ∀ᶠ μ in 𝓝 0, ∀ s : SmallCircleFamily g, ∀ y ∈ A.set 0 \ A.set μ, |s.weight u y| ≤ η := by
  obtain ⟨ε, o, l⟩ := exists_pos_mul_lt p (∑ i, |g.hi u i|)
  filter_upwards [eventually_all.2 (g.collar · o), eventually_le_nhds g.pos] with μ h le s y m
  have this (i j) := s.size_far (y := y) (i := i) (j := j) (not_lt.1 fun l => m.2 (set_anti A le (s.near l).1))
  simp only [weight_eq, this, sub_self, mul_zero, Finset.sum_const_zero, add_zero]
  grw [Finset.abs_sum_le_sum_abs, ← l, Finset.sum_mul]; gcongr with i; grw [abs_mul, h i y m]

theorem nnnorm_sub_centre_lt_of_mem_annulus (h : y ∈ circleNeighbourhood (s.rim (i, false) j) s.M) : ‖y - s.centre i j‖₊ < pw (c i).depth := h.2.trans_lt (powNeg_lt_powNeg_iff.2 (s.lt_depth (i, false) j))

theorem weight_disc (l : ‖y - s.centre i j‖₊ < pw (c i).depth) :
    s.weight u y = u (i, false) - ∑ p, g.mass u (i, p) / s.M * (lg ((s.rim (i, p) j).size y) + (s.rim (i, false) j).depth) := by
  have this (i' j') (n : ¬(i = i' ∧ j = j')) := s.size_far (y := y) (i := i') (j := j') (by
    rw [norm_far (l.trans_le (not_lt.1 (mt s.far n))), nnnorm_swap]; exact not_lt.1 (mt s.far (by grind)))
  have e : u (i, false) = (g.value *ᵥ g.hi u) i + g.length * g.hi u i := by
    have : g.H *ᵥ g.hi u = fun i => u (i, false) := by rw [Geometry.hi, mulVec_mulVec, g.inverse.1, one_mulVec]
    simpa [Geometry.H, add_mulVec] using congrFun this.symm i
  have M : (0 : ℝ) < s.M := Nat.cast_pos.2 s.pos
  rw [weight_eq, add_comm, Fintype.sum_eq_single i fun k n => by simp [this k _ (n ·.1.symm)], Fintype.sum_eq_single j fun k n => by simp [this i k (n ·.2.symm)],
    s.size_eq i j, max_eq_right l.le]
  simp only [(s.near l).2, e, show (s.rim (i, false) j).depth = (c i).depth + g.length * s.M by simp [rim]]
  simp [Geometry.mass, mulVec, dotProduct]; field_simp; ring

theorem weight_of_mem_annulus (h : y ∈ circleNeighbourhood (s.rim (i, false) j) s.M) :
    s.weight u y = u (i, false) + corner (Geometry.lo u i) (g.hi u i) (inward (s.rim (i, false) j) y / s.M) := by
  have size (p) : (s.rim (i, p) j).size y = pw ((s.rim (i, false) j).depth + min (inward (s.rim (i, false) j) y) (p.toNat * s.M)) := by
    rw [add_min, pw_strictAnti.antitone.map_min, ← nnnorm_sub_centre_of_mem_annulus h]; simp [Rim.size, rim, add_mul, add_assoc]
  rw [s.weight_disc u (s.nnnorm_sub_centre_lt_of_mem_annulus h), corner, ← zero_div (s.M : ℝ), min_div_div_right s.M.cast_nonneg]
  simp [size, Geometry.mass, min_eq_left (abs_le.1 (abs_inward h)).2]; ring

theorem weight_on_smallCircle {p} (h : ‖y - s.centre i j‖₊ = pw (s.rim (i, p) j).depth) : s.weight u y = u (i, p) := by
  have e : inward (s.rim (i, false) j) y = p.toNat * s.M := by simp [inward, rim, h]; ring
  rw [s.weight_of_mem_annulus u (i := i) (j := j) (by cases p <;> simp [circleNeighbourhood, rim, h, add_mul, add_assoc]), e]
  cases p <;> simp [corner, s.pos.ne', Geometry.lo]

def kind (p : Fin 2 × Bool) : Finset Rim := Finset.univ.map ⟨s.rim p, s.smallCircle_injective.comp (Prod.mk_right_injective p)⟩

@[simp] theorem card_kind (p) : (s.kind p).card = s.M := by simp [kind]
theorem smallCircle_mem (p j) : s.rim p j ∈ s.smallCircles := Finset.mem_map.2 ⟨(p, j), by simp, rfl⟩
@[simp] theorem smallCircle_mem_kind_iff {p q} : s.rim p j ∈ s.kind q ↔ p = q :=
  ⟨fun h => let ⟨k, _, e⟩ := Finset.mem_map.1 h; congrArg Prod.fst (s.smallCircle_injective (a₁ := (p, j)) (a₂ := (q, k)) e.symm), fun e => Finset.mem_map.2 ⟨j, by simp, e ▸ rfl⟩⟩

end SmallCircleFamily
end SteinbergForms.Filling.Stokes

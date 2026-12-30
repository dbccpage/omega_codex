import Gln.GaussianModel.SteinbergForms.Deformation.Tubes.DescribingTubes
import Gln.GaussianModel.SteinbergForms.Deformation.Shells.Defs

noncomputable section

namespace SteinbergForms.Deform.Tube

open SteinbergRankThree.Half SteinbergRankThree.Half.Coef Filter Topology Abelian Pair MvPowerSeries
open scoped NNReal

section

variable [SteinbergRankThree.Datum] {𝕜 𝕜' : Coef} {ι V : Type} [Fintype ι] [Fintype V]

theorem eventually_polys {f : MvPowerSeries ι Cl} {r B : ℝ≥0} (a : f ∈ analytic ι) (o : f ∈ Over ι 𝕜) (l : r < 1) (p : 0 < B) :
    ∀ᶠ D in atTop, ∃ g ∈ polys ι 𝕜 D, constantCoeff g = constantCoeff f ∧ ∀ x, ‖x‖₊ ≤ r → ‖ev g x - ev f x‖₊ ≤ B := by
  filter_upwards [(eventually_all_finite (eventually_coeff_le a l p)).2 fun d _ => eventually_ge_atTop d.degree] with D h
  let g : MvPowerSeries ι Cl := fun d => if d.degree ≤ D then coeff d f else 0
  have e (d) : coeff d g = if d.degree ≤ D then coeff d f else 0 := rfl
  have m : g ∈ polys ι 𝕜 D := ⟨fun d => by rw [e]; split; exacts [o d, zero_mem _], fun d l => by simp [e, l.not_ge]⟩
  refine ⟨g, m, (e 0).trans (by simp), fun x k => ev_sub (analytic_of_bdd (bdd_of_polys m)) a (k.trans_lt l) ▸ GaussLe.ev_le (fun d => ?_) k⟩
  rw [map_sub, e]; split_ifs with n; exacts [by simp, by simpa using mt (h d) n]

variable (𝕜 ι V) in
structure Pencil where
  κ : Type
  [fintype : Fintype κ]
  u : κ → MvPowerSeries ι Cl
  x : ι → κ
  y : ι → Option V → κ
  (C M : ℕ)
  poly (j : κ) : ∃ δ, u j ∈ polys ι 𝕜 δ
  u_x (i : ι) : u (x i) = X i
  small (i : ι) : (ℓ : Cl)⁻¹ • X i ^ M ∈ Set.range u

attribute [instance] Pencil.fintype

namespace Pencil

variable (L : Pencil 𝕜 ι V) (ζ : V → Cl)

def T (b : ι) : MvPowerSeries ι Cl := ((ℓ : Cl) ^ L.C)⁻¹ • (L.u (L.y b none) + ∑ v, ζ v • L.u (L.y b v))

abbrev tube (𝕜' : Coef) : Tub 𝕜' ι := join (ring 𝕜' (.range L.u)) (L.T ζ)

def points : Set (ι → Cl) := pts (.range (L.T ζ) ∪ .range L.u)

def Good : Prop := ∃ c < 1, ∀ x ∈ L.points ζ, ∀ j, ‖ev (L.u j) x‖₊ ≤ c

theorem u_bdd (j) : L.u j ∈ bdd ι 𝕜 := (L.poly j).elim fun _ => bdd_of_polys

variable {ζ}

theorem lt_one {x} (h : ∀ j, ‖ev (L.u j) x‖₊ ≤ 1) : ‖x‖₊ < 1 :=
  (pi_nnnorm_lt_iff one_pos).2 fun i => (lt_one_of_small (M := L.M) (fun i => (L.small i).elim fun j e => e ▸ h j) i).2

theorem mem_points {x} : x ∈ L.points ζ ↔ (∀ b, ‖ev (L.T ζ b) x‖₊ ≤ 1) ∧ ∀ j, ‖ev (L.u j) x‖₊ ≤ 1 := by
  simpa [points, pts, or_imp, forall_and] using fun _ => L.lt_one

theorem ev_T {x} (l : ‖x‖₊ < 1) (b) : ev (L.T ζ b) x = ((ℓ : Cl) ^ L.C)⁻¹ * (ev (L.u (L.y b none)) x + ∑ v, ζ v * ev (L.u (L.y b v)) x) := by
  have a (j) := analytic_of_bdd (L.u_bdd j)
  have s (v : V) (_ : v ∈ Finset.univ) := Subalgebra.smul_mem _ (a (L.y b v)) (ζ v)
  simp only [T, ev_smul, ev_add (a _) (sum_mem s) l, ev_sum s l]

variable (l : 𝕜 ≤ 𝕜') (m : ∀ v, ζ v ∈ 𝕜')

include l m

theorem gens_bdd : ∀ f ∈ Set.range (L.T ζ) ∪ .range L.u, f ∈ bdd ι 𝕜' := by
  have (j : L.κ) := bdd_mono l (L.u_bdd j)
  rintro _ (⟨b, rfl⟩ | ⟨j, rfl⟩)
  exacts [smul_mem_frac (inv_mem (pow_mem (natCast_mem ..) _)) (add_mem (this _) (sum_mem fun v _ => smul_mem_frac (m v) (this _))), this j]

theorem points_tube : (L.tube ζ 𝕜').points = L.points ζ := by rw [points, ← pts_ring (L.gens_bdd l m), ring_union]

theorem isTube (g : L.Good ζ) : (L.tube ζ 𝕜').IsTube := by
  obtain ⟨c, p, g⟩ := g
  obtain ⟨M, b⟩ := NNReal.exists_pow_lt_of_lt_one (inv_pos.2 ell_pos) p
  exact isTube_join (M := M) (fun i => ⟨_, L.u_x i⟩) ⟨⟨_, (Set.finite_range _).union (Set.finite_range _), ring_union ..⟩,
    (ring_union ..).ge.trans (ring_le (L.gens_bdd l m) le_frac), _, fun i => Algebra.mem_sup_right (subset_ring (L.small i))⟩
    fun j x n => by grw [g x (L.points_tube l m ▸ n), b]

end Pencil

end

variable [Datum] {ι : Type} [Fintype ι] [DecidableEq ι]

variable (ι) in
structure Setting where
  {block : ι → Option (Fin 2)}
  {q : ℕ}
  {φ log : Germ ι ι Cl}
  {Lifts : Γ → ℕ → Germ ι ι Cl → Prop}
  tubes : Tubes block q φ log Lifts
  (R P : ℕ)
  le : (ℓ : ℝ≥0)⁻¹ ^ P ≤ tubes.radius R

namespace Setting

variable (S : Setting ι) {k : ℕ} {h : LocalGL₂} {z : Hs₂} {x : ι → Cl}

def coords (k : ℕ) (h : LocalGL₂) (z : Hs₂) (x : ι → Cl) (b : ι) : Cl := ((ℓ : Cl) ^ S.P)⁻¹ * ev (S.tubes.eqn k h z b) x

def set (k : ℕ) (h : LocalGL₂) (z : Hs₂) : Set (ι → Cl) := S.tubes.tube k h z fun _ => (ℓ : ℝ≥0)⁻¹ ^ S.P

theorem nnnorm_div_le {a : Cl} {P : ℕ} {r : ℝ≥0} : ‖((ℓ : Cl) ^ P)⁻¹ * a‖₊ ≤ r ↔ ‖a‖₊ ≤ (ℓ : ℝ≥0)⁻¹ ^ P * r := by
  rw [nnnorm_mul, nnnorm_inv, nnnorm_pow, nnnorm_ell, inv_mul_le_iff₀ (pow_pos (inv_pos.2 ell_pos) _)]

theorem mem_set : x ∈ S.set k h z ↔ x ∈ S.tubes.inner k (h • z) ∧ ∀ b, ‖S.coords k h z x b‖₊ ≤ 1 := by simp only [coords, nnnorm_div_le, mul_one]; rfl

theorem eqn_analytic (k h z b) : S.tubes.eqn k h z b ∈ analytic ι :=
  add_mem (S.tubes.const_analytic ..) (sum_mem fun _ _ => Subalgebra.smul_mem _ (S.tubes.slope_analytic ..) _)

theorem ev_eqn (l : ‖x‖₊ < 1) (b) : ev (S.tubes.eqn k h z b) x = ev (S.tubes.const k h b) x + ∑ v, coord z v * ev (S.tubes.slope k h b v) x := by
  have s (v) (_ : v ∈ Finset.univ) := Subalgebra.smul_mem _ (S.tubes.slope_analytic k h b v) (coord z v)
  simp only [Equations.eqn, ev_add (S.tubes.const_analytic ..) (sum_mem s) l, ev_sum s l, ev_smul]

theorem mem_set_of_selects {c u} (s : S.tubes.Selects S.R k h z c u) (l : c < 1) :
    x ∈ S.set k h z ↔ (∀ p ∈ u, ‖p.eval x‖₊ ≤ 1) ∧ ∀ b, ‖S.coords k h z x b‖₊ ≤ 1 :=
  ⟨fun m => ⟨fun p n => (s.le x ⟨m.1, fun b => (m.2 b).trans S.le⟩ p n).trans l.le, (S.mem_set.1 m).2⟩,
    fun m => S.mem_set.2 ⟨s.mem x m.1 fun b => (nnnorm_div_le.1 (m.2 b)).trans ((mul_one _).trans_le S.le), m.2⟩⟩

structure Serves (L : Pencil S.tubes.field ι (Var Hs₂)) (k : ℕ) (h : LocalGL₂) (z : Hs₂) : Prop where
  good : L.Good ((ℓ : Cl) ^ S.R • coord z)
  points : L.points ((ℓ : Cl) ^ S.R • coord z) = S.set k h z
  near : ∀ x ∈ S.set k h z, ∀ b, ‖ev (L.T ((ℓ : Cl) ^ S.R • coord z) b) x - S.coords k h z x b‖₊ ≤ (ℓ : ℝ≥0)⁻¹ ^ k

variable {S} in
theorem Serves.describes {L 𝕜} (s : S.Serves L k h z) (l : S.tubes.field ≤ 𝕜) (m : 𝕜.Has z) :
    Describes (L.tube ((ℓ : Cl) ^ S.R • coord z) 𝕜) (S.set k h z) (S.coords k h z) k :=
  have n (v) := mul_mem (pow_mem (natCast_mem 𝕜 ℓ) S.R) (m v)
  ⟨L.isTube l n s.good, (L.points_tube l n).trans s.points, s.near⟩

theorem exists_pencil : ∃ δ > 0, ∀ h, IsFrame S.R h → ∀ᶠ k in atTop, ∃ D > 0, ∀ z₀ ∈ region Hs₂ S.R, ∃ L : Pencil S.tubes.field ι (Var Hs₂),
    (∀ b v, L.u (L.y b v) ∈ polys ι S.tubes.field D ∧ constantCoeff (L.u (L.y b v)) = 0) ∧ ∀ z ∈ patch S.R δ z₀, S.Serves L k h z := by
  obtain ⟨δ, p, H⟩ := S.tubes.locally
  obtain ⟨B, H⟩ := H S.R
  obtain ⟨C, le⟩ := (eventually_mul_le (max 1 B) one_half_pos).exists
  refine ⟨δ, p, fun h f => (H h f).mono fun k ⟨M, _, H⟩ => ?_⟩
  have := nhdsLT_neBot_of_exists_lt ⟨_, zero_lt_one' ℝ≥0⟩
  obtain ⟨r, lt, rM⟩ := (((continuous_pow M).tendsto' (1 : ℝ≥0) 1 (one_pow _)).eventually_const_lt (inv_lt_one_of_one_lt₀ one_lt_ell)).exists_lt
  let f (b) (v : Option (Var Hs₂)) := v.elim (S.tubes.const k h b) (S.tubes.slope k h b)
  obtain ⟨D, pos, G⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun b => eventually_all.2 fun v => eventually_polys (f := f b v) (𝕜 := S.tubes.field)
    (v.rec (S.tubes.const_analytic ..) (S.tubes.slope_analytic k h b)) (v.rec (S.tubes.const_mem _ _ _) (S.tubes.slope_mem k h b)) lt
    (pow_pos (inv_pos.2 ell_pos) (S.R + (S.P + k))))).exists
  choose g poly zero near using G
  refine ⟨D, pos, fun z₀ m => ?_⟩
  obtain ⟨c, c₁, u, sm, mem, bound, sel⟩ := H z₀ m
  let y (b) (v : Option (Var Hs₂)) := (ℓ : Cl) ^ (C + v.elim S.R 0) • g b v
  have Y (b v) : y b v ∈ polys ι S.tubes.field D := smul_mem_polys (pow_mem (natCast_mem ..) _) (poly b v)
  let L : Pencil S.tubes.field ι (Var Hs₂) := ⟨u ⊕ ι ⊕ ι × Option (Var Hs₂), Sum.elim (·.1) (Sum.elim X y.uncurry), fun i => .inr (.inl i), fun b v => .inr (.inr (b, v)),
    C + S.R + S.P, M, Sum.rec (fun p => ⟨_, coe_mem_polys (mem _ p.2)⟩) (Sum.rec (fun i => ⟨_, X_mem_polys i⟩) fun _ => ⟨_, Y ..⟩), fun _ => rfl,
    fun i => ⟨.inl ⟨_, sm i⟩, by simp⟩⟩
  refine ⟨L, fun b v => ⟨Y b v, by cases v <;> simp [L, y, zero, f, S.tubes.const_zero, S.tubes.slope_zero]⟩, fun z m => ?_⟩
  have s := sel z m.1 m.2
  have small {x} (a : ∀ p ∈ u, ‖p.eval x‖₊ ≤ 1) : ‖x‖₊ ≤ r := pi_nnnorm_le_iff.2 fun i =>
    (lt_of_pow_lt_pow_left' M ((lt_one_of_small (fun i => by simpa only [← ev_coe, MvPolynomial.coe_smul, MvPolynomial.coe_pow, MvPolynomial.coe_X] using a _ (sm i)) i).1.trans_lt rM)).le
  have N {x} (l : ‖x‖₊ ≤ r) (b) : ‖ev (L.T ((ℓ : Cl) ^ S.R • coord z) b) x - S.coords k h z x b‖₊ ≤ (ℓ : ℝ≥0)⁻¹ ^ k := by
    have := ell_ne
    have e : ev (L.T ((ℓ : Cl) ^ S.R • coord z) b) x = ((ℓ : Cl) ^ S.P)⁻¹ * (ev (g b none) x + ∑ v, coord z v * ev (g b (some v)) x) := by
      simp only [L.ev_T (l.trans_lt lt), mul_add, Finset.mul_sum]; congr! 1; swap; congr! 1
      all_goals simp [L, y, pow_add]; field_simp
    rw [e, coords, S.ev_eqn (l.trans_lt lt), ← mul_sub, nnnorm_div_le, add_sub_add_comm, ← Finset.sum_sub_distrib, ← pow_add]
    refine (IsUltrametricDist.nnnorm_add_le_max ..).trans (max_le ((near b none x l).trans (small_anti le_add_self)) (IsUltrametricDist.nnnorm_sum_le_of_forall_le fun v _ => ?_))
    rw [← mul_sub, nnnorm_mul]
    exact (mul_le_mul' (m.1.1 v) (near b (some v) x l)).trans (by rw [pow_add, inv_pow, mul_inv_cancel_left₀ (pow_pos ell_pos _).ne'])
  have U {x} (m : x ∈ S.set k h z) (j) : ‖ev (L.u j) x‖₊ ≤ max c (max r (1 / 2)) := by
    have a := ((S.mem_set_of_selects s c₁).1 m).1
    obtain p | i | ⟨b, v⟩ := j
    · exact le_max_of_le_left (by simpa [L] using s.le x ⟨m.1, fun b => (m.2 b).trans S.le⟩ p p.2)
    · exact le_max_of_le_right (le_max_of_le_left (by simpa [L] using pi_nnnorm_le_iff.1 (small a) i))
    refine le_max_of_le_right (le_max_of_le_right (le_trans ?_ le))
    simp only [L, Sum.elim_inr, Function.uncurry, y, ev_smul, nnnorm_mul, nnnorm_pow, nnnorm_ell]
    exact mul_le_mul' (small_anti le_self_add) (nnnorm_le_of_sub (le_max_of_le_left ((near b v x (small a)).trans (small_anti (Nat.zero_le _))))
      (le_max_of_le_right (v.rec (bound x a b).1 (bound x a b).2)))
  have one := max_lt c₁ (max_lt lt one_half_lt_one)
  have P : L.points ((ℓ : Cl) ^ S.R • coord z) = S.set k h z := Set.ext fun x => L.mem_points.trans ⟨fun m =>
    have a (p) (n : p ∈ u) : ‖p.eval x‖₊ ≤ 1 := ev_coe p x ▸ m.2 (.inl ⟨p, n⟩)
    (S.mem_set_of_selects s c₁).2 ⟨a, fun b => nnnorm_le_of_sub (near_symm ((N (small a) b).trans (small_anti k.zero_le))) (m.1 b)⟩, fun m =>
    have a := (S.mem_set_of_selects s c₁).1 m
    ⟨fun b => nnnorm_le_of_sub ((N (small a.1) b).trans (small_anti k.zero_le)) (a.2 b), fun j => (U m j).trans one.le⟩⟩
  exact ⟨⟨_, one, fun x m => U (P ▸ m)⟩, P, fun x m => N (small ((S.mem_set_of_selects s c₁).1 m).1)⟩

end Setting

end SteinbergForms.Deform.Tube

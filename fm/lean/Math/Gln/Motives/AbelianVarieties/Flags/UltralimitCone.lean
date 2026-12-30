import Gln.Motives.AbelianVarieties.Flags.MetricUltralimits
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace AbelianMotives.Flags
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BigOperators NNReal

universe u v
variable {L M N : Type*} [CompleteLattice L] [GaussianFoundations.RankLattice L] [CompleteSpace L] [CompleteLattice M] [GaussianFoundations.RankLattice M] [CompleteSpace M] [CompleteLattice N] [GaussianFoundations.RankLattice N] [CompleteSpace N] {a b c d s t : ℝ}

namespace U
class Ops (X : Type*) extends MetricSpace X, Zero X where
  cadd : X → X → X
  dil : ℝ → X → X
export Ops (cadd dil)
def size {X : Type*} [Ops X] (x : X) : ℝ := dist x 0
def pair {X : Type*} [Ops X] (x y : X) : ℝ := (size x ^ 2 + size y ^ 2 - dist x y ^ 2) / 2
class Cone (X : Type*) extends Ops X where
  coneAdd_comm₂ (x y : X) : cadd x y = cadd y x
  coneAdd_zero₂ (x : X) : cadd x 0 = x
  dist_coneAdd_le₂ (x y x' y' : X) : dist (cadd x y) (cadd x' y') ≤ dist x x' + dist y y'
  dil_nonpos {t : ℝ} (h : t ≤ 0) (x : X) : dil t x = 0
  dil_one (x : X) : dil 1 x = x
  dil_zero (t : ℝ) : dil t (0 : X) = 0
  dil_dil {s t : ℝ} (h : 0 ≤ s) (k : 0 ≤ t) (x : X) : dil s (dil t x) = dil (s * t) x
  dil_add {s t : ℝ} (h : 0 ≤ s) (k : 0 ≤ t) (x : X) : dil (s + t) x = cadd (dil s x) (dil t x)
  size_dil {t : ℝ} (h : 0 ≤ t) (x : X) : size (dil t x) = t * size x
  pair_dil_left {t : ℝ} (h : 0 ≤ t) (x y : X) : pair (dil t x) y = t * pair x y
  pair_coneAdd₂ (x y z : X) : pair x z + pair y z ≤ pair (cadd x y) z
  size_sq_coneAdd (x y : X) : size (cadd x y) ^ 2 = size x ^ 2 + size y ^ 2 + 2 * pair x y
  pair_coneAdd_left (x y : X) : pair (cadd x y) x = size x ^ 2 + pair x y
export Cone (coneAdd_comm₂ coneAdd_zero₂ dist_coneAdd_le₂ dil_nonpos dil_one dil_zero dil_dil dil_add size_dil pair_dil_left pair_coneAdd₂ size_sq_coneAdd
  pair_coneAdd_left)
class AxialCone (X : Type*) extends Cone X where
  len : X → ℝ
  len_coneAdd (x y : X) : len (cadd x y) = len x + len y
  len_dil {t : ℝ} (h : 0 ≤ t) (x : X) : len (dil t x) = t * len x
  continuous_len : Continuous len
export AxialCone (len len_coneAdd len_dil continuous_len)
attribute [simp] coneAdd_zero₂ dil_one dil_zero len_coneAdd

variable {X : Type*} [Cone X] (x y : X)
@[simp] theorem zero_coneAdd₂ : cadd 0 x = x :=
  (Cone.coneAdd_comm₂ 0 x).trans (Cone.coneAdd_zero₂ x)
@[simp] theorem dil_zero_left : dil 0 x = 0 :=
  Cone.dil_nonpos le_rfl x
theorem coneAdd_self : cadd x x = dil 2 x := by
  have e := Cone.dil_add zero_le_one zero_le_one x
  rw [Cone.dil_one, one_add_one_eq_two] at e
  exact e.symm
theorem inv_dil_dil (h : 0 < s) (x : X) : dil s⁻¹ (dil s x) = x := by
  rw [Cone.dil_dil (inv_nonneg.2 h.le) h.le, inv_mul_cancel₀ h.ne', Cone.dil_one]
theorem pair_eq : pair x y = (size x ^ 2 + size y ^ 2 - dist x y ^ 2) / 2 := rfl
theorem dist_origin : dist x 0 = size x := rfl
theorem size_nonneg : 0 ≤ size x := dist_nonneg
theorem pair_comm : pair x y = pair y x := by
  unfold U.pair
  rw [dist_comm y x]
  ring
@[simp] theorem pair_self : pair x x = size x ^ 2 := by
  unfold U.pair
  rw [dist_self x]
  ring
@[simp] theorem size_zero : size (0 : X) = 0 := dist_self _
@[simp] theorem pair_zero_right : pair x 0 = 0 := by
  unfold U.pair U.size
  rw [dist_self (0 : X)]
  ring
@[simp] theorem pair_zero_left : pair 0 x = 0 :=
  (U.pair_comm 0 x).trans (U.pair_zero_right x)
theorem size_eq_zero {x : X} : size x = 0 ↔ x = 0 := dist_eq_zero
theorem pair_dil_right (h : 0 ≤ t) (x y : X) : pair x (dil t y) = t * pair x y := by
  have e := Cone.pair_dil_left h y x
  rwa [U.pair_comm _ x, U.pair_comm y x] at e
theorem pair_coneAdd_right : pair (cadd x y) y = pair x y + size y ^ 2 := by
  have e := Cone.pair_coneAdd_left y x
  rw [Cone.coneAdd_comm₂ y x, U.pair_comm y x] at e
  linarith
theorem dist_sq_eq : dist x y ^ 2 = size x ^ 2 + size y ^ 2 - 2 * pair x y := by
  unfold U.pair
  ring
theorem eq_coneAdd {w y z : X} (h : size w ^ 2 + (size y ^ 2 + 2 * pair y z + size z ^ 2) ≤ 2 * (pair y w + pair z w)) : w = cadd y z := by
  have e := U.dist_sq_eq (cadd y z) w
  have l := Cone.pair_coneAdd₂ y z w
  have n := Cone.size_sq_coneAdd y z
  have o : dist (cadd y z) w ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  exact (eq_of_dist_eq_zero (pow_eq_zero_iff two_ne_zero |>.1 o)).symm
theorem dist_dil (h : 0 ≤ t) (x y : X) : dist (dil t x) (dil t y) = t * dist x y := by
  refine (sq_eq_sq₀ dist_nonneg (mul_nonneg h dist_nonneg)).1 ?_
  rw [mul_pow, U.dist_sq_eq, U.dist_sq_eq, Cone.size_dil h, Cone.size_dil h, Cone.pair_dil_left h, U.pair_dil_right h]
  ring
theorem continuous_coneAdd : Continuous (Function.uncurry (cadd : X → X → X)) := by
  refine (LipschitzWith.of_dist_le' (K := 2) fun p q => (Cone.dist_coneAdd_le₂ p.1 p.2 q.1 q.2).trans ?_).continuous
  rw [Prod.dist_eq, two_mul]
  exact add_le_add (le_max_left _ _) (le_max_right _ _)
@[simp] theorem len_zero {X : Type*} [AxialCone X] : len (0 : X) = 0 := by
  have e := AxialCone.len_dil le_rfl (0 : X)
  rwa [Cone.dil_zero, zero_mul] at e
section
variable {T : Type*} [TopologicalSpace T] {f g : T → X}
@[fun_prop] theorem continuous_cadd' (h : Continuous f) (k : Continuous g) : Continuous fun t => cadd (f t) (g t) :=
  U.continuous_coneAdd.comp (h.prodMk k)
@[fun_prop] theorem continuous_dil (c : ℝ) (h : Continuous f) : Continuous fun t => dil c (f t) := by
  rcases le_total c 0 with l | l
  · simp only [Cone.dil_nonpos l]
    exact continuous_const
  · exact (LipschitzWith.of_dist_le' (K := c) fun p q => (U.dist_dil l p q).le).continuous.comp h
@[fun_prop] theorem continuous_size (h : Continuous f) : Continuous fun t => size (f t) := h.dist continuous_const
@[fun_prop] theorem continuous_pair (h : Continuous f) (k : Continuous g) : Continuous fun t => pair (f t) (g t) :=
  ((((U.continuous_size h).pow 2).add ((U.continuous_size k).pow 2)).sub ((h.dist k).pow 2)).div_const 2
end

variable {J : Type} {𝒱 : Ultrafilter J} {K : J → Type u} [∀ j, CompleteLattice (K j)] [∀ j, GaussianFoundations.RankLattice (K j)] [∀ j, CompleteSpace (K j)]
instance : Ops (Ultra 𝒱 fun j => GaussianFoundations.Flag (K j)) where
  cadd p q := MetricUltralimit₃.point _ _ fun j => (p.rep j + q.rep j)
  dil c p := MetricUltralimit₃.point _ _ fun j => ((c : ℝ) • p.rep j)
end U

namespace MetricUltralimit₃.Lim
variable {J : Type} {𝒱 : Ultrafilter J} {K : J → Type u} [∀ j, CompleteLattice (K j)] [∀ j, GaussianFoundations.RankLattice (K j)] [∀ j, CompleteSpace (K j)] {y z : ∀ j, GaussianFoundations.Flag (K j)} {p q : Ultra 𝒱 fun j => GaussianFoundations.Flag (K j)}
protected theorem size (h : Lim y p) : Tendsto (fun j => ‖y j‖) 𝒱 (𝓝 (U.size p)) :=
  (h.dist lim_zero).congr fun _ => FiniteCoverTheory.Flags.dist_origin _
protected theorem pair (h : Lim y p) (k : Lim z q) : Tendsto (fun j => GaussianFoundations.Flag.pair (y j) (z j)) 𝒱 (𝓝 (U.pair p q)) :=
  ((((h.size.pow 2).add (k.size.pow 2)).sub ((h.dist k).pow 2)).div_const 2).congr fun _ => (FiniteCoverTheory.Flags.pair_eq ..).symm
protected theorem cadd (h : Lim y p) (k : Lim z q) : Lim (fun j => (y j + z j)) (U.cadd p q) := by
  have n : Near 𝒱 fun j => p.rep j + q.rep j :=
    .of_le_lim p.lim_rep q.lim_rep.size (.of_forall fun _ => (FiniteCoverTheory.Flags.dist_add_left_eq_norm ..).le)
  refine n.lim_point.of_close (squeeze_zero (fun _ => dist_nonneg) (fun _ => FiniteCoverTheory.Flags.dist_coneAdd_le₂ ..) ?_)
  simpa using (h.close p.lim_rep).add (k.close q.lim_rep)
theorem dilConst (h : Lim y p) (c : ℝ) : Lim (fun j => ((c : ℝ) • y j)) (U.dil c p) := by
  have n : Near 𝒱 fun j => c • p.rep j := .of_le_lim lim_zero ((p.lim_rep.dist lim_zero).const_mul (max c 0))
    (.of_forall fun _ => by rw [← FiniteCoverTheory.Flags.dist_dil_all, GaussianFoundations.Flag.smul_zero])
  refine n.lim_point.of_close ?_
  simpa only [FiniteCoverTheory.Flags.dist_dil_all, mul_zero] using (h.close p.lim_rep).const_mul (max c 0)

theorem _root_.AbelianMotives.Flags.RateBound.lipschitz (𝒱 : Ultrafilter J) (K : J → Type u) [∀ j, CompleteLattice (K j)] [∀ j, GaussianFoundations.RankLattice (K j)] [∀ j, CompleteSpace (K j)]
    [r : RateBound 𝒱 fun j => K j] : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j in 𝒱, ∀ y z : GaussianFoundations.Flag (K j), |GaussianFoundations.Flag.mean y - GaussianFoundations.Flag.mean z| ≤ C * dist y z := by
  obtain ⟨C, l⟩ := r.ex
  refine ⟨√C, Real.sqrt_nonneg C, l.mono fun j u y z => (y.abs_mean_sub_le z).trans ((FiniteCoverTheory.Flags.d1_le y z).trans ?_)⟩
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt u) dist_nonneg

theorem len_rep [RateBound 𝒱 fun j => K j] (h : Lim y p) :
    Tendsto (fun j => GaussianFoundations.Flag.mean (y j)) 𝒱 (𝓝 (limUnder (𝒱 : Filter J) fun j => GaussianFoundations.Flag.mean (p.rep j))) := by
  obtain ⟨C, pos, l⟩ := RateBound.lipschitz 𝒱 K
  obtain ⟨D, n⟩ := p.near_rep
  refine tendsto_of_close (e := fun j => C * dist (p.rep j) (y j)) (tendsto_of_bound (C := C * D) ((l.and n).mono fun j u => ?_))
    (by simpa using (p.lim_rep.close h).const_mul C) (l.mono fun _ u => u ..)
  have v := u.1 (p.rep j) 0
  rw [GaussianFoundations.Flag.mean_zero, sub_zero] at v
  exact v.trans (mul_le_mul_of_nonneg_left u.2 pos)
end MetricUltralimit₃.Lim

namespace U
variable {J : Type} {𝒱 : Ultrafilter J} {K : J → Type u} [∀ j, CompleteLattice (K j)] [∀ j, GaussianFoundations.RankLattice (K j)] [∀ j, CompleteSpace (K j)]
instance : Cone (Ultra 𝒱 fun j => GaussianFoundations.Flag (K j)) where
  coneAdd_comm₂ x y := (x.lim_rep.cadd y.lim_rep).eq (y.lim_rep.cadd x.lim_rep) fun _ => add_comm _ _
  coneAdd_zero₂ x := (x.lim_rep.cadd MetricUltralimit₃.lim_zero).eq x.lim_rep fun _ => add_zero _
  dist_coneAdd_le₂ x y x' y' := le_of_tendsto_of_tendsto' ((x.lim_rep.cadd y.lim_rep).dist (x'.lim_rep.cadd y'.lim_rep))
    ((x.lim_rep.dist x'.lim_rep).add (y.lim_rep.dist y'.lim_rep)) fun _ => FiniteCoverTheory.Flags.dist_coneAdd_le₂ _ _ _ _
  dil_nonpos h x := (x.lim_rep.dilConst _).eq MetricUltralimit₃.lim_zero fun _ => FiniteCoverTheory.Flags.dil_nonpos h _
  dil_one x := (x.lim_rep.dilConst 1).eq x.lim_rep fun _ => GaussianFoundations.Flag.one_smul _
  dil_zero t := (MetricUltralimit₃.lim_zero.dilConst t).eq MetricUltralimit₃.lim_zero fun _ => GaussianFoundations.Flag.smul_zero _
  dil_dil h k x := ((x.lim_rep.dilConst _).dilConst _).eq (x.lim_rep.dilConst _) fun _ => GaussianFoundations.Flag.smul_smul _ h k
  dil_add h k x := (x.lim_rep.dilConst _).eq ((x.lim_rep.dilConst _).cadd (x.lim_rep.dilConst _)) fun _ => GaussianFoundations.Flag.add_smul _ h k
  size_dil h x := MetricUltralimit₃.unique_real (x.lim_rep.dilConst _).size (x.lim_rep.size.const_mul _) fun _ => GaussianFoundations.Flag.norm_smul _ h
  pair_dil_left h x y := MetricUltralimit₃.unique_real ((x.lim_rep.dilConst _).pair y.lim_rep) ((x.lim_rep.pair y.lim_rep).const_mul _)
    fun _ => GaussianFoundations.Flag.pair_smul_left _ _ h
  pair_coneAdd₂ x y z := le_of_tendsto_of_tendsto' ((x.lim_rep.pair z.lim_rep).add (y.lim_rep.pair z.lim_rep))
    ((x.lim_rep.cadd y.lim_rep).pair z.lim_rep) fun _ => GaussianFoundations.Flag.le_pair_add_left _ _ _
  size_sq_coneAdd x y := MetricUltralimit₃.unique_real ((x.lim_rep.cadd y.lim_rep).size.pow 2)
    (((x.lim_rep.size.pow 2).add (y.lim_rep.size.pow 2)).add ((x.lim_rep.pair y.lim_rep).const_mul 2))
    fun _ => (GaussianFoundations.Flag.norm_add_sq _ _).trans (add_right_comm _ _ _)
  pair_coneAdd_left x y := MetricUltralimit₃.unique_real ((x.lim_rep.cadd y.lim_rep).pair x.lim_rep)
    ((x.lim_rep.size.pow 2).add (x.lim_rep.pair y.lim_rep)) fun _ => GaussianFoundations.Flag.pair_add_self _ _
instance [RateBound 𝒱 fun j => K j] : AxialCone (Ultra 𝒱 fun j => GaussianFoundations.Flag (K j)) where
  len p := limUnder (𝒱 : Filter J) fun j => GaussianFoundations.Flag.mean (p.rep j)
  len_coneAdd x y := MetricUltralimit₃.unique_real (x.lim_rep.cadd y.lim_rep).len_rep (x.lim_rep.len_rep.add y.lim_rep.len_rep)
    fun _ => GaussianFoundations.Flag.mean_add _ _
  len_dil h x := MetricUltralimit₃.unique_real (x.lim_rep.dilConst _).len_rep (x.lim_rep.len_rep.const_mul _) fun _ => GaussianFoundations.Flag.mean_smul _ h
  continuous_len := by
    obtain ⟨C, -, l⟩ := RateBound.lipschitz 𝒱 K
    exact (LipschitzWith.of_dist_le' (K := C) fun x y => le_of_tendsto_of_tendsto (x.lim_rep.len_rep.dist y.lim_rep.len_rep)
      ((x.lim_rep.dist y.lim_rep).const_mul C) (l.mono fun j l => l (x.rep j) (y.rep j))).continuous
end U
export U (Cone AxialCone)

namespace MetricUltralimit₃.Lim
variable {J : Type} {𝒱 : Ultrafilter J} {K : J → Type u} [∀ j, CompleteLattice (K j)] [∀ j, GaussianFoundations.RankLattice (K j)] [∀ j, CompleteSpace (K j)] {y z : ∀ j, GaussianFoundations.Flag (K j)} {p q : Ultra 𝒱 fun j => GaussianFoundations.Flag (K j)}
protected theorem len [RateBound 𝒱 fun j => K j] (h : Lim y p) : Tendsto (fun j => GaussianFoundations.Flag.mean (y j)) 𝒱 (𝓝 (U.len p)) := h.len_rep
end MetricUltralimit₃.Lim

end AbelianMotives.Flags

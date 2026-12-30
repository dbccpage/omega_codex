import Gln.GaussianModel.Ramanujan.FormalSchemes.SectionCount.ScalarSections

namespace RamanujanBound.Formal.Count
open TopologicalSpace Filter Topology Space IsLocalRing
open MvPowerSeries (C coeff)
variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] [IsAlgClosed k] {𝔛 : Space k p} {R : Type} [Ring R] [Algebra k R]
local notation "𝔪" => maximalIdeal 𝔛.Series

noncomputable scoped instance (priority := low) : Algebra 𝔛.Series (𝔛.SeriesOver R) := (𝔛.scalar R).toAlgebra' scalar_comm

theorem smul_eq_scalar (φ : 𝔛.Series) (t : 𝔛.SeriesOver R) : φ • t = 𝔛.scalar R φ * t := rfl

scoped instance : SMulCommClass R 𝔛.Series (𝔛.SeriesOver R) := ⟨fun _ _ _ => by simp only [MvPowerSeries.smul_eq_C_mul, mul_smul_comm]⟩

scoped instance : SMulCommClass 𝔛.Series R (𝔛.SeriesOver R) := .symm ..

scoped instance : IsScalarTower R (𝔛.SeriesOver R) (𝔛.SeriesOver R) := ⟨fun _ _ _ => by simp only [MvPowerSeries.smul_eq_C_mul, smul_eq_mul, mul_assoc]⟩

variable (k R) in
noncomputable abbrev base := Module.Free.chooseBasis k R

variable (𝔛) in
noncomputable def slice (i : Module.Free.ChooseBasisIndex k R) : 𝔛.SeriesOver R →ₗ[𝔛.Series] 𝔛.Series where
  toFun t α := (base k R).coord i (t.coeff α)
  map_add' _ _ := funext fun _ => map_add ((base k R).coord i) ..
  map_smul' φ t := MvPowerSeries.ext fun α => by
    refine Eq.trans ?_ (MvPowerSeries.coeff_mul α φ _).symm
    change (base k R).coord i (coeff α (𝔛.scalar R φ * t)) = ∑ a ∈ _, φ.coeff (Prod.fst a) * (base k R).coord i (t.coeff a.2)
    simp [MvPowerSeries.coeff_mul, ← Algebra.smul_def]

@[simp] theorem coeff_slice (i α) (t : 𝔛.SeriesOver R) : (slice 𝔛 i t).coeff α = (base k R).repr (t.coeff α) i := rfl

@[simp] theorem slice_C (i) (r : R) : slice 𝔛 i (C r) = C ((base k R).repr r i) := by
  ext α; by_cases h : α = 0 <;> simp [-MvPowerSeries.coeff_zero_eq_constantCoeff, MvPowerSeries.coeff_C, h]

variable (R) in
noncomputable def idealWithCoefficients (J : Ideal 𝔛.Series) : Submodule 𝔛.Series (𝔛.SeriesOver R) := J • ⊤

variable {J : Ideal 𝔛.Series} {s t : 𝔛.SeriesOver R}

theorem mem_nul_iff_slice_mem : t ∈ idealWithCoefficients R J ↔ ∀ i, slice 𝔛 i t ∈ J := by
  refine ⟨fun h i => by simpa using Submodule.smul_top_le_comap_smul_top J (slice 𝔛 i) h, fun h => ?_⟩
  obtain ⟨c, ar⟩ := Ideal.exists_pow_inf_eq_pow_smul 𝔪 J
  obtain ⟨n, g, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.1 J.fg_of_isNoetherianRing
  have (i : _) : ∃ a : Fin n → 𝔛.Series, ∑ j, a j * g j = slice 𝔛 i t ∧ ∀ j α, (a j).coeff α ≠ 0 → ∃ β, β.degree ≤ α.degree + c ∧ (slice 𝔛 i t).coeff β ≠ 0 := by
    by_cases z : slice 𝔛 i t = 0
    · exact ⟨0, by simp [z]⟩
    obtain ⟨β, z, o⟩ := MvPowerSeries.exists_coeff_ne_zero_and_order (MvPowerSeries.ne_zero_iff_order_finite.1 z)
    have : slice 𝔛 i t ∈ 𝔪 ^ (β.degree - c) • Submodule.span 𝔛.Series (.range g) := by
      obtain l | l := le_total c β.degree
      · refine Submodule.smul_mono le_rfl inf_le_right ((ar _ l).le ⟨?_, h i⟩)
        simpa using mem_maximalIdeal_pow.2 fun α l => MvPowerSeries.coeff_of_lt_order ((Nat.cast_lt.2 l).trans_eq o)
      · simpa [Nat.sub_eq_zero_of_le l] using h i
    obtain ⟨a, m, e⟩ := (Submodule.mem_ideal_smul_span_iff_exists_sum ..).1 this
    refine ⟨a, by simpa [Finsupp.sum_fintype] using e, fun j α y => ⟨β, ?_, z⟩⟩
    have := mt (mem_maximalIdeal_pow.1 (m j) α) y
    omega
  choose a e o using this
  have fin (j α) : (Function.support fun i => (a i j).coeff α).Finite :=
    ((Finsupp.finite_of_degree_le (α.degree + c)).biUnion fun β _ => ((base k R).repr (t.coeff β)).hasFiniteSupport).subset fun i z => by
      simpa using o i j α z
  obtain ⟨E, z⟩ : ∃ E : Fin n → 𝔛.SeriesOver R, ∀ i j, slice 𝔛 i (E j) = a i j :=
    ⟨fun j α => (base k R).repr.symm (.ofSupportFinite _ (fin j α)), fun i j => funext fun α => DFunLike.congr_fun ((base k R).repr.apply_symm_apply _) i⟩
  rw [show t = ∑ j, g j • E j from MvPowerSeries.ext fun α => (base k R).ext_elem fun i =>
    congrArg (coeff α) (show slice 𝔛 i t = slice 𝔛 i (∑ j, g j • E j) by simp [← e, z, mul_comm])]
  exact sum_mem fun j _ => Submodule.smul_mem_smul (Submodule.subset_span ⟨j, rfl⟩) trivial

theorem mul_mem_nul_left (h : t ∈ idealWithCoefficients R J) (s) : s * t ∈ idealWithCoefficients R J := Submodule.smul_top_le_comap_smul_top J (.mulLeft 𝔛.Series s) h

theorem mul_mem_nul_right (h : t ∈ idealWithCoefficients R J) (s) : t * s ∈ idealWithCoefficients R J := Submodule.smul_top_le_comap_smul_top J (.mulRight 𝔛.Series s) h

theorem sub_sum_slice_mem_nul {s : Finset _} (h : ∀ i ∉ s, slice 𝔛 i t ∈ J) : t - ∑ i ∈ s, slice 𝔛 i t • C (base k R i) ∈ idealWithCoefficients R J := by
  classical
  exact mem_nul_iff_slice_mem.2 fun i => by by_cases m : i ∈ s <;> simp [Finsupp.single_apply, m, h]

variable (𝔛 R) in
abbrev Over := 𝔛.Z → 𝔛.SeriesOver R

variable {𝔞 𝔟 : 𝔛.Z → Ideal 𝔛.Series} {e l n : ℤ} {x : 𝔛.Z} {f g : Fn 𝔛} {N : ℕ} {F G : Over 𝔛 R}

variable (R 𝔞) in
def null : Submodule R (Over 𝔛 R) where
  carrier := {F | ∀ y, F y ∈ idealWithCoefficients R (𝔞 y)}
  zero_mem' _ := zero_mem _
  add_mem' a b y := add_mem (a y) (b y)
  smul_mem' r _ a y := by rw [Pi.smul_apply, MvPowerSeries.smul_eq_C_mul]; exact mul_mem_nul_left (a y) _

theorem smul_null (h : F ∈ null R 𝔞) (g : Fn 𝔛) : g • F ∈ null R 𝔞 := fun y => Submodule.smul_mem _ (g y) (h y)

theorem null_smul (h : ∀ y, g y ∈ 𝔞 y) (F : Over 𝔛 R) : g • F ∈ null R 𝔞 := fun y => Submodule.smul_mem_smul (h y) trivial

theorem null_mul (h : F ∈ null R 𝔞) (G) : F * G ∈ null R 𝔞 := fun y => mul_mem_nul_right (h y) _

theorem mul_null (h : F ∈ null R 𝔞) (G) : G * F ∈ null R 𝔞 := fun y => mul_mem_nul_left (h y) _

theorem null_mono (h : 𝔞 ≤ 𝔟) : null R 𝔞 ≤ null R 𝔟 := fun _ m y => Submodule.smul_mono_left (h y) (m y)

theorem exists_sub_smul (h : F ∈ null R fun y => 𝔞 y ⊔ .span {g y}) : ∃ G : Over 𝔛 R, F - g • G ∈ null R 𝔞 := by
  have (y : _) : ∃ t : 𝔛.SeriesOver R, F y - g y • t ∈ idealWithCoefficients R (𝔞 y) := by
    have := h y
    rw [idealWithCoefficients, Submodule.sup_smul, Submodule.ideal_span_singleton_smul] at this
    obtain ⟨a, m, _, ⟨t, -, rfl⟩, e⟩ := Submodule.mem_sup.1 this
    exact ⟨t, by simpa [← e, idealWithCoefficients] using m⟩
  exact Classical.skolem.1 this

noncomputable abbrev part (i : Module.Free.ChooseBasisIndex k R) (F : Over 𝔛 R) : Fn 𝔛 := fun y => slice 𝔛 i (F y)

theorem part_smul (i) (g : Fn 𝔛) (F : Over 𝔛 R) : part i (g • F) = g * part i F := funext fun y => (slice 𝔛 i).map_smul (g y) (F y)

structure Reg (𝔞 : 𝔛.Z → Ideal 𝔛.Series) (x : 𝔛.Z) (n : ℤ) (F : Over 𝔛 R) : Prop where
  mem (i) : part i F ∈ mod 𝔞 x n
  finite : ∀ᶠ z in cofinite ×ˢ 𝓝 x, slice 𝔛 z.1 (F z.2) ∈ 𝔞 z.2

theorem eventually_expand {K : Set 𝔛.Z} (h : ∀ x ∈ K, Reg 𝔞 x n F) :
    ∃ s : Finset _, ∀ y ∈ K, F y - ∑ i ∈ s, slice 𝔛 i (F y) • C (base k R i) ∈ idealWithCoefficients R (𝔞 y) := by
  have := eventually_cofinite.1 (Eventually.curry ((NoetherianSpace.isCompact K).mem_prod_nhdsSet_of_forall fun x m => (h x m).finite))
  exact ⟨this.toFinset, fun y m => sub_sum_slice_mem_nul fun i n => (not_not.1 (mt this.mem_toFinset.2 n)).self_of_nhdsSet y m⟩

namespace Reg

theorem null (h : ∀ᶠ y in 𝓝 x, F y ∈ idealWithCoefficients R (𝔞 y)) : Reg 𝔞 x n F :=
  ⟨fun i => ⟨_, .zero, h.mono fun _ h => sub_mem (zero_mem _) (mem_nul_iff_slice_mem.1 h i)⟩, (h.prod_inr _).mono fun _ h => mem_nul_iff_slice_mem.1 h _⟩

theorem zero : Reg 𝔞 x n (0 : Over 𝔛 R) := null (by simp)

theorem add (a : Reg 𝔞 x n F) (b : Reg 𝔞 x n G) : Reg 𝔞 x n (F + G) :=
  ⟨fun i => by convert add_mem (a.1 i) (b.1 i) using 1; exact funext fun _ => map_add .., (a.2.and b.2).mono fun _ h => by simpa using add_mem h.1 h.2⟩

theorem sum {ι : Type*} {s : Finset ι} {F : ι → Over 𝔛 R} (h : ∀ i, Reg 𝔞 x n (F i)) : Reg 𝔞 x n (∑ i ∈ s, F i) :=
  Finset.sum_induction F _ (fun _ _ => add) zero fun i _ => h i

theorem congr (a : Reg 𝔞 x n G) (h : ∀ᶠ y in 𝓝 x, F y - G y ∈ idealWithCoefficients R (𝔞 y)) : Reg 𝔞 x n F := sub_add_cancel F G ▸ (null (F := F - G) h).add a

theorem tmul (h : f ∈ mod 𝔞 x n) (r : R) : Reg 𝔞 x n fun y => f y • C r where
  mem i := by
    convert Submodule.smul_mem _ ((base k R).repr r i) h using 1
    exact funext fun y => by simp [part, MvPowerSeries.smul_eq_C_mul, mul_comm]
  finite := (((base k R).repr r).support.eventually_cofinite_notMem.prod_inl _).mono fun _ h => by simp [Finsupp.notMem_support_iff.1 h]

theorem const (r : R) : Reg 𝔞 x 0 fun _ => C r := by simpa using tmul (SetLike.one_mem_graded (mod 𝔞 x)) r

theorem mono (a : Reg 𝔞 x n F) (h : 𝔞 ≤ 𝔟) : Reg 𝔟 x n F := ⟨fun i => mod_mono h (a.1 i), a.2.mono fun _ m => h _ m⟩

theorem expand (a : Reg 𝔞 x n F) : ∃ s : Finset _, ∀ᶠ y in 𝓝 x, F y - ∑ i ∈ s, slice 𝔛 i (F y) • C (base k R i) ∈ idealWithCoefficients R (𝔞 y) := by
  obtain ⟨P, f, Q, e, h⟩ := eventually_prod_iff.1 a.2
  exact ⟨(eventually_cofinite.1 f).toFinset, e.mono fun y q => sub_sum_slice_mem_nul fun i n => h (by simpa using n) q⟩

theorem eventually (a : Reg 𝔞 x n F) : ∀ᶠ y in 𝓝 x, Reg 𝔞 y n F := by
  obtain ⟨s, h⟩ := a.expand
  choose g m e using a.1
  filter_upwards [h.eventually_nhds, eventually_all.2 fun i : s => (m i).eventually.and (e i).eventually_nhds] with y h m
  exact (sum (s := s.attach) fun i => tmul ⟨_, m i⟩ (base k R i)).congr (by simpa [← s.sum_attach] using h)

theorem mul (a : Reg 𝔞 x e F) (b : Reg 𝔞 x n G) (d : e + n = l := by first | rfl | (push_cast; ring)) : Reg 𝔞 x l (F * G) := by
  obtain ⟨⟨s, u⟩, t, v⟩ := And.intro a.expand b.expand
  refine (sum (s := s) fun i => sum (s := t) fun j => tmul (mod_mul (a.1 i) (b.1 j) d) (base k R i * base k R j)).congr ((u.and v).mono fun y h => ?_)
  simp only [Finset.sum_apply, Pi.mul_apply, map_mul, part, mul_smul_mul_comm, ← Finset.sum_mul_sum]
  convert add_mem (mul_mem_nul_right h.1 (G y)) (mul_mem_nul_left h.2 (∑ i ∈ s, slice 𝔛 i (F y) • C (base k R i))) using 1
  rw [sub_mul, mul_sub, sub_add_sub_cancel]

theorem div (c : IsCoherent 𝔞) (hg : g ∈ mod 𝔞 x e) (r : ∀ᶠ y in 𝓝 x, ∀ φ, g y * φ ∈ 𝔞 y → φ ∈ 𝔟 y) (h : Reg 𝔞 x (e + n) (g • F)) : Reg 𝔟 x n F :=
  ⟨fun i => c.div hg r (part_smul i g F ▸ h.1 i), (h.2.and (r.prod_inr _)).mono fun _ h => h.2 _ (by simpa using h.1)⟩

theorem vanish (z : N ≠ 0) (hg : g ∈ mod (𝔛.idealAt ^ N) x e) (a : Reg (𝔛.idealAt ^ N) x n F) (h : ∀ y, IsUnit (g y) → F y = 0) :
    ∀ᶠ z : ℕ × _ in atTop ×ˢ 𝓝 x, g z.2 ^ z.1 • F z.2 ∈ idealWithCoefficients R (𝔛.idealAt z.2 ^ N) := by
  obtain ⟨s, v⟩ := a.expand
  filter_upwards [v.prod_inr _, s.eventually_all.2 fun i _ => mod_vanish z hg (a.1 i) fun y u => by simp [part, h y u]] with ⟨m, y⟩ v h
  have v := Submodule.smul_mem _ (g y ^ m) v
  rw [smul_sub, Finset.smul_sum] at v
  exact (Submodule.sub_mem_iff_left _ (sum_mem fun i j => by rw [smul_smul]; exact Submodule.smul_mem_smul (h i j) trivial)).1 v

theorem extend (z : N ≠ 0) (hg : g ∈ mod (𝔛.idealAt ^ N) x e) (a : ∀ᶠ y in 𝓝 x, IsUnit (g y) → Reg (𝔛.idealAt ^ N) y n F) :
    ∃ (m : ℕ) (G : Over 𝔛 R), Reg (𝔛.idealAt ^ N) x (m * e + n) G ∧ ∀ y, IsUnit (g y) → G y = g y ^ m • F y := by
  classical
  obtain ⟨s, v⟩ := eventually_expand (K := {y | Reg (𝔛.idealAt ^ N) y n F}) fun _ h => h
  obtain ⟨m, h⟩ := (eventually_all.2 fun i : s => mod_extend z hg (a.mono fun _ h u => (h u).1 i)).exists
  choose h mh eq using h
  refine ⟨m, fun y => if IsUnit (g y) then g y ^ m • F y else ∑ i, h i y • C (base k R i),
    (sum (s := .univ) fun i => tmul (mh i) (base k R i)).congr (a.mono fun y r => ?_), by simp +contextual⟩
  split_ifs with u
  · simpa [eq _ y u, mul_smul, smul_sub, Finset.smul_sum, ← s.sum_attach] using Submodule.smul_mem _ (g y ^ m) (v y (r u))
  · simp

end Reg
end RamanujanBound.Formal.Count

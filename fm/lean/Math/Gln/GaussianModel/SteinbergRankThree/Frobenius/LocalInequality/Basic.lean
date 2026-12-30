import Gln.GaussianModel.SteinbergRankThree.Frobenius.LatticeCalculus
import Gln.GaussianModel.SteinbergRankThree.Frobenius.ProjectivePlane.Main

namespace SteinbergRankThree.Frobenius
open Filter Topology Unif
noncomputable section

variable {p : ℕ} [Fact p.Prime] {ϖ : Unif p} {M : Type} [CommMonoid M] [MulDistribMulAction ϖ.group M]
  {C : Type} [NormedAddCommGroup C] [NormedSpace ℝ C] [PartialOrder C] [IsOrderedAddMonoid C] [IsOrderedModule ℝ C] {H : C}
  {J O : Subgroup ϖ.group} {T : Multiset ϖ.group} {X Y : M} {w : ϖ.group → ℝ}

theorem Unif.Fixes.mono {A : Type*} {F : ϖ.group → A} (h : Fixes J F) (l : O ≤ J) : Fixes O F := fun g k m => h g k (l m)

theorem Unif.Fixes.finite {A : Type*} {F : ϖ.group → A} (h : Fixes O F) (o : IsOpen (O : Set ϖ.group)) {s} (c : IsCompact s) : (F '' s).Finite := by
  let _ : TopologicalSpace A := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  refine (c.image ((IsLocallyConstant.iff_eventually_eq F).2 fun g => ?_).continuous).finite_of_discrete
  filter_upwards [(o.preimage (continuous_const_mul g⁻¹)).mem_nhds (by simp)] with k m using by simpa using h g _ m

structure Lists (J O : Subgroup ϖ.group) (T : Multiset ϖ.group) : Prop where
  mem : ∀ g ∈ T, g ∈ J
  fixes {A : Type} [AddCommMonoid A] {F : ϖ.group → A} : Fixes O F → Fixes J (op T F)

theorem exists_lists (l : J ≤ ϖ.K) (o : IsOpen (O : Set ϖ.group)) : ∃ T, Lists J O (1 ::ₘ T) := by
  classical
  have f := (Fixes.finite (F := ((↑) : _ → ϖ.group ⧸ O)) (fun g _ m => QuotientGroup.mk_mul_of_mem g m) o isCompact_K).subset (Set.image_mono l)
  have e (c) (m : c ∈ f.toFinset) : ∃ g ∈ J, (g : ϖ.group ⧸ O) = c ∧ (c = (1 : ϖ.group) → g = 1) := by
    obtain ⟨g, j, rfl⟩ := f.mem_toFinset.1 m
    by_cases e : (g : ϖ.group ⧸ O) = (1 : ϖ.group)
    exacts [⟨1, one_mem _, e.symm, fun _ => rfl⟩, ⟨g, j, rfl, fun k => (e k).elim⟩]
  choose! r j e u using e
  have m : ((1 : ϖ.group) : _ ⧸ O) ∈ f.toFinset := f.mem_toFinset.2 ⟨1, one_mem J, rfl⟩
  obtain ⟨T, t⟩ := Multiset.exists_cons_of_mem (Multiset.mem_map.2 ⟨_, m, u _ m rfl⟩)
  have s {k} (i : k ∈ J) (c) (m : c ∈ f.toFinset) : k • c ∈ f.toFinset := by
    obtain ⟨g, j, rfl⟩ := f.mem_toFinset.1 m
    exact f.mem_toFinset.2 ⟨k * g, mul_mem i j, rfl⟩
  refine ⟨T, t ▸ ⟨Multiset.forall_mem_map_iff.2 j, fun {A} _ F h g k i => ?_⟩⟩
  simp only [op, Multiset.map_map, Finset.sum_map_val]
  refine Finset.sum_nbij' (k • ·) (k⁻¹ • ·) (s i) (s (inv_mem i)) (by simp) (by simp) fun c m => ?_
  have : ((r (k • c) : ϖ.group) : _ ⧸ O) = (k * r c : ϖ.group) := (e _ (s i c m)).trans (congrArg (k • ·) (e c m).symm)
  simpa [mul_assoc] using h (g * r (k • c)) _ (QuotientGroup.eq.1 this)

theorem Unif.IsWeight.op (h : IsWeight w) (T) : IsWeight (op T w) := by
  refine ⟨fun s g a b => by simp [Unif.op, mul_assoc, h.left s _ a b, Multiset.sum_map_mul_left], ?_⟩
  obtain ⟨O, o, f⟩ := h.smooth
  induction T using Multiset.induction with
  | empty => exact ⟨O, o, by simp [Fixes, Unif.op]⟩
  | cons a T ih =>
    obtain ⟨J, j, e⟩ := ih
    refine ⟨J ⊓ O.comap (MulAut.conj a⁻¹).toMonoidHom, j.inter (o.preimage (show Continuous fun g => a⁻¹ * g * a⁻¹⁻¹ by fun_prop)), fun g k m => ?_⟩
    simp only [Unif.op, Multiset.map_cons, Multiset.sum_cons]
    exact congrArg₂ _ (by simpa [mul_assoc] using f (g * a) _ m.2) (e g k m.1)

def ap (T : Multiset ϖ.group) (X : M) : M := (T.map (· • X)).prod

def Stable (J : Subgroup ϖ.group) (X : M) : Prop := ∀ k ∈ J, k • X = X

theorem Stable.one : Stable J (1 : M) := fun _ _ => smul_one _

theorem Stable.mul (x : Stable J X) (y : Stable J Y) : Stable J (X * Y) := fun k m => by rw [smul_mul', x k m, y k m]

theorem Stable.pow (x : Stable J X) (n : ℕ) : Stable J (X ^ n) := fun k m => by rw [smul_pow', x k m]

theorem Stable.mono (x : Stable J X) (l : O ≤ J) : Stable O X := fun k m => x k (l m)

theorem Stable.ap (x : Stable O X) (h : ∀ F : _ → Additive M, Fixes O F → Fixes J (op T F)) : Stable J (ap T X) := fun k m => by
  have := congrArg Additive.toMul (h (fun g => .ofMul (g • X)) (fun g k m => by simp only [mul_smul, x k m]) 1 k m)
  simpa [op, Frobenius.ap, toMul_multiset_sum, Multiset.smul_prod', mul_smul, Function.comp_def] using this

@[simp] theorem ap_zero : ap (0 : Multiset ϖ.group) X = 1 := rfl

@[simp] theorem ap_cons (g) : ap (g ::ₘ T) X = g • X * ap T X := by simp [ap]

namespace Graded
variable (𝒦 : Graded ϖ M H)

@[simp] theorem cls_one : 𝒦.cls 1 = 0 := by simpa using 𝒦.cls_mul 1 1

attribute [simp] cls_mul cls_smul act_H

@[simp] theorem cls_pow (X) (n : ℕ) : 𝒦.cls (X ^ n) = (n : ℝ) • 𝒦.cls X := by induction n <;> simp [pow_succ, add_smul, *]

def acts (T : Multiset ϖ.group) : C →L[ℝ] C := (T.map 𝒦.act).sum

@[simp] theorem acts_zero (a) : 𝒦.acts 0 a = 0 := rfl

@[simp] theorem acts_cons (g a) : 𝒦.acts (g ::ₘ T) a = 𝒦.act g a + 𝒦.acts T a := by simp [acts]

@[simp] theorem cls_ap (T X) : 𝒦.cls (ap T X) = 𝒦.acts T (𝒦.cls X) := by induction T using Multiset.induction <;> simp [*]

theorem acts_mono (T) : Monotone (𝒦.acts T) := fun a b l => by
  induction T using Multiset.induction with
  | empty => simp
  | cons g T ih => simpa using add_le_add (𝒦.mono g l) ih

theorem acts_eq {a} (h : ∀ g ∈ T, 𝒦.act g a = a) : 𝒦.acts T a = (T.card : ℝ) • a := by
  induction T using Multiset.induction <;> simp_all [add_smul, add_comm]

theorem acts_H (h : ∀ g ∈ T, g ∈ ϖ.K) : 𝒦.acts T H = (T.card : ℝ) • H := 𝒦.acts_eq fun g m => by simp [scale_of_mem (h g m)]

include 𝒦

theorem H_nonneg : 0 ≤ H := 𝒦.interior.self_of_nhds

theorem le_norm : ∃ c > 0, ∀ a : C, a ≤ (c * ‖a‖) • H := by
  obtain ⟨r, p, h⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 𝒦.interior
  refine ⟨r⁻¹, by positivity, fun a => ?_⟩
  obtain rfl | n := eq_or_ne a 0
  · simp
  have n := norm_pos_iff.2 n
  have := smul_nonneg (a := r⁻¹ * ‖a‖) (by positivity) (@h (H - (r / ‖a‖) • a) (by simp [norm_smul, abs_of_pos p, n.ne']))
  rwa [smul_sub, smul_smul, show r⁻¹ * ‖a‖ * (r / ‖a‖) = 1 by field_simp, one_smul, sub_nonneg] at this

theorem exists_le (a : C) : ∃ c > (0 : ℝ), a ≤ c • H := by
  obtain ⟨c, p, h⟩ := 𝒦.le_norm
  exact ⟨c * ‖a‖ + 1, by positivity, (h a).trans (smul_le_smul_of_nonneg_right (by simp) 𝒦.H_nonneg)⟩

theorem exists_stable (l : J ≤ ϖ.K) (X : M) : ∃ T, (∀ g ∈ 1 ::ₘ T, g ∈ J) ∧ Stable J (ap (1 ::ₘ T) X) := by
  obtain ⟨T, t⟩ := exists_lists l (𝒦.isOpen X)
  exact ⟨T, t.mem, Stable.ap (O := MulAction.stabilizer _ X) (fun _ h => h) fun _ => t.fixes⟩

theorem finite_orbit (X : M) {s : Set ϖ.group} (c : IsCompact s) : ((· • X) '' s).Finite :=
  Fixes.finite (O := MulAction.stabilizer _ X) (fun g k (m : k • X = X) => by simp only [mul_smul, m]) (𝒦.isOpen X) c

theorem exists_multiple (X : M) : ∃ Y, Stable ϖ.K (X * Y) := by
  obtain ⟨T, -, t⟩ := 𝒦.exists_stable le_rfl X
  exact ⟨ap T X, by simpa using t⟩

end Graded

theorem Calculus.pair_ap (𝒦 : Calculus ϖ M H) (h : 𝒦.Pair X Y w) (T) : 𝒦.Pair (ap T X) (ap T Y) (op T w) := by
  unfold op
  induction T using Multiset.induction with
  | empty => exact 𝒦.pair_refl 1
  | cons g T ih => simpa [Pi.add_def] using 𝒦.pair_mul (𝒦.pair_smul g h) ih

namespace Calculus.IsRadius
variable {𝒦 : Calculus ϖ M H} {ρ : M → ℝ} (h : 𝒦.IsRadius ρ)
include h

theorem le_mul (X Y) : ρ X ≤ ρ (X * Y) := by linarith [h.concave X Y, h.nonneg Y]

theorem pow (X) (n : ℕ) : n * ρ X ≤ ρ (X ^ n) := by
  induction n with
  | zero => simpa using h.nonneg 1
  | succ n ih => push_cast [pow_succ]; linarith [h.concave (X ^ n) X]

theorem le_ap {k : ϖ.group} {r} (l : ∀ g ∈ T, r ≤ ρ ((k * g) • X)) : T.card * r ≤ ρ (k • ap T X) := by
  induction T using Multiset.induction with
  | empty => simpa using h.nonneg 1
  | cons g T ih =>
    rw [Multiset.forall_mem_cons, mul_smul] at l
    grw [ap_cons, smul_mul', ← h.concave, ← ih l.2, ← l.1]; simp; linarith

theorem eventually_enters (X : M) {ε : ℝ} (e : 0 < ε) : ∃ 𝒵 : Set M, 𝒵.Finite ∧ ∀ᶠ δ in 𝓝[>] 0, ∀ᶠ m : ℕ in atTop, ∀ k ∈ ϖ.K,
    ∀ Y, (∀ Z ∈ 𝒵, 𝒦.Enters δ ((k • X * Z) ^ m) (Y * Z ^ m)) → m * (ρ (k • X) - ε) ≤ ρ Y := by
  have f := 𝒦.finite_orbit X isCompact_K
  choose Z δ p key using fun X => h.enters (sub_lt_self (ρ X) e)
  refine ⟨_, f.image Z, ?_⟩
  filter_upwards [f.eventually_all.2 fun X _ => Ioc_mem_nhdsGT (p X)] with δ' l
  filter_upwards [f.eventually_all.2 fun X _ => key X] with m k g i Y a
  exact k _ ⟨g, i, rfl⟩ Y (𝒦.enters_mono (a _ ⟨_, ⟨g, i, rfl⟩, rfl⟩) (l _ ⟨g, i, rfl⟩).2)

theorem exists_test (𝒵 : Submonoid M) (z : ∀ Z ∈ 𝒵, Stable ϖ.K Z ∧ ∀ X, ρ (X * ϖ.S • Z) = ρ (X * Z)) (ℓ : C →L[ℝ] ℝ)
    (u : ∀ X, Stable ϖ.K X → ρ X ≤ ℓ (𝒦.cls X)) :
    ∃ τ, 𝒦.IsRadius τ ∧ (∀ X, Stable ϖ.K X → τ X ≤ ℓ (𝒦.cls X)) ∧ ∀ X, ∀ Z ∈ 𝒵, ρ (X * Z) - ℓ (𝒦.cls Z) ≤ τ X := by
  let f (X) (Z : 𝒵) := ρ (X * Z) - ℓ (𝒦.cls Z)
  have up {X} (x : Stable ϖ.K X) (Z) : f X Z ≤ ℓ (𝒦.cls X) := by simpa [f] using u _ (x.mul (z _ Z.2).1)
  have le (X Z) : f X Z ≤ ⨆ Z, f X Z := by
    obtain ⟨Y, y⟩ := 𝒦.exists_multiple X
    refine le_ciSup ⟨_, Set.forall_mem_range.2 fun Z => le_trans ?_ (up y Z)⟩ Z
    simpa [f, mul_right_comm X Y] using h.le_mul (X * Z) Y
  refine ⟨fun X => ⨆ Z, f X Z, ⟨fun X => le_trans (by simpa [f] using h.nonneg X) (le X 1), fun X Y => ciSup_add_ciSup_le fun Z Z' => ?_,
    fun X => iSup_congr fun Z => ?_, fun a X => iSup_congr fun Z => ?_, fun {X r} l => ?_⟩, fun X x => ciSup_le (up x), fun X Z m => le X ⟨Z, m⟩⟩
  · refine le_trans ?_ (le _ (Z * Z'))
    have := h.concave (X * Z) (Y * Z')
    rw [mul_mul_mul_comm] at this; simp only [f, Submonoid.coe_mul, 𝒦.cls_mul, map_add]; linarith
  · simp only [f]; rw [← (z _ Z.2).2, ← smul_mul', h.frobenius]
  · simp only [f]; rw [← h.unipotent a (X * Z), smul_mul', (z _ Z.2).1 _ (B_le (n_mem a))]
  · obtain ⟨Z, l⟩ := exists_lt_of_lt_ciSup l
    obtain ⟨Z', δ, p, k⟩ := h.enters (lt_sub_iff_add_lt.1 l)
    refine ⟨Z * Z', δ, p, k.mono fun m k Y e => le_trans ?_ (le _ (Z ^ m))⟩
    have := k (Y * Z ^ m) (by rwa [mul_assoc, mul_assoc, ← mul_pow])
    simp only [f, SubmonoidClass.coe_pow, 𝒦.cls_pow, map_smul, smul_eq_mul]; linarith

end Calculus.IsRadius
end
end SteinbergRankThree.Frobenius

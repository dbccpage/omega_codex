import Gln.GaussianModel.SteinbergRankThree.LineBundles.Curves.IntersectionNumbers.GenericColength

noncomputable section
namespace SteinbergRankThree.Bundles.Curves
open Filter Topology
variable {M : Weights} (c : AddSubmonoid M.Λ)

namespace Forms

theorem exists_extend {A Λ V : Type} [AddCommMonoid A] [AddCommGroup Λ] [AddCommGroup V] [Module ℝ V] (d : A →+ Λ) (ψ : A →+ V)
    (h : ∀ x y, d x = d y → ψ x = ψ y) : ∃ φ : Λ →+ V, ∀ x, φ (d x) = ψ x := by
  let D := FreeAbelianGroup.lift d
  have e (g) : ∃ x y, D g = d x - d y ∧ FreeAbelianGroup.lift ψ g = ψ x - ψ y := by
    induction g using FreeAbelianGroup.induction_on with
    | zero => exact ⟨0, 0, by simp⟩
    | of x => exact ⟨x, 0, by simp [D]⟩
    | neg x => exact ⟨0, x, by simp [D]⟩
    | add _ _ p q =>
      obtain ⟨x, y, p⟩ := p; obtain ⟨x', y', q⟩ := q
      exact ⟨x + x', y + y', by simp only [map_add, p, q]; constructor <;> abel⟩
  let : DivisibleBy V ℤ := ⟨fun v n => (n : ℝ)⁻¹ • v, by simp, fun v z => by simp [← Int.cast_smul_eq_zsmul ℝ, z]⟩
  obtain ⟨φ, k⟩ := (Module.Baer.of_divisible V).extension_property_addMonoidHom _ (QuotientAddGroup.kerLift_injective D)
    (QuotientAddGroup.lift _ (FreeAbelianGroup.lift ψ) fun g (m : _ = _) => by
      obtain ⟨x, y, p, q⟩ := e g; exact q.trans (sub_eq_zero.2 (h _ _ (sub_eq_zero.1 (p ▸ m)))))
  replace e (g : FreeAbelianGroup A) : φ (D g) = FreeAbelianGroup.lift ψ g := DFunLike.congr_fun k (QuotientAddGroup.mk g)
  exact ⟨φ, fun x => by simpa [D] using e (.of x)⟩

variable {c}

def weight : Multiset (Sys c) →+ M.Λ := M.nef.subtype.comp ((Cone c).subtype.comp (total Sys.deg))

theorem weight_eq (x : Multiset (Sys c)) : weight x = total Sys.deg x := rfl

def Linear (φ : Multiset (Sys c) → ℝ) : Prop := (∀ x y, φ (x + y) = φ x + φ y) ∧ ∀ x y, weight x = weight y → φ x = φ y

variable (c) in
theorem exists_coordinates : ∃ π : M.Λ →+ Multiset (Sys c) →₀ ℝ, ∀ φ, Linear φ → ∀ x, (π (weight x)).linearCombination ℝ φ = φ x := by
  let K := ⨅ (φ : Multiset (Sys c) → ℝ) (_ : Linear φ), LinearMap.ker (Finsupp.linearCombination ℝ φ)
  have e (u v) : K.mkQ u = K.mkQ v ↔ ∀ φ, Linear φ → u.linearCombination ℝ φ = v.linearCombination ℝ φ := by
    simp [Submodule.Quotient.eq, K, sub_eq_zero]
  obtain ⟨ψ, h⟩ := exists_extend weight (.mk' (fun x => K.mkQ (.single x 1)) fun x y => by rw [← map_add, e]; exact fun φ h => by simp [h.1])
    fun x y k => (e ..).2 fun φ h => by simp [h.2 x y k]
  obtain ⟨g, k⟩ := K.mkQ.exists_rightInverse_of_surjective K.range_mkQ
  exact ⟨g.toAddMonoidHom.comp ψ, fun φ l x => by simpa using (e ..).1 ((LinearMap.congr_fun k _).trans (h x)) φ l⟩

section
variable {V : Type} [AddCommGroup V] [Module ℝ V] (μ ν : M.Λ)

def extend : (Multiset (Sys c) → V) →ₗ[ℝ] M.Λ →+ V where
  toFun φ := (Finsupp.linearCombination ℝ φ).toAddMonoidHom.comp (exists_coordinates c).choose
  map_add' _ _ := by ext; simp [Finsupp.linearCombination_apply]
  map_smul' r _ := by ext; simp [Finsupp.linearCombination_apply, Finsupp.smul_sum, smul_comm r]

theorem extend_eq (φ : Multiset (Sys c) → V) : extend φ μ = ((exists_coordinates c).choose μ).sum fun x r => r • φ x := rfl
theorem extend_apply (φ : Multiset (Sys c) → M.Λ →+ V) : extend φ μ ν = extend (φ · ν) μ := by simp [extend_eq]
@[simp] theorem extend_zero : extend (fun _ : Multiset (Sys c) => (0 : V)) = 0 := map_zero _
theorem extend_add (φ ψ : Multiset (Sys c) → V) : extend (fun x => φ x + ψ x) = extend φ + extend ψ := map_add _ φ ψ

theorem extend_comm (φ : Multiset (Sys c) → Multiset (Sys c) → V) : extend (fun x => extend (φ x) ν) μ = extend (fun y => extend (φ · y) μ) ν := by
  simp only [extend_eq, Finsupp.smul_sum, smul_smul]; rw [Finsupp.sum_comm]; simp only [mul_comm]

theorem Linear.extend {φ : Multiset (Sys c) → ℝ} (h : Linear φ) (x) : extend φ (weight x) = φ x := (exists_coordinates c).choose_spec φ h x

end

def extend₃ : (Multiset (Sys c) → Multiset (Sys c) → Multiset (Sys c) → ℝ) →ₗ[ℝ] M.Λ →+ M.Λ →+ M.Λ →+ ℝ :=
  extend ∘ₗ (extend ∘ₗ extend.compLeft _).compLeft _

structure Trilinear (φ : Multiset (Sys c) → Multiset (Sys c) → Multiset (Sys c) → ℝ) : Prop where
  swap (x y z) : φ x y z = φ y x z
  swap₂ (x y z) : φ x y z = φ x z y
  linear (y z) : Linear (φ · y z)

section
variable {φ : Multiset (Sys c) → Multiset (Sys c) → Multiset (Sys c) → ℝ} (μ ν κ : M.Λ)

theorem extend₃_apply : extend₃ φ μ ν κ = extend (fun x => extend (fun y => extend (fun z => φ x y z) κ) ν) μ := by
  simp [extend₃, extend_apply, Function.comp_def]

theorem extend₃_swap (h : ∀ x y z, φ x y z = φ y x z) : extend₃ φ μ ν κ = extend₃ φ ν μ κ := by
  rw [extend₃_apply, extend_comm, extend₃_apply]; simp only [h]

theorem extend₃_swap₂ (h : ∀ x y z, φ x y z = φ x z y) : extend₃ φ μ ν κ = extend₃ φ μ κ ν := by
  simp only [extend₃_apply]; congr; ext x; rw [extend_comm]; simp only [h x]

theorem Trilinear.last (h : Trilinear φ) (z) : extend₃ φ μ ν (weight z) = extend (fun x => extend (φ x · z) ν) μ := by
  have this (x y) : Linear fun z => φ x y z := by simpa only [h.swap _ x, h.swap₂ x _ y] using h.linear x y
  simp only [extend₃_apply, (this ..).extend]

theorem Trilinear.eq (h : Trilinear φ) (x y z) : extend₃ φ (weight x) (weight y) (weight z) = φ x y z := by
  have this (x) : Linear (φ x · z) := by simpa only [h.swap _ x] using h.linear x z
  simp only [h.last, (this _).extend, (h.linear ..).extend]

theorem Trilinear.normal (h : Trilinear φ) : extend₃ φ μ ν = extend fun z : Multiset (Sys c) => extend₃ φ μ ν (weight z) := by
  ext κ; rw [extend₃_apply]; simp only [h.last, extend_comm ν κ, extend_comm μ κ]

end

section
variable {ι : Type} {p : Multiset ι → ℝ} {n : ℕ}

def thirdMap : (Multiset ι → ℝ) →ₗ[ℝ] Multiset ι → Multiset ι → Multiset ι → ℝ :=
  ⟨⟨third, fun _ _ => by ext; simp [third, fourth]; ring⟩, fun _ _ => by ext; simp [third, fourth]; ring⟩

def fourthMap : (Multiset ι → ℝ) →ₗ[ℝ] Multiset ι → Multiset ι → Multiset ι → Multiset ι → ℝ :=
  ⟨⟨fourth, fun _ _ => by ext; simp [fourth]⟩, fun _ _ => by ext; simp [fourth]⟩

theorem eq_zero_of_small (h : p ∈ poly 5) (s : p ∈ small) : fourthMap p = 0 ∧ thirdMap p = 0 := by
  have t (x y z) := ((Negligible.diff s z).diff y).diff x
  have e (w x y z) : fourth p w x y z = 0 := ((t x y z).diff w).eq_zero (n := 4) (by omega) fun k a => by
    rw [diff_four _ _ _ _ _ h, fourth_smul₃ _ _ _ _ h, fourth_smul _ _ _ _ h]; ring
  exact ⟨by ext; exact e .., funext₃ fun x y z => (t x y z).eq_zero (c := third p x y z) le_rfl fun k a => by
    simp [diff_three, e, third_smul₃ _ _ _ h, mul_comm]⟩

theorem exists_unshift (h : p ∈ poly n) (x) : ∃ q ∈ poly n, ∀ a, q (a + x) = p a := by
  induction n generalizing p with
  | zero => exact ⟨0, by simp_all⟩
  | succ n k =>
    obtain ⟨q, m, e⟩ := k (mem_poly_succ.1 h x)
    exact ⟨p - q, sub_mem h (mem_poly_succ.2 fun y => sub_mem (poly_shift m y) m), by simp [e, fwdDiff]⟩

variable (ι) in
theorem exists_polyOf : ∃ T : (Multiset ι → ℝ) →ₗ[ℝ] Multiset ι → ℝ, ∀ f ∈ poly 5 ⊔ small, T f ∈ poly 5 ∧ f - T f ∈ small := by
  let u := (poly (ι := ι) 5).subtype.coprod small.subtype
  obtain ⟨g, h⟩ := u.rangeRestrict.exists_rightInverse_of_surjective u.range_rangeRestrict
  obtain ⟨g, rfl⟩ := g.exists_extend
  refine ⟨(poly 5).subtype ∘ₗ .fst .. ∘ₗ g, fun f m => ⟨(g f).1.2, ?_⟩⟩
  convert (g f).2.2
  exact sub_eq_of_eq_add' (congrArg Subtype.val (LinearMap.congr_fun h ⟨f, by simpa [u, LinearMap.range_coprod]⟩)).symm

end

variable (c) in
def pull : (M.nef → ℝ) →ₗ[ℝ] Multiset (Sys c) → ℝ := LinearMap.funLeft ℝ ℝ fun q => (total Sys.deg q).1

@[simp] theorem pull_apply (f q) : pull c f q = f (total Sys.deg q) := rfl

variable (c) in
def top : (M.nef → ℝ) →ₗ[ℝ] M.Λ →+ M.Λ →+ M.Λ →+ M.Λ →+ ℝ := extend ∘ₗ extend₃.compLeft _ ∘ₗ fourthMap ∘ₗ (exists_polyOf _).choose ∘ₗ pull c

end Forms
open Forms

def quartic : Submodule ℝ (M.nef → ℝ) := (poly 5 ⊔ small).comap (pull c)

@[irreducible] def form (o : M.Λ) : (M.nef → ℝ) →ₗ[ℝ] M.Λ →+ M.Λ →+ M.Λ →+ ℝ :=
  extend₃ ∘ₗ thirdMap ∘ₗ (exists_polyOf _).choose ∘ₗ pull c + ⟨⟨(top c · o), by simp⟩, by simp⟩

theorem form_add (o o' : M.Λ) (f) : form c (o + o') f = form c o f + top c f o' := by simp [form, add_assoc]

variable {c} {f : M.nef → ℝ} {p : Multiset (Sys c) → ℝ}

structure Forms.Approx (f : M.nef → ℝ) (p : Multiset (Sys c) → ℝ) : Prop where
  poly : p ∈ poly 5
  small : pull c f - p ∈ small

theorem Forms.mem_quartic : f ∈ quartic c ↔ ∃ p, Approx (c := c) f p :=
  ⟨fun h => have k := (exists_polyOf _).choose_spec _ h; ⟨_, k.1, k.2⟩, fun ⟨_, h, k⟩ => by simpa [quartic] using Submodule.add_mem_sup h k⟩

namespace Forms.Approx
variable (h : Approx f p)
include h

theorem eq : top c f = extend (fun w => extend₃ (fourth p w)) ∧ ∀ o, form c o f = extend₃ (third p) + top c f o := by
  obtain ⟨a, b⟩ := (exists_polyOf _).choose_spec _ (mem_quartic.2 ⟨p, h⟩)
  have := eq_zero_of_small (sub_mem a h.1) (by simpa using sub_mem h.2 b)
  simp only [map_sub, sub_eq_zero] at this
  exact ⟨by simp only [top, LinearMap.comp_apply, this]; rfl, fun o => by simp only [form, LinearMap.add_apply, LinearMap.comp_apply, this]; rfl⟩

theorem agree {x y : Multiset (Sys c)} (e : weight x = weight y) : (∀ w u v, fourth p w x u v = fourth p w y u v) ∧ ∀ u v, third p x u v = third p y u v :=
  Thin.zero.agree h.1 h.2 (by simp [show total Sys.deg x = total Sys.deg y from Subtype.ext (Subtype.ext e)])

theorem third : Trilinear (third p) := ⟨third_swap, third_swap₂, fun _ _ => ⟨fun _ _ => third_add _ _ _ _ h.1, fun _ _ e => (h.agree e).2 ..⟩⟩

theorem fourth (w) : Trilinear (fourth p w) :=
  ⟨fourth_swap₂ w, fourth_swap₃ w, fun _ _ => ⟨fun _ _ => fourth_add₂ _ _ _ _ _ h.1, fun _ _ e => (h.agree e).1 ..⟩⟩

theorem top_weight (w) : top c f (weight w) = extend₃ (Forms.fourth p w) := by
  have this (x y z) : Linear (Forms.fourth p · x y z) := by simpa only [fourth_swap x] using (h.fourth x).linear y z
  ext μ ν κ; simp only [h.eq.1, extend_apply, extend₃_apply, extend_comm (weight w), (this ..).extend]

theorem shift (a : Cone c) : Approx (fun b => f (a.1 + b)) fun q => p (q + {.full a}) :=
  ⟨poly_shift h.1 _, (Negligible.shift h.2 {.full a}).congr fun _ q => by simp [add_comm]⟩

end Forms.Approx

section
variable (o μ ν κ : M.Λ)

theorem Forms.top_swap : top c f o μ ν κ = top c f μ o ν κ := by
  simp only [top, LinearMap.comp_apply, extend_apply, LinearMap.compLeft_apply, Function.comp, extend₃_apply]
  rw [extend_comm]; congr; ext x; congr; ext y; congr; ext z; congr; ext; exact fourth_swap ..

theorem Forms.top_swap₂ : top c f o μ ν κ = top c f o ν μ κ := by
  simp only [top, LinearMap.comp_apply, extend_apply]; congr; ext w; exact extend₃_swap _ _ _ (fourth_swap₂ w)

theorem Forms.top_swap₃ : top c f o μ ν κ = top c f o μ κ ν := by
  simp only [top, LinearMap.comp_apply, extend_apply]; congr; ext w; exact extend₃_swap₂ _ _ _ (fourth_swap₃ w)

theorem form_swap : form c o f μ ν κ = form c o f ν μ κ := by unfold form; exact congrArg₂ (· + ·) (extend₃_swap _ _ _ third_swap) (top_swap₂ ..)
theorem form_swap₂ : form c o f μ ν κ = form c o f μ κ ν := by unfold form; exact congrArg₂ (· + ·) (extend₃_swap₂ _ _ _ third_swap₂) (top_swap₃ ..)

variable {o μ ν}

theorem form_eq_zero (h : f ∈ quartic c) (e : ∀ a : Cone c, form c o f μ ν a = 0) : form c o f μ ν = 0 := by
  obtain ⟨p, h⟩ := mem_quartic.1 h
  suffices form c o f μ ν = extend fun z : Multiset (Sys c) => form c o f μ ν (weight z) by simpa [weight_eq, e]
  simp only [h.eq.2, AddMonoidHom.add_apply, extend_add, ← h.third.normal]; congr 1; ext κ
  simp only [h.eq.1, extend_apply, extend_comm κ, ← (h.fourth _).normal]

end

theorem quartic_shift (_ : c ∈ M.cones) (h : f ∈ quartic c) {a : M.nef} (m : a.1 ∈ c) : (fun b => f (a + b)) ∈ quartic c :=
  let ⟨_, h⟩ := mem_quartic.1 h; mem_quartic.2 ⟨_, h.shift ⟨a, m⟩⟩

theorem form_shift (_ : c ∈ M.cones) (h : f ∈ quartic c) {a : M.nef} (m : a.1 ∈ c) (o) : form c o (fun b => f (a + b)) = form c (a + o) f := by
  obtain ⟨p, h⟩ := mem_quartic.1 h
  lift a to Cone c using m
  have k := (h.shift a).eq
  rw [show (a : M.Λ) = weight {Sys.full a} by simp [weight_eq]]
  generalize ({Sys.full a} : Multiset (Sys c)) = b at k
  have d (x) (q : Multiset (Sys c) → ℝ) : fwdDiff x (fun a => q (a + b)) = fun a => fwdDiff x q (a + b) := funext fun _ => fwdDiff_comp_add ..
  have e : fourth (fun q => p (q + b)) = fourth p := by ext; rw [fourth]; simp only [d, diff_four _ _ _ _ _ h.1]
  have t : third (fun q => p (q + b)) = third p + fourth p b := by ext; rw [third, e]; simp only [d, diff_three]; simp
  rw [k.2, k.1, e, t, ← h.eq.1, h.eq.2, map_add, map_add, h.top_weight, add_assoc]

theorem quartic_of_shift (_ : c ∈ M.cones) {a : M.nef} (m : a.1 ∈ c) (h : (fun b => f (a + b)) ∈ quartic c) : f ∈ quartic c := by
  lift a to Cone c using m
  obtain ⟨p, h, s⟩ := mem_quartic.1 h
  obtain ⟨q, h, e⟩ := exists_unshift h {.full a}
  refine mem_quartic.2 ⟨q, h, fun H ε o => ?_⟩
  obtain ⟨b, s⟩ := eventually_atTop.1 (s H ε o)
  refine (eventually_ge_atTop (b + {.full a})).mono fun _ l => ?_
  obtain ⟨d, rfl⟩ := exists_add_of_le l
  refine (s (b + d) le_self_add).mono fun k s r l => ?_
  rw [add_right_comm b, add_right_comm (b + d)]; simpa [e, add_comm a.1] using s r l

end SteinbergRankThree.Bundles.Curves

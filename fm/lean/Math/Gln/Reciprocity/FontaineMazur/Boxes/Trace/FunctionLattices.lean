import Gln.Reciprocity.FontaineMazur.Boxes.Trace.CongruenceSubgroups

noncomputable section

open Module Function

namespace FontaineMazurTheory.Boxes

variable {Γ : Type} [Group Γ] {B : Base}

variable (Γ B) in
structure FunctionLattice where
  space : Submodule B.Adic (Γ → B.Adic)
  stable : ∀ g, ∀ f ∈ space, (fun x => f (g * x)) ∈ space
  determined : ∃ s : Finset Γ, ∀ f ∈ space, (∀ x ∈ s, f x = 0) → f = 0

namespace FunctionLattice

variable (F : FunctionLattice Γ B) {f : Γ → B.Adic} {ι : Type} {g : ι → Γ} {k : Γ} {n : ℕ}

def eval (x : Γ) : F.space →ₗ[B.Adic] B.Adic := (LinearMap.proj x).comp F.space.subtype

@[simp] theorem eval_apply (x : Γ) (f : F.space) : F.eval x f = f.1 x := rfl

def values (g : ι → Γ) : F.space →ₗ[B.Adic] ι → B.Adic := .pi fun i => F.eval (g i)

@[simp] theorem values_apply (f : F.space) (i : ι) : F.values g f i = f.1 (g i) := rfl

instance : Module.Finite B.Adic F.space := by
  obtain ⟨s, h⟩ := F.determined
  exact .of_injective (F.values ((↑) : s → Γ)) <| (injective_iff_map_eq_zero _).2 fun f e =>
    Subtype.ext (h f f.2 fun x hx => congrFun e ⟨x, hx⟩)

instance : Module.Free B.Adic F.space := Module.free_of_finite_type_torsion_free'

def ρ : Representation B.Adic Γ F.space where
  toFun g := ⟨⟨fun f => ⟨_, F.stable g⁻¹ f f.2⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp [mul_assoc]

@[simp] theorem ρ_apply (g x : Γ) (f : F.space) : (F.ρ g f).1 x = f.1 (g⁻¹ * x) := rfl

def hull : FunctionLattice Γ B where
  space :=
    { carrier := {f | ∃ n : ℕ, B.gen ^ n • f ∈ F.space}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := fun ⟨m, hm⟩ ⟨n, hn⟩ => ⟨m + n, by
        convert add_mem (F.space.smul_mem (B.gen ^ n) hm) (F.space.smul_mem (B.gen ^ m) hn) using 1
        module⟩
      smul_mem' := fun a _ ⟨n, hn⟩ => ⟨n, by rw [smul_comm]; exact F.space.smul_mem a hn⟩ }
  stable := fun g _ ⟨n, hn⟩ => ⟨n, F.stable g _ hn⟩
  determined := F.determined.imp fun s h f ⟨n, hn⟩ zero => by
    simpa [Completion.gen_ne_zero] using h _ hn fun x hx => by simp [zero x hx]

theorem mem_hull : f ∈ F.hull.space ↔ ∃ n : ℕ, B.gen ^ n • f ∈ F.space := Iff.rfl

theorem le_hull : F.space ≤ F.hull.space := fun _ h => ⟨0, by simpa using h⟩

theorem mem_hull_of_smul_mem {a : B.Adic} (ne : a ≠ 0) (h : a • f ∈ F.hull.space) : f ∈ F.hull.space := by
  obtain ⟨m, b, hb⟩ := Completion.exists_dvd_gen_pow ne
  obtain ⟨n, hn⟩ := h
  refine ⟨m + n, ?_⟩
  convert F.space.smul_mem b hn using 1
  rw [pow_add, hb]
  module

theorem exists_eq_smul {a : B.Adic} (ne : a ≠ 0) (f : F.hull.space) (h : ∀ x, a ∣ f.1 x) :
    ∃ f', f = a • f' := by
  choose c hc using h
  have e : f.1 = a • c := funext hc
  exact ⟨⟨c, F.mem_hull_of_smul_mem ne (e ▸ f.2)⟩, Subtype.ext e⟩

theorem exists_smul_mem : ∃ c : ℕ, ∀ f ∈ F.hull.space, B.gen ^ c • f ∈ F.space := by
  obtain ⟨s, hs⟩ := Module.Finite.iff_fg.1 (inferInstance : Module.Finite B.Adic F.hull.space)
  have : ∀ᶠ c in Filter.atTop, ∀ f ∈ s, B.gen ^ c • f ∈ F.space := s.eventually_all.2 fun f hf => by
    obtain ⟨n, hn⟩ := hs.le (Submodule.subset_span hf)
    filter_upwards [Filter.eventually_ge_atTop n] with c le
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' le
    rw [pow_add, mul_smul]
    exact F.space.smul_mem _ hn
  obtain ⟨c, hc⟩ := this.exists
  exact ⟨c, hs.ge.trans (Submodule.span_le (p := F.space.comap (LinearMap.lsmul B.Adic (Γ → B.Adic) (B.gen ^ c))) |>.2 hc)⟩

theorem finrank_hull : finrank B.Adic F.hull.space = finrank B.Adic F.space := by
  obtain ⟨c, hc⟩ := F.exists_smul_mem
  refine le_antisymm (LinearMap.finrank_le_finrank_of_injective
    (f := LinearMap.restrict (B.gen ^ c • .id) hc) fun f f' e => ?_) (Submodule.finrank_mono F.le_hull)
  exact Subtype.ext (smul_right_injective _ (pow_ne_zero c (Completion.gen_ne_zero B)) (congrArg Subtype.val e))

def level (n : ℕ) : Subgroup Γ := congruence F.ρ n ⊓ congruence F.hull.ρ n

instance : (F.level n).Normal := inferInstanceAs (congruence F.ρ n ⊓ _).Normal

instance : (F.level n).FiniteIndex := inferInstanceAs (congruence F.ρ n ⊓ _).FiniteIndex

theorem level_anti : Antitone F.level := (congruence_anti _).inf (congruence_anti _)

theorem dvd_of_mem_congruence (h : k ∈ congruence F.ρ n) (hf : f ∈ F.space) (x : Γ) :
    B.gen ^ n ∣ f (k * x) - f x := by
  obtain ⟨f', e⟩ := mem_congruence.1 (inv_mem h) ⟨f, hf⟩
  exact ⟨f'.1 x, by simpa [sub_eq_iff_eq_add'] using congrArg (·.1 x) e⟩

theorem exists_mem_level : ∃ c : ℕ, ∀ n k, (∀ f ∈ F.space, ∀ x, B.gen ^ (n + c) ∣ f (k * x) - f x) →
    k ∈ F.level n := by
  obtain ⟨c, hc⟩ := F.exists_smul_mem
  have ne (n : ℕ) := pow_ne_zero n (Completion.gen_ne_zero B)
  refine ⟨c, fun n k h => inv_mem_iff.1 ⟨mem_congruence.2 fun f => ?_, mem_congruence.2 fun f => ?_⟩⟩
  · obtain ⟨f', e⟩ := F.exists_eq_smul (ne (n + c)) ⟨_, F.le_hull (F.ρ k⁻¹ f - f).2⟩
      fun x => by simpa using h f f.2 x
    refine ⟨⟨_, hc f' f'.2⟩, sub_eq_iff_eq_add'.1 (Subtype.ext ((congrArg Subtype.val e).trans ?_))⟩
    simp [pow_add, mul_smul]
  · obtain ⟨f', e⟩ := F.exists_eq_smul (ne n) (F.hull.ρ k⁻¹ f - f) fun x => by
      have := h _ (hc f f.2) x
      rw [add_comm, pow_add] at this
      simpa [← mul_sub, mul_dvd_mul_iff_left (ne c)] using this
    exact ⟨f', sub_eq_iff_eq_add'.1 e⟩

def IsBasis (g : ι → Γ) : Prop := Bijective (F.hull.values g)

theorem exists_isBasis : ∃ g : Fin (finrank B.Adic F.space) → Γ, F.IsBasis g := by
  have key : ∀ n ≤ finrank B.Adic F.hull.space, ∃ g : Fin n → Γ, Surjective (F.hull.values g) := by
    intro n le
    induction n with
    | zero => exact ⟨1, fun _ => ⟨0, Subsingleton.elim ..⟩⟩
    | succ n ih =>
      obtain ⟨g, onto⟩ := ih (by omega)
      have : ¬Injective (F.hull.values g) := fun h => by
        have := LinearMap.finrank_le_finrank_of_injective h
        rw [finrank_fin_fun] at this
        omega
      rw [injective_iff_map_eq_zero] at this
      push Not at this
      obtain ⟨f, zero, ne⟩ := this
      obtain ⟨x, hx⟩ := Completion.exists_forall_dvd f.1
      have ne' : f.1 x ≠ 0 := fun h => ne (Subtype.ext (funext fun y => by simpa [h] using hx y))
      obtain ⟨e, he⟩ := F.exists_eq_smul ne' f hx
      have at_ (y) : f.1 y = f.1 x * e.1 y := congrArg (·.1 y) he
      have one : e.1 x = 1 := mul_left_cancel₀ ne' (by rw [← at_, mul_one])
      have zero' (i) : e.1 (g i) = 0 := mul_left_cancel₀ ne' (by rw [← at_, mul_zero]; exact congrFun zero i)
      refine ⟨Fin.cons x g, fun c => ?_⟩
      obtain ⟨h, hh⟩ := onto (Fin.tail c)
      refine ⟨h + (c 0 - h.1 x) • e, funext (Fin.cases (by simp [one]) fun i => ?_)⟩
      simpa [zero', Fin.tail] using congrFun hh i
  obtain ⟨g, onto⟩ := key _ F.finrank_hull.ge
  let e := (finBasisOfFinrankEq _ _ F.finrank_hull).equivFun
  exact ⟨g, OrzechProperty.injective_of_surjective_of_injective e.toLinearMap _ e.injective onto, onto⟩

namespace IsBasis

variable {F} (h : F.IsBasis g)
include h

theorem translate (γ : Γ) : F.IsBasis fun i => γ * g i := by
  have := h.comp (F.hull.ρ.apply_bijective γ⁻¹)
  unfold IsBasis
  convert this using 1
  ext; simp

theorem exists_basis [Finite ι] : ∃ b : Basis ι B.Adic F.hull.space, ∀ f i, b.repr f i = f.1 (g i) :=
  ⟨.ofEquivFun (.ofBijective _ h), fun _ _ => rfl⟩

variable [Fintype ι]

theorem independent : LinearIndependent B.Adic fun i => F.eval (g i) := by
  classical
  refine Fintype.linearIndependent_iff.2 fun c e i => ?_
  obtain ⟨⟨f, n, hn⟩, hf⟩ := h.2 (Pi.single i 1)
  have at_ (j) : f (g j) = Pi.single (M := fun _ => B.Adic) i 1 j := congrFun hf j
  simpa [at_, Pi.single_apply, Completion.gen_ne_zero] using LinearMap.congr_fun e ⟨_, hn⟩

theorem eval_mem_span (x : Γ) : F.eval x ∈ Submodule.span B.Adic (Set.range fun i => F.eval (g i)) := by
  obtain ⟨b, hb⟩ := h.exists_basis
  refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun j => (b j).1 x, LinearMap.ext fun f => ?_⟩
  simpa only [map_sum, map_smul, hb, eval_apply, smul_eq_mul, LinearMap.sum_apply, LinearMap.smul_apply,
    mul_comm] using congrArg (F.hull.eval x) (b.sum_repr ⟨f, F.le_hull f.2⟩)

theorem near (hk : k ∈ F.level 1) (x : Γ) :
    ∃ μ : ι → B.Adic, F.eval (k * x) = F.eval x + B.gen • ∑ j, μ j • F.eval (g j) := by
  obtain ⟨b, hb⟩ := h.exists_basis
  choose μ hμ using fun j => F.hull.dvd_of_mem_congruence hk.2 (b j).2 x
  refine ⟨μ, LinearMap.ext fun f => ?_⟩
  have at_ (y) : f.1 y = ∑ j, f.1 (g j) * (b j).1 y := by
    simpa only [map_sum, map_smul, hb, eval_apply, smul_eq_mul] using
      congrArg (F.hull.eval y) (b.sum_repr ⟨f, F.le_hull f.2⟩).symm
  simp only [eval_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul]
  rw [at_ x, at_ (k * x), Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by linear_combination f.1 (g j) * hμ j

end IsBasis

theorem surjective_eval (hf : f ∈ F.space) {y : Γ} (unit : IsUnit (f y)) (x : Γ) : Surjective (F.eval x) := by
  intro a
  obtain ⟨c, rfl⟩ := unit.dvd (a := a)
  exact ⟨c • F.ρ (x * y⁻¹) ⟨f, hf⟩, by simp [mul_comm, -map_mul]⟩

end FunctionLattice

open Classical in
def markWeight {ι : Type} (H : Subgroup Γ) (g : ι → Γ) (x : Γ) : NNReal :=
  if ∃ i, (g i)⁻¹ * x ∈ H then H.index else 0

theorem inv_mul_mul_mem_iff {H : Subgroup Γ} [h : H.Normal] {k : Γ} (hk : k ∈ H) (g x : Γ) :
    g⁻¹ * (k * x) ∈ H ↔ g⁻¹ * x ∈ H := by
  rw [h.mem_comm_iff, mul_assoc, mul_mem_cancel_left hk, h.mem_comm_iff]

theorem markWeight_mul {ι : Type} {H : Subgroup Γ} [H.Normal] (g : ι → Γ) {k : Γ} (hk : k ∈ H) (x : Γ) :
    markWeight H g (k * x) = markWeight H g x := by
  classical
  exact if_congr (by simp only [inv_mul_mul_mem_iff hk]) rfl rfl

theorem markWeight_translate {ι : Type} (H : Subgroup Γ) (g : ι → Γ) (γ x : Γ) :
    markWeight H (fun i => γ * g i) (γ * x) = markWeight H g x := by
  classical
  exact if_congr (by simp [mul_assoc]) rfl rfl

end FontaineMazurTheory.Boxes

import Mathlib

noncomputable section

namespace Maass

open MeasureTheory Filter Topology Pointwise

structure HaarGroup where
  carrier : Type
  [group : Group carrier]
  [topology : TopologicalSpace carrier]
  [topologicalGroup : IsTopologicalGroup carrier]
  [locallyCompact : LocallyCompactSpace carrier]
  [secondCountable : SecondCountableTopology carrier]
  [t2 : T2Space carrier]
  [measure : MeasureSpace carrier]
  [borel : BorelSpace carrier]
  [haar : (volume : Measure carrier).IsHaarMeasure]
  [right : (volume : Measure carrier).IsMulRightInvariant]

instance : CoeSort HaarGroup Type := ⟨HaarGroup.carrier⟩

attribute [instance] HaarGroup.group HaarGroup.topology HaarGroup.topologicalGroup HaarGroup.locallyCompact
  HaarGroup.secondCountable HaarGroup.t2 HaarGroup.measure HaarGroup.borel HaarGroup.haar HaarGroup.right

section

variable (G : HaarGroup) (P : Type) [MulAction G P]

def far : Filter P where
  sets := {s | ∃ (K : Set G) (F : Set P), IsCompact K ∧ F.Finite ∧ sᶜ ⊆ K • F}
  univ_sets := ⟨∅, ∅, by simp⟩
  sets_of_superset := fun ⟨K, F, c, f, h⟩ l => ⟨K, F, c, f, (Set.compl_subset_compl.2 l).trans h⟩
  inter_sets := fun ⟨K, F, c, f, h⟩ ⟨K', F', c', f', h'⟩ => ⟨K ∪ K', F ∪ F', c.union c', f.union f', by
    rw [Set.compl_inter]
    exact Set.union_subset (h.trans (Set.smul_subset_smul (by simp) (by simp))) (h'.trans (Set.smul_subset_smul (by simp) (by simp)))⟩

class LocallyFree : Prop where
  free : ∀ᶠ g : G in 𝓝 1, ∀ x : P, g • x = x → g = 1

class Points : Prop extends LocallyFree G P where
  nonempty : Nonempty P
  unbounded (x : P) : ∃ᶠ y in far G P, y ∈ MulAction.orbit G x

instance : LocallyFree G G := ⟨.of_forall fun g x h => by simpa using h⟩

structure Divisor where
  toFun : P → ℝ
  nonneg' (x) : 0 ≤ toFun x
  continuous' (x : P) : Continuous fun g : G => toFun (g • x)
  far' : ∀ᶠ x in far G P, toFun x = 0

abbrev Profile := Divisor G G

end

variable {G : HaarGroup} {P : Type} [MulAction G P]

theorem mem_far {s : Set P} : s ∈ far G P ↔ ∃ (K : Set G) (F : Set P), IsCompact K ∧ F.Finite ∧ sᶜ ⊆ K • F := .rfl

theorem far_self : far G G = cocompact G := by
  ext s; rw [mem_far, mem_cocompact']
  exact ⟨fun ⟨K, F, c, f, h⟩ => ⟨K * F, c.mul f.isCompact, h⟩, fun ⟨K, c, h⟩ => ⟨K, {1}, c, by simp, fun g m => ⟨g, h m, 1, rfl, mul_one g⟩⟩⟩

theorem tendsto_smul_far (g : G) : Tendsto (g • · : P → P) (far G P) (far G P) := by
  rintro s ⟨K, F, c, f, h⟩
  refine ⟨g⁻¹ • K, F, c.smul _, f, fun x m => ?_⟩
  obtain ⟨u, hu, y, hy, e⟩ := h m
  exact ⟨g⁻¹ * u, ⟨u, hu, rfl⟩, y, hy, by simp only [] at e ⊢; rw [mul_smul, e, inv_smul_smul]⟩

namespace Divisor

instance : FunLike (Divisor G P) P ℝ := ⟨toFun, by rintro ⟨⟩ ⟨⟩ h; congr⟩

variable {E E' : Divisor G P} {x : P}

@[ext] theorem ext (h : ∀ x, E x = E' x) : E = E' := DFunLike.ext _ _ h
@[simp] theorem coe_mk (f a b c) : ⇑(⟨f, a, b, c⟩ : Divisor G P) = f := rfl
@[simp] theorem nonneg (E : Divisor G P) (x) : 0 ≤ E x := E.nonneg' x
theorem continuous_orbit (E : Divisor G P) (x : P) : Continuous fun g : G => E (g • x) := E.continuous' x
theorem eventually_zero (E : Divisor G P) : ∀ᶠ x in far G P, E x = 0 := E.far'

def map₂ (f : ℝ → ℝ → ℝ) (E E' : Divisor G P) (n : ∀ a ≥ 0, ∀ b ≥ 0, 0 ≤ f a b := by intros; positivity)
    (c : Continuous fun p : ℝ × ℝ => f p.1 p.2 := by fun_prop) (z : f 0 0 = 0 := by simp) : Divisor G P :=
  ⟨fun x => f (E x) (E' x), fun x => n _ (E.nonneg x) _ (E'.nonneg x), fun x => c.comp ((E.continuous_orbit x).prodMk (E'.continuous_orbit x)),
    by filter_upwards [E.eventually_zero, E'.eventually_zero] with x a b; rw [a, b, z]⟩

instance instZero : Zero (Divisor G P) := ⟨0, fun _ => le_rfl, fun _ => continuous_const, by simp⟩
instance instAdd : Add (Divisor G P) := ⟨fun E E' => map₂ (fun a b => a + b) E E'⟩
instance : Max (Divisor G P) := ⟨fun E E' => map₂ max E E'⟩
instance : Min (Divisor G P) := ⟨fun E E' => map₂ min E E'⟩
instance instSub : Sub (Divisor G P) := ⟨fun E E' => map₂ (fun a b => max (a - b) 0) E E'⟩
instance : SMul ℝ (Divisor G P) := ⟨fun c E => map₂ (fun a _ => max c 0 * a) E E⟩
instance instSMulNat : SMul ℕ (Divisor G P) := ⟨fun n E => map₂ (fun a _ => n • a) E E⟩
instance : AddCancelCommMonoid (Divisor G P) := DFunLike.coe_injective.addCancelCommMonoid _ rfl (fun _ _ => rfl) fun _ _ => rfl
instance : PartialOrder (Divisor G P) := .lift _ DFunLike.coe_injective
instance : DistribLattice (Divisor G P) := DFunLike.coe_injective.distribLattice _ .rfl .rfl (fun _ _ => rfl) fun _ _ => rfl
instance : OrderBot (Divisor G P) := { bot := 0, bot_le := nonneg }

def lower (E : Divisor G P) (δ : ℝ) : Divisor G P := map₂ (fun a _ => max (a - max δ 0) 0) E E

instance instDistribMulActionCarrier : DistribMulAction G (Divisor G P) where
  smul g E := ⟨fun x => E (g⁻¹ • x), fun _ => E.nonneg _,
    fun x => by simpa [Function.comp_def, mul_smul] using (E.continuous_orbit x).comp (continuous_const_mul g⁻¹),
    (tendsto_smul_far g⁻¹).eventually E.eventually_zero⟩
  one_smul E := ext fun x => congrArg E (by simp)
  mul_smul g h E := ext fun x => congrArg E (by simp [mul_smul])
  smul_zero _ := rfl
  smul_add _ _ _ := rfl

theorem le_def : E ≤ E' ↔ ∀ x, E x ≤ E' x := .rfl
@[simp] theorem bot_eq_zero : (⊥ : Divisor G P) = 0 := rfl
@[simp] theorem zero_apply : (0 : Divisor G P) x = 0 := rfl
@[simp] theorem add_apply : (E + E') x = E x + E' x := rfl
@[simp] theorem sup_apply : (E ⊔ E') x = max (E x) (E' x) := rfl
@[simp] theorem inf_apply : (E ⊓ E') x = min (E x) (E' x) := rfl
@[simp] theorem sub_apply : (E - E') x = max (E x - E' x) 0 := rfl
@[simp] theorem smul_apply {c : ℝ} : (c • E) x = max c 0 * E x := rfl
@[simp] theorem nsmul_apply {n : ℕ} : (n • E) x = n * E x := nsmul_eq_mul n (E x)
@[simp] theorem lower_apply {δ} : E.lower δ x = max (E x - max δ 0) 0 := rfl
@[simp] theorem translate_apply {g : G} : (g • E) x = E (g⁻¹ • x) := rfl

def ofFun (f : G → ℝ) (n : ∀ g, 0 ≤ f g) (c : Continuous f) (s : HasCompactSupport f) : Profile G :=
  ⟨f, n, fun x => c.comp (continuous_mul_const x), by
    rw [far_self, ← coclosedCompact_eq_cocompact]; exact hasCompactSupport_iff_eventuallyEq.1 s⟩

@[simp] theorem coe_ofFun (f : G → ℝ) (n c s) : ⇑(ofFun f n c s) = f := rfl

@[fun_prop] theorem continuous (ψ : Profile G) : Continuous ψ := by simpa using ψ.continuous_orbit 1

theorem hasCompactSupport (ψ : Profile G) : HasCompactSupport ψ := by
  rw [hasCompactSupport_iff_eventuallyEq, coclosedCompact_eq_cocompact, ← far_self]; exact ψ.eventually_zero

def star (ψ : Profile G) : Profile G :=
  ofFun (fun g => ψ g⁻¹) (by simp) (by fun_prop) (ψ.hasCompactSupport.comp_homeomorph (.inv G))

@[simp] theorem star_apply (ψ : Profile G) (g) : ψ.star g = ψ g⁻¹ := rfl

variable [LocallyFree G P]

theorem _root_.Maass.finite_smul_eq {K : Set G} (c : IsCompact K) (x y : P) : {u ∈ K | u • x = y}.Finite := by
  obtain ⟨V, n, h⟩ := exists_nhds_split_inv (LocallyFree.free (G := G) (P := P))
  obtain ⟨s, -, l⟩ := c.elim_nhds_subcover (fun g => (· / g) ⁻¹' V) fun g _ => (continuous_div_right' g).continuousAt.preimage_mem_nhds (by simpa)
  refine (s.finite_toSet.biUnion (t := fun g => {u | u / g ∈ V ∧ u • x = y}) fun g _ => Set.Subsingleton.finite ?_).subset fun u m => ?_
  · intro u a u' b
    simpa [div_eq_one] using h _ a.1 _ b.1 y (by rw [div_div_div_cancel_right, div_eq_mul_inv, mul_smul, inv_smul_eq_iff.2 b.2.symm, a.2])
  · simpa [m.2] using l m.1

theorem finsum_smul_eq (f : G → ℝ) (g : G) (x y : P) : ∑ᶠ (u : G) (_ : u • x = g • y), f u = ∑ᶠ (u : G) (_ : u • x = y), f (g * u) := by
  rw [← finsum_comp_equiv (.mulLeft g)]; simp [mul_smul]

def about (ψ : Profile G) (x : P) : Divisor G P where
  toFun y := ∑ᶠ (u : G) (_ : u • x = y), ψ u
  nonneg' _ := finsum_nonneg fun _ => finsum_nonneg fun _ => ψ.nonneg _
  continuous' y := by
    simp only [finsum_smul_eq]; simp only [← finsum_subtype_eq_finsum_cond]
    refine continuous_finsum (by fun_prop) fun g => ?_
    obtain ⟨K, c, n⟩ := exists_compact_mem_nhds g
    refine ⟨K, n, ((finite_smul_eq (c.inv.mul ψ.hasCompactSupport) x y).preimage Subtype.val_injective.injOn).subset ?_⟩
    rintro u ⟨h, a, b⟩
    exact ⟨⟨h⁻¹, by simpa, _, subset_tsupport ψ a, by simp⟩, u.2⟩
  far' := ⟨tsupport ψ, {x}, ψ.hasCompactSupport, by simp, fun y h => by
    obtain ⟨u, e, n⟩ := exists_ne_zero_of_finsum_mem_ne_zero (s := {u : G | u • x = y}) h
    exact ⟨u, subset_tsupport ψ n, x, rfl, e⟩⟩

theorem about_apply (ψ : Profile G) (x y : P) : ψ.about x y = ∑ᶠ (u : G) (_ : u • x = y), ψ u := rfl

@[irreducible] def mass (E : Divisor G P) : ℝ :=
  sSup {m | ∃ (n : ℕ) (ψ : Fin n → Profile G) (x : Fin n → P), ∑ i, (ψ i).about (x i) = E ∧ ∑ i, ∫ g, ψ i g = m}

end Divisor

variable (G) in
def thin : Filter (Profile G) := comap (fun α => (fun g => (g, α g)) '' Function.support α) (𝓝 (1, 0)).smallSets ⊓ 𝓟 {0}ᶜ

def Margin (γ : Profile G) (A E : Divisor G P) : Prop := ∀ u x, 0 < γ u → 0 < A x → γ u + A x ≤ E (u • x)

def IsBox [LocallyFree G P] (ψ : Profile G) (A B : Divisor G P) : Prop := ∀ y x, 0 < A y → 0 < B x → A y + B x ≤ ψ.about x y

end Maass

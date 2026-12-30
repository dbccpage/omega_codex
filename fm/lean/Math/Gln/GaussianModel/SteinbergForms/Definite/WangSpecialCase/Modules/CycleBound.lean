import Gln.GaussianModel.SteinbergForms.Definite.WangSpecialCase.Modules.VanishingLines
import Gln.GaussianModel.SteinbergForms.Minors.Nets.GermBound

noncomputable section
namespace SteinbergForms.Minors.Modules.TranslatedGraphModules
open Maass SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergRankThree.Picard SteinbergRankThree.Picard.Relations Filter MvPolynomial
open SteinbergRankThree.Bundles (IsUnitFn fine)
open scoped NNReal
variable [Datum] {σ : Scale} {ι κ : Type} [Fintype ι] [Fintype κ]

variable (ι) in
abbrev Poly : Type := MvPolynomial (Lines ι) ℝ

def Positive (μ : Lines ι) : Prop := ∀ g z, 0 < μ.1.ω g z

variable (ι) in
structure Germ extends Minors.Germ ι

namespace Germ
variable (o : Germ ι)

inductive Relation : Poly ι → Prop
  | add (μ ν : Lines ι) : Relation (X (μ + ν) - X μ - X ν)
  | apart {k : ℕ} (μ ν : Fin k → Lines ι) (f : Fin k → (ι → Hs₂) → Cl) : (∀ i, IsFn ⊥ (f i)) → (∀ i, Positive (ν i) ∨ IsUnitFn (f i)) →
    (∀ᶠ g in o.𝒰, ∀ z ∈ o.star, (∀ i, ‖f i z‖₊ * (ν i).1.ω g z ≤ (μ i).1.ω g z) ∧ ∃ i, ‖f i z‖₊ * (ν i).1.ω g z = (μ i).1.ω g z) →
      Relation (∏ i, (X (μ i) - X (ν i)))

def ideal : Ideal (Poly ι) := .span {x | o.Relation x}

def R : Type := Poly ι ⧸ o.ideal

instance : CommRing o.R := inferInstanceAs (CommRing (Poly ι ⧸ o.ideal))

instance : Algebra ℝ o.R := inferInstanceAs (Algebra ℝ (Poly ι ⧸ o.ideal))

def res : Poly ι →ₐ[ℝ] o.R := Ideal.Quotient.mkₐ ℝ o.ideal

theorem res_eq_zero {x} : o.res x = 0 ↔ x ∈ o.ideal := Ideal.Quotient.eq_zero_iff_mem

end Germ

def Bounded (χ : Poly ι →ₗ[ℝ] ℝ) : Prop := ∀ T : Finset (Poly ι), ∃ C, ∀ x,
  (∀ o : Germ ι, ∃ c : Poly ι → ℝ, (∀ t, |c t| ≤ 1) ∧ o.res x = ∑ t ∈ T, c t • o.res t) → |χ x| ≤ C

structure IsCycle (χ : Poly ι →ₗ[ℝ] ℝ) : Prop where
  bounded : Bounded χ
  vertical {μ ν : Lines ι} : Line.Like μ.1 ν.1 → ∀ x, χ (X μ * x) = χ (X ν * x)

theorem IsCycle.mul_right {χ : Poly ι →ₗ[ℝ] ℝ} (h : IsCycle χ) (y : Poly ι) : IsCycle (χ ∘ₗ LinearMap.mulRight ℝ y) := by
  classical
  refine ⟨fun T => ?_, fun l x => by simpa [mul_assoc] using h.vertical l (x * y)⟩
  obtain rfl | p := eq_or_ne y 0
  · exact ⟨0, by simp⟩
  have inj := mul_left_injective₀ p
  refine (h.bounded (T.image (· * y))).imp fun C h x k => h _ fun o => ?_
  obtain ⟨c, l, e⟩ := k o
  refine ⟨c ∘ Function.invFun (· * y), fun _ => l _, ?_⟩
  simp only [Finset.sum_image inj.injOn, Function.comp, show ∀ t, Function.invFun (· * y) (t * y) = t from Function.leftInverse_invFun inj,
    LinearMap.mulRight_apply, map_mul, e, Finset.sum_mul, smul_mul_assoc]

namespace Nets
open Minors.Nets

section
open SteinbergForms.Lam Set Topology
variable {A B : Set ((ι → LeafGroup) × (ι → Hs₂))}

variable (σ A) in
inductive Primitive : Poly ι → Prop
  | add (μ ν : Lines ι) : Primitive (X (μ + ν) - X μ - X ν)
  | cover {n : ℕ} (ν μ : Fin n → Lines ι) (U : Fin n → Set _) : (∀ i, (ν i).1.Unit σ (μ i).1 (U i)) → A ⊆ ⋃ i, U i → Primitive (∏ i, (X (μ i) - X (ν i)))

variable (σ A) in
def ideal : Ideal (Poly ι) := .span {x | Primitive σ A x}

theorem ideal_le (s : ∀ x ∈ A, ∃ γ : ι → Γ, γ • x ∈ B) : ideal σ B ≤ ideal σ A := Ideal.span_mono fun
  | _, .add μ ν => .add μ ν
  | _, .cover ν μ _ u c => .cover ν μ _ (fun i => (u i).orbit) fun x m => let ⟨γ, m⟩ := s x m; mem_iUnion.2 ((mem_iUnion.1 (c m)).imp fun _ m => ⟨γ, m⟩)

variable (σ A) in
theorem exists_obeys : ∃ φ, Obeys σ (admissible ι) A φ ∧ ∀ μ : Lines ι, φ μ = Ideal.Quotient.mk (ideal σ A) (X μ) := by
  obtain ⟨φ, e⟩ : ∃ φ : PiLine ι → _, ∀ μ : Lines ι, φ μ = Ideal.Quotient.mk (ideal σ A) (X μ) := 
    ⟨Function.extend Subtype.val _ 0, Subtype.val_injective.extend_apply _ _⟩
  have z {x} (h : Primitive σ A x) : Ideal.Quotient.mk (ideal σ A) x = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span h)
  exact ⟨φ, ⟨fun a b => by simpa [← e, sub_sub, sub_eq_zero] using z (.add ⟨_, a⟩ ⟨_, b⟩),
    fun a b u c => by simpa [← e] using z (.cover (fun i => ⟨_, a i⟩) (fun i => ⟨_, b i⟩) _ u c)⟩, e⟩

theorem ideal_mono {Z W : Set (ι → LeafGroup)} (l : W ⊆ Z) {Y : Set (ι → Hs₂)} : ideal σ (Z ×ˢ Y) ≤ ideal σ (W ×ˢ Y) :=
  ideal_le fun x p => ⟨1, by rw [one_smul]; exact ⟨l p.1, p.2⟩⟩

variable (σ) in
theorem exists_mem_ideal {o : Germ ι} {x} (h : x ∈ o.ideal) : ∃ Z ∈ o.𝒰, MeasurableSet Z ∧ x ∈ ideal σ (Z ×ˢ {z | bump o.v z ≤ 1}) := by
  induction h using Submodule.span_induction with
  | zero => exact ⟨_, univ_mem, .univ, zero_mem _⟩
  | add _ _ _ _ a b =>
    obtain ⟨_, u, p, a⟩ := a; obtain ⟨_, v, q, b⟩ := b
    exact ⟨_, inter_mem u v, p.inter q, add_mem (ideal_mono inter_subset_left a) (ideal_mono inter_subset_right b)⟩
  | smul c _ _ a => exact a.imp fun _ h => ⟨h.1, h.2.1, Ideal.mul_mem_left _ c h.2.2⟩
  | mem _ r =>
    obtain ⟨μ, ν⟩ | ⟨μ, ν, f, fn, kind, h⟩ := r; · exact ⟨_, univ_mem, .univ, Ideal.subset_span (.add μ ν)⟩
    have S {k} (μ : Fin k → Lines ι) := eventually_all.2 fun i => ((μ i).1.step 2).fine
    obtain ⟨Z, u, meas, c, ⟨k, s, t⟩, g₀, m₀, h⟩ := o.exists_fine ((admissible_closed.relation (σ := σ) (domain_le_one (nef_bump _) (bump_subset o.v))
      (fun i => (μ i).2) (fun i => (ν i).2) fn kind).and ((S μ).and (S ν))) h
    refine ⟨Z, u, meas, ?_⟩
    obtain ⟨φ, ob, e⟩ := exists_obeys σ (Z ×ˢ {z | bump o.v z ≤ 1})
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    simpa [e] using k meas c (fun g a z b => by
      have s (i) : (μ i).1.ω g z = (μ i).1.ω g₀ z := congrFun (s i g a g₀ m₀) ⟨z, bump_subset _ b⟩
      have t (i) : (ν i).1.ω g z = (ν i).1.ω g₀ z := congrFun (t i g a g₀ m₀) ⟨z, bump_subset _ b⟩
      simp only [s, t]; exact h z (mem_star b)) φ ob

variable (σ) in
theorem exists_cuts {x : Germ ι → Poly ι} (h : ∀ o : Germ ι, o.res (x o) = 0) :
    ∃ (κ : Type) (_ : Fintype κ) (c : κ → Cut (admissible ι)), (∀ y, ∃ j, y ∈ (c j).core) ∧ ∀ j, ∃ o, x o ∈ ideal σ (c j).support := by
  have k (o : Germ ι) : ∃ Z ∈ o.𝒰, ∃ c : Cut (admissible ι), x o ∈ ideal σ c.support ∧
      ∀ (γ : ι → Γ) g z, γ • g ∈ Z → ℓ * bump o.v (γ • z) ≤ 1 → (g, z) ∈ c.core := by
    obtain ⟨W, w, meas, h⟩ := exists_mem_ideal σ (o.res_eq_zero.1 (h o))
    obtain ⟨Z, u, p, q, ⟨k, s⟩, g, a, b⟩ :=
      o.exists_fine ((admissible_closed.exists_cut (nef_bump _) (bump_subset o.v)).and (SteinbergRankThree.Bundles.fine_subset meas)) w
    obtain ⟨c, core, supp⟩ := k p q
    exact ⟨Z, u, c, ideal_le supp (ideal_mono (s g a b) h), core⟩
  choose Z u c mem core using k
  obtain ⟨C, cpt, cover⟩ := exists_bump_le ι
  choose S s using fun v => finite_of_ultrafilters (C := C) (fun o : {o : Germ ι // o.v = v} => Z o) fun 𝒰 p => ⟨⟨⟨𝒰, ⟨C, p, cpt⟩, v⟩, rfl⟩, u ⟨𝒰, _, v⟩⟩
  classical
  refine ⟨Σ v, S v, inferInstance, fun j => c j.2, fun (g, z) => ?_, fun _ => ⟨_, mem _⟩⟩
  obtain ⟨γ, p, v, l⟩ := cover g z
  obtain ⟨o, a, b⟩ := s v _ p
  exact ⟨⟨v, o, a⟩, core o γ g z b (o.2.symm ▸ l)⟩

end

open Finset
variable {p : (cox σ ι).Point} {ν μ ξ : Lines ι} {f t : Scalars σ ι}

def Takes (ν μ : Lines ι) (f : Scalars σ ι) : Prop := ∀ w : Step, IsSect ν.1 μ.1 w (f w)

theorem Takes.mem (h : Takes ν μ f) (m : t ∈ (cox σ ι).sec (ξ + ν)) : f * t ∈ (cox σ ι).sec (ξ + μ) := fun w =>
  (m w).trans (add_comm ν ξ ▸ add_comm μ ξ ▸ (h w).shift ξ)

variable (p) in
def Vanishes (ν μ : Lines ι) (f : Scalars σ ι) : Prop := ∀ ξ, ∀ t ∈ (cox σ ι).sec (ξ + ν), f * t ∈ p.zero (ξ + μ)

theorem Takes.vanishes (h : Takes ν μ f) (m : t ∈ (cox σ ι).sec (ξ + ν)) (n : t ∉ p.zero (ξ + ν)) (z : f * t ∈ p.zero (ξ + μ)) : Vanishes p ν μ f := by
  refine fun ζ s k => ((p.mul (h.mem k) m).1 ?_).resolve_right n
  convert (p.mul (h.mem m) k).2 (.inl z) using 1; exacts [congrArg _ (by abel), by ring]

variable (ι) in
abbrev ample : Lines ι := ⟨_, polar_mem⟩

variable (σ) in
theorem exists_net (μ : Lines ι) : ∃ (n : ℕ) (x : Fin n → Scalars σ ι), (cox σ ι).IsNet (ample ι + μ) x := exists_isNet σ (Line.wide_polar.add_right μ.1)

variable (p) in
theorem exists_not_vanishes {ν μ : κ → Lines ι} {f : κ → Scalars σ ι} (h : ∀ i (w : Step), IsPower (ν i).1 (μ i).1 w (f i w))
    (cover : ∀ (w : Step) x, ∃ i, x ∈ units (ν i).1 (μ i).1 w (f i w)) : ∃ i, ¬Vanishes p (ν i) (μ i) (f i) := by
  classical
  choose n x net using fun i => exists_net σ (∑ j ∈ univ.erase i, μ j + ν i)
  have e (i) : ample ι + ∑ j ∈ univ.erase i, μ j + μ i = ample ι + ∑ j, μ j := by rw [add_assoc, sum_erase_add _ _ (mem_univ i)]
  simp only [← add_assoc] at net
  have k (w : Step) : IsNet (ample ι + ∑ j, μ j).1 w fun c : Σ i, Fin (n i) => f c.1 w * x c.1 c.2 w := by
    refine ⟨fun ⟨i, c⟩ => (((net i).2 w).power c).trans ?_, fun y => ?_⟩
    · rw [← e i, add_comm _ (ν i), add_comm _ (μ i)]; exact (h i w).shift _
    obtain ⟨i, a⟩ := cover w y
    obtain ⟨c, b⟩ := ((net i).2 w).cover y
    exact ⟨⟨i, c⟩, units_trans ⟨b, by rw [← e i, add_comm _ (ν i), add_comm _ (μ i)]; exact units_shift _ a⟩⟩
  obtain ⟨m, ⟨u⟩⟩ := Finite.exists_equiv_fin (Σ i, Fin (n i))
  obtain ⟨c, z⟩ := p.net (μ := ample ι + ∑ j, μ j) (x := (fun c : Σ i, Fin (n i) => f c.1 * x c.1 c.2) ∘ u.symm)
    ⟨Line.wide_polar.add_right _, fun w => (k w).comp u.symm.surjective⟩
  exact ⟨(u.symm c).1, fun v => z (e _ ▸ v _ _ ((cox σ ι).net_mem (net _) _))⟩

theorem takes (c : Cut (admissible ι)) : Takes (σ := σ) c.low c.high 1 := fun _ => (IsPower.of_le c.like.1.factor c.le).1

variable (p) in
theorem exists_vanishes {c : κ → Cut (admissible ι)} (cover : ∀ y, ∃ j, y ∈ (c j).core) : ∃ j, Vanishes p (c j).low (c j).high 1 := by
  classical
  by_contra! h
  have k (s : Finset κ) : ∀ ξ, ∀ t ∈ (cox σ ι).sec (ξ + ∑ j ∈ s, (c j).low), t ∈ p.zero (ξ + ∑ j ∈ s, (c j).high) → t ∈ p.zero (ξ + ∑ j ∈ s, (c j).low) := by
    induction s using Finset.cons_induction with
    | empty => exact fun _ _ _ => id
    | cons j s _ ih =>
      intro ξ t m z
      rw [sum_cons, ← add_assoc] at m z ⊢; rw [add_right_comm] at m ⊢
      refine by_contra fun n => h j ((takes (c j)).vanishes m n ?_)
      rw [add_right_comm]; exact ih _ _ (add_right_comm ξ .. ▸ (takes (c j)).mem m) (by rwa [one_mul])
  obtain ⟨n, x, net⟩ := exists_net σ (∑ j, (c j).low)
  obtain ⟨i, z⟩ := p.net net
  have m := (cox σ ι).net_mem net i
  have inv : Takes (σ := σ) (∑ j, (c j).low) (∑ j, (c j).high) fun w i _ _ => (ℓ : Cl)⁻¹ ^ expo w i := fun w => by
    refine (IsPower.of_pow SteinbergRankThree.Bundles.IsUnitFn.ell.2 (by simp [(c _).like.1.factor]) fun g z => ?_).1
    obtain ⟨j, l⟩ := cover (g, z)
    simp only [AddSubmonoid.coe_finsetSum, Line.sum_ω, ← mul_prod_erase _ _ (mem_univ j), ← mul_assoc]
    exact mul_le_mul' (by simpa [Cut.core] using l) (prod_le_prod fun j _ => (c j).le g z)
  refine z (k _ _ _ m ?_)
  convert (p.mul (cox σ ι).ϖ_mem (inv.mem m)).2 (.inl p.ϖ_mem) using 1; · rw [zero_add]
  ext; simp [cox, NeZero.ne ℓ]

theorem ideal_le_relations (c : Cut (admissible ι)) {Z : Set (cox σ ι).Point} (v : ∀ p ∈ Z, Vanishes p c.low c.high 1) :
    ideal σ c.support ≤ (cox σ ι).relations Z := by
  have add (μ ν : Lines ι) : X (μ + ν) - X μ - X ν ∈ (cox σ ι).relations Z := Ideal.subset_span (.inl ⟨μ, ν, rfl⟩)
  refine Ideal.span_le.2 ?_
  rintro _ (⟨μ, ν⟩ | @⟨n, ν, μ, U, u, cover⟩); · exact add μ ν
  choose f power unit using fun i (w : Step) => u i w w.2
  choose m x net using fun i => exists_net σ (ν i)
  have : ∏ i, (X (ample ι + μ i) - X (ample ι + ν i)) ∈ (cox σ ι).relations Z := by
    have t (i) : Takes (ν i) (μ i) (f i) := fun w => (power i w).1
    refine Ideal.subset_span (.inr ⟨_, _, _, _, ⟨m, x, fun i c => f i * x i c, net, fun i c => (t i).mem ((cox σ ι).net_mem (net i) c), fun p z =>
      ⟨fun _ _ _ => by convert zero_mem (p.zero _) using 1; ring, ?_⟩⟩, rfl⟩)
    obtain ⟨_ | i, h⟩ := exists_not_vanishes p (κ := Option (Fin n)) (ν := (·.elim c.low ν)) (μ := (·.elim c.high μ)) (f := (·.elim 1 f))
      (Option.rec (fun _ => .of_le c.like.1.factor c.le) power) fun w y => (em (y ∈ c.support)).elim
        (fun s => let ⟨i, m⟩ := Set.mem_iUnion.1 (cover s); ⟨some i, unit i w m⟩) fun s => ⟨none, by simp [units, not_not.1 s]⟩
    · exact (h (v p z)).elim
    exact ⟨i, (p.net (net i)).imp fun c n z => h ((t i).vanishes ((cox σ ι).net_mem (net i) c) n z)⟩
  simp only [SetLike.mem_coe, ← Ideal.Quotient.eq_zero_iff_mem, map_prod, map_sub, sub_sub, sub_eq_zero, map_add] at add this ⊢
  simpa only [add, add_sub_add_left_eq_sub] using this

theorem bounded {χ : Poly ι →ₗ[ℝ] ℝ} (h : (cox σ ι).IsLocal χ) : Bounded χ := fun T => by
  classical
  refine (h T).imp fun K h r k => h r fun p => ?_
  choose a small mem using k
  obtain ⟨κ, _, c, cover, k⟩ := exists_cuts σ (x := fun o => r - ∑ t ∈ T, a o t • t) fun o => by simp [mem o]
  obtain ⟨j, v⟩ := exists_vanishes p cover
  obtain ⟨⟨q, m⟩, n, x, net⟩ := And.intro (k j) (exists_net σ (c j).low)
  refine ⟨univ.image fun i => (ample ι + (c j).high, x i), forall_mem_image.2 fun i _ => one_mul (x i) ▸ v _ _ ((cox σ ι).net_mem net i), a q, small q,
    ideal_le_relations _ (fun p z => ?_) m⟩
  obtain ⟨i, n⟩ := p.net net
  exact (takes (c j)).vanishes ((cox σ ι).net_mem net i) n ((one_mul (x i)).symm ▸ forall_mem_image.1 z (mem_univ i))

end Nets
end SteinbergForms.Minors.Modules.TranslatedGraphModules

import Gln.GaussianModel.SteinbergForms.FilledFibre.Stokes.RightFractions
import Gln.GaussianModel.SteinbergForms.FilledFibre.Stokes.RegularForms
import Gln.GaussianModel.SteinbergForms.FilledFibre.Forms.Monomials

noncomputable section
namespace SteinbergForms.Filling.Stokes
open GaussianFoundations Maass RankTwoForms MeasureTheory MulOpposite Filter Topology Set SteinbergForms.Leaf SteinbergForms.Leaf.Setting
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop (Deep Small deep_zero_iff)
open SteinbergRankThree.Datum (ℓ)
open scoped NNReal Pointwise MatrixGroups
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L : Setting K (m + 1) Γ G} {A : Leaf.Annulus} {W : Walls m} {D E F : Divisor (m + 1)}
  {S T : Set Site} {φ ψ : G × Pt (m + 1) → ℝ}

variable (L) in
structure Region where
  A : Leaf.Annulus
  Z : AnnulusStageData L A
  𝒦 : Ultrafilter ℕ
  [grows : Grows 𝒦.1]
  sites : Set Site
  countable : sites.Countable

theorem AnnulusStageData.ValuationGe₂.sup {Z : AnnulusStageData L A} {l : Filter ℕ} {a} (h : Z.ValuationGe₂ W l a φ) (k : Z.ValuationGe₂ W l a ψ) : Z.ValuationGe₂ W l a (φ ⊔ ψ) := fun q => by
  filter_upwards [h q, k q] with j h k x i using max_rec' (fun t => Small (min q.depth (t - q.err)) q.err (a j x)) (h x i) (k x i)

namespace Region
attribute [instance] grows
variable [m.AtLeastTwo] (X : Region L)

abbrev AnnulusValuationGe := X.Z.ValuationGe₂ (coords m) X.𝒦.1

def forms : Subring (ℕ → G × Pt (m + 1) → Bop K) where
  carrier := {a | a ∈ X.Z.regular X.𝒦 ⊓ off K m G X.sites ∧ ∃ χ, Nef X.A χ ∧ X.AnnulusValuationGe a (χ ·.2)}
  zero_mem' := ⟨zero_mem _, _, .const 0, .zero⟩
  one_mem' := ⟨one_mem _, _, .const 0, .one⟩
  neg_mem' := fun ⟨a, _, n, g⟩ => ⟨neg_mem a, _, n, g.neg⟩
  add_mem' := fun ⟨a, _, n, g⟩ ⟨b, _, o, h⟩ => ⟨add_mem a b, _, n.inf o, (g.mono fun _ => inf_le_left).add (h.mono fun _ => inf_le_right)⟩
  mul_mem' := fun ⟨a, _, n, g⟩ ⟨b, _, o, h⟩ => ⟨mul_mem a b, _, n.add o, g.mul h (AnnulusStageData.tame a.1) (AnnulusStageData.tame b.1)⟩

variable {X} in
theorem ge_mul {a b : X.forms} (h : X.AnnulusValuationGe a.1 φ) (k : X.AnnulusValuationGe b.1 ψ) : X.AnnulusValuationGe (a * b).1 (φ + ψ) := h.mul k (AnnulusStageData.tame a.2.1.1) (AnnulusStageData.tame b.2.1.1)

def units (S : Set Site) : Submonoid X.forms where
  carrier := {p | p.1 ∈ off K m G S ∧ X.AnnulusValuationGe p.1 0 ∧ (p = 1 ∨ X.Z.Injective X.𝒦 p.1)}
  one_mem' := ⟨one_mem _, .one, .inl rfl⟩
  mul_mem' {p q} a b := ⟨mul_mem a.1 b.1, (ge_mul a.2.1 b.2.1).mono (by simp), a.2.2.elim (fun e => by simpa [e] using b.2.2) fun h =>
    .inr (b.2.2.elim (fun e => by rwa [e, mul_one]) (h.mul · p.2.1.1 q.2.1.1))⟩

def above (S : Set Site) (φ : G × Pt (m + 1) → ℝ) : AddSubgroup X.forms where
  carrier := {a | a.1 ∈ off K m G S ∧ X.AnnulusValuationGe a.1 φ}
  zero_mem' := ⟨zero_mem _, .zero⟩
  neg_mem' a := ⟨neg_mem a.1, a.2.neg⟩
  add_mem' a b := ⟨add_mem a.1 b.1, a.2.add b.2⟩

omit [m.AtLeastTwo] [Group G] [TopologicalSpace G] [MeasureSpace G] in
theorem off_anti (l : S ⊆ T) : off K m G T ≤ off K m G S := fun _ h i x => (h i x).mono (compl_subset_compl.2 l)

theorem units_anti (l : S ⊆ T) : X.units T ≤ X.units S := fun _ => And.imp_left (off_anti l ·)

theorem exists_form {a χ} (h : a ∈ X.Z.regular X.𝒦 ⊓ off K m G (X.sites ∪ S)) (n : Nef X.A χ) (g : X.AnnulusValuationGe a (χ ·.2)) : ∃ b : X.forms, b.1 = a ∧ a ∈ off K m G S :=
  ⟨⟨a, ⟨h.1, off_anti subset_union_left h.2⟩, χ, n, g⟩, rfl, off_anti subset_union_right h.2⟩

theorem mem_regular {a : X.forms} (h : a.1 ∈ off K m G S) : a.1 ∈ X.Z.regular X.𝒦 ⊓ off K m G (X.sites ∪ S) :=
  ⟨a.2.1.1, fun i x => compl_union .. ▸ (a.2.1.2 i x).inter (h i x)⟩

def null : Set X.forms := {a | X.Z.Zero X.𝒦 a.1}

theorem numerators {R : Type} [_root_.Ring R] {ρ : X.forms →+* R} (z : ∀ {a b}, a - b ∈ X.null → ρ a = ρ b) (c : S.Countable) (φ) :
    Numerators ρ (X.units S) (X.above S φ) := by
  refine ⟨fun a b => ⟨mul_mem a.1 b.1, (ge_mul a.2 b.2.1).mono (by simp)⟩, fun {p f} a b => ?_⟩
  obtain rfl | inj := a.2.2
  · exact ⟨1, one_mem _, f, b, by simp⟩
  obtain ⟨χ, n, g⟩ := f.2.2
  obtain ⟨_, hu, _, hw, i, x, y, e⟩ := AnnulusStageData.ore (X.countable.union c) (X.mem_regular a.1) inj a.2.1 (X.mem_regular b.1) n g (b.2.sup g)
  obtain ⟨u, rfl, hu⟩ := X.exists_form hu (.const 0) x
  obtain ⟨w, rfl, hw⟩ := X.exists_form hw n (y.mono le_sup_right)
  exact ⟨u, ⟨hu, x, .inr i⟩, w, ⟨hw, y.mono le_sup_left⟩, by simpa using (z (a := f * u) (b := p * w) e).symm⟩

theorem numerators_top {R : Type} [_root_.Ring R] {ρ : X.forms →+* R} (z : ∀ {a b}, a - b ∈ X.null → ρ a = ρ b) : Numerators ρ (X.units ∅) ⊤ :=
  ⟨by simp, fun {_ f} a _ => let ⟨u, i, w, _, e⟩ := (X.numerators z countable_empty _).swap a (q := f) ⟨fun _ _ => by simp [Bop.On], f.2.2.choose_spec.2⟩; ⟨u, i, w, trivial, e⟩⟩

def B : Type := (X.numerators_top (toLocal_eq (U := X.units ∅))).ring

instance : _root_.Ring X.B := inferInstanceAs (_root_.Ring (Numerators.ring _))

def incl : X.forms →+* X.B := Numerators.incl _

variable {X}

theorem incl_eq {a b} (h : a - b ∈ X.null) : X.incl a = X.incl b := Subtype.ext (toLocal_eq h)

theorem isUnit_incl {u} (h : u ∈ X.units S) : IsUnit (X.incl u) :=
  have h := X.units_anti (empty_subset S) h
  have k := isUnit_toLocal (N := X.null) h
  ⟨⟨X.incl u, ⟨k.unit⁻¹.1, u, h, 1, trivial, by simp⟩, Subtype.ext k.mul_val_inv, Subtype.ext k.val_inv_mul⟩, rfl⟩

theorem isFrac_top (b : X.B) : IsFrac X.incl (X.units ∅) ⊤ b := let ⟨u, i, q, j, e⟩ := b.2; ⟨u, i, q, j, Subtype.ext e⟩

theorem exists_lift {R : Type*} [_root_.Ring R] (τ : X.forms →+* R) (ker : ∀ a ∈ X.null, τ a = 0) (unit : ∀ u ∈ X.units ∅, IsUnit (τ u)) :
    ∃ φ : X.B →+* R, ∀ a, φ (X.incl a) = τ a := let ⟨φ, h⟩ := exists_fromLocal τ ker unit; ⟨φ.comp (Subring.subtype _), h⟩

attribute [irreducible] B incl

theorem commute_frac {P} {a b : X.B} (h : IsFrac X.incl (X.units S) P b) (l : ∀ q ∈ P, q.1 ∈ off K m G S)
    (k : ∀ q : X.forms, q.1 ∈ off K m G S → Commute a (X.incl q)) : Commute a b :=
  let ⟨u, i, q, j, e⟩ := h
  (isUnit_incl i).mul_left_injective (show a * b * _ = b * a * _ by rw [mul_assoc, e, mul_assoc, k u i.1, ← mul_assoc, e, k q (l q j)])

theorem commute_incl {a b : X.forms} (h : ∀ i x, (a.1 i x).On S) (k : b.1 ∈ off K m G S) : Commute (X.incl a) (X.incl b) :=
  Commute.map (show a * b = b * a from Subtype.ext (funext₂ fun i x => ((h i x).commute (k i x) disjoint_compl_right).eq)) _

variable (X)

def const (c : Bop K) (o : c.On (L.sites ∪ X.sites)ᶜ) : X.forms :=
  have d := Eventually.of_forall (f := X.𝒦.1) fun _ => c.exists_deep.choose_spec
  ⟨fun _ _ => c, ⟨Subring.subset_closure ⟨fun _ => let ⟨_, s, k⟩ := c.exists_on; ⟨_, inter_subset_right, s.mono inter_subset_left, fun _ => k.inter (o.mono (by simp))⟩,
    .inr ⟨_, _, d, rfl⟩⟩, fun _ _ => o.mono (by simp)⟩, _, .const _, .const d⟩

theorem commute_const {c : Bop K} (h : c.On ∅) (o b) : Commute (X.incl (X.const c o)) b :=
  commute_frac (isFrac_top b) (fun _ _ _ _ => by simp [Bop.On]) fun _ => commute_incl fun _ _ => h

def rat (_ : Region L) : ℚ →+* Bop K := (HasRationals.of_adic (K := K) σ).out.choose

theorem const_above {x : Bop K} {t} (o) (h : x.On Sᶜ) (d : Deep t x) : X.const x o ∈ X.above S fun _ => t :=
  ⟨fun _ _ => h, .const (c := fun _ => x) (.of_forall fun _ => d)⟩

theorem mul_above {a b} (h : a ∈ X.above S φ) (k : b ∈ X.above S ψ) {χ} (l : ∀ x, χ x ≤ φ x + ψ x) : a * b ∈ X.above S χ := ⟨mul_mem h.1 k.1, (ge_mul h.2 k.2).mono l⟩

instance : Algebra ℚ X.B := RingHom.toAlgebra' (X.incl.comp ((((Pi.constRingHom _ _).comp (Pi.constRingHom _ _)).comp X.rat).codRestrict _ fun x =>
  (X.const _ (FilledFibreForms.on_rat X.rat x _)).2)) fun x => X.commute_const (FilledFibreForms.on_rat X.rat x _) (FilledFibreForms.on_rat ..)

def ge (c : S.Countable) (φ : G × Pt (m + 1) → ℝ) : Submodule ℚ X.B where
  carrier := {b | IsFrac X.incl (X.units S) (X.above S φ) b}
  zero_mem' := map_zero X.incl ▸ isFrac (zero_mem _)
  add_mem' := IsFrac.add (X.numerators incl_eq c 0) (fun _ h => ⟨h.1, h.2.1⟩) fun _ a _ b => ⟨mul_mem a.1 b.1, (ge_mul a.2 b.2).mono (by simp)⟩
  smul_mem' x _ := fun ⟨u, i, q, j, e⟩ => ⟨u, i, X.const _ (FilledFibreForms.on_rat X.rat x _) * q, 
    X.mul_above (X.const_above _ (FilledFibreForms.on_rat X.rat x _) (deep_zero_iff.2 ((HasRationals.of_adic (K := K) σ).out.choose_spec x))) j (by simp),
      by rw [smul_mul_assoc, e, map_mul]; rfl⟩

variable {X} {c : S.Countable} {a b : X.B}

theorem ge_mono {d : T.Countable} (l : T ⊆ S) (k : ∀ Y, Interior X.A (coords m) Y → ∀ x ∈ X.Z.O ×ˢ Y, ψ x ≤ φ x) : X.ge c φ ≤ X.ge d ψ :=
  fun _ ⟨u, i, q, j, e⟩ => ⟨u, X.units_anti l i, q, ⟨off_anti l j.1, j.2.mono_on k⟩, e⟩

theorem ge_anti : Antitone (X.ge c) := fun _ _ l => ge_mono le_rfl fun _ _ x _ => l x
theorem one_mem_ge : 1 ∈ X.ge c 0 := map_one X.incl ▸ isFrac ⟨one_mem _, .one⟩

theorem mul_mem_ge : a ∈ X.ge c φ → b ∈ X.ge c ψ → a * b ∈ X.ge c (φ + ψ) :=
  IsFrac.mul (X.numerators incl_eq c ψ) fun _ a _ b => ⟨mul_mem a.1 b.1, ge_mul a.2 b.2⟩

theorem const_mem {x : Bop K} {t} (o) (h : x.On Sᶜ) (d : Deep t x) : X.incl (X.const x o) ∈ X.ge c fun _ => t := isFrac (X.const_above o h d)

theorem exists_commute (a : X.B) : ∃ S : Set Site, S.Countable ∧ ∀ T ⊇ S, ∀ (c : T.Countable) φ, ∀ b ∈ X.ge c φ, Commute a b := by
  obtain ⟨u, i, q, -, e⟩ := isFrac_top a
  choose P _ cP oP using fun a : X.forms => AnnulusStageData.mem_sited a.2.1.1
  refine ⟨_, countable_iUnion fun i => (cP u i).union (cP q i), fun T l _ _ b h => commute_frac h (fun _ => And.left) fun w o => ?_⟩
  refine (isUnit_incl i).mul_left_injective (show a * _ * _ = _ * a * _ from ?_)
  rw [mul_assoc, ← commute_incl (fun i x => (oP u i x).mono fun _ h => l (mem_iUnion.2 ⟨i, .inl h⟩)) o, ← mul_assoc, mul_assoc _ a, e,
    commute_incl (fun i x => (oP q i x).mono fun _ h => l (mem_iUnion.2 ⟨i, .inr h⟩)) o]

variable (X c) in
theorem exists_unit (pole : F ∈ poles (coords m)) (flat : F.deg = 0) : ∃ u : X.Bˣ, u.1 ∈ X.ge c (low ·.2 F) ∧ u⁻¹.1 ∈ X.ge c (low ·.2 (-F)) := by
  obtain ⟨_, hp, i, x⟩ := X.Z.exists_flat (𝒦 := X.𝒦) pole flat (X.countable.union c)
  obtain ⟨_, hq, j, y⟩ := X.Z.exists_flat (𝒦 := X.𝒦) (neg_mem pole) (by simpa) (X.countable.union c)
  obtain ⟨p, rfl, hp⟩ := X.exists_form hp (.low pole flat.ge) x
  obtain ⟨q, rfl, hq⟩ := X.exists_form hq (.low (neg_mem pole) (by simp [flat])) y
  have u : p * q ∈ X.units S := ⟨mul_mem hp hq, (ge_mul x y).mono (by simp [Pi.le_def]), .inr (i.mul j p.2.1.1 q.2.1.1)⟩
  have v : q * p ∈ X.units S := ⟨mul_mem hq hp, (ge_mul y x).mono (by simp [Pi.le_def]), .inr (j.mul i q.2.1.1 p.2.1.1)⟩
  obtain ⟨w, e⟩ := isUnit_incl u
  have r : X.incl p * (X.incl q * w⁻¹) = 1 := by rw [← mul_assoc, ← map_mul, ← e, w.mul_inv]
  refine ⟨⟨_, _, r, (isUnit_incl v).mul_right_injective ?_⟩, isFrac ⟨hp, x⟩, _, u, q, ⟨hq, y⟩, by simp [← e]⟩
  dsimp only; rw [map_mul, mul_assoc, ← mul_assoc (X.incl p), r]; simp

open Classical in
theorem exists_add {ψ χ lab} (u : Nef X.A ψ) (v : Nef X.A χ) (h : Labels L X.A lab (ψ - χ)) : a ∈ X.ge c (ψ ·.2) →
    ∃ w : Bool → X.B, (∀ b : Bool, w b ∈ X.ge c fun y => if y.1 ∈ lab y.2 ↔ b then min (ψ y.2) (χ y.2) else χ y.2) ∧ w true + w false = a
  | ⟨d, i, f, j, e⟩ => by
    obtain ⟨_, hp, w, inj, x, y, z⟩ := AnnulusStageData.split (X.countable.union c) (X.mem_regular j.1) u v h j.2
    obtain ⟨p, rfl, hp⟩ := X.exists_form hp (.const 0) x
    choose q eq hq using fun b => X.exists_form (y b).1 (u.inf v) ((y b).2.mono fun _ => by dsimp only; split <;> simp)
    have k : d * p ∈ X.units S := mul_mem i ⟨hp, x, .inr inj⟩
    obtain ⟨t, r⟩ := isUnit_incl k
    refine ⟨fun b => X.incl (q b) * t⁻¹, fun b => ⟨_, k, q b, ⟨eq b ▸ hq b, eq b ▸ (y b).2⟩, by simp [← r]⟩, ?_⟩
    rw [← add_mul, t.mul_inv_eq_iff_eq_mul, r, map_mul, ← mul_assoc, e, ← map_add, ← map_mul]
    exact (incl_eq (by simpa [null, eq])).symm

variable (X)

abbrev ring : Stokes.Ring (m + 1) where
  B := X.B
  sec D := ⨆ E : {E // E ∈ poles (coords m) ∧ E ≤ D}, X.ge countable_empty (low ·.2 E)
  one_mem := Submodule.mem_iSup_of_mem ⟨0, zero_mem _, le_rfl⟩ (ge_anti (fun _ => by simp) one_mem_ge)
  mul_mem a b := Submodule.mul_le.1 (by
    simp only [Submodule.iSup_mul, Submodule.mul_iSup]
    exact iSup₂_le fun E D => le_iSup_of_le ⟨D + E, add_mem D.2.1 E.2.1, add_le_add D.2.2 E.2.2⟩
      (Submodule.mul_le.2 fun _ a _ b => ge_anti (fun _ => by simp) (mul_mem_ge a b))) _ a _ b
  sec_mono _ _ l := iSup_le fun E => le_iSup_of_le ⟨E, E.2.1, E.2.2.trans l⟩ le_rfl
  pw t := X.incl (X.const (Bop.power K t).1 (by simp))
  power_mem_aux p := Submodule.mem_iSup_of_mem ⟨0, zero_mem _, le_rfl⟩ (ge_anti (fun _ => by simpa) (const_mem _ (by simp) (.power _)))

variable {X}

theorem mem_sec (d : D ∈ poles (coords m)) (h : a ∈ X.ge c (low ·.2 D)) : a ∈ X.ring.sec D :=
  Submodule.mem_iSup_of_mem ⟨D, d, le_rfl⟩ (ge_mono (empty_subset S) (by simp) h)

theorem exists_toric (h : a ∈ X.ring.sec D) : a = 0 ∨ ∃ E ∈ poles (coords m), E ≤ D ∧ a ∈ X.ge countable_empty (low ·.2 E) := by
  classical
  induction h using Submodule.iSup_induction' with
  | mem E a h => exact .inr ⟨E, E.2.1, E.2.2, h⟩
  | zero => exact .inl rfl
  | add a b _ _ h k =>
    obtain rfl | ⟨E, e, l, x⟩ := h; · rwa [zero_add]
    obtain rfl | ⟨F, f, n, y⟩ := k; · exact .inr ⟨E, e, l, by rwa [add_zero]⟩
    have p : E ⊔ F ∈ poles (coords m) := (Finsupp.mem_supported' ..).2 fun w i => by simp [(Finsupp.mem_supported' ..).1 e w i, (Finsupp.mem_supported' ..).1 f w i]
    exact .inr ⟨_, p, sup_le l n, add_mem (ge_mono le_rfl (fun _ y _ i => low_anti (y.log_ne i.2) e p le_sup_left) x)
      (ge_mono le_rfl (fun _ y _ i => low_anti (y.log_ne i.2) f p le_sup_right) y)⟩

end Region
end SteinbergForms.Filling.Stokes

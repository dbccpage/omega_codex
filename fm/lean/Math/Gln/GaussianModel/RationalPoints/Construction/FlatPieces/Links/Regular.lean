import Gln.GaussianModel.RationalPoints.Construction.FlatPieces.Links.Defs
import Gln.GaussianModel.RationalPoints.Construction.RegularSheaves.Family.LineBundles
import Gln.GaussianModel.RationalPoints.Construction.Configurations.Main

noncomputable section
namespace GaussianFoundations.Points.Construction.GaussianMixingBounds
open Finset Lin.Sub Recording Fam Function
open scoped RealInnerProductSpace

section
variable {N R : ℕ} (r : Finset (Option (Fin N) × Fin R)) (π : Equiv.Perm (Fin R))

def lineSet : Finset (Fin R) := {i | (none, i) ∈ r}
def bondSet : Finset (Fin N × Fin R) := {a | (some a.1, a.2) ∈ r}

@[simp] theorem mem_lineSet {i} : i ∈ lineSet r ↔ (none, i) ∈ r := by simp [lineSet]
@[simp] theorem mem_bondSet {a} : a ∈ bondSet r ↔ (some a.1, a.2) ∈ r := by simp [bondSet]

theorem sup_split {α : Type*} [SemilatticeSup α] [OrderBot α] (f : _ → α) : r.sup f = (bondSet r).sup (fun a => f (some a.1, a.2)) ⊔ (lineSet r).sup fun i => f (none, i) :=
  eq_of_forall_ge_iff fun _ => by simp [Option.forall, and_comm]

theorem inf_split {α : Type*} [SemilatticeInf α] [OrderTop α] (f : _ → α) : r.inf f = (bondSet r).inf (fun a => f (some a.1, a.2)) ⊓ (lineSet r).inf fun i => f (none, i) :=
  sup_split (α := αᵒᵈ) r f

def partner (v : Bool × Fin N × Fin R) : Bool × Fin N × Fin R := (!v.1, v.2.1, bif v.1 then π.symm v.2.2 else π v.2.2)

@[simp] theorem partner_partner (v : Bool × Fin N × Fin R) : partner π (partner π v) = v := by rcases v with ⟨_ | _, _⟩ <;> simp [partner]
theorem partner_ne (v : Bool × Fin N × Fin R) : partner π v ≠ v := by simp [partner, Prod.ext_iff]

variable {π} {ρ : Rec N R}

theorem mem_active_iff {v} : v ∈ active ρ ↔ (some v.2.1, v.2.2) ∈ side ρ v.1 := by simp [active, kept]

theorem partner_mem (f : π ∈ ρ.fits) {v} : partner π v ∈ active ρ ↔ v ∈ active ρ := by
  rcases v with ⟨_ | _, _⟩ <;> simp [partner, mem_active_iff, side, ← Record.mem_fits.1 f]

end

variable (k : Type) [Field k] [Ground k] [Uncountable k] {L : Lin} [World L] [Module k L.M] [Scalars k L]

theorem isProduct_fixed (ι J : Type) [Finite ι] [Finite J] :
    IsProduct (fun (Q : L.Sub Unit) (E : (Fam (J → M k) L).Sub ι) => ∀ᶠ p in general _, Indep (E.fibre p) Q) fun Q E => fixed k ι J Q ⊓ E where
  inf _ _ _ _ := by simp only [fixed, pow_inf, Hom.map_inf]; exact inf_inf_inf_comm ..
  rk_eq {Q E} o := Filter.eventually_const (f := general (J → M k)).1 <| by
    filter_upwards [o, fibre_inf (fixed k ι J Q) E, fibre_const (J → M k) (Q.pow ι), fibre_rk E, fibre_rk (fixed k ι J Q ⊓ E)] with p o a b e f
    rw [← f, ← e, a, fixed, b, inf_comm, rk_inf_pow o, mul_comm]
  left a b := ⟨by filter_upwards [a, b] with _ using Indep.sup_right, by filter_upwards [a, b] with _ using Indep.inf_right⟩
  right {_ E E'} a b := ⟨by filter_upwards [a, b, fibre_sup E E'] with _ a b e using e ▸ a.sup_left b,
    by filter_upwards [a, b, fibre_inf E E'] with _ a b e using e ▸ a.inf_left b⟩
  ends_left := by simp
  ends_right _ := ⟨(fibre_bot _ ι L).mono (by simp +contextual), (fibre_top _ ι L).mono (by simp +contextual)⟩

namespace Setup
variable [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] {C : ℝ} {n N : ℕ} {b : WeightedConfiguration.Bond c.spectrum} (s : Setup b C n N)
  (ρ : Rec N s.h.R) (π : Equiv.Perm (Fin s.h.R)) (r : Finset (Option (Fin N) × Fin s.h.R))

theorem injective_axis : Injective s.axis := fun v w e => by_contra fun n => by
  have d := s.disjoint n
  simp only [e] at d
  have a := (On.indep ((s.axis w).on_T (w := 1) le_rfl) ((s.axis w).on_T (w := 1) le_rfl) d).rk_inf
  have b := (s.axis w).rk_T (w := 1) (by simp [s.width])
  rw [s.width, max_eq_left zero_le_one] at b; rw [inf_idem] at a; nlinarith

@[simps w] def matchingOf (q : Bool × Fin N × Fin s.h.R → Bool × Fin N × Fin s.h.R) (h : ∀ v, q (q v) = v) : WeightedConfiguration.Matching (Axis c) where
  p := extend s.axis (s.axis ∘ q) id
  invol F := by
    by_cases e : ∃ v, s.axis v = F
    · obtain ⟨v, rfl⟩ := e; simp [s.injective_axis.extend_apply, h v]
    · simp only [extend_apply' _ _ _ e, id]
  w _ := 1
  pos _ := one_pos
  one _ _ := rfl

@[simp] theorem matchingOf_p (q h v) : (s.matchingOf q h).p (s.axis v) = s.axis (q v) := s.injective_axis.extend_apply ..

def bonds : L.Sub Unit := (bondSet r).inf fun a => s.bond a.1 a.2 (π a.2)
def dropped : L.Sub Unit := (bondSet rᶜ).sup fun a => s.bond a.1 a.2 (π a.2)

theorem indep_bonds : Pairwise fun a a' : Fin N × Fin s.h.R => Indep (s.bond a.1 a.2 (π a.2)) (s.bond a'.1 a'.2 (π a'.2)) := fun a a' e =>
  On.indep (s.on_bond ..) (s.on_bond ..) <| by
    simp only [Set.disjoint_union_left, Set.disjoint_union_right]
    and_intros <;> exact s.disjoint (by simp_all [Prod.ext_iff])

theorem indep_dropped {a} (m : a ∈ bondSet rᶜ) : Indep (s.bond a.1 a.2 (π a.2)) (s.bonds π r) :=
  (Indep.finsetInf fun _ e => s.indep_bonds π (by rintro rfl; simp_all)).symm

theorem off_active {v} (m : v ∉ active ρ) : (s.axis v).sites ⊆ (s.vars (active ρ)).sitesᶜ := Disjoint.subset_compl_right <|
  Set.disjoint_iUnion₂_right.2 (forall_mem_image.2 fun _ e => s.disjoint (ne_of_mem_of_not_mem e m).symm)

theorem coef_summand (A) : (s.vars A).Coef (s.h.H π) :=
  ⟨s.const_H π, On.compl (s.on_H π) (Set.disjoint_iUnion₂_left.2 (forall_mem_image.2 fun v _ => (s.apart v).symm))⟩

variable {ρ π} in
theorem coef_dropped (f : π ∈ ρ.fits) : (s.vars (active ρ)).Coef (s.dropped π ρ.left) := Class.finsetSup _ fun a m =>
  have e : (false, a) ∉ active ρ := by simpa [mem_active_iff, side] using m
  ⟨by unfold bond; in_class, On.mono (s.on_bond ..) (Set.union_subset (s.off_active ρ e) (s.off_active ρ ((partner_mem f).not.2 e)))⟩

theorem along_eq (A : Finset (Bool × Fin N × Fin s.h.R)) (h : ∀ v ∈ A, partner π v ∈ A) :
    (b.gas (s.matchingOf _ (partner_partner π))).along id (A.image s.axis) 0 = Finset.inf {a | (false, a) ∈ A} fun a => s.bond a.1 a.2 (π a.2) := by
  have e (v) : (s.axis v).Γ ((s.axis (partner π v)).K b.ψ) = (s.axis (partner π v)).Γ ((s.axis v).K b.ψ) := by
    rw [Axis.symm (s.disjoint (partner_ne π v)) b.divisor.smooth.isOpen, b.adj]
  trans A.inf fun v => (s.axis (partner π v)).Γ ((s.axis v).K b.ψ) ⊓ (s.axis v).T 1 <;> refine eq_of_forall_le_iff fun X => ?_
  · simp only [WeightedConfiguration.along, WeightedConfiguration.states, WeightedConfiguration.ambient, le_inf_iff, Finset.le_inf_iff, forall_mem_image, forall₂_and]
    refine and_congr ⟨fun l v m => by simpa [WeightedConfiguration.Bond.gas, s.injective_axis.eq_iff, (partner_ne π v).symm] using l (h v m) m, fun l w _ v m => ?_⟩
      (by simp [WeightedConfiguration.Bond.gas, -Prod.forall])
    simp only [WeightedConfiguration.Bond.gas, matchingOf_p]
    split_ifs with e; exacts [e.1 ▸ l v m, by simp]
  · simp only [Finset.le_inf_iff, mem_filter_univ, bond, le_inf_iff]
    refine ⟨fun l a m => ⟨(l _ m).1, (l _ m).2, (l _ (h _ m)).2⟩, ?_⟩
    rintro l ⟨_ | _, a⟩ m
    · exact ⟨(l a m).1, (l a m).2.1⟩
    · have := l (a.1, π.symm a.2) (h _ m)
      simp only [Equiv.apply_symm_apply] at this
      exact ⟨this.1.trans (e (true, a)).le, this.2.2⟩

theorem rk_bond [c.spectrum.Growth] (ℓ i) : rk (s.bond ℓ i (π i)) = b.rank / 4 := by
  let A : Finset _ := {(false, ℓ, i), (true, ℓ, π i)}
  have h : ∀ v ∈ A, partner π v ∈ A := by simp [A, partner]
  let m := s.matchingOf _ (partner_partner π)
  have e := WeightedConfiguration.rk_along (F := id) (x := 0) (b.room m (A.image s.axis))
    ⟨fun _ a _ e => (s.vars A).disjoint a e, fun _ _ => .zero, forall_mem_image.2 fun v _ => by simp [WeightedConfiguration.Bond.gas, m, s.width]⟩
  rw [s.along_eq π A h, b.rank_bondConfiguration (forall_mem_image.2 fun v e => by simpa only [m, matchingOf_p] using mem_image_of_mem s.axis (h v e)),
    prod_image s.injective_axis.injOn, prod_image s.injective_axis.injOn] at e
  simp [A, m, s.injective_axis.eq_iff, partner_ne, s.width, filter_eq', Real.sq_sqrt (by linarith [b.lt_rank] : 0 ≤ b.rank)] at e
  linarith

def lineWord (t : Finset (Fin s.h.R)) : (Fam (s.Pt k) L).Sub s.ι := t.inf fun i => spread (.refl _) i (π i) (s.line k i (π i))
def lineRest (t : Finset (Fin s.h.R)) : (Fam (s.Pt k) L).Sub s.ι := tᶜ.sup fun i => s.lineWord k π (insert i t)

def _root_.GaussianFoundations.Points.Construction.GaussianMixingBounds.lineForm {R : ℕ} (π : Equiv.Perm (Fin R)) (A : Finset (Fin R)) : intForms (Bool × Fin R → ℤ) :=
  ⟨fun t => ∑ i, (if i ∈ A then -2 else 2) * ((t (false, i) : ℝ) - t (true, π i)) ^ 2, fun t v => by
    simp only [mul_sum, ← sum_add_distrib, Pi.add_apply, Pi.sub_apply]; exact sum_congr rfl fun _ _ => by push_cast; ring⟩

theorem isLine (t) : IsLine (s.lineRest k π t) (s.lineWord k π t) (lineForm π t).1 := by
  have d (i) (t : Bool × Fin s.h.R → ℤ) := deg_line (t := t) (E := s.line k i (π i)) (f := fun a u => lineVector u a) (ℓ := fun p => p (false, i) - p (true, π i))
    (n := t (false, i) - t (true, π i)) (isSystem_forms (.single () 1)) (fun _ => IsForm.pen (X := M k) () _)
    (fun u => by cases u using M.cases <;> simp [lineVector]) (v := fun v => bif v.1 then 0 else 1) (fun u p => by simp [move]; abel)
    (fun u p => by simp only [move]; module) ((s.fibre_line k ..).mono fun _ e _ => e ▸ mem_lineAt)
  have e (i t) : Fam.deg t (s.line k i (π i)) = -2 * ((t (false, i) : ℝ) - t (true, π i)) ^ 2 := by
    erw [(d i t).2.2, Finsupp.single_eq_same]; simp
  have h := isLine_word π (Λ := fun i => s.line k i (π i)) (fun i => ⟨(d i 0).1, fun t => (d i t).2.1⟩) (fun i => ?_)
    (fun i t v => by simp only [IntForm.ch, e, Pi.add_apply]; push_cast; ring) t
  · refine Eq.subst (motive := IsLine _ _) (funext fun v => sum_congr rfl fun i _ => ?_) h
    rw [e]; split <;> ring
  obtain ⟨p, a, b⟩ := ((s.fibre_line k i (π i)).and (fibre_rk (s.line k i (π i)))).exists
  rw [← b, a, rk_lineAt]

theorem indep_lineWord (t) (Q : L.Sub Unit) : ∀ᶠ p in general _, Indep ((s.lineWord k π t).fibre p) Q :=
  have o : (On ∅ : Class L).fam _ (s.lineWord k π t) :=
    Class.finsetInf _ fun _ _ => Class.inter _ fun _ => Class.comap _ ((s.fibre_line k ..).mono fun _ e => e ▸ lineAt_mem _ _)
  Filter.Eventually.mono o fun _ o => On.indep o (exists_on Q).choose_spec.2 (by simp)

theorem word_eq : (s.layout k).word π r = fixed k _ _ (s.bonds π r) ⊓ s.lineWord k π (lineSet r) := by
  rw [Layout.word, inf_split, fixed, bonds, pow_finsetInf, Hom.map_finsetInf]; rfl

theorem rest_eq : (s.layout k).rest π r =
    fixed k _ _ (s.dropped π r ⊓ s.bonds π r) ⊓ s.lineWord k π (lineSet r) ⊔ fixed k _ _ (s.bonds π r) ⊓ s.lineRest k π (lineSet r) := by
  have p := isProduct_fixed (L := L) k s.ι (Bool × Fin s.h.R)
  rw [dropped, isProduct_inf.finsetSup fun _ => s.indep_dropped π r, p.finsetSup fun _ _ => s.indep_lineWord .., lineRest,
    p.flip.finsetSup fun _ _ => s.indep_lineWord .., Layout.rest, sup_split]
  refine congrArg₂ _ (sup_congr rfl fun a _ => ?_) (sup_congr (by ext; simp) fun i _ => ?_) <;> rw [Layout.word, inf_insert, ← Layout.word, word_eq]
  · simp only [fixed, pow_inf, Hom.map_inf, inf_assoc]; rfl
  · simp only [lineWord, inf_insert]; exact inf_left_comm ..

@[simps bond] def regular : RegularFamily k s.ι (Bool × Fin s.h.R) (Equiv.Perm (Fin s.h.R)) (s.vars (active ρ)) where
  bond := b
  matching π := if π ∈ ρ.fits then s.matchingOf _ (partner_partner π) else s.matchingOf id fun _ => rfl
  closed π := forall_mem_image.2 fun v m => by
    split_ifs with f <;> rw [matchingOf_p]
    exacts [mem_image_of_mem _ ((partner_mem f).2 m), mem_image_of_mem _ m]
  width π F m := by rw [vars_axes] at m; split <;> simp only [vars, m, matchingOf_w, ↓reduceIte]
  C' π := if π ∈ ρ.fits then s.dropped π ρ.left ⊓ s.h.H π else ⊥
  C π := if π ∈ ρ.fits then s.h.H π else ⊥
  coef' π := by split_ifs with f; exacts [Class.inf _ (s.coef_dropped f) (s.coef_summand ..), Class.bot _]
  coef π := by split; exacts [s.coef_summand .., Class.bot _]
  le π := by split <;> simp
  direct := by simpa [sup_ite, apply_ite rk, HardFlag.partition] using s.h.partition.rk_sup ρ.fits
  E' π := s.lineRest k π (lineSet ρ.left)
  E π := s.lineWord k π (lineSet ρ.left)
  form π := lineForm π (lineSet ρ.left)
  line π := s.isLine ..

@[simp] theorem regular_w (F) : ((s.regular k ρ).matching π).w F = 1 := by simp only [regular]; split <;> rfl

theorem regular_p (v) : ((s.regular k ρ).matching π).p (s.axis v) = s.axis (if π ∈ ρ.fits then partner π v else v) := by
  simp only [regular]; split <;> simp

theorem regular_form (t) : ((s.regular k ρ).form π).1 t = ∑ i, 2 * lineSign ρ (false, i) * ((t (false, i) : ℝ) - t (true, π i)) ^ 2 := by
  simp [regular, lineForm, lineSign, side]

variable {ρ π} in
theorem regular_chern (f : π ∈ ρ.fits) (x) : (s.regular k ρ).chern π x =
    ∑ v ∈ active ρ, (⟪x (s.axis v), b.cls * x (s.axis (partner π v))⟫ - b.a * ‖x (s.axis v)‖ ^ 2) / b.rank := by
  refine (b.chern_bondConfiguration ((s.regular k ρ).closed π) x).trans ((sum_image s.injective_axis.injOn).trans ?_)
  simp [regular_p, f, s.injective_axis.eq_iff, partner_ne]

variable {ρ π} in
theorem regular_bonds (f : π ∈ ρ.fits) : (s.regular k ρ).bonds π = s.bonds π ρ.left := by
  simp only [RegularFamily.bonds, RegularFamily.gas, regular, f, ↓reduceIte]
  exact (s.along_eq π _ fun _ => (partner_mem f).2).trans (inf_congr (by ext; simp [mem_active_iff, side]) fun _ _ => rfl)

theorem regular_K : (s.regular k ρ).K π = if π ∈ ρ.fits then s.bonds π ρ.left ⊓ s.h.H π else ⊥ := by
  rw [RegularFamily.K]; split_ifs with f
  · rw [s.regular_bonds k f]; simp [regular, f]
  · simp [regular, f]

theorem regular_K' : (s.regular k ρ).K' π = if π ∈ ρ.fits then s.dropped π ρ.left ⊓ s.bonds π ρ.left ⊓ s.h.H π else ⊥ := by
  rw [RegularFamily.K']; split_ifs with f
  · rw [s.regular_bonds k f]; simp only [regular, f, ↓reduceIte]; ac_rfl
  · simp [regular, f]

theorem fixed_inf_H (X E) : fixed k _ _ (X ⊓ s.h.H π) ⊓ E = fixed k _ _ X ⊓ E ⊓ (s.layout k).H π := by
  simp only [fixed, pow_inf, Hom.map_inf]; exact inf_right_comm ..

theorem regular_part : (s.regular k ρ).part π = if π ∈ ρ.fits then (s.layout k).word π ρ.left ⊓ (s.layout k).H π else ⊥ := by
  rw [RegularFamily.part, regular_K]; split
  · rw [fixed_inf_H, word_eq]; rfl
  · simp [fixed]

theorem regular_hi : (s.regular k ρ).hi = (s.layout k).upper ρ := by simp [RegularFamily.hi, funext (s.regular_part k ρ), sup_ite, Layout.upper]

theorem off_bond (ℓ i j) : On s.Sᶜ (s.bond ℓ i j) := On.compl (s.on_bond ..) (by simp [s.apart])
theorem off_bonds : On s.Sᶜ (s.bonds π r) := Class.finsetInf _ fun _ _ => s.off_bond ..
theorem off_dropped : On s.Sᶜ (s.dropped π r ⊓ s.bonds π r) := Class.inf _ (Class.finsetSup _ fun _ _ => s.off_bond ..) (s.off_bonds π r)

theorem regular_lo : (s.regular k ρ).lo = (s.layout k).lower ρ := by
  trans univ.sup fun π => if π ∈ ρ.fits then (s.layout k).rest π ρ.left ⊓ (s.layout k).H π else ⊥; swap
  · simp [sup_ite, Layout.lower]
  refine sup_congr rfl fun π _ => ?_
  rw [regular_K, regular_K']; split; swap
  · simp [fixed]
  have w (t) : (On s.Sᶜ : Class L).fam _ (s.lineWord k π t) :=
    Class.finsetInf _ fun _ _ => Class.inter _ fun _ => Class.comap _ ((s.fibre_line k ..).mono fun _ e => e ▸ lineAt_mem _ _)
  have i {X E} (o : On s.Sᶜ X) (e : (On s.Sᶜ : Class L).fam _ E) : ∀ᶠ p in general (s.Pt k), Indep ((fixed k s.ι _ X ⊓ E).fibre p) (s.h.H π) :=
    Filter.Eventually.mono (Class.inf ((On s.Sᶜ : Class L).fam _) (Class.fam_const.2 (Class.pow _ o)) e) fun _ o => On.indep o (s.on_H π) disjoint_compl_left
  have e := (isProduct_fixed k _ _).flip.sup (i (s.off_dropped π ρ.left) (w (lineSet ρ.left)))
    (i (E := s.lineRest k π (lineSet ρ.left)) (s.off_bonds π ρ.left) (Class.finsetSup _ fun _ _ => w _))
  rw [fixed_inf_H, fixed_inf_H, rest_eq]; simp only [inf_comm _ ((s.layout k).H π)]
  exact e.symm

variable [c.spectrum.Growth]

theorem rk_bonds_sub : rk (s.bonds π r) - rk (s.dropped π r ⊓ s.bonds π r) = Nat.card s.ι * ∏ a, if a ∈ r then chance b a.1 else 1 - chance b a.1 := by
  rw [dropped, (Indep.finsetSup fun _ => s.indep_dropped π r).rk_inf, bonds, rk_finsetInf_indep ((s.indep_bonds π).set_pairwise _),
    rk_finsetSup_indep ((s.indep_bonds π).set_pairwise _), Fintype.prod_prod_type, Fintype.prod_option, ← Fintype.prod_prod_type', ← mul_assoc]
  simp only [rk_bond, chance, Option.elim', show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ite_self, prod_ite, bondSet, mem_compl]
  simp; ring

theorem regular_weight : (s.regular k ρ).weight π =
    if π ∈ ρ.fits then rk (s.h.H π) * (Nat.card s.ι * ∏ a, if a ∈ ρ.left then chance b a.1 else 1 - chance b a.1) else 0 := by
  rw [RegularFamily.weight, regular_K, regular_K', ← s.rk_bonds_sub π]; split
  · rw [(On.indep (s.off_bonds ..) (s.on_H π) disjoint_compl_left).rk_inf, (On.indep (s.off_dropped ..) (s.on_H π) disjoint_compl_left).rk_inf]; ring
  · simp

variable [c.C.toClass.HasScalars k]

theorem binomial : ∀ᶠ p in general (s.Pt k), s.Binomial (s.lines p) := Filter.eventually_all.2 fun π => Filter.eventually_all.2 fun r => by
  filter_upwards [s.fibre_word k π r, s.fibre_rest k π r, fibre_rk ((s.layout k).word π r), fibre_rk ((s.layout k).rest π r)] with _ a b e f
  have p := isProduct_fixed (L := L) k s.ι (Bool × Fin s.h.R)
  have i (Q) := p.flip.indep_finsetSup (s := (lineSet r)ᶜ) fun i _ => s.indep_lineWord k π (insert i (lineSet r)) Q
  obtain ⟨W, m, G, t, j, l, u, v, -⟩ := s.isLine k π (lineSet r)
  have one := t.rk_eq l
  have le := t.le l
  rw [u, v] at one le
  rw [← a, ← b, e, f, ← s.rk_bonds_sub π, word_eq, rest_eq, sup_comm, p.rk_sup (b' := s.lineRest k π _) (s.indep_lineWord ..) (i _) (i _) inf_le_right le, p.rk_eq (s.indep_lineWord ..), one]
  ring

theorem weight_eq : ∀ᶠ p in general (s.Pt k), ∀ ρ π, (s.fibre (s.lines p)).weight π ρ = (s.regular k ρ).weight π :=
  (s.binomial k).mono fun _ h ρ π => by rw [regular_weight, Fibre.weight, h]

end Setup
end GaussianFoundations.Points.Construction.GaussianMixingBounds

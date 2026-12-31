import Gln.GaussianModel.FormsAsCovers.SheafTests.CrossingNumbers.Main
import Gln.GaussianModel.FormsAsCovers.SheafTests.Complexes.Main

noncomputable section
namespace FormsAsCovers.Tests.Cox
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes Mods
open RamanujanBound.Descent (coneCongr coneMap ext_comp)
variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} [Module ℝ G] {R : Type} [Ring R] [BigLength R] {g g' : G} {y y' : Form 𝒜} {X Y Z : 𝔸.Large R}

variable (𝔸 R) in
def Big : Type 1 := Quotient (isIsomorphicSetoid (𝔸.Large R))

namespace Big
set_option linter.unusedSectionVars false
variable {E E' E'' : Big 𝔸 R} {M M' M'' : IsomorphismClass 𝔸 R}

def mk (X : 𝔸.Large R) : Big 𝔸 R := Quotient.mk _ X

theorem mk_eq : mk X = mk Y ↔ Nonempty (X ≅ Y) := Quotient.eq

theorem exists_mk (E : Big 𝔸 R) : ∃ X, mk X = E := Quotient.exists_rep E

def twist (g : G) : Big 𝔸 R → Big 𝔸 R := Quotient.map (𝔸.twist R g).obj fun _ _ => Nonempty.map (Functor.mapIso _)

def cone (y : Form 𝒜) (E : Big 𝔸 R) : Big 𝔸 R := twist (-y.g) <| Quotient.map (fun X : 𝔸.Large R => Descent.cone (X.times y.cen y.g))
  (fun _ _ => Nonempty.map fun e => (coneCongr e ((𝔸.twist R y.g).mapIso e) (comp_times _).symm).symm) E

def Ext (E E' E'' : Big 𝔸 R) : Prop := ∃ X Y Z, mk X = E ∧ mk Y = E' ∧ mk Z = E'' ∧ IsExt X Y Z

def of (M : IsomorphismClass 𝔸 R) : Big 𝔸 R := mk M.out.obj

theorem cone_mk : (mk X).cone y = (mk (Descent.cone (X.times y.cen y.g))).twist (-y.g) := rfl

theorem ext_mk : (mk X).Ext (mk Y) (mk Z) ↔ IsExt X Y Z :=
  ⟨fun ⟨_, _, _, a, b, c, t⟩ => t.of_iso (mk_eq.1 a).some (mk_eq.1 b).some (mk_eq.1 c).some, fun t => ⟨_, _, _, rfl, rfl, rfl, t⟩⟩

theorem twist_twist : (E.twist g').twist g = E.twist (g + g') := by
  obtain ⟨X, rfl⟩ := E.exists_mk
  exact mk_eq.2 ⟨(𝔸.twistAdd R g' g _ (add_comm ..)).app X⟩

theorem cone_twist : (E.twist g).cone y = (E.cone y).twist g := by
  obtain ⟨X, rfl⟩ := E.exists_mk
  rw [cone_mk, twist_twist, add_comm, ← twist_twist]
  exact congrArg (twist _) (mk_eq.2 ⟨coneTwist y g X⟩)

theorem cone_comm : (E.cone y').cone y = (E.cone y).cone y' := by
  obtain ⟨X, rfl⟩ := E.exists_mk
  simp only [cone_mk, cone_twist, twist_twist]
  exact congrArg₂ _ (add_comm ..) (mk_eq.2 ⟨timesComm ..⟩)

theorem Ext.twist (g : G) : E.Ext E' E'' → (E.twist g).Ext (E'.twist g) (E''.twist g) := by
  rintro ⟨X, Y, Z, rfl, rfl, rfl, t⟩; exact ext_mk.2 (t.map (𝔸.twist R g))

theorem Ext.cone (y : Form 𝒜) : E.Ext E' E'' → (E.cone y).Ext (E'.cone y) (E''.cone y) := by
  rintro ⟨X, Y, Z, rfl, rfl, rfl, t⟩; exact (ext_mk.2 (ext_times y t)).twist _

theorem ext_mul : ((E.cone y).twist (-y'.g)).Ext (E.cone (y * y')) (E.cone y') := by
  obtain ⟨X, rfl⟩ := E.exists_mk
  obtain ⟨e, h⟩ := exists_times_mul y y' X
  have : (mk (Descent.cone (X.times y.cen y.g))).Ext (mk (Descent.cone (X.times (y * y').cen (y * y').g))) ((mk (Descent.cone (X.times y'.cen y'.g))).twist y.g) :=
    ext_mk.2 ((ext_comp rfl).of_iso (.refl _) (coneCongr (.refl _) e (h.symm.trans (Category.id_comp _).symm)).symm (coneMap ..))
  convert this.twist (-(y * y').g) using 1 <;> simp only [cone_mk, twist_twist] <;> congr 1 <;> simp

theorem of_isoClass (M : 𝔸.Mod R) : of (ob M) = mk M.obj := mk_eq.2 ⟨(isFin _).ι.mapIso (outIso M)⟩

theorem of_injective (e : of M = of M') : M = M' := by rw [← isoClass_out M, ← isoClass_out M', ob_eq_ob_iff_nonempty_iso]; exact (mk_eq.1 e).map (ObjectProperty.isoMk _)

theorem of_twist : of (M.twist g) = (of M).twist g := of_isoClass _

theorem of_cone : of (M.cone y) = (of M).cone y := of_twist.trans (congrArg _ (of_isoClass _))

theorem ext_of : (of M).Ext (of M') (of M'') ↔ M.Ext M' M'' := ext_mk.trans FinPart.isExt_iff.symm

theorem Ext.exists_of (t : (of M).Ext E (of M'')) : ∃ M', of M' = E := by
  obtain ⟨X, rfl⟩ := E.exists_mk
  obtain ⟨_, _, _, t⟩ := ext_mk.1 t
  exact ⟨_, of_isoClass ⟨X, (isFin _).ext_of_isTriangulatedClosed₂ _ t M.out.property M''.out.property⟩⟩

end Big

open Big
variable [NeZero r] {P : Type} (K : Cox 𝔸 P) {n₀ : ℕ} (reg : RegularFrom 𝔸 n₀) [Algebra ℚ R] {E : Big 𝔸 R} {M : IsomorphismClass 𝔸 R} {z Ω D : P → ℝ}

theorem liesOn_of_cone (e : (K.sheaves reg R).Eff D) (h : of M = E.cone (K.form (K.deg D))) : (K.sheaves reg R).LiesOn D M := by
  obtain ⟨g, p, rfl⟩ := K.of_eff e
  obtain ⟨X, rfl⟩ := E.exists_mk
  rw [deg_ord] at h
  rw [← isoClass_out M]
  exact (K.liesOn_ord p).2 (nil_iff.2 ⟨2, kills_iso (mk_eq.1 h).some.symm (kills_twist_obj.2 ((sq (K.form g)).symm ▸ Mods.kills_cone _ X))⟩)

def HasCones (F : (K.sheaves reg R).Formal Ω) (E : Big 𝔸 R) : Prop :=
  ∀ ⦃D⦄, (K.sheaves reg R).Eff D → Below D Ω → of (F.cone D) = E.cone (K.form (K.deg D))

theorem exists_formal (h : ∀ D, (K.sheaves reg R).Eff D → Below D Ω → ∃ M, Big.of M = E.cone (K.form (K.deg D))) :
    ∃ F : (K.sheaves reg R).Formal Ω, K.HasCones reg F E := by
  have : Nonempty (IsomorphismClass 𝔸 R) := (h 0 ⟨zero_mem _, le_rfl⟩ .zero).nonempty
  choose! M h using h
  refine ⟨⟨M, fun e b => K.liesOn_of_cone reg e (h _ e b), fun {D D'} e e' b b' => ?_, fun {D D'} e e' b b' => ?_⟩, h⟩
  · refine (ext_of (M := (M D).twist _)).1 ?_
    rw [of_twist, h _ e b, h _ e' b', h _ (Sheaves.eff_below_add ⟨e, b⟩ ⟨e', b'⟩).1 (b.add b')]
    obtain ⟨g, p, rfl⟩ := K.of_eff e
    obtain ⟨g', p', rfl⟩ := K.of_eff e'
    simp only [map_add, map_neg, deg_ord, K.form_add p p']
    exact ext_mul (y' := K.form g')
  · refine of_injective (of_cone.trans (.trans ?_ of_cone.symm))
    rw [h _ e b, h _ e' b', cone_comm]

theorem exists_splits {ι : Type} {D : ι → P → ℝ} (e : ∀ i, (K.sheaves reg R).Eff (D i)) {s : Finset ι} (ne : s.Nonempty)
    (h : ∀ i u, (K.sheaves reg R).Eff u → Below u Ω → ∃ M : IsomorphismClass 𝔸 R, of M = (E.cone (K.form (K.deg (D i)))).cone (K.form (K.deg u)) ∧ (K.sheaves reg R).LiesOn z M)
    (small : ∀ i, Below (D i) z → ∃ M, Big.of M = E.cone (K.form (K.deg (D i)))) :
    ∃ F : (K.sheaves reg R).Formal Ω, K.HasCones reg F (E.cone (K.form (K.deg (∑ i ∈ s, D i)))) ∧ F.Splits z D := by
  have one (i g) : ∃ F : (K.sheaves reg R).Formal Ω, K.HasCones reg F ((E.cone (K.form (K.deg (D i)))).twist (K.deg g)) ∧ F.Splits z D := by
    have x (u a b) : of ((h i u a b).choose.twist (K.deg g)) = ((E.cone (K.form (K.deg (D i)))).twist (K.deg g)).cone (K.form (K.deg u)) := by
      rw [of_twist, (h i u a b).choose_spec.1, Big.cone_twist]
    obtain ⟨F, f⟩ := K.exists_formal reg fun u a b => ⟨_, x u a b⟩
    refine ⟨F, f, .of i (fun u a b => K.liesOn_of_cone reg (e i) ((f a b).trans (by rw [← Big.cone_twist, cone_comm]))) (fun u a b => ?_) fun l => ?_⟩
    · rw [of_injective ((f a b).trans (x u a b).symm)]
      exact (Sheaves.thick_liesOn z).twist g (h i u a b).choose_spec.2
    obtain ⟨M, m⟩ := small i l
    replace m := (of_twist (g := K.deg g)).trans (congrArg _ m)
    exact ⟨_, K.liesOn_of_cone reg (e i) (m.trans Big.cone_twist.symm), fun u a b => of_injective ((f a b).trans (of_cone.trans (congrArg _ m)).symm)⟩
  induction ne using Finset.Nonempty.cons_induction with
  | singleton i =>
    have (E : Big 𝔸 R) : E.twist 0 = E := by obtain ⟨X, rfl⟩ := E.exists_mk; exact mk_eq.2 ⟨(𝔸.twistZero R).app X⟩
    simpa only [map_zero, this, Finset.sum_singleton] using one i 0
  | cons i s _ _ ih =>
    obtain ⟨⟨A, a, sa⟩, C, c, sc⟩ := And.intro (one i (-∑ i ∈ s, D i)) ih
    obtain ⟨g, p, x⟩ := K.of_eff (e i)
    obtain ⟨g', p', x'⟩ := K.of_eff (R := R) (C := const r n₀) (D := ∑ i ∈ s, D i) ⟨sum_mem fun i _ => (e i).1, Finset.sum_nonneg fun i _ => (e i).2⟩
    simp only [Finset.sum_cons, ← x, ← x', map_add, map_neg, deg_ord, K.form_add p p'] at a c ⊢
    have t {u} (k : (K.sheaves reg R).Eff u) (l : Below u Ω) : (of (A.cone u)).Ext ((E.cone (K.form g * K.form g')).cone (K.form (K.deg u))) (of (C.cone u)) := by
      rw [a (D := u) k l, c k l]; exact (ext_mul (y' := K.form g')).cone _
    obtain ⟨F, f⟩ := K.exists_formal reg fun _ k l => (t k l).exists_of
    exact ⟨F, f, .ext (fun _ k l => ext_of.1 (f k l ▸ t k l)) sa sc⟩

end FormsAsCovers.Tests.Cox

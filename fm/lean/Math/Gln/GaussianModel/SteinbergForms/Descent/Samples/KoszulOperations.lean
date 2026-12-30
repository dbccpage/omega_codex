import Gln.GaussianModel.SteinbergForms.Descent.Complexes.Operations
import Gln.GaussianModel.SteinbergForms.Descent.Complexes.EulerCharacteristic
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations

noncomputable section

namespace SteinbergForms.Descent.Sample
open GaussianFoundations Lin.Sub Filter Finset

variable {Ω Ω' Ω'' : Lin} {J J' J'' I I' β : Type} [Preorder J] [Preorder J'] [Preorder J''] [DecidableEq I] [DecidableEq I'] {B B' : FreeIntComplex}

section
variable [Ranked Ω] {A : Cx Ω J} (E : Cx Ω J) (j : J)

theorem hasSum_size : HasSum (E.h · j) (E.size j) := by
  rw [Cx.size, ← tsum_eq_finsum (L := .unconditional _) (E.finite_h j)]; exact (summable_of_hasFiniteSupport (E.finite_h j)).hasSum

theorem hasSum_euler : HasSum (fun n : ℤ => (-1) ^ n * E.h n j) (E.euler j) := by
  have f := (E.finite_h j).subset (Function.support_mul_subset_right (fun n : ℤ => (-1 : ℝ) ^ n) _)
  rw [Cx.euler, ← tsum_eq_finsum (L := .unconditional _) f]; exact (summable_of_hasFiniteSupport f).hasSum

def off : ℝ := E.size j - E.h 0 j

theorem hasSum_off : HasSum (fun n => if n = 0 then 0 else E.h n j) (off E j) := hasSum_ite_sub_hasSum (hasSum_size E j) 0

theorem h_le_off {n} (z : n ≠ 0) : E.h n j ≤ off E j := by
  simpa [z] using le_hasSum (hasSum_off E j) n fun _ _ => ite_nonneg le_rfl (E.h_nonneg ..)

theorem off_nonneg : 0 ≤ off E j := (E.h_nonneg ..).trans (h_le_off E j one_ne_zero)

theorem abs_euler_sub_le : |E.euler j - E.h 0 j| ≤ off E j := by
  simpa using (hasSum_ite_sub_hasSum (hasSum_euler E j) 0).norm_le_of_bounded (hasSum_off E j) fun n => by split <;> simp [abs_of_nonneg (E.h_nonneg ..)]

variable {E j}

theorem off_le {x : ℝ} (l : ∀ s : Finset ℤ, 0 ∉ s → ∑ n ∈ s, E.h n j ≤ x) : off E j ≤ x :=
  hasSum_le_of_sum_le (hasSum_off E j) fun s => by simpa [sum_ite] using l {n ∈ s | n ≠ 0} (by simp)

theorem size_eq_zero : E.size j = 0 ↔ ∀ n, E.h n j = 0 :=
  ⟨fun z _ => (Cx.h_le_size.trans z.le).antisymm (E.h_nonneg ..), fun z => by simp [Cx.size, z]⟩

theorem size_eq {f : A.Hom E} (q : f.IsQuasi) (j) : A.size j = E.size j := by rw [Cx.size, q.h_eq, Cx.size]

theorem off_cone_le (f : A.Hom E) (j) : off f.cone j ≤ off A j + off E j + (A.h 0 j - f.rank 0 j) := by
  refine hasSum_le (fun n => ?_) (hasSum_off f.cone j)
    ((((Equiv.addRight (1 : ℤ)).hasSum_iff.2 (hasSum_off A j)).add (hasSum_off E j)).add (hasSum_ite_eq (-1) _))
  have := f.rank_nonneg n j; have := f.rank_nonneg (n + 1) j; have := A.h_nonneg (n + 1) j
  rw [f.h_cone]; simp only [Function.comp, Equiv.coe_addRight]; grind
end

section
variable {A E : Cx Ω J} {X : Ω.Sub Unit} {j : J}

theorem cycles_cut (n) : (E.cut X).cycles n j = E.cycles n j ⊓ X.pow _ := inf_right_comm ..

variable [Tensor Ω] (i : ∀ n, Indep (E.sub n j) X)
include i

theorem bounds_cut (n) : (E.cut X).bounds n j = E.bounds n j ⊓ X.pow _ := map_inf_pow (i _) _

theorem h_cut (n) : (E.cut X).h n j = E.h n j * rk X := by
  rw [Cx.h, cycles_cut, bounds_cut i, Cx.h]; exact excess_inf_pow₃ (by unfold Cx.cycles; indep) (by unfold Cx.bounds; indep)

theorem size_cut : (E.cut X).size j = E.size j * rk X := by simp only [Cx.size, h_cut i, finsum_mul]
theorem euler_cut : (E.cut X).euler j = E.euler j * rk X := by simp only [Cx.euler, h_cut i, finsum_mul, mul_assoc]
theorem off_cut : off (E.cut X) j = off E j * rk X := by rw [off, off, size_cut i, h_cut i, sub_mul]
end

def isoComap {A E : Cx Ω J} (e : A.Iso E) (f : J' → J) (m) : (A.comap f m).Iso (E.comap f m) := ⟨e.comap f m, e.inv, e.left, e.right, e.inv_mem⟩

@[ext] theorem oper_ext {T U : Oper Ω B J J'} (s : ∀ j, T.sub j = U.sub j) (c : ∀ a j, T.corner a j = U.corner a j) : T = U := by
  have := funext s; have := funext₂ c; cases T; cases U; congr

@[simps] def onto (T : Oper Ω B J J') (f : J'' → J') (m : Monotone f) : Oper Ω B J J'' :=
  ⟨fun j => T.sub (f j), fun a j => T.corner a (f j), T.sub_mono.comp m, fun a => (T.corner_mono a).comp m, fun r _ => T.support r _, T.d_mem, T.graded⟩

@[simps] def via (f : J → J'') (m : Monotone f) (T : Oper Ω B J J') : Oper Ω B J'' J' :=
  ⟨T.sub, fun a j => f (T.corner a j), T.sub_mono, fun a => m.comp (T.corner_mono a), fun r _ => m (T.support r _), T.d_mem, fun c => T.graded (c · <| f ·)⟩

theorem act_map (T : Oper Ω B J J') (G : Cx Ω J) (φ : GaussianFoundations.Hom Ω Ω') : (T.map φ).act (G.map φ) = (T.act G).map φ := by
  simp only [Oper.act, Cx.map]; congr 1; funext n j; simp [Oper.apply]

theorem map_comp (T : Oper Ω B J J') (U : Oper Ω B' J' J'') (φ : GaussianFoundations.Hom Ω Ω') : (T.comp U).map φ = (T.map φ).comp (U.map φ) :=
  oper_ext (by simp [Oper.apply]) fun _ _ => rfl

attribute [scoped grind =] List.mem_toFinset

abbrev two : FreeIntComplex where
  κ := Bool
  deg b := if b then 0 else -1
  d := .of fun x b => if b then x false else 0
  dd x := by ext; simp
  support {_ b} r := of_row_ne_zero r (fun a => (if b then 0 else -1 : ℤ) = (if a then 0 else -1) + 1) fun x h => by
    cases b; simp; simpa using h false rfl

@[simps] def edge (k : I) (x : Ω.Sub Unit) : Oper Ω two (Finset I) (Finset I) where
  sub _ := x.comap (.pull fun _ => false)
  corner b S := if b then insert k S else S.erase k
  sub_mono := monotone_const
  corner_mono _ _ _ l := by dsimp only; split <;> gcongr
  support {_ b} r S := of_row_ne_zero r (fun a => (if a then insert k S else S.erase k) ≤ if b then insert k S else S.erase k) fun x h => by
    cases b; simp; simpa using h false ((erase_subset ..).trans (subset_insert ..))
  d_mem := by simp
  graded {j _} c h := by rw [Lin.Sub.mem_comap, Mat.pull_app] at h ⊢; exact zsmul_mem h (c (-1) (j.erase k))

variable {G G' : Cx Ω (Finset I)}

variable (G) in
def edgeIso (k : I) (x : Ω.Sub Unit) : (G.arrow k x).cone.Iso ((edge k x).act G) where
  mat := .pull fun p => if p.2 then .inr p.1 else .inl p.1
  inv := .pull (Sum.elim (·, false) (·, true))
  left _ := by ext (i | i) <;> simp
  right _ := by ext ⟨i, _ | _⟩ <;> simp
  comm _ := by ext ⟨i, _ | _⟩ <;> simp [FreeIntComplex.sign, Cx.arrow, add_comm]
  mem h := by simp_all
  inv_mem h := by simp_all

def arrowIso (e : G.Iso G') (k : I) (x : Ω.Sub Unit) : (G.arrow k x).cone.Iso (G'.arrow k x).cone :=
  ((edgeIso G k x).trans ((edge k x).actIso e)).trans (edgeIso G' k x).symm

@[simp] theorem koszul_nil (x) : G.koszul x [] = G := rfl
theorem koszul_cons (x k l) : G.koszul x (k :: l) = ((G.koszul x l).arrow k (x k)).cone := rfl
theorem koszul_append (x l m) : G.koszul x (l ++ m) = (G.koszul x m).koszul x l := List.foldr_append

theorem koszul_congr {x y} {l : List I} (e : ∀ k ∈ l, x k = y k) : G.koszul x l = G.koszul y l := List.foldr_ext _ _ _ fun k m _ => by rw [e k m]

def koszulIso (e : G.Iso G') (x) : ∀ l, (G.koszul x l).Iso (G'.koszul x l)
  | [] => e
  | k :: l => arrowIso (koszulIso e x l) k (x k)

structure Passes (T : Oper Ω B (Finset I) (Finset I')) (k : I) (k' : I') : Prop where
  sub (S) : T.sub (insert k' S) = T.sub S
  insert (a S) : T.corner a (insert k' S) = insert k (T.corner a S)
  erase (a S) : T.corner a (S.erase k') = (T.corner a S).erase k

theorem koszul_act {T : Oper Ω B (Finset I) (Finset I')} {f : β → I} {f' : β → I'} {x x'} (p : ∀ b, Passes T (f b) (f' b)) (e : ∀ b, x' (f' b) = x (f b))
    (G) (l : List β) : Nonempty (((T.act G).koszul x' (l.map f')).Iso (T.act (G.koszul x (l.map f)))) := by
  induction l with
  | nil => exact ⟨.refl _⟩
  | cons b l ih =>
    have c : Oper.Commute T (edge (f' b) (x' (f' b))) (edge (f b) (x (f b))) T := ⟨fun a S => by
      cases a; simp; rw [← (p b).sub, ← (p b).sub S]; congr 1; grind; exact (p b).sub S, by simp [e], by simp [(p b).insert, (p b).erase]⟩
    exact ⟨(((arrowIso ih.some _ _).trans (edgeIso ..)).trans (c.iso _)).trans (T.actIso (edgeIso ..).symm)⟩

theorem exists_koszul {l : List I} (d : l.Nodup) : ∃ (B : FreeIntComplex) (c : B.κ → Finset I), c.Injective ∧ (∀ a, c a ⊆ l.toFinset) ∧ ∀ {Ω : Lin} (x : I → Ω.Sub Unit),
    ∃ T : Oper Ω B (Finset I) (Finset I), (∀ a S, T.corner a S = S \ l.toFinset ∪ c a) ∧
      (∀ S y, y ∈ T.sub S ↔ ∀ a, ∀ k ∈ l, k ∉ c a → (fun _ => y a) ∈ x k) ∧ ∀ G, Nonempty ((Cx.koszul G x l).Iso (T.act G)) := by
  induction l with
  | nil =>
    refine ⟨⟨Unit, fun _ => 0, 0, by simp, fun r => (r rfl).elim⟩, fun _ => ∅, fun _ _ _ => rfl, by simp, fun x =>
      ⟨⟨fun _ => ⊤, fun _ S => S, monotone_const, fun _ => monotone_id, by simp, by simp, by simp⟩, by simp, by simp, fun G => ?_⟩⟩
    rw [koszul_nil]; exact ⟨⟨.pull Prod.fst, by simp [FreeIntComplex.sign], by simp⟩, .pull (·, ()), by simp, by simp, by simp +contextual⟩
  | cons k l ih =>
    rw [List.nodup_cons] at d
    obtain ⟨B, c, inj, sub, ih⟩ := ih d.2
    have n (a) : k ∉ c a := fun m => d.1 (by simpa using sub a m)
    refine ⟨B.mul two, fun p => if p.2 then insert k (c p.1) else c p.1, ?_, fun p => by have := sub p.1; grind, fun x => ?_⟩
    · rintro ⟨a, i⟩ ⟨b, j⟩ e
      have := n a; have := n b; have m := Finset.ext_iff.1 e
      exact Prod.ext (inj (by ext t; have := m t; grind)) (by have := m k; grind)
    obtain ⟨T, e, m, i⟩ := ih x
    refine ⟨T.comp (edge k (x k)), fun p S => by have := n p.1; simp [e]; grind, fun S y => ?_,
      fun G => ⟨((arrowIso (i G).some _ _).trans (edgeIso ..)).trans (T.compIso ..)⟩⟩
    simp [m, n]; grind

theorem koszul_comm {l m : List I} (d : l.Nodup) (n : ∀ k ∈ m, k ∉ l) (x y) : Nonempty (((G.koszul x l).koszul y m).Iso ((G.koszul y m).koszul x l)) := by
  obtain ⟨B, c, -, sub, H⟩ := exists_koszul d
  obtain ⟨T, e, s, i⟩ := H x
  have := koszul_act (T := T) (f := Subtype.val) (f' := Subtype.val) (x := y) (fun k => ⟨fun S => by ext; simp [s],
    fun a S => by have := n _ k.2; simp only [e]; grind, fun a S => by have := n _ k.2; have := sub a; simp only [e]; grind⟩) (fun _ => rfl) G m.attach
  rw [List.attach_map_subtype_val] at this
  exact ⟨((koszulIso (i G).some y m).trans this.some).trans (i _).some.symm⟩

theorem koszul_mem {P : Class Ω} {x : I → Ω.Sub Unit} {l : List I} {S : Finset I} (p : ∀ k ∈ l, P (x k)) (g : ∀ n, ∀ T ⊆ S ∪ l.toFinset, P (G.sub n T)) (n) :
    P ((G.koszul x l).sub n S) := by
  induction l generalizing S n with
  | nil => exact g n S (by simp)
  | cons k l ih =>
    rw [List.forall_mem_cons] at p
    exact P.prod (P.inf (ih p.2 (fun n T s => g n T (by grind)) _) (P.pow p.1)) (ih p.2 (fun n T s => g n T (by grind)) _)

end SteinbergForms.Descent.Sample

import Gln.GaussianModel.Ramanujan.Field.DeFinetti.Defs
import Gln.GaussianModel.SteinbergRankThree.LineBundles.WildField.ExactMaps

noncomputable section
namespace RamanujanBound.DeFinettiTheory
open GaussianFoundations Lin.Sub
open GaussianFoundations.Laurent (Op)
open SteinbergRankThree.Bundles.DeFinettiTheory (toMap)

variable {N : Lin} {α : Type} {S T : Set Site} {X Y Z Y' : N.Sub Unit} {x y : Op N} {p q w v : ℝ}

def img (x : Op N) (X : N.Sub Unit) : N.Sub Unit := (toMap x).image X

@[gcongr] theorem img_mono (l : X ≤ Y) : img x X ≤ img x Y := Lin.Map.image_mono _ l
@[simp] theorem img_sup : img x (X ⊔ Y) = img x X ⊔ img x Y := Lin.Map.image_sup ..
@[simp] theorem img_bot : img x ⊥ = ⊥ := Lin.Map.image_bot _
@[simp] theorem img_top : img x ⊤ = x.range := by ext; simp [img, Laurent.exists_unit_fun, Laurent.unit_fun_eq]
@[simp] theorem img_zero : img 0 X = ⊥ := le_bot_iff.1 ((img_mono le_top).trans (by simp))
theorem img_img : img x (img y X) = img (x * y) X := by ext; simp [img]
theorem img_comm (h : Commute x y) : img x (img y X) = img y (img x X) := by rw [img_img, img_img, h]
theorem img_listSup {s : List α} {X : α → N.Sub Unit} : img x (listSup s X) = listSup s fun a => img x (X a) := by induction s <;> simp [*]

inductive Form (α : Type)
  | one
  | of (a : α)
  | mul (A B : Form α)
  | add (A B : Form α)

@[simp] def Form.act (op : α → Op N) : Form α → N.Sub Unit → N.Sub Unit
  | one, X => X
  | of a, X => img (op a) X
  | mul A B, X => A.act op (B.act op X)
  | add A B, X => A.act op X ⊔ B.act op X

@[simp] def Form.map (f : α → α) : Form α → Form α
  | one => one
  | of a => of (f a)
  | mul A B => mul (A.map f) (B.map f)
  | add A B => add (A.map f) (B.map f)

@[simp] theorem Form.act_map (op : α → Op N) (f) (A : Form α) (X) : (A.map f).act op X = A.act (fun a => op (f a)) X := by
  induction A generalizing X <;> simp [*]

theorem Form.act_mono (op : α → Op N) (A : Form α) (l : X ≤ Y) : A.act op X ≤ A.act op Y := by
  induction A generalizing X Y with
  | one => exact l
  | of a => exact img_mono l
  | mul A B a b => exact a (b l)
  | add A B a b => exact sup_le_sup (a l) (b l)

inductive Form.Once (supp : α → Set Site) (Test : α → ℝ → Prop) : Set Site → Form α → ℝ → Prop
  | one {S : Set Site} : Once supp Test S one 1
  | of {S : Set Site} {a r} : Test a r → supp a ⊆ S → Once supp Test S (of a) r
  | mul {S T U : Set Site} {A B} {p q : ℝ} : Once supp Test S A p → Once supp Test T B q → Disjoint S T → S ⊆ U → T ⊆ U → Once supp Test U (mul A B) (p * q)
  | add {S T U : Set Site} {A B} {p q : ℝ} : Once supp Test S A p → Once supp Test T B q → Disjoint S T → S ⊆ U → T ⊆ U →
    Once supp Test U (add A B) (p + q - p * q)

namespace Form.Once
variable {supp : α → Set Site} {Test : α → ℝ → Prop} {A : Form α} {op op' : α → Op N} (h : Once supp Test S A p)
include h

theorem mono (l : S ⊆ T) : Once supp Test T A p := by
  cases h with
  | one => exact one
  | of t s => exact of t (s.trans l)
  | mul a b d s t => exact mul a b d (s.trans l) (t.trans l)
  | add a b d s t => exact add a b d (s.trans l) (t.trans l)

theorem img_act (c : ∀ a, supp a ⊆ S → x * op a = op' a * x) (X) : img x (A.act op X) = A.act op' (img x X) := by
  induction h generalizing X with
  | one => rfl
  | of t s => simp [img_img, c _ s]
  | mul _ _ _ s t a b | add _ _ _ s t a b => simp [a fun _ l => c _ (l.trans s), b fun _ l => c _ (l.trans t)]

theorem congr (c : ∀ a, supp a ⊆ S → op a = op' a) (X) : A.act op X = A.act op' X := by
  induction h generalizing X with
  | one => rfl
  | of t s => simp [c _ s]
  | mul _ _ _ s t a b | add _ _ _ s t a b => simp [a fun _ l => c _ (l.trans s), b fun _ l => c _ (l.trans t)]

theorem act_le (c : ∀ a, supp a ⊆ S → img (op a) X ≤ X) : A.act op X ≤ X := by
  induction h with
  | one => exact le_rfl
  | of t s => exact c _ s
  | mul _ _ _ s t a b => exact (act_mono _ _ (b fun _ l => c _ (l.trans t))).trans (a fun _ l => c _ (l.trans s))
  | add _ _ _ s t a b => exact sup_le (a fun _ l => c _ (l.trans s)) (b fun _ l => c _ (l.trans t))

end Form.Once

variable [Ranked N]

variable (α N) in
structure Tests where
  supp : α → Set Site
  op : α → Op N
  Test : α → ℝ → Prop
  commute {a b} : Disjoint (supp a) (supp b) → Commute (op a) (op b)
  exists_prev {a r} : Test a r → ∃ b, Test b (1 - r) ∧ supp b ⊆ supp a ∧ op a * op b = 0
  indep {s : List (α × ℝ)} : (∀ t ∈ s, Test t.1 t.2) → s.Pairwise (fun t u => Disjoint (supp t.1) (supp u.1)) →
    1 - rk (listSup s fun t => (op t.1).range) ≤ (s.map (1 - ·.2)).prod

namespace Tests
variable (𝒯 : Tests N α)

def Stable (T : Set Site) (X : N.Sub Unit) : Prop := ∀ a, Disjoint (𝒯.supp a) T → img (𝒯.op a) X ≤ X

def Bound (T : Set Site) (X Y : N.Sub Unit) (w : ℝ) : Prop := ∀ s : List (α × ℝ), (∀ t ∈ s, 𝒯.Test t.1 t.2 ∧ Disjoint (𝒯.supp t.1) T) →
  s.Pairwise (fun t u => Disjoint (𝒯.supp t.1) (𝒯.supp u.1)) → exc Y (X ⊔ listSup s fun t => img (𝒯.op t.1) Y) ≤ w * (s.map (1 - ·.2)).prod

abbrev Once := Form.Once 𝒯.supp 𝒯.Test

variable {𝒯} {A B : Form α}

theorem Stable.mono (h : 𝒯.Stable S X) (l : S ⊆ T) : 𝒯.Stable T X := fun a d => h a (d.mono_right l)

theorem Stable.sup (h : 𝒯.Stable S X) (k : 𝒯.Stable S Y) : 𝒯.Stable S (X ⊔ Y) := fun a d => img_sup.trans_le (sup_le_sup (h a d) (k a d))

theorem Stable.act (h : 𝒯.Stable T X) (o : 𝒯.Once S A p) : 𝒯.Stable (S ∪ T) (A.act 𝒯.op X) := fun a d =>
  (o.img_act (fun _ l => 𝒯.commute (d.mono_right (l.trans le_sup_left))) X).trans_le (A.act_mono _ (h a (d.mono_right le_sup_right)))

theorem Bound.mono (h : 𝒯.Bound S X Y w) (l : S ⊆ T) (e : w = v) : 𝒯.Bound T X Y v := fun s k => e ▸ h s fun t m => (k t m).imp_right (·.mono_right l)

theorem Bound.trans (h : 𝒯.Bound S X Y w) (k : 𝒯.Bound S (X ⊔ Y) Z v) : 𝒯.Bound S X (Y ⊔ Z) (w + v) := fun s a b => by
  have l {U} (l : U ≤ Y ⊔ Z) : (listSup s fun t => img (𝒯.op t.1) U) ≤ listSup s fun t => img (𝒯.op t.1) (Y ⊔ Z) :=
    listSup_le_iff.2 fun t m => (img_mono l).trans (le_listSup (X := fun t : α × ℝ => img (𝒯.op t.1) (Y ⊔ Z)) m)
  have y := l le_sup_left; have z := l le_sup_right
  generalize (listSup s fun t => img (𝒯.op t.1) (Y ⊔ Z)) = V at y z
  have e : exc (Y ⊔ Z) (X ⊔ V) = exc Y (X ⊔ V) + exc Z (X ⊔ Y ⊔ V) := by
    simp only [exc]; rw [show Z ⊔ (X ⊔ Y ⊔ V) = Y ⊔ Z ⊔ (X ⊔ V) by ac_rfl, show X ⊔ Y ⊔ V = Y ⊔ (X ⊔ V) by ac_rfl]; ring
  rw [e, add_mul]
  exact add_le_add (.trans (by gcongr) (h s a b)) (.trans (by gcongr) (k s a b))

theorem Bound.quot (h : 𝒯.Bound T X Y w) {a r} (t : 𝒯.Test a r) (l : 𝒯.supp a ⊆ S) (d : Disjoint S T) :
    𝒯.Bound (S ∪ T) (X ⊔ img (𝒯.op a) Y) Y (w * (1 - r)) := fun s m k => by
  simpa [sup_assoc, mul_assoc] using h ((a, r) :: s) (List.forall_mem_cons.2 ⟨⟨t, d.mono_left l⟩, fun u n => (m u n).imp_right (·.mono_right le_sup_right)⟩)
    (k.cons fun u n => ((m u n).2.mono_right (l.trans le_sup_left)).symm)

theorem Bound.cut (o : 𝒯.Once S A p) (h : 𝒯.Bound T X Y w) (x : 𝒯.Stable T X) (y : 𝒯.Stable T Y) (d : Disjoint S T) :
    𝒯.Bound (S ∪ T) X (A.act 𝒯.op Y) (w * p) ∧ 𝒯.Bound (S ∪ T) (X ⊔ A.act 𝒯.op Y) Y (w * (1 - p)) := by
  induction o generalizing T X Y w with
  | one => exact ⟨h.mono le_sup_right (by simp), fun s _ _ => by simpa using (excess_eq_zero₂.2 (le_sup_right.trans le_sup_left)).le⟩
  | @of S a r t l =>
    refine ⟨fun s m k => ?_, h.quot t l d⟩
    obtain ⟨b, u, l', z⟩ := 𝒯.exists_prev t
    refine .trans ?_ (((toMap (𝒯.op a)).excess_image_le₄ ..).trans ((h.quot u (l'.trans l) d).mono le_rfl (by ring) s m k))
    change exc (img _ _) _ ≤ exc (img _ _) (img _ _)
    rw [img_sup, img_sup, img_img, z, img_zero, sup_bot_eq, img_listSup]
    gcongr
    · exact x a (d.mono_left l)
    exact listSup_le_iff.2 fun u n => (img_comm (𝒯.commute ((m u n).2.mono_right (l.trans le_sup_left)))).ge.trans
      (le_listSup (X := fun u : α × ℝ => img (𝒯.op u.1) (img (𝒯.op a) Y)) n)
  | @mul S S' U A B p q a b e s s' ha hb =>
    have ⟨lo, hi⟩ := hb h x y (d.mono_left s')
    have ⟨lo', mid⟩ := ha lo (x.mono le_sup_right) (y.act b) (e.union_right (d.mono_left s))
    have l : S ∪ (S' ∪ T) ⊆ U ∪ T := by grind
    have u : A.act 𝒯.op (B.act 𝒯.op Y) ≤ B.act 𝒯.op Y := a.act_le fun c m => y.act b c ((e.union_right (d.mono_left s)).mono_left m)
    have := mid.trans (Z := Y) (by rw [sup_assoc, sup_eq_right.2 u]; exact hi.mono le_sup_right rfl)
    rw [sup_eq_right.2 (b.act_le fun c m => y c (d.mono_left (m.trans s')))] at this
    exact ⟨lo'.mono l (by ring), this.mono l (by ring)⟩
  | @add S S' U A B p q a b e s s' ha hb =>
    have ⟨lo, hi⟩ := ha h x y (d.mono_left s)
    have ⟨mid, hi'⟩ := hb hi ((x.mono le_sup_right).sup (y.act a)) (y.mono le_sup_right) (e.symm.union_right (d.mono_left s'))
    have l : S' ∪ (S ∪ T) ⊆ U ∪ T := by grind
    rw [sup_assoc] at hi'
    exact ⟨((lo.mono le_sup_right rfl).trans mid).mono l (by ring), hi'.mono l (by ring)⟩

theorem rk_act (o : 𝒯.Once S A p) : rk (A.act 𝒯.op ⊤) = p := by
  have ⟨a, b⟩ := Bound.cut (T := ∅) (X := ⊥) (Y := ⊤) (w := 1) o (fun s m k => by simpa [exc] using 𝒯.indep (fun t n => (m t n).1) k)
    (by simp [Stable]) (by simp [Stable]) (by simp)
  exact le_antisymm (by simpa using a []) (by have := b [] (by simp) (by simp); simp [exc] at this; linarith)

theorem rk_inf (a : 𝒯.Once S A p) (b : 𝒯.Once T B q) (d : Disjoint S T) : rk (A.act 𝒯.op ⊤ ⊓ B.act 𝒯.op ⊤) = p * q := by
  linarith [rk_sup_add_inf (A.act 𝒯.op ⊤) (B.act 𝒯.op ⊤), rk_act a, rk_act b, show rk (_ ⊔ _) = _ from rk_act (a.add b d le_sup_left le_sup_right)]

theorem act_mul (a : 𝒯.Once S A p) (b : 𝒯.Once T B q) (d : Disjoint S T) : (A.mul B).act 𝒯.op ⊤ = A.act 𝒯.op ⊤ ⊓ B.act 𝒯.op ⊤ :=
  eq_of_le_of_rk_le (le_inf (A.act_mono _ le_top) (a.act_le fun c m => Stable.act (T := ∅) (X := ⊤) (by simp [Stable]) b c (by simpa using d.mono_left m)))
    (by rw [rk_inf a b d, rk_act (a.mul b d le_sup_left le_sup_right)])

theorem norm_op {a r} (t : 𝒯.Test a r) : ‖𝒯.op a‖ = r := by simpa using rk_act (𝒯 := 𝒯) (.of t le_rfl)

theorem exists_ker {a r} (t : 𝒯.Test a r) {b} (u : 𝒯.Test b (1 - r)) (z : 𝒯.op a * 𝒯.op b = 0) : (𝒯.op b).range = (𝒯.op a).ker :=
  eq_of_le_of_rk_le (fun _ m => by obtain ⟨v, e⟩ := Op.mem_range.1 m; simpa [← e] using congr($z v)) (by simp [norm_op t, norm_op u])

end Tests
end RamanujanBound.DeFinettiTheory

import Gln.GaussianModel.RankTwo.MainComponent.Grid.ExplicitRing
import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.Length
import Gln.GaussianModel.RankTwo.Foundations.Mean

noncomputable section
namespace RankTwoForms.Component
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Finset Filter Topology
open GaussianFoundations.Laurent (Op)

variable {K : Lin} [Tensor K] [ValuedField K] {J Ω : Type}

def WithinEach (Y Z : Ω → K.Mod Unit) : Prop := ∃ t, ∀ ω, twist t (Y ω) ≤ Z ω

namespace WithinEach
variable {W X Y Z : Ω → K.Mod Unit}

theorem within (h : WithinEach Y Z) (ω) : Y ω ≲ Z ω := h.imp fun _ h => h ω

protected theorem eventually (h : WithinEach Y Z) : ∀ᶠ t in atTop, ∀ ω, twist t (Y ω) ≤ Z ω :=
  h.elim fun t h => (eventually_ge_atTop t).mono fun _ l ω => (twist_le_twist l le_rfl).trans (h ω)

theorem bdd (h : WithinEach Y Z) : Bdd fun ω => len (Y ω) (Z ω) :=
  ((eventually_ge_atTop 0).and h.eventually).exists.elim fun _ h => .of_mem fun ω => ⟨len_nonneg .., len_le_mul_card h.1 (h.2 ω)⟩

protected theorem mono (h : WithinEach X Y) (l : ∀ ω, W ω ≤ X ω) (k : ∀ ω, Y ω ≤ Z ω) : WithinEach W Z :=
  h.imp fun t h ω => (((twist t).mono (l ω)).trans (h ω)).trans (k ω)

theorem of_le (h : ∀ ω, Y ω ≤ Z ω) : WithinEach Y Z := ⟨0, by simpa only [twist_zero]⟩

theorem of_ball {s t} (l : ∀ ω, Y ω ≤ ball s) (k : ∀ ω, ball t ≤ Z ω) : WithinEach Y Z := WithinEach.mono ⟨t - s, by simp⟩ l k

protected theorem trans (h : WithinEach X Y) (k : WithinEach Y Z) : WithinEach X Z := by
  obtain ⟨⟨s, h⟩, t, k⟩ := And.intro h k
  exact ⟨t + s, fun ω => by rw [← twist_twist]; exact ((twist t).mono (h ω)).trans (k ω)⟩

protected theorem inf (h : WithinEach X Y) (k : WithinEach X Z) : WithinEach X fun ω => Y ω ⊓ Z ω :=
  (h.eventually.and k.eventually).exists.imp fun _ h ω => le_inf (h.1 ω) (h.2 ω)

theorem finsetInf {α} {s : Finset α} {Z : α → Ω → K.Mod Unit} (h : ∀ a ∈ s, WithinEach X (Z a)) : WithinEach X fun ω => s.inf (Z · ω) :=
  (s.eventually_all.2 fun a m => (h a m).eventually).exists.imp fun _ h ω => Finset.le_inf fun a m => h a m ω

end WithinEach

def Shorter (Y' Z' Y Z : K.Mod Unit) : Prop := ∀ t, twist t Y ≤ Z → twist t Y' ≤ Z' ∧ len Y' Z' ≤ len Y Z

namespace Shorter
variable {W X Y Z Y' Z' : K.Mod Unit}

protected theorem trans (h : Shorter W X Y' Z') (k : Shorter Y' Z' Y Z) : Shorter W X Y Z := fun t l => (h t (k t l).1).imp_right (·.trans (k t l).2)

theorem of_le (l : Y' ≤ Y) (k : Z ≤ Z') : Shorter Y' Z' Y Z := fun t h => ⟨(((twist t).mono l).trans h).trans k, len_mono l k ⟨t, h⟩⟩

theorem twist (s) (Y Z : K.Mod Unit) : Shorter (twist s Y) (twist s Z) Y Z := fun t h => ⟨by rwa [twist_comm, twist_le_twist_iff], (len_twist _ _ _ ⟨t, h⟩).le⟩

theorem relImage (R : K.Sub (Unit ⊕ Unit)) (Y Z : K.Mod Unit) : Shorter ((sub R).relImage Y) ((sub R).relImage Z) Y Z :=
  fun t h => ⟨by rw [Hom.map_relImage, twist_sub]; gcongr, len_relImage_le _ _ _ ⟨t, h⟩⟩

theorem relPreimage (R : K.Sub (Unit ⊕ Unit)) (Y Z : K.Mod Unit) : Shorter ((sub R).relPreimage Y) ((sub R).relPreimage Z) Y Z :=
  fun t h => ⟨by rw [Hom.map_relPreimage, twist_sub]; gcongr, len_relPreimage_le _ _ _ ⟨t, h⟩⟩

end Shorter

abbrev tw (t : ℝ) (Y : J → Ω → K.Mod Unit) : J → Ω → K.Mod Unit := fun j ω => twist t (Y j ω)

abbrev act (f : J → Ω → Op K) (Y : J → Ω → K.Mod Unit) : J → Ω → K.Mod Unit := fun j ω => opImage (f j ω) (Y j ω)

variable (J Ω) in
@[ext] structure Scale where
  l : Ultrafilter J
  mean : Weight Ω
  unit : J → ℝ
  nonneg (j) : 0 ≤ unit j

namespace Scale
variable (u : Scale J Ω) {W X Y Z Y' Z' : J → Ω → K.Mod Unit} {c d : ℝ}

def LenLe (Y Z : J → Ω → K.Mod Unit) (c : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ j in u.l, WithinEach (Y j) (Z j) ∧ (u.mean fun ω => len (Y j ω) (Z j ω)) ≤ (c + ε) * u.unit j

def LenGe (Y Z : J → Ω → K.Mod Unit) (c : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ j in u.l, WithinEach (Y j) (Z j) → (c - ε) * u.unit j ≤ u.mean fun ω => len (Y j ω) (Z j ω)

def Near (Y Z : J → Ω → K.Mod Unit) : Prop := u.LenLe Y Z 0

@[inherit_doc] scoped[RankTwoForms.Component] notation:50 Y:51 " ≼[" u "] " Z:51 => RankTwoForms.Component.Scale.Near u Y Z

variable {u}

namespace LenLe

theorem of_eventually (h : ∀ᶠ j in u.l, WithinEach (Y j) (Z j) ∧ (u.mean fun ω => len (Y j ω) (Z j ω)) ≤ c * u.unit j) : u.LenLe Y Z c :=
  fun ε e => h.mono fun j h => ⟨h.1, by nlinarith [u.nonneg j, h.2]⟩

theorem of_forall (h : ∀ d > c, u.LenLe Y Z d) : u.LenLe Y Z c := fun ε e => by
  simpa only [add_assoc, add_halves] using h (c + ε / 2) (by linarith) _ (half_pos e)

theorem weaken (h : u.LenLe Y Z c) (l : c ≤ d) : u.LenLe Y Z d := fun ε e => (h ε e).mono fun j h => ⟨h.1, by nlinarith [u.nonneg j, h.2]⟩

theorem near (h : u.LenLe Y Z c) (l : c ≤ 0 := by linarith) : Y ≼[u] Z := h.weaken l

theorem shorter (h : u.LenLe Y Z c) (k : ∀ᶠ j in u.l, ∀ ω, Shorter (Y' j ω) (Z' j ω) (Y j ω) (Z j ω)) : u.LenLe Y' Z' c := fun ε e => by
  filter_upwards [h ε e, k] with j ⟨⟨t, v⟩, h⟩ k
  have v' : WithinEach (Y' j) (Z' j) := ⟨t, fun ω => (k ω t (v ω)).1⟩
  exact ⟨v', (u.mean.mono (fun ω => (k ω t (v ω)).2) v'.bdd (WithinEach.bdd ⟨t, v⟩)).trans h⟩

theorem mono' (h : u.LenLe Y Z c) (k : ∀ᶠ j in u.l, ∀ ω, Y' j ω ≤ Y j ω ∧ Z j ω ≤ Z' j ω) : u.LenLe Y' Z' c :=
  h.shorter (k.mono fun _ k ω => .of_le (k ω).1 (k ω).2)

protected theorem mono (h : u.LenLe Y Z c) (l : Y' ≤ Y) (k : Z ≤ Z') : u.LenLe Y' Z' c := h.mono' (.of_forall fun j ω => ⟨l j ω, k j ω⟩)

protected theorem tw (h : u.LenLe Y Z c) (t) : u.LenLe (tw t Y) (tw t Z) c := h.shorter (.of_forall fun _ _ => .twist _ _ _)

protected theorem act (h : u.LenLe Y Z c) (f) : u.LenLe (act f Y) (act f Z) c := h.shorter (.of_forall fun _ _ => .relImage _ _ _)

theorem add_aux (h : u.LenLe W X c) (k : u.LenLe Y Z d) (v : ∀ j, WithinEach (W j) (X j) → WithinEach (Y j) (Z j) → WithinEach (Y' j) (Z' j))
    (l : ∀ j ω, W j ω ≲ X j ω → Y j ω ≲ Z j ω → len (Y' j ω) (Z' j ω) ≤ len (W j ω) (X j ω) + len (Y j ω) (Z j ω)) : u.LenLe Y' Z' (c + d) := fun ε e => by
  filter_upwards [h _ (half_pos e), k _ (half_pos e)] with j ⟨a, h⟩ ⟨b, k⟩
  have := u.mean.mono (fun ω => l j ω (a.within ω) (b.within ω)) (v j a b).bdd (a.bdd.add b.bdd)
  rw [Weight.map_add] at this
  exact ⟨v j a b, by linarith⟩

protected theorem trans (h : u.LenLe X Y c) (k : u.LenLe Y Z d) : u.LenLe X Z (c + d) := h.add_aux k (fun _ => .trans) fun _ _ a b => len_triangle _ _ _ a b

theorem inf_inf (h : u.LenLe W X c) (k : u.LenLe Y Z d) : u.LenLe (W ⊓ Y) (X ⊓ Z) (c + d) :=
  h.add_aux k (fun _ a b => (a.mono (fun _ => inf_le_left) fun _ => le_rfl).inf (b.mono (fun _ => inf_le_right) fun _ => le_rfl))
    fun _ _ a b => len_inf_inf _ _ _ _ a b

theorem sup_sup (h : u.LenLe W X c) (k : u.LenLe Y Z d) : u.LenLe (W ⊔ Y) (X ⊔ Z) (c + d) :=
  h.add_aux k (fun _ a b => (a.eventually.and b.eventually).exists.imp fun _ h ω => (Hom.map_sup ..).le.trans (sup_le_sup (h.1 ω) (h.2 ω)))
    fun _ _ a b => len_sup_sup _ _ _ _ a b

theorem nonneg (h : u.LenLe Y Z c) (p : ∀ j, 0 < u.unit j) : 0 ≤ c := le_of_forall_pos_le_add fun ε e =>
  (h ε e).exists.elim fun j h => nonneg_of_mul_nonneg_left ((u.mean.nonneg (fun _ => len_nonneg ..) h.1.bdd).trans h.2) (p j)

end LenLe

namespace Near

theorem lenLe (h : Y ≼[u] Z) : u.LenLe Y Z 0 := h

theorem eventually (h : Y ≼[u] Z) {ε} (e : 0 < ε) : ∀ᶠ j in u.l, (u.mean fun ω => len (Y j ω) (Z j ω)) ≤ ε * u.unit j :=
  (h ε e).mono fun _ h => by simpa using h.2

theorem of_eventually (h : ∀ᶠ j in u.l, ∀ ω, Y j ω ≤ Z j ω) : Y ≼[u] Z := LenLe.of_eventually (h.mono fun _ h => ⟨.of_le h, by simp [len_of_le (h _)]⟩)

theorem of_le (h : Y ≤ Z) : Y ≼[u] Z := of_eventually (.of_forall h)

@[refl, simp] protected theorem refl (Y : J → Ω → K.Mod Unit) : Y ≼[u] Y := of_le le_rfl

theorem trans_lenLe (h : X ≼[u] Y) (k : u.LenLe Y Z c) : u.LenLe X Z c := zero_add c ▸ h.lenLe.trans k

theorem _root_.RankTwoForms.Component.Scale.LenLe.trans_near (h : u.LenLe X Y c) (k : Y ≼[u] Z) : u.LenLe X Z c := add_zero c ▸ h.trans k

@[trans] protected theorem trans (h : X ≼[u] Y) (k : Y ≼[u] Z) : X ≼[u] Z := h.trans_lenLe k

instance : IsPreorder (J → Ω → K.Mod Unit) u.Near where
  refl := .refl
  trans _ _ _ := .trans

instance : @Trans (J → Ω → K.Mod Unit) _ _ u.Near (· ≤ ·) u.Near := ⟨fun h l => h.trans (of_le l)⟩
instance : @Trans (J → Ω → K.Mod Unit) _ _ (· ≤ ·) u.Near u.Near := ⟨fun l => (of_le l).trans⟩

protected theorem mono (h : Y ≼[u] Z) (l : Y' ≤ Y) (k : Z ≤ Z') : Y' ≼[u] Z' := LenLe.mono h l k

theorem mono' (h : Y ≼[u] Z) (k : ∀ᶠ j in u.l, ∀ ω, Y' j ω ≤ Y j ω ∧ Z j ω ≤ Z' j ω) : Y' ≼[u] Z' := LenLe.mono' h k

@[gcongr] theorem inf_inf (h : W ≼[u] X) (k : Y ≼[u] Z) : W ⊓ Y ≼[u] X ⊓ Z := (h.lenLe.inf_inf k).near
@[gcongr] theorem sup_sup (h : W ≼[u] X) (k : Y ≼[u] Z) : W ⊔ Y ≼[u] X ⊔ Z := (h.lenLe.sup_sup k).near
@[gcongr] protected theorem tw (h : Y ≼[u] Z) (t) : tw t Y ≼[u] tw t Z := h.lenLe.tw t
@[gcongr] protected theorem act (h : Y ≼[u] Z) (f) : act f Y ≼[u] act f Z := h.lenLe.act f

protected theorem inf (h : X ≼[u] Y) (k : X ≼[u] Z) : X ≼[u] Y ⊓ Z := by simpa using h.inf_inf k
protected theorem sup (h : X ≼[u] Z) (k : Y ≼[u] Z) : X ⊔ Y ≼[u] Z := by simpa using h.sup_sup k

end Near

theorem LenLe.inf_self (h : u.LenLe Y Z c) : u.LenLe Y (Y ⊓ Z) c := by simpa using (Near.refl Y).lenLe.inf_inf h
theorem LenLe.sup_self (h : u.LenLe Y Z c) : u.LenLe (Y ⊔ Z) Z c := by simpa using h.sup_sup (Near.refl Z)

protected theorem LenLe.add (h : u.LenLe X Y c) (k : u.LenLe (X ⊓ Y) Z d) : u.LenLe X Z (c + d) := h.inf_self.trans k

theorem lenLe_or_lenGe (Y Z : J → Ω → K.Mod Unit) (c) : u.LenLe Y Z c ∨ u.LenGe Y Z c := by
  refine (u.l.em fun j => WithinEach (Y j) (Z j) ∧ (u.mean fun ω => len (Y j ω) (Z j ω)) ≤ c * u.unit j).imp .of_eventually fun h ε e => ?_
  exact h.mono fun j h v => by nlinarith [not_le.1 (not_and.1 h v), u.nonneg j]

namespace LenGe

theorem of_forall (h : ∀ d < c, u.LenGe Y Z d) : u.LenGe Y Z c := fun ε e => by
  simpa only [sub_sub, add_halves] using h (c - ε / 2) (by linarith) _ (half_pos e)

theorem weaken (h : u.LenGe Y Z c) (l : d ≤ c) : u.LenGe Y Z d := fun ε e => (h ε e).mono fun j h v => by nlinarith [u.nonneg j, h v]

theorem of_eventually (h : ∀ᶠ j in u.l, WithinEach (Y j) (Z j) → c * u.unit j ≤ u.mean fun ω => len (Y j ω) (Z j ω)) : u.LenGe Y Z c :=
  fun ε e => h.mono fun j h v => by nlinarith [u.nonneg j, h v]

theorem zero (Y Z : J → Ω → K.Mod Unit) : u.LenGe Y Z 0 :=
  of_eventually (.of_forall fun _ v => by simpa using u.mean.nonneg (fun _ => len_nonneg ..) v.bdd)

theorem le (h : u.LenGe Y Z c) (k : u.LenLe Y Z d) (p : ∀ j, 0 < u.unit j) : c ≤ d := le_of_forall_pos_le_add fun ε e =>
  ((h _ (half_pos e)).and (k _ (half_pos e))).exists.elim fun j ⟨h, v, k⟩ => by linarith [le_of_mul_le_mul_right ((h v).trans k) (p j)]

theorem shorter (h : u.LenGe Y' Z' c) (k : ∀ᶠ j in u.l, ∀ ω, Shorter (Y' j ω) (Z' j ω) (Y j ω) (Z j ω)) : u.LenGe Y Z c := fun ε e => by
  filter_upwards [h ε e, k] with j h k ⟨t, v⟩
  have v' : WithinEach (Y' j) (Z' j) := ⟨t, fun ω => (k ω t (v ω)).1⟩
  exact (h v').trans (u.mean.mono (fun ω => (k ω t (v ω)).2) v'.bdd (WithinEach.bdd ⟨t, v⟩))

theorem mono' (h : u.LenGe Y' Z' c) (k : ∀ᶠ j in u.l, ∀ ω, Y' j ω ≤ Y j ω ∧ Z j ω ≤ Z' j ω) : u.LenGe Y Z c :=
  h.shorter (k.mono fun _ k ω => .of_le (k ω).1 (k ω).2)

protected theorem mono (h : u.LenGe Y' Z' c) (l : Y' ≤ Y) (k : Z ≤ Z') : u.LenGe Y Z c := h.mono' (.of_forall fun j ω => ⟨l j ω, k j ω⟩)

protected theorem tw (h : u.LenGe Y Z c) (t) : u.LenGe (tw t Y) (tw t Z) c :=
  h.shorter (.of_forall fun j ω => by simpa [twist_twist, twist_zero] using Shorter.twist (-t) (tw t Y j ω) (tw t Z j ω))

theorem split_aux {X Y Z : Ω → K.Mod Unit} (m : Weight Ω) (v : WithinEach X Z) (l : Z ≤ Y) : WithinEach X Y ∧ WithinEach (X ⊓ Y) Z ∧
    (m fun ω => len (X ω) (Z ω)) = (m fun ω => len (X ω) (Y ω)) + m fun ω => len (X ω ⊓ Y ω) (Z ω) :=
  ⟨v.mono (fun _ => le_rfl) l, v.mono (fun _ => inf_le_left) fun _ => le_rfl, by
    rw [← m.map_add]; exact congrArg m (funext fun ω => len_eq_of_le_right _ (l ω) (v.within ω))⟩

protected theorem add (h : u.LenGe X Y c) (k : u.LenGe (X ⊓ Y) Z d) (l : Z ≤ Y) : u.LenGe X Z (c + d) := fun ε e => by
  filter_upwards [h _ (half_pos e), k _ (half_pos e)] with j h k v
  obtain ⟨a, b, s⟩ := split_aux u.mean v (l j)
  have := k b; simp only [Pi.inf_apply] at this; linarith [h a]

theorem sub_aux (h : u.LenGe X Z c) (k : ∀ e, u.LenLe Y' Z' e → u.LenLe X Z (d + e)) : u.LenGe Y' Z' (c - d) := .of_forall fun x l =>
  (lenLe_or_lenGe Y' Z' x).elim (fun a => .of_eventually <| by
    have e : 0 < (c - d - x) / 3 := by linarith
    filter_upwards [h _ e, k x a _ e] with j h ⟨v, k⟩ v'
    rw [show u.unit j = 0 by nlinarith [h v, u.nonneg j], mul_zero]
    exact u.mean.nonneg (fun _ => len_nonneg ..) v'.bdd) id

theorem sub_left (h : u.LenGe X Z c) (k : u.LenLe X Y d) : u.LenGe Y Z (c - d) := h.sub_aux fun _ => k.trans

theorem sub_right (h : u.LenGe X Z c) (k : u.LenLe (X ⊓ Y) Z d) : u.LenGe X Y (c - d) := h.sub_aux fun e a => add_comm d e ▸ a.add k

end LenGe

theorem LenLe.sub_top (h : u.LenLe X Z c) (k : u.LenGe X Y d) (l : Z ≤ Y) : u.LenLe (X ⊓ Y) Z (c - d) := fun ε e => by
  filter_upwards [h _ (half_pos e), k _ (half_pos e)] with j ⟨v, h⟩ k
  obtain ⟨a, b, s⟩ := LenGe.split_aux u.mean v (l j)
  exact ⟨b, by simp only [Pi.inf_apply]; linarith [k a]⟩

theorem LenLe.sub_bot (h : u.LenLe X Z c) (k : u.LenGe Y Z d) (l : Y ≤ X) : u.LenLe X (Y ⊔ Z) (c - d) := fun ε e => by
  filter_upwards [h _ (half_pos e), k.mono (le_inf l (le_sup_left (b := Z))) le_rfl _ (half_pos e)] with j ⟨v, h⟩ k
  obtain ⟨a, b, s⟩ := LenGe.split_aux u.mean v (le_sup_right (a := Y j))
  have := k b
  exact ⟨a, by simp only [Pi.inf_apply, Pi.sup_apply] at *; linarith⟩

end Scale
end RankTwoForms.Component

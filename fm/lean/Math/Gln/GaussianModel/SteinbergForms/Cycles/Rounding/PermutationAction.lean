import Gln.GaussianModel.SteinbergForms.Cycles.Rounding.LengthTheory

noncomputable section

namespace SteinbergForms.Round
open GaussianFoundations Filter Set Equiv

namespace Move

def near (g : Move) : Filter (Perm Site) := ⨅ U : {U : Set Site // U.Countable}, 𝓟 {p | ∀ s ∈ U.1, p s = g.app s}

theorem eventually_near (g : Move) {U : Set Site} (c : U.Countable) : ∀ᶠ p in g.near, ∀ s ∈ U, p s = g.app s := mem_iInf_of_mem ⟨U, c⟩ fun _ => id

instance (g : Move) : g.near.NeBot := iInf_neBot_of_directed (fun U V => ⟨⟨_, U.2.union V.2⟩, principal_mono.2 fun _ h s m => h s (.inl m),
  principal_mono.2 fun _ h s m => h s (.inr m)⟩) fun U => principal_neBot_iff.2 (Site.exists_extend U.2 g.inj.injOn)

variable {α : Type} [MulAction (Perm Site) α] {U : Set Site} {x : α}

def Supports (U : Set Site) (x : α) : Prop := U.Countable ∧ ∀ p : Perm Site, (∀ s ∈ U, p s = s) → p • x = x

theorem Supports.congr (h : Supports U x) {p q : Perm Site} (e : ∀ s ∈ U, p s = q s) : p • x = q • x := by
  rw [← inv_smul_eq_iff, smul_smul, h.2 _ fun s m => by simp [e s m]]

theorem Supports.smul (h : Supports U x) (p : Perm Site) : Supports (p '' U) (p • x) :=
  ⟨h.1.image _, fun _ e => (smul_smul ..).trans (h.congr fun s m => e _ ⟨s, m, rfl⟩)⟩

variable (α) in
class Supported : Prop where
  out (x : α) : ∃ U, Supports U x

variable [Supported α]

theorem exists_act (g : Move) (x : α) : ∃ y, ∀ᶠ p in g.near, y = p • x :=
  have ⟨_, h⟩ := Supported.out x
  have ⟨q, e⟩ := (g.eventually_near h.1).exists
  ⟨q • x, (g.eventually_near h.1).mono fun _ k => h.congr fun s m => (e s m).trans (k s m).symm⟩

def act (g : Move) (x : α) : α := (g.exists_act x).choose

theorem eventually_act (g : Move) (x : α) : ∀ᶠ p in g.near, g.act x = p • x := (g.exists_act x).choose_spec

theorem Supports.act_eq (h : Supports U x) {g : Move} {p : Perm Site} (e : ∀ s ∈ U, p s = g.app s) : g.act x = p • x :=
  have ⟨_, a, b⟩ := ((g.eventually_act x).and (g.eventually_near h.1)).exists; a.trans (h.congr fun s m => (b s m).trans (e s m).symm)

theorem Supports.act (h : Supports U x) (g : Move) : Supports (g.app '' U) (g.act x) := by
  obtain ⟨p, e⟩ := (g.eventually_near h.1).exists
  rw [h.act_eq e, ← image_congr e]; exact h.smul p

variable (α) in
abbrev action : MulAction Move α where
  smul := act
  one_smul x := have ⟨_, h⟩ := Supported.out x; (h.act_eq (p := 1) fun _ _ => rfl).trans (one_smul ..)
  mul_smul f g x := by
    obtain ⟨U, h⟩ := Supported.out x
    obtain ⟨q, b⟩ := (g.eventually_near h.1).exists
    obtain ⟨p, a⟩ := (f.eventually_near (h.smul q).1).exists
    change act _ x = act f (act g x)
    rw [h.act_eq b, (h.smul q).act_eq a, smul_smul]; exact h.act_eq fun s m => (a _ ⟨s, m, rfl⟩).trans (congrArg _ (b s m))

theorem act_const {x : α} (h : ∀ p : Perm Site, p • x = x) (g : Move) : g.act x = x := have ⟨p, e⟩ := (g.eventually_act x).exists; e.trans (h p)

theorem act_op {f : α → α → α} (h : ∀ (p : Perm Site) x y, p • f x y = f (p • x) (p • y)) (g : Move) (x y) : g.act (f x y) = f (g.act x) (g.act y) := by
  obtain ⟨p, e⟩ := ((g.eventually_act x).and ((g.eventually_act y).and (g.eventually_act (f x y)))).exists
  rw [e.1, e.2.1, e.2.2, h]

theorem disjoint_halves (U V) : Disjoint (left.app '' U) (right.app '' V) := by simp [Set.disjoint_left, (left_ne _ _).symm]

end Move

open Move

structure Placed (σ : Type) where
  R : Type
  [ring : Ring R]
  [act : MulSemiringAction (Perm Site) R]
  [supported : Supported R]
  Line : Type
  [monoid : CommMonoid Line]
  [action : MulDistribMulAction (Perm Site) Line]
  sites : Line → Set Site
  width : Line → σ → ℝ
  Hom : Line → Line → AddSubgroup R
  commute {x y : R} {U V} : Supports U x → Supports V y → Disjoint U V → Commute x y
  supports (L) : Supports (sites L) L
  sites_smul (g : Perm Site) (L) : sites (g • L) = g '' sites L
  width_mul (L E) : width (L * E) = width L + width E
  width_smul (g : Perm Site) (L) : width (g • L) = width L
  one_mem : 1 ∈ Hom 1 1
  comp_mem {L L' L'' f g} : g ∈ Hom L' L'' → f ∈ Hom L L' → g * f ∈ Hom L L''
  smul_mem {L L' f} (g : Perm Site) : f ∈ Hom L L' → g • f ∈ Hom (g • L) (g • L')
  tensor_mem {L L' E E' f g U V} : f ∈ Hom L L' → g ∈ Hom E E' → Supports U f → Supports V g →
    Disjoint (U ∪ sites L ∪ sites L') (V ∪ sites E ∪ sites E') → f * g ∈ Hom (L * E) (L' * E')
  exists_line (w) : ∃ L, 1 ∈ Hom L L ∧ width L = w
  exists_iso {L L'} : 1 ∈ Hom L L → 1 ∈ Hom L' L' → width L = width L' → ∃ f ∈ Hom L L', ∃ g ∈ Hom L' L, g * f = 1 ∧ f * g = 1

attribute [instance] Placed.ring Placed.act Placed.supported Placed.monoid Placed.action

namespace Placed
variable {σ : Type} (𝒮 : Placed σ)

instance instSupportedLine : Supported 𝒮.Line := ⟨fun L => ⟨_, 𝒮.supports L⟩⟩

theorem sites_one : 𝒮.sites 1 = ∅ := eq_empty_of_forall_notMem fun s m => Set.not_countable_univ <| (𝒮.supports 1).1.mono fun t _ => by
  rw [← smul_one (swap s t), 𝒮.sites_smul]; exact ⟨s, m, by simp⟩

theorem sites_act (g : Move) (L) : 𝒮.sites (g.act L) = g.app '' 𝒮.sites L := by
  obtain ⟨p, e⟩ := (g.eventually_near (𝒮.supports L).1).exists
  rw [(𝒮.supports L).act_eq e, 𝒮.sites_smul, image_congr e]

theorem act_mem {L L' f} (g : Move) (h : f ∈ 𝒮.Hom L L') : g.act f ∈ 𝒮.Hom (g.act L) (g.act L') := by
  obtain ⟨p, e⟩ := ((g.eventually_act L).and ((g.eventually_act L').and (g.eventually_act f))).exists
  simpa only [e] using 𝒮.smul_mem p h

abbrev bundles : Bundles σ where
  R := 𝒮.R
  Line := 𝒮.Line
  act := { Move.action 𝒮.R with smul_zero := act_const smul_zero, smul_one := act_const smul_one, smul_add := act_op smul_add, smul_mul := act_op smul_mul' }
  action := { Move.action 𝒮.Line with smul_one := act_const smul_one, smul_mul := act_op smul_mul' }
  width := 𝒮.width
  Hom := 𝒮.Hom
  commute x y := have ⟨_, h⟩ := Supported.out x; have ⟨_, k⟩ := Supported.out y; 𝒮.commute (h.act _) (k.act _) (disjoint_halves ..)
  fixed x := (Supported.out x).imp fun _ h => ⟨h.1, fun _ e => (h.act_eq (p := 1) fun s m => (e s m).symm).trans (one_smul ..)⟩
  fixed_line x := (Supported.out x).imp fun _ h => ⟨h.1, fun _ e => (h.act_eq (p := 1) fun s m => (e s m).symm).trans (one_smul ..)⟩
  width_mul := 𝒮.width_mul
  width_smul g L := have ⟨p, e⟩ := (g.eventually_act L).exists; (congrArg _ e).trans (𝒮.width_smul p L)
  one_mem := 𝒮.one_mem
  comp_mem := 𝒮.comp_mem
  smul_mem := 𝒮.act_mem
  tensor_mem {_ _ _ _ f g} a b := have ⟨_, h⟩ := Supported.out f; have ⟨_, k⟩ := Supported.out g
    𝒮.tensor_mem (𝒮.act_mem left a) (𝒮.act_mem right b) (h.act _) (k.act _) (by erw [sites_act, sites_act, sites_act, sites_act]; simp only [← image_union, disjoint_halves])
  exists_line := 𝒮.exists_line
  exists_iso := 𝒮.exists_iso

instance : MulSemiringAction Move 𝒮.R := 𝒮.bundles.act
instance : MulDistribMulAction Move 𝒮.Line := 𝒮.bundles.action

end Placed
end SteinbergForms.Round

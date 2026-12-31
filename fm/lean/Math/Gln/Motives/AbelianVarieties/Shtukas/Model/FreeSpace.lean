import Gln.Motives.AbelianVarieties.Shtukas.PrimesAndReadings.SpacesOfReadings
import Gln.Motives.AbelianVarieties.Covers.Flags.LatticeCompletion
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory.Model
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags

def rename {α β : Type*} (f : α → β) : Formula α → Formula β
  | .var a => .var (f a)
  | .inf p q => .inf (rename f p) (rename f q)
  | .sup p q => .sup (rename f p) (rename f q)

section
variable {α β γ M N : Type*} [Lattice M] [Lattice N]

@[simp] theorem eval_rename (f : α → β) (g : β → M) (p : Formula α) : (rename f p).eval g = p.eval fun a => g (f a) := by
  induction p <;> simp_all [rename, Formula.eval]

@[simp] theorem rename_rename (f : α → β) (g : β → γ) (p : Formula α) : rename g (rename f p) = rename (fun a => g (f a)) p := by
  induction p <;> simp_all [rename]

theorem map_eval (g : M → N) (inf : ∀ x y, g (x ⊓ y) = g x ⊓ g y) (sup : ∀ x y, g (x ⊔ y) = g x ⊔ g y) (f : α → M)
    (p : Formula α) : g (p.eval f) = p.eval fun a => g (f a) := by
  induction p <;> simp_all [Formula.eval]

theorem eval_le {f : α → M} {x : M} (h : ∀ a, f a ≤ x) (p : Formula α) : p.eval f ≤ x := by
  induction p with
  | var a => exact h a
  | inf p q a _ => exact inf_le_left.trans a
  | sup p q a b => exact sup_le a b

theorem le_eval {f : α → M} {x : M} (h : ∀ a, x ≤ f a) (p : Formula α) : x ≤ p.eval f := by
  induction p with
  | var a => exact h a
  | inf p q a b => exact le_inf a b
  | sup p q a _ => exact a.trans le_sup_left

end

variable {L M : Type} [CompleteLattice L] [GaussianFoundations.RankLattice L] [CompleteSpace L] [CompleteLattice M] [GaussianFoundations.RankLattice M] [CompleteSpace M]

def Below (p q : Formula L) : Prop := ∀ (M : Type) [Lattice M] (f : L → M), Monotone f → p.eval f ≤ q.eval f

variable (L) in
def Free : Type := Quotient (α := Formula L) ⟨fun p q => ∀ (M : Type) [Lattice M] (f : L → M), Monotone f → p.eval f = q.eval f,
  fun _ _ _ _ _ => rfl, fun h M _ f m => (h M f m).symm, fun h k M _ f m => (h M f m).trans (k M f m)⟩

namespace Free

def mk (p : Formula L) : Free L := Quotient.mk _ p

theorem mk_surjective : Function.Surjective (mk (L := L)) := Quotient.mk_surjective

def eval {M : Type} [Lattice M] (f : L → M) (m : Monotone f) : Free L → M := Quotient.lift (Formula.eval f) fun _ _ h => h M f m

instance : Lattice (Free L) where
  le x y := ∀ (M : Type) [Lattice M] (f : L → M) (m : Monotone f), eval f m x ≤ eval f m y
  le_refl _ _ _ _ _ := le_rfl
  le_trans _ _ _ h k M _ f m := (h M f m).trans (k M f m)
  le_antisymm := by rintro ⟨p⟩ ⟨q⟩ h k; exact Quotient.sound fun M _ f m => (h M f m).antisymm (k M f m)
  sup := Quotient.map₂ .sup fun _ _ h _ _ k M _ f m => congrArg₂ max (h M f m) (k M f m)
  inf := Quotient.map₂ .inf fun _ _ h _ _ k M _ f m => congrArg₂ min (h M f m) (k M f m)
  le_sup_left := by rintro ⟨p⟩ ⟨q⟩ M _ f m; exact le_sup_left
  le_sup_right := by rintro ⟨p⟩ ⟨q⟩ M _ f m; exact le_sup_right
  sup_le := by rintro ⟨p⟩ ⟨q⟩ ⟨r⟩ h k M _ f m; exact sup_le (h M f m) (k M f m)
  inf_le_left := by rintro ⟨p⟩ ⟨q⟩ M _ f m; exact inf_le_left
  inf_le_right := by rintro ⟨p⟩ ⟨q⟩ M _ f m; exact inf_le_right
  le_inf := by rintro ⟨p⟩ ⟨q⟩ ⟨r⟩ h k M _ f m; exact le_inf (h M f m) (k M f m)

instance : BoundedOrder (Free L) where
  top := mk (.var ⊤)
  bot := mk (.var ⊥)
  le_top := by rintro ⟨p⟩ M _ f m; exact eval_le (fun _ => m le_top) p
  bot_le := by rintro ⟨p⟩ M _ f m; exact le_eval (fun _ => m bot_le) p

end Free

variable (L) in
structure Shares where
  ν : Formula L → ℝ
  mono {p q} : Below p q → ν p ≤ ν q
  add (p q) : ν (.inf p q) + ν (.sup p q) = ν p + ν q
  var (X) : ν (.var X) = GaussianFoundations.rk X

namespace Shares
variable (s : Shares L)

def val : Val (Free L) where
  eval := Quotient.lift s.ν fun _ _ h => (s.mono fun M _ f m => (h M f m).le).antisymm (s.mono fun M _ f m => (h M f m).ge)
  mono := by rintro ⟨p⟩ ⟨q⟩ h; exact s.mono h
  add := by rintro ⟨p⟩ ⟨q⟩; exact s.add p q

def Lat : Type := Cover.Compl s.val

instance : CompleteLattice s.Lat := inferInstanceAs (CompleteLattice (Cover.Compl s.val))
instance : GaussianFoundations.RankLattice s.Lat := inferInstanceAs (GaussianFoundations.RankLattice (Cover.Compl s.val))
instance : CompleteSpace s.Lat := inferInstanceAs (CompleteSpace (Cover.Compl s.val))

theorem val_sub (p : Formula L) : s.val (Free.mk p) - s.val ⊥ = s.ν p := by
  change s.ν p - s.ν (.var ⊥) = _
  rw [s.var, GaussianFoundations.rk_bot, sub_zero]

def sub : GaussianFoundations.Flag.Map L s.Lat := .ofRk (fun X => Cover.Compl.of s.val (.mk (.var X)))
  (fun _ _ h => OrderHomClass.mono (Cover.Compl.of s.val) fun _ _ _ m => m h) (map_top (Cover.Compl.of s.val))
  fun X => ((Cover.Compl.len_of s.val _).trans (s.val_sub (.var X))).trans (s.var X)

theorem eval_sub (p : Formula L) : p.eval s.sub = Cover.Compl.of s.val (.mk p) := by
  induction p with
  | var a => rfl
  | inf p q a b => exact (congrArg₂ min a b).trans ((Cover.Compl.of s.val).map_inf' (Free.mk p) (Free.mk q)).symm
  | sup p q a b => exact (congrArg₂ max a b).trans ((Cover.Compl.of s.val).map_sup' (Free.mk p) (Free.mk q)).symm

theorem len_eval (p : Formula L) : GaussianFoundations.rk (p.eval s.sub) = s.ν p := by
  rw [eval_sub]; exact (Cover.Compl.len_of s.val _).trans (s.val_sub p)

theorem dense : DenseRange fun p : Formula L => p.eval s.sub := by
  simp only [eval_sub]
  exact (Cover.Compl.dense s.val).mono (Free.mk_surjective.range_comp _).ge

theorem grade : GaussianFoundations.Flag.Map.IsSpec s.sub := ⟨fun X => (s.len_eval (.var X)).trans (s.var X)⟩

theorem exists_lift {g : L → M} (m : Monotone g) (top : g ⊤ = ⊤) (h : ∀ p, GaussianFoundations.rk (p.eval g) = s.ν p) :
    ∃ e : GaussianFoundations.Flag.Map s.Lat M, GaussianFoundations.Flag.Map.IsEmb e ∧ ∀ X, e (s.sub X) = g X := by
  have l (x : Free L) : GaussianFoundations.rk (x.eval g m) = 1 * (s.val x - s.val ⊥) := by
    obtain ⟨p, rfl⟩ := Free.mk_surjective x
    rw [val_sub, one_mul]; exact h p
  obtain ⟨e, he, eq⟩ := Cover.Compl.embed_lift (v := s.val) (f := Free.eval g m) (by rintro ⟨p⟩ ⟨q⟩; rfl) l top
  exact ⟨e, he, fun X => (congrFun eq _).trans
    (Cover.Compl.lift_of (Cover.Compl.gap_le_of_len (f := Free.eval g m) (fun (x y : Free L) (h : x ≤ y) => h M g m) l) _)⟩

def lift (g : L → M) : s.Lat → M :=
  Classical.epsilon fun e => (∃ k : GaussianFoundations.Flag.Map s.Lat M, k.IsEmb ∧ ⇑k = e) ∧ ∀ X, e (s.sub X) = g X

theorem lift_spec {g : L → M} (m : Monotone g) (top : g ⊤ = ⊤) (h : ∀ p, GaussianFoundations.rk (p.eval g) = s.ν p) :
    (∃ k : GaussianFoundations.Flag.Map s.Lat M, k.IsEmb ∧ ⇑k = s.lift g) ∧ ∀ X, s.lift g (s.sub X) = g X :=
  let ⟨k, a, b⟩ := s.exists_lift m top h
  Classical.epsilon_spec (p := fun e => (∃ k : GaussianFoundations.Flag.Map s.Lat M, k.IsEmb ∧ ⇑k = e) ∧ ∀ X, e (s.sub X) = g X) ⟨k, ⟨k, a, rfl⟩, b⟩

theorem ext {e f : GaussianFoundations.Flag.Map s.Lat M} (he : e.IsEmb) (hf : f.IsEmb) (h : ∀ X, e (s.sub X) = f (s.sub X)) (X) : e X = f X :=
  s.dense.induction_on X (isClosed_eq e.continuous f.continuous) fun p => by
    simp only [map_eval e he.inf he.sup, map_eval f hf.inf hf.sup, h]

attribute [irreducible] sub lift

end Shares
end ShtukaTheory.Model

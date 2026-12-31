import Gln.GaussianModel.RationalPoints.Construction.Family.Degree
import Gln.GaussianModel.RationalPoints.Construction.Peeling.Basic

noncomputable section
namespace GaussianFoundations.Points.Construction
open Filter Topology Lin.Sub Fam Peel
variable {k : Type} [Field k] [Ground k] [Uncountable k] {X X' : Type} [Variety k X] [Variety k X'] {ι κ J : Type} [Finite ι] [Finite κ] [Finite J]
  {L : Lin} [Module k L.M] [Linear k L] [Ranked L] {τ : Type*} [Fintype τ]

variable (k L) in
structure FibreDeg where
  amb : L.Sub Unit
  C : Class L
  [scalars : C.HasScalars k]
  d {ι : Type} [Finite ι] : L.Sub ι → ℝ
  mem_ambient : C amb
  d_bot {ι : Type} [Finite ι] : d (⊥ : L.Sub ι) = 0
  d_right {ι : Type} [Finite ι] (κ : Type) [Finite κ] {Y : L.Sub ι} : C Y → d (Y.right κ) = Nat.card κ * d Y
  kfibre {ι κ : Type} [Finite ι] [Finite κ] (f : Matrix κ ι k) {Y : L.Sub ι} {Y' : L.Sub κ} : C Y → C Y' →
    d Y + d Y' ≤ d (Y ⊓ Y'.scalarComap f) + d (Y.scalarMap₂ f ⊔ Y')
  nonpos {ι : Type} [Finite ι] {Y : L.Sub ι} : C Y → Y ≤ amb.pow ι → d Y ≤ 0
  closed (ι : Type) [Finite ι] (t : ℝ) : IsClosed {Y : L.Sub ι | C Y ∧ t ≤ d Y}
  general {X : Type} [Variety k X] {ι : Type} [Finite ι] {Y : (Fam X L).Sub ι} : C.fam X Y → ∃ r, ∀ᶠ p in general X, d (Y.fibre p) = r

attribute [instance] FibreDeg.scalars
attribute [simp] FibreDeg.d_bot

variable (J τ) in
structure Vectors where
  p : τ → ℝ
  v : τ → J → ℤ
  pos (i) : 0 < p i

def twisted (v : J → ℤ) (φ : ℤ) (j : Option J) : ℤ := j.elim φ v

@[simps] def Vectors.twist (T : Vectors J τ) (φ : τ → ℤ) : Vectors (Option J) τ := ⟨T.p, fun i => twisted (T.v i) (φ i), T.pos⟩

omit [Ground k] [Uncountable k] [Finite J] in
theorem restrict_some_surjective : Function.Surjective fun (p : Option J → M k) (j : J) => p j := fun p => ⟨(·.elim 0 p), rfl⟩

abbrev Fam.lift : Emb (Fam (J → M k) L) (Fam (Option J → M k) L) := pull (fun p j => p j) restrict_some_surjective

@[simp] theorem Fam.fin_lift [Complete L] {v φ} {Y : (Fam (J → M k) L).Sub ι} : Fam.Fin (twisted v φ) (Fam.lift Y) ↔ Fam.Fin v Y :=
  fin_pull _ _ fun _ _ => rfl

@[simp] theorem Fam.deg_lift [Complete L] {v φ} {Y : (Fam (J → M k) L).Sub ι} : Fam.deg (twisted v φ) (Fam.lift Y) = Fam.deg v Y :=
  deg_pull _ _ fun _ _ => rfl

namespace FibreDeg
variable (B : FibreDeg k L) {Y Y' : (Fam X L).Sub ι}

def deg (Y : (Fam X L).Sub ι) : ℝ := Classical.epsilon fun r => ∀ᶠ p in Construction.general X, B.d (Y.fibre p) = r

variable {B}

theorem fibre_deg (h : B.C.fam X Y) : ∀ᶠ p in Construction.general X, B.d (Y.fibre p) = B.deg Y := Classical.epsilon_spec (B.general h)

theorem deg_eq {r} (h : ∀ᶠ p in Construction.general X, B.d (Y.fibre p) = r) : B.deg Y = r :=
  let ⟨_, a, b⟩ := (h.and (Classical.epsilon_spec (p := fun r => ∀ᶠ p in Construction.general X, B.d (Y.fibre p) = r) ⟨r, h⟩)).exists; b.symm.trans a

@[simp] theorem deg_const (N : L.Sub ι) : B.deg (const X N) = B.d N := deg_eq ((fibre_const X N).mono fun _ => congrArg _)
@[simp] theorem deg_bot : B.deg (⊥ : (Fam X L).Sub ι) = 0 := deg_eq ((fibre_bot X ι L).mono fun _ e => by simp [e])

theorem _root_.GaussianFoundations.Class.fam_pull {P : Class L} {φ : X' → X} (s m) (h : P.fam X Y) : P.fam X' (pull φ s m Y) := by
  filter_upwards [fibre_pull Y s m, (m.general s).eventually h] with p e h using e ▸ h

theorem deg_pull {φ : X' → X} (s m) (h : B.C.fam X Y) : B.deg (pull φ s m Y) = B.deg Y := deg_eq <| by
  filter_upwards [fibre_pull Y s m, (m.general s).eventually (fibre_deg h)] with p e h using e ▸ h

theorem super {N N' : L.Sub ι} (h : B.C N) (h' : B.C N') : B.d N + B.d N' ≤ B.d (N ⊔ N') + B.d (N ⊓ N') := by
  classical simpa [add_comm] using B.kfibre 1 h h'

theorem deg_super (h : B.C.fam X Y) (h' : B.C.fam X Y') : B.deg Y + B.deg Y' ≤ B.deg (Y ⊔ Y') + B.deg (Y ⊓ Y') :=
  eventually_const (f := Construction.general X).1 <| by
    filter_upwards [h, h', fibre_deg h, fibre_deg h', fibre_deg (Class.sup _ h h'), fibre_deg (Class.inf _ h h'), fibre_sup Y Y', fibre_inf Y Y']
      with p h h' a b c d e f
    rw [← a, ← b, ← c, ← d, e, f]; exact super h h'

theorem isClosed_deg (t : ℝ) : IsClosed {Y : (Fam X L).Sub ι | B.C.fam X Y ∧ t ≤ B.deg Y} := IsSeqClosed.isClosed fun Z Y h l => by
  have : ∀ᶠ p in Construction.general X, B.C (Y.fibre p) ∧ t ≤ B.d (Y.fibre p) := by
    filter_upwards [tendsto_fibre l, eventually_countable_forall.2 fun n => (fibre_deg (h n).1).and (h n).1] with p l a
    exact (B.closed ι t).mem_of_tendsto l (.of_forall fun n => ⟨(a n).2, (a n).1 ▸ (h n).2⟩)
  have m : B.C.fam X Y := this.mono fun _ => And.left
  exact ⟨m, let ⟨_, a, e⟩ := (this.and (fibre_deg m)).exists; e ▸ a.2⟩

variable (B) [Complete L] (T : Vectors J τ)

structure Mem (Y : (Fam (J → M k) L).Sub ι) : Prop where
  fam : B.C.fam _ Y
  le : Y ≤ (const _ B.amb).pow ι
  fin (i) : Fam.Fin (T.v i) Y

private theorem deg_nonpos (h : B.C.fam X Y) (l : Y ≤ (const _ B.amb).pow ι) : B.deg Y ≤ 0 := eventually_const (f := Construction.general X).1 <| by
  filter_upwards [h, fibre_deg h, le_iff.1 (l.trans_eq (Lax.map_pow ..).symm), fibre_const X (B.amb.pow ι)] with p h a l e
  exact a ▸ B.nonpos h (e ▸ l)

private theorem sum_nonpos (s : Finset τ) (Y : (Fam (J → M k) L).Sub ι) : ∑ i ∈ s, T.p i * Fam.deg (T.v i) Y ≤ 0 :=
  Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (T.pos i).le Fam.deg_nonpos

private theorem isClosed_sum (s : Finset τ) (t : ℝ) :
    IsClosed {Y : (Fam (J → M k) L).Sub ι | (∀ i ∈ s, Fam.Fin (T.v i) Y) ∧ t ≤ ∑ i ∈ s, T.p i * Fam.deg (T.v i) Y} := by
  induction s using Finset.cons_induction generalizing t with
  | empty => simpa using isClosed_const
  | cons i s _ ih =>
    simp only [Finset.forall_mem_cons, Finset.sum_cons]
    exact isClosed_add ⟨0, fun Y _ => by simpa using sum_nonpos T {i} Y⟩ ⟨0, fun Y _ => sum_nonpos T s Y⟩
      (fun t => by simpa only [div_le_iff₀' (T.pos i)] using Fam.isClosed_deg (T.v i) (t / T.p i)) ih t

variable (ι) in
@[simps] def mix : Deg ((Fam (J → M k) L).Sub ι) where
  C := B.Mem T
  d Y := B.deg Y + ∑ i, T.p i * Fam.deg (T.v i) Y
  bot := ⟨Class.bot _, bot_le, fun _ => Class.bot _⟩
  d_bot := by simp
  sup h h' := ⟨Class.sup _ h.1 h'.1, sup_le h.2 h'.2, fun i => Class.sup _ (h.3 i) (h'.3 i)⟩
  inf h h' := ⟨Class.inf _ h.1 h'.1, inf_le_left.trans h.2, fun i => Class.inf _ (h.3 i) (h'.3 i)⟩
  super h h' := by
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => mul_le_mul_of_nonneg_left (Fam.deg_super (h.3 i) (h'.3 i)) (T.pos i).le
    simp only [mul_add, Finset.sum_add_distrib] at this; linarith [deg_super h.1 h'.1]
  bdd := ⟨0, fun Y h => add_nonpos (B.deg_nonpos h.1 h.2) (sum_nonpos ..)⟩
  closed t := by
    convert isClosed_add (C := fun Y : (Fam (J → M k) L).Sub ι => B.C.fam _ Y ∧ Y ≤ (const _ B.amb).pow ι) (d := B.deg)
      ⟨0, fun _ h => B.deg_nonpos h.1 h.2⟩ ⟨0, fun Y _ => sum_nonpos T .univ Y⟩
      (fun t => by simpa only [and_right_comm] using (B.isClosed_deg t).and (isClosed_Iic (a := (const (J → M k) B.amb).pow ι)))
      (isClosed_sum T .univ) t using 4
    exact ⟨fun h => ⟨⟨h.1, h.2⟩, fun i _ => h.3 i⟩, fun h => ⟨h.1.1, h.1.2, by simpa using h.2⟩⟩

end FibreDeg
end GaussianFoundations.Points.Construction

import Gln.GaussianModel.RationalPoints.Construction.Family.Mixture

noncomputable section
namespace GaussianFoundations.Points.Construction
open Filter Topology Lin.Sub Fam Peel
variable {k : Type} [Field k] {ι β J : Type} [Finite ι] [Fintype β] [Finite J] {L : Lin} [Module k L.M] [Linear k L] {τ : Type*} [Fintype τ]
  {w : β → M k → k} {u : M k}

@[simps] def Peel.Deg.within {α : Type*} [Lattice α] [OrderBot α] [RankLattice α] (D : Deg α) (A : α) (ν : ℝ) : Deg α :=
  have b : ∃ K, ∀ S ≤ A, ν * rk S ≤ K := ⟨|ν| * rk A, fun _ l => by gcongr; exacts [rk_nonneg _, le_abs_self _]⟩
  { C S := D.C S ∧ S ≤ A
    d S := D.d S + ν * rk S
    bot := ⟨D.bot, bot_le⟩
    d_bot := by simp [D.d_bot, rk_bot]
    sup x y := ⟨D.sup x.1 y.1, sup_le x.2 y.2⟩
    inf x y := ⟨D.inf x.1 y.1, inf_le_left.trans x.2⟩
    super {S S'} x y := by linear_combination D.super x.1 y.1 - ν * rk_sup_add_inf S S'
    bdd := let ⟨_, a⟩ := D.bdd; let ⟨_, b⟩ := b; ⟨_, fun S h => add_le_add (a S h.1) (b S h.2)⟩
    closed := isClosed_add D.bdd b D.closed fun _ => isClosed_Iic.and (isClosed_le continuous_const (by fun_prop)) }

def evalRow (w : β → M k → k) (u : M k) : Matrix Unit β k := .of fun _ b => w b u

@[simp] theorem act_evalRow {V : Type} [AddCommGroup V] [Module k V] (x : β → V) : act (evalRow w u) x = fun _ => ∑ b, w b u • x b := act_eq ..

def valued (w : β → M k → k) (u : M k) (E : L.Sub β) (A N : L.Sub ι) : L.Sub (β × ι) := N.scalarComap (evalAt ι w u) ⊓ E.tens A

structure IsUnitAt (w : β → M k → k) (u : M k) (E : L.Sub β) (e : β → k) : Prop where
  mem (y) : (fun b => e b • y) ∈ E
  one : ∑ b, w b u * e b = 1

section Fibre
variable {E : L.Sub β} {A N : L.Sub ι} {e : β → k}

theorem tens_le_valued (l : N ≤ A) : E.tens N ≤ valued w u E A N := fun x h => by
  rw [mem_tens] at h
  refine ⟨mem_scalarComap.2 ?_, mem_tens.2 ⟨h.1, fun b => l (h.2 b)⟩⟩
  simpa [act_evalAt] using act_mem (evalRow w u) h.2 ()

theorem valued_bot : valued w u E A ⊥ = (E ⊓ scalarKer (evalRow w u)).tens A := by
  ext; simp [valued, act_evalAt, funext_iff, forall_and]; tauto

theorem valued_inf (N' : L.Sub ι) : valued w u E A (N ⊓ N') = valued w u E A N ⊓ valued w u E A N' := by
  rw [valued, scalarComap_inf, inf_inf_distrib_right]; rfl
theorem valued_inf_ker : valued w u E A N ⊓ scalarKer (evalAt ι w u) = valued w u E A ⊥ := by rw [valued, inf_right_comm, ← scalarComap_inf, inf_bot_eq]; rfl

namespace IsUnitAt
variable (h : IsUnitAt w u E e)
include h

variable (ι) in
theorem exists_section : ∃ σ : Matrix (β × ι) ι k, (∀ y : ι → L.M, act (evalAt ι w u) (act σ y) = y) ∧ ∀ N : L.Sub ι, N.scalarMap₂ σ ≤ E.tens N :=
  ⟨scalarMatrixOf k fun y p => e p.1 • y p.2, by simp [act_evalAt, smul_smul, ← Finset.sum_smul, h.one], fun N => scalarMap_le_iff_le_scalarComap.2 fun y m => by
    simpa [h.mem] using fun b => fun_smul_mem N (e b) m⟩

theorem scalarMap_valued_evalAt (l : N ≤ A) : (valued w u E A N).scalarMap₂ (evalAt ι w u) = N :=
  let ⟨σ, a, b⟩ := h.exists_section ι
  le_antisymm (scalarMap_le_iff_le_scalarComap.2 inf_le_left) fun y m => ⟨_, tens_le_valued l (b N (act_mem_scalarMap σ m)), a y⟩

theorem d_valued [Ground k] [Uncountable k] [Ranked L] {B : FibreDeg k L} (l : N ≤ A) (o : B.C E) (a : B.C A) (n : B.C N) :
    B.d (valued w u E A N) = B.d (valued w u E A ⊥) + B.d N := by
  have m {N} (n : B.C N) : B.C (valued w u E A N) := by unfold valued; in_class
  obtain ⟨σ, s, t⟩ := h.exists_section ι
  have t := (t N).trans (tens_le_valued (w := w) (u := u) l)
  have h₁ := B.kfibre (evalAt ι w u) (m n) B.C.bot
  have h₂ := B.kfibre σ n B.C.bot
  have h₃ := B.super (B.C.kmap (f := σ) n) (m B.C.bot)
  have e₁ : N ⊓ scalarKer σ = ⊥ := le_bot_iff.1 fun y m => by simpa [show act σ y = 0 from m.2] using (s y).symm
  have e₂ : N.scalarMap₂ σ ⊓ valued w u E A ⊥ = ⊥ := le_bot_iff.1 <| by
    rintro _ ⟨⟨y, -, rfl⟩, z, -⟩; simp [show y = 0 from (s y).symm.trans z]
  have e₃ : N.scalarMap₂ σ ⊔ valued w u E A ⊥ = valued w u E A N := by
    have : (N.scalarMap₂ σ).scalarMap₂ (evalAt ι w u) = N := by ext; simp [s]
    rw [valued, ← sup_inf_assoc_of_le _ (t.trans inf_le_right), ← scalarComap_scalarMap, this]; rfl
  simp only [valued_inf_ker, h.scalarMap_valued_evalAt l, sup_bot_eq, e₁, e₂, e₃, B.d_bot] at h₁ h₂ h₃; linarith

end IsUnitAt
end Fibre

variable [Ground k] [Uncountable k] [Ranked L] {E : (Fam (J → M k) L).Sub β} {A Y : (Fam (J → M k) L).Sub ι} {t : J → ℤ}

variable (w u E A Y) in
theorem fibre_valued : ∀ᶠ p in general _, (valued w u E A Y).fibre p = valued w u (E.fibre p) (A.fibre p) (Y.fibre p) := by
  filter_upwards [fibre_inf (Y.scalarComap (evalAt ι w u)) (E.tens A), fibre_kcomap Y (evalAt ι w u), fibre_tens E A] with p a b c
  rw [valued, a, b, c]; rfl

variable [Complete L]

variable (w u E) in
structure Free (ν : (J → ℤ) → ℝ) : Prop where
  ordinary : (Ordinary k L).fam _ E
  fin (t : J → ℤ) : Fam.Fin t E
  unit : ∀ᶠ p in general _, ∃ e, IsUnitAt w u (E.fibre p) e
  deg (t : J → ℤ) : Fam.deg t (E ⊓ scalarKer (evalRow w u)) = Fam.deg t E + ν t

namespace Free
variable {ν : (J → ℤ) → ℝ} (h : Free w u E ν)
include h

theorem mem (P : Class L) [s : P.HasScalars k] : P.fam _ E := Class.fam_mono (sInf_le s) h.ordinary

theorem scalarMap_valued_evalAt_eq (l : Y ≤ A) : (valued w u E A Y).scalarMap₂ (evalAt ι w u) = Y := eq_iff.2 <| by
  filter_upwards [h.unit, le_iff.1 l, fibre_valued w u E A Y, eventually_fibre_scalarMap_eq (valued w u E A Y) (evalAt ι w u)] with p ⟨e, h⟩ l a b
  rw [b, a, h.scalarMap_valued_evalAt l]

theorem rk_valued (l : Y ≤ A) : rk (valued w u E A Y) = rk (valued w u E A ⊥) + rk Y := by
  rw [← rk_kexact (evalAt ι w u), valued_inf_ker, h.scalarMap_valued_evalAt_eq l]

theorem rk_eq : rk E = rk (E ⊓ scalarKer (evalRow w u)) + 1 := by
  have : E.scalarMap₂ (evalRow w u) = ⊤ := top_unique <| le_iff.2 <| by
    filter_upwards [h.unit, eventually_fibre_scalarMap_eq E (evalRow w u)] with p ⟨e, h⟩ a y _
    rw [a]; exact mem_scalarMap.2 ⟨_, h.mem (y ()), by simp [smul_smul, ← Finset.sum_smul, h.one]⟩
  simp [← rk_kexact (evalRow w u) E, this]

theorem deg_valued (l : Y ≤ A) (a : Fam.Fin t A) (y : Fam.Fin t Y) :
    Fam.deg t (valued w u E A Y) = Fam.deg t (valued w u E A ⊥) + Fam.deg t Y - ν t * rk Y := by
  have r := h.rk_eq; have d := h.deg t; have o := h.ordinary; have e := h.fin t
  have z := valued_bot (w := w) (u := u) (E := E) (A := A)
  have i₁ : valued w u E A Y ⊓ (E ⊓ scalarKer (evalRow w u)).left ι = valued w u E A ⊥ := by
    rw [← valued_inf_ker (N := Y)]; ext; simp [valued, act_evalAt, funext_iff, forall_and]; tauto
  have s : E.tens Y ⊔ valued w u E A ⊥ = valued w u E A Y := by
    have := h.scalarMap_valued_evalAt_eq (le_refl Y)
    rw [le_antisymm (a := valued w u E Y Y) inf_le_right (tens_le_valued le_rfl)] at this
    rw [valued, ← sup_inf_assoc_of_le _ ((tens_le_valued (w := w) (u := u) l).trans inf_le_right), ← scalarComap_scalarMap, this]; rfl
  have o' : (Ordinary k L).fam _ (E ⊓ scalarKer (evalRow w u)) := by in_class
  have e' : Fam.Fin t (E ⊓ scalarKer (evalRow w u)) := by in_class
  have le : E ⊓ scalarKer (evalRow w u) ≤ E := inf_le_left
  generalize E ⊓ scalarKer (evalRow w u) = E' at *
  have i₂ : E.tens Y ⊓ valued w u E A ⊥ = E'.tens Y := by
    rw [z]; ext; simp only [mem_inf, mem_tens]; exact ⟨fun h => ⟨h.2.1, h.1.2⟩, fun h => ⟨⟨fun i => le (h.1 i), h.2⟩, h.1, fun b => l (h.2 b)⟩⟩
  have s' : valued w u E A Y ⊔ E'.left ι = E'.left ι ⊔ E.tens Y := by
    rw [← s, z, sup_assoc, sup_of_le_right (a := E'.tens A) inf_le_left, sup_comm]
  have b : (⊥ : (Fam (J → M k) L).Sub β).left ι = ⊥ := by simp [← rk_eq_zero, rk_bot]
  have h₁ := deg_super (Class.tens _ e y) (z ▸ Class.tens _ e' a)
  have h₂ := deg_super (t := t) (Y := valued w u E A Y) (Y' := E'.left ι) (by unfold valued; in_class) (by in_class)
  have d₁ := deg_tens (Class.bot _) o bot_le (Class.bot _) e y
  have d₂ := deg_tens (Class.bot _) o' bot_le (Class.bot _) e' y
  have d₃ := deg_tens o' o' le_rfl e' e' y
  rw [sup_of_le_left (b := E'.tens Y) inf_le_left] at d₃
  simp only [b, bot_sup_eq, rk_bot, Fam.deg_bot] at d₁ d₂
  rw [s, i₂, d₁, d₂, r, d] at h₁; rw [s', i₁, deg_tens o' o le e' e y, d₃, r, d] at h₂; linarith

theorem fibreDeg_valued {B : FibreDeg k L} (l : Y ≤ A) (a : B.C.fam _ A) (y : B.C.fam _ Y) :
    B.deg (valued w u E A Y) = B.deg (valued w u E A ⊥) + B.deg Y := FibreDeg.deg_eq <| by
  have o := h.mem B.C
  have z : B.C.fam _ (valued w u E A ⊥) := by unfold valued; in_class
  filter_upwards [h.unit, le_iff.1 l, o, a, y, fibre_valued w u E A Y, fibre_valued w u E A ⊥, B.fibre_deg z, B.fibre_deg y,
    fibre_bot (J → M k) ι L] with p ⟨e, h⟩ l o a y b c d f g
  rw [← d, ← f, b, c, g, h.d_valued l o a y]

theorem point {α : Type*} [Lattice α] [OrderBot α] [RankLattice α] {D : Deg α} {B : FibreDeg k L} {T : Vectors J τ} {ψ : α → (Fam (J → M k) L).Sub ι}
    (p : Peel.Point D (B.mix ι T) 1 ψ) (z : ψ ⊥ = ⊥) : Peel.Point D ((B.mix (β × ι) T).within (E.left ι) (∑ i, T.p i * ν (T.v i))) 1
      fun Y => valued w u E ((const _ B.amb).pow ι) (ψ Y) := by
  set A := (const (J → M k) B.amb).pow ι
  set Q := (B.mix (β × ι) T).within (E.left ι) (∑ i, T.p i * ν (T.v i))
  have a : B.C.fam _ A := Class.pow _ (Class.fam_const.2 B.mem_ambient)
  have a' t : Fam.Fin t A := Class.pow _ (fin_const _)
  have top : E.tens A = E.left ι ⊓ (const _ B.amb).pow _ := by ext; simp [A]
  have mem {Y} (y : B.Mem T Y) : Q.C (valued w u E A Y) :=
    ⟨⟨Class.inf _ (Class.kcomap _ y.1) (Class.tens _ (h.mem _) a), inf_le_right.trans (top.le.trans inf_le_right),
      fun i => Class.inf _ (Class.kcomap _ (y.3 i)) (Class.tens _ (h.fin _) (a' _))⟩, inf_le_right.trans inf_le_left⟩
  have d {Y} (y : B.Mem T Y) : Q.d (valued w u E A Y) = Q.d (valued w u E A ⊥) + (B.mix ι T).d Y := by
    simp only [Q, Deg.within_d, FibreDeg.mix_d, h.rk_valued (A := A) y.2, h.fibreDeg_valued (A := A) y.2 a y.1, h.deg_valued (A := A) y.2 (a' _) (y.3 _),
      mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul]
    ring
  refine ⟨one_pos, fun y => mem (p.mem y), fun y y' => by rw [p.map_inf y y', valued_inf], fun y => ?_, fun y => ?_, fun {v s M S} => ?_⟩
  · rw [h.rk_valued (A := A) (p.mem y).2, p.rk_eq y, z, rk_bot, zero_add]
  · rw [d (p.mem y), p.d_eq y, z, Deg.d_bot, zero_add]
  · intros; rename_i m l
    rw [z] at l
    have hi : S ≤ E.tens A := top ▸ le_inf m.2 m.1.2
    obtain ⟨Y, y, rfl⟩ : ∃ Y, B.Mem T Y ∧ valued w u E A Y = S :=
      ⟨S.scalarMap₂ (evalAt ι w u), ⟨Class.kmap _ m.1.1, scalarMap_le_iff_le_scalarComap.2 (hi.trans ((tens_le_valued le_rfl).trans inf_le_left)), fun i => Class.kmap _ (m.1.3 i)⟩,
        by rw [valued, scalarComap_scalarMap, sup_inf_assoc_of_le _ hi]; exact sup_eq_left.2 l⟩
    have r (F) := h.rk_valued (A := A) (Y := Y ⊓ F) (inf_le_left.trans y.2)
    suffices (B.mix ι T).d Y - (B.mix ι T).d (ψ ⊥) + s * (rk Y - rk (ψ ⊥)) + v.sum (fun F => rk (Y ⊓ ψ F) - rk (ψ ⊥)) ≤ 1 * M by
      simpa only [z, d y, ← valued_inf, r, h.rk_valued (A := A) y.2, add_sub_cancel_left, Deg.d_bot, rk_bot, sub_zero]
    apply p.descent <;> first | assumption | exact z ▸ bot_le

end Free
end GaussianFoundations.Points.Construction

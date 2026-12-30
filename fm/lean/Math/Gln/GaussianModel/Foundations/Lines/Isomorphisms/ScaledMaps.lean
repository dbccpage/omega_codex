import Gln.GaussianModel.Foundations.Lines.Space.Main

noncomputable section
namespace GaussianFoundations.Lines.Isom
open Space.Sub ENNReal Flags
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {E F E' F' G S : Space Ω} {a b c : ℝ} {I J K : Type}

structure Scaled (a : ℝ) (φ : E.Sub → F.Sub) : Prop where
  pos : 0 < a
  top : φ ⊤ = ⊤
  inf (X Y) : φ (X ⊓ Y) = φ X ⊓ φ Y
  iSup {σ : Type} (X : σ → E.Sub) : φ (⨆ i, X i) = ⨆ i, φ (X i)
  excess (X Y) : (φ X).excess (φ Y) = .ofReal a * X.excess Y

namespace Scaled
variable {φ : E.Sub → F.Sub} {X Y : E.Sub}

theorem of_orderIso (e : E.Sub ≃o F.Sub) (h : ∀ X Y, (e X).excess (e Y) = X.excess Y) : Scaled 1 e :=
  ⟨one_pos, e.map_top, e.map_inf, e.map_iSup, by simpa⟩

theorem refl (E : Space Ω) : Scaled 1 fun X : E.Sub => X := of_orderIso (.refl _) fun _ _ => rfl

variable (h : Scaled a φ)
include h

theorem bot : φ ⊥ = ⊥ := by simpa only [iSup_of_empty] using h.iSup Empty.elim
theorem sup (X Y) : φ (X ⊔ Y) = φ X ⊔ φ Y := by simpa [iSup_bool_eq] using h.iSup (cond · X Y)
theorem le_iff : φ X ≤ φ Y ↔ X ≤ Y := by simp [← isExcess.eq_zero, h.excess, h.pos.not_ge]
theorem injective : φ.Injective := fun _ _ => by simp [le_antisymm_iff, h.le_iff]
theorem rank (X) : (φ X).rank = .ofReal a * X.rank := by rw [rank_eq, ← h.bot]; exact h.excess ..
theorem corank (X) : (φ X).corank = .ofReal a * X.corank := by rw [corank_eq, ← h.top]; exact h.excess ..
theorem flag {u : ℝ → E.Sub} (f : IsFlag u) : IsFlag fun c => φ (u c) := ⟨fun _ _ l => h.le_iff.2 (f.anti l), fun l => by rw [f.top l, h.top]⟩

theorem trans {ψ : F.Sub → G.Sub} (k : Scaled b ψ) (e : c = a * b := by simp) : Scaled c fun X => ψ (φ X) :=
  ⟨e ▸ mul_pos h.pos k.pos, by rw [h.top, k.top], by simp [h.inf, k.inf], by simp [h.iSup, k.iSup],
    fun X Y => by rw [k.excess, h.excess, e, ofReal_mul h.pos.le]; ring⟩

end Scaled

theorem pull_sup (e : J ≃ I) (X Y : Ind Ω I) : (X ⊔ Y).pull e = X.pull e ⊔ Y.pull e := (Ind.reindex e).map_sup X Y
theorem pull_iSup (e : J ≃ I) (X : K → Ind Ω I) : (⨆ k, X k).pull e = ⨆ k, (X k).pull e := (Ind.reindex e).map_iSup X

theorem exists_move (s : Site ↪ Site) (e : F.I ≃ E.I) (b : (E.bot.shift s).pull e = F.bot) (t : (E.top.shift s).pull e = F.top) :
    ∃ φ : E.Sub → F.Sub, Scaled 1 φ ∧ ∀ X, (φ X).1 = (X.1.shift s).pull e := by
  obtain ⟨φ, v⟩ : ∃ φ : E.Sub → F.Sub, ∀ X, (φ X).1 = (X.1.shift s).pull e :=
    ⟨fun X => ⟨_, b ▸ Ind.pull_mono e (Ind.map_mono _ X.2.1), t ▸ Ind.pull_mono e (Ind.map_mono _ X.2.2)⟩, fun _ => rfl⟩
  refine ⟨φ, ⟨one_pos, ext ((v _).trans t), fun X Y => ext (by simp [v, Ind.pull_inf]), fun X => ext ?_, fun X Y => ?_⟩, v⟩
  · simp only [v, val_iSup, ← b, Ind.map_sup, Ind.map_iSup, pull_sup, pull_iSup]
  · simp [Space.Sub.excess, v, Ind.excess_pull e.surjective]

def exchange : Equiv.Perm Site := halves.permCongr (.sumComm ..)

theorem tens_comm (X : Ind Ω I) (Y : Ind Ω J) : ((X.tens Y).shift exchange.toEmbedding).pull (Equiv.prodComm J I) = Y.tens X := by
  simp only [Ind.tens_eq, Ind.map_cross, Ind.shift_shift]
  refine (Ind.pull_swap_cross ..).trans ?_
  congr 2 <;> ext <;> simp [exchange, leftHalf, rightHalf]

theorem tens_right_comm : ∃ (s : Site ↪ Site) (e : (I × K) × J ≃ (I × J) × K), ∀ (X : Ind Ω I) Y Z,
    (((X.tens Y).tens Z).shift s).pull e = (X.tens Z).tens Y := by
  let σ : Equiv.Perm ((Site ⊕ Site) ⊕ Site) := (Equiv.sumAssoc ..).symm.permCongr (.sumCongr (.refl _) (.sumComm ..))
  refine ⟨(((halves.sumCongr (.refl _)).trans halves).permCongr σ).toEmbedding,
    ⟨fun p => ((p.1.1, p.2), p.1.2), fun p => ((p.1.1, p.2), p.1.2), fun _ => rfl, fun _ => rfl⟩, fun X Y Z => ?_⟩
  have e (X : Ind Ω I) (Y : Ind Ω J) (Z : Ind Ω K) : ((X.cross Y).cross Z).pull (fun p => ((p.1.1, p.2), p.1.2)) = (X.cross Z).cross Y := by
    have := Ind.pull_cross Function.injective_id Prod.swap_injective X (Y.cross Z)
    rw [Ind.pull_id, Ind.pull_swap_cross] at this
    rw [Ind.cross_assoc, Ind.cross_assoc, ← this, Ind.pull_pull, Ind.pull_pull]; rfl
  simp only [Ind.tens_eq, Ind.map_cross, Ind.shift_shift]
  refine (e ..).trans (congrArg₂ _ (congrArg₂ _ ?_ ?_) ?_) <;> congr 1 <;> ext <;> simp [σ, leftHalf, rightHalf]

theorem exists_swap (E F : Space Ω) : ∃ Φ : (E.tens F).Sub → (F.tens E).Sub, Scaled 1 Φ ∧ (∀ X Y, Φ (tens X Y) = Y.tens X) ∧
    ∀ Z, (Φ Z).1 = (Z.1.shift exchange.toEmbedding).pull (Equiv.prodComm F.I E.I) := by
  obtain ⟨Φ, h, v⟩ := exists_move (E := E.tens F) (F := F.tens E) exchange.toEmbedding (.prodComm F.I E.I)
    (by simp only [Space.tens, Ind.map_sup, pull_sup, tens_comm, sup_comm]) (tens_comm ..)
  exact ⟨Φ, h, fun X Y => ext (by simp only [v, val_tens]; simp only [Space.tens, Ind.map_sup, pull_sup, tens_comm, sup_comm]), v⟩

structure Acts (a : ℝ) (φ : E.Sub → F.Sub) : Prop extends Scaled a φ where
  left (P : Space Ω) : ∃ Φ : (E.tens P).Sub → (F.tens P).Sub, Scaled a Φ ∧ ∀ X Y, Φ (tens X Y) = (φ X).tens Y

theorem Acts.refl (E : Space Ω) : Acts 1 fun X : E.Sub => X := ⟨.refl E, fun _ => ⟨_, .refl _, fun _ _ => rfl⟩⟩

structure IsTens (a b : ℝ) (φ : E.Sub → F.Sub) (ψ : E'.Sub → F'.Sub) (Φ : (E.tens E').Sub → (F.tens F').Sub) : Prop
    extends Scaled (a * b) Φ where
  tens (X Y) : Φ (.tens X Y) = (φ X).tens (ψ Y)

theorem Acts.tens {φ : E.Sub → F.Sub} {ψ : E'.Sub → F'.Sub} (h : Acts a φ) (k : Acts b ψ) : ∃ Φ, IsTens a b φ ψ Φ := by
  obtain ⟨_, h₁, e₁⟩ := h.left E'
  obtain ⟨_, h₂, e₂, -⟩ := exists_swap F E'
  obtain ⟨_, h₃, e₃⟩ := k.left F
  obtain ⟨_, h₄, e₄, -⟩ := exists_swap F' F
  exact ⟨_, (h₁.trans h₂ rfl).trans (h₃.trans h₄ rfl), by simp [e₁, e₂, e₃, e₄]⟩

def size (S : Space Ω) : ℝ := (⊤ : S.Sub).rank.toReal

theorem rank_top (s : S.IsSpectator) : (⊤ : S.Sub).rank = .ofReal (size S) := have := s.1; (ofReal_toReal (isSpace_of_finite _).rank_ne_top).symm

theorem scaled_times (s : S.IsSpectator) (E : Space Ω) : Scaled (size S) fun X : E.Sub => X.tens (⊤ : S.Sub) :=
  have := s.nontrivial
  ⟨ofReal_pos.1 (by simp [← rank_top s, pos_iff_ne_zero]), by simp, by simp [Space.Sub.tens_inf_tens], by simp [iSup_tens],
    fun X Y => by simpa [← rank_eq, rank_top s, mul_comm] using excess_tens X Y (⊤ : S.Sub) ⊥⟩

theorem acts_times (s : S.IsSpectator) (E : Space Ω) : Acts (size S) fun X : E.Sub => X.tens (⊤ : S.Sub) := by
  refine ⟨scaled_times s E, fun P => ?_⟩
  obtain ⟨σ, e, m⟩ := tens_right_comm (Ω := Ω) (I := E.I) (J := P.I) (K := S.I)
  obtain ⟨Φ, h, v⟩ := exists_move (E := (E.tens P).tens S) (F := (E.tens S).tens P) σ e
    (by simp only [Space.tens, Ind.sup_tens, Ind.map_sup, pull_sup, m]; ac_rfl) (m ..)
  refine ⟨_, (scaled_times s _).trans h, fun X Y => ext ?_⟩
  have := Ind.tens_mono (le_refl (E.tens S).bot) Y.2.2
  simp only [v, val_tens, val_top]; simp only [Space.tens, Ind.sup_tens, Ind.map_sup, pull_sup, m] at this ⊢; order

namespace IsTens
variable {φ : E.Sub → F.Sub} {ψ : E'.Sub → F'.Sub} {Φ} (h : IsTens a b φ ψ Φ)
include h

theorem total (u v t) : total (fun c => φ (u c)) (fun c => ψ (v c)) t = Φ (total u v t) := by simp only [Flags.total, h.iSup, h.tens]

theorem box {a' b'} (p : Scaled a' φ) (q : Scaled b' ψ) {L u v} : Box (fun c => Φ (L c)) (fun c => φ (u c)) (fun c => ψ (v c)) ↔ Box L u v := by
  simp only [Flags.Box, ← p.top, ← q.top, ← h.tens, ← h.sup, h.le_iff]

end IsTens

structure Carries (a : ℝ) (A B : Flags Ω) (φ : A.space.Sub → B.space.Sub) : Prop extends Acts a φ where
  deg : B.deg = fun t => φ (A.deg t)
  x : B.x = fun t => φ (A.x t)
  m : B.m = fun t => φ (A.m t)

variable {A A' B B' : Flags Ω}

theorem Carries.refl (A : Flags Ω) : Carries 1 A A fun X => X := ⟨.refl _, rfl, rfl, rfl⟩
theorem carries_times (s : S.IsSpectator) (A : Flags Ω) : Carries (size S) A (A.times S) (·.tens ⊤) := ⟨acts_times s _, rfl, rfl, rfl⟩
theorem Carries.unit {φ} (h : Carries a A B φ) : B.unit = a * A.unit := by simp [Flags.unit, h.deg, h.rank, h.pos.le]

theorem isTripod_times (t : A.IsTripod) (s : S.IsSpectator) : (A.times S).IsTripod := by
  have h := carries_times s A
  have := s.1
  refine ⟨fun _ _ l => h.le_iff.2 (t.mono l), by simp [← h.iSup, t.union], fun _ => (t.isSpace _).tens (isSpace_of_finite _),
    h.flag t.flag_x, h.flag t.flag_m, h.unit ▸ mul_pos h.pos t.unit_pos, fun w _ _ p q => ?_⟩
  rw [h.unit, mul_assoc, ofReal_mul h.pos.le, ← t.rank w p q, ← h.rank, h.inf, h.inf]

variable {φ : A.space.Sub → B.space.Sub} {ψ : A'.space.Sub → B'.space.Sub} {L : ℝ → (A.space.tens A'.space).Sub}
  {Φ : (A.space.tens A'.space).Sub → (B.space.tens B'.space).Sub}

theorem IsTens.isGraph (h : IsTens a b φ ψ Φ) (p : Carries a A B φ) (q : Carries b A' B' ψ) (g : IsGraph A A' L) :
    IsGraph B B' fun c => Φ (L c) where
  flag := h.flag g.flag
  homogeneous l t := by simpa only [p.deg, q.deg, p.x, q.x, h.total, ← h.inf, ← h.sup, h.le_iff] using g.homogeneous l t
  density t l := by rw [p.unit, q.unit, p.deg, q.deg, h.total, ← h.inf, h.rank, g.density t l, ← ofReal_mul h.pos.le]; congr 1; ring
  box := by rw [p.m, q.m, h.box p.toScaled q.toScaled]; exact g.box

theorem IsTens.isStraightGraph (h : IsTens a b φ ψ Φ) (p : Carries a A B φ) (q : Carries b A' B' ψ) (g : IsStraightGraph A A' L) :
    IsStraightGraph B B' fun c => Φ (L c) :=
  ⟨h.isGraph p q g.1, fun l t => by simpa only [p.deg, q.deg, p.m, q.m, h.total, ← h.inf, ← h.sup, h.le_iff] using g.straight l t⟩

end Isom

namespace Flags
open Isom
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {S : Space Ω} (A : Flags Ω) [A.IsLine]

theorem isLine_times (s : S.IsSpectator) : (A.times S).IsLine :=
  have c := carries_times s A
  let ⟨_, d⟩ := IsLine.diagonal (A := A); let ⟨_, h⟩ := c.tens c.toActs
  ⟨isTripod_times IsLine.tripod s, _, h.isStraightGraph c c d⟩

theorem hasGraph_times (s : S.IsSpectator) : HasGraph (A.times S) A :=
  have c := carries_times s A
  let ⟨_, d⟩ := IsLine.diagonal (A := A); let ⟨_, h⟩ := c.tens (.refl A.space)
  ⟨_, h.isGraph c (.refl A) d.1⟩

end GaussianFoundations.Lines.Flags

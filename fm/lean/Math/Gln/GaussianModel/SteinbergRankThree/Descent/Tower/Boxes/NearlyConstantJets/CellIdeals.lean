import Gln.GaussianModel.RankTwo.Multipliers.Balls.PointsWithModule.Proportions
import Gln.GaussianModel.SteinbergRankThree.Surface.FunctionField

noncomputable section
namespace SteinbergRankThree.Descent.Tower.Steady
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Divisor Filter Topology
open RankTwoForms (SubsystemClass subsystemClassMk Spot)
open RankTwoForms.SubsystemClass

variable {Ω Ω' L : Lin} [Tensor Ω] [Tensor Ω'] [Tensor L] {k F : SubField Ω'} (ψ : Spot k F L) {U : Set Site} {X W : SubsystemClass Ω'}

section Spots
variable {C C' N A R : Ω'.Sub Unit}

theorem share_le_of_relations (x : (subsystemClassMk C N A).Over k F) (y : (subsystemClassMk C' N A).Over k F) (r : k R) (l : R ≤ A) (h : C ≤ C' ⊔ R) :
    ψ.share (subsystemClassMk C N A) ≤ ψ.share (subsystemClassMk C' N A) := by
  obtain ⟨c, le, n⟩ := over_subsystemClassMk.1 y
  have z : (subsystemClassMk (R ⊓ N) N A).Over k F := over_subsystemClassMk.2 ⟨Class.inf _ r n.1, inf_le_right, n⟩
  have a := ψ.share_mono x (over_subsystemClassMk.2 ⟨Class.sup _ c (Class.inf _ r n.1), sup_le le inf_le_right, n⟩)
    (RankTwoForms.subsystemClassMk_le (sup_inf_assoc_of_le R le ▸ le_inf h (over_subsystemClassMk.1 x).2.1))
  have b := ψ.share_le z
  rw [share_subsys, excess_eq_zero₂.2 (inf_le_left.trans l), zero_div] at b
  linarith [ψ.share_submodular y z, ψ.share_nonneg (subsystemClassMk (C' ⊓ (R ⊓ N)) N A)]

variable (k U X) in
def Lies (C N A : Ω'.Sub Unit) : Prop := ∃ (V : Set Site) (Z M B R : _), subsystemClassMk Z M B = X ∧ V.Countable ∧
  (Disjoint U V ∧ On V Z ∧ On V M ∧ On V B ∧ On (U ∪ V) R) ∧ k R ∧ R ≤ B ⊔ A ∧ Z ⊓ N ≤ M ⊓ C ⊔ R

theorem Lies.one : Lies k U 1 N N A :=
  ⟨∅, ⊤, ⊤, ⊥, ⊥, rfl, by simp, ⟨by simp, Class.top _, Class.top _, Class.bot _, Class.bot _⟩, Class.bot _, bot_le, le_sup_left⟩

theorem Lies.sup (h : Lies k U X C N A) (x : X.Over k F) (c : On U C) (n : On U N) (o : On U R) (r : k R) : Lies k U X (C ⊔ R) (N ⊔ R) (A ⊔ R) := by
  obtain ⟨V, Z, M, B, Q, rfl, v, ⟨d, z, m, b, q⟩, kq, l, h⟩ := h
  refine ⟨V, Z, M, B, Q, rfl, v, ⟨d, z, m, b, q⟩, kq, by order, ?_⟩
  rw [inf_comm, Indep.sup_inf (by sites) (by sites), inf_comm N]
  exact sup_le (h.trans (by gcongr; simp)) (le_sup_of_le_left (le_inf (inf_le_right.trans (over_subsystemClassMk.1 x).2.1) (by order)))

theorem Lies.share_mul_le (h : Lies k U X C N A) (u : U.Countable) (c : On U C) (n : On U N) (a : On U A) (x : X.Over k F)
    (y : (subsystemClassMk C N A).Over k F) (w : W.Over k F) : ψ.share (X * W) ≤ ψ.share (subsystemClassMk C N A * W) := by
  rw [← ψ.share_mul_full (x.mul w) y.whole, ← ψ.share_mul_full (y.mul w) x.whole]
  have p := (x.mul (over_full.2 y.whole)).mul w
  have q := ((over_full.2 x.whole).mul y).mul w
  obtain ⟨V, Z, M, B, R, rfl, v, ⟨d, z, m, b, r⟩, kr, l, h⟩ := h
  obtain ⟨C', N', A', T, -, d', c', n', a', rfl⟩ := W.exists_off (u.union v)
  have e : subsystemClassMk Z M B * full (subsystemClassMk C N A).whole * subsystemClassMk C' N' A' = subsystemClassMk (Z ⊓ N ⊓ C') (M ⊓ N ⊓ N') (B ⊔ A ⊔ A') := by
    rw [whole_subsystemClassMk, full_sys, RankTwoForms.subsystemClassMk_mul z m b, RankTwoForms.subsystemClassMk_mul (S := U ∪ V)] <;> sites
  have e' : full (subsystemClassMk Z M B).whole * subsystemClassMk C N A * subsystemClassMk C' N' A' = subsystemClassMk (M ⊓ C ⊓ C') (M ⊓ N ⊓ N') (B ⊔ A ⊔ A') := by
    rw [whole_subsystemClassMk, full_sys, RankTwoForms.subsystemClassMk_mul m m b, RankTwoForms.subsystemClassMk_mul (S := U ∪ V)] <;> sites
  rw [e] at p; rw [e'] at q
  convert share_le_of_relations ψ p q kr (le_sup_of_le_left l) ?_ using 2
  · rw [← e]; ac_rfl
  · rw [← e']; ac_rfl
  grw [h, Indep.sup_inf (by sites) (by sites), inf_le_left (a := R)]

theorem Lies.share_pow_le (h : Lies k U X C N A) (u : U.Countable) (c : On U C) (n : On U N) (a : On U A) (x : X.Over k F)
    (y : (subsystemClassMk C N A).Over k F) (m : ℕ) : ψ.share (X ^ m) ≤ ψ.share (subsystemClassMk C N A ^ m) := by
  suffices ∀ W : SubsystemClass Ω', W.Over k F → ψ.share (X ^ m * W) ≤ ψ.share (subsystemClassMk C N A ^ m * W) by simpa using this _ (x.pow 0)
  induction m with
  | zero => simp
  | succ m ih =>
    intro W w
    rw [pow_succ, pow_succ', mul_assoc, mul_assoc]
    exact (ih _ (x.mul w)).trans (mul_left_comm X _ W ▸ h.share_mul_le ψ u c n a x y ((y.pow m).mul w))

end Spots

variable {G : HaarGroup} {α β γ α' β' γ' A B B' : Profile G}

def Room (α β γ B : Profile G) : Prop := ∃ χ ≤ B, InGraphs χ β α ∧ Margin χ γ B

theorem Room.mono (a : α' ≤ α) (b : β' ≤ β) (c : γ' ≤ γ) (d : B ≤ B') : Room α β γ B → Room α' β' γ' B'
  | ⟨χ, l, i, m⟩ => ⟨χ, l.trans d, i.mono le_rfl b a, margin_mono m le_rfl c d⟩

theorem Room.app (τ : Scaling G) : Room α β γ B → Room (τ.app α) (τ.app β) (τ.app γ) (τ.app B)
  | ⟨χ, h⟩ => ⟨τ.app χ, by simpa⟩

theorem thin_le (p : 0 < B 1) : ∀ᶠ α in thin G, α ≤ B :=
  eventually_thin.2 ⟨_, (B.continuous.tendsto 1).eventually_const_le (half_lt_self p), _, half_pos p,
    fun α _ s h => le_def.2 fun g => (eq_or_ne (α g) 0).elim (fun e => e ▸ B.nonneg g) fun e => (h g).trans (s e)⟩

theorem exists_thin {p : Profile G → Prop} (h : ∀ᶠ α in thin G, p α) : ∃ α, p α ∧ 0 < α 1 := by
  rw [← Level.thin_bot] at h
  obtain ⟨β, m, -, -, -, -, one, -⟩ := Level.exists_flat_mem _ h univ_mem one_pos
  obtain ⟨η, m, p : 0 < η⟩ := (m.and self_mem_nhdsWithin).exists
  exact ⟨_, m, by simp [one.self_of_nhdsSet 1 (by simp), p]⟩

theorem thin_room (i : α.Inside B) : ∀ᶠ β in thin G, Room α β β B := by
  obtain ⟨δ, p, i⟩ := i.exists_between
  filter_upwards [i.inGraphs, (inside_lower B p).margin_right] with β a b using ⟨_, B.lower_le_self δ, a, b⟩

theorem thin_thin_room (i : γ.Inside B) (p : 0 < B 1) : ∀ᶠ α in thin G, ∀ᶠ β in thin G, Room α β γ B := by
  obtain ⟨χ, ⟨l, m⟩, p⟩ := exists_thin ((thin_le p).and i.margin_left)
  filter_upwards [thin_le (B := χ.lower (χ 1 / 2)) (by simpa [p.le])] with α a
  exact ((inside_lower χ (half_pos p)).mono a le_rfl).inGraphs.mono fun β h => ⟨χ, l, h, m⟩

variable [Complete Ω] {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var} {T T' : Frame Ω G P}

theorem Room.exists_relations (r : Room α β γ B) (m : T ∈ v.frames) (m' : T' ∈ v.frames) (d : Disjoint T.sites T'.sites) (f : S.Fits T B)
    (f' : S.Fits T' B) (c : S.Fits T (A + γ)) : ∃ Δ, v.const Δ ∧ On (T.sites ∪ T'.sites) Δ ∧ Δ ≤ T.box T' v.pt β α ∧
      T.K v.pt A ⊓ T'.K v.pt B ≤ Δ ⊔ T.K v.pt (A + γ) ⊓ T'.space := by
  obtain ⟨χ, l, i, h⟩ := r
  have e : A + γ - A = γ := by ext; simp [γ.nonneg]
  exact ⟨T.D T' χ, v.const_D m m' d (f.mono l) (f'.mono l), T.on_D T' χ, T.D_le_box T' v.pt i,
    S.le_D_sup (f.mono l) (f'.mono l) d c v.pt (by rwa [e])⟩

variable (v k F) in
structure Frozen where
  (lift value : PartialFieldEmb v.field Ω')
  agree {X : Ω.Sub Unit} : v.const X → value X = lift X
  const {X : Ω.Sub Unit} : v.field X → k (value X)
  field {X : Ω.Sub Unit} : v.field X → F (lift X)

namespace Frozen
variable (z : Frozen k F v)

def cell (T : Frame Ω G P) (γ α : Profile G) : SubsystemClass Ω' := subsystemClassMk (z.value (T.K v.pt γ)) (z.value T.space) (z.lift (T.K v.pt α))

variable (m : T ∈ v.frames)
include m

theorem on_value (γ) : On T.sites (z.value (T.K v.pt γ)) := z.value.toPPoint.on (v.field_K m _) (T.on_K ..)
theorem on_lift (γ) : On T.sites (z.lift (T.K v.pt γ)) := z.lift.toPPoint.on (v.field_K m _) (T.on_K ..)
theorem on_space : On T.sites (z.value T.space) := z.value.toPPoint.on (v.const_le (v.const_space m)) T.on_space
theorem value_le (γ) : z.value (T.K v.pt γ) ≤ z.value T.space := z.value.mono (v.field_K m _) (v.const_le (v.const_space m)) (T.K_le ..)

theorem exc_value_space (f : S.Fits T α) : exc (z.value T.space) (z.lift (T.K v.pt α)) = T.unit * α.area := by
  rw [z.agree (v.const_space m), z.lift.exc_apply_apply (v.const_le (v.const_space m)) (v.field_K m _), S.exc_K f]

theorem over_cell (f : S.Fits T α) (n : α ≠ 0) (γ) : (z.cell T γ α).Over k F :=
  over_subsystemClassMk.2 ⟨z.const (v.field_K m _), z.value_le m _, z.const (v.const_le (v.const_space m)), z.field (v.field_K m _),
    z.exc_value_space m f ▸ mul_pos T.unit_pos (area_pos.2 n)⟩

theorem lies_mul (h : Lies k U X (z.value (T.K v.pt A)) (z.value T.space) (z.lift (T.K v.pt β))) (u : U.Countable) (s : T.sites ⊆ U)
    (r : Room α β γ B) (m' : T' ∈ v.frames) (f : S.Fits T B) (f' : S.Fits T' B) (c : S.Fits T (A + γ)) :
    Lies k U (X * z.cell T' B α) (z.value (T.K v.pt (A + γ))) (z.value T.space) (z.lift (T.K v.pt β)) := by
  obtain ⟨V, Z, M, E, R, rfl, cv, ⟨d, oz, om, oe, or⟩, kr, l, h⟩ := h
  have sp {T} (m : T ∈ v.frames) := v.const_le (v.const_space m)
  wlog off : Disjoint T'.sites (U ∪ V) generalizing T'
  · obtain ⟨g, off, -⟩ := Frame.exists_moves (u.union cv) fun _ : Unit => T'
    simpa only [cell, Frame.move_K, Frame.move_space, PartialFieldEmb.map_perm _ _ (v.field_K m' _), PartialFieldEmb.map_perm _ _ (sp m'), RankTwoForms.subsystemClassMk_perm]
      using this (v.move_mem m' _) (f'.move _) (off ())
  obtain ⟨Δ, kd, od, box, le⟩ := r.exists_relations m m' (by sites) f f' c
  have a := v.field_K m; have a' := v.field_K m'; have fd := v.const_le kd
  replace od : On _ (z.value Δ) := z.value.toPPoint.on fd od
  replace le := z.value.mono (Class.inf _ (a _) (a' _)) (Class.sup _ fd (Class.inf _ (a _) (sp m'))) le
  replace box := z.lift.mono fd (Class.sup _ (a _) (a' _)) (box.trans (sup_le_sup inf_le_left inf_le_right))
  rw [z.value.map_sup fd (Class.inf _ (a _) (sp m')), z.value.map_inf (a _) (a' _), z.value.map_inf (a _) (sp m')] at le
  rw [z.lift.map_sup (a _) (a' _), ← z.agree kd] at box
  have := z.on_value m' B; have := z.on_space m'; have := z.on_lift m' α; have := z.on_value m A; have := z.on_value m (A + γ)
  refine ⟨V ∪ T'.sites, _, _, _, R ⊔ z.value Δ, (RankTwoForms.subsystemClassMk_mul oz om oe (by sites) (by sites) (by sites)).symm, cv.union T'.countable,
    ⟨by sites, by sites, by sites, by sites, by sites⟩, Class.sup _ kr (z.const fd), by order, ?_⟩
  grw [inf_right_comm, h, Indep.sup_inf (by sites) (by sites), inf_assoc, le, inf_comm M, Indep.sup_inf (by sites) (by sites)]
  refine sup_le (sup_le ?_ (le_sup_of_le_left ?_)) ?_ <;> order

theorem lies (u : U.Countable) (s : T.sites ⊆ U) (r : Room α β γ B) (m' : T' ∈ v.frames) (f : S.Fits T B) (f' : S.Fits T' B) (c : S.Fits T γ) :
    Lies k U (z.cell T' B α) (z.value (T.K v.pt γ)) (z.value T.space) (z.lift (T.K v.pt β)) := by
  simpa using z.lies_mul m (A := 0) (X := 1) (by rw [T.K_zero]; exact .one) u s r m' f f' (by simpa)

theorem lies_pow (r : Room α β γ B) (m' : T' ∈ v.frames) (f : S.Fits T B) (f' : S.Fits T' B) {n : ℕ} (c : S.Fits T ((n : ℝ) • γ)) :
    Lies k T.sites (z.cell T' B α ^ n) (z.value (T.K v.pt ((n : ℝ) • γ))) (z.value T.space) (z.lift (T.K v.pt β)) := by
  induction n with
  | zero => rw [show ((0 : ℕ) : ℝ) • γ = 0 by ext; simp, T.K_zero]; exact .one
  | succ n ih =>
    rw [show ((n + 1 : ℕ) : ℝ) • γ = (n : ℝ) • γ + γ by ext; simp [add_nonneg, add_mul]] at c ⊢
    exact z.lies_mul m (ih (c.mono fun g => by simp [γ.nonneg])) T.countable le_rfl r m' f f' c

end Frozen
end SteinbergRankThree.Descent.Tower.Steady

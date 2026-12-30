import Gln.GaussianModel.FormsAsCovers.Period.Local.Completion
import Gln.GaussianModel.FormsAsCovers.SheafTests.DivisorAlgebra.Main

noncomputable section

namespace FormsAsCovers.Period.Local
open Grand Grand.Variety Finset FormsAsCovers.Tests FormsAsCovers.Tests.Filtration FormsAsCovers.Tests.Tower Sec
open RamanujanBound (Koszul.d Koszul.d_d)
open QuaternionForms (Rk)

variable {K P ι : Type} [GaussianFoundations.Laurent.OpField K] {d : ℕ} {T : Tests.Tower K d P} {Ω : Set P} {w U : P → ℝ} {s : T.Ring}

variable (T Ω w) in
structure Scalar where
  z : P → ℝ
  Z : T.Deg
  X : Subring.center T.Ring
  fibre : T.IsFibre Ω z Z X
  nonneg : 0 ≤ w
  convex : z - w ∈ T.space.Convex
  mem : X.1 ∈ T.sec (z - w)
  inv : ∃ s ∈ T.sec (w - z), s * X.1 = 1

namespace Scalar
variable (c : Scalar T Ω w)

theorem sec_inf (u : U ∈ T.space.Convex) (m : s ∈ T.sec (U + c.z)) (x : c.X.1 * s ∈ T.sec (U + c.z)) : s ∈ T.sec U := by
  obtain ⟨Q, u⟩ := u
  rw [mem_sec (T.add u c.fibre.near)] at m x
  refine (mem_sec u).2 fun D R r => null_add (m r) (x r) fun n => ?_
  dsimp only
  rw [Pi.mul_apply, map_mul_act, Rk.map_left ((T.X n).act (c.X.1 n)), Pi.add_apply, add_right_comm (Q n)]
  refine le_trans (Rk.anti_right ?_) (Rk.inf_le_add ..)
  exact fun ξ ⟨p, q⟩ => c.fibre.inf (T.polytope (T.add u r) n) p q

theorem mem_sub (u : U - c.z ∈ T.space.Convex) (m : s ∈ T.sec U) (k : s ∈ T.secOn Ω ((U - w) ·)) : s ∈ T.sec (U - w) := by
  obtain ⟨⟨t, n, e⟩, V, l, k⟩ := And.intro c.inv k
  replace e : c.X.1 * (t * s) = s := by rw [← mul_assoc, ← Subring.mem_center_iff.1 c.X.2 t, e, one_mul]
  have := c.fibre.cancel (s := t * s) (sub_add_cancel U c.z ▸ T.space.Convex.add_mem u ⟨_, c.fibre.near⟩)
    ⟨_, fun p => by have := l p; simp [c.fibre.zero p] at this ⊢; linarith, mul_mem_sec n k⟩ (Set.mem_of_eq_of_mem e m)
  simpa [e] using mul_mem_sec c.mem (c.sec_inf (s := t * s) u (by simpa) (by simpa [e]))

variable [Algebra ℚ K] {L : P → ℝ} {x : Fin (d + 1) → Subring.center T.Ring}

def pinned (ch : T.whole.IsChart L x) : Filtration (T.space.onSet Ω) d T.Ring where
  __ := c.fibre.filtration
  IsChart D y := c.fibre.filtration.IsChart D y ∧ (D = L ∘ Subtype.val → y = x)
  params {D} m := by
    obtain ne | rfl := ne_or_eq D (L ∘ Subtype.val)
    · exact (c.fibre.filtration.params m).imp fun _ => And.imp_left (⟨·, fun e => (ne e).elim⟩)
    obtain ⟨z, Z, X, h, -, -, -, -⟩ := c
    obtain ⟨l, mx, ex⟩ : L ∈ T.space.Convex ∧ (∀ i, (x i).1 ∈ T.sec L) ∧ ∀ Q ∈ T.space.Convex, ∀ c : _ → T.Ring, (∀ W, c W ∈ T.sec (Q + #W • L)) →
        Koszul.d x c = 0 → ∃ b : _ → T.Ring, (∀ W, b W ∈ T.sec (Q + #W • L)) ∧ Koszul.d x b = c := by
      obtain ⟨_, x, l, p, rfl⟩ := ch
      exact ⟨⟨_, l⟩, fun i => (mem_sec l).2 (.of_mem fun n => (p n).mem i), fun _ ⟨_, q⟩ _ => Tower.koszul p l q⟩
    refine ⟨x, ⟨⟨L, ch, rfl⟩, fun _ => rfl⟩, fun i => ⟨L, fun _ => le_rfl, mx i⟩, ?_⟩
    intro _ q₀ c e mc me (y : _ = X • e)
    obtain ⟨Q, q, deep, rfl⟩ := h.exists_lift q₀
    choose a ma f mf w using fun W => h.onto (U := Q + #W • L) (add_sub_right_comm Q .. ▸ add_mem deep (nsmul_mem l _)) (mc W)
    obtain rfl : a + X • f = c := funext w
    replace y : Koszul.d x a = X • (e - Koszul.d x f) := by rw [smul_sub, ← y, map_add, map_smul, add_sub_cancel_right]
    have mg W : (e - Koszul.d x f) W ∈ T.sec (Q + #W • L) := by
      have k {i} (m : i ∈ W) : L + (Q + #(W.erase i) • L) = Q + #W • L := by rw [← card_erase_add_one m]; module
      refine h.cancel (add_mem q (nsmul_mem l _)) (sub_mem (me W) (sum_mem fun i m => zsmul_mem ?_ _)) ?_
      · obtain ⟨V, l, p⟩ := mf (W.erase i)
        exact ⟨_, fun p => k m ▸ add_le_add le_rfl (l p), mul_mem_sec (mx i) p⟩
      · rw [← Pi.smul_apply X, ← y]; exact sum_mem fun i m => zsmul_mem (k m ▸ mul_mem_sec (mx i) (ma _)) _
    obtain ⟨g, mg, dg⟩ := ex Q q _ mg (funext fun W => h.unit.mul_left_cancel (by
      have := congrFun (congrArg (Koszul.d x) y) W
      rw [Koszul.d_d, map_smul] at this
      exact this.symm.trans (mul_zero _).symm))
    obtain ⟨b, mb, db⟩ := ex (z ⊔ 0 + Q) (add_mem ⟨_, T.sup h.near T.zero⟩ q) (a - X • g) (fun W => add_assoc _ Q _ ▸ (T.sec _).sub_mem
      (Tower.sec_mono (le_add_of_nonneg_left le_sup_right) (ma W)) (mul_mem_sec (Tower.sec_mono le_sup_left ((mem_sec h.near).2 (.of_mem h.mem))) (mg W)))
      (by rw [map_sub, map_smul, dg, y, sub_self])
    exact ⟨b, g + f, fun W => ⟨_, fun p => by simp [h.zero p], mb W⟩, fun W => (T.secOn ..).add_mem ⟨Q + #W • L, fun _ => le_rfl, mg W⟩ (mf W),
      show _ + X • _ = _ by rw [db, smul_add]; abel⟩

theorem equation (ch : T.whole.IsChart L x) : Equation (c.pinned ch) (w ∘ Subtype.val) :=
  ⟨⟨_, fun p => by simp [c.fibre.zero p], c.mem⟩, c.inv.imp fun _ => And.imp_left fun m => ⟨_, fun p => by simp [c.fibre.zero p], m⟩,
    _, c.convex, funext fun p => by simp [c.fibre.zero p]⟩

end Scalar

variable [Algebra ℚ K] [NeZero d] {w : ι → P → ℝ} (c : ∀ i, Scalar T Ω (w i)) (apart : Pairwise fun i j => ∀ p ∈ Ω, min (w i p) (w j p) = 0) (H : T.space.Convex)
  (dom : ∀ i, w i ∈ T.space.under H ∧ (c i).z ∈ T.space.under H)

include apart dom in
theorem exists_embeds : ∃ F : Filtration (T.space.onSet Ω) d (ι → PowerSeries T.Ring), ∀ (R : Type) [Ring R] [Algebra ℚ R] [RamanujanBound.BigLength R],
    ∃ ρ, ∀ i, Embeds Subtype.val (T.whole.sheaves H R) (F.sheaves (polarOn Ω H) R) (w i) ρ euler euler := by
  obtain ⟨x, ch, mx, ex⟩ := (T.whole.exists_params (g' := T.space.polar H) H.2).choose_spec.2.1
  have eq i := (c i).equation ch
  replace apart : Pairwise fun i j => (w i ∘ Subtype.val) ⊓ (w j ∘ Subtype.val) = (0 : Ω → ℝ) := fun i j n => funext fun p => apart n p p.2
  let f : T.Ring →+* ι → PowerSeries T.Ring := (Pi.constRingHom ι _).comp PowerSeries.C
  have mem {D t} (m : t ∈ T.whole.sec D) : f t ∈ (formal eq).sec (D ∘ Subtype.val) := fun i _ => C_mem (F := (c i).pinned ch) ⟨D, fun _ => le_rfl, m⟩
  obtain ⟨ψ, e⟩ := exists_map (F := T.whole) H rfl mem
  let φ : RamanujanBound.Axes.Hom (T.whole.axes H) ((formal eq).axes (polarOn Ω H)) := ⟨degOn Ω H, ψ, fun g _ m₀ => by
    obtain ⟨t, m, rfl⟩ := exists_of m₀
    exact e g t m ▸ of_mem .., rfl, fun j => by
    obtain ⟨_, ⟨y, k, rfl⟩, -, ey⟩ := ((formal eq).exists_params (g' := Space.polar (polarOn Ω H)) (polarOn Ω H).2).choose_spec.2.1
    refine ((congrArg ψ (ex j)).trans (e _ _ (mx j))).trans (.trans (congrArg _ (funext fun i => ?_)) (ey j).symm)
    obtain ⟨v, p, -, q⟩ := k i
    change _ = (y i j).1
    rw [q, p.2 rfl]; rfl⟩
  have o : IsRestriction φ Subtype.val ((formal eq).cox _) (T.whole.cox H) := ⟨fun _ => rfl, fun p => (e _ _ (T.whole.one p)).trans (congrArg _ f.map_one)⟩
  refine ⟨formal eq, fun R _ _ _ => ⟨inverse φ, fun i => ?_⟩⟩
  let g : T.space.under H := ⟨w i, (dom i).1⟩
  have p : 0 ≤ g.1 := (c i).nonneg
  have p' : 0 ≤ (degOn Ω H g).1 := fun _ => p _
  refine o.embeds (g := g) p ⟨o.sends p, IsFree.isRegular p fun _ _ _ _ _ z => ⟨0, zero_mem _, z.trans ((zero_smul ..).trans (smul_zero _).symm)⟩,
    (isFree_formal eq apart i).isRegular p', fun a => ?_⟩ _ _
  obtain ⟨b, k, -⟩ := sub_mem a.2 (dom i).2
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop b] with j l
  replace k : (j • (T.whole.axes H).h + a).1 - (c i).z ∈ T.space.Convex := by
    convert add_mem k (T.space.Convex.smul_mem (sub_nonneg.2 l) H.2) using 1; change j • H.1 + a.1 - _ = _; module
  generalize j • (T.whole.axes H).h + a = a at k
  have iff {t} (m : t ∈ (formal eq).sec (degOn Ω H a)) := (dvd_iff p' m).trans (divides_formal eq apart i m)
  refine ⟨fun _ m₀ => ?_, fun _ m₀ z => ?_⟩ <;> obtain ⟨t, m, rfl⟩ := exists_of m₀
  · obtain ⟨s, n, b, o, q⟩ := (c i).fibre.onto k (m i trivial 0)
    have u : f s - t ∈ (formal eq).sec (degOn Ω H a) := sub_mem (mem n) m
    refine ⟨_, of_mem a s, ((iff u).2 ?_).trans (dvd_of_eq (eq_sub_of_add_eq ((of_add u m).symm.trans (by rw [sub_add_cancel]; exact (e a s n).symm))))⟩
    convert neg_mem (Local.mul_mem (D := (degOn Ω H a).1 - w i ∘ Subtype.val) (V := (degOn Ω H a).1) (eq i).mem o) using 1
    rw [Pi.sub_apply, map_sub, ← q]; simp [f]; rfl
  · refine (dvd_iff p m).2 ⟨t, (c i).mem_sub k m ?_, 0, zero_mem _, by rw [smul_zero, add_zero]⟩
    exact Set.mem_of_eq_of_mem (PowerSeries.coeff_zero_C t).symm ((iff (mem m)).1 (e a t m ▸ z))

end FormsAsCovers.Period.Local

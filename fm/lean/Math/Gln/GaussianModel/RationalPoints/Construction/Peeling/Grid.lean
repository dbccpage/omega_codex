import Gln.GaussianModel.RationalPoints.Construction.Peeling.GridPoints

noncomputable section
namespace GaussianFoundations.Points.Construction.Peel
open Lin.Sub Filter Topology
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {ι : Type} [Finite ι] {c : Curve L Z} {α : Type} [Lattice α] [OrderBot α] [RankLattice α]
  [c.Spectral] {𝔣 : Fibres ι c α} {V : Vars c} {S : Set Site} {T X Y Y' : α} {F : Axis c} {x : Axis c → c.spectrum.N} {D : Axis c → Z → ℝ} {Q : L.Sub Unit}
  {a w η μ : ℝ}
open Rules

namespace Fibres
variable (𝔣)

class Gridded : Prop where
  exists_h0 {X Y : α} : (∀ᶠ p in 𝔣.l, c.Alg (𝔣.fib X p) ∧ c.Alg (𝔣.fib Y p) ∧ IsSubbundlePair (𝔣.fib X p) (𝔣.fib Y p)) → ∃ r, ∀ᶠ p in 𝔣.l, h0 (𝔣.fib X p) (𝔣.fib Y p) = r
  grid {V : Vars c} {D : Axis c → Z → ℝ} {F : Axis c} {X Y : α} {Q : L.Sub Unit} {w η : ℝ} (ℓ : ℝ) : V.Fits D →
    𝔣.All (fun A => V.SubsheafClass A ∧ F.Off (V.ev D A) ∧ Bdl (V.ev D A)) X → 𝔣.All (fun A => V.SubsheafClass A ∧ F.Off (V.ev D A) ∧ Bdl (V.ev D A)) Y → X ≤ Y →
    F.Off Q → Bdl Q → w ≤ F.width → 0 < η → ∀ᶠ g in Grid.thin c, ∀ᶠ p in 𝔣.l,
      let A := V.ev D (𝔣.fib X p); let B := A ⊔ V.ev D (𝔣.fib Y p) ⊓ Q.pow ι
      (∀ k, exc (F.Γ B) ((g.J k F).pow ι ⊔ (V.tr g.y (Grid.list k D) (𝔣.fib X p) ⊔ V.tr g.y (Grid.list k D) (𝔣.fib Y p) ⊓ (g.val k Q).pow ι)) ≤ η * g.ε) ∧
      ∀ m : ℕ, m * g.ε ≤ ℓ → F.width * rk (F.Γ B ⊓ (F.T w).pow ι ⊓ (Finset.range m).inf fun k => (g.J k F).pow ι ⊔ V.tr g.y (Grid.list k D) (𝔣.fib X p)) ≤
        h0 ⊥ A w + h0 A B (w - m * g.ε) + η

@[irreducible] def common {β : Type} [Nonempty β] (f : 𝔣.Pt → β) : β := Classical.epsilon fun r => ∀ᶠ p in 𝔣.l, f p = r

theorem eq_common {β : Type} [Nonempty β] {f : 𝔣.Pt → β} {r} (h : ∀ᶠ p in 𝔣.l, f p = r) : ∀ᶠ p in 𝔣.l, f p = 𝔣.common f := by
  unfold common; exact Classical.epsilon_spec (p := fun r => ∀ᶠ p in 𝔣.l, f p = r) ⟨r, h⟩

theorem common_eq {β : Type} [Nonempty β] {f : 𝔣.Pt → β} {r} (h : ∀ᶠ p in 𝔣.l, f p = r) : 𝔣.common f = r :=
  𝔣.general (by filter_upwards [h, 𝔣.eq_common h] with _ a b using b ▸ a)

variable (V x D Q)

protected abbrev Fin : α → Prop := 𝔣.All fun A => V.Fin x A ∧ A ≤ V.amb.pow ι

protected def deg (Y : α) : ℝ := 𝔣.common fun p => V.deg x (𝔣.fib Y p)
protected def h0 (Y Y' : α) : ℝ → ℝ := 𝔣.common fun p => V.h0 x (𝔣.fib Y p) (𝔣.fib Y' p)
protected def h1 (Y Y' : α) (a : ℝ) : ℝ := 𝔣.h0 V x Y Y' a - (𝔣.deg V x Y' - 𝔣.deg V x Y + a * (rk Y' - rk Y))

def moving (Y Y' : α) : α := 𝔣.ev V D Y ⊔ 𝔣.ev V D Y' ⊓ 𝔣.const (Q.pow ι)

def value (Y Y' : α) (g : Grid c) (k : ℕ) : α := 𝔣.tr V g.y (Grid.list k D) Y ⊔ 𝔣.tr V g.y (Grid.list k D) Y' ⊓ 𝔣.const ((g.val k Q).pow ι)

variable {𝔣 V x D Q} [c.spectrum.Growth]

@[simp] theorem moving_self : 𝔣.moving V D Q Y Y = 𝔣.ev V D Y := sup_inf_self
@[simp] theorem value_self {g k} : 𝔣.value V D Q Y Y g k = 𝔣.tr V g.y (Grid.list k D) Y := sup_inf_self
theorem fin_bot : 𝔣.Fin V x ⊥ := all_bot ⟨Class.bot _, bot_le⟩
theorem finite_const_ambient_pow : 𝔣.Fin V x (𝔣.const (V.amb.pow ι)) := all_const ⟨Class.pow _ Vars.finite_ambient, le_rfl⟩
theorem sh_of_fin (h : 𝔣.Fin V x Y) : 𝔣.IsAmbientSubsheaf V Y := h.mono fun _ => And.imp_left Vars.sh_of_fin
@[simp] theorem deg_bot : 𝔣.deg V x ⊥ = 0 := 𝔣.common_eq (𝔣.is_bot.1.mono fun _ e => by simp [e])

theorem fin_inf (h : 𝔣.Fin V x X) (k : 𝔣.Fin V x Y) : 𝔣.Fin V x (X ⊓ Y) :=
  ((𝔣.is X).inf (𝔣.is Y)).all (by filter_upwards [h, k] with _ using (V.single ι x).inf)

theorem ev_inf (h : 𝔣.IsAmbientSubsheaf V X) (k : 𝔣.IsAmbientSubsheaf V Y) : 𝔣.ev V D (X ⊓ Y) = 𝔣.ev V D X ⊓ 𝔣.ev V D Y :=
  (((𝔣.is X).inf (𝔣.is Y)).ev ((h.and k).mono fun _ h => Class.inf _ h.1.1 h.2.1) D).eq ((is_ev h D).inf (is_ev k D))
    ((h.and k).mono fun _ h => (V.ev D).map_inf (V.moving_of_subsheaf h.1.1) (V.moving_of_subsheaf h.2.1))

theorem moving_ev (d : V.Lifts x D) (h : 𝔣.Fin V x Y) : 𝔣.Mov d.fits.wide (𝔣.ev V D Y) := (is_ev (sh_of_fin h) D).all <| h.mono fun _ h =>
  have s := V.sh_of_fin h.1; have m := V.moving_of_subsheaf V.subsheaf_ambient
  ⟨d.fits.moving_eval (V.moving_of_subsheaf s), (d.fin_iff s h.2).1 h.1, by grw [(V.ev D).mono (V.moving_of_subsheaf s) (Class.pow _ m) h.2, (V.ev D).map_pow m, d.fits.eval_ambient_le_wide]⟩

theorem on_ev (f : V.Fits D) (h : 𝔣.IsAmbientSubsheaf V Y) (l : V.sites ⊆ S) (o : 𝔣.LiesOnSites₂ S Y) : 𝔣.LiesOnSites₂ S (𝔣.ev V D Y) :=
  (is_ev h D).all ((h.and o).mono fun _ h => f.on_ev (V.moving_of_subsheaf h.1.1) l h.2)

theorem sec_inf (h : 𝔣.Mov V X) (k : 𝔣.Mov V Y) (o : 𝔣.LiesOnSites₂ F.sitesᶜ X) (o' : 𝔣.LiesOnSites₂ F.sitesᶜ Y) : 𝔣.sec F w (X ⊓ Y) = 𝔣.sec F w X ⊓ 𝔣.sec F w Y :=
  (((𝔣.is X).inf (𝔣.is Y)).sec (by filter_upwards [h, k, o, o'] with _ h k o o' using
    ⟨Class.inf F.Off ⟨V.alg_of_moving h.1, o⟩ ⟨V.alg_of_moving k.1, o'⟩, Class.inf _ h.2.1 k.2.1⟩) w).eq ((is_sec h o w).inf (is_sec k o' w))
      (.of_forall fun _ => by rw [F.Γ_inf, inf_inf_distrib_right])

theorem sec_mono (h : 𝔣.Mov V X) (k : 𝔣.Mov V Y) (o : 𝔣.LiesOnSites₂ F.sitesᶜ X) (o' : 𝔣.LiesOnSites₂ F.sitesᶜ Y) (l : X ≤ Y) : 𝔣.sec F w X ≤ 𝔣.sec F w Y := by
  rw [← inf_eq_left, ← sec_inf h k o o', inf_eq_left.2 l]

variable [𝔣.Gridded]

section
variable (h : 𝔣.Fin V x Y) (k : 𝔣.Fin V x Y') (l : Y ≤ Y')
include h k l

theorem eventually_subquotient_fibre : ∀ᶠ p in 𝔣.l, V.IsFiniteDegreeSubquotient x (𝔣.fib Y p) (𝔣.fib Y' p) := by filter_upwards [h, k, fib_le l] with _ h k l using ⟨h.1, k.1, l, k.2⟩

theorem h0_general : ∀ᶠ p in 𝔣.l, V.h0 x (𝔣.fib Y p) (𝔣.fib Y' p) = 𝔣.h0 V x Y Y' := by
  have a := (is_ev (sh_of_fin h) (V.lift x)).1; have b := (is_ev (sh_of_fin k) (V.lift x)).1
  obtain ⟨r, e⟩ := Gridded.exists_h0 (𝔣 := 𝔣) (X := 𝔣.ev V (V.lift x) Y) (Y := 𝔣.ev V (V.lift x) Y') <| by
    filter_upwards [a, b, moving_ev (V.lifts x) h, moving_ev (V.lifts x) k, eventually_subquotient_fibre h k l] with _ a b h k q
    exact ⟨Vars.alg_of_moving h.1, Vars.alg_of_moving k.1, a ▸ b ▸ (V.lifts x).isFiniteDegreeSubquotient_eval q⟩
  exact 𝔣.eq_common (r := fun a => r (a + V.ν (V.lift x))) (by filter_upwards [a, b, e] with _ a b e; rw [← e, a, b]; rfl)

omit k l in
theorem deg_general : ∀ᶠ p in 𝔣.l, V.deg x (𝔣.fib Y p) = 𝔣.deg V x Y := 𝔣.eq_common (r := limUnder atTop fun a => 𝔣.h0 V x ⊥ Y a - a * rk Y) <| by
  filter_upwards [h0_general fin_bot h bot_le, eventually_subquotient_fibre fin_bot h bot_le, 𝔣.is_bot.1, 𝔣.fib_rk Y] with p e q z r
  refine (Tendsto.limUnder_eq ?_).symm
  convert ((tendsto_h1 ((V.lifts x).isFiniteDegreeSubquotient_eval q)).comp (tendsto_atTop_add_const_right _ (V.ν (V.lift x)) tendsto_id)).const_add (V.deg x (𝔣.fib Y p)) using 2 with a
  · have := V.h0_sub_h1 (x := x) (V.sh_of_fin q.left) (V.sh_of_fin q.right) a
    rw [e] at this; simp [z, r, rk_bot, Vars.h1] at this ⊢; linarith
  · simp

theorem h1_general : ∀ᶠ p in 𝔣.l, V.h1 x (𝔣.fib Y p) (𝔣.fib Y' p) = 𝔣.h1 V x Y Y' := by
  filter_upwards [h0_general h k l, deg_general h, deg_general k, 𝔣.fib_rk Y, 𝔣.fib_rk Y', sh_of_fin h, sh_of_fin k] with _ e a b r r' h k
  ext t; rw [Fibres.h1, ← e, ← a, ← b, ← r, ← r', ← V.h0_sub_h1 h.1 k.1, sub_sub_cancel]

theorem exists_bundle : ∃ (A B : L.Sub ι) (ν : ℝ), IsSubbundlePair A B ∧ (𝔣.h0 V x Y Y' = fun a => h0 A B (a + ν)) ∧ 𝔣.h1 V x Y Y' = fun a => h1 A B (a + ν) :=
  𝔣.general <| by filter_upwards [eventually_subquotient_fibre h k l, h0_general h k l, h1_general h k l] with _ q a b using ⟨_, _, _, (V.lifts x).isFiniteDegreeSubquotient_eval q, a.symm, b.symm⟩

protected theorem h0_nonneg (a) : 0 ≤ 𝔣.h0 V x Y Y' a := let ⟨_, _, _, q, e, _⟩ := exists_bundle h k l; e ▸ h0_nonneg q _
protected theorem h1_nonneg (a) : 0 ≤ 𝔣.h1 V x Y Y' a := let ⟨_, _, _, q, _, e⟩ := exists_bundle h k l; e ▸ h1_nonneg q _
protected theorem h1_anti : Antitone (𝔣.h1 V x Y Y') := let ⟨_, _, _, q, _, e⟩ := exists_bundle h k l; e ▸ fun _ _ l => h1_anti q (add_le_add_left l _)

protected theorem tendsto_h0 : Tendsto (𝔣.h0 V x Y Y') atBot (𝓝 0) :=
  let ⟨_, _, _, q, e, _⟩ := exists_bundle h k l; e ▸ (tendsto_h0 q).comp (tendsto_atBot_add_const_right _ _ tendsto_id)

protected theorem tendsto_h1 : Tendsto (𝔣.h1 V x Y Y') atTop (𝓝 0) :=
  let ⟨_, _, _, q, _, e⟩ := exists_bundle h k l; e ▸ (tendsto_h1 q).comp (tendsto_atTop_add_const_right _ _ tendsto_id)

protected theorem h1_quot_le (a) : 𝔣.h1 V x Y Y' a ≤ 𝔣.h1 V x ⊥ Y' a := 𝔣.general <| by
  filter_upwards [h1_general h k l, h1_general fin_bot k bot_le, eventually_subquotient_fibre fin_bot h bot_le, eventually_subquotient_fibre h k l] with _ a b q r
  exact a ▸ b ▸ h1_quot_le ((V.lifts x).isFiniteDegreeSubquotient_eval q) ((V.lifts x).isFiniteDegreeSubquotient_eval r) _

end

theorem h1_bot (a) : 𝔣.h1 V x ⊥ Y a = 𝔣.h0 V x ⊥ Y a - a * rk Y - 𝔣.deg V x Y := by simp [Fibres.h1, rk_bot]; ring

variable (𝔣 V x S) in
@[simps] def along : Along α where
  C Y := 𝔣.Fin V x Y ∧ 𝔣.LiesOnSites₂ S Y
  d := 𝔣.deg V x
  h0 Y Y' a := 𝔣.h0 V x Y Y' a
  inf h k := ⟨fin_inf h.1 k.1, on_inf h.2 k.2⟩
  small h k l := (Fibres.tendsto_h0 h.1 k.1 l).comp (tendsto_intCast_atBot_iff.2 tendsto_id)
  anti h _ _ l := by simpa only [h1_bot, sub_le_sub_iff_right, Int.cast_natCast] using Fibres.h1_anti fin_bot h.1 bot_le (Nat.cast_le.2 l)
  large {Y} h := by simpa [h1_bot] using ((Fibres.tendsto_h1 fin_bot h.1 bot_le).comp tendsto_natCast_atTop_atTop).add_const (𝔣.deg V x Y)

theorem rk_sec (d : V.Lifts x D) (h : 𝔣.Fin V x Y) (n : d.fits.wide.New F w) (o : 𝔣.LiesOnSites₂ F.sitesᶜ Y) :
    F.width * rk (𝔣.sec F w (𝔣.ev V D Y)) = 𝔣.h0 V x ⊥ Y (w - V.ν D) := 𝔣.general <| by
  replace o := on_ev d.fits (sh_of_fin h) n.disjoint.subset_compl_right o
  filter_upwards [(is_sec (moving_ev d h) o w).rk, o, moving_ev d h, (is_ev (sh_of_fin h) D).1, h0_general fin_bot h bot_le, 𝔣.is_bot.1, sh_of_fin h] with _ r o m e a z h
  rw [r, F.rk_Γ_T ⟨Vars.alg_of_moving m.1, o⟩ n.lt.le, e, ← a, z, d.h0_bot_eq h.1 h.2, sub_add_cancel]

end Fibres

variable [c.spectrum.Growth]
open Peel.Fibres

theorem frequently_ε (c : Curve L Z) [c.Spectral] [c.spectrum.Growth] (p : 0 < μ) : ∃ᶠ g in Grid.thin c, ∃ m : ℕ, 0 < m ∧ g.ε = μ / m := fun h => by
  obtain ⟨_, ⟨A, a, i⟩, _, ⟨B, b, j⟩, k⟩ := mem_inf_iff_superset.1 (Grid.eventually_good.and h)
  obtain ⟨y, m⟩ := Filter.nonempty_of_mem a
  obtain ⟨ψ, e⟩ := exists_smul_diagonal (c := c) (P := (· ∈ B)) b
  replace e := e.mono fun t n => k (a := ⟨y, t • ψ⟩) ⟨i m, j n⟩
  have z : 0 < mass ψ := let ⟨t, z, h⟩ := exists_pos e; pos_of_mul_pos_right (h.1.pos.trans_eq mass_smul) z.le
  obtain ⟨n, h, l⟩ := (((tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (div_pos z p))).eventually e).and (eventually_gt_atTop 0)).exists
  exact h.2 ⟨n, l, by simp [Grid.ε, mass_smul]; field⟩

theorem eventually_val (a : c.Alg Q) (o : On S Q) : ∀ᶠ g in Grid.thin c, ∀ k, c.C (g.val k Q) ∧ On S (g.val k Q) ∧ rk (g.val k Q) = rk Q :=
  Grid.tendsto_y.eventually (p := fun y => ∀ k, c.C (y (c.tr (Grid.offset Z k) Q)) ∧ On S (y (c.tr (Grid.offset Z k) Q)) ∧ rk (y (c.tr (Grid.offset Z k) Q)) = rk Q) <|
    eventually_countable_forall.2 fun k => by
      have t := c.alg_tr (Grid.offset Z k) a
      filter_upwards [c.eventually_dom t] with y d using ⟨y.const _, y.on (c.on_tr _ o), by rw [y.emb.rk_eq d, PartialRankEmbedding.rk_eq _ a]⟩

variable (𝔣 V x D S Q Y Y') in
structure Moving : Prop where
  lifts : V.Lifts x D
  countable : S.Countable
  sites : V.sites ⊆ S
  left : 𝔣.Fin V x Y
  right : 𝔣.Fin V x Y'
  le : Y ≤ Y'
  on_left : 𝔣.LiesOnSites₂ S Y
  on_right : 𝔣.LiesOnSites₂ S Y'
  rat : V.Rat Q
  bdl : Bdl Q
  on : On S Q

theorem Moving.plain (d : V.Lifts x D) (n : S.Countable) (l : V.sites ⊆ S) (h : 𝔣.Fin V x Y) (k : 𝔣.Fin V x Y') (le : Y ≤ Y') (o : 𝔣.LiesOnSites₂ S Y) (o' : 𝔣.LiesOnSites₂ S Y') :
    Moving 𝔣 V S Y Y' x D ⊤ := ⟨d, n, l, h, k, le, o, o', Class.top _, Class.top _, Class.top _⟩

@[simp] theorem Fibres.inf_top : X ⊓ 𝔣.const ⊤ = X := inf_eq_left.2 (le_const.2 (.of_forall fun _ => le_top))

namespace Moving
variable (M : Moving 𝔣 V S Y Y' x D Q)
include M

theorem lower : Moving 𝔣 V S Y Y x D Q := { M with right := M.left, le := le_rfl, on_right := M.on_left }
theorem upper : Moving 𝔣 V S Y' Y' x D Q := { M with left := M.right, le := le_rfl, on_left := M.on_right }
theorem ev_le : 𝔣.ev V D Y ≤ 𝔣.ev V D Y' := by rw [← inf_eq_left, ← ev_inf (sh_of_fin M.left) (sh_of_fin M.right), inf_eq_left.2 M.le]
theorem tr_le {y E} : 𝔣.tr V y E Y ≤ 𝔣.tr V y E Y' := by rw [← inf_eq_left, ← tr_inf (sh_of_fin M.left) (sh_of_fin M.right), inf_eq_left.2 M.le]

theorem is : 𝔣.HasGeneralFibres (𝔣.moving V D Q Y Y') fun p => V.ev D (𝔣.fib Y p) ⊔ V.ev D (𝔣.fib Y' p) ⊓ Q.pow ι :=
  (is_ev (sh_of_fin M.left) D).sup ((is_ev (sh_of_fin M.right) D).inf (𝔣.is_const _))

theorem moving_grid : 𝔣.Mov M.lifts.fits.wide (𝔣.moving V D Q Y Y') := ((𝔣.is _).sup ((𝔣.is _).inf (𝔣.is_const _))).all <| by
  filter_upwards [moving_ev M.lifts M.left, moving_ev M.lifts M.right] with _ ⟨_, _, _⟩ ⟨_, _, _⟩
  have := M.lifts.fits.wide.moving_of_rational M.rat; have := M.bdl
  exact ⟨by in_class, by in_class, by order⟩

variable (d : Disjoint S F.sites)
include d

theorem off : 𝔣.LiesOnSites₂ F.sitesᶜ (𝔣.moving V D Q Y Y') := on_mono (on_sup (on_ev M.lifts.fits (sh_of_fin M.left) M.sites M.on_left)
  (on_inf (on_ev M.lifts.fits (sh_of_fin M.right) M.sites M.on_right) (all_const (Class.pow _ M.on)))) d.subset_compl_right

theorem off_ev : 𝔣.LiesOnSites₂ F.sitesᶜ (𝔣.ev V D Y) := by simpa only [moving_self] using M.lower.off d
theorem sec_le : 𝔣.sec F w (𝔣.ev V D Y) ≤ 𝔣.sec F w (𝔣.moving V D Q Y Y') := sec_mono (moving_ev M.lifts M.left) M.moving_grid (M.off_ev d) (M.off d) le_sup_left

theorem is_sec (w) : 𝔣.HasGeneralFibres (𝔣.sec F w (𝔣.moving V D Q Y Y')) fun p => F.Γ (V.ev D (𝔣.fib Y p) ⊔ V.ev D (𝔣.fib Y' p) ⊓ Q.pow ι) ⊓ (F.T w).pow ι :=
  (Fibres.is_sec M.moving_grid (M.off d) w).congr (M.is.1.mono fun _ e => by rw [e])

theorem ready : 𝔣.All (fun A => V.SubsheafClass A ∧ F.Off (V.ev D A) ∧ Bdl (V.ev D A)) Y := by
  have I := is_ev (sh_of_fin M.left) D
  filter_upwards [sh_of_fin M.left, I.of_all (moving_ev M.lifts M.left), I.of_all (M.off_ev d)] with _ h m o using ⟨h.1, ⟨Vars.alg_of_moving m.1, o⟩, m.2.1⟩

variable [𝔣.Gridded] (n : M.lifts.fits.wide.New F w) (pos : 0 < η)
include n pos

theorem eventually_excess_atPoint_le : ∀ᶠ g in Grid.thin c, ∀ k, exc (𝔣.sec F w (𝔣.moving V D Q Y Y')) (𝔣.atPoint M.lifts.fits.wide F w g k (𝔣.value V D Q Y Y' g k)) ≤ η * g.ε := by
  have l := d.subset_compl_right
  filter_upwards [Gridded.grid 0 M.lifts.fits (M.ready d) (M.upper.ready d) M.le ⟨M.rat.1, On.mono M.on l⟩ M.bdl n.lt.le pos, Grid.eventually_good,
    eventually_val M.rat.1 M.on] with g h good v k
  refine 𝔣.general ?_
  filter_upwards [h, (M.is_sec d w).exc ((((is_tr (sh_of_fin M.left) g.y (Grid.list k D)).sup ((is_tr (sh_of_fin M.right) g.y (Grid.list k D)).inf
    (𝔣.is_const ((g.val k Q).pow ι)))).inf (𝔣.is_const ((F.T w).pow ι))).sup (𝔣.is_const (M.lifts.fits.wide.amb.pow ι ⊓ (g.J k F ⊓ F.T w).pow ι))),
    sh_of_fin M.left, sh_of_fin M.right, M.on_left, M.on_right, (M.is_sec d w).of_all (sh_sec n M.moving_grid (M.off d))] with p h e a b o o' le
  have O := On.mono (Class.sup _ ((M.lifts.fits.list k).on_tr good.general (V.moving_of_subsheaf a.1) M.sites o)
    (Class.inf _ ((M.lifts.fits.list k).on_tr good.general (V.moving_of_subsheaf b.1) M.sites o') (Class.pow _ (v k).2.1))) l
  refine e.trans_le (le_trans ?_ (((excess_inf_right_le _ _ (M.lifts.fits.wide.amb.pow ι)).trans (excess_inf_right_le _ _ ((F.T w).pow ι))).trans (h.1 k)))
  rw [Vars.sup_inf_pow_eq (On.indep_compl (by unfold Grid.J; in_class) O).symm (On.indep_compl (by in_class) O).symm]
  refine excess_mono₃ (le_inf le_rfl (le.2.trans (by rw [n.newVars_ambient]; gcongr; simp))) ?_
  have U {A : L.Sub ι} (h : V.SubsheafClass A ∧ A ≤ V.amb.pow ι) : V.tr g.y (Grid.list k D) A ≤ M.lifts.fits.wide.amb.pow ι := by
    have m := V.moving_of_subsheaf V.subsheaf_ambient
    grw [(V.tr _ _).mono (V.moving_of_subsheaf h.1) (Class.pow _ m) h.2, (V.tr _ _).map_pow m, (M.lifts.fits.list k).translate_ambient_le_wide good.general, ← M.lifts.fits.wide_shift]; rfl
  rw [sup_comm, sup_inf_assoc_of_le _ (inf_le_left.trans (sup_le (U a) (inf_le_left.trans (U b)))), inf_comm (M.lifts.fits.wide.amb.pow ι)]

theorem rk_le {N} (e : ∀ᶠ p in 𝔣.l, h0 (V.ev D (𝔣.fib Y p)) (V.ev D (𝔣.fib Y p) ⊔ V.ev D (𝔣.fib Y' p) ⊓ Q.pow ι) = N) (ℓ : ℝ) :
    ∀ᶠ g in Grid.thin c, ∀ m : ℕ, m * g.ε ≤ ℓ → ∀ T ≤ 𝔣.sec F w (𝔣.moving V D Q Y Y'),
      (∀ k < m, T ≤ 𝔣.atPoint M.lifts.fits.wide F w g k (𝔣.tr V g.y (Grid.list k D) Y)) → rk T ≤ rk (𝔣.sec F w (𝔣.ev V D Y)) + F.width⁻¹ * N (w - m * g.ε) + η := by
  have z := F.width_pos
  filter_upwards [Gridded.grid ℓ M.lifts.fits (M.ready d) (M.upper.ready d) M.le ⟨M.rat.1, On.compl M.on d.symm⟩ M.bdl n.lt.le (mul_pos z pos)] with g h m l T a b
  refine 𝔣.general ?_
  filter_upwards [h, e, 𝔣.fib_rk T, (M.lower.is_sec d w).rk, M.ready d, (𝔣.is T).of_le (M.is_sec d w) a, (Finset.range m).eventually_all.2 fun k l =>
    (𝔣.is T).of_le (((is_tr (sh_of_fin M.left) ..).inf (𝔣.is_const _)).sup (𝔣.is_const _)) (b k (Finset.mem_range.1 l))] with p h e r r' o a b
  have := (mul_le_mul_of_nonneg_left (rk_mono (le_inf a (Finset.le_inf fun k m => (b k m).trans (by rw [pow_inf]; order)))) z.le).trans (h.2 m l)
  rw [moving_self, sup_inf_self] at r'
  rw [r, e, ← F.rk_Γ_T o.2.1 n.lt.le, ← r'] at this
  exact le_of_mul_le_mul_left (this.trans_eq (by field)) z

end Moving

theorem Direction.Base.grids [𝔣.Gridded] [CompleteSpace α] {s} (R : Direction 𝔣 s) (B : Base 𝔣 s V S []) (l : V.Lifts x D) {a : ℕ} (d : Disjoint S F.sites)
    (n : l.fits.wide.New F (a + V.ν D)) : Grids (𝔣.along V S x) (R.within V S) a (R.D n.vars) (fun Y => 𝔣.sec F (a + V.ν D) (𝔣.ev V D Y)) F.width⁻¹ := by
  have M {Y Y'} (h : (𝔣.along V S x).C Y) (k : (𝔣.along V S x).C Y') le := Moving.plain l B.countable B.sites h.1 k.1 le h.2 k.2
  refine ⟨inv_pos.2 F.width_pos, fun h k => ?_, fun h => ?_, fun N t δ C p => ?_⟩
  · rw [ev_inf (sh_of_fin h.1) (sh_of_fin k.1), sec_inf (moving_ev l h.1) (moving_ev l k.1) ((M h h le_rfl).off_ev d) ((M k k le_rfl).off_ev d)]
  · simp [eq_inv_mul_iff_mul_eq₀ F.width_pos.ne', rk_sec l h.1 n (on_mono h.2 d.subset_compl_right)]
  have H {Y Y'} (h : (𝔣.along V S x).C Y) (k : (𝔣.along V S x).C Y') (le : Y ≤ Y') : ∀ᶠ g in Grid.thin c, ∀ m : ℕ, (m : ℝ) * g.ε ≤ N →
      ∀ T ≤ 𝔣.sec F (a + V.ν D) (𝔣.moving V D ⊤ Y Y'), (∀ k < m, T ≤ 𝔣.atPoint l.fits.wide F (a + V.ν D) g k (𝔣.tr V g.y (Grid.list k D) Y)) →
        rk T ≤ rk (𝔣.sec F (a + V.ν D) (𝔣.ev V D Y)) + F.width⁻¹ * 𝔣.h0 V x Y Y' (a + V.ν D - m * g.ε - V.ν D) + δ :=
    (M h k le).rk_le d n p (N := fun w => 𝔣.h0 V x Y Y' (w - V.ν D)) (by
      filter_upwards [eventually_subquotient_fibre h.1 k.1 le, h0_general h.1 k.1 le] with _ q e; simp [← e, l.h0_eq q, (l.isFiniteDegreeSubquotient_eval q).le]) N
  have E (Y) (y : Y ∈ t) : ∀ᶠ g in Grid.thin c, ∀ k, exc (𝔣.sec F (a + V.ν D) (𝔣.moving V D ⊤ Y Y))
    (𝔣.atPoint l.fits.wide F (a + V.ν D) g k (𝔣.value V D ⊤ Y Y g k)) ≤ δ * g.ε := (M (C Y y) (C Y y) le_rfl).eventually_excess_atPoint_le d n p
  obtain ⟨g, ⟨m, z, e⟩, good, small, E, K⟩ := ((frequently_ε c one_pos).and_eventually <| Grid.eventually_good.and <| (Grid.tendsto_ε.eventually_lt_const n.pos).and <|
    (t.eventually_all.2 E).and <| t.eventually_all.2 fun Y y => t.eventually_all.2 fun Y' y' => eventually_imp_distrib_left.2 (H (C Y y) (C Y' y'))).exists
  have I (i : ℕ) : (i * m : ℕ) * g.ε = i := by rw [e]; push_cast; field
  refine ⟨m, fun k Y => 𝔣.atPoint l.fits.wide F (a + V.ν D) g k (𝔣.tr V g.y (Grid.list k D) Y), z, fun k _ => ⟨?_, fun Y y => ?_⟩, fun i li Y y Y' y' le T a b => ?_⟩
  · convert (B.point_list R l.fits good k).comp ((B.wide l.fits).point_at R n d good small k) tr_bot using 1; rw [e]; ring
  · simpa [e, div_eq_mul_inv] using E Y y k
  · have := K Y y Y' y' le (i * m) (by rwa [I, Nat.cast_le]) T (by simpa [moving, (M (C Y y) (C Y' y') le).ev_le] using a) b
    rw [I] at this; simpa [sub_right_comm _ (i : ℝ)] using this

end GaussianFoundations.Points.Construction.Peel

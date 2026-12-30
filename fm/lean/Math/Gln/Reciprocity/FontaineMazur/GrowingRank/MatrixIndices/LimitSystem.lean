import Gln.Reciprocity.FontaineMazur.GrowingRank.MatrixIndices.Volume
import Gln.Reciprocity.FontaineMazur.Model.System

noncomputable section

open Filter Topology Discrete ValuedModule RankModule MetricLattice FontaineMazurTheory.Model FontaineMazurTheory.System.Constants
open Fintype (card)

namespace FontaineMazurTheory.Format.Wide

local notation "𝒰" => (Filter.hyperfilter ℕ : Filter ℕ)

variable {T : Tower} (V : Wide T) {α : ℕ → Type} [∀ k, Fintype (α k)] [∀ k, AddCommGroup (α k)]
  {ι κ : Type} [Fintype ι] [Fintype κ]

def Has (S : V.W.Sub ι) (a : ℝ) : Prop := ∃ (α : ℕ → Type) (_ : ∀ k, Fintype (α k)) (_ : ∀ k, AddCommGroup (α k))
  (p : ∀ k, Slot (α k)) (A : Family T α ι), V.lim p A = S ∧ Low A a

theorem Low.has {A : Family T α ι} {a} (h : Low A a) (p) : V.Has (V.lim p A) a := ⟨α, _, _, p, A, rfl, h⟩

def degrees (S : V.W.Sub ι) : Set ℝ := {a | V.Has ((V.act (.rename IndexRelabelling.even)).app S) a}

section

variable {V} {S : V.W.Sub ι} {U : V.W.Sub κ} {a b : ℝ}

theorem Has.nonpos (h : V.Has S a) : a ≤ 0 := let ⟨_, _, _, _, _, _, h⟩ := h; h.nonpos

theorem Has.act (h : V.Has S a) (m) : V.Has ((V.act m).app S) a := by
  obtain ⟨α, _, _, p, A, rfl, h⟩ := h
  rw [act_lim]
  exact Low.has V (fun b lt => (h b lt).mono fun k h => degAtLeast_move (T.isGood k) h m) _

theorem le_sSup_degrees (h : a ∈ V.degrees S) : a ≤ sSup (V.degrees S) := le_csSup ⟨0, fun _ => Has.nonpos⟩ h

theorem sSup_degrees_nonpos : sSup (V.degrees S) ≤ 0 := Real.sSup_nonpos fun _ => Has.nonpos

theorem Has.sSup_eq (h : V.Has S 0) : sSup (V.degrees S) = 0 := sSup_degrees_nonpos.antisymm (le_sSup_degrees (h.act _))

theorem degrees_act (m) : V.degrees ((V.act m).app S) = V.degrees S := by
  classical
  have laws := V.laws (ι := ι)
  refine Set.ext fun a => ⟨fun h => ?_, fun h => by simpa only [laws.first_even] using! Has.act h m.first⟩
  cases m with
  | perm g => simpa only [laws.first_even, laws.perm_perm, inv_mul_cancel, laws.perm_one] using! Has.act h (Move.perm g⁻¹).first
  | rename f =>
    obtain ⟨g, hg⟩ : ∃ g : ℕ ↪ ℕ, (f.trans IndexRelabelling.even).trans g = IndexRelabelling.even := by
      generalize f.trans IndexRelabelling.even = f
      refine ⟨⟨Function.extend f IndexRelabelling.even IndexRelabelling.odd, fun m n e => ?_⟩, DFunLike.ext _ _ fun n => f.injective.extend_apply _ _ n⟩
      simp only [Function.extend_def, IndexRelabelling.even_apply, IndexRelabelling.odd_apply] at e
      split_ifs at e with hm hn
      · exact hm.choose_spec.symm.trans ((congrArg f (Nat.eq_of_mul_eq_mul_left two_pos e)).trans hn.choose_spec)
      all_goals omega
    simpa only [laws.rename_rename, hg] using! Has.act h (.rename g)

theorem slope (hS : a ∈ V.degrees S) (hU : b ∈ V.degrees U) {t : Matrix κ ι ℚ} (δ η) (le : RespectsTwists t δ η) :
    ∃ x ∈ V.degrees (S.infComap t U), ∃ y ∈ V.degrees (S.mapSup t U),
      a + V.vol δ S + (b + V.vol η U) ≤ x + V.vol δ (S.infComap t U) + (y + V.vol η (S.mapSup t U)) := by
  obtain ⟨α, _, _, p, A, eA, hA⟩ := hS
  obtain ⟨β, _, _, q, B, eB, hB⟩ := hU
  obtain ⟨K, r, s, rfl, rfl⟩ := exists_common p q
  rw [lim_part] at eA eB
  obtain ⟨x, y, hx, hy, h⟩ := (hA.pad r).slope V (hB.pad s) (fun k => .std (K k)) le
  replace hx := hx.has V fun k => .std (K k)
  replace hy := hy.has V fun k => .std (K k)
  rw [← infComap_lim, eA, eB, ← Hom.app_infComap] at hx
  rw [← mapSup_lim, eA, eB, ← Hom.app_mapSup] at hy
  exact ⟨x, hx, y, hy, by simpa only [eA, eB, ← Hom.app_infComap, ← Hom.app_mapSup, vol_act] using h⟩

end

def repeated (α : ℕ → Type) [∀ k, Fintype (α k)] (A : T.Family ι) : Family T α ι := fun k => tile (.refl _) fun _ => A k

theorem val_repeated (p) (A : T.Family ι) : val (V.lim p (repeated α A)) = val (T.lim A) :=
  tendsto_nhds_unique ((V.tendsto_val p _).congr fun k => by simp [repeated, val_eq_dim, dim_tile]) (T.tendsto_dim A)

theorem exists_app_lim_eq_lim_repeated : ∃ φ : T.W.toValuedModule.Hom V.W.toValuedModule, ∀ {α : ℕ → Type} [∀ k, Fintype (α k)]
    [∀ k, AddCommGroup (α k)] {ι : Type} [Fintype ι] (p) (A : T.Family ι), φ.app (T.lim A) = V.lim p (repeated α A) := by
  have ex {ι : Type} [Fintype ι] (S : T.W.Sub ι) : ∃ S' : V.W.Sub ι, ∀ {α : ℕ → Type} [∀ k, Fintype (α k)]
      [∀ k, AddCommGroup (α k)] (p) (A : T.Family ι), T.lim A = S → S' = V.lim p (repeated α A) := by
    obtain ⟨B, rfl⟩ := T.lim_surjective S
    refine ⟨V.lim (fun _ => default) (repeated (fun _ => Unit) B), fun {α} _ _ p A eq => ?_⟩
    trans V.lim p (repeated α B)
    · rw [Subsingleton.elim (fun _ => (default : Slot Unit)) fun k => (p k).part ⟨0, 0, fun _ => rfl⟩, lim_part]
      exact congrArg _ (funext fun k => Sub.ext fun x => by simp [repeated, mem_pad])
    · have : V.lim p (repeated α B) ⊓ V.lim p (repeated α A) = V.lim p (repeated α fun k => B k ⊓ A k) :=
        (V.inf_lim ..).trans (congrArg _ (funext fun _ => tile_inf ..))
      rw [← dist_eq_zero, dist_eq_val_add_sub, this]
      simp only [val_repeated, T.lim_inf, eq, inf_idem]
      ring
  choose app eq using @ex
  have unit {ι : Type} [Fintype ι] (A : T.Family ι) := eq _ (fun _ => (default : Slot Unit)) A rfl
  refine ⟨{ app := app, app_infComap := fun S t U => ?_, val_sub := fun S U => ?_ }, fun p A => eq _ p A rfl⟩
  all_goals
    obtain ⟨A, rfl⟩ := T.lim_surjective S
    obtain ⟨B, rfl⟩ := T.lim_surjective U
    simp only [← T.lim_infComap, unit, val_repeated, infComap_lim]
  exact congrArg _ (funext fun k => Sub.ext fun x => by simp [repeated, onTuples_block, forall_and])

def old : T.W.toValuedModule.Hom V.W.toValuedModule := V.exists_app_lim_eq_lim_repeated.choose

theorem app_lim_eq_lim_repeated (p) (A : T.Family ι) : V.old.app (T.lim A) = V.lim p (repeated α A) := V.exists_app_lim_eq_lim_repeated.choose_spec p A

theorem has_limitImage_of_degGE {S : T.W.Sub ι} {a} (h : T.DegGE S a) : V.Has (V.old.app S) a := by
  obtain ⟨A, rfl, h⟩ := h
  rw [V.app_lim_eq_lim_repeated fun _ => (default : Slot Unit)]
  refine Low.has V (fun b lt => (h _ (sub_pos.2 lt)).mono fun k ⟨mem, le⟩ => (DegAtLeast.tile _ fun _ => ⟨mem, le_rfl⟩).mono ?_) _
  rw [sub_sub_cancel, Tower.degrees, le_div_iff₀ (by positivity)] at le
  simpa using le

theorem vol_limitImage (δ) (S : T.W.Sub ι) : V.vol δ (V.old.app S) = T.vol δ S := by
  choose a ha using fun i => T.exists_rep (δ i)
  obtain ⟨A, rfl⟩ := T.lim_surjective S
  rw [V.app_lim_eq_lim_repeated fun _ => (default : Slot Unit)]
  exact (V.sums_vol ha _ _).eq (Tower.sums_vol ha A) fun k 𝔭 => by simp [means, meanVolume, repeated, volume_tile]

theorem has_bot : V.Has (⊥ : V.W.Sub ι) 0 := by simpa using V.has_limitImage_of_degGE (ι := ι) Tower.degGE_bot

theorem has_top : V.Has (⊤ : V.W.Sub ι) 0 := by simpa using V.has_limitImage_of_degGE (ι := ι) Tower.degGE_top

@[reducible] def system : System T.Λ where
  toRankModule := V.W
  FinDeg S := (V.degrees S).Nonempty
  deg δ S := sSup (V.degrees S) + V.vol δ S
  act := V.act
  laws _ _ := V.laws
  finDeg_closed := by
    refine ⟨fun _ _ => ⟨0, V.has_bot.act _⟩, fun ⟨_, hS⟩ t _ ⟨_, hU⟩ => ?_, fun ⟨_, hS⟩ t _ ⟨_, hU⟩ => ?_⟩ <;>
      obtain ⟨x, hx, y, hy, -⟩ := slope hS hU (t := t) 0 0 fun _ _ _ => le_rfl
    exacts [⟨y, hy⟩, ⟨x, hx⟩]
  finDeg_top := ⟨0, V.has_top.act _⟩
  finDeg_act m _ h := by rwa [degrees_act]
  deg_act m _ _ _ := by rw [degrees_act, vol_act]
  deg_bot _ := by simp [V.has_bot.sSup_eq]
  deg_add_const δ c S _ := by rw [vol_add_const, add_assoc]
  deg_add_le le S U hS hU := le_of_forall_pos_le_add fun ε pos => by
    obtain ⟨a, ha, _⟩ := exists_lt_of_lt_csSup hS (sub_lt_self _ (half_pos pos))
    obtain ⟨b, hb, _⟩ := exists_lt_of_lt_csSup hU (sub_lt_self _ (half_pos pos))
    obtain ⟨x, hx, y, hy, _⟩ := slope ha hb _ _ le
    linarith [le_sSup_degrees hx, le_sSup_degrees hy]
  deg_unit_nonpos _ := by simpa using sSup_degrees_nonpos

variable {V} in
theorem Has.le_deg {S : V.W.Sub ι} {a} (h : V.Has S a) : V.system.FinDeg S ∧ a ≤ V.system.deg 0 S :=
  ⟨⟨a, h.act _⟩, by simpa using le_sSup_degrees (h.act _)⟩

def map : T.system.Map V.system where
  toHom := V.old
  app_act m S := by
    obtain ⟨A, rfl⟩ := T.lim_surjective S
    have : (T.act m).app (T.lim A) = T.lim fun k => (move _ m).app (A k) := by
      cases m
      exacts [T.rename_lim .., T.perm_lim ..]
    change V.old.app ((T.act m).app _) = (V.act m).app (V.old.app _)
    rw [this, V.app_lim_eq_lim_repeated (fun _ => (default : Slot Unit)) A, act_lim]
    exact (V.app_lim_eq_lim_repeated _ _).trans (congrArg _ (funext fun k => (app_tile ..).symm))
  finDeg h := (V.has_limitImage_of_degGE (Tower.degGE_deg h)).le_deg.1
  le_deg h := le_trans (by simp) (V.has_limitImage_of_degGE (Tower.degGE_deg h)).le_deg.2
  deg_sub δ S _ := by simpa using V.vol_limitImage δ S

theorem volsMultiply : V.system.VolumesMultiplicative := by
  intro ι κ _ _ δ γ S' S U _ _ le _
  have part := V.vol_mul δ γ (le_refl S') ⊤
  rw [sup_idem] at part
  have left : V.system.left κ S' = V.mul S' ⊤ := by simp [mul, System.left, System.even]
  have eq : V.system.between S' S U = V.mul S' ⊤ ⊔ V.mul S U := congrArg (· ⊔ _) left
  simp only [System.degOn, eq, left, System.Minimal.prodTwist_zero_zero, vol_zero, V.vol_mul δ γ le U, part]
  ring

theorem exists_ground : ∃ (G : Ground T.Λ) (_ : G.Perms), Nonempty (V.system.FiniteDegreeReading G) :=
  System.exists_ground (fun ι _ => small_subtype (V.W.Sub ι) _) (by simp [System.IsNeutral, V.has_top.sSup_eq])
    (fun _ _ U _ _ S _ => V.val_mul S U) V.volsMultiply (V.map.twistsMeet T.twistsMeet)

end FontaineMazurTheory.Format.Wide

import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Free.Main

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Robustness.Covers
open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Filter Topology Model Model.Over Tests.Filtration
open scoped ENNReal
variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {a b p : Deg H} {V : Type} [AddCommGroup V] [Module Y.Cᵐᵒᵖ V]
  {ρ : Y.Fn →+* Module.End Y.Cᵐᵒᵖ V}
local notation "𝐡" => Tests.Space.polar H

theorem closure_le_comap {R V ι : Type} [Ring R] [AddCommGroup V] [Module R V] (G : Gauge R) {A B : ι → Submodule R V} {f : V →ₗ[R] V} (h : ∀ i, A i ≤ (B i).comap f) :
    G.closure (⨆ i, A i) ≤ (G.closure (⨆ i, B i)).comap f :=
  (G.closure_mono (iSup_le fun i => (h i).trans (Submodule.comap_mono (le_iSup B i)))).trans (G.closure_comap ..).le

variable (H ρ) in
structure Part where
  row : Deg H → Submodule Y.Cᵐᵒᵖ V
  ne_top (a : Deg H) (Z : Submodule Y.Cᵐᵒᵖ V) : Rk (row a) Z ≠ ∞
  maps ⦃a b : Deg H⦄ ⦃s⦄ : s ∈ Y.all.sec ↑(b - a) → row a ≤ (row b).comap (ρ (Y.fn s))

namespace Part
variable (N : Part H ρ) {Γ : Part H ρ}

theorem mono (l : a.1 ≤ b.1) : N.row a ≤ N.row b := fun v m => by simpa using N.maps (b := b) (Y.all.one (D := (b - a).1) (sub_nonneg.2 l)) m

theorem below {θ : ℝ} (big : X.IsBig H) (z : 0 ≤ θ) : (a - θ • 𝐡).1 ≤ a.1 := sub_le_self a.1 (smul_nonneg z big.nonneg)

variable (big : X.IsBig H)

def core : Part H ρ where
  row a := Rk.closure (⨆ θ : Set.Ioi (0 : ℝ), N.row (a - θ.1 • 𝐡))
  ne_top a Z := ne_top_of_le_ne_top (N.ne_top a Z) ((Rk.closure_left ..).trans_le (Rk.mono_left (iSup_le fun θ => N.mono (below big θ.2.le))))
  maps a b s m := closure_le_comap Rk fun θ : Set.Ioi (0 : ℝ) => N.maps (a := a - θ.1 • 𝐡) (b := b - θ.1 • 𝐡) (s := s) (by rwa [sub_sub_sub_cancel_right])

theorem core_le (a) : (N.core big).row a ≤ Rk.closure (N.row a) := Rk.closure_mono (iSup_le fun θ => N.mono (below big θ.2.le))

theorem le_core {θ : ℝ} (z : 0 < θ) (a) : N.row (a - θ • 𝐡) ≤ (N.core big).row a := le_trans (le_iSup_of_le ⟨θ, z⟩ le_rfl) (Rk.le_closure _)

abbrev mod : Y.Mod H := .mk' (fun a => .of _ (N.row a)) (fun _ _ x m => ModuleCat.ofHom ((ρ (Y.fn (Y.all.value x))).restrict (N.maps (value_mem m))))
  (fun _ _ _ _ _ _ => by ext; simp [LinearMap.restrict_apply]) (fun _ _ => by ext; simp [LinearMap.restrict_apply]) fun _ _ _ _ _ _ _ _ => by ext; simp [LinearMap.restrict_apply]

theorem val_mul {s} (m : s ∈ Y.all.sec ↑(b - a)) (v : N.row a) : (mul N.mod a b s v).1 = ρ (Y.fn s) v := by
  rw [Over.mul, GrMod.mk'_act (of_mem ..)]; exact congrArg (fun s => ρ (Y.fn s) v) (value_of m)

theorem dim_mod : dim N.mod a = (Rk (N.row a) ⊥).toReal := congrArg ENNReal.toReal (Rk.top_bot_subtype _)
theorem finite (a) : elen (N.mod.obj a) ≠ ∞ := (Rk.top_bot_subtype _).trans_ne (N.ne_top a ⊥)

variable {N} in
def incl (l : N.row ≤ Γ.row) : N.mod ⟶ Γ.mod :=
  GrMod.homMk (fun a => ModuleCat.ofHom (Submodule.inclusion (l a))) fun _ _ _ m => by rw [GrMod.mk'_act m, GrMod.mk'_act m]; rfl

theorem kernels (a v : Deg H) : Kernels N.mod a v 0 := fun s m u => by
  replace m : s ∈ Y.all.sec ↑(a + v - a) := by rwa [add_sub_cancel_left]
  have inj : Function.Injective (mul N.mod a (a + v) s) := fun x y e => Subtype.ext <| ((Module.End.isUnit_iff _).1 ((u.map Y.fn).map ρ)).1 (by rw [← N.val_mul m, ← N.val_mul m, e])
  have := ker_eq (b := a + v) (s := s) (N.finite a)
  rw [LinearMap.ker_eq_bot.2 inj] at this
  simp at this; linarith

theorem dim_mono (l : a.1 ≤ b.1) : dim N.mod a ≤ dim N.mod b := by rw [dim_mod, dim_mod]; exact ENNReal.toReal_mono (N.ne_top _ _) (Rk.mono_left (N.mono l))

theorem dim_le (c : IsConvex (b - a).1) : dim N.mod a ≤ dim N.mod b := by
  obtain ⟨z, m, u⟩ := Y.exists_central c
  have := N.kernels a (b - a) _ m u
  rw [add_sub_cancel, add_zero] at this; exact this.trans (reach_le_right (N.finite b))

theorem isPlain (h : IsPlain Γ.mod) (l : (N.core big).row ≤ Γ.row) : IsPlain (N.core big).mod := ⟨fun a => by
  have := h.space a
  have : IsLat Y.C (((N.core big).row a).comap (Γ.row a).subtype) := saturated_bot.isLat_of_fg (Saturated.fg ((Rk.closed_closure _).comap _))
  exact IsLat.of_equiv (N := ((N.core big).row a).comap (Γ.row a).subtype) (Submodule.comapSubtypeEquivOfLe (l a)).symm, fun a => (h.isOver a).sub (incl l) (Rk.eq_zero (Submodule.ker_inclusion _ _ (l a)).le)⟩

variable {N big} (plain : IsPlain (N.core big).mod)
include plain

theorem areThick {I : Type} (l : Filter I) : AreUniformlyThick l fun _ => (N.core big).mod := fun a ε z => by
  let M := (N.core big).mod
  have dir : Directed (· ≤ ·) fun θ : Set.Ioi (0 : ℝ) => N.row (a - θ.1 • 𝐡) :=
    Antitone.directed_le fun x y l => N.mono (sub_le_sub_left (smul_le_smul_of_nonneg_right (α := ℝ) l big.nonneg) a.1)
  obtain ⟨⟨θ, p : 0 < θ⟩, near⟩ := iInf_lt_iff.1 (((Rk.iSup_right dir (i := ⟨1, Set.mem_Ioi.2 one_pos⟩) ((N.core big).ne_top a _)).symm.trans (Rk.closure_self _)).trans_lt
    (ENNReal.ofReal_pos.2 (half_pos z)))
  obtain ⟨δ, q, small⟩ := exists_pos_mul_lt (half_pos (half_pos z)) (dim M a)
  refine ⟨min (θ / 2) δ, by positivity, .of_forall fun _ t ⟨t0, le⟩ s m unit => ?_⟩
  have sub : N.row (a - θ • 𝐡) ≤ (N.core big).row (a - t • 𝐡) := by
    rw [show a - θ • 𝐡 = a - t • 𝐡 - (θ - t) • 𝐡 by module]; exact N.le_core big (by linarith [min_le_left (θ / 2) δ]) _
  have up : dim M a ≤ ε / 2 + dim M (a - t • 𝐡) := by
    simpa only [M, dim_mod, ENNReal.toReal_ofReal (half_pos z).le] using
      ENNReal.toReal_le_add ((Rk.triangle _ _ ⊥).trans (add_le_add near.le (Rk.mono_left sub))) ENNReal.ofReal_ne_top (ne_top _ _ _)
  have rank := ((N.core big).kernels (a - t • 𝐡) (t • 𝐡)).le (plain.isOver _) (Divisors.smul_mem t0.le H.2) m
  have down := (N.core big).dim_mono (below (a := a) big t0.le)
  rw [sub_add_cancel] at rank
  rw [loss_eq (finite _ _) (finite _ _)]
  nlinarith [min_le_right (θ / 2) δ, dim_nonneg (M := M) (a := a - t • 𝐡)]

theorem exists_steady {c x y : ℝ} (z : 0 < c) (am : IsConvex (p - c • 𝐡).1) (lt : x < y) :
    ∃ t ∈ Set.Ioo x y, IsSteady (N.core big).mod (t • p) ∧ dim N.mod (x • p) ≤ dim (N.core big).mod (t • p) := by
  have cv {t s : ℝ} {g : Deg H} (t0 : 0 ≤ t) (l : s ≤ t * c) (e : g = t • p - s • 𝐡) : IsConvex g.1 := by
    rw [show g = t • (p - c • 𝐡) + (t * c - s) • 𝐡 by rw [e]; module]; exact Divisors.add_mem (Divisors.smul_mem t0 am) (Divisors.smul_mem (sub_nonneg.2 l) H.2)
  have mono : Monotone fun t : ℝ => dim (N.core big).mod (t • p) := fun _ _ l => dim_le _ (cv (sub_nonneg.2 l) (mul_nonneg (sub_nonneg.2 l) z.le) (by module))
  obtain ⟨t, cont, m⟩ := (mono.countable_not_continuousAt.dense_compl ℝ).exists_between lt
  refine ⟨t, m, ⟨plain, fun a ε e => .of_forall fun _ => (kernels _ _ _).mono e.le, ?_⟩, ?_⟩
  · refine tendsto_const_nhds.squeeze' ((not_not.1 cont).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds
      ((by fun_prop : Continuous fun δ => t + δ / c).tendsto' 0 t (by simp)))) ?_ ?_ <;> filter_upwards [self_mem_nhdsWithin] with δ (q : 0 < δ)
    · exact dim_le _ (by rw [add_sub_cancel_left]; exact Divisors.smul_mem q.le H.2)
    · exact dim_le _ (cv (div_pos q z).le (div_mul_cancel₀ δ z.ne').ge (by module))
  refine (N.dim_le (b := t • p - ((t - x) * c) • 𝐡) (cv (sub_pos.2 m.1).le le_rfl (by module))).trans ?_
  rw [dim_mod, dim_mod]; exact ENNReal.toReal_mono (ne_top _ _ _) (Rk.mono_left (N.le_core big (mul_pos (sub_pos.2 m.1) z) _))

end Part
end FormsAsCovers.Summit.Robustness.Covers

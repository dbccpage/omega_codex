import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Flatness.Main

noncomputable section
namespace FormsAsCovers.Blur
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Filter Topology Submodule
open scoped ENNReal

theorem len_range {K Λ V : Type} [OpField K] [Ring Λ] [AddCommGroup V] [Module Λ V] (G : Gauge Λ) (fin : G (⊤ : Submodule Λ V) ⊥ ≠ ∞)
    (ρ : K →+* Module.End Λ V) (c : K) : (G (ρ c).range ⊥).toReal = ‖c‖ * (G (⊤ : Submodule Λ V) ⊥).toReal := by
  have f (X : Submodule Λ V) : G X ⊥ ≠ ∞ := ne_top_of_le_ne_top fin (G.mono_left le_top)
  have le {X Y : Submodule Λ V} (h : X ≤ Y) := ENNReal.toReal_mono (f Y) (G.mono_left h)
  obtain z | p := (ENNReal.toReal_nonneg (a := G (⊤ : Submodule Λ V) ⊥)).eq_or_lt
  · rw [← z, mul_zero]; exact ((le le_top).trans z.ge).antisymm ENNReal.toReal_nonneg
  let _ : Norm (Module.End Λ V) := ⟨fun x => (G x.range ⊥).toReal / (G (⊤ : Submodule Λ V) ⊥).toReal⟩
  have : Hall.IsRank (Module.End Λ V) := {
    one := (div_eq_one_iff_eq p.ne').2 (by rw [Module.End.one_eq_id, LinearMap.range_id])
    add_le x y := (div_le_div_of_nonneg_right (ENNReal.toReal_le_add ((G.mono_left (x.range_add_le y)).trans (G.sup_le_add ..)) (f _) (f _)) p.le).trans
      (add_div ..).le
    left x y := div_le_div_of_nonneg_right (le (LinearMap.range_comp_le_range ..)) p.le
    right x y := div_le_div_of_nonneg_right (ENNReal.toReal_mono (f _) (by simpa [Module.End.mul_eq_comp, LinearMap.range_comp] using G.map_le x y.range ⊥)) p.le
    split {e x y} a b c d := by
      have i : x.range ⊓ y.range = ⊥ := bot_unique fun v ⟨⟨p, h⟩, q, k⟩ => by
        rw [← h, ← a, Module.End.mul_apply, h, ← k, ← Module.End.mul_apply, c]; rfl
      have r (z) : ((x + y) * z).range ≤ (x + y).range := LinearMap.range_comp_le_range ..
      have s : (x + y).range = x.range ⊔ y.range :=
        (x.range_add_le y).antisymm (sup_le (by simpa [add_mul, b, d] using r e) (by simpa [mul_sub, add_mul, b, d] using r (1 - e)))
      refine .trans (congrArg (· / _) ?_) (add_div ..)
      rw [← ENNReal.toReal_add (f _) (f _), ← G.sup_add_inf bot_le, i, s, G.self, add_zero] }
  exact (div_eq_iff p.ne').1 (Hall.norm_act ρ c)

variable {R : Type} [Sections R] {s s' c : R} {a b t w : ℝ} {F F' : Set R}

variable (R) in
structure Mod where
  Λ : Type
  [ring : Ring Λ]
  G : Gauge Λ
  V : Type
  [group : AddCommGroup V]
  [module : Module Λ V]
  deg : ℝ → Submodule Λ V
  act : ℝ → R → Module.End Λ V
  act_mem {a t : ℝ} {s : R} {ξ : V} : s ∈ sec R a → ξ ∈ deg t → act a s ξ ∈ deg (a + t)
  act_one : act 0 1 = 1
  act_add {a : ℝ} {s s' : R} : s ∈ sec R a → s' ∈ sec R a → act a (s + s') = act a s + act a s'
  act_mul {a b : ℝ} {s s' : R} : s ∈ sec R a → s' ∈ sec R b → act (a + b) (s * s') = act a s * act b s'
  finite (t : ℝ) : G (deg t) ⊥ ≠ ∞

attribute [instance] Mod.ring Mod.group Mod.module

abbrev Space.toMod (Y : Space R) : Mod R where
  Λ := Y.Λ
  G := Y.G
  V := Y.Amb
  deg := Y.Γ
  act _ := Y.act
  act_mem := Y.smul_mem
  act_one := LinearMap.ext (one_smul R)
  act_add _ _ := LinearMap.ext fun _ => add_smul ..
  act_mul _ _ := LinearMap.ext fun _ => mul_smul ..
  finite := Y.finite

namespace Mod
variable (M : Mod R) {X Z : Submodule M.Λ M.V}

def len (X Z : Submodule M.Λ M.V) : ℝ := (M.G X Z).toReal

def im (w : ℝ) (s : R) (t : ℝ) : Submodule M.Λ M.V := (M.deg (t - w)).map (M.act w s)

def row (w : ℝ) (F : Set R) (t : ℝ) : Submodule M.Λ M.V := ⨆ f ∈ F, M.im w f t

theorem im_le (h : s ∈ sec R w) (t) : M.im w s t ≤ M.deg t := map_le_iff_le_comap.2 fun _ m => by simpa using M.act_mem h m
theorem row_le (h : F ⊆ sec R w) (t) : M.row w F t ≤ M.deg t := iSup₂_le fun _ m => M.im_le (h m) t
theorem le_row (h : s ∈ F) : M.im w s t ≤ M.row w F t := le_iSup₂_of_le s h le_rfl
theorem ne_top (h : X ≤ M.deg t) : M.G X Z ≠ ∞ := ne_top_of_le_ne_top (M.finite t) (M.G.mono h bot_le)

theorem im_mul (h : s ∈ sec R a) (k : s' ∈ sec R b) (t) : M.im (a + b) (s * s') t = (M.im b s' (t - a)).map (M.act a s) := by
  rw [im, M.act_mul h k, Module.End.mul_eq_comp, map_comp, im, sub_sub]

theorem im_mul_le (h : s ∈ sec R a) (k : s' ∈ sec R b) (t) : M.im (a + b) (s * s') t ≤ M.im a s t := (M.im_mul h k t).trans_le (map_mono (M.im_le k _))

theorem im_add_le (h : s ∈ sec R w) (k : s' ∈ sec R w) (t) : M.im w (s + s') t ≤ M.im w s t ⊔ M.im w s' t := by
  rw [im, M.act_add h k]; exact map_add_le ..

theorem len_const (h : c ∈ consts R) (t) : M.len (M.im 0 c t) ⊥ = ‖c‖ * M.len (M.deg t) ⊥ := by
  let ρ : QuaternionForms.Const R →+* Module.End M.Λ (M.deg t) := .mk' {
    toFun c := (M.act 0 c).restrict fun _ m => by simpa using M.act_mem (const_mem c.mem) m
    map_one' := by ext; simp [M.act_one]
    map_mul' c d := by ext x; simpa using congr($(M.act_mul (const_mem c.mem) (const_mem d.mem)) x) }
    fun c d => by ext; simp [M.act_add (const_mem c.mem) (const_mem d.mem)]
  have := len_range M.G (by simpa using M.finite t) ρ (.mk c h)
  rw [M.G.top_bot_subtype, ← M.G.map_eq (M.deg t).injective_subtype, Submodule.map_bot, ← LinearMap.range_comp] at this
  rw [len, im, sub_zero]; nth_rw 1 [← (M.deg t).range_subtype]; rw [← LinearMap.range_comp]; exact this

theorem len_small (h : s ∈ sec R w) (k : c ∈ consts R) (e : s * c = s) (t) : M.G (M.im w s t) ⊥ ≤ .ofReal (‖c‖ * M.len (M.deg (t - w)) ⊥) := by
  rw [← M.len_const k, len, ENNReal.ofReal_toReal (M.ne_top (M.im_le (const_mem k) _))]
  simpa [← M.im_mul h (const_mem k), e] using M.G.map_le (M.act w s) (M.im 0 c (t - w)) ⊥

def Generated (T t : ℝ) : Prop := M.G (M.deg t) (M.row T (sec R T) t) = 0

end Mod

variable {𝔾 : Type} [Group 𝔾] [MulSemiringAction 𝔾 R] {Y : Geometry R} {𝓜 𝔤 : AddSubgroup R} {T C r : ℝ}

theorem Geometry.flat (sym : Y.Symmetric 𝔾) (hom : Y.Homogeneous 𝔾 C) (S : Y.IsSystem w 𝓜) (N : Y.IsColumns w 𝔤) (equi : Equivariant 𝔾 (𝓜 : Set R) 𝔤)
    (lo : 0 ≤ r) (hi : r ≤ 1) (pos : 0 < t) (le : C * t ≤ T) {f₀ : R} (x₀ : f₀ ∈ 𝓜)
    (count : ∀ f ∈ 𝓜, ∀ u ∈ 𝔤, Y.len (Y.row f u t) < Y.len (Y.im f₀ t) + r * Y.len (Y.Γ t)) :
    ∃ f ∈ 𝓜, ∀ (M : Mod R) (a : ℝ), M.Generated T (a - w) → M.len (M.row w 𝔤 a) (M.im w f a) ≤ r * M.len (M.deg (a - w)) ⊥ := by
  obtain ⟨e, i, rfl⟩ := exists_idempotent (QuaternionForms.Const R) lo hi
  have eq : Y.len (Y.im e t) = ‖e‖ * Y.len (Y.Γ t) := by
    have := Y.toMod.len_const e.mem t
    rwa [Mod.im, sub_zero] at this
  obtain ⟨f, x, u, y, k, h⟩ := Geometry.exists_row sym hom S N equi e.mem (congrArg Const.val i) pos le x₀ (eq ▸ count)
  refine ⟨f, x, fun M a gen => ENNReal.toReal_le_of_le_ofReal (mul_nonneg lo ENNReal.toReal_nonneg) ?_⟩
  have : M.G (M.row w 𝔤 a) (M.im w f a ⊔ M.im w u a) = 0 := by
    simp only [Mod.row, Gauge.iSup_eq_zero]
    refine fun m z => M.G.zero_trans (nonpos_iff_eq_zero.1 ((M.G.map_le (M.act w m) ..).trans gen.le)) (M.G.eq_zero ?_)
    simp only [Mod.row, Submodule.map_iSup, iSup_le_iff]
    intro s k
    obtain ⟨b, p, b', q, e⟩ := h m z s k
    grw [← M.im_mul (N.le z) k, e, M.im_add_le (mul_mem_sec (S.le x) p) (mul_mem_sec (N.le y) q), M.im_mul_le (S.le x) p, M.im_mul_le (N.le y) q]
  grw [M.G.triangle _ (M.im w f a ⊔ M.im w u a), this, zero_add, M.G.self_sup, M.G.anti_right bot_le]
  exact M.len_small (N.le y) e.mem k a

end FormsAsCovers.Blur

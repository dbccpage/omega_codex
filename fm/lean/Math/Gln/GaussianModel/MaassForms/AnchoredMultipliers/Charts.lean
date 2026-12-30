import Gln.GaussianModel.MaassForms.AnchoredMultipliers.Heights
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations

noncomputable section
namespace Maass.Anchored
open GaussianFoundations GaussianFoundations.Galois Lin.Sub

variable {Ω Ω' : Lin} {ι κ : Type} [Finite ι] [Finite κ] {Φ : Ω.Sub (Unit ⊕ ι)} {Φ' : Ω.Sub (Unit ⊕ κ)} {X Y B : Ω.Sub Unit}

theorem relImage_sup' (R : Ω.Sub (ι ⊕ κ)) (X Y) : R.relImage (X ⊔ Y) ≥ R.relImage X ⊔ R.relImage Y :=
  sup_le (relImage_mono le_rfl le_sup_left) (relImage_mono le_rfl le_sup_right)

@[simp] theorem rel_meet {x y} : (meet Φ Φ').Rel x y ↔ Φ.Rel x (fun i => y (.inl i)) ∧ Φ'.Rel x fun k => y (.inr k) := by simp [meet]

theorem mem_meet (P : Class Ω) (h : P Φ) (h' : P Φ') : P (meet Φ Φ') := by unfold meet; in_class

@[simp] theorem map_meet (φ : Hom Ω Ω') : φ (meet Φ Φ') = meet (φ Φ) (φ Φ') := by simp [meet]

namespace IsChart

theorem iff : IsChart Φ ↔ (∀ x, ∃ y, Φ.Rel x y) ∧ ∀ x, Φ.Rel x 0 → x = 0 := by
  have : IsChart Φ ↔ Φ.relPreimage ⊤ = ⊤ ∧ Φ.relPreimage ⊥ = ⊥ := by
    rw [relPreimage_top, relPreimage_bot]; exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩
  rw [this, eq_top_iff, eq_bot_iff, SetLike.le_def, SetLike.le_def]; simp

variable (c : IsChart Φ)
include c

theorem exists_rel (x) : ∃ y, Φ.Rel x y := (iff.1 c).1 x

theorem eq_of_rel {x x' y} (r : Φ.Rel x y) (r' : Φ.Rel x' y) : x = x' := sub_eq_zero.1 ((iff.1 c).2 _ (by simpa using r.sub r'))

theorem map (φ : Hom Ω Ω') : IsChart (φ Φ) := ⟨by rw [← φ.map_map, c.total]; simp, by rw [← φ.map_comap, c.injective]; simp⟩

theorem relComp {G : Ω.Sub (Unit ⊕ Unit)} (g : IsChart G) : IsChart (Φ.relComp G) := iff.2 ⟨fun x =>
  let ⟨y, r⟩ := g.exists_rel x; (c.exists_rel y).imp fun _ s => rel_relComp.2 ⟨y, r, s⟩, fun x r =>
  let ⟨y, r, s⟩ := rel_relComp.1 r; (iff.1 g).2 x ((iff.1 c).2 y s ▸ r)⟩

theorem meet (c' : IsChart Φ') : IsChart (meet Φ Φ') := iff.2 ⟨fun x =>
  let ⟨y, r⟩ := c.exists_rel x; let ⟨z, s⟩ := c'.exists_rel x; ⟨Sum.elim y z, rel_meet.2 ⟨r, s⟩⟩, fun x r => (iff.1 c).2 x (rel_meet.1 r).1⟩

theorem relImage_sup (X Y) : Φ.relImage (X ⊔ Y) = Φ.relImage X ⊔ Φ.relImage Y := by
  refine le_antisymm (fun z m => ?_) (relImage_sup' ..)
  obtain ⟨_, m, r⟩ := mem_relImage.1 m
  obtain ⟨x, a, y, b, rfl⟩ := mem_sup.1 m
  obtain ⟨u, s⟩ := c.exists_rel x
  exact mem_sup.2 ⟨u, mem_relImage.2 ⟨x, a, s⟩, z - u, mem_relImage.2 ⟨y, b, by simpa using r.sub s⟩, by simp⟩

theorem relImage_inf (X Y) : Φ.relImage (X ⊓ Y) = Φ.relImage X ⊓ Φ.relImage Y := by
  ext z; simp only [mem_relImage, mem_inf]
  exact ⟨by aesop, fun ⟨⟨x, a, r⟩, y, b, s⟩ => ⟨x, ⟨a, c.eq_of_rel s r ▸ b⟩, r⟩⟩

theorem relImage_le_iff : Φ.relImage X ≤ Φ.relImage Y ↔ X ≤ Y := ⟨fun l x m => by
  obtain ⟨z, r⟩ := c.exists_rel x
  obtain ⟨y, b, s⟩ := mem_relImage.1 (l (mem_relImage.2 ⟨x, m, r⟩))
  exact c.eq_of_rel s r ▸ b, relImage_mono le_rfl⟩

theorem rk_relImage [Ranked Ω] (X) : rk (Φ.relImage X) = rk X + rk (Φ.relImage ⊥) := by
  rw [GaussianFoundations.rk_relImage, c.total, c.injective, relImage_bot]; simp

omit c in
theorem isPacking [Ranked Ω] {G : Ω.Sub (Unit ⊕ Unit)} (g : IsChart G) : IsPacking G := by
  have a := rk_map_fst_add G; have b := rk_map_snd_add G; have := rk_le_one (G.map .snd); have := rk_nonneg (G.comap .inr)
  rw [g.total] at a; rw [g.injective] at b; simp only [rk_top, Nat.card_unique, Nat.cast_one, rk_bot] at a b
  have f : G.relImage ⊥ = ⊥ := by rw [relImage_bot]; exact rk_eq_zero.1 (by linarith)
  refine ⟨⟨⊤, by rw [g.total]; ext; simp⟩, eq_of_le_of_rk_le le_top (by simp; linarith), ?_, ?_⟩ <;>
    refine le_bot_iff.1 (rel_le_iff.2 fun x y ⟨r, e⟩ => ?_)
  · obtain rfl : x = 0 := by simpa using mem_bot.1 (mem_comap.1 e)
    obtain rfl : y = 0 := mem_bot.1 (f ▸ mem_relImage.2 ⟨0, zero_mem _, r⟩); exact .zero
  · obtain rfl : y = 0 := by simpa using mem_bot.1 (mem_comap.1 e)
    obtain rfl := (iff.1 g).2 x r; exact .zero

theorem relImage_inf_indep [Tensor Ω] (i : Indep Φ B) (j : Indep X B) : Φ.relImage (X ⊓ B) = Φ.relImage ⊥ ⊔ Φ.relImage X ⊓ B.pow ι := by
  have k : Indep (X.comap .fst ⊓ Φ) B := by indep
  have r (Z) (z : Indep Z B) : Indep (Φ.relImage Z) B := (Apart B).relImage i z
  refine (eq_of_le_of_rk_le (sup_le (relImage_mono le_rfl bot_le) ?_) ?_).symm
  · rw [relImage, ← map_inf_pow k]
    exact map_mono _ fun z m => ⟨mem_comap.2 (mem_inf.2 ⟨m.1.1, by simpa using mem_pow.1 m.2 (.inl ())⟩), m.1.2⟩
  · rw [rk_sup_inf_pow (r _ j) (r _ .bot_left) (relImage_mono le_rfl bot_le), c.rk_relImage (X ⊓ B), c.rk_relImage X, j.rk_inf]; linarith

end IsChart

namespace Gauge
variable [Tensor Ω] (h : Gauge Ω)

def height (Φ : Ω.Sub (Unit ⊕ ι)) (X : Ω.Sub Unit) : ℝ := h (Φ.relImage X) - h (Φ.relImage ⊥)

@[simp] theorem height_bot : h.height Φ ⊥ = 0 := sub_self _

theorem height_perm (g) (d : h.Dom Φ) (x : h.Dom X) : h.height (perm g Φ) (perm g X) = h.height Φ X := by
  have a := h.map_perm g (h.Dom.relImage d x); have b := h.map_perm g (h.Dom.relImage d (Class.bot _))
  simp only [Hom.map_relImage, Lax.map_bot] at a b; rw [height, height, a, b]

theorem abs_height_le (d : h.Dom Φ) (c : h.Const X) : |h.height Φ X| ≤ h Φ := by
  have x := h.dom_of_const c; have z : h.Dom (⊥ : Ω.Sub Unit) := Class.bot _
  have a := h.relImage_le d x; have b := h.relImage_le d z
  rw [h.const c] at a; rw [h.map_bot] at b
  rw [height, abs_le]; constructor <;> linarith [h.nonneg (h.Dom.relImage d x), h.nonneg (h.Dom.relImage d z)]

variable (c : IsChart Φ) (d : h.Dom Φ)
include c d

theorem height_sup_inf (x : h.Dom X) (y : h.Dom Y) : h.height Φ (X ⊔ Y) + h.height Φ (X ⊓ Y) ≤ h.height Φ X + h.height Φ Y := by
  simp only [height, c.relImage_sup, c.relImage_inf]; linarith [h.sup_inf (h.Dom.relImage d x) (h.Dom.relImage d y)]

theorem height_inf_const (x : h.Dom X) (b : h.Const B) (i : Indep Φ B) (j : Indep X B) : h.height Φ (X ⊓ B) = rk B * h.height Φ X := by
  rw [height, c.relImage_inf_indep i j, h.layer b ((Apart B).relImage i (Class.bot _)) ((Apart B).relImage i j) (relImage_mono le_rfl bot_le)
    (h.Dom.relImage d (Class.bot _)) (h.Dom.relImage d x), height]; ring

theorem height_const (b : h.Const B) (i : Indep Φ B) : h.height Φ B = rk B * h.height Φ ⊤ := by
  simpa using h.height_inf_const c d (Class.top _) b i .top_left

omit c in
theorem height_meet_mono (c' : IsChart Φ') (d' : h.Dom Φ') (k : IsChart Φ) (x : h.Dom X) (y : h.Dom Y) (l : X ≤ Y) :
    h.height (meet Φ Φ') X - h.height Φ X ≤ h.height (meet Φ Φ') Y - h.height Φ Y := by
  have m := h.Dom.relImage (mem_meet _ d d') y; have a := h.Dom.relImage d x
  have e₁ : (meet Φ Φ').relImage Y ⊓ (Φ.relImage X).comap .fst = (meet Φ Φ').relImage X := by
    ext z; simp only [mem_inf, mem_relImage, rel_meet, mem_comap, Mat.pull_app]
    exact ⟨fun ⟨⟨u, _, r⟩, v, b, s⟩ => ⟨u, k.eq_of_rel s r.1 ▸ b, r⟩, fun ⟨u, b, r⟩ => ⟨⟨u, l b, r⟩, u, b, r.1⟩⟩
  have e₂ : ((meet Φ Φ').relImage Y ⊔ (Φ.relImage X).comap .fst).map .fst = Φ.relImage Y := by
    refine le_antisymm (map_le_iff.2 (_root_.sup_le (fun z n => ?_) (comap_mono _ (relImage_mono le_rfl l)))) fun z n => ?_ <;>
      obtain ⟨u, b, r⟩ := mem_relImage.1 n
    · exact mem_relImage.2 ⟨u, b, by simpa using (rel_meet.1 r).1⟩
    · obtain ⟨z', s⟩ := c'.exists_rel u
      exact map_mono _ le_sup_left (mem_map.2 ⟨Sum.elim z z', mem_relImage.2 ⟨u, b, rel_meet.2 ⟨r, s⟩⟩, by simp⟩)
  have s := h.sup_inf m (h.Dom.comap (f := .fst) a); have t := h.map_le .fst (h.Dom.sup m (h.Dom.comap (f := .fst) a))
  rw [e₁] at s; rw [e₂] at t; simp only [height]; linarith [h.comap_le (.fst : Mat (ι ⊕ κ) ι) a]

omit c in
theorem height_meet_comm (d' : h.Dom Φ') (x : h.Dom X) : h.height (meet Φ Φ') X = h.height (meet Φ' Φ) X := by
  have e (Z) (z : h.Dom Z) : h ((meet Φ Φ').relImage Z) = h ((meet Φ' Φ).relImage Z) := by
    rw [← h.reindex (.sumComm ..) (h.Dom.relImage (mem_meet _ d d') z)]; congr 1; ext; simp [and_comm]
  rw [height, height, e _ x, e _ (Class.bot _)]

theorem cost_height_meet_difference_le {B' : Ω.Sub Unit} (c' : IsChart Φ') (d' : h.Dom Φ') (b : h.Dom B) (x : h.Dom X) (b' : h.Dom B') (l : B ≤ X) (l' : X ≤ B') :
    h.height Φ' X - h.height Φ' B ≤ h.height Φ X - h.height Φ B +
      ((h.height (meet Φ Φ') B' - h.height Φ B') - (h.height (meet Φ Φ') B - h.height Φ B)) := by
  linarith [h.height_meet_mono d c' d' c x b' l', h.height_meet_mono d' c d c' b x l, h.height_meet_comm d d' x, h.height_meet_comm d d' b]

theorem height_le_meet (c' : IsChart Φ') (d' : h.Dom Φ') (x : h.Dom X) : h.height Φ X ≤ h.height (meet Φ Φ') X := by
  simpa using h.height_meet_mono d c' d' c (Class.bot _) x bot_le

end Gauge

namespace Geometry
variable [Tensor Ω] {V : Type} {kind : V → Bool} (𝔊 : Geometry Ω kind)

@[simp] theorem along_height {ζ} (s) : (𝔊.along ζ s).height Φ X = 𝔊.height Φ X ζ := rfl

@[simp] theorem plane_height [DecidableEq V] {v w s} (l) : (𝔊.plane v w s l).height Φ X = pairing (𝔊.height Φ X) v w s := (pairing_sub ..).symm

end Geometry
end Maass.Anchored

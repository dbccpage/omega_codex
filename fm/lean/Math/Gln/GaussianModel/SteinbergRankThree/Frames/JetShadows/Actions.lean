import Gln.GaussianModel.SteinbergRankThree.Frames.JetShadows.FrameIndependence
import Gln.GaussianModel.MaassForms.RichFields.Cancellation

noncomputable section

namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology MeasureTheory Jets

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {ι κ : Type} [Finite ι] [Finite κ]
  {S : Surface Ω G P} (v : S.Var) {T T' : Frame Ω G P} {E E' α ψ : Profile G} {A B X Y Z : Ω.Sub ι} {N C Q : Ω.Sub Unit} {R : Set Site} {ε σ τ : ℝ}

structure JetEmb (E : Profile G) (R : Set Site) where
  emb : PartialRankEmbedding (v.field.toClass ⊓ On Rᶜ) Ω
  countable : R.Countable
  const {ι : Type} [Finite ι] {X : Ω.Sub ι} : v.const X → On Rᶜ X → emb X = X
  field {ι : Type} [Finite ι] {A : Ω.Sub ι} : v.field A → On Rᶜ A → v.field (emb A)
  on {ι : Type} [Finite ι] {A : Ω.Sub ι} {R'} : v.field A → On Rᶜ A → On R' A → On (R ∪ R') (emb A)
  acts_eq {ι : Type} [Finite ι] {Y A : Ω.Sub ι} : v.field A → On Rᶜ A → On Rᶜ Y → v.acts E Y A = exc Y (emb A)

def jetEmb (m : T ∈ v.frames) (f : S.Fits T E) (c : Cancel T.sites (T.K v.pt E) T.space) (k : c.In v.field.toClass) : v.JetEmb E (T.sites ∪ c.new) :=
  have d {ι : Type} [Finite ι] {A : Ω.Sub ι} (a : (v.field.toClass ⊓ On (T.sites ∪ c.new)ᶜ) A) : v.dom T A := ⟨a.1, On.mono a.2 (by simp)⟩
  have o {ι : Type} [Finite ι] {A : Ω.Sub ι} (a : (v.field.toClass ⊓ On (T.sites ∪ c.new)ᶜ) A) : On c.newᶜ (v.jets T E A) :=
    On.mono (v.on_jets m f (d a) a.2) (by sites [c.disjoint])
  { emb.toFun A := c.down (v.jets T E A)
    emb.map_inf a b := by rw [v.jets_inf m f (d a) (d b), c.down_inf (v.K_le_jets ..)]
    emb.map_map g _ a := by rw [v.jets_map m f (d a), c.down_sup_kernel, c.down_map (o a) (v.jets_le ..)]
    emb.map_comap g _ a := by rw [v.jets_comap m f (d a), c.down_inf_source, c.down_comap (v.K_le_jets ..)]
    emb.rk_eq a := by
      rw [c.rk_down_of_le (o a) (v.K_le_jets ..) (v.jets_le ..), div_eq_iff c.pos.ne', v.rk_jets m f (d a), S.rk_sub_rk_K f, rk_pow]; ring
    countable := T.countable.union c.countable
    const x h := by
      change c.down _ = _
      rw [v.jets_const m f x (d ⟨v.const_le x, h⟩).2, Frame.mark, sup_comm, c.down_sup_kernel, c.down_inf_source, c.down_off h]
    field a h := k.down (v.field_K m E) (v.field_jets m f (d ⟨a, h⟩))
    on a h r := On.mono (c.on_down (v.on_jets m f (d ⟨a, h⟩) r)) (by grind)
    acts_eq a h y := by
      change _ = exc _ (c.down _)
      rw [v.acts_eq m f (d ⟨a, h⟩) (On.mono y (by simp)), c.excess_down_right_eq_div y (o ⟨a, h⟩), sup_eq_left.2 (v.K_le_jets ..), S.rk_sub_rk_K f] }

@[simp] theorem jetEmb_apply (m : T ∈ v.frames) (f : S.Fits T E) (c k) : (v.jetEmb m f c k).emb A = c.down (v.jets T E A) := rfl

variable (e : S.IsCell E)
include e

theorem exists_jetEmb (r : R.Countable) : ∃ (U : _) (_ : v.JetEmb E U), Disjoint U R := by
  obtain ⟨T, m, f, -, d⟩ := v.exists_fits_off r e.1 0
  obtain ⟨c, k, n⟩ := v.rich.exists_cancel (v.field_le_overfield_const (v.field_K m E)) (v.const_space m)
    ((T.K_le ..).lt_of_not_ge fun h => (mul_pos T.unit_pos e.pos).ne' (S.exc_K f _ ▸ excess_eq_zero₂.2 h)) T.countable (T.on_K ..) T.on_space r
  exact ⟨_, v.jetEmb m f c (k.mono v.const_le), Set.disjoint_union_left.2 ⟨d, n⟩⟩

theorem exists_jetEmb_off {μ ν : Type} [Finite μ] [Finite ν] (A : Ω.Sub ι) (B : Ω.Sub κ) (Y : Ω.Sub μ) (Z : Ω.Sub ν) :
    ∃ (U : _) (_ : v.JetEmb E U), On Uᶜ A ∧ On Uᶜ B ∧ On Uᶜ Y ∧ On Uᶜ Z := by
  obtain ⟨R, r, a, b, y, z⟩ := Site.exists_large ((eventually_on A).and <| (eventually_on B).and <| (eventually_on Y).and (eventually_on Z))
  obtain ⟨U, D, d⟩ := v.exists_jetEmb e r
  exact ⟨U, D, On.compl a d, On.compl b d, On.compl y d, On.compl z d⟩

variable (a : v.field A)
include a

theorem acts_le_add (b : v.field B) (Y Z) : v.acts E Y A ≤ exc Y Z + v.acts E Z B + exc B A := by
  obtain ⟨U, D, oA, oB, y, z⟩ := v.exists_jetEmb_off e A B Y Z
  grw [D.acts_eq a oA y, D.acts_eq b oB z, ← D.emb.exc_apply_apply ⟨b, oB⟩ ⟨a, oA⟩, ← excess_triangle₄, ← excess_triangle₄]

theorem acts_mono (b : v.field B) (y : Y ≤ Z) (l : B ≤ A) : v.acts E Y A ≤ v.acts E Z B := by
  simpa [excess_eq_zero₂.2 y, excess_eq_zero₂.2 l] using v.acts_le_add e a b Y Z

theorem abs_acts_sub_le (b : v.field B) (Y Z) : |v.acts E Y A - v.acts E Z B| ≤ dist Y Z + dist A B := by
  rw [abs_le, dist_eq_excess_add_excess, dist_eq_excess_add_excess]; constructor <;> linarith [v.acts_le_add e a b Y Z, v.acts_le_add e b a Z Y, exc_nonneg Y Z, exc_nonneg Z Y,
    exc_nonneg A B, exc_nonneg B A]

theorem continuous_acts : Continuous (v.acts E · A) :=
  (LipschitzWith.mk_one fun Y Z => by simpa [Real.dist_eq] using v.abs_acts_sub_le e a a Y Z).continuous

theorem acts_sup_add_inf (b : v.field B) (Y Z) : v.acts E (Y ⊔ Z) (A ⊔ B) + v.acts E (Y ⊓ Z) (A ⊓ B) ≤ v.acts E Y A + v.acts E Z B := by
  obtain ⟨U, D, oA, oB, y, z⟩ := v.exists_jetEmb_off e A B Y Z
  simp (disch := in_class) only [D.acts_eq, exc]
  rw [D.emb.map_sup ⟨a, oA⟩ ⟨b, oB⟩, D.emb.map_inf ⟨a, oA⟩ ⟨b, oB⟩, sup_sup_sup_comm]
  linarith [rk_sup_add_inf (D.emb A) (D.emb B), rk_sup_add_inf (Y ⊔ D.emb A) (Z ⊔ D.emb B),
    rk_mono (a := Y ⊓ Z ⊔ D.emb A ⊓ D.emb B) (le_inf (sup_le_sup inf_le_left inf_le_left) (sup_le_sup inf_le_right inf_le_right))]

theorem acts_sup_le (Y Z) : v.acts E (Y ⊔ Z) A ≤ v.acts E Y A + v.acts E Z A := by
  have h := v.acts_sup_add_inf e a a Y Z
  rw [sup_idem] at h; exact (le_add_of_nonneg_right (v.acts_nonneg ..)).trans h

theorem acts_const_left (c : v.const Y) : v.acts E Y A = exc Y A := by
  obtain ⟨U, D, oA, -, y, -⟩ := v.exists_jetEmb_off e A A Y Y
  rw [D.acts_eq a oA y, ← D.emb.exc_apply_apply ⟨v.const_le c, y⟩ ⟨a, oA⟩, D.const c y]

omit a in
theorem acts_const_right (c : v.const A) (Y) : v.acts E Y A = exc Y A := by
  obtain ⟨U, D, oA, -, y, -⟩ := v.exists_jetEmb_off e A A Y Y
  rw [D.acts_eq (v.const_le c) oA y, D.const c oA]

theorem acts_bot : v.acts E ⊥ A = 0 := by simp [v.acts_const_left e a (Class.bot _)]

theorem acts_le_rk (Y) : v.acts E Y A ≤ rk Y := by simpa [v.acts_bot e a] using v.acts_le_add e a a Y ⊥

theorem acts_le_excess (c : v.const Z) (l : Y ≤ Z) : v.acts E Y A ≤ exc Z A := v.acts_const_left e a c ▸ v.acts_mono e a a l le_rfl

theorem abs_acts_sub_excess_le (Y) : |v.acts E Y A - exc Y A| ≤ v.acts E A A := by
  obtain ⟨U, D, oA, -, y, -⟩ := v.exists_jetEmb_off e A A Y Y
  rw [D.acts_eq a oA y, D.acts_eq a oA oA, abs_le]
  have r : rk (D.emb A) = _ := D.emb.rk_eq ⟨a, oA⟩
  constructor <;> linarith [excess_triangle₄ Y A (D.emb A), excess_triangle₄ Y (D.emb A) A, excess_swap₂ A (D.emb A)]

theorem acts_perm (g Y) : v.acts E (perm g Y) (perm g A) = v.acts E Y A := by
  obtain ⟨T, m, f, d, y⟩ := (v.fresh_mem.and <| (v.fresh_fits e.1).and <| (v.fresh_dom a).and (v.fresh_off Y)).exists
  have o {X : Ω.Sub ι} (x : On T.sitesᶜ X) : On (g '' T.sites)ᶜ (perm g X) := g.image_compl _ ▸ On.image x g
  rw [v.acts_eq m f d y, v.acts_eq (v.move_mem m g) (f.move g) ⟨v.field.perm_mem g a, o d.2⟩ (o y), v.jets_move m f d, ← (perm g).excess_hom_eq (Y ⊓ _), Hom.map_inf]
  simp

theorem acts_mul (n : v.const N) (c : v.field C) (oY : On R Y) (oA : On R A) (oN : On Rᶜ N) (oC : On Rᶜ C) :
    v.acts E (Y ⊓ N.pow ι) (A ⊔ C.pow ι) = v.acts E Y A * exc N C := by
  refine (eventually_const (f := v.fresh)).1 ?_
  filter_upwards [v.fresh_mem, v.fresh_fits e.1, v.fresh_dom a, v.fresh_dom c, v.fresh_off Y, v.fresh_off N] with T m f a c y t
  rw [v.acts_eq m f a y, v.acts_eq m f (by in_class) (by in_class), v.excess_jets_mul m f a c n y t oY oA oN oC, mul_div_right_comm]

theorem acts_mul_const (c : v.const C) (oY : On R Y) (oA : On R A) (oN : On Rᶜ N) (oC : On Rᶜ C) :
    v.acts E (Y ⊓ N.pow ι) (A ⊔ C.pow ι) = v.acts E Y A * exc N C := by
  obtain ⟨U, D, uA, uC, y, n⟩ := v.exists_jetEmb_off e A C Y N
  have k := v.const_le c
  have o := D.on a uA oA
  rw [D.acts_eq a uA y, D.acts_eq (by in_class) (by in_class) (by in_class), D.emb.map_sup ⟨a, uA⟩ (Class.pow _ ⟨k, uC⟩),
    D.const (Class.pow _ c) (Class.pow _ uC)]
  generalize D.emb A = X at o
  have h : Y ⊓ N.pow ι ⊔ (X ⊔ C.pow ι) = X ⊔ C.pow ι ⊔ (C.pow ι ⊔ (Y ⊔ X) ⊓ (N ⊔ C).pow ι) := by
    rw [inf_pow_sup (by sites) (by sites), sup_inf_pow (Q := N) (by sites) (by sites)]; order
  have i : (X ⊔ C.pow ι) ⊓ (C.pow ι ⊔ (Y ⊔ X) ⊓ (N ⊔ C).pow ι) = C.pow ι ⊔ X ⊓ (N ⊔ C).pow ι := by
    simp only [← sup_inf_assoc_of_le _ (Lin.Sub.pow_mono (κ := ι) (le_sup_right (a := N) (b := C)))]; order
  have r := rk_sup_add_inf (X ⊔ C.pow ι) (C.pow ι ⊔ (Y ⊔ X) ⊓ (N ⊔ C).pow ι)
  rw [← h, i, rk_layer_pow (by sites) (by sites) le_sup_right, rk_layer_pow (by sites) (by sites) le_sup_right] at r
  simp only [exc]; linarith

theorem acts_inf_pow (y : Indep Y Q) (i : Indep A Q) : v.acts E (Y ⊓ Q.pow ι) A = v.acts E Y A * rk Q := by
  obtain ⟨R, y, q⟩ := y
  obtain ⟨R', i, q'⟩ := i
  simpa using v.acts_mul_const e a (C := ⊥) (N := Q) (Class.bot _) (On.inl y) (On.inr i) (by sites) (Class.bot _)

theorem acts_relImage_le {Θ : Ω.Sub (ι ⊕ κ)} (c : v.const Θ) (Y) : v.acts E (Θ.relImage Y) (Θ.relImage A) ≤ v.acts E Y A := by
  obtain ⟨U, D, oA, t, y, -⟩ := v.exists_jetEmb_off e A Θ Y Y
  grw [D.acts_eq a oA y, D.acts_eq (Class.relImage _ (v.const_le c) a) (Class.relImage _ t oA) (Class.relImage _ t y),
    D.emb.map_relImage ⟨v.const_le c, t⟩ ⟨a, oA⟩, D.const c t, GaussianFoundations.exc_relImage_le₂, excess_self₃, zero_add]

omit [IsRich Ω] e a in
theorem _root_.SteinbergRankThree.IsEnergyMinimisingPair.excess_preimage_eq_excess_image₃ (f : Ω.Map κ ι) (Y) (A : Ω.Sub ι) : exc Y (f.preimage A) = exc (f.image Y) A := by
  have h := f.rk_exact (Y ⊓ f.preimage A)
  rw [f.image_inf_preimage, inf_assoc, ← f.preimage_inf, inf_bot_eq] at h
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; linarith [f.rk_exact Y]

theorem acts_preimage {f : Ω.Map κ ι} (c : v.const f.graph) (Y) : v.acts E Y (f.preimage A) = v.acts E (f.image Y) A := by
  obtain ⟨U, D, oA, t, y, -⟩ := v.exists_jetEmb_off e A f.graph Y Y
  rw [D.acts_eq a oA (Class.HasMap.image t y), ← IsEnergyMinimisingPair.excess_preimage_eq_excess_image₃, Lin.Map.preimage,
    D.acts_eq (Class.relPreimage _ (v.const_le c) a) (Class.relPreimage _ t oA) y, D.emb.map_relPreimage ⟨v.const_le c, t⟩ ⟨a, oA⟩, D.const c t]
  rfl

theorem acts_comap (f : Mat κ ι) (Y) : v.acts E Y (A.comap f) = v.acts E (Y.map f) A := by
  simpa using v.acts_preimage e a (Class.HasMap.ofMat f) Y

theorem acts_prod {B : Ω.Sub κ} (b : v.field B) (Y Z) : v.acts E (Y.prod Z) (A.prod B) = v.acts E Y A + v.acts E Z B := by
  obtain ⟨U, D, oA, oB, y, z⟩ := v.exists_jetEmb_off e A B Y Z
  simp (disch := in_class) only [D.acts_eq]
  rw [D.emb.map_prod ⟨a, oA⟩ ⟨b, oB⟩, excess_prod₂]

end SteinbergRankThree.Surface.Var

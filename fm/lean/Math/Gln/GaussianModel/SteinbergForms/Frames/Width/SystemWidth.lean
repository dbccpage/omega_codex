import Gln.GaussianModel.SteinbergForms.Frames.Width.Petridis
import Gln.GaussianModel.SteinbergForms.Frames.Shadows.Basic
import Gln.GaussianModel.SteinbergForms.Variety.Stars
import Gln.GaussianModel.SteinbergForms.Variety.Sections

namespace SteinbergForms.Variety.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Cell

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P : Type} [MulAction G P] {S : Variety Ω G P} {v : S.Var}
  {T : Frame Ω G P} {α : Cell G} {X Y : Sys Ω} {A : Ω.Sub Unit} {ε δ a b : ℝ}

variable (v) in
structure Within (ε a : ℝ) (X : Sys Ω) : Prop where
  «over» : X.Over v.const v.field
  covers : ∃ Y, v.HasWidth Y (fun _ => a) ∧ Sys.Covers v.const ε Y X

variable (v) in
def Absorbs (ε : ℝ) (T : Frame Ω G P) (X : Sys Ω) : Prop :=
  ∀ᶠ α : Cell G in G.thin, (v.pad T α * X).hull v.const (2 * (G.vol T.width / α.area)) ≤ (1 + ε) * (G.vol T.width / α.area)

namespace Within
omit [IsRich Ω]

theorem one : v.Within 0 0 1 := ⟨.one, 1, .one, .refl _ _⟩

variable (h : v.Within ε a X)
include h

theorem nonneg : 0 ≤ a := let ⟨_, w, _⟩ := h.covers; w.nonneg 0

theorem mono (e : ε ≤ δ) (l : a ≤ b) : v.Within δ b X := let ⟨Y, w, c⟩ := h.covers; ⟨h.over, Y, w.mono fun _ => l, c.mono e⟩

theorem of_covers (y : Y.Over v.const v.field) (k : Sys.Covers v.const δ X Y) : v.Within (ε + δ) a Y :=
  let ⟨Z, w, c⟩ := h.covers; ⟨y, Z, w, c.trans k⟩

theorem of_into (y : Y.Over v.const v.field) (k : Into v.const δ Y X) : v.Within (ε + δ) a Y := h.of_covers y (k.covers v.rich y h.over)

theorem mul (k : v.Within δ b Y) : v.Within (ε + δ) (a + b) (X * Y) :=
  let ⟨_, w, c⟩ := h.covers; let ⟨_, w', c'⟩ := k.covers; ⟨h.over.mul k.over, _, w.mul w', c.mul c' w'.over h.over⟩

theorem pow (n : ℕ) : v.Within (n * ε) (n * a) (X ^ n) := by
  induction n with
  | zero => simpa using one
  | succ n i => simpa [_root_.pow_succ, add_mul] using i.mul h

theorem absorbs (m : T ∈ v.frames) (c : b ∈ Set.Icc 0 1) (wide : ∀ i, a ≤ b * T.width i) (l : 2 ^ (2 * G.m) * b + 2 * ε < δ) : v.Absorbs δ T X := by
  obtain ⟨Y, w, covers⟩ := h.covers
  have p := G.vol_pos T.width_pos
  obtain ⟨η, e, small⟩ := exists_pos_mul_lt (mul_pos (sub_pos.2 l) p) (1 + 2 * G.vol T.width)
  have pow (n : ℕ) : (1 + b) ^ n + b ≤ 1 + 2 ^ n * b := by
    induction n with
    | zero => simp
    | succ n i => rw [_root_.pow_succ, _root_.pow_succ]; nlinarith [pow_le_pow_left₀ (a := 1 + b) (b := 2) (by linarith [c.1]) (by linarith [c.2]) n, c.1]
  have vol : G.vol (T.width + fun _ => a) ≤ (1 + 2 ^ (2 * G.m) * b) * G.vol T.width :=
    (G.vol_mono (b := (1 + b) • T.width) (add_nonneg T.width_pos.le w.nonneg) fun i => by simp; linarith [wide i]).trans
      (by rw [G.vol_smul]; gcongr; linarith [pow (2 * G.m), c.1])
  filter_upwards [w.hull_le T.width_pos e, S.thin_fits (v.subset m), Cell.thin_ne_zero] with α k f z
  have q := area_pos.2 z
  replace k := k T m rfl (2 * G.vol T.width) (by positivity)
  grw [(covers.mul_left (v.over_pad m f z)).hull_le (by positivity), ← mul_div_assoc]
  linear_combination (norm := (apply le_of_eq; field)) (k + vol + small.le) / α.area

end Within

omit [IsRich Ω] in
theorem thin_full (m : T ∈ v.frames) (p : 0 < δ) : ∀ᶠ β : Cell G in G.thin,
    (1 - δ) * (G.vol T.width / β.area) ≤ (v.pad T β).hull v.const (G.vol T.width / β.area) := by
  filter_upwards [v.le_hull_pad m (mul_pos p (G.vol_pos T.width_pos)), Cell.thin_ne_zero] with β h n
  rw [← mul_div_assoc, div_le_iff₀ (area_pos.2 n)]; linarith

omit [IsRich Ω] in
theorem Absorbs.covers (h : v.Absorbs (ε ^ 2) T X) (m : T ∈ v.frames) (x : X.Over v.const v.field) (e : 0 < ε) (l : ε ≤ 1) :
    ∀ᶠ α in G.thin, Sys.Covers v.const (6 * ε) (v.pad T α) X := by
  filter_upwards [h, thin_full m (pow_pos e 2), S.thin_fits (v.subset m), Cell.thin_ne_zero] with α hi lo f z
  have := area_pos.2 z
  exact covers_of_absorbs v.rich (v.over_pad m f z) x e l (by rw [v.size_pad, v.rank_pad f]; field) lo hi

omit [IsRich Ω] in
theorem Absorbs.within (h : v.Absorbs (ε ^ 2) T X) (m : T ∈ v.frames) (x : X.Over v.const v.field) (e : 0 < ε) (l : ε ≤ 1)
    (w : T.width = fun _ => a) : v.Within (6 * ε) (3 * a) X :=
  let ⟨_, c, f, z⟩ := ((h.covers m x e l).and ((S.thin_fits (v.subset m)).and Cell.thin_ne_zero)).exists
  ⟨x, _, (v.width_pad' m f z).mono (by rw [w]; rfl), c⟩

omit [IsRich Ω] in
theorem thin_share (m : T ∈ v.frames) (e : 0 < ε) : ∀ᶠ α : Cell G in G.thin, ∀ B, v.const B → exc T.space B ≤ 2 * ε * rk T.space →
    (1 - 3 * ε) * (T.unit * α.area) ≤ exc B (T.K v.pt α) := by
  filter_upwards [thin_full m e, S.thin_fits (v.subset m), Cell.thin_ne_zero] with α lo f z B b large
  have := area_pos.2 z; have := T.unit_pos; have := G.vol_pos T.width_pos
  rw [pad, Sys.hull_sys, S.exc_K f, le_div_iff₀ (by positivity)] at lo
  grw [rawHull_le_add_excess (by positivity) _ B, unnormalisedHull_le_mul b (by positivity), large, T.rk_space] at lo
  linear_combination (norm := (apply le_of_eq; field)) lo * (α.area / G.vol T.width)

omit [IsRich Ω] in
theorem Absorbs.petridis {N R} (h : v.Absorbs (ε ^ 2) T (sys N A)) (m : T ∈ v.frames) (x : (sys N A).Over v.const v.field) (e : 0 < ε) (l : ε ≤ 1)
    (oN : On R N) (oA : On R A) (d : Disjoint T.sites R) : ∀ᶠ α : Cell G in G.thin, ∃ B Z, v.const B ∧ v.const Z ∧ B ≤ T.space ∧ On T.sites B ∧
      On (R ∪ T.sites) Z ∧ Petridis R ((1 + ε) * exc N A) B N Z ∧ exc T.space B ≤ 2 * ε * rk T.space ∧
        exc Z (T.K v.pt α ⊔ A) ≤ 2 * ε * (T.unit * α.area * exc N A) := by
  filter_upwards [h, thin_full m (pow_pos e 2), S.thin_fits (v.subset m), Cell.thin_ne_zero] with α hi lo f z
  have ⟨n, _, p⟩ := Sys.over_sys.1 x
  have := area_pos.2 z; have := T.unit_pos; have := G.vol_pos T.width_pos
  rw [pad, Sys.hull_sys, S.exc_K f, le_div_iff₀ (by positivity)] at lo
  rw [Sys.hull_eq_div, Sys.rank_mul, v.rank_pad f, Sys.rank_sys, div_le_iff₀ (by positivity)] at hi
  obtain ⟨B, Z, b, z, le, h, large, small, o⟩ := exists_petridis v.rich (v.const_space m) n oN oA (On.compl T.on_space d.symm)
    (On.compl (T.on_K v.pt α) d.symm) (by positivity) e p (lo.trans_eq' (by rw [T.rk_space]; field)) (hi.trans_eq (by rw [T.rk_space]; field))
  replace o := o _ T.on_space (T.on_K ..)
  refine ⟨B, Z, b, z, le, o.1, o.2, h, large, ?_⟩
  rw [T.rk_space] at small
  linear_combination (norm := (apply le_of_eq; field)) small * (α.area / G.vol T.width) + 2 * ε * (T.unit * α.area * exc N A) * l

omit [IsRich Ω] in
variable (v) in
theorem exists_absorbs (e : 0 < ε) : ∃ δ > 0, ∃ C > 0, ∀ {a X T}, v.Within δ a X → T ∈ v.frames → (∀ i, C * a ≤ T.width i) → v.Absorbs ε T X := by
  obtain ⟨b, p, l⟩ := exists_pos_mul_lt (half_pos e) (2 ^ (2 * G.m))
  have q := lt_min p one_pos
  exact ⟨ε / 4, by positivity, _, inv_pos.2 q, fun h m w => h.absorbs m ⟨q.le, min_le_right ..⟩ (fun i => (inv_mul_le_iff₀ q).1 (w i))
    (by grw [min_le_left]; linarith)⟩

end SteinbergForms.Variety.Var

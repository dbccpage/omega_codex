import Gln.GaussianModel.SteinbergRankThree.Separation.Contacts.RegularValues
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.ReducedTests

noncomputable section
namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Maass Divisor Filter Topology RankTwoForms RankTwoForms.ValuedField

variable {Ω L : Lin} [Tensor Ω] [Complete Ω] [Tensor L] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var}
  {X Y Z W : Ω.Sub Unit} {T T' : Frame Ω G P} {ψ φ : Profile G} {I : Type*}

namespace Surface

variable (S) in
structure Laws where
  V : Set G
  C : ℝ
  isOpen : IsOpen V
  one_mem : 1 ∈ V
  inv_mem {u} : u⁻¹ ∈ V → u ∈ V
  subset : V ⊆ S.nhd
  le : S.bound ≤ C
  outer : Set G
  inner : V ⊆ outer
  ideals : Frame.Ideals S.frames outer C

theorem Ideals.nonempty_laws (h : S.Ideals) : Nonempty S.Laws := by
  obtain ⟨V, n, C, h⟩ := h
  obtain ⟨O, l, o, m⟩ := mem_nhds_iff.1 (inter_mem n S.nhd_mem)
  exact ⟨O ∩ O⁻¹, max C S.bound, o.inter o.inv, by simpa, by simp +contextual, fun _ k => (l k.1).2, le_max_right .., V, fun _ k => (l k.1).1,
    h.disjoint, fun a b c d e => h.triangle a b c d ⟨e.mem, fun T m => le_trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (add_nonneg (add_nonneg (by simp) (by simp)) (by simp))) (e.wide T m), e.sites⟩, h.mul_le, h.le_mul⟩

namespace Laws
variable (R : S.Laws)

theorem pos : 0 < R.C := S.bound_pos.trans_le R.le

theorem nhds : R.V ∈ 𝓝 1 := R.isOpen.mem_nhds R.one_mem

structure Fits (T : Frame Ω G P) (ψ : Profile G) : Prop where
  small : tsupport ψ ⊆ R.V
  wide : 9 * R.C * ψ.peak ≤ T.width

variable {R}

theorem Fits.mono (f : R.Fits T ψ) (l : φ ≤ ψ) : R.Fits T φ :=
  ⟨(tsupport_subset l).trans f.small, le_trans (by have := R.pos; gcongr) f.wide⟩

theorem Fits.lower (f : R.Fits T ψ) (δ) : R.Fits T (ψ.lower δ) := f.mono (lower_le_self ψ δ)

theorem Fits.fits (f : R.Fits T ψ) (m : T ∈ v.frames) : S.Fits T ψ :=
  ⟨v.subset m, f.small.trans R.subset, le_trans (mul_le_mul_of_nonneg_right (by linarith [R.le, R.pos]) ψ.peak_nonneg) f.wide⟩

end Laws

namespace Var

variable (v) in
def huge : Filter (Frame Ω G P) :=
  .mk {s | ∃ (w : ℝ) (Z : Set Site), Z.Countable ∧ ∀ T ∈ v.frames, w ≤ T.width → Disjoint Z T.sites → T ∈ s} ⟨0, ∅, by simp⟩
    (fun ⟨w, Z, c, h⟩ l => ⟨w, Z, c, fun T a b d => l (h T a b d)⟩)
    (fun ⟨w, Z, c, h⟩ ⟨w', Z', c', h'⟩ => ⟨max w w', Z ∪ Z', c.union c', by simp +contextual [h, h']⟩)

variable (v) in
def cells : Filter (Frame Ω G P × Profile G) := v.huge ×ˢ thin G

instance : v.cells.NeBot := prod_neBot.2 ⟨forall_mem_nonempty_iff_neBot.1 fun _ ⟨w, _, c, h⟩ =>
  let ⟨T, m, e, d⟩ := v.exists_frame_off (w := max w 1) c (by simp); ⟨T, h T m (by simp [e]) d.symm⟩, inferInstance⟩

variable (v)

theorem cells_thin {p : Profile G → Prop} (h : ∀ᶠ a in thin G, p a) : ∀ᶠ c in v.cells, p c.2 := h.prod_inr _

structure IsCell (w : ℝ) (Z : Set Site) (c : Frame Ω G P × Profile G) : Prop where
  mem : c.1 ∈ v.frames
  wide : w ≤ c.1.width
  off : Disjoint Z c.1.sites
  fits : S.Fits c.1 c.2
  ne : c.2 ≠ 0

theorem isCell (w : ℝ) {Z : Set Site} (c : Z.Countable) : ∀ᶠ c in v.cells, v.IsCell w Z c := by
  have : ∀ᶠ c in v.cells, c.1 ∈ v.frames ∧ max w S.bound ≤ c.1.width ∧ Disjoint Z c.1.sites :=
    Eventually.prod_inl (la := v.huge) (p := fun T : Frame Ω G P => T ∈ v.frames ∧ max w S.bound ≤ T.width ∧ Disjoint Z T.sites) ⟨_, Z, c, fun _ a b c => ⟨a, b, c⟩⟩ _
  filter_upwards [this, v.cells_thin thin_ne_zero, v.cells_thin (thin_support S.nhd_mem), v.cells_thin (thin_le one_pos)] with c ⟨m, l, d⟩ n s p
  exact ⟨m, (max_le_iff.1 l).1, d, ⟨v.subset m, s, (mul_le_of_le_one_right S.bound_pos.le (peak_le.2 p)).trans (max_le_iff.1 l).2⟩, n⟩

theorem tendsto_cells (g : G) : Tendsto (fun c : Frame Ω G P × Profile G => (c.1.translate g, g⁻¹ • c.2.about g)) v.cells v.cells := by
  refine Tendsto.prodMap (f := (Frame.translate · g)) (g := fun a : Profile G => g⁻¹ • a.about g)
    (fun s ⟨w, Z, c, h⟩ => ⟨w, Z, c, fun T m => h _ (v.translate_mem m g)⟩) fun s m => ?_
  obtain ⟨V, n, δ, p, h⟩ := eventually_thin.1 m
  refine eventually_thin.2 ⟨(fun u => g⁻¹ * u * g) ⁻¹' V, ContinuousAt.preimage_mem_nhds (by fun_prop) (by simpa), δ, p, fun a z s l =>
    h _ (area_pos.1 (by simpa using area_pos.2 z)) (fun u k => ?_) (by simp [l])⟩
  simpa [mul_assoc] using @s (g * u * g⁻¹) (by simpa using k)

variable {v}

theorem IsCell.regular {w Z c} (h : v.IsCell w Z c) : c.1.K v.pt c.2 ∈ v.regular := regular_K h.mem h.fits

theorem IsValue.D_le {x : Ω.Sub Unit → L.Sub Unit} (h : v.IsValue x) {A B} (c : v.const (T.D T' ψ)) (a : T.K v.pt A ∈ v.regular)
    (b : T'.K v.pt B ∈ v.regular) (d : Disjoint T.sites T'.sites) (i : InGraphs ψ A B) : x (T.D T' ψ) ≤ x (T.K v.pt A) ⊔ x (T'.K v.pt B) :=
  h.le_sup_of_indep a b (.inl c) (Frame.indep_K d ..) ((T.D_le_box T' v.pt i).trans (sup_le_sup inf_le_left inf_le_right))

theorem IsValue.excess_kernel_of_isValue {x : Ω.Sub Unit → L.Sub Unit} (h : v.IsValue x) (m : T ∈ v.frames) (f : S.Fits T ψ) :
    exc (x T.space) (x (T.K v.pt ψ)) = T.unit * ψ.area := by
  rw [excess_of_ge₂ (h.mono (regular_K m f) (regular_space m) (by simp)), h.rk_eq (regular_K m f), h.rk_eq (regular_space m), ← excess_of_ge₂ (by simp), S.exc_K f]

variable (v) in
structure IsExact (x : Ω.Sub Unit → L.Sub Unit) : Prop extends v.IsValue x where
  le_rk {X Y : Ω.Sub Unit} : v.const X → v.const Y → rk (X ⊔ Y) ≤ rk (x X ⊔ x Y)

namespace IsExact
variable {x : Ω.Sub Unit → L.Sub Unit} (h : v.IsExact x)
include h

theorem map_sup (a : v.const X) (b : v.const Y) : x (X ⊔ Y) = x X ⊔ x Y := have c := regular_const (v.const.sup a b)
  (eq_of_le_of_rk_le (sup_le (h.mono (.inl a) c le_sup_left) (h.mono (.inl b) c le_sup_right)) (h.rk_eq c ▸ h.le_rk a b)).symm

theorem map_inf (a : v.const X) (b : v.const Y) : x (X ⊓ Y) = x X ⊓ x Y := have c := regular_const (v.const.inf a b)
  eq_of_le_of_rk_le (le_inf (h.mono c (.inl a) inf_le_left) (h.mono c (.inl b) inf_le_right)) (by
    linarith [h.rk_eq c, h.rk_eq (.inl a), h.rk_eq (.inl b), h.le_rk a b, rk_sup_add_inf X Y, rk_sup_add_inf (x X) (x Y)])

theorem map_finsetSup {X : I → Ω.Sub Unit} (c : ∀ i, v.const (X i)) (s : Finset I) : x (s.sup X) = s.sup fun i => x (X i) := by
  induction s using Finset.cons_induction with
  | empty => exact rk_eq_zero.1 ((h.rk_eq (.inl v.const.bot)).trans rk_bot)
  | cons i s _ e => rw [Finset.sup_cons, Finset.sup_cons, h.map_sup (c i) (v.const.finsetSup fun i _ => c i), e]

theorem map_finsetInf {X : I → Ω.Sub Unit} (c : ∀ i, v.const (X i)) (s : Finset I) : x (s.inf X) = s.inf fun i => x (X i) := by
  induction s using Finset.cons_induction with
  | empty => exact eq_of_le_of_rk_le le_top (by simp [h.rk_eq (.inl v.const.top)])
  | cons i s _ e => rw [Finset.inf_cons, Finset.inf_cons, h.map_inf (c i) (v.const.finsetInf fun i _ => c i), e]

end IsExact

variable (v) in
structure Pair where
  L : Lin
  [tensor : Tensor L]
  [valued : ValuedField L]
  x : Ω.Sub Unit → L.Sub Unit
  y : Ω.Sub Unit → L.Sub Unit
  left : v.IsValue x
  right : v.IsValue y
  const {X : Ω.Sub Unit} : v.const X → x X = y X
  le_rk {X Y : Ω.Sub Unit} : v.const X → v.const Y → rk (X ⊔ Y) ≤ rk (red (x X) ⊔ red (x Y))

namespace Pair
attribute [instance] tensor valued
variable (p : v.Pair)

theorem reduced : v.IsExact fun X => red (p.x X) := ⟨p.left.point red, p.le_rk⟩

theorem isExact : v.IsExact p.x := ⟨p.left, fun a b => (p.le_rk a b).trans (red.rk_sup_le ..)⟩

theorem lat_sup (a : v.const X) (b : v.const Y) : lat (p.x (X ⊔ Y)) = lat (p.x X) ⊔ lat (p.x Y) := by
  have := p.reduced.map_sup a b
  rw [p.isExact.map_sup a b] at this ⊢; exact ValuedField.lat_sup this

theorem lat_le {W'} (l : X ⊓ Y ≤ Z ⊔ (W ⊔ W')) (a : v.const X) (b : v.const Y) (c : v.const Z) (d : v.const W) (e : v.const W') :
    lat (p.x X) ⊓ lat (p.x Y) ≤ lat (p.x Z) ⊔ (lat (p.x W) ⊔ lat (p.y W')) := by
  rw [← p.const e, ← p.lat_sup d e, ← p.lat_sup c (v.const.sup d e), ← lat_inf, ← p.isExact.map_inf a b]
  exact lat_mono (p.left.mono (.inl (v.const.inf a b)) (.inl (v.const.sup c (v.const.sup d e))) l)

abbrev translate [IsRich Ω] (g h : G) : v.Pair where
  L := p.L
  x X := p.x (v.act g X)
  y X := p.y (v.act h X)
  left := p.left.act g
  right := p.right.act h
  const c := by rw [v.act_const g c, v.act_const h c, p.const c]
  le_rk a b := by rw [v.act_const g a, v.act_const g b]; exact p.le_rk a b

abbrev diag : v.Pair := { p with y := p.x, right := p.left, const _ := rfl }

end Pair
end Var
end Surface
end SteinbergRankThree

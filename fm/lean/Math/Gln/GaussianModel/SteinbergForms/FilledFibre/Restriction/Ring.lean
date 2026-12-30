import Gln.GaussianModel.SteinbergForms.FilledFibre.Restriction.LimitBounds
import Gln.GaussianModel.SteinbergForms.FilledFibre.Forms.Main

noncomputable section
namespace SteinbergForms.Filling.Stokes
open GaussianFoundations hiding deg
open Maass RankTwoForms ValuedField Filter Topology MeasureTheory MulOpposite Set
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop (Deep IsProj power)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Setting Pt)
open Limit (Common Level Levels Outline)
open scoped Pointwise NNReal MatrixGroups
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G I O : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L : Setting K (m + 1) Γ G} [IsTopologicalGroup G] [WeaklyLocallyCompactSpace G] [SigmaCompactSpace G] {C : Common L} {𝒰 : Ultrafilter I} {out : I → O}
  {A : Leaf.Annulus} {ι : Type} {Z : Levels C 𝒰 out} {W : Walls m} {D E F : Divisor (m + 1)} {u v : I → Bop K} {a c : I → G × Pt (m + 1) → Bop K}
open Limit (Null Trim)

variable (R : Z.Orders) {y : O → Leaf.Roots SteinbergRankThree.Half.Cl} (e : ∀ o, (Z.outline o).area.centre = Leaf.Roots.up (y o)) (V : ValuedPow 𝒰 1 K) [IsScaled V] [m.AtLeastTwo]

local notation "𝕐" => Tower.Twigs.fibre V (Levels.Orders.twigs R e)

theorem lattice_of_length {f} (h : (𝕐).Integral 0 f) (o : Off (C.room 4) f) (l : (𝕐).gauss.length 0 1 f = 1) : ∀ᶠ x in Z.stages.large V, (f x).lattice = ball 0 := by
  obtain ⟨p, u, -, q, mq, oq, eq⟩ := Source.exists_fraction ((R.twigs e).ore V) (C.countable 4) h.mem o
  obtain ⟨a, ra, -, ea, d⟩ := (R.twigs e).exists_rep V (v := (1, 0)) ⟨mq, by
    filter_upwards [h.le, u.lattice_eq eq] with x h k; simpa [← Bop.norm_eq_of_lattice k, Frames.List.weight] using h⟩ (C.countable 4) .rfl oq
  obtain ⟨w, U, s⟩ := (R.twigs e).exists_unit V (A := Unit) (fun _ => ra) fun _ => d
  obtain ⟨s, F, es⟩ := s ()
  have k : ∀ᶠ x in Z.stages.large V, (f x).lattice = (limFun V s x).lattice := by
    filter_upwards [u.lattice_eq eq, ((R.twigs e).unital V U).lattice_eq (es.filter_mono inf_le_left), ea] with x a b c using a.trans ((congrArg _ c).trans b)
  have B : ∀ᶠ x in Z.stages.proper, Deep 0 (limFun V s x) := by simpa [RegularFormGerms.weight] using (R.twigs e).deep_limFun V F
  have r := (R.twigs e).mem F
  filter_upwards [k, Z.stages.unit_large V ⟨r, B, Z.stages.lenIn_unit V (v := (1, 0)) r B ((Z.stages.lenIn_value V _ (Z.stages.fine r) 0 1).trans
    (.trans (Weight.congr_ae _ ((k.filter_mono (Z.stages.ae_le_large V _)).mono fun _ e => by simp only [lenIn, e])) l))⟩] with x using .trans

namespace Region.Holds
variable {X : Region L} (H : X.Holds Z) (ruled : X.Z.Ruled R.back)

structure IsLimit (ρ : X.Restriction 𝕐) : Prop where
  incl (a : X.forms) : ρ.res (X.incl a) =ᶠ[(𝕐).large] H.lim V a
  rep {S} {c : S.Countable} {φ b} : b ∈ X.ge c φ → ∃ f ∈ (𝕐).ringOff (C.room 4 ∪ S), f =ᶠ[(𝕐).large] ρ.res b ∧
    ∃ q : X.forms, X.AnnulusValuationGe q.1 φ ∧ ∀ᶠ x in (𝕐).large, (f x).lattice = (H.lim V q x).lattice

include ruled

theorem exists_restriction (unit : ∀ p ∈ X.units ∅, (𝕐).gauss.length 0 1 (H.lim V p) = 1) : ∃ ρ, H.IsLimit R e V ρ := by
  classical
  have held := H.isInvariantFormSequence_seq R e V ruled; have fine (a) := H.under.fine (held a).1
  have inv {S p} (h : p ∈ X.units S) := have i := H.integral R e V ruled (W := coords m) (zero_mem _) (.inr ⟨0, zero_mem _, le_rfl, h.2.1.mono fun _ => by simp⟩)
    have l := lattice_of_length R e V i (H.off_sites V p) (unit p (X.units_anti (empty_subset _) h))
    And.intro l (Forms.IsFraction.exists_inverse i.mem l)
  let τ : X.forms →+* (𝕐).germs (C.room 4) := .mk' ⟨⟨fun a => ⟨H.lim V a, _, ⟨(held a).mem, H.off_sites V a⟩, rfl⟩,
    Subtype.ext (Germ.coe_eq.2 (.of_forall fun _ => by simp [limFun]))⟩, fun a b => Subtype.ext (Germ.coe_eq.2 (Z.stages.limFun_mul V (fine a) (fine b)).symm)⟩
    fun a b => Subtype.ext (Germ.coe_eq.2 (Z.stages.limFun_add V (fine a) (fine b)).symm)
  obtain ⟨φ, hφ⟩ := X.exists_lift τ (fun a z => Subtype.ext <| Germ.coe_eq.2 <| eventually_of_mem (Z.stages.pts_large V _) fun x i => norm_le_zero_iff.1 <|
      Bop.norm_le_of_forall le_rfl fun t _ => Bop.deep_iff.1 (H.deep_lim R e V ruled (z fun _ => t) (H.under.points_subset i) fun _ l => .of_forall fun _ => l.le)) fun p h => by
    obtain ⟨l, b, i, o, r, -⟩ := inv h
    refine isUnit_iff_exists.2 ⟨⟨b, b, ⟨⟨0, i⟩, o _ (H.off_sites V p)⟩, rfl⟩, Subtype.ext (Germ.coe_eq.2 r), Subtype.ext (Germ.coe_eq.2 ?_)⟩
    filter_upwards [l, r] with x l r
    obtain ⟨w, -, -, k⟩ := Bop.exists_inverse_of_lattice l
    exact left_inv_eq_right_inv k r ▸ k
  choose res mem eq using fun b => (φ b).2
  replace eq (b) : (res b : (𝕐).Germ) = φ b := eq b
  have incl (a) : res (X.incl a) =ᶠ[(𝕐).large] H.lim V a := Germ.coe_eq.1 ((eq _).trans (congrArg _ (hφ a)))
  have mul (a b) : res (a * b) =ᶠ[(𝕐).large] res a * res b := Germ.coe_eq.1 (by simp [eq])
  have rep {S} {c : S.Countable} {ψ b} (h : b ∈ X.ge c ψ) : ∃ f ∈ (𝕐).ringOff (C.room 4 ∪ S), f =ᶠ[(𝕐).large] res b ∧
      ∃ q : X.forms, X.AnnulusValuationGe q.1 ψ ∧ ∀ᶠ x in (𝕐).large, (f x).lattice = (H.lim V q x).lattice := by
    obtain ⟨p, u, q, g, k⟩ := h
    obtain ⟨-, w, i, o, r, l⟩ := inv u
    refine ⟨H.lim V q * w, mul_mem ⟨(held q).mem, H.off_lim V g.1⟩ ⟨⟨0, i⟩, o _ (H.off_lim V u.1)⟩, ?_, q, g.2, l.mono fun _ l => Bop.lattice_mul_unit l _⟩
    filter_upwards [k ▸ mul b (X.incl p), incl p, incl q, r] with x a b c (r : _ * _ = (1 : Bop V.K))
    rw [Pi.mul_apply, ← c, a, Pi.mul_apply, b, mul_assoc, r, mul_one]
  refine ⟨⟨res, Germ.coe_eq.1 (by simp [eq]), fun _ _ => Germ.coe_eq.1 (by simp [eq]), mul, fun t => (incl _).trans (.of_forall fun _ => lim_power V t), fun {D a} p h => ?_,
    (mem · |>.2)⟩, incl, rep⟩
  let W : Walls m := coords m ∪ D.support.image fun l => (l.side, l.form)
  have f : Fence W := ⟨Finset.subset_union_left, Finset.forall_mem_union.2 ⟨Fence.norm_eq, Finset.forall_mem_image.2 p⟩⟩
  have pd : D ∈ poles W := fun l i => Finset.mem_union_right _ (Finset.mem_image_of_mem _ i)
  obtain ⟨E, pe, l, h⟩ : ∃ E ∈ poles W, E ≤ D ∧ a ∈ X.ge countable_empty (low ·.2 E) :=
    (exists_toric h).elim (fun z => ⟨D, pd, le_rfl, z ▸ zero_mem _⟩) (.imp fun _ => .imp_left (poles_mono f.subset ·))
  obtain ⟨f, -, k, q, g, r⟩ := rep h
  exact H.exists_integral R e V ruled (C.countable 4) g pe pd l (mem a).1 (mem a).2 (by filter_upwards [k, r] with x k r using (congrArg _ k.symm).trans (Bop.norm_eq_of_lattice r))

variable {R e V H} {ρ : X.Restriction ((R.twigs e).fibre V)} {S : Set Site} {c : S.Countable} {b : X.B}

theorem IsLimit.mem_sec (h : H.IsLimit R e V ρ) (pe : E ∈ poles (coords m)) (k : b ∈ X.ge c (low ·.2 E)) : ↑(ρ.res b) ∈ ((R.twigs e).fibre V).sec (C.room 4 ∪ S) E :=
  let ⟨f, i, eq, _, g, l⟩ := h.rep k
  ⟨f, H.exists_integral R e V ruled ((C.countable 4).union c) g pe pe le_rfl i.1 i.2 (l.mono fun _ => Bop.norm_eq_of_lattice), i.2, Germ.coe_eq.2 eq⟩

omit ruled in
theorem IsLimit.mem_germs {φ} (h : H.IsLimit R e V ρ) (k : b ∈ X.ge c φ) : ↑(ρ.res b) ∈ ((R.twigs e).fibre V).germs (C.room 4 ∪ S) :=
  let ⟨f, i, eq, _⟩ := h.rep k; ⟨f, i, Germ.coe_eq.2 eq⟩

theorem IsLimit.deep {φ} (h : H.IsLimit R e V ρ) (k : b ∈ X.ge c φ) : ∀ᶠ x in Z.stages.large V, ∀ t, (∀ᶠ i in 𝒰, t ≤ φ (R.back.rep (x i))) → Deep t (ρ.res b x) := by
  obtain ⟨f, -, eq, q, g, l⟩ := h.rep k
  filter_upwards [eq, l, Z.stages.pts_large V (wallsOf (coords m))] with x eq l i t k
  exact eq ▸ Bop.deep_iff.2 (l.trans_le (Bop.deep_iff.1 (H.deep_lim R e V ruled g (H.under.points_subset i) fun _ l => k.mono fun _ => l.le.trans)))

end Region.Holds
end SteinbergForms.Filling.Stokes

import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.LiftEstimates.EulerCharacteristic
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.LiftEstimates.SmallSupport
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.LiftEstimates.BallEstimates

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Products.Rough

open CategoryTheory Limits GaussianFoundations.Laurent QuaternionForms RamanujanBound RamanujanBound.Axes Finset Filter Topology FormsAsCovers.Summit.Transport
open Transport.Frame (rowsOf irreg IsSharp)
open FormsAsCovers.Shear (tw)
open Grand (PolyFun)
open Grand.Limit (Divisors IsConvex)
open First (mat mat_apply entries mat_entries entries_mat mat_comp range_mat limAll limAll_mat limAll_comp copied subspaceCopy_mono subspaceCopy_le_of_excess_eq_zero subspaceCopy_range exists_le_range_excess_eq_zero subspaceCopy_map
  subspaceCopy_bot subspaceCopy_sup length_subspaceCopy excess_subspaceCopy subspaceCopy_subspaceCopy)
open Spans (Slide)

variable {P κ ι α β : Type} [Divisors P] {d m n R : ℕ} {X : Summit.Model P d} {Y Y₁ Y' : X.Over} {H : (convex P).Convex} {M : Y.Mod H} {M₁ : Y₁.Mod H} {M' : Y'.Mod H} {w δ ε : ℝ}
  {a b c h s t : Deg H} [Fintype κ] [Fintype ι] [Fintype α] [Fintype β]

variable {𝔸 𝔹 : Axes (Y.all.deg H) d}

theorem sec_switch [Same 𝔸 𝔹] {E : 𝔸.Mod Y.Cᵐᵒᵖ} {x} (e : Shear.sec x t E = 0) : Shear.sec x t ((switch 𝔹).obj E) = 0 := by
  have a := (Strict.toTwist E.obj.complexIso : Strict _ _ ((𝔸.toTwist _ x t).app E.obj) _).map (Same.model 𝔹)
  rw [Strict, show (𝔸.toTwist _ x t).app E.obj = 0 from congrArg (·.hom) e, Functor.map_zero, zero_comp] at a
  exact ObjectProperty.hom_ext _ (zero_of_comp_mono _ (Eq.trans (Strict.toTwist ((Same.model 𝔹).on E.obj.complexIso)) a.symm))

open ZeroObject in
theorem mem_biproduct {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] {Q : ObjectProperty D}
    (k : Tests.IsTriClass Q) {E : ι → D} (m : ∀ i, Q (E i)) : Q (⨁ E) := by
  have : Q.IsClosedUnderIsomorphisms := ⟨fun i q => k.ext₂ ((IsExt.zero_id (isZero_zero D) _).iso₂ i) (k.zero (isZero_zero D)) q⟩
  have : Q.ContainsZero := ⟨0, isZero_zero D, k.zero (isZero_zero D)⟩
  have : Q.IsStableUnderShift ℤ := ⟨fun n => ⟨fun _ => k.shift n⟩⟩
  have : Q.IsTriangulatedClosed₂ := .mk' fun _ t => k.ext₂ ⟨_, _, _, t⟩
  have : Q.IsTriangulated := {}
  exact Q.prop_of_iso (biproduct.isoProduct E).symm (Q.prop_product m)

def Killed (x : Subring.center (Y.all.Alg H)) (D : Deg H) (Z : GradedSubmodules M) : Prop := ∀ ⦃a b : Deg H⦄, IsConvex a.1 → IsConvex b.1 → a + D = b → ∀ v ∈ Z.1 a, M.act a b x v = 0

variable [NeZero d]

section

variable [Same 𝔹 (Y.all.axes H)]

theorem isTriClass_switch : Tests.IsTriClass fun E : 𝔹.Mod Y.Cᵐᵒᵖ => IsThick ((switch (Y.all.axes H)).obj E) :=
  ⟨fun z => isThick_zero ((switch _).map_isZero z), fun n t => (t.shift n).iso (((switch _).commShiftIso n).app _).symm, fun t => .ext₂ (t.map _)⟩

theorem isThick_apply (V : GenericFibreTheory.Rational.Ordinary (Y.all.deg H)) {E : 𝔹.Mod Y.Cᵐᵒᵖ} (t : IsThick ((switch (Y.all.axes H)).obj E)) :
    IsThick ((switch (Y.all.axes H)).obj (V.apply E)) := by
  induction V generalizing E with
  | nil => exact t
  | cons x V ih =>
    let F := GenericFibreTheory.Rational.onMod 𝔹 Y.Cᵐᵒᵖ ⋙ (CategoryTheory.evaluation _ _).obj E
    have term (U) : IsThick ((switch (Y.all.axes H)).obj (((GenericFibreTheory.Rational.onMod 𝔹 _).obj U).obj E)) :=
      IsThick.iso (mem_biproduct (isTriClass_switch (𝔹 := 𝔹)) fun i => ((t.twist _).iso (switchTw ..)).iso ((switch _).mapIso ((GenericFibreTheory.Rational.onModIso 𝔹 _ (U.X i)).app E).symm))
        ((switch _).mapIso (F.mapIso U.isoBiproductEmbedding ≪≫ F.mapBiproduct _).symm)
    exact ih (isTriClass_switch.ext₃ (Descent.ext_cone _) (term _) (term _))

theorem isSolid_thick {A : Language.Rich 𝔹} (nef : A.nef = (Y.all.rich H).nef) (am : IsAmple (Y.all.rich H) 𝔹.h) :
    IsSolid ⟨A, ⟨Y.Cᵐᵒᵖ⟩⟩ fun E : 𝔹.Mod Y.Cᵐᵒᵖ => IsThick ((switch (Y.all.axes H)).obj E) := by
  refine ⟨isTriClass_switch.ext₂, fun {h C _ _ _ E F _} f t k => ?_⟩
  have b : Transport.Frame.Below A h _ 1 E F := f.cut (Transport.Frame.moves Y H) t.1 (t.2.mono (by linarith [Real.pi_pos])) t.3
  have := isThick_of_below (E := (switch (𝔸 := 𝔹) (Y.all.axes H)).obj E) (h := h) (by obtain ⟨c, p, l⟩ : IsAmple A h := f.ample; simpa using (am.smul p).add (nef.le l))
    ⟨b.pos, b.nonneg, by simpa only [size_switch] using b.size, fun s x y d => by simpa only [size_switch, loss_switch] using b.loss s x y (by rwa [Dom, nef])⟩ k
  exact ⟨this, isTriClass_switch.ext₃ t.1 this k⟩

end

set_option maxHeartbeats 800000 in
variable (d) in
theorem exists_source (K : ℕ) : ∃ ε > (0 : ℝ), ∃ N ≥ K, ∃ C > (0 : ℝ), ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H} {M : Y.Mod H} (𝔹) [Same (Y.all.axes H) 𝔹] {h c : Deg H}
    {Z : GradedSubmodules M} {δ} (s : IsSheaf M), IsAmple (Y.all.rich H) h → IsConvex (c - N • h).1 → IsNear (GradedSubmodules.mod Z) h (ray h c N) δ →
    ∃ (A E B : Y.Cx H) (e : M.twist c ⟶ rowsOf ((switch 𝔹).obj E)) (π : M.twist c ⟶ rowsOf ((switch 𝔹).obj B)), IsExt A E B ∧ (IsThick A ∧ IsThick E) ∧
      E.obj.chi = shift c s.toSheaf.cx.obj.chi ∧ (∀ x D, Dom (Y.all.rich H) (ε • h) D → Killed x D Z → Shear.sec x D A = 0) ∧
      ∀ a, Dom (Y.all.rich H) ((K : ℝ) • h) a → (irreg E a = 0 ∧ cokerLen e a ≤ 0) ∧ (irreg A a ≤ C * δ ∧ irreg B a ≤ C * δ) ∧ cokerLen π a ≤ C * δ ∧
        ex (Z.1 (a + c)) (π.app a).hom.ker ≤ 0 ∧ ex (π.app a).hom.ker (Z.1 (a + c)) ≤ C * δ := by
  obtain ⟨a, big, near⟩ := exists_near d (2 * K)
  obtain ⟨b, o, n, two, -, w⟩ := Robustness.Ranks.exists_window d big
  obtain ⟨C, one, w⟩ := ((eventually_ge_atTop 1).and (w (constants d).C₀)).exists
  obtain ⟨q, D, D0, near⟩ := near b n C one
  obtain ⟨N, le, B, B1, spread⟩ := exists_window d (K + q + 1)
  refine ⟨C⁻¹, by positivity, N, by omega, D * B + 1, by positivity, fun {P _ X Y H M} 𝔹 _ h c Z δ s am first reg => ?_⟩
  have := s.lengths; have δ0 := reg.nonneg am
  obtain ⟨𝔸, _, rfl⟩ : ∃ 𝔸, Same (Y.all.axes H) 𝔸 ∧ 𝔸.h = h := ⟨am.axes, inferInstance, rfl⟩
  have p := convex_ray (n := 0) first am.cv mem_ray K
  let E := s.toSheaf.twist _ p
  replace w : Robustness.Ranks.IsWindow (Y.all.rich H) 𝔸.h a b n C ((sharp am).comap (tw _ _ (o • 𝔸.h))) := w ⟨Y.all.rich H, ⟨Y.Cᵐᵒᵖ⟩⟩ (Transport.Frame.moves Y H) (isSharp_sharp am)
  have band := (isSharp_sharp am).narrow (isFine_twist_of_two_le am (D := ∅) E nofun two).1
  obtain ⟨z⟩ := nonempty_spanned w ⟨band.1.mono, band.2.mono⟩ (GradedSubmodules.map (unit E) (twist Z _))
  have flaws {a} (m : Dom (Y.all.rich H) ((K : ℝ) • 𝔸.h) a) (j) (l : j ≤ q) : submoduleKoszulLength 𝔸.cen 𝔸.h (GradedSubmodules.map (unit E) (twist Z _)) (a + K • 𝔸.h + j • 𝔸.h) ≤ B * δ :=
    (koszulDefect_map_le_of_kerLen_eq_zero 𝔸 (fun n => (lens_unit E (convex_add m.plus (convex_nsmul am.cv (j + n)) (by module))).1) _).trans <| submoduleKoszulLength_twist.trans_le <|
      isNear_iff.1 ((spread 𝔸 s am first (isNear_iff.1 reg 𝔸 rfl) (dom_trans am.cv m (.refl (convex_smul am.cv j.cast_nonneg)) (by norm_cast; omega)
        (by module))).1 am.cv
        (convex_of (convex_nsmul am.cv (K + q)) (by module))) 𝔸 rfl _ rfl
  obtain ⟨e, π, all⟩ := z.exists_recentre (M := M) 𝔹 (add_sub_cancel (K • 𝔸.h) c)
  refine ⟨_, _, _, e, π, z.T.tri.isExt.map (tw _ _ (K • 𝔸.h)), ⟨(isThick_of_below am (w.cut z.T.tri.isExt z.T.below.mono z.T.above) (Near.Second.isThick_sheaf_cx E)).twist _,
    (Near.Second.isThick_sheaf_cx E).twist _⟩, (chi_twist ..).trans (funext fun a => congr($(s.toSheaf.hilbert_twist p) (a + K • 𝔸.h)).trans
      (congrArg s.toSheaf.cx.obj.chi (show a + K • 𝔸.h + (c - K • 𝔸.h) = a + c by module))), fun x D dom kills =>
    sec_twisted (z.sec ((w.turns (by positivity) dom).mono mul_inv_le_one) band.1 ?_) _, fun a m => ?_⟩
  · rintro _ ⟨v, m, rfl⟩
    exact (hom_act (unit E) x v).symm.trans ((congrArg ((unit E).app _) (kills (convex_add (convex_nsmul am.cv a) p rfl)
      (convex_add (dom.of_le (y := a) am.nef ((inv_le_one_of_one_le₀ one).trans (by norm_cast; omega))).plus p) (add_right_comm ..) v m)).trans (map_zero _))
  have cv : IsConvex (a + K • 𝔸.h).1 := convex_of m.plus
  exact all a _ _ (irregularity_sheafComplex_eq_zero E cv) (lens_unit E cv) ((near 𝔸 z w (fun _ => irregularity_sheafComplex_eq_zero E) (by
    simpa only [neg_add_cancel, zero_add] using flaws (a := -(K • 𝔸.h)) ((Dom.refl (convex_smul am.cv K.cast_nonneg)).neg.congr rfl (by module)))).2.2
    _ cv (convex_of m.minus (show (2 * K) • 𝔸.h - _ = _ by module)) (flaws m)) (by linarith only [δ0])


end FormsAsCovers.Summit.Products.Rough

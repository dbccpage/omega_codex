import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.StabilityConditions.LimitComplex
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.StabilityConditions.RowsOverField
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.StabilityConditions.Annihilation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.Modules.ThickComplexes
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Thickness

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Transport
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes GenericFibreTheory.Rational Finset Filter Topology FormsAsCovers.Summit.Transport.Frame
open FormsAsCovers.Summit.Model (dim reach)
open FormsAsCovers.Summit.Model.Over (Kernels IsMultiple AreUniformlyThick)
open FormsAsCovers.Language.Thick (coh)

variable {P : Type} [Grand.Limit.Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {M : Y.Mod H} {a b h k v : Deg H} {E F : Y.Cx H}
  {D : Set (P → ℝ)} {Δ : Set (Deg H)} {θ r w c K : ℝ}

local notation "𝐡" => Tests.Space.polar H

theorem Frame.dom_row (nef : h ∈ (Y.all.rich H).nef) {n} (m : n ∈ range (d + 1)) (l : d + 1 ≤ K) (e : Dom (Y.all.rich H) ((1 : ℝ) • h) v) :
    Dom (Y.all.rich H) (K • h) (n • h) ∧ Dom (Y.all.rich H) (K • h) (n • h + v) :=
  have k : Dom (Y.all.rich H) ((d : ℝ) • h) (n • h) := (Dom.of_abs (x := n) (y := d) nef (by simpa using mem_range_succ_iff.1 m)).congr rfl
  ⟨k.of_le nef (by linarith), .of_le nef ((k.add e).congr (add_smul ..).symm rfl) l⟩

theorem Frame.thin_le_units (p : 0 ≤ c) (l : ∀ s ∈ Y.all.sec v, IsUnit s → ∑ n ∈ range (d + 1), lossAt (n • h) (n • h + v) (Y.all.of v s) E ≤ c) :
    thin (injective Y H) h v E ≤ c := thin_le_of p <| by
  rintro _ ⟨g, s, m, u, rfl⟩ i
  rw [← Tests.Filtration.of_value i, loss_eq_sum]
  exact l _ (Tests.Filtration.value_mem i) (by rwa [Tests.Filtration.value_of m])

theorem IsFine.of_subset (f : IsFine D h E) (l : ∀ a, Dom (Y.all.rich H) k a → Dom (Y.all.rich H) h a) : IsFine D k E :=
  ⟨fun a m => f.1 (l a m), f.2, let ⟨M, u, e⟩ := f.3.1; ⟨M, u, fun a m => e a (l a m)⟩, fun Z i a m b n => f.3.2 Z i a (l a m) b (l b n)⟩

theorem IsFine.of_iso (f : IsFine D h E) (e : E ≅ F) : IsFine D h F := by
  let i : coh 0 E ≅ coh 0 F := (Ordinary.spaces _ _ [] 0).mapIso e
  obtain ⟨M, u, k⟩ := f.3.1
  refine ⟨fun a m j n => (Large.cohomologyLength_congr₂ ((isFin _).ι.mapIso e) a j).symm.trans (f.1 m j n), f.2.iso e, ⟨M, u ≫ (GrMod.mapCoefficientsFunctor _ (isFinite _).ι).map i.hom, fun a m =>
    ⟨epi_comp' (k a m).1 ((GrMod.eval _ _ a ⋙ (isFinite _).ι).mapIso i).isIso_hom.epi_of_iso, (k a m).2⟩⟩, fun Z l a m b n s => .trans ?_ (f.3.2 Z l a m b n s)⟩
  have a : IsIso (i.hom.app a) := ((GrMod.eval _ _ a).mapIso i).isIso_hom
  rw [← rank_epi_comp (i.hom.app _), ← i.hom.comm, rank_comp_mono]

namespace Rounding
variable (L : Rounding (Y.all.axes H) {a | Dom (Y.all.rich H) (K • h) a} M) (am : IsAmple (Y.all.rich H) h) (l : d + 1 ≤ K)
include am l

theorem thinAt_le (p : 0 ≤ θ) (q : θ ≤ 1) (r0 : 0 ≤ r) (k : ∀ n ∈ range (d + 1), Kernels M (n • h) (θ • h) r) :
    thinAt h θ L.cx ≤ (d + 1) * (2 * r + slope d * (θ * size h L.cx)) := by
  have := slope_pos d; have := size_nonneg h L.cx
  have e : Dom (Y.all.rich H) (θ • h) (θ • h) := .refl ((Y.all.rich H).nef.smul_mem p am.nef)
  refine thin_le_units (by positivity) fun s i u => ?_
  refine (sum_le_card_nsmul _ _ _ fun n m => ?_).trans_eq (by rw [card_range, nsmul_eq_mul, Nat.cast_succ])
  obtain ⟨a, b⟩ := dom_row am.nef m l (e.of_le am.nef q)
  have near := le_of_abs_le (abs_tw_le am (GenericFibreTheory.Test.additive_chi (n • h)) zero_le_one (fun F : Y.Cx H => by
    have := abs_chi_le F (n • h); have := len_nonneg ((coh 0 F).obj (n • h))
    grw [one_mul, size_eq_sum, ← single_le_sum (fun _ _ => Tests.Mods.row_nonneg) m]; unfold irreg at *; grind) p q e L.cx)
  have k := k n m s i u
  rw [chi_shift, L.chi_eq a, L.chi_eq b] at near
  rw [reach, add_sub_cancel_left, ← gauge_eq, ← erank_eq, dim] at k
  rw [L.lossAt_eq a b]; linarith

theorem isThick (k : ∀ ε > 0, ∀ᶠ θ : ℝ in 𝓝[>] 0, ∀ n ∈ range (d + 1), Kernels M (n • h) (θ • h) ε) : IsThick L.cx := by
  refine (isThick_iff am).2 (tendsto_order.2 ⟨fun _ n => .of_forall fun _ => n.trans_le (thin_nonneg ..), fun ε p => ?_⟩)
  obtain ⟨δ, δ0, small⟩ := exists_pos_mul_lt p ((d + 1) * (2 + slope d * size h L.cx))
  filter_upwards [k δ δ0, Ioo_mem_nhdsGT one_pos, Ioo_mem_nhdsGT δ0] with θ k m n
  have := slope_pos d; have := size_nonneg h L.cx
  grw [L.thinAt_le am l m.1.le m.2.le δ0.le k, n.2.le]; linarith

omit am l in
theorem isOver (L : Rounding (Y.all.axes H) Δ M) (o : ∀ a ∈ Δ, Model.Over.IsOver M a) (z : ∀ Z ∈ D, ∀ a ∈ Δ, ∀ b ∈ Δ, a.1 + Z = b.1 → reach M a b 1 = 0) :
    IsOver D Δ (coh 0 L.cx) := by
  refine ⟨⟨_, toCoh L, fun a m => ?_⟩, fun Z i a m b n e => by rw [L.rank_eq m n, erank_eq, gauge_eq]; exact z Z i a m b n e⟩
  have := L.iso a m
  exact ⟨(Rate.Roof.isIso_toRows (L.saturated a m) 0).epi_of_iso, (o a m).sub L.π ((Rate.elen_kernel_eq_Rk _).symm.trans (elength_zero (isZero_kernel_of_mono _)))⟩

end Rounding

theorem IsOver.rows {N} (o : IsOver (Y := Y) D Δ N) (m : a ∈ Δ) : Model.Over.IsOver ((rowModuleFunctor _ _).obj N) a :=
  let ⟨_, u, k⟩ := o.field; have := (k a m).1; (k a m).2.quot (liftToModuleHom u) ((Rate.elen_cokernel_eq_Rk _).symm.trans (null_liftToModuleHom u a))

variable (Y H) in
def Frame.defects (D : Set (P → ℝ)) : Set (Y.Mod H → Deg H → ENNReal) := insert offField ((fun g => offSupport g (Y.all.of g 1)) '' {g | g.1 ∈ D})

theorem AreSmall.dom (s : AreSmall Y D k) (m : v.1 ∈ D) : Dom (Y.all.rich H) k v := let ⟨_, e, l⟩ := (s _ m).2; Subtype.ext e ▸ l

theorem AreSmall.isDefect (s : AreSmall Y D k) (nef : k ∈ (Y.all.rich H).nef) : ∀ δ ∈ defects Y H D, IsDefect {g : Deg H | Dom (Y.all.rich H) k g} δ := by
  rintro _ (rfl | ⟨g, m, rfl⟩)
  exacts [isDefect_field (Dom.zero nef), isDefect_support (g := g) (T := {g | Dom (Y.all.rich H) k g}) (s.dom m) _]

theorem IsFine.isNearlyRegularComplex_of_isFine (f : IsFine D h E) (s : AreSmall Y D v) (l : Dom (Y.all.rich H) (h - k) v) : IsNearlyRegularComplex (Y.all.rich H) (defects Y H D) k 0 E := fun a m => by
  have i := m.mono l.nef
  refine ⟨(f.regular.irreg i).le, ?_⟩
  rintro _ (rfl | ⟨g, n, rfl⟩)
  · rw [stray, offField_eq_zero (f.lies.rows i)]; rfl
  · exact (stray_support ..).trans_le (le_of_eq (by
      simpa only [add_sub_cancel_left] using f.lies.kills _ n a i (a + g) ((m.add (l.trans (s.dom n))).congr (add_sub_cancel ..) rfl) rfl))

namespace Frame

theorem finite_rowsOf (F : Y.Cx H) (a) : elen ((rowsOf F).obj a) ≠ ⊤ := (length_gradedPoints_obj ..).trans_ne ENNReal.ofReal_ne_top

structure Scales (w : ℝ) (F : Y.Cx H) (M : Y.Mod H) : Prop where
  nonneg : 0 ≤ w
  multiple : IsMultiple w (rowsOf F) M
  finite (a : Deg H) : elen (M.obj a) ≠ ⊤

namespace Scales
variable (m : Scales w F M)
include m

theorem dim_eq (a) : dim M a = w * len ((coh 0 F).obj a) := by rw [m.2.dim, dim, length_gradedPoints_obj, ENNReal.toReal_ofReal (len_nonneg _)]

theorem reach_eq (a b s) : reach M a b s = w * rank ((coh 0 F).act a b (Y.all.of (b - a) s)) := by
  rw [m.2.reach, reach, ← gauge_eq, ← erank_eq, erank_gradedPoints_act, ENNReal.toReal_ofReal (rank_nonneg _)]

theorem loss_eq (a v s) : dim M a + dim M (a + v) - 2 * reach M a (a + v) s = w * isoError ((coh 0 F).act a (a + v) (Y.all.of v s)) := by
  rw [m.dim_eq, m.dim_eq, m.reach_eq, add_sub_cancel_left, isoError, len_kernel, len_cokernel]; ring

theorem loss_le {n} (l : n ∈ range (d + 1)) (v s) : dim M (n • h) + dim M (n • h + v) - 2 * reach M (n • h) (n • h + v) s ≤ w * loss h v (Y.all.of v s) F := by
  have := m.1
  grw [m.loss_eq, isoError_le_lossAt, loss_eq_sum, ← single_le_sum (fun _ _ => (isSize_lossAt ..).nonneg _) l]

theorem kernels (e : Below (Y.all.rich H) h c w F E) (p : 0 ≤ θ) (q : θ ≤ 1) (dom : Dom (Y.all.rich H) (θ • h) v) {n} (l : n ∈ range (d + 1)) :
    letI r := c * (thin (injective Y H) h v E + θ * size h E)
    Kernels M (n • h) v r ∧ (Grand.Limit.IsConvex v.1 → dim M (n • h + v) ≤ dim M (n • h) + r) := by
  have key {s} (i : s ∈ Y.all.sec v) (u : IsUnit s) := ((m.loss_le l v s).trans (e.loss _ p q dom)).trans
    (mul_le_mul_of_nonneg_left (add_le_add (loss_le_thin (U := injective Y H) ⟨v, s, i, u, rfl⟩ (Tests.Filtration.of_mem ..)) le_rfl) e.nonneg)
  exact ⟨fun s i u => by linarith [key i u, Model.reach_le_right (a := n • h) (s := s) (m.3 (n • h + v))], fun c =>
    let ⟨z, i, u⟩ := Y.exists_central c; by linarith [key i u, Model.reach_le_left (b := n • h + v) (s := z.1) (m.3 (n • h))]⟩

end Scales

theorem lossAt_le_irreg (F : Y.Cx H) (a b s) : lossAt a b s F ≤ isoError ((coh 0 F).act a b s) + (irreg F a + irreg F b) :=
  sub_le_iff_le_add'.1 (hasSum_le (fun j => by
    split
    exacts [by simp, by rw [isoError, len_kernel, len_cokernel]; linarith [rank_nonneg ((coh j F).act a b s)]])
    (hasSum_ite_sub_hasSum (hasSum_lossAt a b s F) 0) ((hasSum_irreg F a).add (hasSum_irreg F b)))

theorem areThick {I : Type} {l : Filter I} {M : I → Y.Mod H} {F : I → Y.Cx H} {w ε : I → ℝ} {n : ℕ} (am : IsAmple (Y.all.rich H) h) (t : IsThick E)
    (m : ∀ i, Scales (w i) (F i) (M i)) (e : ∀ i, Below (Y.all.rich H) h c (w i) (F i) E) (pos : ∀ i, 0 ≤ ε i) (lim : Tendsto ε l (𝓝 0))
    (near : ∀ i a, Dom (Y.all.rich H) ((d + 1 : ℝ) • h) a → w i * irreg (F i) a ≤ ε i ∧ NearEven (M i) a n (ε i)) : AreUniformlyThick l M := fun a η p => by
  obtain ⟨K, K0, u, v⟩ := ((eventually_gt_atTop 0).and ((am.eventually a).and (am.eventually 𝐡))).exists
  obtain ⟨K', back⟩ := ((IsAmple.polar (A := Y.all.rich H)).eventually h).exists
  have := cost_twist_constant_pos d (K + 1)
  obtain ⟨x, x0, small⟩ := exists_pos_mul_lt p (cost d (K + 1) * ((d + 1) * (9 + 2 * n)))
  have id : Tendsto (fun θ : ℝ => θ * K) (𝓝[>] 0) (𝓝 (0 * K)) := (tendsto_id.mono_left nhdsWithin_le_nhds).mul_const K
  obtain ⟨δ, δ0, k⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 ((id.eventually_le_const (u := 1) (by simp)).and
    ((((Tendsto.const_mul (cost d K') t).add (id.mul_const (size h E))).const_mul c).eventually_le_const (u := x) (by simpa)))
  refine ⟨min δ x, lt_min δ0 x0, (lim.eventually_le_const x0).mono fun i le θ ⟨θ0, l⟩ s mem big => ?_⟩
  obtain ⟨one, r⟩ := k ⟨θ0, l.trans (min_le_left ..)⟩
  have dom : Dom (Y.all.rich H) ((θ * K) • h) (θ • 𝐡) := (v.smul θ0.le).congr (smul_smul ..) rfl
  have convex : Grand.Limit.IsConvex (θ • 𝐡 : Deg H).1 := Grand.Limit.Divisors.smul_mem θ0.le H.2
  have w0 := (m i).1; have := (e i).nonneg
  replace r : c * (thin (injective Y H) h (θ • 𝐡) E + θ * K * size h E) ≤ x := by grw [thin_le (Y.all.rich H).mem back]; exact r
  have eq := (m i).loss_eq (a - θ • 𝐡) (θ • 𝐡) s
  conv_lhs at eq => rw [sub_add_cancel]
  grw [Model.Over.loss_eq ((m i).3 _) ((m i).3 _), eq, isoError_le_lossAt, cost_lossAt_le_const_mul_loss am.nef ((u.sub (dom.of_le am.nef one)).congr (add_smul ..).symm rfl),
    mul_left_comm, loss_eq_sum, mul_sum, sum_le_card_nsmul _ _ ((9 + 2 * n) * x) fun j l => ?_]
  · rw [card_range, nsmul_eq_mul]; push_cast; linarith
  obtain ⟨p, q⟩ := dom_row am.nef l le_rfl (dom.of_le am.nef one)
  obtain ⟨ker, grow⟩ := (m i).kernels (e i) (by positivity) one dom l
  have := (near i _ p).2.kernels (m i).3 (pos i) ker convex mem
  grw [lossAt_le_irreg, mul_add, ← (m i).loss_eq]
  linarith [grow convex, (near i _ p).1, (near i _ q).1, mul_le_mul_of_nonneg_left (show 1 - ‖Y.fn s‖ ≤ x by linarith [min_le_right δ x]) n.cast_nonneg]

theorem Scales.gap_le (m : Scales w F M) {𝔸} [Same (Y.all.axes H) 𝔸] {x} (l : ∀ p : ℤ, |p| ≤ d + 5 → irreg F (p • 𝔸.h + a) ≤ x) :
    0 ≤ gap 𝔸 M a ∧ gap 𝔸 M a ≤ w * (defectConstantCost d * x) := by
  have x0 := (irreg_nonneg ..).trans (l 0 (by simp; omega))
  obtain ⟨e, p⟩ := gap_eq 𝔸 (finite_rowsOf F) a
  rw [show gap 𝔸 M a = w * gap 𝔸 (rowsOf F) a by simp only [gap, m.2.dim, m.2 _ _ _]; ring]
  exact ⟨mul_nonneg m.1 p, mul_le_mul_of_nonneg_left ((ENNReal.ofReal_le_ofReal_iff (by unfold defectConstantCost; positivity)).1 (e ▸ defect_le l)) m.1⟩

end Frame

open GaussianFoundations.Laurent Grand.Variety in
theorem IsFine.exists_module (f : IsFine D ((13 : ℝ) • h) E) (am : IsAmple (Y.all.rich H) h) : ∃ M, Frame.Scales 1 E M ∧ (∀ a, QuaternionForms.IsLat Y.C (M.obj a)) ∧
    (∀ a, Dom (Y.all.rich H) ((13 : ℝ) • h) a → Model.Over.IsOver M a) ∧ (∀ {I : Type} (l : Filter I), AreUniformlyThick l fun _ => M) ∧ IsExact (Y.all.rich H) h M ∧
      ∀ 𝔸, Same (Y.all.axes H) 𝔸 → ∀ ⦃a⦄, Dom (Y.all.rich H) h a → Dom (Y.all.rich H) h (a + (d + 1) • 𝔸.h) → Model.IsExactAt 𝔸 M a := by
  obtain ⟨M, m, lat, o⟩ := Model.Over.exists_multiple (finite_rowsOf E) zero_le_one le_rfl
  replace m : Frame.Scales 1 E M := ⟨zero_le_one, m, fun _ => QuaternionForms.Rk_ne_top Module.Finite.fg_top _⟩
  replace o a i := o a (f.lies.rows i)
  have exact 𝔸 (_ : Same (Y.all.axes H) 𝔸) ⦃a⦄ (u : Dom (Y.all.rich H) h a) v : Model.IsExactAt 𝔸 M a := isExactAt_of_defect u v fun a w =>
    (gap_eq 𝔸 m.3 a).1.trans (ENNReal.ofReal_eq_zero.2 (by simpa using (m.gap_le fun p l => (f.regular.irreg (w p l)).le).2))
  refine ⟨M, m, lat, o, fun l => ?_, fun g k => ⟨k.axes, rfl, Same.left, exact k.axes inferInstance⟩, exact⟩
  refine areThick (h := (13 / (d + 1) : ℝ) • h) (n := ⌈cost d 13 * size h E⌉₊) (am.smul (by positivity)) f.thick (fun _ => m) (fun _ => .refl) (fun _ => le_rfl)
    tendsto_const_nhds fun _ a i => ?_
  rw [smul_smul, mul_div_cancel₀ _ (by positivity)] at i
  obtain ⟨_, _, k⟩ := o a i
  obtain ⟨j, z, e⟩ := Model.IsEven.shrink (ρ := fun c => Model.Over.mul M a a (Y.const c)) k (UltraPower.mk_surjective _) (n := ⌈cost d 13 * size h E⌉₊)
    ((ENNReal.ofReal_toReal (m.3 a)).ge.trans (ENNReal.ofReal_le_natCast.2 (by grw [← dim, m.dim_eq, one_mul, len_le_row, row_le am.nef i, ← Nat.le_ceil])))
  exact ⟨by simp [f.regular.irreg i], j, (QuaternionForms.Rk.range_add_ker j).ge.trans (by simp [z]), fun c =>
    (QuaternionForms.Rk.eq_zero (LinearMap.range_eq_bot.2 (LinearMap.ext fun v => by exact sub_eq_zero.2 (e c v))).le).trans_le bot_le⟩

theorem isFine_sheaf (E : Y.Sheaf H) (k : ∀ Z ∈ D, Model.Over.Kills E.M Z) (l : Grand.Limit.IsConvex (v - h).1) : IsFine D h ((Shear.tw _ _ v).obj E.cx) := by
  let e := HomologicalComplex.singleObjHomologySelfIso (.up ℤ) 0 E.M
  let L : Rounding (Y.all.axes H) {a | Grand.Limit.IsConvex a.1} E.M := ⟨(HomologicalComplex.single _ (.up ℤ) 0).obj E.M, E.cx.2, E.regular,
    fun a _ j n => (GrMod.eval _ _ a).map_isZero (HomologicalComplex.isZero_single_obj_homology _ _ _ _ n), e.hom, fun a _ => ((GrMod.eval _ _ a).mapIso e).isIso_hom⟩
  have thick : IsThick L.cx := squeeze_zero' (.of_forall fun _ => thin_nonneg ..) (g := fun θ => ∑ n ∈ range (d + 1), Model.Over.thin E.M (n • 𝐡) (θ • 𝐡))
    (eventually_mem_nhdsWithin.mono fun θ p => thin_le_units (sum_nonneg fun _ _ => Model.Over.thin_nonneg ..) fun s m u => sum_le_sum fun n _ => by
      refine le_of_eq_of_le ?_ (Model.Over.loss_le_thin (E.finite _) (E.finite _) m u)
      rw [L.lossAt_eq (a := n • 𝐡) (b := n • 𝐡 + θ • 𝐡) (nsmul_mem H.2 n) ((convex P).Convex.add_mem (nsmul_mem H.2 n) ((convex P).Convex.smul_mem (le_of_lt p) H.2)),
        Model.Over.loss_eq (E.finite _) (E.finite _), reach, add_sub_cancel_left, erank_eq, gauge_eq]; rfl)
    (by simpa only [sum_const_zero] using tendsto_finsetSum (range (d + 1)) fun n _ => E.tendsto_thin (a := n • 𝐡) (v := 𝐡) (nsmul_mem H.2 n) H.2)
  have mem {a} (m : Dom (Y.all.rich H) h a) : a + v ∈ (Y.all.rich H).nef := (by abel : h + a + (v - h) = a + v) ▸ (Y.all.rich H).nef.add_mem m.1 l
  have i := ((Y.all.axes H).twistQ _ v).app L.K
  have t j a := (GrMod.eval _ _ a).mapIso (Rate.Fast.homologyTwist L.K v j)
  let R : Rounding (Y.all.axes H) {a | Dom (Y.all.rich H) h a} (E.M.twist v) := ⟨(twistComplex _ _ v).obj L.K, (isFin _).prop_of_iso i ((Shear.tw _ _ v).obj L.cx).2,
    fun a m => saturated_twist.2 (L.saturated _ (mem m)), fun a m j n => (L.acyclic _ (mem m) j n).of_iso (t j a),
    (Rate.Fast.homologyTwist L.K v 0 ≪≫ (GrMod.twistF _ _ v).mapIso e).hom, fun a _ => (GrMod.isIso_iff _).1 (Iso.isIso_hom _) a⟩
  have j : (Shear.tw _ _ v).obj L.cx ≅ R.cx := ObjectProperty.isoMk _ i
  refine .of_iso ⟨R.regular fun _ => id, (thick.twist v).iso j, R.isOver (fun a _ => ?_) fun Z m a _ b _ s => ?_⟩ j.symm
  · have := E.plain.isOver (a + v)
    simp only [Model.Over.IsOver, Model.Over.mul, sub_self] at this ⊢; exact this
  · have := k Z m (a + v) (b + v) (le_of_eq (by push_cast; rw [← s]; abel))
    rw [Model.Over.mul, add_sub_add_right_eq_sub] at this
    rw [reach, show (E.M.twist v).act a b _ = 0 from this]; simp

end FormsAsCovers.Summit.Transport

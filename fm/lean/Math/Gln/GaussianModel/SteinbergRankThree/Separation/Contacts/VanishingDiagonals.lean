import Gln.GaussianModel.SteinbergRankThree.Separation.Contacts.ExactPairs
import Gln.GaussianModel.SteinbergRankThree.Separation.Contacts.Lattices

noncomputable section
namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Maass Divisor Filter Topology Contact RankTwoForms RankTwoForms.ValuedField
open scoped Pointwise

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var}
  {R : S.Laws} {T : Frame Ω G P} {χ ψ φ ε A B : Profile G} {θ θ' : ℝ}

variable (v) in
def twoCells := v.cells.curry v.cells

variable {Q : (Frame Ω G P × Profile G) × Frame Ω G P × Profile G → Prop}

theorem eventually_two (w : ℝ) {Z : Set Site} (z : Z.Countable) {s t : Profile G → Prop} (a : ∀ᶠ a in thin G, s a) (b : ∀ᶠ a in thin G, t a)
    (h : ∀ c d, v.IsCell w Z c → v.IsCell w Z d → Disjoint c.1.sites d.1.sites → s c.2 → t d.2 → Q (c, d)) : ∀ᶠ q in v.twoCells, Q q := by
  refine eventually_curry_iff.2 ?_
  filter_upwards [v.isCell w z, v.cells_thin a] with c k a
  filter_upwards [v.isCell w z, v.isCell w c.1.countable, v.cells_thin b] with d l o b using h c d k l o.off a b

theorem eventually_two' (w : ℝ) (h : ∀ c d, v.IsCell w ∅ c → v.IsCell w ∅ d → Disjoint c.1.sites d.1.sites → Q (c, d)) : ∀ᶠ q in v.twoCells, Q q :=
  eventually_two w Set.countable_empty (eventually_true _) (eventually_true _) fun c d a b o _ _ => h c d a b o

instance : v.twoCells.NeBot := frequently_true_iff_neBot _ |>.1 ((frequently_curry_iff _).2 (.of_forall fun _ => .of_forall fun _ => trivial))

theorem IsCell.fits_of {w Z c} (h : v.IsCell w Z c) (s : tsupport χ ⊆ S.nhd) (l : S.bound * χ.peak ≤ w) : S.Fits c.1 χ := ⟨v.subset h.mem, s, l.trans h.wide⟩

theorem two_const (s : tsupport χ ⊆ S.nhd) : ∀ᶠ q in v.twoCells, v.const (q.1.1.D q.2.1 χ) :=
  eventually_two' _ fun _ _ a b o => v.const_D a.mem b.mem o (a.fits_of s le_rfl) (b.fits_of s le_rfl)

theorem IsValue.lat_D_le {L : Lin} [Tensor L] [ValuedField L] {x : Ω.Sub Unit → L.Sub Unit} (h : v.IsValue x) {T'} (c : v.const (T.D T' ψ))
    (a : T.K v.pt A ∈ v.regular) (b : T'.K v.pt B ∈ v.regular) (d : Disjoint T.sites T'.sites) (i : InGraphs ψ A B) :
    lat (x (T.D T' ψ)) ≤ lat (x (T.K v.pt A)) ⊔ lat (x (T'.K v.pt B)) :=
  (lat_mono (h.D_le c a b d i)).trans (lat_sup (red.map_sup_of_indep (h.indep a b (Frame.indep_K d ..)))).le

theorem exists_inGraphs (e : 0 < ε 1) : ∃ s : Profile G → Prop, (∀ᶠ a in thin G, s a) ∧ ∀ {a b}, s a → s b → InGraphs ε a b := by
  obtain ⟨U, n, u⟩ := exists_nhds_split_inv ((ε.continuous.tendsto 1).eventually_const_lt (half_lt_self e))
  refine ⟨_, (thin_support n).and (thin_le (half_pos (half_pos e))), fun h k x y m n => ?_⟩
  have : ε 1 / 2 < ε (y / x) := u y (k.1 (subset_tsupport _ n.ne')) x (h.1 (subset_tsupport _ m.ne'))
  rw [← div_eq_mul_inv]; linarith [h.2 x, k.2 y]

theorem _root_.SteinbergRankThree.Contact.exists_bump {K O : Set G} (c : IsCompact K) (o : IsOpen O) (l : K ⊆ O) (h : ℝ) :
    ∃ χ : Profile G, tsupport χ ⊆ O ∧ ∀ u ∈ K, h < χ u := by
  obtain ⟨W, w, a, b⟩ := exists_compact_between c o l
  obtain ⟨χ, e, s, -⟩ := exists_profile c isOpen_interior a
  exact ⟨(h + 1) • χ, (tsupport_smul_subset _ χ).trans ((closure_minimal (s.trans interior_subset) w.isClosed).trans b), fun u k => by simp [e u k]⟩

namespace Pair
variable (p : v.Pair)

def box (q : (Frame Ω G P × Profile G) × Frame Ω G P × Profile G) : p.L.Sub Unit := p.x (q.1.1.K v.pt q.1.2) ⊔ p.y (q.2.1.K v.pt q.2.2)

def Vanishes (χ : Profile G) (θ : ℝ) : Prop := ∀ᶠ q in v.twoCells, lat (p.x (q.1.1.D q.2.1 χ)) ≤ sub (p.box q) ⊔ ball θ

theorem on_box : ∀ᶠ q in v.twoCells, On (q.1.1.sites ∪ q.2.1.sites) (p.box q) := eventually_two' 0 fun c d a b _ =>
  (On _).sup (On.inl (p.left.on a.regular (c.1.on_K ..))) (On.inr (p.right.on b.regular (d.1.on_K ..)))

theorem not_le_box : ∀ᶠ q in v.twoCells, ¬red (p.x (q.1.1.D q.2.1 0)) ≤ red (p.box q) := eventually_two' 0 fun c d a b o => by
  have x := p.left.point red; have y := p.right.point red
  rw [box, red.map_sup_of_indep (On.indep (p.left.on a.regular (c.1.on_K ..)) (p.right.on b.regular (d.1.on_K ..)) o), Frame.D_zero,
    p.reduced.map_inf (v.const_space a.mem) (v.const_space b.mem), p.const (v.const_space b.mem), ← excess_eq_zero₂,
    excess_inf_sup_of_on_compl₂ (x.on (regular_space a.mem) c.1.on_space) (x.on a.regular (c.1.on_K ..)) (y.on (regular_space b.mem) (On.compl d.1.on_space o))
      (y.on b.regular (On.compl (d.1.on_K ..) o)), x.excess_kernel_of_isValue a.mem a.fits, y.excess_kernel_of_isValue b.mem b.fits]
  exact (mul_pos (mul_pos c.1.unit_pos (area_pos.2 a.ne)) (mul_pos d.1.unit_pos (area_pos.2 b.ne))).ne'

theorem vanishes_diag (e : 0 < ε 1) (s : tsupport ε ⊆ S.nhd) : p.diag.Vanishes ε θ :=
  let ⟨_, t, i⟩ := exists_inGraphs e
  eventually_two _ Set.countable_empty t t fun _ _ a b o x y => le_sup_of_le_left <| lat_le_sub_iff.2 <|
    p.left.D_le (v.const_D a.mem b.mem o (a.fits_of s le_rfl) (b.fits_of s le_rfl)) a.regular b.regular o (i x y)

theorem cross (e : 0 < ε 1) (w : ℝ) : ∀ᶠ q in v.twoCells, ∀ᶠ r in v.twoCells, Frame.Apart S.frames w [q.1.1, q.2.1, r.1.1, r.2.1] ∧
    Disjoint (q.1.1.sites ∪ q.2.1.sites) (r.1.1.sites ∪ r.2.1.sites) ∧ ∀ {X Y Z}, X ⊓ Y ≤ Z ⊔ (q.1.1.D r.1.1 ε ⊔ q.2.1.D r.2.1 ε) →
      v.const X → v.const Y → v.const Z → lat (p.x X) ⊓ lat (p.x Y) ≤ lat (p.x Z) ⊔ (sub (p.box q) ⊔ sub (p.box r)) := by
  obtain ⟨κ, s, one⟩ := exists_bump isCompact_singleton isOpen_interior (Set.singleton_subset_iff.2 (mem_interior_iff_mem_nhds.2 S.nhd_mem)) 0
  replace s : tsupport (ε ⊓ κ : Profile G) ⊆ S.nhd := (tsupport_subset inf_le_right).trans (s.trans interior_subset)
  replace e : 0 < (ε ⊓ κ) 1 := lt_min e (one 1 rfl)
  have le : ε ⊓ κ ≤ ε := inf_le_left
  generalize ε ⊓ κ = η at *
  obtain ⟨_, t, i⟩ := exists_inGraphs e
  refine eventually_two (max w (S.bound * η.peak)) Set.countable_empty t t fun c d a b o ta tb =>
    eventually_two (max w (S.bound * η.peak)) (c.1.countable.union d.1.countable) t t fun c' d' a' b' o' ta' tb' => ?_
  have oa := Set.disjoint_union_left.1 a'.off; have ob := Set.disjoint_union_left.1 b'.off
  refine ⟨⟨by simp [v.subset a.mem, v.subset b.mem, v.subset a'.mem, v.subset b'.mem],
    by simp [le_of_max_le_left a.wide, le_of_max_le_left b.wide, le_of_max_le_left a'.wide, le_of_max_le_left b'.wide], by simp [o, o', oa, ob]⟩,
    a'.off.union_right b'.off, fun h x y z => ?_⟩
  have ca := v.const_D a.mem a'.mem oa.1 (a.fits_of s (le_max_right ..)) (a'.fits_of s (le_max_right ..))
  have cb := v.const_D b.mem b'.mem ob.2 (b.fits_of s (le_max_right ..)) (b'.fits_of s (le_max_right ..))
  refine (p.lat_le (h.trans (by gcongr)) x y z ca cb).trans (sup_le_sup_left ?_ _)
  rw [← Hom.map_sup, sup_le_iff, lat_le_sub_iff, lat_le_sub_iff]
  exact ⟨(p.left.D_le ca a.regular a'.regular oa.1 (i ta ta')).trans (sup_le_sup le_sup_left le_sup_left),
    (p.right.D_le cb b.regular b'.regular ob.2 (i tb tb')).trans (sup_le_sup le_sup_right le_sup_right)⟩

namespace Vanishes
variable {p} (h : p.Vanishes χ θ)
include h

theorem anti (l : θ' ≤ θ) : p.Vanishes χ θ' := Eventually.mono h fun _ k => k.trans (by gcongr)

theorem mono (l : χ ≤ ψ) (s : tsupport ψ ⊆ S.nhd) : p.Vanishes ψ θ := by
  filter_upwards [h, two_const s, two_const ((tsupport_subset l).trans s)] with q k a b
  exact (lat_mono (p.left.mono (.inl a) (.inl b) (Frame.D_anti _ _ l))).trans k

theorem or (a : tsupport ψ ⊆ R.V) (b : tsupport φ ⊆ R.V) (c : tsupport χ ⊆ R.V) (l : ∀ u ∈ tsupport χ, χ u < ψ u + φ u) :
    p.Vanishes ψ (θ / 2) ∨ p.Vanishes φ (θ / 2) := by
  obtain ⟨ε, w, e, -, rule⟩ := R.ideals.mul_le (a.trans R.inner) (b.trans R.inner) l
  refine eventually_or_distrib_right.1 ?_
  filter_upwards [h, p.cross e w, p.on_box, two_const (a.trans R.subset), two_const (c.trans R.subset)] with q h k o a c
  refine eventually_or_distrib_left.1 ?_
  filter_upwards [k, p.on_box, two_const (b.trans R.subset)] with r ⟨ap, d, k⟩ o' b
  exact lat_le_or (p.left.on (.inl a) (Frame.on_D ..)) o (p.left.on (.inl b) (On.compl (Frame.on_D ..) d)) (On.compl o' d)
    ((k (rule _ _ _ _ ap) a b c).trans (sup_le (h.trans (sup_le_sup_left le_sup_right _)) (sup_le_sup_left le_sup_left _)))

theorem not_disjoint (k : p.Vanishes ψ θ') (a : tsupport χ ⊆ R.V) (b : tsupport ψ ⊆ R.V) (s : 0 < θ) (t : 0 < θ') :
    ¬Disjoint (tsupport χ) (tsupport ψ) := fun d => by
  obtain ⟨w, rule⟩ := R.ideals.disjoint (a.trans R.inner) (b.trans R.inner) d
  have : ∀ᶠ q in v.twoCells, q.1.1.D q.2.1 0 ≤ q.1.1.D q.2.1 χ ⊔ q.1.1.D q.2.1 ψ := eventually_two' w fun c d a b o =>
    (Frame.D_le _ _ _).trans (rule _ _ ⟨by simp [v.subset a.mem, v.subset b.mem], by simp [a.wide, b.wide], by simpa⟩)
  refine (eventually_const (f := v.twoCells)).1 ?_
  filter_upwards [h, k, this, p.not_le_box, two_const (a.trans R.subset), two_const (b.trans R.subset),
    two_const ((tsupport_subset zero_le).trans (a.trans R.subset))] with q h k l n a b z
  refine n ((p.reduced.mono (.inl z) (.inl (v.const.sup a b)) l).trans ?_)
  rw [p.reduced.map_sup a b]
  exact sup_le (by simpa using fib_le_of_le_sup_ball h s) (by simpa using fib_le_of_le_sup_ball k t)

theorem ne_zero (R : S.Laws) (t : 0 < θ) : χ ≠ 0 := by
  rintro rfl
  have e : tsupport (0 : Profile G) = ∅ := tsupport_eq_empty_iff.2 rfl
  exact h.not_disjoint (R := R) h (by simp [e]) (by simp [e]) t t (by simp [e])

theorem translate [IsRich Ω] (g u : G) (s : tsupport ((u • χ).about g⁻¹) ⊆ S.nhd) : (p.translate g u).Vanishes ((u • χ).about g⁻¹) θ := by
  have m : ∀ᶠ q in v.twoCells, q.1.1 ∈ v.frames ∧ q.2.1 ∈ v.frames := eventually_two' 0 fun _ _ a b _ => ⟨a.mem, b.mem⟩
  have t : Tendsto (fun q : (_ × Profile G) × _ × Profile G => ((Frame.translate q.1.1 g, g⁻¹ • q.1.2.about g), Frame.translate q.2.1 u, u⁻¹ • q.2.2.about u))
      v.twoCells v.twoCells := fun _ k =>
    (v.tendsto_cells g).eventually ((eventually_curry_iff.1 k).mono fun _ => (v.tendsto_cells u).eventually)
  filter_upwards [t.eventually h, two_const s, m] with q h c m
  simpa [box, Frame.D_translate, v.act_const g c, v.act_K g m.1, v.act_K u m.2, Frame.K_smul] using h

end Vanishes

variable (v) in
theorem exists_square {O : Set G} (o : IsOpen O) (s : tsupport ψ ⊆ O) (l : O ⊆ R.V) :
    ∃ χ : Profile G, tsupport χ ⊆ O ∧ ∀ (p : v.Pair) (θ), p.Vanishes ψ θ → p.Vanishes χ (θ + θ) := by
  obtain ⟨χ, ε, w, t, e, -, rule⟩ := R.ideals.le_mul o s (l.trans R.inner)
  replace l := l.trans R.subset
  refine ⟨χ, t, fun p θ h => ?_⟩
  filter_upwards [h, p.cross e w, p.on_box, two_const (s.trans l), two_const (t.trans l)] with q h₀ k o a c
  refine (eventually_const (f := v.twoCells)).1 ?_
  filter_upwards [h, k, p.on_box, p.not_le_box, two_const (s.trans l), two_const ((tsupport_subset zero_le).trans (s.trans l))] with r h₁ ⟨ap, d, k⟩ o' n b z
  refine lat_cancel (p.left.on (.inl z) (Frame.on_D ..)) o' (p.left.on (.inl c) (On.compl (Frame.on_D ..) d.symm)) (On.compl o d.symm) n ?_
  rw [inf_comm, sup_left_comm]
  refine (k (Frame.D_zero r.1.1 r.2.1 ▸ rule _ _ _ _ ap) c z (v.const.inf a b)).trans (sup_le ?_ (sup_le_sup_left le_sup_left _))
  rw [p.isExact.map_inf a b, lat_inf]
  exact lat_inf_le (p.left.on (.inl a) (Frame.on_D ..)) o (p.left.on (.inl b) (On.compl (Frame.on_D ..) d)) (On.compl o' d) h₀ h₁

theorem vanishes_of_share {h : ℝ} (m : T ∈ v.frames) (w : 9 * R.C * h ≤ T.width) (sa : tsupport A ⊆ R.V) (sb : tsupport B ⊆ R.V) (s : tsupport χ ⊆ R.V)
    (pa : A.peak ≤ h) (pb : B.peak ≤ h) (n : B ≠ 0) (l : ∀ u ∈ (tsupport B)⁻¹ * tsupport A, 4 * h < χ u) (t : 0 < θ)
    (e : excMod θ (p.x (T.K v.pt A)) (p.y (T.K v.pt B)) ≤ T.unit * B.area / 2) : p.Vanishes χ (θ / 4) := by
  have pos := (peak_pos.2 n).trans_le pb
  wlog pc : χ.peak ≤ 5 * h generalizing χ
  · refine (this (χ := χ - χ.lower (5 * h)) ((tsupport_subset tsub_le_self).trans s) (fun u k => ?_) (peak_le.2 fun u => ?_)).mono tsub_le_self (s.trans R.subset)
    all_goals simp only [Divisor.sub_apply, lower_apply]
    exacts [by have := l u k; grind, by grind]
  obtain ⟨U, W, ou, ow, u, u', k⟩ := generalized_tube_lemma A.hasCompactSupport B.star.hasCompactSupport
    (isOpen_lt continuous_const (by fun_prop) : IsOpen {x : G × G | 4 * h < χ (x.2 * x.1)}) fun x k => l _ ⟨_, tsupport_star_eq B ▸ k.2, _, k.1, rfl⟩
  obtain ⟨α, ia, sα, pα, -⟩ := A.exists_outside ((ou.inter R.isOpen).mem_nhdsSet.2 (Set.subset_inter u sa)) pos
  obtain ⟨β, ib, sβ, pβ, -⟩ := B.star.exists_outside ((ow.inter R.isOpen).mem_nhdsSet.2
    (Set.subset_inter u' (tsupport_star_eq B ▸ fun _ k => R.inv_mem (sb k)))) pos
  rw [Set.subset_inter_iff] at sα sβ; rw [peak_star] at pβ
  have fit {T φ} (m : T ∈ v.frames) (w : 9 * R.C * h ≤ T.width) (s : tsupport (φ : Profile G) ⊆ R.V) (l : φ.peak ≤ 5 * h) : S.Fits T φ :=
    ⟨v.subset m, s.trans R.subset, by nlinarith [R.le, S.bound_pos, φ.peak_nonneg]⟩
  have fb := fit m w sb (by linarith)
  have ra := regular_K m (fit m w sa (by linarith)); have rb := regular_K m fb
  have : ∀ᶠ q in v.twoCells, Disjoint (q.1.1.sites ∪ q.2.1.sites) T.sites ∧
      lat (p.x (q.1.1.D q.2.1 χ)) ⊓ lat (p.x T.space) ≤ sub (p.box q) ⊔ (lat (p.x (T.K v.pt A)) ⊔ lat (p.y (T.K v.pt B))) := by
    refine eventually_two (9 * R.C * h) T.countable ia.inGraphs ib.star.inGraphs fun c d a b o i j => ⟨(a.off.union_right b.off).symm, ?_⟩
    have rule := R.ideals.triangle (T₀ := c.1) (T₁ := T) (T₂ := d.1) (sα.2.trans R.inner) (sβ.2.trans R.inner) (s.trans R.inner)
      (fun x a y b => lt_of_le_of_lt (by linarith [α.le_peak x, β.le_peak y]) (@k (x, y) ⟨sα.1 a, sβ.1 b⟩))
      ⟨by simp [v.subset a.mem, v.subset b.mem, v.subset m], fun F k => le_trans (b := 9 * R.C * h) (by nlinarith [R.pos])
        (by revert F; simp [a.wide, b.wide, w]), by simp [o, a.off.symm, b.off]⟩
    have ca := v.const_D a.mem m a.off.symm (fit a.mem a.wide sα.2 (by linarith)) (fit m w sα.2 (by linarith))
    have cb := v.const_D m b.mem b.off (fit m w sβ.2 (by linarith)) (fit b.mem b.wide sβ.2 (by linarith))
    refine (p.lat_le (rule.trans le_sup_right) (v.const_D a.mem b.mem o (fit a.mem a.wide s pc) (fit b.mem b.wide s pc)) (v.const_space m) ca ca cb).trans ?_
    grw [sup_left_idem, p.left.lat_D_le ca a.regular ra a.off.symm i, p.right.lat_D_le cb rb b.regular b.off (by simpa using j), box, Hom.map_sup,
      lat_le_sub (p.x (c.1.K ..)), lat_le_sub (p.y (d.1.K ..))]
    exact le_of_eq (by ac_rfl)
  have x := p.right.excess_kernel_of_isValue m fb
  have free := not_le_lead ((p.right.mono rb (regular_space m) (by simp)).lt_of_ne fun k => (mul_pos T.unit_pos (area_pos.2 n)).ne (by rw [← x, k, excess_self₃]))
    t (x ▸ e)
  filter_upwards [this, p.on_box, two_const (s.trans R.subset)] with q ⟨d, k⟩ o c
  have o₁ := p.left.on (.inl c) (Frame.on_D ..); have o₂ := p.left.on (regular_space m) (On.compl T.on_space d)
  refine lat_le_of_lead fun u l => by_contra fun z => free ?_
  rw [← p.const (v.const_space m), ← lead_lat _ le_rfl]
  exact (lead_le_of_mul_le o₁ o (lies_lat.2 o₂) ((Lies _).sup (lies_lat.2 (p.left.on ra (On.compl (T.on_K ..) d)))
    (lies_lat.2 (p.right.on rb (On.compl (T.on_K ..) d)))) (by rwa [lat_mul_lat ⟨_, o₁, o₂⟩, lat_inf]) z 0).trans (lead_mono (by linarith) le_rfl)

end Pair
end SteinbergRankThree.Surface.Var

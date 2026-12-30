import Gln.GaussianModel.SteinbergForms.Canonical.Atoms.Tubes.Centres
import Gln.GaussianModel.SteinbergForms.Canonical.Atoms.Tubes.Jensen

namespace SteinbergForms.Canonical.Graph
open GaussianFoundations hiding deg
open Maass RankTwoForms Filter Topology Set Filling SteinbergForms.Atom
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Pt)
open Leaf.Potential (lg fine)
open Cells (apart)
open scoped MatrixGroups NNReal Pointwise BigOperators

variable [SteinbergRankThree.Datum] {m r q : ℕ} {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ_[ℓ]} {U : OpenSubgroup SL(m + 1, ℚ_[ℓ])}

variable (r A U) in
structure IsLevel : Prop where
  compact : IsCompact (U : Set SL(m + 1, ℚ_[ℓ]))
  iff {z : Pt (m + 1)} {k : SL(m + 1, ℚ_[ℓ])} : Close r (A • z) → (Close r (A • k • z) ↔ k ∈ U)

theorem eventually_apart (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ_[ℓ]) {δ} (p : 0 < δ) : ∀ᶠ ρ in 𝓝[>] 0, ∀ z w : Pt (m + 1), apart z w ≤ ρ → apart (A • z) (A • w) ≤ δ := by
  have c : Continuous fun x : Fin (m + 1) → Fin (m + 1) → Leaf.Roots SteinbergRankThree.Half.Cl => ‖fun i j => ∑ k, A i k • x k j‖ := by fun_prop
  obtain ⟨η, e, H⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 ((c.tendsto' 0 0 (by simp)).eventually_le_const p)
  filter_upwards [Ioo_mem_nhdsGT e] with ρ o z w l
  exact le_of_eq_of_le (congrArg norm (funext₂ fun _ _ => by simp [entry_smul, smul_sub])) (H (mem_closedBall_zero_iff.2 (l.trans o.2.le)))

theorem IsLevel.exists_sample (h : IsLevel r A U) (d : A.det ≠ 0) {K : Set SL(m + 1, ℚ_[ℓ])} (cpt : IsCompact K) {δ} (p : 0 < δ) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (k : ι → _), (∀ n, k n ∈ U) ∧ ∃ ρ > 0, ∀ (x z : Pt (m + 1)) (γ : SL(m + 1, ℚ_[ℓ])), Close r (A • x) → Close r (A • z) →
      apart (γ • A • x) (A • z) ≤ ρ → ∃ π : Equiv.Perm ι, ∀ v ∈ K, ∀ n, apart ((v * k (π n)) • x) ((v * k n) • z) ≤ δ := by
  obtain ⟨R, R1, bd⟩ := exists_radius d
  obtain ⟨_, H, small, -⟩ := (eventually_level d (Ergodic.eventually_dist cpt R1 p)).exists
  have : CompactSpace U.1 := isCompact_iff_compactSpace.1 h.compact
  have := Subgroup.quotient_finite_of_isOpen (H.1.subgroupOf U.1) (H.isOpen.preimage continuous_subtype_val)
  obtain ⟨η, move, e⟩ := ((Leaf.Grids.apart_smul (cpt.mul h.compact) p).and self_mem_nhdsWithin).exists
  obtain ⟨ρ, back, close, pos⟩ := ((eventually_apart A⁻¹ e).and ((eventually_close m r).and self_mem_nhdsWithin)).exists
  refine ⟨U.1 ⧸ H.1.subgroupOf U.1, .ofFinite _, inferInstance, (·.out.1⁻¹), (inv_mem ·.out.2), ρ, pos, fun x z γ a b l => ?_⟩
  let g : SL(m + 1, ℚ_[ℓ]) := ⟨A⁻¹ * γ.1 * A, by simp [d]⟩
  have eq : g • x = A⁻¹ • γ • A • x := (mul_smul (A⁻¹ * γ.1) A x).trans (mul_smul ..)
  have mem : g ∈ U := (h.iff a).1 (by
    rw [eq, smul_smul A, A.mul_nonsing_inv d.isUnit]; exact close _ _ 1 ((Cells.apart_comm ..).trans_le l) (IsCongruentToOne₂.le (by simp [IsCongruentToOne₂])) (by simpa))
  refine ⟨MulAction.toPerm (⟨g, mem⟩⁻¹ : U.1), fun v i n => Cells.apart_trans ?_ (move _ (mul_mem_mul i (inv_mem n.out.2)) (g • x) z (by
    simpa only [eq, inv_smul_smul' d] using back _ _ l))⟩
  obtain ⟨s, e⟩ := QuotientGroup.mk_out_eq_mul (H.1.subgroupOf U.1) (⟨g, mem⟩⁻¹ * n.out)
  rw [MulAction.toPerm_apply, ← MulAction.Quotient.mk_smul_out, smul_eq_mul, Cells.apart_comm]
  simpa [e, mul_smul, apart, dist_eq_norm] using (small s.2 v i _ (bd r _ ((h.iff a).2 (mul_mem (inv_mem n.out.2) mem)))).le

variable {K : Lin} [Tensor K] [ValuedField K] {G I O : Type} [Group G] [TopologicalSpace G] {𝒰 : Ultrafilter I} {Γ : Subgroup (G × SL(m + 1, ℚ_[ℓ]))} {V : ValuedPow 𝒰 1 K}
  {out : I → O} {b : O → Leaf.Roots SteinbergRankThree.Half.Cl} {Y : Filled Γ V out b} {𝒜 : Set (Set (Pt (m + 1)))} {c : ℝ≥0} {N : Set (G × SL(m + 1, ℚ_[ℓ]))} {κ : ℝ}
  {W : Finset (Wall (m + 1))} {f : I → G × Pt (m + 1) → ℝ} {u : (I → G × Pt (m + 1)) → ℝ} {z : I → Pt (m + 1)} [IsScaled V] (Z : Sized Y)
include Z

theorem gaussian_shift (h : Gaussian Y z) (cpt : IsCompact N) {v : I → _} (mem : ∀ᶠ i in 𝒰, v i ∈ N) : Tidy Y (Y.pt.symm fun i => ((v i).1, (v i).2 • z i)) :=
  (Z.smul h (cpt.image continuous_snd) (mem.mono fun _ => mem_image_of_mem _)).tidy ⟨_, cpt.image continuous_fst, mem.mono fun _ => mem_image_of_mem _⟩

theorem super_nonneg (h : Super Y 𝒜 W f u κ) (g : Gaussian Y z) (cpt : IsCompact N) {ε} (e : 0 < ε) : ∀ᶠ i in 𝒰, ∀ v ∈ N, -ε ≤ f i (v.1, v.2 • z i) := uniformly fun v mem => by
  have t := gaussian_shift Z g cpt mem
  simpa using (h.tendsto _ (tidy_points t _)).eventually_const_le ((neg_neg_of_pos e).trans_le (h.nonneg t))

theorem super_low (h : Super Y 𝒜 W f u κ) : ∃ W' ≥ W, (∀ k i, .coord k i ∈ W') ∧ ∃ E : _ → ℝ, 0 ≤ E ∧ ∑ l ∈ W', E l ≤ κ ∧ ∀ x ∈ points (G := G) 𝒰 Y.disc W', ∀ N, IsCompact N → ∀ ε > 0,
    ∀ᶠ i in 𝒰, ∀ v : G × SL(m + 1, ℚ_[ℓ]), v ∈ N → ∑ l ∈ W', E l * (Y.gauss.height (.single l 1) + lg (l.abs (x i).2)) - ε ≤ f i (v.1, v.2 • (x i).2) := by
  classical
  obtain ⟨E, pos, deg, low⟩ := h.low
  obtain ⟨W', le, sub, coord⟩ := ((eventually_ge_atTop W).and ((eventually_ge_atTop E.support).and (eventually_ge_atTop (Finset.univ.image (Function.uncurry Wall.coord))))).exists
  have eq (φ : Divisor (m + 1) →ₗ[ℝ] ℝ) : φ E = ∑ l ∈ W', E l * φ (.single l 1) := by
    conv_lhs => rw [← E.sum_single, E.sum_of_support_subset sub _ (by simp)]
    simp only [map_sum, ← Finsupp.smul_single_one _ (E _), map_smul, smul_eq_mul]
  refine ⟨W', le, fun k i => coord (by simp [-Fin.exists_fin_two]), E, pos, le_of_eq_of_le (.trans (Finset.sum_congr rfl fun l _ => ?_) (eq ((.proj 0 + .proj 1) ∘ₗ Divisor.deg)).symm) deg,
    fun x hx N cpt ε e => uniformly fun v mem => ?_⟩
  · obtain ⟨k, _⟩ := l; fin_cases k <;> simp [Divisor.deg]
  obtain ⟨y, hy⟩ := Y.pt.surjective (Ergodic.shift x v)
  have p := hy ▸ Z.shift_mem hx cpt mem
  have p' : Y.pt y ∈ points 𝒰 Y.disc W := ⟨p.1, fun l k => p.2 l (k.imp_left (le ·))⟩
  have := (tendsto_finsetSum W' fun l k => ((Y.tendsto_ord p.1 (l := l) fun _ e => p.2 _ (.inl (e ▸ k))).const_sub (Y.gauss.height (.single l 1))).const_mul (E l)).sub_const ε
  filter_upwards [this.eventually_lt (h.tendsto _ p') (by
    simp only [mul_sub, Finset.sum_sub_distrib, ← eq]
    linarith [low y p', show Y.weight y E = ∑ l ∈ W', E l * Y.ord y l from (eq _).trans (by simp [Forms.weight])]), Z.based.off hx.1] with i l o
  have same (l : Wall (m + 1)) : l.abs ((v i).2 • (x i).2) = l.abs (x i).2 := Leaf.Shtuka.wall_sl_smul o ..
  simpa only [hy, Ergodic.shift, Wall.ord, sub_neg_eq_add, same, lg] using l.le

namespace Centre
variable (C : Centre m r 𝒰 out c Y.disc) {ι : O → Type} [∀ o, Fintype (ι o)] [∀ o, Nonempty (ι o)]

omit Z in
theorem subIn (h : SubOff Y 𝒜 W f) (cpt : IsCompact N) {v : ∀ i, ι (out i) → _} (mem : ∀ᶠ i in 𝒰, ∀ n, v i n ∈ N) : ∀ d > 0, ∀ ε > 0, ∀ᶠ i in 𝒰,
    SubIn {V | ∀ γ ∈ Prod.snd '' N, γ • V ∈ 𝒜} {z ∈ C.sheet i | ∀ l ∈ W, d ≤ l.abs z} ε fun z => -𝔼 n, f i ((v i n).1, (v i n).2 • z) := fun d p ε e => by
  obtain ⟨B, bd, inB⟩ := C.bounded
  obtain ⟨R, R1, _, _, ent⟩ := bd.compact_smul (cpt.image continuous_snd)
  filter_upwards [h R R1 d p ε e, mem, inB] with i h mem inB V l chart aff
  replace inB (z) (k : z ∈ V) := inB z ((l k).1.1.isNearStandardTorsion_of_close C.big) (l k).1.2
  have := (NearSub.sum .univ fun n _ => (h _ (chart _ ⟨_, mem n, rfl⟩) (aff.smul _) (forall_mem_image.2 fun z k =>
    ⟨(ent _ (smul_mem_smul ⟨_, mem n, rfl⟩ (inB z k))).1, by simpa using (l k).1.2, fun w j => ((l k).2 w j).trans (Leaf.Shtuka.wall_sl_smul (bd.log_ne (inB z k)) ..).ge⟩)
      (v i n).1).smul aff.bounded).const_mul (c := (Fintype.card (ι (out i)))⁻¹) (by simp)
  simpa [Fintype.expect_eq_sum_div_card, div_eq_inv_mul] using this

omit Z in
theorem mem_core (level : IsLevel r C.A U) : ∀ᶠ i in 𝒰, ∀ x ∈ C.core i (2 / 5), ∀ k ∈ U, k • x ∈ C.core i (39 / 100) := by
  filter_upwards [C.ball_smul (s := 39 / 100) (t := 2 / 5)] with i move x hx k hk
  have c := (level.iff hx.2).2 hk
  obtain ⟨g, e⟩ : ∃ g, C.A * k.1 = g * C.A := ⟨_, (C.A.nonsing_inv_mul_cancel_right _ C.det.isUnit).symm⟩
  have s := (hx.2.smul_iff (a := g) C.big).1 (by rwa [smul_smul, ← e, mul_smul])
  exact ⟨move x hx.1 k g (fun p q => (s p q).trans (Leaf.negPower_anti (mod_cast C.big))) e, c⟩

noncomputable def smear (f : I → G × Pt (m + 1) → ℝ) (v : ∀ i, ι (out i) → G × SL(m + 1, ℚ_[ℓ])) (i : I) (z : Pt (m + 1)) : ℝ := 𝔼 n, f i ((v i n).1, (v i n).2 • z)

section
variable {v : ∀ i, ι (out i) → G × SL(m + 1, ℚ_[ℓ])} (cpt : IsCompact N) (mem : ∀ᶠ i in 𝒰, ∀ n, v i n ∈ N) {ε t : ℝ} (e : 0 < ε)
include cpt mem e

theorem smear_nonneg (h : Super Y 𝒜 W f u κ) (g : Gaussian Y z) : ∀ᶠ i in 𝒰, -ε ≤ smear f v i (z i) := by
  filter_upwards [mem, super_nonneg Z h g cpt e] with i mem h using Finset.le_expect Finset.univ_nonempty fun n _ => h _ (mem n)

variable (calm : HasGaussianSequences Y (C.ball · 10⁻¹)) (charts : ∀ B, Leaf.Bounded B → 𝒜 ∈ fine B)
include calm charts

theorem jensen_smear {W f u κ : Bool → _} (h : ∀ k, Super Y 𝒜 (W k) (f k) (u k) (κ k)) {ρ : O → ℝ} (ρ0 : ∀ o, 0 < ρ o)
    (high : ∀ᶠ i in 𝒰, ∀ x ∈ C.core i (2 / 5), t ≤ smear (f true) v i x + smear (f false) v i x)
    (near : ∀ p, ∀ᶠ i in 𝒰, ∀ x ∈ C.core i (2 / 5), ∀ z ∈ C.core i (2 / 5), ∀ γ : SL(m + 1, ℚ_[ℓ]), apart (γ • C.A • x) (C.A • z) ≤ ρ (out i) → smear (f p) v i x ≤ smear (f p) v i z + ε) :
    ∃ p, ∀ᶠ i in 𝒰, ∀ z ∈ C.core i (7 / 10), t / 2 - 2 * ε ≤ smear (f p) v i z := by
  have gauss {z : I → _} (h : ∀ᶠ i in 𝒰, z i ∈ C.core i (2 / 5)) := calm.gaussian z (h.mono fun _ h => C.ball_anti (by norm_num) h.1)
  refine (C.jensen (fun B b => fine_moves (p := (· ∈ 𝒜)) b (cpt.image continuous_snd) (charts _ (b.compact_smul (cpt.image continuous_snd))))
    (f := fun p i z => -smear (f p) v i z) (L := ε - t / 2) ρ0 e (fun p ε e => ?_) (fun p => ?_) ?_).imp fun p h => h.mono fun _ h z k => by linarith [h z k]
  · obtain ⟨d, d0, far⟩ := ((W p).eventually_all.2 fun l _ =>
      (NNReal.continuous_coe.tendsto 0).eventually_lt_const (Real.rpow_pos_of_pos Leaf.ell_gt_zero (-Y.gauss.height (.single l 1)))).exists_gt
    filter_upwards [C.subIn (h p).sub cpt mem d d0 ε e, uniformly (p := fun i => (· ∈ C.core i (2 / 5))) (q := fun _ z => ∀ l ∈ W p, (d : ℝ) ≤ l.abs z) fun z h =>
      (W p).eventually_all.2 fun l k => ((gauss h).abs l).eventually_const_le (far l k)] with i sub far
    exact sub.subset fun z h => ⟨⟨h.2, h.1.2.1⟩, fun l k => NNReal.coe_le_coe.1 (far z h l k)⟩
  · exact (uniformly (p := fun i => (· ∈ C.core i (2 / 5))) (q := (-ε ≤ smear (f p) v · ·)) fun _ k => smear_nonneg Z cpt mem e (h p) (gauss k)).mono fun _ h =>
      ⟨ε, forall_mem_image.2 fun z k => neg_le.1 (h z k)⟩
  filter_upwards [high, eventually_all.2 near] with i high near x hx
  obtain ⟨p, l⟩ : ∃ p, t / 2 ≤ smear (f p) v i x := by by_contra! h; linarith [h true, h false, high x hx]
  exact ⟨p, fun z hz γ o => by linarith [near p x hx z hz γ o]⟩

theorem harnack_smear [NeZero q] (det : ‖C.A.det‖ = q) (h : Super Y 𝒜 W f u κ) (t0 : 0 ≤ t) (high : ∀ᶠ i in 𝒰, ∀ z ∈ C.core i (7 / 10), t - 2 * ε ≤ smear f v i z)
    (gx : Gaussian Y z) (cx : Central 𝒰 C.u (C.A • z ·)) (close : ∀ᶠ i in 𝒰, Close r (C.A • z i)) : ∀ᶠ i in 𝒰, t / 4 ≤ smear f v i (z i) + κ * ((3 * m + 5) * q) + 5 * ε := by
  obtain ⟨W', le, coord, E, E0, deg, low⟩ := super_low Z h
  have zero {z} (g : Gaussian Y z) : Tendsto (fun i => ∑ l ∈ W', E l * (Y.gauss.height (.single l 1) + lg (l.abs (z i)))) 𝒰 (𝓝 0) := by
    simpa [Real.logb_rpow Leaf.ell_gt_zero Leaf.ell_gt.ne', lg] using tendsto_finsetSum W' fun l _ =>
      (((g.abs l).logb (b := ℓ) (Real.rpow_pos_of_pos Leaf.ell_gt_zero _).ne').const_add (Y.gauss.height (.single l 1))).const_mul (E l)
  simp only [mul_add, Finset.sum_add_distrib] at zero low
  refine (C.harnack det (fun B b => fine_moves (p := (· ∈ 𝒜)) b (cpt.image continuous_snd) (charts _ (b.compact_smul (cpt.image continuous_snd)))) (coord 0 0) E0
    (f := smear f v) (L := ∑ l ∈ W', E l * Y.gauss.height (.single l 1) - 3 * ε) t0 e (fun d p ε e => ?_) (fun d p => uniformly fun z h => ?_) ?_ cx (close.and gx.base)
    fun l _ => ?_).mp (((zero gx).eventually_const_le (neg_neg_of_pos e)).mono fun i a b => ?_)
  · exact (C.subIn h.sub cpt mem d p ε e).mono fun _ h => h.subset fun z h => ⟨h.1, fun l k => h.2 l (le k)⟩
  · obtain ⟨B, ⟨R, R1, _, _, bd⟩, inB⟩ := C.bounded
    filter_upwards [mem, low (fun i => (1, z i)) ⟨⟨⟨{1}, by simp⟩, ⟨R, R1, by filter_upwards [h, inB] with i h k using (bd _ (k _ (h.1.1.isNearStandardTorsion_of_close C.big) h.1.2)).1⟩,
      h.mono fun _ h => h.1.2⟩, fun l k => ⟨d, p, h.mono fun _ h => h.2 l (k.elim id fun ⟨_, e⟩ => e ▸ coord _ _)⟩⟩ N cpt ε e] with i mem h
    exact Finset.le_expect Finset.univ_nonempty fun n _ => le_trans (by linarith) (h _ (mem n))
  · filter_upwards [high, uniformly (p := fun i => (· ∈ C.ball i (7 / 10))) (q := fun _ z => ∑ l ∈ W', E l * Y.gauss.height (.single l 1) + ∑ l ∈ W', E l * lg (l.abs z) ≤ ε)
      fun z h => (zero (calm.gaussian z (h.mono fun _ h => C.ball_anti (by norm_num) h))).eventually_le_const e] with i a b z h k
    linarith [a z ⟨h, k⟩, b z h]
  · simpa using (gx.tidy (g := 1) ⟨{1}, by simp⟩).avoids univ l trivial
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] at b
  linarith [mul_le_mul_of_nonneg_right deg (show (0 : ℝ) ≤ (3 * m + 5) * q by positivity)]

end

omit Z in
theorem super_degree (h : Super Y 𝒜 W f u κ) : 0 ≤ κ :=
  let ⟨_, p, l, _⟩ := h.low; (add_nonneg (Divisor.deg_nonneg p 0) (Divisor.deg_nonneg p 1)).trans l

theorem exists_near (calm : HasGaussianSequences Y (C.ball · 10⁻¹)) (h : Super Y 𝒜 W f u κ) (cpt : IsCompact N) {ε} (e : 0 < ε) : ∃ δ : O → ℝ, (∀ o, 0 < δ o) ∧ ∀ᶠ i in 𝒰,
    ∀ x ∈ C.core i (2 / 5), ∀ z ∈ C.core i (2 / 5), ∀ g a b, (g, a) ∈ N → (g, b) ∈ N → apart (a • x) (b • z) < δ (out i) → f i (g, a • x) < f i (g, b • z) + ε := by
  obtain ⟨S, δ, pos, near⟩ := h.near
  suffices ∀ᶠ i in 𝒰, ∀ a : Bool → Pt (m + 1) × G × SL(m + 1, ℚ_[ℓ]), ((∀ p, (a p).1 ∈ C.core i (2 / 5) ∧ (a p).2 ∈ N) ∧ (a true).2.1 = (a false).2.1 ∧
      apart ((a true).2.2 • (a true).1) ((a false).2.2 • (a false).1) < δ (out i)) →
        f i ((a true).2.1, (a true).2.2 • (a true).1) < f i ((a false).2.1, (a false).2.2 • (a false).1) + ε from
    ⟨δ, (pos · |>.2), this.mono fun i h x hx z hz g a b ha hb l => h (cond · (x, g, a) (z, g, b)) ⟨Bool.rec ⟨hz, hb⟩ ⟨hx, ha⟩, rfl, l⟩⟩
  refine uniformly fun a g => ?_
  have x (p) := tidy_points (gaussian_shift Z (calm.gaussian (a · p |>.1) (g.mono fun _ h => C.ball_anti (by norm_num) (h.1 p).1.1)) cpt (g.mono fun _ h => (h.1 p).2)) W
  simp only [Equiv.apply_symm_apply] at x
  refine (h.tendsto _ (x true)).eventually_lt ((h.tendsto _ (x false)).add_const ε) ((near _ (x false) _ (x true) 1 (one_mem _) ?_).trans_lt (lt_add_of_pos_right _ e))
  exact g.mono fun i h => ⟨by simpa [h.2.1] using mem_of_mem_nhds (pos (out i)).1, by simpa [dist_eq_norm, apart] using h.2.2⟩

theorem bernstein [IsTopologicalGroup G] [NeZero q] (det : ‖C.A.det‖ = q) (calm : HasGaussianSequences Y (C.ball · 10⁻¹)) (charts : ∀ B, Leaf.Bounded B → 𝒜 ∈ fine B) (level : IsLevel r C.A U)
    {W f u κ : Bool → _} (h : ∀ k, Super Y 𝒜 (W k) (f k) (u k) (κ k)) (cpt : IsCompact N) {y x : I → Pt (m + 1)} (hy : ∀ᶠ i in 𝒰, y i ∈ C.core i (7 / 10)) (gx : Gaussian Y x)
    (cx : Central 𝒰 C.u (C.A • x ·)) (close : ∀ᶠ i in 𝒰, Close r (C.A • x i)) (t : ℝ) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ i in 𝒰, ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (k : ι → SL(m + 1, ℚ_[ℓ])), (∀ n, k n ∈ U) ∧ ∀ v : G × SL(m + 1, ℚ_[ℓ]),
      (v ∈ N ∧ ∀ z ∈ C.core i (39 / 100), t ≤ f true i (v.1, v.2 • z) + f false i (v.1, v.2 • z)) →
        t ≤ 2 * (𝔼 n, f true i (v.1, (v.2 * k n) • y i)) + 8 * ((𝔼 n, f false i (v.1, (v.2 * k n) • x i)) + κ false * ((3 * m + 5) * q)) + 42 * ε := by
  obtain ⟨M, big, mem⟩ : ∃ M, IsCompact M ∧ ∀ v ∈ N, ∀ k ∈ U, (v.1, v.2 * k) ∈ M :=
    ⟨_, cpt.mul ((isCompact_singleton (x := (1 : G))).prod level.compact), fun v h k u => ⟨v, h, (1, k), ⟨rfl, u⟩, Prod.ext (mul_one _) rfl⟩⟩
  choose δ pos near using fun k => C.exists_near Z calm (h k) big e
  choose ι _ _ k hk ρ ρ0 H using fun o => level.exists_sample C.det (cpt.image continuous_snd) (half_pos (lt_min (pos true o) (pos false o)))
  suffices ∀ᶠ i in 𝒰, ∀ v : G × SL(m + 1, ℚ_[ℓ]), (v ∈ N ∧ ∀ z ∈ C.core i (39 / 100), t ≤ f true i (v.1, v.2 • z) + f false i (v.1, v.2 • z)) →
      t ≤ 2 * (𝔼 n, f true i (v.1, (v.2 * k (out i) n) • y i)) + 8 * ((𝔼 n, f false i (v.1, (v.2 * k (out i) n) • x i)) + κ false * ((3 * m + 5) * q)) + 42 * ε from
    this.mono fun i h => ⟨ι (out i), inferInstance, inferInstance, k (out i), hk _, h⟩
  refine uniformly fun v hv => ?_
  let w (i n) := ((v i).1, (v i).2 * k (out i) n)
  replace mem : ∀ᶠ i in 𝒰, ∀ n, w i n ∈ M := hv.mono fun i h n => mem _ h.1 _ (hk _ n)
  change ∀ᶠ i in 𝒰, t ≤ 2 * smear (f true) w i (y i) + 8 * (smear (f false) w i (x i) + _) + _
  have κ0 := mul_nonneg (super_degree (h false)) (show (0 : ℝ) ≤ (3 * m + 5) * q by positivity)
  have y0 := smear_nonneg Z big mem e (h true) (calm.gaussian y (hy.mono fun _ h => C.ball_anti (by norm_num) h.1))
  have x0 := smear_nonneg Z big mem e (h false) gx
  obtain neg | t0 := le_total t 0; · filter_upwards [x0, y0] with i a b; linarith
  refine (C.jensen_smear Z (t := t) big mem e calm charts h ρ0 ?_ fun p => ?_).elim fun p high => ?_
  · filter_upwards [hv, C.mem_core level] with i hv move x hx
    rw [smear, smear, ← Finset.expect_add_distrib]
    exact Finset.le_expect Finset.univ_nonempty fun n _ => by simpa only [w, mul_smul] using hv.2 _ (move x hx _ (hk _ n))
  · filter_upwards [near p, mem, hv] with i near mem hv x hx z hz γ o
    obtain ⟨π, H⟩ := H _ x z γ hx.2 hz.2 o
    rw [smear, smear, ← Fintype.expect_const (ι := ι (out i)) ε, ← Finset.expect_add_distrib, ← Fintype.expect_equiv π _ _ fun _ => rfl]
    exact Finset.expect_le_expect fun n _ => (near x hx z hz (v i).1 (w i (π n)).2 (w i n).2 (mem (π n)) (mem n)
      ((H _ ⟨_, hv.1, rfl⟩ n).trans_lt ((half_lt_self (lt_min (pos true _) (pos false _))).trans_le (by cases p <;> simp)))).le
  cases p; swap; · filter_upwards [high, hy, x0] with i a k b; linarith [a _ k]
  filter_upwards [y0, C.harnack_smear Z big mem e calm charts det (h false) (by positivity) high gx cx close] with i a b; linarith

end Centre
end SteinbergForms.Canonical.Graph

import Gln.GaussianModel.SteinbergForms.HodgeMetric.GaussUnits.Potential.SheetMean
import Gln.GaussianModel.SteinbergForms.HodgeMetric.GaussUnits.Potential.Polydisc
import Gln.GaussianModel.SteinbergForms.HodgeMetric.GaussUnits.Potential.Neighbourhoods

noncomputable section
namespace SteinbergForms.Atom
open GaussianFoundations hiding deg
open Maass RankTwoForms ValuedField Filter Topology Set Filling
open SteinbergRankThree (Bop)
open SteinbergRankThree.Bop (Deep)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Pt)
open SteinbergForms.Leaf.Potential (Affine Centred log_negPower)
open Filling.Cells (apart)
open Divisor (deg)
open scoped MatrixGroups NNReal Pointwise
set_option linter.unusedSectionVars false
variable [SteinbergRankThree.Datum] {m : ℕ} {K : Lin} [Tensor K] [ValuedField K] {G I O : Type} [Group G] [TopologicalSpace G] {𝒰 : Ultrafilter I}
  {Γ : Subgroup (G × SL(m + 1, ℚ_[ℓ]))} {V : ValuedPow 𝒰 1 K} {out : I → O} {b : O → Leaf.Roots SteinbergRankThree.Half.Cl} {Y : Filled Γ V out b}
  {𝒜 : Set (Set (Pt (m + 1)))} {W : Finset (Wall (m + 1))} {f : I → G × Pt (m + 1) → ℝ} {u : (I → G × Pt (m + 1)) → ℝ} {κ : ℝ} {e : O → ℝ} {B D : Set (Pt (m + 1))}

theorem exists_rep (m) : ∃ ρ : Pt m → Pt m, ∀ z, (∀ γ : SL(m, ℚ_[ℓ]), ρ (γ • z) = ρ z) ∧ (∃ γ : SL(m, ℚ_[ℓ]), γ • z = ρ z) ∧ ‖(ρ z).entry‖ ≤ (‖z.entry‖ + 1) / 2 := by
  have : Nonempty (Pt m) := ⟨.torsion _ 0⟩
  have H (S : Set (Pt m)) (n : S.Nonempty) : ∃ x ∈ S, ∀ z ∈ S, ‖x.entry‖ ≤ (‖z.entry‖ + 1) / 2 := by
    have le (z) (h : z ∈ S) := csInf_le (s := (‖·.entry‖) '' S) ⟨0, forall_mem_image.2 fun _ _ => norm_nonneg _⟩ ⟨z, h, rfl⟩
    obtain ⟨_, ⟨x, h, rfl⟩, l⟩ := exists_lt_of_csInf_lt (n.image _) (left_lt_add_div_two.2 ((le _ n.some_mem).trans_lt
      ((pi_norm_lt_iff one_pos).2 fun _ => (pi_norm_lt_iff one_pos).2 fun _ => Leaf.Roots.norm_lt_one _)))
    exact ⟨x, h, fun z h => by linarith [le z h]⟩
  choose! ρ a b using H
  exact ⟨fun z => ρ (MulAction.orbit SL(m, ℚ_[ℓ]) z), fun z => have h := MulAction.mem_orbit_self (M := SL(m, ℚ_[ℓ])) z; ⟨by simp, a _ ⟨z, h⟩, b _ ⟨z, h⟩ z h⟩⟩

theorem abs_eq_form {z : Pt (m + 1)} (o : Leaf.Roots.log z.base ≠ 0) (k j) : ‖z.form k ((1 : Leaf.Potential.Axes m) k j)‖₊ = (Wall.coord k j).abs z :=
  ((z.wall_eq o k (Pi.single j 1)).trans (by congr 2; ext i; simp [Matrix.one_apply, Pi.single_apply, eq_comm, apply_ite])).symm

theorem coord_le_one {z : Pt (m + 1)} (o : Leaf.Roots.log z.base ≠ 0) (k j) : (Wall.coord k j).abs z ≤ 1 := (Finset.le_sup (Finset.mem_univ j)).trans (z.sup_wall o k).le

variable (X : SpectralGapData Γ) (Z : Sized Y)
include Z

theorem Super.exists_low (h : Super Y 𝒜 W f u κ) : ∃ W' ≥ W, ∃ E : _ → ℝ, 0 ≤ E ∧ ∑ l ∈ W', E l ≤ κ ∧ ∀ (w : Walk O Γ), ∀ x ∈ points 𝒰 Y.disc W', ∀ δ > 0,
    ∀ᶠ i in 𝒰, ∑ l ∈ W', E l * (Y.gauss.height (.single l 1) - l.ord (x i).2) - δ ≤ along out w f i (x i) := by
  classical
  obtain ⟨E, p, d, low⟩ := h.low
  have sum (φ : Divisor _ →ₗ[ℝ] ℝ) : φ E = ∑ l ∈ W ∪ E.support, E l * φ (.single l 1) := by
    simp only [← smul_eq_mul, ← map_smul, ← map_sum, Finsupp.smul_single_one]
    rw [← Finsupp.sum_of_support_subset _ Finset.subset_union_right Finsupp.single (by simp), Finsupp.sum_single]
  refine ⟨W ∪ E.support, le_sup_left, E, p, le_of_eq_of_le (.trans ?_ (sum (LinearMap.proj 0 ∘ₗ deg + LinearMap.proj 1 ∘ₗ deg)).symm) d, fun w x hx δ o => ?_⟩
  · exact Finset.sum_congr rfl fun l _ => by simp [deg, ← Fin.sum_univ_two (Pi.single l.side _)]
  refine (Weight.eventually_forall (P := fun _ => G) (p := fun i g => ∑ l ∈ W ∪ E.support, E l * (Y.gauss.height (.single l 1) - l.ord (x i).2) - δ ≤ f i (w.step g (x i)))
    fun g => ?_).mono fun i h => mem_Ici.1 ((convex_Ici _).sum_mem (z := fun g => f i (w.step g (x i))) (w.nonneg (out i)) (w.sum _) fun g _ => h g)
  have s := Z.step_mem hx w g (x · |>.1)
  obtain ⟨y, e⟩ := Y.pt.surjective fun i => w.step (g i) (x i)
  rw [← e] at s; specialize low y (points_anti le_sup_left s); rw [← LinearMap.sub_apply, sum] at low
  filter_upwards [Z.based.off hx.1, ((tendsto_finsetSum (W ∪ E.support) fun l k => ((Y.tendsto_ord s.1 (l := l) fun _ e => s.2 _ (.inl (e ▸ k))).const_sub
    (Y.gauss.height (.single l 1))).const_mul (E l)).sub_const δ).eventually_lt (h.tendsto _ (points_anti le_sup_left s))
      ((sub_lt_self _ o).trans_le (by simpa [Forms.weight] using low))] with i o h
  simpa [e, Walk.step, Wall.ord, Wall.abs_sl_smul o] using h.le

open Leaf.Potential in
set_option maxHeartbeats 800000 in
theorem Super.harnack {ℬ} (h : Super Y ℬ W f u κ) (charts : ∀ B, Leaf.Bounded B → 𝒜 ∈ fine B) (disc : ∀ i, ∃ (c : _) (q : ℚ), Y.disc i = {y | ‖y - c‖₊ ≤ Leaf.pw q})
    {w : Walk O Γ} (sub : SubOff Y 𝒜 W (along out w f)) {a : I → _} {C} (bd : ∀ i j ρ, Leaf.gauss ρ ((a : I → Fin 2 × Fin m → _) i j) ≤ C) (st : Leaf.Steady D) {Λ t ε : ℝ}
    (aff : ∀ z ∈ D, ∀ k, Leaf.pw Λ ≤ (Wall.coord k 0).abs z) (Λ0 : 0 ≤ Λ) (t0 : 0 ≤ t) (ε0 : 0 < ε) {r s : ℚ} (rs : (r : ℝ) + 1 ≤ s)
    (inD : ∀ᶠ i in 𝒰, polydisc 1 (Y.disc i) (a i) r ⊆ D)
    (high : ∀ x ∈ points 𝒰 Y.disc W, (∀ᶠ i in 𝒰, (x i).2 ∈ polydisc 1 (Y.disc i) (a i) s) → ∀ᶠ i in 𝒰, t ≤ along out w f i (x i))
    {x} (tidy : Tidy Y x) (hx : ∀ᶠ i in 𝒰, (Y.pt x i).2 ∈ polydisc 1 (Y.disc i) (a i) (r + 1)) {L : ℝ}
    (inv : ∀ x ∈ points 𝒰 Y.disc W, ∀ y ∈ points 𝒰 Y.disc W, (∀ i, ∃ γ : SL(m + 1, ℚ_[ℓ]), γ • (x i).2 = (y i).2) →
      ∀ ε > 0, ∀ᶠ i in 𝒰, |along out w f i (y i) - along out w f i (x i)| ≤ ε) (top : ∀ᶠ i in 𝒰, along out w f i (Y.pt x i) ≤ L) :
    t / (s - r) ^ (2 * m) ≤ L + κ * Λ + 4 * ε := by
  classical
  obtain ⟨⟨F, le, E, E0, size, low⟩, ρ, hρ⟩ := And.intro ((h.mono (W' := W ∪ .image (Function.uncurry Wall.coord) .univ) le_sup_left le_rfl).exists_low Z) (exists_rep (m + 1))
  obtain ⟨le, coords⟩ := Finset.union_subset_iff.1 le
  obtain ⟨η, η0, ηε⟩ := exists_pos_mul_lt ε0 (F.card * Λ)
  have k0 (l) : 0 ≤ E l + η := add_nonneg (E0 l) η0.le
  obtain ⟨k, hk⟩ : ∃ k, ∑ l ∈ F, (E l + η) = k := ⟨_, rfl⟩
  let o (l : Wall (m + 1)) (z) := Y.gauss.height (.single l 1) - l.ord z
  let H (z : Pt (m + 1)) := ∑ l ∈ F, (E l + η) * (o l z + (Wall.coord l.side 0).ord z)
  obtain ⟨Q, big⟩ := (F.eventually_all.2 fun l _ => (tendsto_id.const_mul_atTop η0).eventually_ge_atTop (1 + t + η * (F.card + Y.gauss.height (.single l 1)))).exists
  let R := {z : Pt (m + 1) | ∀ l ∈ F, Leaf.pw (Q + 1) ≤ l.abs z}
  let σ (i z) := if ρ z ∈ R then max (-along out w f i (1, ρ z) + H (ρ z)) (k * Λ - t) else k * Λ - t
  have abs {z : Pt (m + 1)} (o : Leaf.Roots.log z.base ≠ 0) (l : Wall _) : l.abs (ρ z) = l.abs z := by obtain ⟨γ, e⟩ := (hρ z).2.1; rw [← e, Wall.abs_sl_smul o]
  have eq {z : Pt (m + 1)} (n : Leaf.Roots.log z.base ≠ 0) (i) : σ i z = if z ∈ R then max (-along out w f i (1, ρ z) + H z) (k * Λ - t) else k * Λ - t := by
    simp only [σ, R, H, o, Wall.ord, mem_ofPred_eq, abs n]
  have pts {z : I → Pt (m + 1)} : (∃ r < 1, ∀ᶠ i in 𝒰, ‖(z i).entry‖ ≤ r) → (∀ᶠ i in 𝒰, (z i).base ∈ Y.disc i ∧ z i ∈ R) → (fun i => ((1 : G), ρ (z i))) ∈ points 𝒰 Y.disc F :=
    fun ⟨r, l, b⟩ h => ⟨⟨⟨{1}, by simp⟩, ⟨(r + 1) / 2, by linarith, b.mono fun i b => by grw [(hρ _).2.2, b]⟩, h.mono fun i h => let ⟨γ, e⟩ := (hρ (z i)).2.1; by simpa [← e] using h.1⟩,
      fun l k => ⟨_, Leaf.negPower_pos (Q + 1), by
        filter_upwards [h, Z.based.log_ne] with i h o using (h.2 l (k.elim id fun k => coords (by simpa using k))).trans (abs (o _ h.1) l).ge⟩⟩
  have ord {l : Wall (m + 1)} {z} : l.ord z = -lg (l.abs z) := rfl
  have aff' : Affine 1 D := fun k => ⟨_, Leaf.negPower_pos Λ, fun z m => (aff z m k).trans (abs_eq_form (st.log_ne m) ..).ge⟩
  have neg {δ} (p : 0 < δ) : ∀ᶠ i in 𝒰, ∀ z : Pt (m + 1), z.base ∈ Y.disc i ∧ z ∈ R → ∀ l ∈ F, o l z ≤ δ := by
    have : Nonempty (Pt (m + 1)) := ⟨.torsion _ 0⟩
    refine Weight.eventually_forall fun z => Ultrafilter.eventually_imp.2 fun h => F.eventually_all.2 fun l k => ?_
    have T : Tendsto (fun i => sideSize (z i).base.size l.side) 𝒰 (𝓝 (sideSize (Y.toric.size 1) l.side)) := by
      simp only [sideSize]; split; exacts [by simp, Z.based.size (h.mono fun _ => And.left)]
    filter_upwards [h, Z.based.log_ne, ((tendsto_const_nhds (x := ‖l.form‖)).rpow T (.inl (by simp [l.ne_zero]))).eventually_le_const
      ((Z.height l).ge.trans_lt (Real.rpow_lt_rpow_of_exponent_lt Leaf.ell_gt (lt_add_of_pos_right _ p)))] with i h n b
    have := (Real.logb_le_iff_le_rpow Leaf.ell_gt (NNReal.coe_pos.2 ((Leaf.negPower_pos _).trans_le (h.2 l k)))).2 ((Wall.abs_le (n _ h.1) l).trans b)
    simp only [o, Wall.ord]; linarith
  have HΛ {z} (m : z ∈ D) : H z ≤ ∑ l ∈ F, (E l + η) * o l z + k * Λ := by
    rw [← hk, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun l _ => (mul_add ..).trans_le (add_le_add_right (mul_le_mul_of_nonneg_left (neg_le.1 (neg_le_log₂ (aff z m _))) (k0 l)) _)
  have up {B} (b : Leaf.Bounded B) {δ} (p : 0 < δ) : ∀ᶠ i in 𝒰, ∀ z ∈ B ∩ polydisc 1 (Y.disc i) (a i) r ∩ R, -along out w f i (1, ρ z) + H z ≤ k * Λ + δ + η * ∑ l ∈ F, o l z := by
    have : Nonempty (Pt (m + 1)) := ⟨.torsion _ 0⟩
    obtain ⟨_, l, _, -, b⟩ := b
    refine Weight.eventually_forall fun z => Ultrafilter.eventually_imp.2 fun h => ?_
    filter_upwards [low w _ (pts ⟨_, l, h.mono fun _ h => (b _ h.1.1).1⟩ (h.mono fun _ h => ⟨h.1.2.1, h.2⟩)) δ p, h, inD] with i a h d
    simp only [show ∀ l : Wall _, l.ord (ρ (z i)) = l.ord (z i) by simp [ord, abs (st.log_ne (d h.1.2))]] at a
    have := HΛ (d h.1.2); simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum] at this; linarith
  have same {B} (b : Leaf.Bounded B) {δ} (p : 0 < δ) : ∀ᶠ i in 𝒰, ∀ z : Pt (m + 1), z ∈ B ∧ z.base ∈ Y.disc i ∧ z ∈ R →
      |along out w f i (1, z) - along out w f i (1, ρ z)| ≤ δ := by
    have : Nonempty (Pt (m + 1)) := ⟨.torsion _ 0⟩
    obtain ⟨_, l, _, -, b⟩ := b
    refine Weight.eventually_forall fun z => Ultrafilter.eventually_imp.2 fun h => ?_
    have e := h.mono fun _ h => (b _ h.1).1
    exact (inv (fun i => (1, z i)) ⟨⟨⟨{1}, by simp⟩, ⟨_, l, e⟩, h.mono fun _ h => h.2.1⟩,
      fun l k => ⟨_, Leaf.negPower_pos (Q + 1), h.mono fun _ h => h.2.2 l (k.elim (le ·) fun k => coords (by simpa using k))⟩⟩ _
      (points_anti le (pts ⟨_, l, e⟩ (h.mono fun _ => And.right))) (fun _ => (hρ _).2.1) δ p).mono fun _ => (abs_sub_comm ..).trans_le
  have key := Atom.harnack (l := 𝒰.1) (σ := σ) (L := k * Λ) (𝒜 := {U | U ∈ 𝒜 ∧ (∀ l ∈ F, (∀ z ∈ U, l.abs z < Leaf.pw Q) ∨ ∀ z ∈ U, Leaf.pw (Q + 1) ≤ l.abs z) ∧
      ∀ k a b, Leaf.Above U (‖·.form k b‖₊) → Leaf.Leading U fun z => z.form k a / z.form k b}) st aff'
    (fun B b => Eventually.and (charts B b) ((F.eventually_all.2 fun l _ => (slow_wall b l.side l.form).le_or_ge (Leaf.powNeg_lt_powNeg_iff.2 (lt_add_one Q))).and (fine_ratio b)))
    rs t0 bd disc inD (fun i γ z => by simp only [σ, (hρ z).1]) (fun B b δ p => ?_) (fun B b δ p => ?_) fun B b δ p => ?_
  · obtain ⟨_, l, ent⟩ := tidy.entry
    obtain ⟨B, b, inB⟩ := Z.exists_bounded l
    have T (l : Wall _) := tidy.ord l ▸ Y.tendsto_ord tidy.proper (tidy.avoids {l})
    have far : ∀ᶠ i in 𝒰, (Y.pt x i).2 ∈ R := F.eventually_all.2 fun l k => (tidy.abs l).eventually_const_le (u := (Leaf.pw (Q + 1) : ℝ)) <| by
      rw [coe_power₂, Real.rpow_lt_rpow_left_iff Leaf.ell_gt]; have := big l k; dsimp only [id] at this; nlinarith [F.card.cast_nonneg (α := ℝ)]
    have zero : Tendsto (H <| Y.pt x · |>.2) 𝒰 (𝓝 _) := tendsto_finsetSum F fun l _ => (((T l).const_sub _).add (T _)).const_mul (E l + η)
    refine eventually_const (f := 𝒰.1) |>.1 ?_
    filter_upwards [key B b ε ε0, ent, inB, hx, far, top, inv _ (tidy_points tidy _) _ (points_anti le (pts tidy.entry (tidy.base.and far))) (fun _ => (hρ _).2.1) ε ε0,
      zero.eventually_const_le (u := -ε) (by simpa [Y.gauss_height])] with i h ent inB hx far top inv zero
    replace inB := inB _ ent hx.1
    specialize h _ inB hx; rw [eq (b.log_ne inB), ite_eq_left far] at h
    replace h := le_sup_left.trans h; rw [← hk, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at h
    linarith [mul_le_mul_of_nonneg_right size Λ0, le_of_abs_le inv]
  · have ⟨_, l, _, _, ent⟩ := b
    filter_upwards [up b one_pos, neg one_pos, inD, sub _ l _ (Leaf.negPower_pos (Q + 1)) (δ / 4) (by positivity), same b (show 0 < δ / 4 by positivity)]
      with i up neg inD sub same U ⟨chart, walls, ratio⟩ inU aff
    have const := (NearSub.const (U := U) (k * Λ - t)).mono (half_pos p).le |>.rough (half_pos p)
    rw [mul_div_cancel₀ _ two_ne_zero] at const
    replace eq (z) (m : z ∈ U) := eq (b.log_ne (inU m).1) i
    by_cases! h : ∀ l ∈ F, ∀ z ∈ U, Leaf.pw (Q + 1) ≤ l.abs z; swap
    · obtain ⟨l, hl, y, m, lt⟩ := h
      refine const.congr fun z hz => ((eq z hz).trans (ite_eq_right_iff.2 fun far => max_eq_right ?_)).symm
      have := Finset.single_le_sum (fun l k => sub_nonneg.2 (neg z ⟨(inU hz).2.1, far⟩ l k)) hl
      have c := log_le_log₂ ((Leaf.negPower_pos _).trans_le (far l hl)) ((walls l hl).resolve_right (lt.not_ge <| · y m) z hz).le
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_one, show o l z = _ - -lg (l.abs z) from rfl] at this
      rw [log_negPower] at c; have d := big l hl; dsimp only [id] at d
      linear_combination up z ⟨inU hz, far⟩ + η * (this + c) + d + η0.le
    have far (z) (m : z ∈ U) : z ∈ R := (h · · z m)
    have logs : H ∈ Schwarz.logs U := Schwarz.logs_congr (sum_mem (t := F) fun l k => Submodule.smul_mem _ (E l + η) (add_mem (Schwarz.const_mem_logs (Y.gauss.height (.single l 1)))
      (Schwarz.mem_logs (ρ := fun z => l.abs z / (Wall.coord l.side 0).abs z) ⟨_, ratio l.side (algebraMap _ _ ∘ l.form) _ ((aff' l.side).subset fun _ m => inD (inU m).2),
        fun z m => by rw [nnnorm_div, abs_eq_form (aff.1.log_ne m), ← z.wall_eq (aff.1.log_ne m)]; rfl⟩ ⟨_, Leaf.negPower_pos _, fun z m => (h l k z m).trans
          (le_div_self zero_le (((aff' _).pos (inD (inU m).2)).trans_eq (abs_eq_form (aff.1.log_ne m) ..)) (coord_le_one (aff.1.log_ne m) ..))⟩))) fun z m => by
      rw [Finset.sum_apply]; refine Finset.sum_congr rfl fun l k => congrArg _ ?_
      simp only [o, ord, Pi.add_apply, log_div₂ ((Leaf.negPower_pos _).trans_le (h l k z m)).ne' (((aff' _).pos (inD (inU m).2)).trans_eq (abs_eq_form (aff.1.log_ne m) ..)).ne']; ring
    have main := (((sub U chart aff (fun z m => ⟨(ent z (inU m).1).1, (inU m).2.1, fun l k => h l (le k) z m⟩) 1).near (f := fun z => -along out w f i (1, ρ z)) (ε := δ / 2)
      fun z m => (congrArg _ (neg_sub_neg ..)).trans_le (same z ⟨(inU m).1, (inU m).2.1, far z m⟩)).add_logs logs).rough (half_pos p)
    rw [mul_div_cancel₀ _ two_ne_zero] at main
    refine .congr ?_ fun z m => ((eq z m).trans (ite_eq_left (far z m))).symm
    exact add_zero δ ▸ .of_touch fun z _ => (le_total (-along out w f i (1, ρ z) + H z) (k * Λ - t)).elim (fun l => ⟨_, const, by rw [max_eq_right l, add_zero], by simp⟩)
      fun l => ⟨_, main, by rw [max_eq_left l, add_zero], by simp⟩
  · obtain ⟨c, c0, l⟩ := exists_pos_mul_lt p (1 + η * F.card)
    filter_upwards [up b c0, neg c0] with i up neg z x y
    rw [eq (b.log_ne x)]; split_ifs with far; swap; linarith
    refine max_le ?_ (by linarith); grw [up z ⟨⟨x, y⟩, far⟩, F.sum_le_card_nsmul _ _ (neg z ⟨y.1, far⟩), nsmul_eq_mul]; linarith
  obtain ⟨c, c0, l⟩ := exists_pos_mul_lt p k
  have : Nonempty (Pt (m + 1)) := ⟨.torsion _ 0⟩
  have ⟨_, r1, _, _, ent⟩ := b
  filter_upwards [neg c0, Weight.eventually_forall (l := 𝒰) (p := fun i z => z ∈ B ∩ polydisc 1 (Y.disc i) (a i) s ∩ R → t ≤ along out w f i (1, ρ z)) fun z =>
    Ultrafilter.eventually_imp.2 fun h => high _ (points_anti le (pts ⟨_, r1, h.mono fun _ h => (ent _ h.1.1).1⟩ (h.mono fun _ h => ⟨h.1.2.1, h.2⟩)))
      (h.mono fun i h => let ⟨γ, e⟩ := (hρ (z i)).2.1; e ▸ (smul_mem_polydisc γ).2 h.1.2), inD] with i neg high inD z x y
  rw [eq (b.log_ne x)]; split_ifs with far; swap; linarith
  refine max_le ?_ (by linarith)
  grw [← high z ⟨⟨x, y⟩, far⟩, HΛ (inD (polydisc_anti (by linarith) y)), Finset.sum_le_sum fun l m => mul_le_mul_of_nonneg_left (neg z ⟨y.1, far⟩ l m) (k0 l),
    ← Finset.sum_mul, hk]; linarith

end SteinbergForms.Atom

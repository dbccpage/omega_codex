import Gln.GaussianModel.SteinbergForms.Leaf.PotentialTheory.VerticesOverVertex

noncomputable section
namespace SteinbergForms.Leaf.Potential
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl)
open Filter Set Matrix
open Roots (log)
open scoped NNReal MatrixGroups Topology Pointwise
variable [SteinbergRankThree.Datum] {m : ℕ} {M : Axes m} {A : Annulus} {U Y : Set (Pt (m + 1))} {φ G : Pt (m + 1) → ℝ} {L τ : ℝ} {z : Pt (m + 1)} {j : Fin 2 × Fin m}

theorem Peaks.add {E} (h : Peaks U φ E) (k : Harmonic U G) : Peaks U (fun z => φ z + G z) E := fun T e H o => by simpa only [add_assoc] using h T e _ (k.add o)

theorem free_shear {S ι : Type} [Fintype ι] {l : Filter S} {t : ι → S → Cl} (h : Free l t) {i} {e : ι → ℤ} (o : e i = 0) : Free l fun j z => t j z * t i z ^ e j := fun F p => by
  classical
  obtain ⟨N, le⟩ := (F.support.eventually_all.2 fun d _ => eventually_ge_atTop (-∑ j, e j * d j)).exists
  obtain ⟨d, u⟩ := MvPolynomial.ne_zero_iff.1 p
  have inj : Function.Injective fun d : ι →₀ ℕ => d + .single i (∑ j, e j * d j + N).toNat := fun a b k => by
    have : ∑ j, e j * a j = ∑ j, e j * b j := Finset.sum_congr rfl fun j _ => by
      obtain rfl | n := eq_or_ne i j; exacts [by simp [o], by rw [show a j = b j by simpa [n] using congr($k j)]]
    simpa [this] using k
  filter_upwards [free_sum h inj (fun d => (F.coeff d : ℤ)) (MvPolynomial.support_map_subset _ F (MvPolynomial.mem_support_iff.2 u)),
    eventually_all.2 h.eventually_norm, h (.C (F.coeff d)) (by rwa [MvPolynomial.map_C, MvPolynomial.C_ne_zero, ← MvPolynomial.coeff_map])] with z big one unit
  have ne := Rigid.ne_of_le one_pos (one i).ge
  refine (aeval_le F (by simp [one])).antisymm (le_trans (by simpa using unit.ge) (big.trans_eq (.trans
    (b := ‖F.aeval (fun j => t j z * t i z ^ e j) * t i z ^ N‖₊) (congrArg _ ?_) (by rw [nnnorm_mul, nnnorm_zpow, one, _root_.one_zpow, mul_one]; rfl))))
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.sum_mul]
  refine Finset.sum_congr rfl fun d m => ?_
  rw [Finsupp.prod_add_index' (by simp) (by simp [pow_add]), Finsupp.prod_single_index (by simp), ← zpow_natCast, Int.toNat_of_nonneg (by linarith [le d m]), zpow_add₀ ne]
  have : t i z ^ (∑ j, e j * d j) = ∏ j, t i z ^ (e j * d j) := by induction (Finset.univ : Finset ι) using Finset.induction <;> simp [zpow_add₀ ne, *]
  simp [this, mul_pow, Finset.prod_mul_distrib, mul_assoc, _root_.zpow_mul]

theorem gap_le (o : z.form j.1 (M j.1 0) ≠ 0) {a b r} (h : ‖gap M j a z‖₊ ≤ r) : ‖gap M j b z‖₊ ≤ r ↔ (z.side j.1).leg (b - a) ≤ r := by
  rw [← mul_le_mul_iff_left₀ (nnnorm_pos.2 o) (b := (z.side j.1).leg _)]
  rw [nn_gap, div_le_iff₀ (nnnorm_pos.2 o), nn_form] at h ⊢
  rw [← map_mul]; constructor <;> intro k <;> convert Valuation.map_sub_le _ h k using 2 <;> ring

theorem affine_of_le (s : Steady U) {R} (h : ∀ z ∈ U, (∀ k, z.form k (M k 0) ≠ 0) ∧ ∀ j, ‖gap M j 0 z‖₊ ≤ R) (o : 1 ≤ R) : Affine M U := fun k => by
  obtain ⟨c, p, l⟩ := exists_row M s k
  refine ⟨c / R, by positivity, fun z m => NNReal.div_le_of_le_mul' ((l z m).elim (Fin.cases (le_mul_of_one_le_of_le o) fun i l => l.trans ?_))⟩
  simpa [gap, div_le_iff₀, (h z m).1] using (h z m).2 (k, i)

theorem annulus_open {x} (h : x ∈ A.set 0) : ∀ᶠ η in 𝓝 0, ∀ y, ‖y - x‖₊ ≤ η → y ∈ A.set 0 := by
  filter_upwards [eventually_lt_nhds (negPower_pos (A.depth + 0)), A.holes.eventually_all.2 fun e _ => eventually_lt_nhds (negPower_pos (e.2 - 0))] with η a b y l
  exact ⟨by simpa using nn_add_le (l.trans a.le) h.1, fun e m => le_of_not_gt fun k => (h.2 e m).not_gt (by simpa using nn_sub_lt k (l.trans_lt (b e m)))⟩

variable (M A φ L τ) in
structure Entire : Prop where
  inv (γ : SL(m + 1, ℚ_[ℓ])) (z) : φ (γ • z) = φ z
  peaks {W} : Bounded W → (∀ z ∈ W, z.base ∈ A.set 0) → Affine M W → BddAbove (φ '' W) → ∀ E > 0, Peaks W φ E
  le {z : Pt (m + 1)} {R} : z.base ∈ A.set 0 → (∀ k, z.form k (M k 0) ≠ 0) → 0 ≤ R → (∀ j, ‖gap M j 0 z‖₊ ≤ pw (-R)) → φ z ≤ L + τ * R

theorem Dom.sharp {𝒟} (h : Dom 𝒟) (d : 𝒟 U Y) (s : ∀ B, Bounded B → ∀ E > 0, IsSub (B ∩ U) φ E) (l : ∀ z ∈ U, z ∈ Y → φ z ≤ L) (o : log z.base ≠ 0) (u : z ∈ U) : φ z ≤ L := by
  obtain ⟨B, b, C, -, h⟩ := h _ (bounded_single o)
  refine le_of_forall_pos_le_add fun ε p => ?_
  obtain ⟨E, p, k⟩ := exists_pos_mul_lt p C
  linarith [h U Y d φ E L (s B b E p) (fun z m => l z m.2) z ⟨rfl, u⟩]

variable (M) in
theorem exists_axes (a : Fin 2 × Fin m → Curve) {w : ℂ_[ℓ]} (o : w ≠ 0) : ∃ N : Axes m, (∀ k, N k 0 = M k 0) ∧
    ∀ j (z : Pt (m + 1)), log z.base ≠ 0 → Rel z.base.blur 0 (w * gap M j (a j) z) (gap N j 0 z) := by
  obtain ⟨b, rfl⟩ := untilt_surjective w
  have this (k : Fin 2) : IsUnit (diagonal (vecCons 1 fun _ => teich b) * of (rows M k a)) := .mul
    (isUnit_diagonal.2 (Pi.isUnit_iff.2 (Fin.cases isUnit_one fun _ => ((map_ne_zero untilt).1 o).isUnit.map teich)))
    (vecMul_surjective_iff_isUnit.1 fun f => ⟨coeffs M k a f, funext fun j => by simpa only [dotProduct_single_one] using! sum_coeffs M k a f (Pi.single j 1)⟩)
  have e (k) : (this k).unit 0 = M k 0 := by ext; simp [rows]
  refine ⟨fun k => (this k).unit, e, fun j z h => ?_⟩
  have f : (this j.1).unit j.2.succ = teich b • (M j.1 j.2.succ - a j • M j.1 0) := by ext; simp [rows]
  simp only [gap, e, f, zero_smul, sub_zero, ← mul_div_assoc]
  refine Rel.mul (ε := 0) (.of_le ?_ (z.blur_side j.1)) (by simp)
  rw [nnnorm_sub_rev', nnnorm_mul, nnnorm_untilt, nn_form, ← mul_assoc]
  exact sharp_near (Shtuka.side_ne h _) (by rw [smul_dotProduct]; simp) le_rfl

namespace Entire
variable (h : Entire M A φ L τ) {a : Fin 2 × Fin m → Curve}
include h

theorem top (b : z.base ∈ A.set 0) (p : z ∈ poly M) : φ z ≤ L := by simpa using h.le b p.1 le_rfl (by simpa only [neg_zero, negPower_zero] using p.2)

theorem isSub {B E} (l : ∀ z ∈ U, z.base ∈ A.set 0 ∧ z ∈ poly M) (b : Bounded B) (p : 0 < E) : IsSub (B ∩ U) φ E :=
  have bdd : BddAbove (φ '' (B ∩ U)) := ⟨L, forall_mem_image.2 fun z m => h.top (l z m.2).1 (l z m.2).2⟩
  ⟨p, h.inv, bdd, fun _ w => have b := b.subset (w.trans inter_subset_left)
    h.peaks b (fun z m => (l z (w m).2).1) (affine_poly b fun z m => (l z (w m).2).2) (bdd.mono (image_mono w)) E p⟩

theorem exists_generic (int : ∀ z : Pt (m + 1), z.base ∈ A.set 0 → ∀ j, (z.side j.1).leg (a j) ≤ 1) {e} (disc : discMinusDiscs {e} ∅ ⊆ A.set 0) {w : ℂ_[ℓ]} (o : 1 ≤ ‖w‖₊)
    {t : Option _ → Pt (m + 1) → Cl} (k : ∀ j z, Akin 1 (j.elim (rim e z.base) fun j => w * gap M j (a j) z) (toC (t j z)))
    (n : ∀ k, z.form k (M k 0) ≠ 0) (l : ∀ j, ‖t j z‖₊ ≤ 1) {S} (s : S < φ z) :
    ∃ 𝒰 : Ultrafilter _, (∀ᶠ z in 𝒰, (∀ j, ‖t j z‖₊ ≤ 1) ∧ (∀ k, z.form k (M k 0) ≠ 0) ∧ S < φ z) ∧ Free 𝒰.1 t := by
  refine exists_free (fun _ => And.left) fun F p => by_contra fun no => ?_
  obtain ⟨N, same, rel⟩ := exists_axes M a (nnnorm_pos.1 (one_pos.trans_le o))
  have base {z : Pt (m + 1)} : z.base ∈ discMinusDiscs {e} ∅ ↔ ‖t none z‖₊ ≤ 1 := by simpa [discMinusDiscs, div_le_one] using (k none z).le_iff
  have off {z : Pt (m + 1)} (b : z.base ∈ discMinusDiscs {e} ∅) := (steady_over A).log_ne (z := z) (disc b)
  have akin {z : Pt (m + 1)} (b : z.base ∈ discMinusDiscs {e} ∅) : ∀ j : Option _, Akin 1 (j.elim (rim e z.base) (gap N · 0 z)) (toC (t j z)) :=
    Option.rec (k none z) fun j => ((rel j z (off b)).akin (Roots.blur_lt_one (Roots.ne_of_log (off b))) one_pos).symm.trans (k (some j) z)
  have mem {z : Pt (m + 1)} (b : z.base ∈ discMinusDiscs {e} ∅) : z ∈ poly N ↔ (∀ k, z.form k (M k 0) ≠ 0) ∧ ∀ j, ‖t (some j) z‖₊ ≤ 1 :=
    and_congr (by simp only [same]) (forall_congr' fun j => nnnorm_toC (t (some j) z) ▸ (akin b (some j)).le_iff)
  have b := base.2 (l _)
  refine s.not_ge ((dom_chart N A).sharp ⟨{e}, ∅, by simp, disc, F, p, rfl, rfl⟩ (fun B b E => h.isSub (fun z m => ?_) b) ?_ (off b) ⟨(mem b).2 ⟨n, fun _ => l _⟩, b⟩)
  · obtain ⟨n, l⟩ := (mem m.2).1 m.1
    refine ⟨disc m.2, n, fun j => (gap_le (n _) (a := a j) ((le_mul_of_one_le_left' o).trans ?_)).2 (by simpa using int z (disc m.2) j)⟩
    simpa [l] using (k (some j) z).le_iff
  rintro z ⟨i, b⟩ ⟨_, rfl | ⟨⟨⟩⟩, -, -, u⟩
  have l : ∀ j, ‖t j z‖₊ ≤ 1 := Option.rec (base.1 b) ((mem b).1 i).2
  have le (j) := (akin b j).le_iff.2 ((nnnorm_toC _).trans_le (l j))
  exact le_of_not_gt fun s => no ⟨z, ⟨l, ((mem b).1 i).1, s⟩, ((unit_congr F le fun j => (akin b j).lt (le j)).1 u).trans (nn_aeval ..).le⟩

theorem convex (i : Fin 2 × Fin m) (a : Centres m 1) {s μ : ℚ} {δ : ℝ} (p : 0 ≤ δ) (hμ : μ ∈ Icc 0 s) (nz : ∀ k, z.form k (M k 0) ≠ 0) (rz : ∀ j, ‖gap M j (a.1 j) z‖₊ ≤ pw μ)
    (low : ∀ᶠ η in 𝓝 0, ∀ y, ‖y - z.base‖₊ ≤ η → y ∈ A.set 0 ∧
      ∀ x : Pt (m + 1), x.base = y → (∀ k, x.form k (M k 0) ≠ 0) → (∀ j, ‖gap M j (a.1 j) x‖₊ ≤ pw s) → φ x ≤ L - δ * s) : φ z ≤ L - δ * μ := by
  have st := steady_over (m := m) A
  have sp : Steady {z ∈ poly M | z.base ∈ A.set 0} := ⟨let ⟨r, l, c, p, h⟩ := st.out; ⟨r, l, c, p, fun z m => h z m.2⟩, by simp +contextual⟩
  have aff := affine_of_le sp (fun _ m => m.1) le_rfl
  have int (x : Pt (m + 1)) (b : x.base ∈ A.set 0) (j) := (Roots.leg_le_gauss _ (Shtuka.side_ne (st.log_ne b) j.1)).trans (a.2 j _)
  obtain ⟨⟨r, r₀, clear⟩, c, c₀, lo⟩ := And.intro (eventually_clear M (bounded_single (st.log_ne (low.self_of_nhds z.base (by simp)).1)) 1 0 s) (aff 0)
  obtain ⟨net, unit, B, -, b, co⟩ := exists_net sp (mul_pos r₀ c₀)
  obtain ⟨d, low, clear⟩ := (tendsto_powNeg_atTop_zero.eventually (low.and (net.eventually_all.2 fun l m => clear l (unit l m)))).exists
  obtain ⟨T, hT⟩ : ∃ T : _ → Pt (m + 1) → Cl, ∀ j x, T j x = drop (gap M j (a.1 j) x / toC (scalar s)) := ⟨_, fun _ _ => rfl⟩
  have nn (j x) : ‖T j x‖₊ = ‖gap M j (a.1 j) x‖₊ / pw s := by simp [hT]
  let D := {x : Pt (m + 1) | ‖x.base - z.base‖₊ ≤ pw d ∧ ∀ k, x.form k (M k 0) ≠ 0}
  let S := {q : _ × Cl | q.1 ∈ D ∧ ‖q.2‖₊ ∈ Icc (pw s) 1 ∧ ∀ j, ‖q.2 * T j q.1‖₊ ≤ 1}
  have inner {q} (k : q ∈ S) : q.1 ∈ poly M ∧ q.1.base ∈ A.set 0 := ⟨⟨k.1.2, fun j => (gap_le (k.1.2 _) (a := a.1 j)
    (by grw [← k.2.2 j, nnnorm_mul, ← k.2.1.1, nn, mul_div_cancel₀ _ (pw_ne_zero _)])).2 (by simpa using int _ (low _ k.1.1).1 j)⟩, (low _ k.1.1).1⟩
  have mem : (z, scalar (s - μ)) ∈ S := ⟨⟨by simp, nz⟩, by simpa using hμ, fun j => by
    grw [nnnorm_mul, nn, rz, nnnorm_scalar, ← mul_div_assoc, ← pw_add]; simp⟩
  obtain ⟨X, top, least⟩ := Real.exists_isLUB (s := (fun q => φ q.1 + δ * (s + lg ‖q.2‖₊)) '' S) ⟨_, _, mem, rfl⟩
    ⟨L + δ * (s + 0), forall_mem_image.2 fun q k => by grw [h.top (inner k).2 (inner k).1, log_nonpos_of_le_one k.2.1.2]⟩
  replace top := forall_mem_image.1 top
  suffices X ≤ L by have := top mem; simp only [nnnorm_scalar, log_negPower, Rat.cast_sub] at this; linarith
  by_contra! high
  let U := {x ∈ D | (∀ j, ‖T j x‖₊ ≤ ‖T i x‖₊) ∧ ‖gap M i (a.1 i) x‖₊ ≤ 1 ∧ 1 ≤ ‖T i x‖₊}
  have US {x} (k : x ∈ U) : (x, (T i x)⁻¹) ∈ S := ⟨k.1, by
    rw [nnnorm_inv]; exact ⟨le_inv_of_le_inv₀ (one_pos.trans_le k.2.2.2) (by grw [nn, k.2.2.1, one_div]), inv_le_one_of_one_le₀ k.2.2.2⟩,
    fun j => by simpa using inv_mul_le_one_of_le₀ (k.2.1 j) zero_le⟩
  have bound (x) (k : x ∈ U) : φ x + δ * (s - lg ‖T i x‖₊) ≤ X := by simpa only [nnnorm_inv, log_inv₂] using! top (US k)
  let t (u : Cl) (j : Option _) (x : Pt (m + 1)) := j.elim (drop (rim (z.base, d) x.base)) fun j => if j = i then u * T i x else T j x / T i x
  have scale (c u) : scaled (some i) c (t u) = t (c * u) := by ext (_ | j) x; exacts [one_mul _, by by_cases e : j = i <;> simp [scaled, t, e, mul_assoc]]
  replace b := b.subset (inter_subset_left (t := U))
  replace aff := aff.subset (V := B ∩ U) fun _ k => inner (US k.2)
  have dr {V : Set (Pt (m + 1))} {f} (h : Leading V f) : Leading V fun x => toC (drop (f x)) :=
    h.near (powNeg_lt_one_iff.2 one_pos) fun x _ => by rw [nnnorm_sub_rev']; simpa using drop_near _
  have small : ∀ᶠ V in fine (B ∩ U), (Plain M V ∧ Above V (‖T i ·‖₊)) ∧ ∃ q < 1, Spanned V (range (t 1)) q := by
    have k := ((slow_form b i.1 (M i.1 i.2.succ - a.1 i • M i.1 0)).div (slow_form b _ _) (aff i.1)).map (Φ := (· / pw s)) (by fun_prop)
    filter_upwards [fine_plain b aff, (k.congr (.of_forall fun x => by rw [nn, gap, nnnorm_div])).above (w := (‖T i ·‖₊)) ⟨1, one_pos, fun _ k => k.2.2.2.2⟩] with V p o
    have L (j) : Leading V fun x => toC (T j x) := by simp only [hT]; exact dr ((p.leading j _).mul (.const _))
    refine ⟨⟨p, o⟩, spanned_range ?_⟩
    rintro (_ | j); · exact dr ((p.bounded.leading_tilt z.base).mul (.const (toC (scalar d))⁻¹))
    by_cases e : j = i <;> simp only [t, Option.elim, e, ↓reduceIte, one_mul, map_div₀, L]
    exact (L j).div (L i) (by simpa only [nnnorm_toC])
  obtain ⟨κ, one, span⟩ := (spanned_uniform b (small.mono fun _ => And.right)).1
  replace small := (small.and span).mono fun _ k => And.intro k.1.1 k.2.multiples
  obtain ⟨C, C₁, walk⟩ := walk (some i) b small one (fun _ => And.right) (pieces_splits b card_coords (small.mono fun _ k => ⟨κ, one, k.2⟩) small)
  obtain ⟨E, E₀, lt⟩ := exists_pos_mul_lt (sub_pos.2 high) C
  obtain ⟨_, ⟨⟨x, u⟩, ⟨hx, hu, le⟩, rfl⟩, near, -⟩ := IsLUB.exists_between_sub_self ⟨forall_mem_image.2 top, least⟩ E₀
  dsimp only at hx hu le near
  have u₀ := Rigid.ne_of_le (negPower_pos s) hu.1
  have akin (j x) : Akin 1 (toC u / toC (scalar s) * gap M j (a.1 j) x) (toC (u * T j x)) := by
    rw [hT, map_mul, mul_comm (toC u), div_mul_comm]; exact (Rel.mul (ε := 0) (.of_le (drop_near _) le_rfl) (by simp)).akin (powNeg_lt_one_iff.2 one_pos) one_pos
  obtain ⟨𝒰, H, free⟩ := h.exists_generic (z := x) (a := a.1) int (e := (z.base, d)) (fun y k => (low y (k.1 (z.base, d) rfl)).1) (w := toC u / toC (scalar s))
    (by simpa [one_le_div] using hu.1) (t := fun j x => j.elim (drop (rim (z.base, d) x.base)) fun j => u * T j x)
    (by rintro (_ | j) x <;> dsimp only [Option.elim]; exacts [akin_drop one_pos, akin j x]) hx.2
    (by rintro (_ | j) <;> dsimp only [Option.elim]; exacts [by simpa [div_le_one] using hx.1, le j]) (sub_lt_self _ E₀)
  have sys {c} (l : ‖c‖₊ ≤ 1) (j) : t c j ∈ multiples (range (t 1)) := by
    rw [← mul_one c, ← scale]; exact ⟨if j = some i then c else 1, by split <;> simp [l], t 1 j, mem_range_self j, rfl⟩
  refine walk (U := U) (𝓔 := {(T i)⁻¹, fun x => drop (gap M i (a.1 i) x / 1)}) (t := t u) E₀ bound (fun c 𝒰 _ free => 𝒰.eventually_imp.2 fun k => ?_) (sys hu.2)
    (fun c l => scale c u ▸ sys (by simpa using mul_le_one' l hu.2)) (fun V ⟨⟨p, o⟩, _⟩ => ⟨fun _ _ W w edge => ?_, fun W w => ?_⟩)
    (fun c 𝒰 g _ mem free H => free_of_range free (fun j => (mem j).resolve_right fun k => ?_) (by simp; omega)) 𝒰 ?_ ?_
  · rw [scale] at free
    have one : ∀ᶠ x in 𝒰, ‖c * u * T i x‖₊ = 1 := by simpa only [t, Option.elim, ite_true] using free.eventually_norm (some i)
    obtain ⟨x, k, e⟩ := (k.and one).exists
    rw [nnnorm_mul] at e
    filter_upwards [net.eventually_all.2 fun l m => clear l m z rfl a 𝒰 (c * u) (by simpa only [eq_inv_of_mul_eq_one_left e, nnnorm_inv] using (US k).2.1)
      (Rigid.free_congr (free_shear (i := i) (e := fun j => if j = i then 0 else 1) (free_comp free (Option.some_injective _)) (by simp)) fun j => one.mono fun x o => by
        have := right_ne_zero_of_mul (Rigid.ne_of_le one_pos o.ge)
        by_cases e : j = i <;> simp [t, e, ← hT, show T j x / T i x * (c * u * T i x) = c * u * T j x by field_simp]), ‹∀ᶠ x in 𝒰.1, x ∈ U›] with x far k
    have z := inner (US k)
    obtain ⟨γ, b⟩ := co x z 0 fun l n => by
      grw [Shtuka.wall_eq (sp.log_ne z), far l n (sp.log_ne z) (k.1.2 0) k.1.1, lo x z, ← nnnorm_mul, div_mul_cancel₀ _ (k.1.2 0)]
    replace k : γ • x ∈ U := by simpa only [U, D, mem_ofPred, hT, gap_smul, Shtuka.base_sl_smul, Shtuka.form_sl_smul] using k
    exact ⟨_, ⟨⟨b, k⟩, k⟩, by simp only [hT, gap_smul, h.inv],
      fun _ => by simp only [t, hT, gap_smul, Shtuka.base_sl_smul]⟩
  · have L := (p.subset (w.trans (sep_subset ..))).leading i (a.1 i)
    have := (edge.le (hasAnalyticLeadingTerm₂_drop L 1)).ge (e := T i) (funext (hT i) ▸ (hasAnalyticLeadingTerm₂_drop L _).subset (sep_subset ..))
    rw [union_insert, union_singleton]
    refine (congrArg (Edge _ · _) (Set.ext fun x => ?_)).mpr this
    simp only [mem_inter_iff, mem_ofPred, and_assoc, div_one, nn_drop]
    refine and_congr_right fun k => ⟨fun k => k.2.2, fun l => ⟨⟨by simpa [t, div_le_one] using (w k).2 none nofun, p.affine.ne (w k).1⟩, fun j => ?_, l⟩⟩
    obtain rfl | e := eq_or_ne j i; exacts [le_rfl, (div_le_one (o.pos (w k).1)).1 (by simpa [t, e] using (w k).2 (some j))]
  · have p := p.subset (w.trans inter_subset_left)
    have z (x) (k : x ∈ W) := inner (US (w k).2)
    have G := Harmonic.of_leading ((p.leading i (a.1 i)).mul (.const (toC (scalar s))⁻¹))
    simp only [Pi.mul_apply, ← div_eq_mul_inv, ← nn_drop (_ / _), ← hT] at G
    exact (h.peaks p.bounded (fun x k => (z x k).2) p.affine ⟨L, forall_mem_image.2 fun x k => h.top (z x k).2 (z x k).1⟩ E E₀).add
      (((Harmonic.const _).sub (G (o.subset (w.trans inter_subset_left)))).const_mul δ)
  · obtain ⟨x, ⟨b, -, l⟩, one⟩ := (H.and (free.eventually_norm j)).exists
    obtain k | (k : _ = _) := k <;> simp only [k, Pi.inv_apply, nnnorm_inv, inv_eq_one, nn_drop, div_one] at one
    · rw [one, log_one₂] at l
      linarith [(low _ b.1.1).2 x rfl b.1.2 fun j => (div_le_one (negPower_pos _)).1 (nn j x ▸ (b.2.1 j).trans one.le)]
    · rw [nn, one, one_div, log_inv₂, log_negPower] at l; linarith [h.top (inner (US b)).2 (inner (US b)).1]
  · convert free_shear free (i := some i) (e := fun j => j.elim 0 fun j => if j = i then 0 else -1) (by simp) using 3 with j x
    obtain _ | j := j; · simp [t]
    by_cases e : j = i <;> simp only [t, Option.elim, e, ↓reduceIte, zpow_zero, mul_one, _root_.zpow_neg_one, ← div_eq_mul_inv, mul_div_mul_left _ _ u₀]
  filter_upwards [H, eventually_all.2 fun j => free.eventually_norm (some j)] with y ⟨l, n, big⟩ e
  replace e (j) : ‖T j y‖₊ = ‖u‖₊⁻¹ := eq_inv_of_mul_eq_one_right ((nnnorm_mul ..).symm.trans (e j))
  refine ⟨⟨⟨by simpa [div_le_one] using l none, n⟩, by simp [e], ?_, e i ▸ (one_le_inv₀ (nnnorm_pos.2 u₀)).2 hu.2⟩,
    Option.rec (l none) fun j => by by_cases k : j = i <;> simp [t, k, e, u₀], by rw [e, log_inv₂]; linarith⟩
  rw [(div_eq_iff (pw_ne_zero _)).1 (nn i y).symm, e]; exact inv_mul_le_one_of_le₀ hu.1 zero_le

theorem schwarz {b : ℕ} {c : Fin 2 × Fin m → Fin b → Curve} {μ : ℚ} {δ : ℝ} (p : 0 < (μ : ℝ))
    (grid : ∀ z : Pt (m + 1), z.base ∈ A.set 0 → ∀ j, (∀ i, (z.side j.1).leg (c j i) ≤ 1) ∧ Pairwise fun i k => 1 ≤ (z.side j.1).leg (c j i - c j k)) (I : Finset (Fin 2 × Fin m))
    (q : 0 ≤ δ) (big : τ + δ ≤ δ * b) (low : ∀ (u : _ → Fin b), ∀ z ∈ poly M, z.base ∈ A.set 0 → (∀ j, ‖gap M j (c j (u j)) z‖₊ ≤ pw μ) → φ z ≤ L - 2 ^ I.card * δ * μ) (b₀ : 0 < b) :
    ∀ (u : _ → Fin b), ∀ z ∈ poly M, z.base ∈ A.set 0 → (∀ j ∉ I, ‖gap M j (c j (u j)) z‖₊ ≤ pw μ) → φ z ≤ L - δ * μ := by
  classical
  induction I using Finset.induction generalizing δ with
  | empty => simpa using low
  | insert i I out ih =>
  replace ih := ih (δ := 2 * δ) (by positivity) (by nlinarith [(Nat.one_le_cast (α := ℝ)).2 b₀]) (by simpa only [I.card_insert_of_notMem out, pow_succ, mul_assoc] using low)
  intro u z hz base rest
  have st := steady_over (m := m) A
  have one : 1 ≤ pw (-μ) := negPower_zero ▸ negPower_anti (by linarith)
  let Z := {x : Pt (m + 1) | x.base ∈ A.set 0 ∧ (∀ k, x.form k (M k 0) ≠ 0) ∧ ∀ j ≠ i, ‖gap M j 0 x‖₊ ≤ 1 ∧ (j ∉ I → ‖gap M j (c j (u j)) x‖₊ ≤ pw μ)}
  let U := {x ∈ Z | ‖gap M i 0 x‖₊ ≤ pw (-μ) ∧ ∀ t, pw μ ≤ ‖gap M i (c i t) x‖₊}
  have mem : z ∈ Z := ⟨base, hz.1, fun j e => ⟨hz.2 j, fun o => rest j (by simp [e, o])⟩⟩
  have same {x} (k : x ∈ Z) (t) := max_gap (k.2.1 i.1) ((grid x k.1 i).1 t)
  have inner {x t} (k : x ∈ Z) (l : ‖gap M i (c i t) x‖₊ ≤ pw μ) : φ x ≤ L - 2 * δ * μ := by
    refine ih (Function.update u i t) x ⟨k.2.1, fun j => ?_⟩ k.1 fun j o => ?_ <;> obtain rfl | e := eq_or_ne j i
    exacts [max_eq_left_iff.1 (same k t ▸ max_eq_left (l.trans (negPower_le_one.2 p.le))), (k.2.2 j e).1, by simpa, by simpa [e] using (k.2.2 j e).2 o]
  by_cases! far : ∃ t, ‖gap M i (c i t) z‖₊ < pw μ; · linarith [inner mem far.choose_spec.le, mul_nonneg q p.le]
  have inv (γ : SL(m + 1, ℚ_[ℓ])) (x) : x ∈ U → γ • x ∈ U := by simp only [U, Z, mem_ofPred, gap_smul, Shtuka.base_sl_smul, Shtuka.form_sl_smul, imp_self]
  have su : Steady U := ⟨let ⟨r, l, c, p, h⟩ := st.out; ⟨r, l, c, p, fun z m => h z m.1.1⟩, inv⟩
  have le {x} (k : x ∈ U) (j) : ‖gap M j 0 x‖₊ ≤ pw (-μ) := by obtain rfl | e := eq_or_ne j i; exacts [k.2.1, (k.1.2.2 j e).1.trans one]
  have aff := affine_of_le su (fun x k => ⟨k.1.2.1, le k⟩) one
  have top {x} (k : x ∈ U) := h.le k.1.1 k.1.2.1 p.le (le k)
  refine le_trans (le_add_of_nonneg_right (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.2 q) (Finset.sum_nonpos fun t _ => log_nonpos_of_le_one (max_eq_left_iff.1 ((same mem t).trans (max_eq_left (hz.2 i)))))))
    ((dom_line su aff (some i) (Finset.univ.image fun j : _ × _ => M j.1 j.2.succ - c j (u j) • M j.1 0) (negPower_pos μ)).sharp (φ := fun x => φ x + -δ * ∑ t, lg ‖gap M i (c i t) x‖₊)
      (Y := {x | ‖gap M i 0 x‖₊ = pw (-μ) ∨ ∃ t, ‖gap M i (c i t) x‖₊ = pw μ}) ⟨.rfl, fun γ x k => ⟨inv γ x k, by simp⟩, fun x k => ?_⟩ (fun B hB E pos => ?_) (fun x k => ?_)
      (st.log_ne base) (show z ∈ U from ⟨mem, (hz.2 i).trans one, far⟩))
  · obtain ⟨η, disc, (pos : 0 < η)⟩ := (((annulus_open k.1.1).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi 0))).exists
    refine ⟨η, pos, {fun x => drop (gap M i 0 x / toC (scalar (-μ)))}, range fun t x => drop (gap M i (c i t) x / toC (scalar μ)), toFinite _, ?_⟩
    simp only [singleton_union, forall_mem_insert, forall_mem_range, mem_singleton_iff, forall_eq]
    refine ⟨fun V p => ⟨hasAnalyticLeadingTerm₂_drop (p.leading ..) _, fun _ => hasAnalyticLeadingTerm₂_drop (p.leading ..) _⟩, fun y a n => (and_iff_right (show y ∈ Z from ⟨disc _ (n nofun), a.ne, fun j e => ⟨?_, fun o => ?_⟩⟩)).trans
      (by simp [div_le_one, one_le_div]), fun l _ => ⟨fun h => h.one.mono fun x e => .inl (eq_of_div_eq_one (by simpa using e)),
        fun t h => h.one.mono fun x e => .inr ⟨t, eq_of_div_eq_one (by simpa using e)⟩⟩⟩
    · exact ((a.mono (negPower_le_one.2 p.le) subset_rfl).akin j (by simpa)).le_iff.1 (k.1.2.2 j e).1
    refine max_eq_left_iff.1 ((a.same j.1 nofun _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)) fun t k => ?_).symm.trans (max_eq_left ((k.1.2.2 j e).2 o)))
    have this (r) : M j.1 r ᵥ* (M j.1)⁻¹.1 = (1 : Matrix _ _ Curve) r := congrFun (M j.1).mul_inv r
    rw [sub_vecMul, smul_vecMul, this, this]; simp [one_apply, (Fin.succ_ne_zero t).symm, show j.2 ≠ t by grind]
  · replace hB := hB.subset (inter_subset_left (t := U))
    have bdd : BddAbove ((fun x => φ x + -δ * ∑ t, lg ‖gap M i (c i t) x‖₊) '' (B ∩ U)) := ⟨_, forall_mem_image.2 fun x k =>
      add_le_add (top k.2) (mul_le_mul_of_nonpos_left (Finset.sum_le_sum fun t _ => neg_le_log₂ (k.2.2.2 t)) (neg_nonpos.2 q))⟩
    obtain ⟨C, C₀, loc⟩ := peaks_of_fine (fine_plain hB (aff.subset inter_subset_right))
    refine ⟨pos, by simp [h.inv], bdd, fun W w => mul_div_cancel₀ E C₀.ne' ▸ loc _ _ (div_pos pos C₀) W w (bdd.mono (image_mono w)) fun V v (p : Plain M V) =>
      (h.peaks p.bounded (fun x k => (w (v k)).2.1.1) p.affine ⟨_, forall_mem_image.2 fun x k => top (w (v k)).2⟩ _ (div_pos pos C₀)).add (.const_mul ?_ _)⟩
    simpa only [Finset.sum_fn] using Finset.sum_induction (s := .univ) _ (Harmonic V) (fun _ _ => Harmonic.add) (.const 0) fun t _ =>
      Harmonic.of_leading (p.leading i (c i t)) ⟨_, negPower_pos μ, fun x k => (w (v k)).2.2.2 t⟩
  rintro (e | ⟨t, e⟩)
  · have this (t) : ‖gap M i (c i t) x‖₊ = pw (-μ) := by have := same k.1 t; have := powNeg_lt_powNeg_iff.2 (neg_neg_of_pos p); grind [negPower_zero]
    simp only [this, log_negPower, Fin.sum_const, nsmul_eq_mul]; nlinarith [top k]
  have : -μ ≤ ∑ t, lg ‖gap M i (c i t) x‖₊ := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t), e, log_negPower]
    refine le_add_of_nonneg_right (Finset.sum_nonneg fun r o => log_one₂ ▸ log_le_log₂ one_pos ((le_max_iff.1 (((grid x k.1.1 i).2 (Finset.ne_of_mem_erase o)).trans
      ((gap_le (k.1.2.1 _) (le_max_of_le_left e.le)).1 (le_max_right ..)))).resolve_left (powNeg_lt_one_iff.2 p).not_ge))
  nlinarith [inner k.1 e.le]

end Entire

variable (m) in
theorem _root_.SteinbergForms.Leaf.Vertex.exists_grid (τ : Fin 2 → ℝ) {r : ℝ≥0} {ε : ℝ} (p : 0 < r) (e : 0 < ε) : ∃ b : ℕ, ∀ (v : Vertex m) (A : Annulus) (σ : Pt (m + 1) → ℝ) (L : ℝ),
    (∀ z, z.base ∈ A.set 0 → σ z ≤ L ∧ ∀ γ : SL(m + 1, ℚ_[ℓ]), σ (γ • z) = σ z) → (∀ B, Bounded B → (∀ z ∈ B, z.base ∈ A.set 0) → ∃ N ∈ close B, ∀ E > 0, v.PshOn A τ B N σ E) →
    ∀ c : Fin 2 × Fin m → Fin b → Tilted, (∀ j, (∀ i, ‖c j i‖₊ ≤ 1) ∧ Pairwise fun i i' => ‖c j i - c j i'‖₊ = 1) →
    (∀ u : Fin 2 × Fin m → Fin b, ∃ a, ∃ q < 1, ∀ z : Pt (m + 1), z.base ∈ A.set 0 → (∀ j, (z.side j.1).leg (a j - teich (c j (u j))) ≤ q) ∧ (z ∈ v.tube a r → σ z ≤ L - ε)) →
    ∃ L' < L, ∀ z ∈ v.tube 0 1, z.base ∈ A.set 0 → σ z ≤ L' := by
  classical
  obtain ⟨s, -, lt⟩ := exists_btwn (lt_min p one_pos)
  rw [lt_min_iff, powNeg_lt_one_iff] at lt
  obtain ⟨lt, s₀⟩ := lt
  obtain ⟨δ, δ₀, rfl⟩ : ∃ δ > 0, ε = 2 ^ (Finset.univ : Finset (Fin 2 × Fin m)).card * δ * s := ⟨ε / s / 2 ^ (Finset.univ : Finset (Fin 2 × Fin m)).card, by positivity, by field_simp⟩
  obtain ⟨b, big, b₀⟩ := (((tendsto_natCast_atTop_atTop.const_mul_atTop δ₀).eventually_ge_atTop (∑ k, |τ k| + δ)).and (eventually_gt_atTop 0)).exists
  refine ⟨b, fun v A σ L inv psh c grid low => ?_⟩
  have st := steady_over (m := m) A
  have tube {z : Pt (m + 1)} {a r} (o : ∀ k, z.form k (v.row k 0) ≠ 0) : z ∈ v.tube a r ↔ ∀ j, ‖gap (axes v 1) j (a j) z‖₊ ≤ r := by
    simp only [Prod.forall, gap, nnnorm_div]; exact forall₂_congr fun k i => (div_le_iff₀ (nnnorm_pos.2 (o k))).symm
  let φ (z : Pt (m + 1)) := if z.base ∈ A.set 0 then σ z + ∑ k, τ k * lg (v.metric k z / ‖z.form k (v.row k 0)‖₊) else 0
  have near {z : Pt (m + 1)} {R} (b : z.base ∈ A.set 0) (o : ∀ k, z.form k (v.row k 0) ≠ 0) (p : 0 ≤ R) (l : ∀ j, ‖gap (axes v 1) j 0 z‖₊ ≤ pw (-R)) : |φ z - σ z| ≤ (∑ k, |τ k|) * R := by
    simp only [φ, b, ite_true, add_sub_cancel_left, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun k _ => ?_)
    have one : 1 ≤ v.metric k z / ‖z.form k (v.row k 0)‖₊ := (one_le_div (nnnorm_pos.2 (o k))).2 (metric_eq v (st.log_ne b) k ▸ Finset.le_sup_of_le (Finset.mem_univ 0) le_rfl)
    rw [abs_mul, abs_of_nonneg (log_one₂.ge.trans (log_le_log₂ one_pos one))]; gcongr
    rw [log_le_iff_le_powNeg (one_pos.trans_le one).ne', div_le_iff₀ (nnnorm_pos.2 (o k)), metric_eq v (st.log_ne b)]
    exact Finset.sup_le (Fin.cases (fun _ => le_mul_of_one_le_left' (negPower_zero ▸ negPower_anti (by linarith))) fun i _ => by simpa using (tube (a := 0) o).2 l k i)
  have same {z : Pt (m + 1)} (b : z.base ∈ A.set 0) (p : z ∈ poly (axes v 1)) : φ z = σ z := by simpa [sub_eq_zero] using near b p.1 le_rfl (by simpa only [neg_zero, negPower_zero] using p.2)
  have h : Entire (axes v 1) A φ L (∑ k, |τ k|) := by
    refine ⟨fun γ z => ?_, fun {W} b base aff bdd E pos => ?_, fun b o p l => by linarith [abs_le.1 (near b o p l), (inv _ b).1]⟩
    · simp only [φ, Shtuka.base_sl_smul]; split; exacts [by simp only [(inv z ‹_›).2, Vertex.metric, Shtuka.wall_sl_smul (st.log_ne (z := z) ‹_›), Shtuka.form_sl_smul], rfl]
    obtain ⟨N, n, psh⟩ := psh W b base
    obtain ⟨C, C₀, loc⟩ := peaks_of_fine ((fine_of n).and (fine_ratio b))
    obtain ⟨E, E₀, rfl⟩ : ∃ D > 0, E = C * (6 * (3 * D)) := ⟨E / (18 * C), by positivity, by field_simp; ring⟩
    refine loc _ _ (by positivity) W .rfl bdd fun V w ⟨⟨x, i, n⟩, ratio⟩ => .of_rough (fun a => ?_) (by positivity)
    obtain ⟨l, above, psh⟩ := psh E E₀ x i V a fun z k => ⟨n z k, base z (w k)⟩
    have G (k) := let ⟨C, p, hi⟩ := (vertical_form k (v.row k 0) 0).exists_le a.bounded
      (Harmonic.of_leading (ratio k (algebraMap ℚ_[ℓ] _ ∘ l k) (v.row k 0) ((aff k).subset w)) (((above k).mul (.const (inv_pos.2 p))).mono fun z i => by
        rw [nnnorm_div, ← Shtuka.wall_eq (a.1.log_ne i)]; exact div_le_div_of_nonneg_left zero_le ((aff k).pos (w i)) (max_le_iff.1 (hi z i)).2)).const_mul (τ k)
    refine ((psh.rough (lt_two_mul_self E₀)).add ((G 0).add (G 1)) (by linarith)).congr fun z i => ?_
    have x (k) := ((above_metric v a.1 k).pos i).ne'
    have y (k) := ((above k).pos i).ne'
    have o (k) : ‖z.form k (v.row k 0)‖₊ ≠ 0 := ((aff k).pos (w i)).ne'
    simp only [φ, base z (w i), ite_true, Fin.sum_univ_two, Vertex.green, nnnorm_div, ← Shtuka.wall_eq (a.1.log_ne i), log_div₂ (x _) (y _), log_div₂ (x _) (o _), log_div₂ (y _) (o _)]; ring
  choose a q q₁ low using low
  obtain ⟨μ, l, μ₀⟩ := exists_btwn (max_lt (powNeg_lt_one_iff.2 s₀) ((Finset.sup_lt_iff (s := .univ) one_pos).2 fun u _ => q₁ u))
  rw [max_lt_iff, powNeg_lt_powNeg_iff] at l; rw [powNeg_lt_one_iff] at μ₀
  have leg {z : Pt (m + 1)} (b : z.base ∈ A.set 0) (u j) := (((low u z b).1 j).trans (Finset.le_sup (Finset.mem_univ u))).trans l.2.le
  refine ⟨L - δ * μ, sub_lt_self _ (mul_pos δ₀ μ₀), fun z t base => ?_⟩
  have ne (k) : z.form k (v.row k 0) ≠ 0 := let ⟨_, p, l⟩ := exists_row (axes v 1) st k
    nnnorm_pos.1 (p.trans_le ((l z base).elim (Fin.cases id fun i l => l.trans (by simpa using t k i))))
  have hz : z ∈ poly (axes v 1) := ⟨ne, (tube ne).1 t⟩
  refine same base hz ▸ h.schwarz (c := fun j i => teich (c j i)) μ₀ (fun z b j => ⟨by simpa using (grid j).1, fun i k o => le_of_not_gt fun l => ?_⟩) .univ δ₀.le big
    (fun u z hz b close => ?_) b₀ (fun _ => ⟨0, b₀⟩) z hz base (by simp)
  · have y := Shtuka.side_ne (st.log_ne b) j.1
    have := (Roots.leg_le_gauss _ y).trans (teich_add (Roots.size_pos y) (c j i - c j k) (c j k))
    rw [(grid j).2 o, max_eq_left ((grid j).1 k), mul_one] at this
    simpa [(grid j).2 o] using Valuation.map_sub_lt _ l (this.trans_lt (powNeg_lt_one_iff.2 (Roots.size_pos y)))
  obtain _ | ⟨⟨i⟩⟩ := isEmpty_or_nonempty (Fin 2 × Fin m)
  · grw [same b hz, (low u z b).2 ((tube hz.1).2 isEmptyElim), l.1]
  have int {z : Pt (m + 1)} (b : z.base ∈ A.set 0) (j) : (z.side j.1).leg (a u j) ≤ 1 := Curve.val_le _ _ ((leg b u j).trans (negPower_le_one.2 μ₀.le)) (by simpa using (grid j).1 _)
  have (j : Fin 2 × Fin m) : ∃ c, (∀ ρ, gauss ρ c ≤ 1) ∧ (z.side j.1).leg (a u j - c) ≤ pw s := by
    have y := Shtuka.side_ne (st.log_ne b) j.1
    obtain ⟨N, small⟩ := (Rigid.eventually_pow_lt (powNeg_lt_one_iff.2 (Roots.size_pos y)) 1 (negPower_pos s)).exists
    exact (exists_centre (N := N) (C := 1) (f := a u j) (g := 1) y (by simp) (by simpa using int b j)).imp fun c h => ⟨gauss_sums h.1, small.le.trans' (by simpa using h.2.2)⟩
  choose x fence tiny using this
  refine h.convex i ⟨x, fence⟩ (s := s) (by positivity) ⟨mod_cast μ₀.le, mod_cast l.1.le⟩ hz.1 (fun j => ?_) ?_
  · exact (gap_le (hz.1 _) ((gap_le (hz.1 _) (close j)).2 (leg b u j))).2 (((Valuation.map_sub_swap ..).trans_le (tiny j)).trans (negPower_anti l.1.le))
  filter_upwards [annulus_open b, eventually_all.2 fun j : _ × _ => leg_same (X := Unit) (bounded_single (st.log_ne b)) (const_mem_boundedFamilies (a u j - x j)) j.1 (negPower_pos s)] with η disc legs y l
  refine ⟨disc y l, ?_⟩
  rintro w rfl ne deep
  have k (j) := (gap_le (ne j.1) (deep j)).2 (max_eq_left_iff.1 ((legs j () z rfl w (side_le l _)).trans (max_eq_left (tiny j))))
  rw [same (disc _ l) ⟨ne, fun j => (gap_le (ne _) ((k j).trans (negPower_le_one.2 s₀.le))).2 (by simpa using int (disc _ l) j)⟩]
  exact (low u w (disc _ l)).2 ((tube ne).2 fun j => (k j).trans lt.le)

end SteinbergForms.Leaf.Potential

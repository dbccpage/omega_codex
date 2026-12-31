import Gln.GaussianModel.SteinbergForms.Canonical.LimitFibre.Graph.TorsionPointBall
import Gln.GaussianModel.SteinbergForms.Canonical.LimitFibre.Defs

noncomputable section
namespace SteinbergForms.Canonical.Graph
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl)
open Leaf Leaf.Roots Finset Filter Topology
open Filling (IsBump Wall)
open scoped NNReal MatrixGroups
variable [SteinbergRankThree.Datum] {n r s q : ℕ} [NeZero n] {ε : ℝ≥0} {z : Pt n} {k : Fin n} {a : Matrix (Fin n) (Fin n) ℚ_[ℓ]}

structure Fit (n : ℕ) [NeZero n] (r s : ℕ) (ε : ℝ≥0) : Prop where
  hi : ε ≤ pw s * (pw r * pw 2)
  lo : pw r / base * pw r < ε * pw s
  size (z : Pt n) : Close r z → z.base.size = 1

namespace Fit
variable (F : Fit n r s ε)
include F

theorem lt : pw r / base * pw r < ε := F.lo.trans_le (mul_le_of_le_one_right' (by simp))
theorem le : ε ≤ pw r := F.hi.trans (by simp [← pw_add]; linarith)

variable (c : Close r z) (e : ‖log z.base‖₊ = ε)
include c e

theorem trace : ‖∑ i, z.log i i‖₊ = ε := (estimate (F.size z c) (c · · |>.height) (e ▸ F.le) (e ▸ F.lt)).1.trans e

theorem diag (j) : max ‖z.log j j‖₊ (pw r / base * pw r) = max (‖z.log‖₊ * term 1 j z) (pw r / base * pw r) :=
  diagonal (F.size z c) (c · · |>.height) (e ▸ F.le) (e ▸ F.lt) j

theorem exists_le : ∃ j, ε ≤ ‖z.log‖₊ * term 1 j z := by
  obtain ⟨j, -, l⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty univ_nonempty fun i => z.log i i
  replace l : ε ≤ ‖z.log j j‖₊ := (F.trace c e).ge.trans l
  exact ⟨j, l.trans (of_max (F.diag c e j).symm (F.lt.trans_le l)).ge⟩

theorem le_log : ε ≤ ‖z.log‖₊ := let ⟨j, l⟩ := F.exists_le c e; have b := coords_le (nnnorm_pos.1 (pos_of_gt (e ▸ F.lt))) j
  l.trans (mul_le_of_le_one_right' (mul_le_one' (pow_le_one' b.1 1) b.2))

theorem corner (h : Corner k z) : ‖z.log k k‖₊ = ε := by
  have o := h.eq_one (nnnorm_pos.1 (pos_of_gt (e ▸ F.lt)))
  have lt := F.lt.trans_le (F.le_log c e)
  refine (norm_sum_eq (f := fun i => z.log i i) fun j ne => ?_).symm.trans (F.trace c e)
  refine (le_sup_left.trans_lt ((F.diag c e j).trans_lt (max_lt (mul_lt_of_lt_one_right (pos_of_gt lt) ?_) lt))).trans_eq
    (of_max (by simpa [term, o] using F.diag c e k) lt).symm
  exact (mul_le_of_le_one_left' (pow_le_one' (h j ne).1.le 1)).trans_lt (h j ne).2
end Fit

omit [NeZero n] in
theorem det_ne [NeZero q] (d : ‖a.det‖ = q) : a.det ≠ 0 := norm_ne_zero_iff.1 (d ▸ NeZero.ne _)

theorem coords_smul [NeZero q] (d : ‖a.det‖ = q) (o : log z.base ≠ 0) (u) : z.first u = (a • z).first u ∧ z.second u = (a • z).second u ^ q :=
  ⟨by simp only [Shtuka.first, z.period_smul (det_ne d)], by rw [Shtuka.second_smul o (det_ne d), d, NNReal.rpow_inv_natCast_pow _ (NeZero.ne q)]⟩

theorem Corner.smul [NeZero q] (h : Corner k z) (d : ‖a.det‖ = q) (o : log z.base ≠ 0) : Corner k (a • z) := fun j ne =>
  have e := coords_smul d o (Pi.single j 1); ⟨e.1 ▸ (h j ne).1, (pow_lt_one_iff (NeZero.ne q)).1 (e.2 ▸ (h j ne).2)⟩

theorem term_eq (p : 0 < z.first (Pi.single k 1)) (o : 0 < z.second (Pi.single k 1)) :
    term q k z = (ℓ : ℝ) ^ (-(q * (Filling.Wall.coord 0 k).ord z + (Filling.Wall.coord 1 k).ord z)) := by
  simp [term, Filling.Wall.ord, Filling.Wall.abs, Filling.Wall.coord, Real.rpow_add ell_gt_zero, mul_comm (q : ℝ), Real.rpow_mul ell_gt_zero.le, Real.rpow_logb ell_gt_zero ell_gt.ne', p, o]; ring

theorem bound_eq [NeZero q] (p : 0 < term q k z) (t) : ((2 : ℝ) • Filling.Divisor.term q k).bound t z = (pw t / term q k z ^ 2 : ℝ≥0) := by
  rw [NNReal.coe_div, NNReal.coe_pow, term_eq (pos_iff_ne_zero.2 fun e => by simp [term, e, NeZero.ne q] at p) (pos_of_mul_pos_right p zero_le), pw, NNReal.coe_rpow,
    NNReal.coe_inv, NNReal.coe_natCast, ← Real.rpow_neg_eq_inv_rpow, ← Real.rpow_mul_natCast ell_gt_zero.le, ← Real.rpow_sub ell_gt_zero, Filling.Divisor.bound]
  simp only [map_smul, Filling.Divisor.term, map_add, Finsupp.linearCombination_single, smul_eq_mul]; congr 1; push_cast; ring

theorem eventually_height (y : Roots ℂ_[ℓ]) (c : ℚ_[ℓ]) (p : 0 < ε) : ∀ᶠ b in 𝓝 y, (c • b - c • y).height < ε := by
  obtain ⟨δ, pδ, l⟩ := exists_pos_mul_lt p ‖c‖₊
  obtain ⟨r, p, h⟩ := exists_le_norm ℂ_[ℓ] pδ
  exact (eventually_norm_sub_lt y p).mono fun b k => by grw [← smul_sub, height_smul, le_of_not_ge fun l => k.not_ge (h _ l), l]

theorem log_of_height {b y : Roots ℂ_[ℓ]} (h : (b - y).height < ‖log y‖₊) : ‖log b‖₊ = ‖log y‖₊ :=
  NNReal.eq (norm_eq_of_lt ((log (K := ℂ_[ℓ])).map_sub b y ▸ (nnnorm_log_le _).trans_lt h))

theorem affinoid_le {Y : Set (Pt n)} {f} (h : Affinoid Y) (a : f ∈ analytic Y) {c : Cl} (p : c ≠ 0) :
    Affinoid {z ∈ Y | ‖f z‖₊ ≤ ‖c‖₊} ∧ Affinoid {z ∈ Y | ‖c‖₊ ≤ ‖f z‖₊} :=
  ⟨by simpa using h.sep (ι := Unit) (algebraMap_mem (analytic Y) c) (fun _ => a) (nnnorm_pos.2 p) (by simp),
    by simpa using h.sep (ι := Unit) a (fun _ => algebraMap_mem (analytic Y) c) (nnnorm_pos.2 p) (by simp)⟩

theorem exists_radius (d : a.det ≠ 0) : ∃ R < 1, ∀ r (z : Pt n), Close r (a • z) → ‖z.entry‖ ≤ R := by
  obtain ⟨ρ, l, h⟩ := exists_norm_le Cl 1
  refine (Cover.Points.exists_entry_le a⁻¹ l).imp fun R => And.imp_right fun k r z c => ?_
  simpa only [← mul_smul, a.nonsing_inv_mul d.isUnit, one_smul] using k (a • z) ((pi_norm_le_iff_of_nonempty _).2 fun i => (pi_norm_le_iff_of_nonempty _).2 fun j =>
    h _ (sub_add_cancel ((a • z).entry i j) _ ▸ height_add_le ((c i j).height.trans (by simp))
      ((height_smul _).trans_le (mul_le_one' (by rw [Matrix.one_apply]; split <;> simp) (height_unity.trans_le (base_mem.2.trans (by simp)))))))

theorem ell (s : ℕ) : ‖(ℓ : Cl) ^ s‖₊ = pw s := by rw [nnnorm_pow, power_natCast₂]; exact congrArg (· ^ s) (NNReal.eq norm_ell)

theorem log_base_smul (z : Pt n) : log (a • z).base = a.det • log z.base := by rw [Shtuka.base_smul]; exact LinearMap.map_smul ..

variable (a) in
theorem analytic_gap (Y) (p : Fin n × Fin n) : (fun z => gap (a • z) p.1 p.2 ((ℓ : ℚ_[ℓ])⁻¹ ^ r) - 1) ∈ analytic Y := by
  simpa [gap, div_eq_mul_inv] using! sub_mem (mul_mem (Cover.Points.analytic_smul Y a p.1 p.2 ((ℓ : ℚ_[ℓ])⁻¹ ^ r))
    (algebraMap_mem _ (((1 : Matrix _ _ ℚ_[ℓ]) p.1 p.2 • (unity : Roots Cl)) ((ℓ : ℚ_[ℓ])⁻¹ ^ r))⁻¹)) (one_mem _)

variable (a k) in
theorem analytic_log {Y} (h : Affinoid Y) : (fun z : Pt n => (a • z).log k k) ∈ analytic Y := by
  convert sum_mem (t := univ) fun l _ => (analytic Y).smul_mem (x := (·.log l k)) ⟨Classical.ofNonempty, h.bounded.analytic_log _ l k⟩ (algebraMap _ _ (a k l))
  simp [Shtuka.log_smul]

theorem affinoid_base {Y : Set (Pt n)} (h : Affinoid Y) {c : Cl} (nc : c ≠ 0) : Affinoid {z ∈ Y | ‖log (a • z).base‖₊ = ‖c‖₊} := by
  obtain ⟨δ, pδ, l⟩ := exists_pos_mul_lt (norm_pos_iff.2 nc) ‖a.det‖
  obtain ⟨t, g, m, near⟩ := h.bounded.inside.exists_log_base pδ
  have ag (Y) : algebraMap _ Cl a.det • g ∈ analytic Y := (analytic Y).smul_mem (x := g) ⟨t, .of_polys m⟩ _
  refine (congrArg Affinoid (Set.ext fun z => .trans (and_congr_right fun m => ?_) and_assoc.symm)).mpr (affinoid_le (affinoid_le h (ag _) nc).1 (ag _) nc).2
  have : ‖toC (a.det • g z) - log (a • z).base‖ < ‖c‖ := by grw [log_base_smul, show toC (a.det • g z) = a.det • toC (g z) from (toC (K := Cl)).toLinearMap.map_smul .., ← smul_sub, _root_.norm_smul, near z m, l]
  rw [← le_antisymm_iff, ← NNReal.coe_inj, ← NNReal.coe_inj, algebraMap_smul]; simp only [coe_nnnorm, Pi.smul_apply, ← norm_toC (a.det • g z)]
  exact ⟨fun e => (norm_eq_of_lt (e ▸ this)).trans e, fun e => (norm_eq_of_lt (by rwa [norm_sub_rev, e])).trans e⟩

theorem affinoid_support [NeZero q] (d : ‖a.det‖ = q) {c : Cl} (nc : c ≠ 0) :
    Affinoid {z : Pt n | Close r (a • z) ∧ ‖log (a • z).base‖₊ = ‖c‖₊ ∧ ‖c‖₊ * pw s ≤ ‖(a • z).log k k‖₊} := by
  have bdd : Bounded {z : Pt n | Close r (a • z) ∧ ‖log (a • z).base‖₊ = ‖c‖₊} := (exists_radius (det_ne d)).imp fun R => And.imp_right fun h =>
    ⟨‖c‖ / q, by have := NeZero.pos q; positivity, fun z m =>
      ⟨h r z m.1, by rw [← coe_nnnorm c, ← m.2, coe_nnnorm, log_base_smul, _root_.norm_smul, d, mul_div_cancel_left₀ _ (NeZero.ne _)]⟩⟩
  obtain ⟨Y, h, sub⟩ := bdd.exists_affinoid
  refine (congrArg Affinoid (Set.ext fun z => ?_)).mpr ((affinoid_base (a := a) (affinoid_le h (analytic_log k a h) (mul_ne_zero nc (pow_ne_zero s cast_ell_ne))).2 nc).sep
    (f := fun _ => (ℓ : Cl) ^ 2) (algebraMap_mem (analytic _) _) (analytic_gap (r := r) a _) (negPower_pos (2 : ℕ)) fun _ _ _ => (ell 2).ge)
  simp only [Set.mem_ofPred, nnnorm_mul c, ell, Nat.cast_ofNat, Prod.forall]
  exact ⟨fun m => ⟨⟨⟨sub ⟨m.1, m.2.1⟩, m.2.2⟩, m.2.1⟩, m.1⟩, fun m => ⟨m.2, m.1.2, m.1.1.2⟩⟩

theorem _root_.SteinbergForms.Filling.IsBump.pow_mul {y D c f} (h : IsBump (⊥ : Subgroup (Unit × SL(n, ℚ_[ℓ]))) y D c ∅ f) {N : ℕ} (p : 0 < N) {t : Stage} {ξ : Pt n → Cl} (m : t.Analytic .univ ξ)
    (l : ∀ z, ‖ξ z‖ ≤ 1) : IsBump (⊥ : Subgroup (Unit × _)) y ((N : ℝ) • D) (N * c) ∅ (f ^ N * ξ) := by
  have sub : (f ^ N * ξ).support ⊆ f.support := fun z h e => h (by simp [e, p.ne'])
  have B {z c} (h : ‖f z‖ ≤ D.bound c z) : ‖(f ^ N * ξ) z‖ ≤ ((N : ℝ) • D).bound (N * c) z := by
    grw [Cover.Points.bound_smul, Pi.mul_apply, norm_mul, l, mul_one, Pi.pow_apply, norm_pow, h]
  obtain ⟨s, k⟩ := h.stage
  exact ⟨(exists_ge_ge s t).imp fun _ h => mul_mem (pow_mem (Stage.functions_mono h.1 k) _) (Stage.functions_mono h.2 fun _ _ _ c => m.conj c trivial trivial), h.bounded.subset sub,
    fun w i => (h.walls w (Finsupp.support_smul i)).imp fun _ => And.imp_right fun h z m => h z (sub m), fun z => by simpa using B (h.le z),
    h.analytic.imp fun _ => And.imp_right fun h Ω a b => (h Ω a b).imp fun _ => And.imp_right fun h V i => (h V i).imp_right <|
      .imp (fun h => (analytic V).mul_mem (pow_mem h _) ⟨t, m.subset (Set.subset_univ _)⟩) fun h z m => B (h z m), by simp⟩

theorem exists_bump [NeZero q] (d : ‖a.det‖ = q) {y : Roots Cl} (F : Fit n r s ‖log (a.det • y)‖₊) (k : Fin n) : ∃ f : Pt n → Cl,
    IsBump (⊥ : Subgroup (Unit × _)) y ((2 : ℝ) • Filling.Divisor.term q k) (s * q) ∅ f ∧ (∀ z, f z ≠ 0 → Close r (a • z) ∧ ∃ j, ‖f z‖₊ * term q k z ≤ term q j z) ∧
      ∀ z, Close r (a • z) → ‖log (a • z).base‖₊ = ‖log (a.det • y)‖₊ → Corner k (a • z) → ‖f z‖₊ = 1 := by
  have eU : ∀ᶠ b in 𝓝 (up y), ‖log (a.det • b)‖₊ = ‖log (a.det • y)‖₊ := by
    have e : ‖log (a.det • up y)‖₊ = ‖log (a.det • y)‖₊ := by rw [← up.map_smul, log_up]; exact NNReal.eq (norm_toC _)
    exact (eventually_height (up y) a.det (pos_of_gt F.lt)).mono fun b h => (log_of_height (e ▸ h)).trans e
  generalize log (a.det • y) = c at *
  have pc := pos_of_gt F.lt; have nc := nnnorm_pos.1 pc
  let X (z : Pt n) := (a • z).log k k
  let w (p : Fin n × Fin n) (z : Pt n) := gap (a • z) p.1 p.2 ((ℓ : ℚ_[ℓ])⁻¹ ^ r) - 1
  let S := {z : Pt n | Close r (a • z) ∧ ‖log (a • z).base‖₊ = ‖c‖₊ ∧ ‖c‖₊ * pw s ≤ ‖X z‖₊}
  have aw := analytic_gap (r := r) a; have aX {Y} := analytic_log (Y := Y) k a
  have aff : Affinoid S := affinoid_support d nc
  have an : (fun z => (c / X z) ^ q) ∈ analytic S := pow_mem (mul_mem (algebraMap_mem (analytic S) c) (show X⁻¹ ∈ analytic S from
    (aX aff).imp fun _ h => h.inv (mul_pos pc (negPower_pos s)) fun _ m => m.2.2)) q
  have off {z} (m : z ∈ S) : log z.base ≠ 0 := fun e => nc (by simpa [log_base_smul, e] using m.2.1.symm)
  have T {z} (m : z ∈ S) (j) : term q j z = term 1 j (a • z) ^ q := by rw [term, (coords_smul d (off m) _).1, (coords_smul d (off m) _).2, term, pow_one, mul_pow]
  have eX {z} (m : z ∈ S) : ‖(a • z).log‖₊ * term 1 k (a • z) = ‖X z‖₊ := of_max (F.diag m.1 m.2.1 k).symm (F.lo.trans_le m.2.2)
  have pX {z} (m : z ∈ S) : 0 < ‖(a • z).log‖₊ ∧ 0 < term 1 k (a • z) := CanonicallyOrderedAdd.mul_pos.1 (eX m ▸ pos_of_gt (F.lo.trans_le m.2.2))
  have N {z} (m : z ∈ S) : ‖S.indicator (fun z => (c / X z) ^ q) z‖₊ * term q k z = (‖c‖₊ / ‖(a • z).log‖₊) ^ q := by
    rw [Set.indicator_of_mem m, T m, nnnorm_pow, ← mul_pow, nnnorm_div, ← eX m, ← div_div, div_mul_cancel₀ _ (pX m).2.ne']
  have B (z t) (h : z ∈ S → ‖c‖₊ / ‖(a • z).log‖₊ * term 1 k (a • z) ≤ pw t) :
      ‖S.indicator (fun z => (c / X z) ^ q) z‖ ≤ ((2 : ℝ) • Filling.Divisor.term q k).bound (t * q) z := by
    by_cases m : z ∈ S; swap; · rw [Set.indicator_of_notMem m, norm_zero]; exact Real.rpow_nonneg ell_gt_zero.le _
    have p : 0 < term q k z := T m k ▸ pow_pos (pX m).2 q
    grw [bound_eq p, ← coe_nnnorm, NNReal.coe_le_coe, le_div_iff₀ (by positivity), sq, ← mul_assoc, N m, T m, ← mul_pow, h m, negPower_pow]
  have one {z} (m : z ∈ S) : ‖c‖₊ / ‖(a • z).log‖₊ ≤ 1 ∧ term 1 k (a • z) ≤ 1 := have b := coords_le (nnnorm_pos.1 (m.2.1 ▸ pc)) k
    ⟨div_le_one_of_le₀ (F.le_log m.1 m.2.1) zero_le, mul_le_one' (pow_le_one' b.1 1) b.2⟩
  refine ⟨S.indicator fun z => (c / X z) ^ q, ⟨((Analytic.eventually an).and aff.fixes).exists.imp fun _ h => h.1.indicator_mem h.2, aff.bounded.subset Set.support_indicator_subset,
    fun l m => ⟨(‖c‖₊ * pw s) ^ q, pow_pos (pos_of_gt F.lo) _, fun z h => ?_⟩, fun z => by simpa using B z 0 fun m => by simpa using mul_le_one' (one m).1 (one m).2,
    ⟨_, eU, fun Ω h u => ?_⟩, by simp⟩, fun z h => ?_, fun z h e o => ?_⟩
  · replace h := Set.support_indicator_subset h
    have b := coords_le (off h) k
    have : (‖c‖₊ * pw s) ^ q ≤ term q k z := by
      grw [T h, h.2.2, ← eX h, show ‖(a • z).log‖₊ ≤ 1 from pi_nnnorm_le_iff.2 fun i => pi_nnnorm_le_iff.2 fun j =>
        log_gap (z := a • z) i j ▸ (nnnorm_log_le _).trans ((h.1 i j).height.trans (by simp)), one_mul]
    classical
    obtain m | m := mem_union.1 (Finsupp.support_add (Finsupp.support_smul m)) <;> obtain rfl := mem_singleton.1 (Finsupp.support_single_subset m)
    exacts [this.trans ((mul_le_of_le_one_right' b.2).trans (pow_le_of_le_one zero_le b.1 (NeZero.ne q))), this.trans (mul_le_of_le_one_left' (pow_le_one' b.1 q))]
  · classical
    refine ⟨insert (Ω ∩ S) (insert {z ∈ Ω | ‖X z‖₊ ≤ ‖c * ℓ ^ s‖₊} (univ.image fun p => {z ∈ Ω | ‖(ℓ : Cl) ^ 2‖₊ ≤ ‖w p z‖₊})), fun z m => ?_, ?_⟩
    · simp only [coe_insert, Set.sUnion_insert, Set.mem_union, coe_image, Set.sUnion_image, Set.mem_iUnion, Set.mem_ofPred, m, true_and, ell, nnnorm_mul]
      by_contra! h
      exact h.1 ⟨m, fun i j => (h.2.2 (i, j) (by simp)).le, by rw [Shtuka.base_smul]; exact u z m, h.2.1.le⟩
    simp only [forall_mem_insert, forall_mem_image]
    refine ⟨⟨h.inter aff, .inl (Exists.imp (fun _ h => (h.subset Set.inter_subset_right).congr fun z m => (Set.indicator_of_mem m.2 fun z => (c / X z) ^ q).symm) an)⟩,
      ⟨(affinoid_le h (aX h) (mul_ne_zero nc (pow_ne_zero _ cast_ell_ne))).1, .inr fun z l => B z s fun m => mul_le_of_le_one_of_le (one m).1 (le_of_mul_le_mul_left ?_ pc)⟩,
      fun p _ => ⟨(affinoid_le h (aw _ p) (pow_ne_zero _ cast_ell_ne)).2, .inr fun z l => B z s fun m => mul_le_of_le_of_le_one ((div_le_iff₀ (pX m).1).2 ?_) (one m).2⟩⟩
    · exact (mul_le_mul' (F.le_log m.1 m.2.1) le_rfl).trans (by grw [eX m, l.2, nnnorm_mul, ell])
    · grw [F.hi, show pw 2 ≤ _ from (ell 2).ge.trans l.2, ← (m.1 p.1 p.2).log_eq, log_gap, nnnorm_le_pi_nnnorm ((a • z).log p.1), nnnorm_le_pi_nnnorm (a • z).log]
  · replace h := Set.support_indicator_subset h
    exact ⟨h.1, (F.exists_le h.1 h.2.1).imp fun j l => by grw [N h, T h, (div_le_iff₀' (pX h).1).2 l]⟩
  · have := F.corner h e o
    rw [Set.indicator_of_mem (show z ∈ S from ⟨h, e, (mul_le_of_le_one_right' (by simp)).trans this.ge⟩), nnnorm_pow, nnnorm_div, this, div_self pc.ne', one_pow]

end SteinbergForms.Canonical.Graph

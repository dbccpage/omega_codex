import Gln.GaussianModel.SteinbergForms.Leaf.PotentialTheory.NearbyLegs
import Gln.GaussianModel.SteinbergForms.Leaf.PotentialTheory.SmallComponents

noncomputable section
namespace SteinbergForms.Leaf.Potential
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl)
open Filter Set Matrix
open Roots (log unity fn)
open Curve (nice tilt)
open scoped NNReal MatrixGroups Topology Pointwise
variable [SteinbergRankThree.Datum] {n m N : ℕ} {X : Type} {V : Set (Pt n)} {ε q r C : ℝ≥0} {a b c : ℂ_[ℓ]}

def Rel (q ε : ℝ≥0) (a b : ℂ_[ℓ]) : Prop := ‖a - b‖₊ ≤ q * max ε ‖a‖₊

namespace Rel

theorem of_le (h : ‖a - b‖₊ ≤ r * ‖a‖₊) (l : r ≤ q) : Rel q ε a b := h.trans (mul_le_mul' l (le_max_right ..))

theorem trans (h : Rel q ε a b) (k : Rel q ε b c) (l : q ≤ 1) : Rel q ε a c := Curve.val_trans NormedField.valuation b h <|
  le_trans k (mul_le_mul_right (max_le (le_max_left ..) ((nn_le_iff (le_trans h (mul_le_of_le_one_left' l))).1 (le_max_right ..))) q)

theorem mul (h : Rel q ε a b) (l : ε * ‖c‖₊ ≤ r) : Rel q r (a * c) (b * c) := by
  unfold Rel at *; grw [← sub_mul, nnnorm_mul, h, mul_assoc, max_mul, l, nnnorm_mul]

end Rel

theorem exists_drop (a : ℂ_[ℓ]) : ∃ b : Cl, ‖a - toC b‖₊ ≤ pw 1 * ‖a‖₊ := by
  obtain rfl | o := eq_or_ne a 0; · exact ⟨0, by simp⟩
  exact ((InC.dense (K := Cl)).exists_dist_lt a (NNReal.coe_pos.2 (mul_pos (negPower_pos 1) (nnnorm_pos.2 o)))).imp fun _ h => (dist_eq_norm a _ ▸ h).le

def drop (a : ℂ_[ℓ]) : Cl := (exists_drop a).choose

theorem drop_near (a) : ‖a - toC (drop a)‖₊ ≤ pw 1 * ‖a‖₊ := (exists_drop a).choose_spec
@[simp] theorem nn_drop (a) : ‖drop a‖₊ = ‖a‖₊ := by simpa using max_eq_of_near (powNeg_lt_one_iff.2 one_pos) (Rel.of_le (ε := 0) (drop_near a) le_rfl)
theorem akin_drop (p : 0 < ε) : Akin ε a (toC (drop a)) := .of_le p (powNeg_lt_one_iff.2 one_pos) (Rel.of_le (drop_near a) le_rfl)
theorem akin_toC {a b : Cl} : Akin ε (toC a) (toC b) ↔ Akin ε a b := by simp only [Akin, ← map_sub, nnnorm_toC]

open Classical in
variable (X V) in
def mixed : Subalgebra Cl (X × Pt n → Cl) where
  carrier := {f | ∃ s : Finset (Pt n → Cl), (∀ b ∈ s, Analytic V b) ∧ ∀ x, (fun z => f (x, z)) ∈ Submodule.span IntegralSubring₂ (s : Set (Pt n → Cl))}
  algebraMap_mem' c := ⟨{fun _ => c}, by simpa using analytic_const c, fun _ => Submodule.subset_span (by simp)⟩
  add_mem' := fun ⟨s, a, h⟩ ⟨t, b, k⟩ => ⟨s ∪ t, Finset.forall_mem_union.2 ⟨a, b⟩, fun x => add_mem (Submodule.span_mono (by simp) (h x)) (Submodule.span_mono (by simp) (k x))⟩
  mul_mem' := fun ⟨s, a, h⟩ ⟨t, b, k⟩ => ⟨s * t, Finset.forall_mem_image₂.2 fun _ u _ v => analytic_mul₂ (a _ u) (b _ v), fun x => by
    rw [Finset.coe_mul, ← Submodule.span_mul_span]; exact Submodule.mul_mem_mul (h x) (k x)⟩

theorem mixed_snd {g} (h : Analytic V g) : (fun p => g p.2) ∈ mixed X V := ⟨{g}, by simpa, fun _ => Submodule.subset_span (by simp)⟩

theorem mixed_fst {f : X → ℂ_[ℓ]} (h : ∀ x, ‖f x‖₊ ≤ C) (p : 0 < ε) : ∃ g ∈ mixed X V, ∀ p, ‖toC (g p) - f p.1‖₊ ≤ ε := by
  choose g k using fun x => (InC.dense (K := Cl)).exists_dist_lt (f x) (NNReal.coe_pos.2 p)
  have k (x) : ‖toC (g x) - f x‖₊ ≤ ε := (dist_eq_norm' (f x) _ ▸ k x).le
  obtain ⟨c, l⟩ := NormedField.exists_lt_nnnorm Cl (max ε C)
  refine ⟨(g ·.1), ⟨{fun _ => c}, by simpa using analytic_const c, fun x => ?_⟩, (k ·.1)⟩
  have : ‖g x / c‖₊ ≤ 1 := by simpa using div_le_one_of_le₀ (((nn_le_iff (le_max_of_le_left (k x))).2 (le_max_of_le_right (h x))).trans l.le) zero_le
  rw [Finset.coe_singleton]; exact Submodule.mem_span_singleton.2 ⟨⟨_, this⟩, funext fun _ => div_mul_cancel₀ _ (nnnorm_pos.1 l.pos)⟩

theorem family_snd {y} (h : Family (analytic V) V y) : Family (mixed X V) {p | p.2 ∈ V} (y ·.2) :=
  ⟨h.1.imp fun _ h => ⟨h.1, fun p => h.2 p.2⟩, fun a ε p => let ⟨_, a, h⟩ := h.2 a ε p; ⟨_, mixed_snd a, fun p => h p.2⟩⟩

variable (X V) in
abbrev tilts := nice (mixed X V) {p | p.2 ∈ V}

theorem spanned_of {f : X → Pt n → ℂ_[ℓ]} {g} (l : q ∈ Ico (pw 1) 1) (m : g ∈ mixed X V) (h : ∀ x, ∀ z ∈ V, Rel q 1 (f x z) (toC (g (x, z)))) :
    Spanned V (range fun x z => drop (f x z)) q := m.imp fun _ m => ⟨m.1, forall_mem_range.2 fun x => ⟨_, m.2 x, fun z m => by
  have : Rel q 1 (toC (drop (f x z))) (f x z) := .of_le (by rw [← nnnorm_neg]; simpa using drop_near _) l.1
  simpa only [Rel, ← map_sub, nnnorm_toC] using this.trans (h x z m) l.2.le⟩⟩

theorem Spanned.union {𝒯 𝒮} : Spanned V 𝒯 q → Spanned V 𝒮 q → Spanned V (𝒯 ∪ 𝒮) q := open Classical in fun ⟨s, a, h⟩ ⟨t, b, k⟩ =>
  ⟨s ∪ t, Finset.forall_mem_union.2 ⟨a, b⟩, fun f => Or.rec (fun m => (h f m).imp fun _ => .imp_left (Submodule.span_mono (by simp) ·)) fun m => (k f m).imp fun _ => .imp_left (Submodule.span_mono (by simp) ·)⟩

variable [NeZero n]

theorem approx_sharp (b : Bounded V) (k i) {a : X → Fin n → Curve} (h : ∀ r (p : 0 < r) R j, (a ·.1.1 j) ∈ (tilts X V).near p R) (e : 0 < ε) :
    ∃ g ∈ mixed X V, ∀ x, ∀ z ∈ V, Rel z.base.blur ε ((z.side k).sharp (a x ⬝ᵥ z.column k i)) (toC (g (x, z))) := by
  obtain ⟨c, o, r, p, R, l⟩ := hasBoundedRange_side b (z := id) (mem_principal_self V) k
  lift c to ℝ≥0 using o.le
  have F : Family (analytic V) V (·.side k) := by simp only [Shtuka.side]; split; exacts [.const _, b.family_base]
  have B : (tilts X V).Base r R (·.1.2.side k) := by
    refine ⟨fun s => (l s.2).2, sub_mem (fun _ => (Curve.family_iff.1 (family_snd F)).2 _) (one_mem _), fun j => ?_⟩
    have U : (fun s : V => tilt (s.1.side k) - 1) ∈ (nice (analytic V) V).alg := sub_mem (fun _ => (Curve.family_iff.1 F).2 _) (one_mem _)
    obtain ⟨d, pos, lo⟩ : ∃ d > 0, ∀ z ∈ V, d ≤ ‖(tilt (z.side k) - 1).seq j‖₊ := ⟨c ^ ((ℓ ^ j : ℕ) : ℝ)⁻¹, NNReal.rpow_pos o, fun z m =>
      le_of_pow_le_pow_left₀ (n := ℓ ^ j) (by simp) zero_le (by rw [NNReal.rpow_inv_natCast_pow _ (by simp), Tilted.nnnorm_seq, Curve.nnnorm_tilt_sub]; exact (l m).1)⟩
    refine ⟨⟨d⁻¹, inv_pos.2 pos, fun s => by simpa using inv_anti₀ pos (lo _ s.2)⟩, fun ε e => ?_⟩
    obtain ⟨δ, q, u⟩ := exists_between (lt_min pos (mul_pos e (mul_pos pos pos)))
    rw [lt_min_iff] at u
    obtain ⟨g, a, h⟩ := (U j).2 δ q
    have e (z) (m : z ∈ V) : d ≤ ‖toC (g z)‖₊ := (Akin.of_lt ((h ⟨z, m⟩).trans_lt u.1)).ge_iff.2 (lo z m)
    refine ⟨_, mixed_snd (analytic_inv₂ a ⟨d, pos, by simpa using e⟩), fun s => ?_⟩
    simp only [map_inv₀, Tilted.seq_inv, Pi.inv_apply]
    rw [inv_sub_inv (nnnorm_pos.1 (pos.trans_le (e _ s.2))) (nnnorm_pos.1 (pos.trans_le (lo _ s.2))), nnnorm_div, nnnorm_mul, ← nnnorm_neg, neg_sub]
    exact NNReal.div_le_of_le_mul (by grw [← e _ s.2, ← lo _ s.2, ← u.2]; exact h ⟨_, s.2⟩)
  let M : Matrix (Fin n) (Fin n) ((tilts X V).near p R) := of fun i j => ⟨_, Curve.families_near le_rfl p (Algebra.subset_adjoin ⟨_, family_snd (b.family_entry i j), rfl⟩)⟩
  have m (j) : (·.1.2.column k i j) ∈ (tilts X V).near p R := by
    simp only [Shtuka.column]; split; · simpa [M, Shtuka.mat] using (M i j).2
    convert (M.adjugate j i).2 with z
    have := congrFun₂ (((Pi.evalRingHom _ z).comp ((tilts X V).near p R).val.toRingHom).map_adjugate M) j i
    exact (this.trans (congrArg (adjugate · j i) (Matrix.ext fun _ _ => Roots.fn_up _))).symm
  have δ := mul_pos (negPower_pos 1) e
  obtain ⟨u, m, L⟩ := B.approx (p := p) (f := fun s => a s.1.1 ⬝ᵥ s.1.2.column k i) (by convert sum_mem (t := .univ) fun j _ => mul_mem (h r p R j) (m j); simp [dotProduct]) δ
  obtain ⟨g, m, G⟩ := (m 0).2 _ δ
  simp only [← untilt_apply] at G
  refine ⟨g, m, fun x z v => le_trans ?_ (mul_le_mul_left (z.blur_side k) _)⟩
  have E (c) : pw 1 * ε ≤ (z.side k).blur * max ε c := mul_le_mul' (Roots.le_blur _) (le_max_left ..)
  rw [Roots.nnnorm_sharp]
  exact Curve.val_trans NormedField.valuation _ (Curve.sharp_sub (le_max_right ..) ((L ⟨(x, z), v⟩ _ (Roots.isLeg (Shtuka.side_ne (b.log_ne v) k))).1.trans
    (max_le (mul_le_mul' (negPower_anti (min_le_right ..)) (le_max_right ..)) (E _)))) ((Valuation.map_sub_swap ..).trans_le (le_trans (G ⟨(x, z), v⟩) (E _)))

theorem spanned_base (b : Bounded V) {y : X → Roots ℂ_[ℓ]} (h : ∃ r < 1, ∀ x, ‖y x‖ ≤ r) (d : ℚ) (l : q ∈ Ico (pw 1) 1) :
    Spanned V (range fun x z => drop (untilt (tilt (z.base - y x) - 1) / toC (scalar d))) q := by
  have F : Family (mixed X V) {p | p.2 ∈ V} (y ·.1) := ⟨h.imp fun _ h => ⟨h.1, fun _ _ => h.2 _⟩, fun a ε p =>
    (mixed_fst (C := 1) (ε := ⟨ε, p.le⟩) (fun x => ((y x).norm_apply a).le) p).imp fun _ h => ⟨h.1, fun s _ => h.2 s⟩⟩
  have U : (fun s => tilt (s.1.2.base - y s.1.1) - 1) ∈ (tilts X V).alg := sub_mem (fun _ => (Curve.family_iff.1 (Local.family_sub (family_snd b.family_base) F)).2 _) (one_mem _)
  obtain ⟨g, m, G⟩ := (U 0).2 _ (mul_pos (negPower_pos 1) (negPower_pos d))
  refine spanned_of l (mul_mem m (algebraMap_mem _ (scalar d)⁻¹)) fun x z v => ?_
  have : Rel q (pw d) _ _ := (NormedField.valuation.map_sub_swap ..).trans_le ((G ⟨(x, z), v⟩).trans (mul_le_mul' l.1 (le_max_left ..)))
  simpa [untilt_apply] using! this.mul (c := (toC (scalar d))⁻¹) (r := 1) (by simp)

theorem spanned_gap {M : Axes m} {V : Set (Pt (m + 1))} (b : Bounded V) (A : Affine M V) {k i} (l : Above V (·.factor k i)) (N C) (d : ℚ) :
    ∀ᶠ q in 𝓝[<] 1, Spanned V (range fun (x : Fin m × sums N C) z => drop (gap M (k, x.1) x.2 z / toC (scalar d))) q := by
  obtain ⟨r, o, B⟩ := b.blur_le
  choose! w e D using fun z (m : z ∈ V) => z.exists_ratio (b.log_ne m) (l.pos m).ne'
  have ne (z) (m : z ∈ V) : w z ≠ 0 := by rw [← nnnorm_pos, e z m]; exact inv_pos.2 (l.pos m)
  have L : Leading V fun z => z.form k (M k 0) / w z * toC (scalar d) := ((b.leading_column k i (M k 0)).near o fun z m => by
    grw [div_sub' (ne z m), nnnorm_div, nnnorm_div, D z m, B z m, mul_div_assoc]).mul (f := fun z => z.form k (M k 0) / w z) (.const _)
  have ab : Above V fun z => ‖z.form k (M k 0) / w z * toC (scalar d)‖₊ := (((A k).mul l).mul (.const (negPower_pos d))).mono fun z m => by simp [e z m]
  obtain ⟨⟨R, p, hi⟩, ⟨S, p', lo⟩, r', o', h⟩ := And.intro L.exists_le (And.intro (L.inv ab).exists_le (L.inv ab))
  obtain ⟨u, an, h⟩ := h _ (inv_pos.2 p)
  obtain ⟨g, mem, G⟩ := approx_sharp b k i (a := fun x : Fin m × sums N C => M k x.1.succ - x.2.1 • M k 0) (fun r p R j => by
    have T {b : Fin m × sums N C → Tilted} {C} (h : ∀ x, ‖b x‖₊ ≤ C) := Curve.Nice.teich_mem (R := tilts _ V) (a := (b ·.1.1)) (p := p) (r' := R) fun j =>
      have l (x) : ‖(b x).seq j‖₊ ≤ C + 1 := (Tilted.seq_le_iff ..).2 ((h x).trans (le_self_add.trans (le_self_pow₀ le_add_self (by simp))))
      ⟨⟨C + 1, by positivity, fun _ => l _⟩, fun ε p => (mixed_fst l p).imp fun _ h => ⟨h.1, fun s => h.2 s⟩⟩
    choose b l e using fun a : sums N C => a.2
    convert sub_mem (sum_mem (t := .univ) fun (i : Fin m) _ => Subalgebra.smul_mem _ (T (b := fun x => if x.1 = i then 1 else 0) (C := 1) fun _ => by split <;> simp) (M k i.succ j))
      (Subalgebra.smul_mem _ (sum_mem (t := .univ) fun i _ => T fun x => l x.2 i) (M k 0 j)) with s
    simp [apply_ite teich, ← e, mul_comm]) (inv_pos.2 p')
  filter_upwards [Ico_mem_nhdsLT o, Ico_mem_nhdsLT o', Ico_mem_nhdsLT (powNeg_lt_one_iff.2 one_pos)] with q o o' l
  refine spanned_of l (mul_mem mem (mixed_snd an)) fun x z v => ?_
  have G : Rel q _ _ _ := le_trans (G x z v) (mul_le_mul_left ((B z v).trans o.1) _)
  refine (Rel.trans ?_ (G.mul (inv_mul_le_one_of_le₀ (lo z v) zero_le)) l.2.le).trans (.of_le ?_ o'.1) l.2.le
  · convert (Rel.of_le (ε := 0) (D z v (M k x.1.succ - x.2.1 • M k 0)) ((B z v).trans o.1)).mul (c := (z.form k (M k 0) * toC (scalar d))⁻¹) (r := 1) (by simp) using 1
    exacts [div_div .., by simp; ring]
  · grw [Pi.mul_apply, map_mul, ← mul_sub, nnnorm_mul, h z v, nnnorm_mul, mul_left_comm, max_eq_right]
    exact (inv_anti₀ (ab.pos v) (hi z v)).trans (nnnorm_inv _).ge

end SteinbergForms.Leaf.Potential

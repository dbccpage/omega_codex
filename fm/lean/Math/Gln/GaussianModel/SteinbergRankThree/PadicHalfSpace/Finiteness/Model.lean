import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.NefWeights
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Finiteness.IntegralPoints
import Mathlib.NumberTheory.Padics.ProperSpace

noncomputable section
namespace SteinbergRankThree.Half
open scoped NNReal
open Function Set Filter

variable [Datum] {P : Type} [Leaf P] {𝕜 : Coef} {Y : Set P} {A B : Subalgebra 𝕜.int (P → Cl)} {f : P → Cl} {ρ : P → ℝ≥0}

structure IsModel (Y : Set P) (A : Subalgebra 𝕜.int (P → Cl)) : Prop where
  fg : A.FG
  le : A ≤ Integral 𝕜 Y
  denom {f : P → Cl} : IsFn 𝕜 f → ∃ u ∈ A, (∀ z ∈ Y, ‖u z‖₊ = 1) ∧ ∃ n : ℕ, (ℓ : P → Cl) ^ n * u * f ∈ A
  point (φ : A →ₐ[𝕜.int] Cl) : (∀ a, ‖φ a‖₊ ≤ 1) → ∃ z ∈ Y, ∀ a, φ a = a.1 z

namespace Rees

theorem ell_ne : (ℓ : Cl) ≠ 0 := mod_cast (Fact.out : ℓ.Prime).ne_zero

theorem nnnorm_one_sub {c : Cl} (h : ‖c‖₊ ≤ 1) : ‖1 - ℓ * c‖₊ = 1 := by
  have l : ‖-(ℓ * c)‖₊ < ‖(1 : Cl)‖₊ := by simpa using (mul_le_of_le_one_right' h).trans_lt (inv_lt_one_of_one_lt₀ one_lt_ell)
  rw [sub_eq_add_neg, IsUltrametricDist.nnnorm_add_eq_max_of_nnnorm_ne_nnnorm l.ne', max_eq_left l.le, nnnorm_one]

def affine (a : ℚ_[ℓ] × (Var P → ℚ_[ℓ])) (x : Var P → Cl) : Cl := algebraMap _ _ a.1 + ∑ i, a.2 i • x i

variable (P) in
theorem exists_net (n : ℕ) : ∃ t ⊆ walls (P := P), t.Finite ∧ ∀ w ∈ walls (P := P), ∃ v ∈ t, ∃ b, ‖b‖ ≤ 1 ∧ ∀ x, w x = v x - ℓ ^ n * affine b x := by
  have p : (ℓ : ℚ_[ℓ]) ^ n ≠ 0 := pow_ne_zero _ (mod_cast (Fact.out : ℓ.Prime).ne_zero)
  obtain ⟨t, s, f, c⟩ := Metric.finite_approx_of_totallyBounded (s := {a | ‖a‖ = 1 ∧ affine a ∈ walls (P := P)})
    ((isCompact_sphere 0 1).totallyBounded.subset fun _ h => mem_sphere_zero_iff_norm.2 h.1) _ (norm_pos_iff.2 p)
  refine ⟨affine '' t, image_subset_iff.2 fun _ m => (s m).2, f.image _, fun w m => ?_⟩
  obtain ⟨a, o, e⟩ := Leaf.isWall w m
  obtain rfl : w = affine a := funext e
  obtain ⟨b, k, l⟩ := mem_iUnion₂.1 (c ⟨o, m⟩)
  obtain ⟨d, e⟩ : ∃ d, b - a = (ℓ : ℚ_[ℓ]) ^ n • d := ⟨_, (smul_inv_smul₀ p _).symm⟩
  rw [mem_ball_iff_norm', e, norm_smul, mul_lt_iff_lt_one_right (norm_pos_iff.2 p)] at l
  refine ⟨_, ⟨b, k, rfl⟩, d, l.le, fun x => ?_⟩
  simp only [eq_add_of_sub_eq e, affine, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  simp only [Algebra.smul_def, map_add, map_mul, map_pow, map_natCast, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]; ring

theorem exists_affine {A : Type} [CommRing A] [Algebra 𝕜.int A] (X : Var P → A) (R : ℕ) {b} (h : ‖b‖ ≤ 1) :
    ∃ L : A, ∀ (φ : A →ₐ[𝕜.int] Cl) (x : Var P → Cl), (∀ i, φ (X i) = ℓ ^ R * x i) → φ L = ℓ ^ R * affine b x := by
  have m {a : ℚ_[ℓ]} (h : ‖a‖ ≤ 1) : algebraMap _ Cl a ∈ 𝕜.int := ⟨𝕜.algebraMap_mem a, (nnnorm_algebraMap' Cl a).trans_le h⟩
  rw [norm_prod_le_iff, pi_norm_le_iff_of_nonneg zero_le_one] at h
  refine ⟨(⟨_, m h.1⟩ : 𝕜.int) • (ℓ : A) ^ R + ∑ i, (⟨_, m (h.2 i)⟩ : 𝕜.int) • X i, fun φ x e => ?_⟩
  simp only [map_add, map_sum, map_smul, map_pow, map_natCast, e, affine, mul_add, Finset.mul_sum]
  exact congrArg₂ _ (mul_comm ..) (Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def (b.2 i), mul_left_comm]; rfl)

end Rees
open Rees

variable (𝕜 P) in
theorem exists_isModel_region (R : ℕ) :
    ∃ t : Set (P → Cl), t ⊆ Sec 𝕜 univ (fun z : P => height z / ℓ ^ R) ∧ IsModel (region P R) (Algebra.adjoin 𝕜.int t) := by
  obtain ⟨N, sub, fin, net⟩ := exists_net P (2 * R + 1)
  let t := (fun (g : P → Cl) z => (ℓ : Cl) ^ R * g z) '' (range (fun i z => coord z i) ∪ (fun a z => (a (coord z))⁻¹) '' N)
  have bd : t ⊆ Sec 𝕜 univ (fun z : P => height z / ℓ ^ R) := by
    rintro _ ⟨g, m, rfl⟩
    have m : g ∈ generators P := union_subset_union_right _ (image_mono sub) m
    exact ⟨((isFn_natCast ℓ).pow R).mul (isFn_of_mem m), fun z _ => by
      rw [nnnorm_mul, nnnorm_pow, nnnorm_ell, inv_pow, inv_mul_eq_div]; dsimp only; gcongr; exact le_height m z⟩
  refine ⟨t, bd, ?_⟩
  have fg : (Algebra.adjoin 𝕜.int t).FG := Subalgebra.fg_def.2 ⟨t, ((finite_range _).union (fin.image _)).image _, rfl⟩
  have le : Algebra.adjoin 𝕜.int t ≤ Integral 𝕜 (region P R) := Algebra.adjoin_le fun _ m =>
    Sec_mono (subset_univ _) (fun z m => div_le_one_of_le₀ (mem_region_iff_height.1 m) zero_le) (bd m)
  set A := Algebra.adjoin 𝕜.int t
  let X (i : Var P) : A := ⟨_, Algebra.subset_adjoin ⟨_, .inl ⟨i, rfl⟩, rfl⟩⟩
  let W {v} (m : v ∈ N) : A := ⟨fun z => ℓ ^ R * (v (coord z))⁻¹, Algebra.subset_adjoin ⟨_, .inr ⟨v, m, rfl⟩, rfl⟩⟩
  let ev (z : P) : A →ₐ[𝕜.int] Cl := (Pi.evalAlgHom _ _ z).comp A.val
  have p := pow_ne_zero R ell_ne
  have inv {v} (m : v ∈ N) (φ : A →ₐ[𝕜.int] Cl) (x : Var P → Cl) (h : ∀ i, φ (X i) = ℓ ^ R * x i) : φ (W m) * v x = ℓ ^ R := by
    obtain ⟨a, o, e : ∀ x, _ = affine a x⟩ := Leaf.isWall v (sub m)
    obtain ⟨L, l⟩ := exists_affine (𝕜 := 𝕜) X R o.le
    have k : W m * L = ℓ ^ R * ℓ ^ R := Subtype.ext <| funext fun z => show ℓ ^ R * (v (coord z))⁻¹ * ev z L = ℓ ^ R * ℓ ^ R by
      rw [l _ (coord z) fun _ => rfl, ← e]; field_simp [wall_ne_zero (sub m) z]
    have k := congrArg φ k
    simp only [map_mul, map_pow, map_natCast, l φ x h, ← e] at k
    exact mul_left_cancel₀ p (by linear_combination k)
  have key {w} (m : w ∈ walls (P := P)) : ∃ W u : A, ∀ (φ : A →ₐ[𝕜.int] Cl) (x : Var P → Cl), (∀ i, φ (X i) = ℓ ^ R * x i) →
      φ W * w x = ℓ ^ R * (1 - ℓ * φ u) := by
    obtain ⟨v, m, b, o, e⟩ := net w m
    obtain ⟨L, l⟩ := exists_affine (𝕜 := 𝕜) X R o
    exact ⟨W m, W m * L, fun φ x h => by rw [map_mul, l φ x h, e]; linear_combination inv m φ x h⟩
  refine ⟨fg, le, fun {f} h => ?_, fun φ b => ?_⟩
  · induction h using IsFn.induction with
    | const c m =>
      obtain ⟨n, l⟩ := pow_unbounded_of_one_lt ‖c‖₊ one_lt_ell
      refine ⟨1, one_mem _, by simp, n, ?_⟩; rw [mul_one]
      exact A.algebraMap_mem ⟨ℓ ^ n * c, mul_mem (pow_mem (natCast_mem ..) _) m, by simpa using inv_mul_le_one_of_le₀ l.le zero_le⟩
    | coord i => exact ⟨1, one_mem _, by simp, R, by rw [mul_one]; exact (X i).2⟩
    | wall w m =>
      obtain ⟨W, u, e⟩ := key m
      refine ⟨_, (1 - ℓ * u).2, fun z m => nnnorm_one_sub ((le u.2).2 z m), R, ?_⟩
      convert W.2; ext z
      exact (mul_inv_eq_iff_eq_mul₀ (wall_ne_zero m z)).2 (e (ev z) (coord z) fun _ => rfl).symm
    | add f g _ _ a b =>
      obtain ⟨⟨u, a, c, m, e⟩, v, b, d, n, k⟩ := And.intro a b
      refine ⟨u * v, mul_mem a b, fun z m => by simp [c z m, d z m], m + n, ?_⟩
      convert add_mem (mul_mem e (mul_mem b (pow_mem (natCast_mem A ℓ) n))) (mul_mem k (mul_mem a (pow_mem (natCast_mem A ℓ) m))) using 1
      change _ * (f + g) = _; ring
    | mul f g _ _ a b =>
      obtain ⟨⟨u, a, c, m, e⟩, v, b, d, n, k⟩ := And.intro a b
      refine ⟨u * v, mul_mem a b, fun z m => by simp [c z m, d z m], m + n, ?_⟩
      convert mul_mem e k using 1
      change _ * (f * g) = _; ring
  obtain ⟨x, h⟩ : ∃ x : Var P → Cl, ∀ i, φ (X i) = ℓ ^ R * x i := ⟨_, fun i => (mul_inv_cancel_left₀ p _).symm⟩
  have big {w} (m : w ∈ walls (P := P)) : ‖(ℓ : Cl) ^ R‖₊ ≤ ‖w x‖₊ := by
    obtain ⟨W, u, e⟩ := key m
    have e := congrArg nnnorm (e φ x h)
    rw [nnnorm_mul, nnnorm_mul, nnnorm_one_sub (b u), mul_one] at e
    exact e ▸ mul_le_of_le_one_left' (b W)
  obtain ⟨z, rfl⟩ := (exists_coord x).2 fun w m => nnnorm_pos.1 ((nnnorm_pos.2 p).trans_le (big m))
  refine ⟨z, ⟨fun i => ?_, fun w m => by simpa using inv_anti₀ (nnnorm_pos.2 p) (big m)⟩, AlgHom.congr_fun (φ₂ := ev z) (AlgHom.adjoin_ext ?_)⟩
  · simpa [h, inv_mul_le_one₀ (pow_pos ell_pos R)] using b (X i)
  rintro _ ⟨_, ⟨i, rfl⟩ | ⟨v, m, rfl⟩, rfl⟩
  exacts [h i, (eq_mul_inv_iff_mul_eq₀ (wall_ne_zero (sub m) z)).2 (inv m φ _ h)]

namespace IsModel

theorem exists_mul_mem (h : IsModel Y A) (k : IsFn 𝕜 f) : ∃ u ∈ A, (∀ z ∈ Y, u z ≠ 0) ∧ u * f ∈ A :=
  let ⟨_, m, e, n, k⟩ := h.denom k
  ⟨_, mul_mem (pow_mem (natCast_mem A ℓ) n) m, fun z m => mul_ne_zero (pow_ne_zero n ell_ne) (nnnorm_ne_zero_iff.1 (e z m ▸ one_ne_zero)), k⟩

theorem extend (h : IsModel Y A) (l : A ≤ B) (fg : B.FG) (k : ∀ f ∈ B, IsFn 𝕜 f) : IsModel {z ∈ Y | ∀ f ∈ B, ‖f z‖₊ ≤ 1} B := by
  refine ⟨fg, fun f m => ⟨k f m, fun z b => b.2 f m⟩, fun k => (h.denom k).imp fun _ h => ⟨l h.1, fun z m => h.2.1 z m.1, h.2.2.imp fun _ h => l h⟩,
    fun φ b => ?_⟩
  obtain ⟨z, m, e⟩ := h.point (φ.comp (Subalgebra.inclusion l)) fun _ => b _
  have e (f : B) : φ f = f.1 z := by
    obtain ⟨u, a, n, c⟩ := h.exists_mul_mem (k _ f.2)
    exact mul_left_cancel₀ (n z m) (((map_mul φ ⟨u, l a⟩ f).trans (congrArg (· * _) (e ⟨u, a⟩))).symm.trans (e ⟨_, c⟩))
  exact ⟨z, ⟨m, fun f m => by simpa only [e] using b ⟨f, m⟩⟩, e⟩

theorem zeros (h : IsModel Y A) (I : Ideal A) (f : A) (H : ∀ z ∈ Y, (∀ a ∈ I, a.1 z = 0) → f.1 z = 0) :
    ∃ (u : A) (n : ℕ), (1 - ℓ * u) * (ℓ * f) ^ n ∈ I := by
  have := A.fg_iff_finiteType.1 h.fg
  obtain ⟨u, m, k⟩ := nullstellensatz 𝕜 I _ (Ideal.mem_span_singleton_self _) (h := f) fun φ b _ k => by
    obtain ⟨z, m, e⟩ := h.point φ b
    simp only [e] at k ⊢; exact H z m k
  obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton.1 m
  exact ⟨u, k⟩

end IsModel

namespace Domain

theorem exists_isModel (d : Domain 𝕜 Y) : ∃ A : Subalgebra 𝕜.int (P → Cl), IsModel Y A := by
  obtain ⟨R, s, k, rfl⟩ := d
  obtain ⟨t, -, h⟩ := exists_isModel_region P 𝕜 R
  generalize Algebra.adjoin 𝕜.int t = A at h
  choose u a e _ using fun g : s => h.denom (k g g.2)
  let B := A ⊔ Algebra.adjoin _ (range fun g => u g * g.1)
  have l : B ≤ Integral 𝕜 {z ∈ region P R | ∀ g ∈ s, ‖g z‖₊ ≤ 1} := sup_le (h.le.trans (Integral_anti (sep_subset ..))) <|
    Algebra.adjoin_le <| range_subset_iff.2 fun g => ⟨(h.le (a g)).1.mul (k g g.2), fun z m => by simpa [e g z m.1] using m.2 g g.2⟩
  refine ⟨B, ?_⟩
  convert h.extend (B := B) le_sup_left (h.fg.sup (Subalgebra.fg_def.2 ⟨_, finite_range _, rfl⟩)) fun f m => (l m).1 using 1
  exact Set.ext fun z => and_congr_right fun m => ⟨fun b f n => (l n).2 z ⟨m, b⟩, fun b g n => by
    simpa [e _ z m] using b _ (Algebra.mem_sup_right (Algebra.subset_adjoin ⟨⟨g, n⟩, rfl⟩))⟩

theorem exists_le (d : Domain 𝕜 Y) (h : NefOn 𝕜 Y ρ) : ∃ C, ∀ z ∈ Y, ρ z ≤ C := by
  obtain ⟨⟨R, _, -, rfl⟩, s, k, e⟩ := And.intro d h
  choose! n b using fun g m => (k g m).exists_bound
  exact ⟨s.sup fun g => ℓ ^ (n g * (R + 1)), fun z m => e m ▸ Finset.sup_mono_fun fun g k => b g k R z m.1⟩

theorem exists_pos (d : Domain 𝕜 Y) (h : NefOn 𝕜 Y ρ) (p : ∀ z ∈ Y, 0 < ρ z) : ∃ c > 0, ∀ z ∈ Y, c ≤ ρ z := by
  obtain ⟨⟨A, M⟩, s, k, e⟩ := And.intro d.exists_isModel h
  let I : Ideal A :=
    { carrier := {a | a.1 ∈ Sec 𝕜 Y ρ}, zero_mem' := (Sec 𝕜 Y ρ).zero_mem, add_mem' := (Sec 𝕜 Y ρ).add_mem
      smul_mem' a _ h := Integral.mul_mem_Sec (M.le a.2) h }
  obtain ⟨u, n, h⟩ := M.zeros I 1 fun z m h => by
    obtain ⟨g, n, p⟩ := Finset.lt_sup_iff.1 (e m ▸ p z m)
    obtain ⟨u, a, b, c⟩ := M.exists_mul_mem (k g n)
    exact (mul_ne_zero (b z m) (nnnorm_pos.1 p) (h ⟨_, c⟩
      (Integral.mul_mem_Sec (M.le a) ⟨k g n, fun z m => e m ▸ Finset.le_sup (f := (‖· z‖₊)) n⟩))).elim
  refine ⟨(ℓ : ℝ≥0)⁻¹ ^ n, pow_pos (inv_pos.2 ell_pos) n, fun z m => ?_⟩
  simpa [nnnorm_one_sub ((M.le u.2).2 z m)] using h.2 z m

end Domain
end SteinbergRankThree.Half

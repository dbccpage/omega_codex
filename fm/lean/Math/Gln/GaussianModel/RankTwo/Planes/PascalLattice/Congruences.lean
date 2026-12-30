import Gln.GaussianModel.RankTwo.Planes.PascalLattice.ResidueClasses
import Gln.GaussianModel.RankTwo.Planes.PascalLattice.SublatticePolynomials
import Gln.GaussianModel.RankTwo.Planes.PascalLattice.PowerSeries
import Mathlib.NumberTheory.NumberField.ClassNumber

noncomputable section
namespace RankTwoForms.Planes.Pascal
open PowerSeries Finset NumberField IsDedekindDomain
open GaussianFoundations.Motives (Qbar)
open NumberField.HeightOneSpectrum (adicAbv)
variable {α α' ρ : Qbar} {S W r : ℝ} {φ : Qbar⟦X⟧ˣ} {f : Pt → Qbar}

theorem Agrees.mem_graded (h : Agrees φ α (S / W)) (s : 0 < S) (w : 0 < W) (i : ℕ) : coeffF φ i ∈ graded α S W (i / S) := by
  have : basisF φ (i, 0) ∈ graded α S W (weight S W (i, 0)) :=
    (Submodule.sub_mem_iff_left _ (Submodule.smul_mem _ _ (graded.monom α S W (i, 0)))).1
      (Submodule.span_mono (Set.image_mono fun _ k => k.out.le) (h.leads s w (i, 0)))
  unfold basisF at this; simpa [weight] using this

theorem appell_coeffF (φ) : Appell (coeffF φ) where
  zero := by ext t; simp [coeffF]
  succ i a b := by
    have : (onePlus 1).1 = X + 1 := by simpa [onePlus, add_comm] using binomialSeries_nat (R := Qbar) (A := Qbar) 1
    simp [coeffF, add_comm (intEmb a), onePlus_add, this, add_mul, mul_assoc]

namespace Shear

theorem over_ring {R R' : Subring Qbar} (le : R ≤ R') (p : 0 < r) (w : 0 < W) (M : ℕ) (B : ∀ a i, Ring.choose (intEmb a) i ∈ R)
    (H : ∀ j ≤ ⌊r⌋₊, Ring.choose α j ∈ R ∧ Ring.choose α' j ∈ R ∧ (Ring.choose α j - Ring.choose α' j) / ρ ∈ R')
    (h : f ∈ polys α (r * W) W) (v : ∀ t, f t ∈ R) :
    ∃ g ∈ polys α' (r * (W + M)) (W + M), ∀ t, g t ∈ R ∧ (f t - g t) / ρ ^ M ∈ R' := by
  have mem {R g} : g ∈ seriesIn R 1 ↔ ∀ k, coeff k g ∈ R := by simp [mem_seriesIn]
  have up {g} (h : g ∈ seriesIn R 1) : g ∈ seriesIn R' 1 := mem.2 fun k => le (mem.1 h k)
  have A := zpow_mem_seriesIn (R := R) (β := 1) (constantCoeff_cut α r) (cut_mem_seriesIn fun j h => by simpa using (H j h).1)
  have A' := zpow_mem_seriesIn (R := R) (β := 1) (constantCoeff_cut α' r) (cut_mem_seriesIn fun j h => by simpa using (H j h).2.1)
  have P {φ : Qbar⟦X⟧ˣ} (h : (φ ^ (-1 : ℤ)).1 ∈ seriesIn R 1) (t : Pt) : (onePlus (intEmb (t 0))).1 * upow φ⁻¹ (intEmb (t 1)) ∈ seriesIn R 1 :=
    mul_mem (onePlus_mem_seriesIn R.one_mem (B _)) (upow_mem_seriesIn_of_choose_mem (by rwa [← zpow_neg_one]) (B _))
  obtain ⟨c, C, rfl⟩ := (appell_coeffF (cut α r)⁻¹).exists_sum (by positivity) w
    (Agrees.mem_graded (by simpa [w.ne'] using agrees_cut α r) (by positivity) w) R (fun i _ _ => mem.1 (P (A _) _) i) h fun _ _ => v _
  obtain ⟨u, hu⟩ : ∃ u, u = cut α' r ^ (1 : ℤ) * cut α r ^ (-1 : ℤ) := ⟨_, rfl⟩
  have one : constantCoeff u.1 = 1 := by
    simpa using congrArg (fun u : Qbar⟦X⟧ˣ => constantCoeff u.1) (show u * cut α r = cut α' r by simp [hu])
  have U : u.1 - 1 ∈ seriesIn R 1 := sub_mem (hu ▸ mul_mem (A' _) (A _)) (one_mem _)
  have U' : ρ⁻¹ • (u.1 - 1) ∈ seriesIn R' 1 := by
    rw [show u.1 - 1 = ((cut α r).1 - (cut α' r).1) * -(cut α r ^ (-1 : ℤ)).1 by simp [hu, sub_mul], ← smul_mul_assoc]
    refine mul_mem (mem.2 fun j => ?_) (neg_mem (up (A _)))
    by_cases h : j ≤ ⌊r⌋₊
    · simpa [coeff_cut, h, div_eq_inv_mul] using (H j h).2.2
    · simp [coeff_cut, h]
  let Φ (t : Pt) := (onePlus (intEmb (t 0))).1 * upow (cut α' r)⁻¹ (intEmb (t 1))
  replace P (t) : Φ t ∈ seriesIn R 1 := P (A' _) t
  let T (m : ℕ × ℕ) (l : ℕ) (t : Pt) : Qbar := Ring.choose (intEmb (t 1)) l * coeff m.1 (Φ t * (u.1 - 1) ^ l) * Ring.choose (intEmb (t 1)) m.2
  refine ⟨∑ m ∈ triangle (r * W) W, c m • ∑ l ∈ range M, T m l, sum_mem fun m k => Submodule.smul_mem _ _ (sum_mem fun l L => ?_), fun t => ?_⟩
  · have : (fun t => coeff m.1 (Φ t * (u.1 - 1) ^ l)) ∈ graded α' r 1 (m.1 / r) := by
      convert sum_mem (t := antidiagonal m.1) fun a h => Submodule.smul_mem _ (coeff a.2 ((u.1 - 1) ^ l))
        (graded.mono (d' := m.1 / r) (Agrees.mem_graded ((div_one r).symm ▸ agrees_cut α' r : Agrees (cut α' r)⁻¹ α' (r / 1)) p one_pos a.1)
          (by gcongr; exact (Nat.le_add_right ..).trans (mem_antidiagonal.1 h).le)) using 2 with t
      rw [coeff_mul, Finset.sum_apply]; exact sum_congr rfl fun _ _ => mul_comm ..
    have E := polys_mul_eq (α := α') (d := W + M) p one_pos (by positivity)
    rw [mul_one, mul_comm] at E
    refine E.ge (graded.mono (graded.mul (graded.mul (graded.choose_snd one_pos l) this) (graded.choose_snd one_pos m.2)) ?_)
    have a := (mem_triangle_mul (m := m) p one_pos w).1 (by rwa [mul_one, mul_comm])
    linarith [(Nat.cast_lt (α := ℝ)).2 (mem_range.1 L)]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← sum_sub_distrib, ← mul_sub, sum_div, mul_div_assoc]
  refine ⟨sum_mem fun m k => mul_mem (C m k) (sum_mem fun l _ => mul_mem (mul_mem (B ..)
    (mem.1 (mul_mem (P t) (pow_mem U l)) _)) (B ..)), sum_mem fun m k => mul_mem (le (C m k)) ?_⟩
  have E : (cut α r)⁻¹ = (cut α' r)⁻¹ * u := by simp [hu]
  rw [Appell.basis, coeffF, E, mul_upow (constantCoeff_inv_eq_one (constantCoeff_cut ..)) one, ← mul_assoc,
    coeff_mul_upow_eq_sum_choose (M := M + (m.1 + 1)) one _ _ (by omega), sum_mul,
    sum_range_add, add_sub_cancel_left, sum_div]
  refine sum_mem fun l _ => ?_
  rw [mul_div_right_comm, mul_div_assoc]
  refine mul_mem (mul_mem (le (B ..)) ?_) (le (B ..))
  have := mem.1 (mul_mem (up (P t)) (mul_mem (pow_mem U' M) (up (pow_mem U l)))) m.1
  rwa [smul_pow, smul_mul_assoc, mul_smul_comm, map_smul, inv_pow, smul_eq_mul, inv_mul_eq_div, ← pow_add] at this

theorem over_monom {R : Subring Qbar} (p : 0 < r) (w : 0 < W) {M : ℕ} (a : α ∈ R) (b : α' ∈ R) (d : ρ⁻¹ * (α' - α) ^ M ∈ R)
    {c : ℕ × ℕ → Qbar} (C : ∀ m, c m ∈ R) :
    ∃ g ∈ polys α' (r * (W + M)) (W + M), g ∈ polyRing R ∧ ρ⁻¹ • (∑ m ∈ triangle (r * W) W, c m • monom α m - g) ∈ polyRing R := by
  let T (m : ℕ × ℕ) (l : ℕ) := (c m * m.1.choose l) • monom α' (m.1 - l, m.2 + l)
  have smul {x f} (h : x ∈ R) (k : f ∈ polyRing R) : x • f ∈ polyRing R := Subring.mul_mem _ (polyRing.const h) k
  have I (m l) : T m l ∈ polyRing R := smul (mul_mem (C m) (natCast_mem ..))
    (Subring.mul_mem _ (pow_mem (sub_mem (polyRing.var 0) (smul b (polyRing.var 1))) _) (pow_mem (polyRing.var 1) _))
  have E (m) : c m • monom α m = ∑ l ∈ range (m.1 + 1), (α' - α) ^ l • T m l := by
    ext t
    rw [Pi.smul_apply, monom, show intEmb (t 0) - α * intEmb (t 1) = (α' - α) * intEmb (t 1) + (intEmb (t 0) - α' * intEmb (t 1)) by ring,
      add_pow, sum_mul, smul_sum, Finset.sum_apply]
    exact sum_congr rfl fun l _ => by simp only [T, Pi.smul_apply, smul_eq_mul, monom, mul_pow]; ring
  refine ⟨∑ m ∈ triangle (r * W) W, ∑ l ∈ range (m.1 + 1) with l < M, (α' - α) ^ l • T m l,
    sum_mem fun m k => sum_mem fun l L => Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (monom_mem ?_)),
    sum_mem fun m _ => sum_mem fun l _ => smul (pow_mem (sub_mem b a) l) (I m l), ?_⟩
  · have H {m d} (h : 0 < d) := mem_triangle_mul (m := m) p one_pos h
    simp only [mul_one, mul_comm _ r, div_one] at H
    rw [H (by positivity)] at k ⊢
    dsimp only; grw [← k, Nat.cast_add, add_assoc, Nat.sub_le, (mem_filter.1 L).2.le]
  rw [← sum_sub_distrib, smul_sum]
  refine sum_mem fun m _ => ?_
  rw [E, ← sum_filter_add_sum_filter_not (range _) (· < M), add_sub_cancel_left, smul_sum]
  refine sum_mem fun l L => ?_
  rw [smul_smul, ← pow_mul_pow_sub _ (not_lt.1 (mem_filter.1 L).2), ← mul_assoc]
  exact smul (mul_mem d (pow_mem (sub_mem b a) _)) (I m l)

variable {K : Subfield Qbar}

instance : Algebra.IsIntegral ℤ (subfieldIntegers₃ K) := ⟨fun x => (isIntegral_algHom_iff (subfieldIntegers₃ K).subtype.toIntAlgHom Subtype.val_injective).1 x.2.2⟩

theorem exists_isInt {M} (l : fldRange ≤ K) (p : f ∈ polys α S W) (h : f ∈ polyRing (K.toSubring ⊓ fractions (subfieldIntegers₃ K).subtype M)) :
    ∃ u ∈ M, IsInt K α S W (u.1 • f) := by
  suffices ∃ u ∈ M, u.1 • f ∈ polyRing (subfieldIntegers₃ K) from this.imp fun u h => ⟨h.1, Submodule.smul_mem _ _ p,
    fun t => polyRing.le (A := (subfieldIntegers₃ K).comap (Pi.evalRingHom _ t)) (fun _ h => h) (fun _ => intEmb_mem l _) h.2,
    polyRing.le (fun _ h => mixed.const (mem_subfieldIntegers.1 h).2) mixed.var h.2⟩
  clear p
  induction h using Subring.closure_induction with
  | mem _ h =>
    obtain ⟨x, ⟨k, u, a, b⟩, rfl⟩ | ⟨j, rfl⟩ := h
    exacts [⟨u, a, polyRing.const ⟨K.mul_mem u.2.1 k, b⟩⟩, ⟨1, one_mem _, by simpa using polyRing.var j⟩]
  | zero | one => exact ⟨1, one_mem _, by simp⟩
  | neg _ _ h => simpa using h
  | add _ _ _ _ h k =>
    obtain ⟨⟨u, a, b⟩, v, c, d⟩ := And.intro h k
    exact ⟨u * v, mul_mem a c, by convert add_mem (mul_mem (polyRing.const v.2) b) (mul_mem (polyRing.const u.2) d) using 1; ext; simp; ring⟩
  | mul _ _ _ _ h k =>
    obtain ⟨⟨u, a, b⟩, v, c, d⟩ := And.intro h k
    exact ⟨u * v, mul_mem a c, by convert mul_mem b d using 1; ext; simp; ring⟩

def Agree (R : Subring Qbar) (ρ : Qbar) (r : ℝ) (α α' : Qbar) : Prop :=
  ∀ j ≤ ⌊r⌋₊, Ring.choose α j ∈ R ∧ Ring.choose α' j ∈ R ∧ (Ring.choose α j - Ring.choose α' j) / ρ ∈ R

theorem Agree.nat {R} (h : Agree R ρ r α α') (n : ℕ) : Agree R ρ r (n * α) (n * α') := by
  induction n with intro j l
  | zero => cases j <;> simp
  | succ n ih =>
    simp only [Nat.cast_succ, add_one_mul, fun x y : Qbar => Ring.add_choose_eq j (Commute.all x y), ← sum_sub_distrib, sum_div]
    refine ⟨?_, ?_, ?_⟩ <;> refine sum_mem fun x m => ?_ <;> rw [HasAntidiagonal.mem_antidiagonal] at m <;>
      obtain ⟨⟨a, b, c⟩, d, e, f⟩ := And.intro (ih x.1 (by omega)) (h x.2 (by omega))
    exacts [mul_mem a d, mul_mem b e, by convert add_mem (mul_mem c d) (mul_mem b f) using 1; ring]

theorem of_local {M : ℕ} (l : fldRange ≤ K) (o : 1 ≤ r) (w : 0 < W) (a : α ∈ K) (b : α' ∈ K) (z : ρ ^ M ≠ 0) (i : ρ ^ M ∈ subfieldIntegers₃ K)
    (H : ∀ (𝔪 : Ideal (subfieldIntegers₃ K)) [𝔪.IsPrime], ⟨_, i⟩ ∈ 𝔪 → Agree (fractions (subfieldIntegers₃ K).subtype 𝔪.primeCompl) ρ r α α') (h : IsInt K α (r * W) W f) :
    ∃ g, IsInt K α' (r * (W + M)) (W + M) g ∧ ∀ t, IsIntegral ℤ ((f t - g t) / ρ ^ M) := by
  suffices H : _ by
    simpa using one_of_local (fun u : subfieldIntegers₃ K => ∃ g, IsInt K α' (r * (W + M)) (W + M) g ∧ ∀ t, IsIntegral ℤ ((u * f t - g t) / ρ ^ M))
      ⟨0, .zero, by simp [isIntegral_zero]⟩ (fun _ _ ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, a.add c, fun t => by convert (b t).add (d t) using 1; simp; ring⟩)
      (fun u _ ⟨_, a, b⟩ => ⟨_, a.smul u.2, fun t => by convert (mem_subfieldIntegers.1 u.2).2.mul (b t) using 1; simp; ring⟩) H
  intro 𝔪 m
  by_cases n : ⟨_, i⟩ ∈ 𝔪
  swap; · exact ⟨_, n, 0, .zero, fun t => by simpa [mul_div_cancel_left₀ _ z] using (mem_subfieldIntegers.1 (h.2 t)).2⟩
  have p : 0 < r := by positivity
  have D {g} (k : g ∈ polys α' (r * (W + M)) (W + M)) : (ρ ^ M)⁻¹ • (f - g) ∈ polys 0 (r * (W + M) + (W + M)) (r * (W + M) + (W + M)) :=
    have L : W ≤ W + M := by simp
    Submodule.smul_mem _ _ (sub_mem (polys_le_zero (by positivity) (by positivity) (polys_mono (by positivity) w (by gcongr) L h.1))
      (polys_le_zero (by positivity) (by positivity) k))
  suffices ∃ g S, (∃ u ∈ 𝔪.primeCompl, IsInt K α' (r * (W + M)) (W + M) (u.1 • g)) ∧ ∃ v ∈ 𝔪.primeCompl, IsInt K 0 S S (v.1 • (ρ ^ M)⁻¹ • (f - g)) by
    obtain ⟨g, _, ⟨u, a, b⟩, v, c, d⟩ := this
    exact ⟨u * v, 𝔪.primeCompl.mul_mem a c, _, b.smul v.2, fun t => by convert (mem_subfieldIntegers.1 (mul_mem u.2 (d.2 t))).2 using 1; simp; ring⟩
  let R := fractions (subfieldIntegers₃ K).subtype 𝔪.primeCompl
  let j := intEmb.codRestrict _ (intEmb_mem l)
  obtain ⟨I, x, L⟩ := (𝔪.comap j).exists_le_maximal (Ideal.comap_ne_top _ m.ne_top)
  obtain ⟨𝔭, O⟩ : ∃ 𝔭 : HeightOneSpectrum FldInt, ∀ d ∉ 𝔭.asIdeal, j d ∈ 𝔪.primeCompl :=
    ⟨⟨I, x.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField x (RingOfIntegers.not_isField _)⟩, fun _ n k => n (L k)⟩
  have le : integersAtPrime₂ 𝔭 ≤ R := fun _ ⟨d, n, k⟩ => ⟨j d, O d n, k⟩
  obtain ⟨q, rfl⟩ | s := em (𝔭 ∈ Set.range SplitPrime.ideal)
  · obtain ⟨g, k, v⟩ := over_ring (R := K.toSubring ⊓ R) (α' := α') (ρ := ρ) inf_le_right p w M
      (fun a i => ⟨choose_mem_field (intEmb_mem l a).1 i, le (choose_mem_integersAtPrime₂ q a i)⟩)
      (fun j J => let ⟨x, y, z⟩ := H 𝔪 n j J; ⟨⟨choose_mem_field a j, x⟩, ⟨choose_mem_field b j, y⟩, z⟩)
      h.1 fun t => ⟨(h.2 t).1, mem_fractions (h.2 t).2⟩
    have E {α S W f} := exists_isInt_map (α := α) (S := S) (W := W) (f := f) (φ := (subfieldIntegers₃ K).subtype) q (·.2.1) (fun d n => ⟨j d, O d n, rfl⟩) l
    exact ⟨g, _, E (by positivity) (by positivity) k fun _ _ => (v _).1, E (by positivity) (by positivity) (D k) fun _ _ =>
      ⟨K.mul_mem (K.inv_mem i.1) (K.sub_mem (h.2 _).1 (v _).1.1), by simpa [div_eq_inv_mul] using (v _).2⟩⟩
  obtain ⟨A, B, d⟩ : α ∈ R ∧ α' ∈ R ∧ (α - α') / ρ ∈ R := by simpa using H 𝔪 n 1 (Nat.le_floor (mod_cast o))
  obtain ⟨c, C, E⟩ := exists_sum_monom (R := R) l ⟨a, A⟩ h.1 (fun t => (h.2 t).1) (polyRing.mono le (mem_mixed.1 h.3 𝔭 s))
  obtain ⟨g, k, u, v⟩ := over_monom (R := K.toSubring ⊓ R) (α := α) (α' := α') (ρ := ρ ^ M) (M := M) p w ⟨a, A⟩ ⟨b, B⟩
    ⟨K.mul_mem (K.inv_mem i.1) (pow_mem (sub_mem b a) M), show _ ∈ R by rw [inv_mul_eq_div, ← div_pow, ← neg_sub, neg_div]; exact pow_mem (neg_mem d) M⟩ C
  exact ⟨g, _, exists_isInt l k u, exists_isInt l (D k) (E ▸ v)⟩

theorem exists_power (q : SplitPrime) {I : Ideal FldInt} (z : I ≠ ⊥) : ∃ a : ℕ, ∃ d ∉ q.ideal.asIdeal, d * q.1 ^ a ∈ I ∧ ∀ x ∈ I, (q.1 : FldInt) ^ a ∣ d * x := by
  have := q.ideal.isMaximal
  have m : (q.1 : FldInt) ∈ q.ideal.asIdeal := by simp [q.mem_ideal]
  obtain ⟨a, J, n, rfl⟩ := WfDvdMonoid.max_power_factor z q.ideal.irreducible
  obtain ⟨Q, e⟩ := Ideal.dvd_span_singleton.2 m
  obtain ⟨y, a₁, a₂⟩ := SetLike.not_le_iff_exists.1 (mt Ideal.dvd_iff_le.2 n)
  obtain ⟨w, b₁, b₂⟩ := SetLike.not_le_iff_exists.1 fun l : Q ≤ q.ideal.asIdeal => by
    have := Ideal.mul_mono le_rfl l (e.le (Ideal.mem_span_singleton_self _))
    rw [← sq, q.mem_ideal_pow, map_natCast, ZMod.natCast_eq_zero_iff] at this
    exact Nat.not_dvd_of_pos_of_lt q.2.pos (lt_self_pow₀ q.2.one_lt one_lt_two) this
  refine ⟨a, w ^ a * y, q.ideal.asIdeal.primeCompl.mul_mem (Submonoid.pow_mem _ b₂ a) a₂,
    Ideal.mul_mem_mul_rev (Ideal.pow_mem_pow m a) (J.mul_mem_left _ a₁), fun x k => ?_⟩
  rw [← Ideal.mem_span_singleton, ← Ideal.span_singleton_pow, e, mul_pow]
  exact Ideal.mul_mem_mul_rev (Ideal.le_of_dvd (dvd_mul_right ..) k) (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow b₁ a))

theorem exists_chart (q : SplitPrime) (X : Board) (l : X.ideal 1 ≤ X.ideal 0) : ∃ x ≠ (0 : FldInt), ∃ n ≠ (0 : ℕ), ∃ d ∉ q.ideal.asIdeal,
    d * x ∈ X.ideal 0 ∧ d * (x * n) ∈ X.ideal 1 ∧ (∀ t ∈ X.ideal 0, x ∣ d * t) ∧ ∀ t ∈ X.ideal 1, x * n ∣ d * t := by
  have z j : X.ideal j ≠ ⊥ := X.aux.elim fun k h => (Submodule.ne_bot_iff _).2 ⟨_, h j, by simp⟩
  obtain ⟨⟨a, d, a₁, a₂, a₃⟩, b, e, b₁, b₂, b₃⟩ := And.intro (exists_power q (z 0)) (exists_power q (z 1))
  refine ⟨q.1 ^ min a b, by simp [q.2.ne_zero], q.1 ^ (b - min a b), by simp [q.2.ne_zero], d * e, q.ideal.asIdeal.primeCompl.mul_mem a₁ b₁, ?_⟩
  simp only [Nat.cast_pow, pow_mul_pow_sub _ (min_le_right a b), mul_assoc]
  refine ⟨?_, Ideal.mul_mem_left _ _ b₂, fun t m => mul_left_comm e d t ▸ ((pow_dvd_pow _ (min_le_left ..)).trans (a₃ t m)).mul_left e, fun t m => (b₃ t m).mul_left d⟩
  obtain h | h := min_choice a b <;> rw [h]
  exacts [mul_left_comm e d _ ▸ Ideal.mul_mem_left _ _ a₂, Ideal.mul_mem_left _ _ (l b₂)]

theorem on_lattice (X : Board) {M : ℕ} (o : 1 ≤ r) (w : 0 < W) (a : α ∈ K) (b : α' ∈ K) (z : ρ ^ M ≠ 0) (i : ρ ^ M ∈ subfieldIntegers₃ K) (h : IsIntOn X.pts K α (r * W) W f)
    (H : ∀ (𝔪 : Ideal (subfieldIntegers₃ K)) [𝔪.IsPrime], ⟨_, i⟩ ∈ 𝔪 → Agree (fractions (subfieldIntegers₃ K).subtype 𝔪.primeCompl) ρ r α α')
    (aux : ∀ (𝔪 : Ideal (subfieldIntegers₃ K)) [𝔪.IsPrime], ⟨_, i⟩ ∈ 𝔪 → ⟨_, intEmb_mem h.1 auxMu⟩ ∈ 𝔪 → X.ideal 1 ≤ X.ideal 0) :
    ∃ g, IsIntOn X.pts K α' (r * (W + M)) (W + M) g ∧ ∀ t ∈ X.pts, IsIntegral ℤ ((f t - g t) / ρ ^ M) := by
  suffices H : _ by
    simpa using one_of_local (fun u : subfieldIntegers₃ K => ∃ g, IsIntOn X.pts K α' (r * (W + M)) (W + M) g ∧ ∀ t ∈ X.pts, IsIntegral ℤ ((u * f t - g t) / ρ ^ M))
      ⟨0, IsInt.zero.on h.1, by simp [isIntegral_zero]⟩ (fun _ _ ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, a.add c, fun t m => by convert (b t m).add (d t m) using 1; simp; ring⟩)
      (fun u _ ⟨_, a, b⟩ => ⟨_, a.smul u.2, fun t m => by convert (mem_subfieldIntegers.1 u.2).2.mul (b t m) using 1; simp; ring⟩) H
  intro 𝔪 m
  by_cases n : ⟨_, i⟩ ∈ 𝔪
  swap; · exact ⟨_, n, 0, IsInt.zero.on h.1, fun t m => by simpa [mul_div_cancel_left₀ _ z] using h.3 t m⟩
  let j := intEmb.codRestrict _ (intEmb_mem h.1)
  by_cases μ : j auxMu ∈ 𝔪
  swap
  · obtain ⟨k, I⟩ := h.2
    obtain ⟨g, I, e⟩ := of_local h.1 o w a b z i H I
    exact ⟨_, 𝔪.primeCompl.pow_mem μ k, g, I.on h.1, fun t _ => e t⟩
  obtain ⟨c, -, L⟩ := (Ideal.comap_isPrime j 𝔪).prod_le.1 (datum.span_mu.ge.trans ((Ideal.span_singleton_le_iff_mem _).2 μ))
  obtain ⟨q, e⟩ := SplitPrime.exists_ideal_eq (datum.aux_prime c) (datum.aux_unramified c)
  obtain ⟨x, x₀, ν, ν₀, d, D, m₀, m₁, d₀, d₁⟩ := exists_chart q X (aux 𝔪 n μ)
  rw [e, (datum.aux c).isMaximal.eq_of_le (Ideal.comap_ne_top _ m.ne_top) L] at D
  obtain ⟨l, f₁, ⟨-, ⟨k, I⟩, int⟩, E⟩ := h.exists_isIntOn_smul_eq_pow_mul (by positivity) w (d ^ 2)
  let A : Matrix (Fin 2) (Fin 2) FldInt := !![d * x, 0; 0, d * (x * ν)]
  have J := I.mulVec A (polys_basis (α := ν * α) (by positivity) w (.inr rfl) (.inr (by simp [A]; ring)) I.1)
  obtain ⟨g, I, e⟩ := of_local h.1 o w (mul_mem (natCast_mem _ ν) a) (mul_mem (natCast_mem _ ν) b) z i (fun 𝔪 _ m => (H 𝔪 m).nat ν)
    (IsIntOn.top (f := fun t => f₁ (A.mulVec t)) ⟨h.1, ⟨k, J⟩, fun t _ => int _ (by simp [A, Board.mem_pts, Ideal.mul_mem_right _ _ m₀, Ideal.mul_mem_right _ _ m₁])⟩)
  obtain ⟨k, K⟩ := X.aux
  obtain ⟨y, Y⟩ := d₁ _ (K 1)
  have chart t (m : t ∈ X.pts) : ∃ v, !![ν * y, 0; 0, y].mulVec t = auxMu ^ k • v ∧ A.mulVec v = d ^ 2 • t := by
    obtain ⟨⟨u, U⟩, v, V⟩ := And.intro (d₀ _ (m 0 trivial)) (d₁ _ (m 1 trivial))
    refine ⟨![u, v], ?_, ?_⟩ <;> simp [A, funext_iff, -Matrix.cons_mulVec]
    · exact ⟨mul_left_cancel₀ x₀ (by linear_combination auxMu ^ k * U - t 0 * Y),
        mul_left_cancel₀ (mul_ne_zero x₀ (Nat.cast_ne_zero.2 ν₀)) (by linear_combination auxMu ^ k * V - t 1 * Y)⟩
    · exact ⟨by linear_combination -d * U, by linear_combination -d * V⟩
  obtain ⟨g', I, G⟩ := (I.on (Λ := ⊤) h.1).transport (Λ' := X.pts) (α' := α') (C := !![ν * y, 0; 0, y]) (by positivity) (by positivity)
    (fun _ => polys_basis (by positivity) (by positivity) (.inr rfl) (.inr (by simp; ring))) fun t m => (chart t m).imp fun _ h => ⟨trivial, h.1⟩
  refine ⟨_, 𝔪.primeCompl.pow_mem (𝔪.primeCompl.pow_mem D 2) l, g', I, fun t m => ?_⟩
  obtain ⟨v, a, b⟩ := chart t m
  specialize e v; rwa [b, E, ← G t v a, map_pow] at e

variable {F : Type} [Field F] (e : F →+* Qbar) {π : 𝓞 F}

theorem integral (u : 𝓞 F) : IsIntegral ℤ (e u) := u.2.map e.toIntAlgHom

def near (π : 𝓞 F) : Subring Qbar := fractions (e.comp (algebraMap _ F)) ⟨⟨{u | IsCoprime u π}, IsCoprime.mul_left⟩, isCoprime_one_left⟩

theorem near_of_pow {x} {n : ℕ} (p : 0 < n) : x ^ n ∈ near e π → x ∈ near e π := fun ⟨u, a, b⟩ =>
  ⟨u, a, .of_pow p (by rw [mul_pow, ← pow_sub_one_mul p.ne', mul_assoc]; exact ((integral e u).pow _).mul b)⟩

variable [NumberField F]

theorem near_of_abs {x : F} (h : ∀ 𝔭 : HeightOneSpectrum (𝓞 F), adicAbv F 𝔭 π ≠ 1 → adicAbv F 𝔭 x ≤ 1) : e x ∈ near e π := by
  let J : Ideal (𝓞 F) := (1 : Submodule (𝓞 F) F).comap (LinearMap.toSpanSingleton _ _ x)
  have : Ideal.span {π} ⊔ J = ⊤ := by_contra fun n => by
    obtain ⟨I, m, l⟩ := Ideal.exists_le_maximal _ n
    let 𝔭 : HeightOneSpectrum (𝓞 F) := ⟨I, m.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField m (RingOfIntegers.not_isField F)⟩
    have N := NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal 𝔭
    have := h 𝔭 ((𝔭.adicAbv_coe_lt_one_iff (K := F) N π).2 (l (Ideal.mem_sup_left (Ideal.mem_span_singleton_self π)))).ne
    obtain ⟨a, d, E⟩ := 𝔭.exists_primeCompl_mul_eq_of_integer x ((WithZeroMulInt.toNNReal_le_one_iff N).1 this)
    exact d.2 (l (Ideal.mem_sup_right (Submodule.mem_one.2 ⟨a, by simp [← E, Algebra.smul_def, mul_comm]⟩)))
  obtain ⟨a, u, m, E⟩ := Ideal.mem_span_singleton_sup.1 ((Ideal.eq_top_iff_one _).1 this)
  obtain ⟨z, Z⟩ := Submodule.mem_one.1 m
  exact ⟨u, ⟨1, a, by rw [one_mul, add_comm, E]⟩, by simpa [Z, Algebra.smul_def] using integral e z⟩

theorem abs_eq {𝔭 : HeightOneSpectrum (𝓞 F)} {x : F} {k : ℤ} (h : 𝔭.valuation F x = .exp k) :
    adicAbv F 𝔭 x = Real.exp (k * Real.log (Ideal.absNorm 𝔭.asIdeal)) := by
  have := NumberField.HeightOneSpectrum.one_lt_absNorm 𝔭
  rw [mul_comm, Real.exp_mul, Real.exp_log (by positivity), Real.rpow_intCast, NumberField.HeightOneSpectrum.adicAbv_def, h,
    WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
  rfl

theorem exists_modulus (𝔭 : HeightOneSpectrum (𝓞 F)) {D : ℝ} (h : 0 ≤ D) : ∃ π : 𝓞 F, π ≠ 0 ∧ (∀ 𝔮 ≠ 𝔭, adicAbv F 𝔮 π = 1) ∧
    adicAbv F 𝔭 π ≤ Real.exp (-(classNumber F * D)) ∧ ∀ x, adicAbv F 𝔭 x ≤ Real.exp (-D) → adicAbv F 𝔭 x ^ classNumber F ≤ adicAbv F 𝔭 π := by
  have L : 0 < Real.log (Ideal.absNorm 𝔭.asIdeal) := Real.log_pos (mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm 𝔭)
  obtain ⟨d, H⟩ := Int.eq_ofNat_of_zero_le (Int.ceil_nonneg (div_nonneg h L.le))
  replace H (k : ℤ) : d ≤ k ↔ D ≤ k * Real.log (Ideal.absNorm 𝔭.asIdeal) := by rw [← H, Int.ceil_le, div_le_iff₀ L]
  let I : nonZeroDivisors (Ideal (𝓞 F)) := ⟨𝔭.asIdeal, mem_nonZeroDivisors_of_ne_zero 𝔭.ne_bot⟩
  obtain ⟨π, E⟩ := (ClassGroup.mk0_eq_one_iff (I ^ (d * classNumber F)).2).1 (by rw [Subtype.coe_eta, map_pow, pow_mul]; exact pow_card_eq_one)
  change 𝔭.asIdeal ^ (d * classNumber F) = Ideal.span {π} at E
  have n : π ≠ 0 := fun z => pow_ne_zero _ 𝔭.ne_bot (E.trans (by simp [z]))
  have A := abs_eq (𝔭 := 𝔭) (x := π) (k := -(d * classNumber F : ℕ)) (by
    rw [𝔭.valuation_of_algebraMap, 𝔭.intValuation_eq_exp_neg_multiplicity n, ← E, multiplicity_pow_self_of_prime 𝔭.prime])
  have c := (classNumber F).cast_nonneg (α := ℝ)
  refine ⟨π, n, fun 𝔮 k => (𝔮.adicAbv_coe_eq_one_iff _ π).2 fun m => k (HeightOneSpectrum.ext ?_), ?_, fun x l => ?_⟩
  · exact (𝔭.isMaximal.eq_of_le 𝔮.isPrime.ne_top (𝔮.isPrime.le_of_pow_le (E.le.trans ((Ideal.span_singleton_le_iff_mem _).2 m)))).symm
  · have := (H d).1 le_rfl
    rw [A, Real.exp_le_exp]; push_cast at this ⊢; nlinarith
  obtain rfl | z := eq_or_ne x 0
  · simp [(classNumber_pos F).ne']
  obtain ⟨k, V⟩ : ∃ k : ℤ, 𝔭.valuation F x = .exp (-k) := ⟨-(𝔭.valuation F x).log, by simp [z]⟩
  rw [abs_eq V] at l ⊢
  have : (d : ℝ) ≤ k := mod_cast (H k).2 (by simpa using l)
  rw [A, ← Real.exp_nat_mul, Real.exp_le_exp]; push_cast; nlinarith [mul_nonneg c L.le]

end Shear

open Shear in
instance : Congruences where
  restrict e b _ F s w l h := Classes.restrict e F s w l b h
  glue e _ _ _ d F s w l h := Classes.glue e F s w l d h
  directions {F} _ _ e α α' P D r hr H := by
    choose! q Z O Q G using fun 𝔭 m => exists_modulus 𝔭 (H 𝔭 m).1
    obtain ⟨π, z, inside, outside⟩ : ∃ π : 𝓞 F, π ≠ 0 ∧ (∀ 𝔭 ∈ P, adicAbv F 𝔭 π = adicAbv F 𝔭 (q 𝔭)) ∧ ∀ 𝔭 : HeightOneSpectrum (𝓞 F), adicAbv F 𝔭 π ≠ 1 → 𝔭 ∈ P := by
      refine ⟨∏ 𝔭 ∈ P, q 𝔭, prod_ne_zero_iff.2 Z, fun 𝔭 m => ?_, fun 𝔭 => not_imp_comm.1 fun m => ?_⟩ <;> simp only [map_prod]
      exacts [prod_eq_single_of_mem 𝔭 m fun 𝔮 k n => O 𝔮 k 𝔭 n.symm, prod_eq_one fun 𝔮 k => O 𝔮 k 𝔭 fun h => m (h ▸ k)]
    have N := classNumber_pos F
    refine ⟨π, classNumber F, by simpa, π.2, N, fun 𝔭 m => (inside 𝔭 m).trans_le (Q 𝔭 m), fun X aux K le W w k f h => ?_⟩
    obtain ⟨ρ, root⟩ := IsAlgClosed.exists_pow_nat_eq (e π) N
    let j : 𝓞 F →+* subfieldIntegers₃ K := (e.comp (algebraMap _ F)).codRestrict _ fun u => ⟨le ⟨u, rfl⟩, integral e u⟩
    have E : ρ ^ (classNumber F * k) = e π ^ k := by rw [pow_mul, root]
    rw [← E, ← Nat.cast_mul]
    refine on_lattice X hr w (le ⟨_, rfl⟩) (le ⟨_, rfl⟩) (by simp [E, z]) (E ▸ pow_mem (j π).2 k) h (fun 𝔪 p m i L => ?_)
      fun 𝔪 p m μ => aux.resolve_right fun off => by
        replace m : j π ∈ 𝔪 := p.mem_of_pow_mem k (by simp only [E] at m; exact m)
        let 𝔭 : HeightOneSpectrum (𝓞 F) := ⟨𝔪.comap j, inferInstance, (Submodule.ne_bot_iff _).2 ⟨π, m, z⟩⟩
        obtain ⟨x, n, I⟩ := off 𝔭 (outside 𝔭 ((𝔭.adicAbv_coe_lt_one_iff (K := F) (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal 𝔭) π).2 m).ne)
        exact n (𝔪.mem_of_dvd ⟨⟨_, K.div_mem (j x).2.1 (intEmb_mem h.1 auxMu).1, I⟩, Subtype.ext (mul_div_cancel₀ _ (intEmb_ne_zero auxMu_ne_zero)).symm⟩ μ)
    have up : near e π ≤ fractions (subfieldIntegers₃ K).subtype 𝔪.primeCompl := fun x ⟨u, ⟨a, b, c⟩, I⟩ => ⟨j u, fun n => p.one_notMem (by
      rw [← map_one j, ← c, map_add, map_mul, map_mul]
      exact add_mem (𝔪.mul_mem_left _ n) (𝔪.mul_mem_left _ (p.mem_of_pow_mem k (by simp only [E] at m; exact m)))), I⟩
    replace H (𝔭 m) := (H 𝔭 (outside 𝔭 m)).imp_right (· i ((Nat.le_floor_iff (by positivity)).1 L))
    have a := near_of_abs e fun 𝔭 m => (H 𝔭 m).2.1
    have b := near_of_abs e fun 𝔭 m => (H 𝔭 m).2.2.trans (by simpa using (H 𝔭 m).1)
    simp only [← Ring.map_choose]
    refine ⟨up a, up (by simpa using sub_mem a b), up (near_of_pow e N ?_)⟩
    rw [div_pow, root, ← map_sub, ← map_pow, ← map_div₀]
    refine near_of_abs e fun 𝔭 m => ?_
    rw [map_div₀, map_pow, inside 𝔭 (outside 𝔭 m)]
    exact div_le_one_of_le₀ (G 𝔭 (outside 𝔭 m) _ (H 𝔭 m).2.2) (by positivity)

end RankTwoForms.Planes.Pascal

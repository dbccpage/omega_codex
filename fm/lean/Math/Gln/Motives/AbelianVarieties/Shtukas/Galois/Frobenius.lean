import Gln.Motives.AbelianVarieties.Shtukas.Galois.AlgebraicPrimes
import Gln.Motives.AbelianVarieties.Weights.NumberField.GaloisGroup

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory
open NumberField MeasureTheory

theorem isIntegral_gal (g : GalQ) {x : Qbar} (h : IsIntegral ℤ x) : IsIntegral ℤ (g x) := map_isIntegral_int g h

namespace AlgebraicPrime
variable {v w : AlgebraicPrime} {p : ℕ} {σ τ : GalQ}

def ideal (v : AlgebraicPrime) (h : v.p.Prime) : Ideal (𝓞 Qbar) where
  carrier := {x | v.abs x < 1}
  zero_mem' := by simp
  add_mem' a b := (isNonarchimedean h _ _).trans_lt (max_lt a b)
  smul_mem' c x a := (v.abs.map_mul c x).trans_lt
    ((mul_le_of_le_one_left (v.abs.nonneg _) (abs_le_one h c.2)).trans_lt a)

theorem mem_ideal {h : v.p.Prime} {x : 𝓞 Qbar} : x ∈ v.ideal h ↔ v.abs x < 1 := Iff.rfl

instance (h : v.p.Prime) : (v.ideal h).IsPrime := by
  refine ⟨by simp [Ideal.ne_top_iff_one, mem_ideal], fun {x y} e => ?_⟩
  simp only [mem_ideal] at e ⊢
  by_contra! n
  exact (one_le_mul_of_one_le_of_one_le n.1 n.2).not_gt ((v.abs.map_mul x y).symm.trans_lt e)

theorem p_mem_ideal (h : v.p.Prime) : (v.p : 𝓞 Qbar) ∈ v.ideal h := by
  simpa [mem_ideal] using (abs_intCast_lt_iff h v.p).2 dvd_rfl

theorem exists_place_rat (hp : p.Prime) : ∃ u : Weights.Statement.Place ℚ,
    ∀ (P : Ideal (𝓞 Qbar)) [P.IsPrime], (p : 𝓞 Qbar) ∈ P → P.LiesOver u.asIdeal := by
  obtain ⟨u, rfl⟩ := Weights.Field.exists_below ℚ hp
  exact ⟨u, fun P _ => (Weights.Field.liesOver_iff u P).2⟩

theorem exists_of_ideal (hp : p.Prime) (P : Ideal (𝓞 Qbar)) [P.IsPrime] (h : (p : 𝓞 Qbar) ∈ P) :
    ∃ v : AlgebraicPrime, v.p = p ∧ ∀ x, x ∈ P ↔ v.abs x < 1 := by
  obtain ⟨v, rfl⟩ : ∃ v : AlgebraicPrime, v.p = p := ⟨_, base_p (.inr hp)⟩
  obtain ⟨u, hu⟩ := exists_place_rat hp
  obtain ⟨g, hg⟩ := Weights.Field.exists_smul_mem_iff u.asIdeal P (v.ideal hp) (hu _ h) (hu _ (p_mem_ideal hp))
  exact ⟨(g.symm : GalQ) • v, rfl, fun x => (hg x).symm⟩

theorem exists_mul_isIntegral (h : v.p.Prime) {x : Qbar} (hx : v.abs x ≤ 1) :
    ∃ b, IsIntegral ℤ b ∧ v.abs b = 1 ∧ IsIntegral ℤ (x * b) := by
  let K := IntermediateField.adjoin ℚ {x}
  have : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  have : NumberField K := {}
  let f : 𝓞 K →+* 𝓞 Qbar := RingOfIntegers.mapRingHom (algebraMap K Qbar)
  obtain ⟨n, d, e⟩ := (Weights.Field.placeOf f (v.ideal h) h (p_mem_ideal h)).exists_primeCompl_mul_eq_or_mul_eq
    (⟨x, IntermediateField.mem_adjoin_simple_self ℚ x⟩ : K)
  have hd : v.abs (f d) = 1 := (abs_le_one h (f d).2).antisymm (not_lt.1 d.2)
  rcases e with e | e
  · have e : x * f d = f n := congrArg Subtype.val e
    exact ⟨f d, (f d).2, hd, e ▸ (f n).2⟩
  · have e : x * f n = f d := congrArg Subtype.val e
    refine ⟨f n, (f n).2, (abs_le_one h (f n).2).antisymm ?_, e ▸ (f d).2⟩
    rw [← e, map_mul] at hd
    exact hd.ge.trans (mul_le_of_le_one_left (v.abs.nonneg _) hx)

theorem ext_ideal (h : v.p.Prime) (hp : w.p = v.p) (H : ∀ x, IsIntegral ℤ x → (v.abs x < 1 ↔ w.abs x < 1)) :
    v = w := by
  have key {v w : AlgebraicPrime} (h : v.p.Prime) (H : ∀ x, IsIntegral ℤ x → (v.abs x < 1 ↔ w.abs x < 1)) {x}
      (hx : v.abs x < 1) : w.abs x < 1 := by
    obtain ⟨b, hb, one, ha⟩ := exists_mul_isIntegral h hx.le
    have := (H _ ha).1 (by rwa [map_mul, one, mul_one])
    rw [map_mul] at this
    exact (le_mul_of_one_le_right (w.abs.nonneg _) (not_lt.1 fun n => ((H b hb).2 n).ne one)).trans_lt this
  have h' : w.p.Prime := hp ▸ h
  obtain ⟨c, -, e⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.1 <| AbsoluteValue.isEquiv_iff_lt_one_iff.2
    fun x => ⟨key h H (x := x), key h' fun x hx => (H x hx).symm⟩
  obtain rfl : c = 1 := by
    have := congrFun e w.p
    simp only [abs_p h'] at this
    rw [hp, abs_p h] at this
    exact (Real.rpow_right_inj (inv_pos.2 (Nat.cast_pos.2 h.pos)) (by simpa using h.ne_one)).1
      (this.trans (Real.rpow_one _).symm)
  exact AlgebraicPrime.ext hp.symm (AbsoluteValue.ext fun x => by simpa using congrFun e x)

theorem abs_lt_one_congr (h : v.p.Prime) {x y : Qbar} (e : v.abs (x - y) < 1) : v.abs x < 1 ↔ v.abs y < 1 :=
  ⟨fun a => by simpa using (abs_sub_le_max h _ _).trans_lt (max_lt a e),
    fun a => by simpa using (isNonarchimedean h _ _).trans_lt (max_lt e a)⟩

theorem abs_sub_lt_trans (h : v.p.Prime) {x y z : Qbar} {r : ℝ} (a : v.abs (x - y) < r) (b : v.abs (y - z) < r) :
    v.abs (x - z) < r := by
  simpa using (isNonarchimedean h _ _).trans_lt (max_lt a b)

theorem abs_sub_le_trans (h : v.p.Prime) {x y z : Qbar} {r : ℝ} (a : v.abs (x - y) ≤ r) (b : v.abs (y - z) ≤ r) :
    v.abs (x - z) ≤ r := by
  simpa using (isNonarchimedean h _ _).trans (max_le a b)

section Power
variable {n : ℕ} (h : v.p.Prime) (H : ∀ x : Qbar, IsIntegral ℤ x → v.abs (σ x - x ^ n) < 1) (hn : n ≠ 0)
include h H hn

theorem smul_eq_of_pow : σ • v = v := by
  refine eq_inv_smul_iff.1 (ext_ideal h rfl fun x hx => ?_)
  exact ((abs_lt_one_congr h (H x hx)).trans (by rw [map_pow, pow_lt_one_iff_of_nonneg (v.abs.nonneg _) hn])).symm

theorem abs_apply_of_pow (x : Qbar) : v.abs (σ x) = v.abs x := by
  conv_lhs => rw [← smul_eq_of_pow h H hn, smul_abs, σ.symm_apply_apply]

theorem abs_lt_of_pow {x : Qbar} (hx : v.abs x ≤ 1) : v.abs (σ x - x ^ n) < 1 := by
  obtain ⟨b, hb, one, ha⟩ := exists_mul_isIntegral h hx
  have : v.abs ((σ x - x ^ n) * σ b) < 1 := by
    rw [show (σ x - x ^ n) * σ b = σ (x * b) - (x * b) ^ n - x ^ n * (σ b - b ^ n) by rw [map_mul]; ring]
    refine (abs_sub_le_max h _ _).trans_lt (max_lt (H _ ha) ?_)
    rw [map_mul, map_pow]
    exact (mul_le_of_le_one_left (v.abs.nonneg _) (pow_le_one₀ (v.abs.nonneg _) hx)).trans_lt (H b hb)
  rwa [map_mul, abs_apply_of_pow h H hn, one, mul_one] at this

end Power

theorem IsFrob.smul_eq (h : v.IsFrob σ) : σ • v = v := smul_eq_of_pow h.1 h.2 h.1.ne_zero
theorem IsFrob.abs_apply (h : v.IsFrob σ) (x : Qbar) : v.abs (σ x) = v.abs x := abs_apply_of_pow h.1 h.2 h.1.ne_zero x
theorem IsFrob.abs_lt (h : v.IsFrob σ) {x : Qbar} (hx : v.abs x ≤ 1) : v.abs (σ x - x ^ v.p) < 1 :=
  abs_lt_of_pow h.1 h.2 h.1.ne_zero hx

theorem IsInertia.smul_eq (h : v.IsInertia σ) : σ • v = v := smul_eq_of_pow h.1 (by simpa using h.2) one_ne_zero
theorem IsInertia.abs_apply (h : v.IsInertia σ) (x : Qbar) : v.abs (σ x) = v.abs x :=
  abs_apply_of_pow h.1 (by simpa using h.2) one_ne_zero x
theorem IsInertia.abs_lt (h : v.IsInertia σ) {x : Qbar} (hx : v.abs x ≤ 1) : v.abs (σ x - x) < 1 := by
  simpa using abs_lt_of_pow (σ := σ) h.1 (by simpa using h.2) one_ne_zero hx

theorem IsFrob.conj (h : v.IsFrob σ) (g : GalQ) : (g • v).IsFrob (g * σ * g⁻¹) :=
  ⟨h.1, fun x hx => by simpa using h.2 _ (isIntegral_gal g.symm hx)⟩

theorem IsInertia.conj (h : v.IsInertia σ) (g : GalQ) : (g • v).IsInertia (g * σ * g⁻¹) :=
  ⟨h.1, fun x hx => by simpa using h.2 _ (isIntegral_gal g.symm hx)⟩

theorem isInertia_one (h : v.p.Prime) : v.IsInertia 1 := ⟨h, by simp⟩

theorem IsInertia.mul (h : v.IsInertia σ) (h' : v.IsInertia τ) : v.IsInertia (σ * τ) :=
  ⟨h.1, fun x hx => abs_sub_lt_trans h.1 (h.2 _ (isIntegral_gal τ hx)) (h'.2 x hx)⟩

theorem IsInertia.inv (h : v.IsInertia σ) : v.IsInertia σ⁻¹ :=
  ⟨h.1, fun x hx => by rw [v.abs.map_sub]; simpa using h.2 _ (isIntegral_gal σ.symm hx)⟩

theorem IsInertia.mul_isFrob (h : v.IsInertia σ) (h' : v.IsFrob τ) : v.IsFrob (σ * τ) :=
  ⟨h.1, fun x hx => abs_sub_lt_trans h.1 (h.2 _ (isIntegral_gal τ hx)) (h'.2 x hx)⟩

theorem IsFrob.isInertia (h : v.IsFrob σ) (h' : v.IsFrob τ) : v.IsInertia (σ⁻¹ * τ) := by
  refine ⟨h.1, fun x hx => ?_⟩
  rw [← h.abs_apply]
  simpa using abs_sub_lt_trans h.1 (h'.2 x hx) ((v.abs.map_sub _ _).trans_lt (h.2 x hx))

theorem exists_pow_iff (hp : p.Prime) (n : ℕ) :
    (∃ P : Ideal (𝓞 Qbar), P.IsPrime ∧ ↑p ∈ P ∧ ∀ x, σ • x - x ^ n ∈ P) ↔
      ∃ v : AlgebraicPrime, v.p = p ∧ ∀ x : Qbar, IsIntegral ℤ x → v.abs (σ x - x ^ n) < 1 := by
  constructor
  · rintro ⟨P, _, mem, h⟩
    obtain ⟨v, e, H⟩ := exists_of_ideal hp P mem
    exact ⟨v, e, fun x hx => (H _).1 (h ⟨x, hx⟩)⟩
  · rintro ⟨v, rfl, h⟩
    exact ⟨v.ideal hp, inferInstance, p_mem_ideal hp, fun x => h x x.2⟩

theorem isFrobenius_iff (hp : p.Prime) : Motives.Statement.IsFrobenius p σ ↔ ∃ v : AlgebraicPrime, v.p = p ∧ v.IsFrob σ :=
  (exists_pow_iff hp p).trans (exists_congr fun v => and_congr_right fun e => by simp [IsFrob, e, hp])

theorem isInertia_iff (hp : p.Prime) : Motives.Statement.IsInertia p σ ↔ ∃ v : AlgebraicPrime, v.p = p ∧ v.IsInertia σ := by
  have := exists_pow_iff (σ := σ) hp 1
  simp only [pow_one] at this
  exact this.trans (exists_congr fun v => and_congr_right fun e => by simp [IsInertia, e, hp])

theorem IsFrob.isFrobenius (h : v.IsFrob σ) : Motives.Statement.IsFrobenius v.p σ :=
  (isFrobenius_iff h.1).2 ⟨v, rfl, h⟩

theorem IsInertia.isInertia (h : v.IsInertia σ) : Motives.Statement.IsInertia v.p σ :=
  (isInertia_iff h.1).2 ⟨v, rfl, h⟩

theorem isFrob_frob (h : v.p.Prime) : v.IsFrob v.frob := by
  obtain ⟨σ, hσ⟩ := Weights.Field.exists_isFrobenius h
  obtain ⟨w, e, hw⟩ := (isFrobenius_iff h).1 hσ
  obtain ⟨g, rfl⟩ := exists_smul_eq e
  exact Classical.epsilon_spec ⟨_, hw.conj g⟩

end AlgebraicPrime

namespace Galois
open Weights.Statement (NumberFieldGaloisGroup Place ResidueFieldSize IsFrobeniusAt IsInertiaAt)
open Weights.Field (toQ below)

def Unram (S : Finset ℕ) (H : Subgroup GalQ) : Prop := ∀ v : AlgebraicPrime, v.p ∉ S → ∀ σ, v.IsInertia σ → σ ∈ H

variable {S S' : Finset ℕ} {H H' : Subgroup GalQ} {v : AlgebraicPrime} {σ τ : GalQ}

theorem Unram.mono (h : Unram S H) (s : S ⊆ S') (le : H ≤ H') : Unram S' H' :=
  fun v hv σ hσ => le (h v (fun m => hv (s m)) σ hσ)

theorem Unram.inf (h : Unram S H) (h' : Unram S H') : Unram S (H ⊓ H') :=
  fun v hv σ hσ => ⟨h v hv σ hσ, h' v hv σ hσ⟩

theorem Unram.normalCore (h : Unram S H) : Unram S H.normalCore := fun v hv _ hσ g => h (g • v) hv _ (hσ.conj g)

theorem isOpen_normalCore (h : IsOpen (H : Set GalQ)) : IsOpen (H.normalCore : Set GalQ) :=
  have := finiteIndex_of_isOpen h
  Subgroup.isOpen_of_isClosed_of_finiteIndex _ (H.normalCore_isClosed (H.isClosed_of_isOpen h))

theorem Unram.inv_mul_mem (h : Unram S H) (hv : v.p ∉ S) (a : v.IsFrob σ) (b : v.IsFrob τ) : σ⁻¹ * τ ∈ H :=
  h v hv _ (a.isInertia b)

theorem Unram.congr (h : Unram S H) {α : Sort*} {f : GalQ → α} (hf : ∀ g, ∀ k ∈ H, f (g * k) = f g) (hv : v.p ∉ S)
    (a : v.IsFrob σ) (b : v.IsFrob τ) : f σ = f τ := by
  simpa using hf τ _ (h.inv_mul_mem hv b a)

theorem Unram.frob_smul (h : Unram S H) {α : Sort*} {f : GalQ → α} (hf : ∀ g, ∀ k ∈ H, f (g * k) = f g)
    (hp : v.p.Prime) (hv : v.p ∉ S) (g : GalQ) : f (g • v).frob = f (g * v.frob * g⁻¹) :=
  h.congr (v := g • v) hf hv (AlgebraicPrime.isFrob_frob hp) ((AlgebraicPrime.isFrob_frob hp).conj g)

theorem Unram.locConst (h : Unram S H) (o : IsOpen (H : Set GalQ)) {α : Type*} {f : GalQ → α}
    (hf : ∀ g, ∀ k ∈ H, f (g * k) = f g) (a : α) :
    AlgebraicPrime.LocConst fun v => if v.p.Prime ∧ v.p ∉ S then f v.frob else a := by
  refine ⟨⟨H.normalCore, isOpen_normalCore o⟩, fun g hg v => ite_congr rfl (fun c => ?_) fun _ => rfl⟩
  rw [h.frob_smul hf c.1 c.2, ← hf v.frob _ (H.mul_mem (hg v.frob⁻¹) (H.inv_mem (H.normalCore_le hg)))]
  simp [mul_assoc]

theorem mul_mem_eq {A : Set GalQ} (inv : ∀ g ∈ A, ∀ k ∈ H, g * k ∈ A) (g k : GalQ) (hk : k ∈ H) :
    (g * k ∈ A) = (g ∈ A) :=
  propext ⟨fun m => by simpa using inv _ m _ (H.inv_mem hk), fun m => inv g m k hk⟩

theorem Unram.locConst_mem (h : Unram S H) (o : IsOpen (H : Set GalQ)) {A : Set GalQ}
    (inv : ∀ g ∈ A, ∀ k ∈ H, g * k ∈ A) {P : ℕ → Prop} (hP : ∀ p, P p → p.Prime ∧ p ∉ S) :
    AlgebraicPrime.LocConst fun v => P v.p ∧ v.frob ∈ A := by
  convert (AlgebraicPrime.locConst_p P).map₂ (h.locConst o (f := (· ∈ A)) (mul_mem_eq inv) False) And using 2 with v
  exact and_congr_right fun m => by simp [hP _ m]

theorem Unram.volume_frob (h : Unram S H) (o : IsOpen (H : Set GalQ)) {A : Set GalQ}
    (inv : ∀ g ∈ A, ∀ k ∈ H, g * k ∈ A) (hv : v.p ∉ S) (a : v.IsFrob σ) :
    volume {w : AlgebraicPrime | w.p = v.p ∧ w.frob ∈ A} = haar {g | g * σ * g⁻¹ ∈ A} := by
  have m := (h.locConst_mem o inv (P := (· = v.p)) fun p e => e ▸ ⟨a.1, hv⟩).measurableSet
  rw [← Measure.restrict_eq_self volume (s := {w : AlgebraicPrime | w.p = v.p ∧ w.frob ∈ A}) (t := {w | w.p = v.p})
    fun _ => And.left, AlgebraicPrime.volume_restrict v.zero_or_prime, ← AlgebraicPrime.map_haar,
    Measure.map_apply (AlgebraicPrime.measurable_smul_const v) m]
  congr 1
  ext g
  exact (and_iff_right rfl).trans <| iff_of_eq <|
    h.congr (v := g • v) (f := (· ∈ A)) (mul_mem_eq inv) hv (AlgebraicPrime.isFrob_frob a.1) (a.conj g)

theorem unram_fixingSubgroup (K : IntermediateField ℚ Qbar) [NumberField K] :
    Unram (NumberField.discr K).natAbs.primeFactors K.fixingSubgroup := fun v hv σ hσ x =>
  RingHom.congr_fun (Weights.Field.eq_of_congruent (K := K) hσ.1
    (fun d => hv (Nat.mem_primeFactors.2 ⟨hσ.1, Int.natCast_dvd.1 d, Int.natAbs_ne_zero.2 (discr_ne_zero K)⟩))
    (AlgebraicPrime.p_mem_ideal hσ.1) ((σ : Qbar →+* Qbar).comp (algebraMap K Qbar)) (algebraMap K Qbar)
    fun y => hσ.2 _ (map_isIntegral_int (algebraMap K Qbar) y.2)) x

theorem exists_fixingSubgroup (o : IsOpen (H : Set GalQ)) :
    ∃ (K : IntermediateField ℚ Qbar) (_ : NumberField K), K.fixingSubgroup = H := by
  have e : (IntermediateField.fixedField H).fixingSubgroup = H :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨H, H.isClosed_of_isOpen o⟩
  have : FiniteDimensional ℚ (IntermediateField.fixedField H) := (InfiniteGalois.isOpen_iff_finite _).1 (by rwa [e])
  exact ⟨_, {}, e⟩

theorem exists_unram (o : IsOpen (H : Set GalQ)) : ∃ S, Unram S H := by
  obtain ⟨K, _, rfl⟩ := exists_fixingSubgroup o
  exact ⟨_, unram_fixingSubgroup K⟩

variable {K : Type} [Field K] [NumberField K] {g : NumberFieldGaloisGroup K}

theorem place_of_isFrob (h : v.IsFrob (toQ K g)) : ∃ u : Place K, ResidueFieldSize u = v.p ∧ IsFrobeniusAt u g :=
  Weights.Field.of_isFrobenius_toQ h.1 h.isFrobenius

theorem place_of_isInertia (h : v.IsInertia (toQ K g)) : ∃ u : Place K, below u = v.p ∧ IsInertiaAt u g :=
  Weights.Field.of_isInertia_toQ h.1 h.isInertia

theorem isFrob_of_place {u : Place K} (hu : (ResidueFieldSize u).Prime) (h : IsFrobeniusAt u g) :
    ∃ v : AlgebraicPrime, v.p = ResidueFieldSize u ∧ v.IsFrob (toQ K g) := by
  have := Weights.Field.up_aux h
  rw [Weights.Field.below_eq_of_placeNorm_eq hu rfl] at this
  exact (AlgebraicPrime.isFrobenius_iff hu).1 this

theorem isInertia_of_place {u : Place K} (h : IsInertiaAt u g) : ∃ v : AlgebraicPrime, v.p = below u ∧ v.IsInertia (toQ K g) :=
  (AlgebraicPrime.isInertia_iff (Weights.Field.below_prime u)).1 (Weights.Field.isInertia_toQ h)

theorem exists_finset_of_cofinite {P : Place K → Prop} (h : ∀ᶠ u in Filter.cofinite, P u) :
    ∃ S : Finset ℕ, ∀ u, below u ∉ S → P u :=
  ⟨((Filter.eventually_cofinite.1 h).image below).toFinset, fun u hu =>
    not_not.1 fun n => hu ((Set.Finite.mem_toFinset _).2 ⟨u, n, rfl⟩)⟩

end Galois
end ShtukaTheory

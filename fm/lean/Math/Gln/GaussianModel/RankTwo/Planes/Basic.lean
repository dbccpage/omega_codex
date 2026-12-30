import Gln.GaussianModel.RankTwo.Planes.Equivalences
import Gln.GaussianModel.RankTwo.Planes.Defs
import Gln.GaussianModel.RankTwo.BaseField.Windows
import Gln.GaussianModel.Foundations.Sheaves.Main
import Gln.GaussianModel.Foundations.Sheaves.Reduction.Main
import Gln.GaussianModel.Foundations.Sheaves.Reduction.Primes
import Gln.GaussianModel.Foundations.CodesAndCurves.Length

noncomputable section
namespace RankTwoForms.Planes
open GaussianFoundations Maass Lattices Real Finset
open GaussianFoundations.Motives (Qbar)
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {V V' : L.Div} {P Q : Problem} {B g v : G} {s w : Leg} {a b h l θ θ' : ℝ} {p q : RayPrime}

export _root_.RankTwoForms (prime_pos log_prime_pos)
theorem one_lt_prime (p : RayPrime) : (1 : ℝ) < p := mod_cast p.2.one_lt

theorem smul_inf_smul (p : 0 ≤ a) (d : V ⊓ V' = 0) : a • V ⊓ a • V' = 0 := by
  ext x; exact (mul_min_of_nonneg _ _ p).symm.trans (mul_eq_zero_of_right _ congr($(d).1 x))

section
open NumberField IsDedekindDomain Adic
variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F] {e : K →+* Qbar} {𝔭 𝔮 : HeightOneSpectrum (𝓞 K)}

def powerAt (W : AllFields τ L) (e : K →+* Qbar) (𝔭 : HeightOneSpectrum (𝓞 K)) (θ : ℝ) : L.Div := (θ * log 𝔭.asIdeal.absNorm) • (W.wide e).div (some 𝔭)

theorem log_absNorm_pos (𝔭 : HeightOneSpectrum (𝓞 K)) : 0 < log 𝔭.asIdeal.absNorm := log_pos (mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm 𝔭)

@[simp] theorem degree_powerAt : ddeg (powerAt W e 𝔭 θ) = θ * log 𝔭.asIdeal.absNorm / Module.finrank ℚ K := by rw [powerAt, map_smul, Wide.divisorDegree_div, W.unit_wide]; rfl
@[simp] theorem powerAt_zero : powerAt W e 𝔭 0 = 0 := by simp [powerAt]
theorem smul_powerAt : a • powerAt W e 𝔭 θ = powerAt W e 𝔭 (a * θ) := by rw [powerAt, powerAt, smul_smul, mul_assoc]
theorem powerAt_add : powerAt W e 𝔭 (θ + θ') = powerAt W e 𝔭 θ + powerAt W e 𝔭 θ' := by simp only [powerAt, add_mul, add_smul]

@[gcongr] theorem powerAt_mono (l : θ ≤ θ') : powerAt W e 𝔭 θ ≤ powerAt W e 𝔭 θ' :=
  smul_le_smul_of_nonneg_right (mul_le_mul_of_nonneg_right l (log_absNorm_pos 𝔭).le) ((W.wide e).div_nonneg _)

theorem powerAt_nonneg (l : 0 ≤ θ) : 0 ≤ powerAt W e 𝔭 θ := powerAt_zero.ge.trans (powerAt_mono l)

theorem powerAt_inf (a : 0 ≤ θ) (b : 0 ≤ θ') (n : 𝔭 ≠ 𝔮) : powerAt W e 𝔭 θ ⊓ powerAt W e 𝔮 θ' = 0 :=
  le_antisymm (fun x => by
    have : min (((W.wide e).div (some 𝔭)).1 x) (((W.wide e).div (some 𝔮)).1 x) = 0 := congrArg (·.1 x) ((W.wide e).div_inf (v := some 𝔭) (w := some 𝔮) (by simpa))
    obtain ⟨e, -⟩ | ⟨e, -⟩ := min_eq_iff.1 this <;> simp [powerAt, e]) (le_inf (powerAt_nonneg a) (powerAt_nonneg b))

theorem div_le_part : (W.wide e).div (some 𝔭) ≤ W.part e (some 𝔭) :=
  le_smul_of_one_le_left ((W.wide e).div_nonneg _) (Nat.one_le_cast.2 (Nat.cast_pos.1 (weight_cast_pos _)))

theorem part_le_under (f : F →+* K) : W.part e (some 𝔭) ≤ W.part (e.comp f) (some (Motives.Fields.NumberFieldEmbedding.under f 𝔭)) :=
  (single_le_sum (fun v _ => W.part_nonneg e v) ((mem_placesAbove₂ f (v := some 𝔭)).2 rfl)).trans_eq (W.sum_part ..)

theorem div_le_under (f : F →+* K) : (W.wide e).div (some 𝔭) ≤ (W.wide (e.comp f)).div (some (Motives.Fields.NumberFieldEmbedding.under f 𝔭)) := by
  let _ := f.toAlgebra
  have : 𝔭.asIdeal.LiesOver (Motives.Fields.NumberFieldEmbedding.under f 𝔭).asIdeal := ⟨rfl⟩
  exact le_of_smul_le_smul_left ((part_le_under f).trans (smul_le_smul_of_nonneg_right (Nat.cast_le.2 (Nat.le_of_dvd (Nat.cast_pos.1 (weight_cast_pos (some 𝔭)))
    ⟨_, Motives.Fields.NumberFieldEmbedding.weight_tower (Motives.Fields.NumberFieldEmbedding.under f 𝔭) 𝔭⟩)) ((W.wide _).div_nonneg _))) (weight_cast_pos (some 𝔭))

theorem part_le_splitting {r : Nat.Primes} (m : (r.1 : 𝓞 K) ∈ 𝔭.asIdeal) : W.part e (some 𝔭) ≤ W.splitting.div r :=
  (part_le_under (Rat.castHom K)).trans_eq (by rw [Motives.Fields.NumberFieldEmbedding.under_rat.2 m, W.part_rat]; rfl)

theorem exists_div_le (e : K →+* Qbar) (𝔭) : ∃ p : Nat.Primes, (p.1 : 𝓞 K) ∈ 𝔭.asIdeal ∧ W.part e (some 𝔭) ≤ W.splitting.div p := by
  obtain ⟨p, h⟩ : ∃ p, Motives.Fields.NumberFieldEmbedding.under (Rat.castHom K) 𝔭 = (GaussianFoundations.Theta.ratPrimes p).1 :=
    ⟨_, (Rat.HeightOneSpectrum.primesEquiv.symm_apply_apply _).symm⟩
  exact ⟨p, Motives.Fields.NumberFieldEmbedding.under_rat.1 h, part_le_splitting (Motives.Fields.NumberFieldEmbedding.under_rat.1 h)⟩

theorem modulus_ideals' (e : K →+* Qbar) {J} {S : Finset J} (𝔭 : J → HeightOneSpectrum (𝓞 K)) {D : J → ℝ} (h : ∀ j ∈ S, 0 ≤ D j)
    (k : 0 < ∑ j ∈ S, D j) : Modulus W (∑ j ∈ S, D j • (W.wide e).div (some (𝔭 j))) := by
  classical
  choose p _ l using fun j => exists_div_le (W := W) e (𝔭 j)
  refine ⟨⟨sum_nonneg fun 𝔭 m => smul_nonneg (h 𝔭 m) ((W.wide e).div_nonneg _), ?_⟩, S.image p, ∑ 𝔭 ∈ S, D 𝔭, ?_⟩
  · simpa [Wide.divisorDegree_div, ← sum_mul] using mul_pos k (W.wide e).unit_pos
  rw [sum_smul]
  exact sum_le_sum fun 𝔭 m => smul_le_smul_of_nonneg_left (div_le_part.trans ((l 𝔭).trans
    (single_le_sum (fun p _ => W.splitting.div_nonneg p) (mem_image_of_mem p m)))) (h 𝔭 m)

theorem modulus_ideals (e : K →+* Qbar) {S : Finset (HeightOneSpectrum (𝓞 K))} {D : HeightOneSpectrum (𝓞 K) → ℝ} (h : ∀ 𝔭 ∈ S, 0 ≤ D 𝔭)
    (k : 0 < ∑ 𝔭 ∈ S, D 𝔭) : Modulus W (∑ 𝔭 ∈ S, D 𝔭 • (W.wide e).div (some 𝔭)) := modulus_ideals' e id h k

theorem modulus_sumAt {J} {S : Finset J} {𝔭 : J → HeightOneSpectrum (𝓞 K)} {θ : J → ℝ} (h : ∀ j ∈ S, 0 ≤ θ j) (k : 0 < ∑ j ∈ S, θ j * log (𝔭 j).asIdeal.absNorm) :
    Modulus W (∑ j ∈ S, powerAt W e (𝔭 j) (θ j)) := modulus_ideals' e 𝔭 (fun j m => mul_nonneg (h j m) (log_absNorm_pos _).le) k

theorem modulus_powerAt (h : 0 < θ) : Modulus W (powerAt W e 𝔭 θ) := by
  simpa using modulus_sumAt (W := W) (e := e) (S := {𝔭}) (𝔭 := id) (fun _ _ => h.le) (by simpa using mul_pos h (log_absNorm_pos 𝔭))

theorem power_eq_powerAt : power W p θ = powerAt W datum.emb p.ideal θ := by rw [power, powerAt, p.absNorm_ideal]

theorem power_le (z : 0 ≤ θ) : power W p θ ≤ (θ * log p) • W.splitting.div p.rat :=
  smul_le_smul_of_nonneg_left (div_le_part.trans (part_le_splitting (r := p.rat) (p.absNorm_ideal ▸ p.ideal.asIdeal.absNorm_mem : (p.1 : FldInt) ∈ _))) (mul_nonneg z (log_prime_pos p).le)

theorem power_le_powerAt (_ : 0 ≤ θ) : power W p θ ≤ powerAt W datum.emb p.ideal θ := power_eq_powerAt.le

end

@[simp] theorem divisorDegree_power : ddeg (power W p θ) = θ * log p / fldDeg := by rw [power, map_smul, Wide.divisorDegree_div, W.unit_wide]; rfl
@[simp] theorem power_zero : power W p 0 = 0 := by simp [power]
theorem smul_power : a • power W p θ = power W p (a * θ) := by rw [power, power, smul_smul, mul_assoc]
theorem power_add : power W p (θ + θ') = power W p θ + power W p θ' := by simp only [power, add_mul, add_smul]
@[gcongr] theorem power_mono (l : θ ≤ θ') : power W p θ ≤ power W p θ' := by simp only [power_eq_powerAt, powerAt_mono l]
theorem power_nonneg (l : 0 ≤ θ) : 0 ≤ power W p θ := power_zero.ge.trans (power_mono l)

theorem power_inf (a : 0 ≤ θ) (b : 0 ≤ θ') (n : p ≠ q) : power W p θ ⊓ power W q θ' = 0 := by
  simp only [power_eq_powerAt, powerAt_inf a b (RayPrime.ideal_injective.ne n)]

theorem Modulus.of_le (m : Modulus W V) (p : PosDiv V') (l : V' ≤ V) : Modulus W V' := ⟨p, let ⟨S, c, h⟩ := m.finite; ⟨S, c, l.trans h⟩⟩

theorem Modulus.smul (m : Modulus W V) (p : 0 < a) : Modulus W (a • V) :=
  ⟨m.toPosDiv.smul p, let ⟨S, c, h⟩ := m.finite; ⟨S, a * c, by rw [mul_smul]; exact smul_le_smul_of_nonneg_left h p.le⟩⟩

theorem modulus_sum {S : Finset RayPrime} {θ : RayPrime → ℝ} (h : ∀ p ∈ S, 0 ≤ θ p) (k : 0 < ∑ p ∈ S, θ p * log p) : Modulus W (∑ p ∈ S, power W p (θ p)) := by
  simpa only [power_eq_powerAt] using modulus_sumAt h (by simpa only [RayPrime.absNorm_ideal])

theorem modulus_power (h : 0 < θ) : Modulus W (power W p θ) := by
  simpa using modulus_sum (W := W) (S := {p}) (fun _ _ => h.le) (by simpa using mul_pos h (log_prime_pos p))

namespace Congruent

theorem nonneg (c : Congruent W V h P Q) : 0 ≤ h := by
  induction c with
  | near n => exact n.nonneg
  | _ => linarith

theorem refl : Congruent W V 0 P P := near .refl

theorem of_le (c : Congruent W V h P Q) (l : V' ≤ V) : Congruent W V' h P Q := by
  induction c with
  | near n => exact near n
  | frobenius p i j c d e => exact frobenius p i j c (l.trans <| d ·) (l.trans <| e ·)
  | directionsOn e α α' S D b c d f o => exact directionsOn e α α' S D b c d (l.trans f) o
  | symm _ i => exact i.symm
  | trans _ _ i j => exact i.trans j
  | mono _ l i => exact i.mono l

theorem congr {P' Q'} (c : Congruent W V h P Q) (m : Near 0 P' P) (n : Near 0 Q' Q) : Congruent W V h P' Q' := by
  simpa using ((near m).trans c).trans (near n.symm)

theorem translate (c : Congruent W V h P Q) (v) : Congruent W V (size v ^ 2 * h) (P.translate v) (Q.translate v) := by
  have k {h : ℝ} (p : 0 ≤ h) : h ≤ size v ^ 2 * h := le_mul_of_one_le_left p (by nlinarith [two_le_size v])
  induction c with
  | near n => exact near (n.translate v)
  | frobenius p i j c d e => simpa using (frobenius p i j c d e).mono (k c)
  | directionsOn e α α' S D b c d f o => exact (directionsOn e α α' S D b c d f o).mono (k c)
  | symm _ i => exact i.symm
  | trans _ _ i j => exact mul_add (size v ^ 2) _ _ ▸ i.trans j
  | mono _ l i => exact i.mono (by gcongr)

theorem stretch (z : P.α = 0) (p : RayPrime) (i j : ℕ) (k : 0 ≤ h) (a : i ≠ 0 → V ≤ power W p (h * P.s)) (b : j ≠ 0 → V ≤ power W p (h * P.w)) :
    Congruent W V h P (P.stretch (p.leg ^ i) (p.leg ^ j)) := by
  simpa only [Problem.ofPoint_point, Problem.ofPoint_self z] using frobenius (g := P.point) (c := P.sheet + (P.s / P.w).cls) p i j k a b

variable (W p g)

theorem first (k : 0 ≤ h) (e : Cls := 0) : Congruent W (power W p (h * s)) h (.ofPoint g s w e) (.ofPoint g (p.leg * s) w e) := by
  simpa using frobenius (W := W) (g := g) (s := s) (w := w) (c := e) p 1 0 k (fun _ => le_rfl) nofun

theorem second (k : 0 ≤ h) (e : Cls := 0) : Congruent W (power W p (h * w)) h (.ofPoint g s w e) (.ofPoint g s (p.leg * w) e) := by
  simpa using frobenius (W := W) (g := g) (s := s) (w := w) (c := e) p 0 1 k nofun fun _ => le_rfl

theorem both (k : 0 ≤ h) (e : Cls := 0) : Congruent W (power W p (h * min (s : ℝ) w)) h (.ofPoint g s w e) (.ofPoint g (p.leg * s) (p.leg * w) e) := by
  simpa using frobenius (W := W) (V := power W p (h * min (s : ℝ) w)) (g := g) (s := s) (w := w) (c := e) p 1 1 k (fun _ => by gcongr; exact min_le_left ..)
    fun _ => by gcongr; exact min_le_right ..

theorem both_on (k : 0 ≤ h) (e) : Congruent W (power W p (h * min (s : ℝ) w)) h (.on e g s w 0) (.on e g (p.leg * s) (p.leg * w) 0) := by
  simpa [Problem.stretch] using stretch (W := W) (V := power W p (h * min (s : ℝ) w)) (P := .on e g s w 0) rfl p 1 1 k (fun _ => by gcongr; exact min_le_left ..)
    fun _ => by gcongr; exact min_le_right ..

theorem both' (k : 0 ≤ h) : Congruent W (power W p (h * min (s : ℝ) w)) h ⟨g, s, w, 0⟩ ⟨g, p.leg * s, p.leg * w, 0⟩ := both_on W g p k 0

theorem first_on (k : 0 ≤ h) (i : ℕ) (e) : Congruent W (power W p (h * s)) h (.on (e + i • p.cls) (g * dil (p.leg ^ i)) s w 0) (.on e g (p.leg ^ i * s) w 0) := by
  simpa [Problem.stretch, dil_inv, -nsmul_eq_mul] using stretch (W := W) (P := .on (e + i • p.cls) (g * dil (p.leg ^ i)) s w 0) rfl p i 0 k (fun _ => le_rfl) nofun

theorem first' [o : p.Principal] (k : 0 ≤ h) (i : ℕ) : Congruent W (power W p (h * s)) h ⟨g * dil (p.leg ^ i), s, w, 0⟩ ⟨g, p.leg ^ i * s, w, 0⟩ := by
  simpa only [o.1, smul_zero, add_zero] using! first_on W g p (s := s) (w := w) k i 0

end Congruent

namespace Rules
variable (Y : Rules W)

theorem C_pos : 0 < Y.C := one_pos.trans_le Y.one_le

theorem dist_le_one (P Q) : dist (Y.val P) (Y.val Q) ≤ 1 := by
  rw [dist_eq_rk]; linarith [rk_le_one (Y.val P ⊔ Y.val Q), rk_nonneg (Y.val P ⊓ Y.val Q)]

theorem mul_defect_le (m : Modulus W V) (k : P.Size l) : ddeg V * Y.defect V P ≤ Y.C * l := by
  simpa using Y.sum_defect {()} (fun _ => V) k (fun _ _ => m) (by simp)

theorem local_le (m : Modulus W V) (c : Congruent W V h P Q) : Y.ex Q + Y.defect V Q ≤ Y.ex P + Y.defect V P + Y.C * h := by
  linarith [(abs_le.1 (Y.ex_congruent m c)).1]

theorem distAt_le (m : Modulus W V) (c : Congruent W V h P Q) : distAt V (Y.val P) (Y.val Q) ^ 2 ≤ 2 * (Y.ex P + Y.defect V P + Y.C * h) := by
  linarith [Y.dist_congruent m c, Y.local_le m c, Y.ex_nonneg P, Y.ex_nonneg Q]

@[simps] def translate (v : G) : Rules W :=
  have c := Y.C_pos
  have t := two_le_size v
  have k : Y.C ≤ Y.C * size v ^ 2 := le_mul_of_one_le_right c.le (by nlinarith)
  have k' {l : ℝ} (p : 0 < sizeConst * l) : Y.C * (2 * size v * l) ≤ Y.C * size v ^ 2 * l := by
    have := pos_of_mul_pos_right p sizeConst_pos.le
    rw [mul_assoc Y.C, sq]; gcongr
  { val P := Y.val (P.translate v)
    ex P := Y.ex (P.translate v)
    defect V P := Y.defect V (P.translate v)
    C := Y.C * size v ^ 2
    sites := Y.sites
    one_le := Y.one_le.trans k
    countable := Y.countable
    on _ := Y.on _
    rk_val _ := Y.rk_val _
    bdl _ := Y.bdl _
    ex_nonneg _ := Y.ex_nonneg _
    ex_le _ := (Y.ex_le _).trans k
    exists_ex_le ε p := let ⟨B, h⟩ := Y.exists_ex_le ε p; ⟨v⁻¹ * B, by simpa using h⟩
    defect_nonneg _ _ := Y.defect_nonneg ..
    defect_le _ _ := (Y.defect_le ..).trans k
    ex_near n := (Y.ex_near (n.translate v)).trans_eq (by ring)
    dist_near n := (Y.dist_near (n.translate v)).trans_eq (by ring)
    ht_bound h := (Y.ht_bound ⟨(h.1.translate v).mono (mul_left_comm ..).le, h.2⟩).trans (k' h.1.pos)
    sum_bound S V h m d := (Y.sum_bound S V ⟨(h.1.translate v).mono (mul_left_comm ..).le, h.2⟩ m d).trans (k' h.1.pos)
    ex_congruent m n := (Y.ex_congruent m (n.translate v)).trans_eq (by ring)
    dist_congruent m n := (Y.dist_congruent m (n.translate v)).trans_eq (by ring) }

end Rules

@[simps toRules] def Coordinate.translate (Y : Coordinate W) (v : G) : Coordinate W := ⟨Y.toRules.translate v, fun B => Y.ex_scale (v * B)⟩

end RankTwoForms.Planes

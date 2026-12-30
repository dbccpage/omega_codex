import Gln.GaussianModel.SteinbergForms.TrueCovers.Patching.OpenSubgroups
import Gln.GaussianModel.SteinbergForms.TrueCovers.Patching.Twist
import Gln.GaussianModel.SteinbergForms.TrueCovers.StandardLFunction.Defs
import Gln.GaussianModel.SteinbergForms.Automorphic.Main
import Gln.GaussianModel.LanglandsGroup.TransferCountabilityGerms
import Gln.GaussianModel.FiniteCovers.MainTheoremPart01
import Gln.GaussianModel.FiniteCovers.MainTheoremPart03
import Gln.GaussianModel.Ramanujan.Main

noncomputable section
namespace SteinbergForms.Actual
open GaussianFoundations GaussianFoundations.Integers LanglandsGroupTheory Filter Topology SteinbergForms.Statement
open Automorphic (U)
open GaussianFoundations.Ideles (Place pnorm)
open Maass.Legs (primesAbove eventually_primesAbove)
open SteinbergRankThree.Statement (charAt)

variable {L : Lin} [World L] {Θ : Integers.Theta L} {Z : GaussianFoundations.Flow} {N : Cover Θ Z} {S T : Subgroup Z} {n : ℕ} {f : CuspForm n} {ℓ : Place ℚ}

namespace Patch

def place (p : Nat.Primes) : Place ℚ := Rat.HeightOneSpectrum.primesEquiv.symm p

@[simp] theorem pnorm_place (p) : pnorm (place p) = p := Forms.pnorm_of_mem (Forms.mem_above_rat.2 rfl)

theorem eventually_place {Q : Place ℚ → Prop} : (∀ᶠ p in cofinite, Q (place p)) ↔ ∀ᶠ v in cofinite, Q v := by
  simpa only [Forms.mem_above_rat, forall_eq, place] using eventually_primesAbove (Q := Q)

theorem eventually_split {F : Type} [Field F] [NumberField F] {Λ : Labels N F} {Q : Place F → Λ.group → Prop} (h : ∀ᶠ v in cofinite, ∀ u, Λ.IsFrob v u → Q v u) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ θ : Λ.group, IsFrobenius N p θ → ∃ v, pnorm v = p ∧ Q v θ := by
  filter_upwards [Λ.eventually_prime, eventually_primesAbove.2 h] with p prime h θ f
  obtain ⟨v, m, dvd, u, pow, frob⟩ := prime θ f
  have one := Nat.dvd_one.1 ((dvd 1).1 (by simp))
  obtain rfl : u = θ := Subtype.ext (by rw [pow, one, pow_one])
  exact ⟨v, by rw [pnorm_eq_pow m, one, pow_one], h v m u frob⟩

theorem exists_isPiece {a : Nat.Primes → ℂ} (o : IsOpen (S : Set Z)) {ρ : S →ₜ* U n} (ψ : Z →ₜ* unitary ℂ) (strong : IsStrong ρ)
    (trace : ∀ᶠ p : Nat.Primes in cofinite, ∀ θ : S, IsFrobenius N p θ → (ρ θ).1.trace = ψ θ * a p) : ∃ σ : Z → U n, IsPiece N a S σ := by
  obtain ⟨σ, e⟩ : ∃ σ : Z → U n, ∀ z (m : z ∈ S), (σ z).1 = star (ψ z).1 • (ρ ⟨z, m⟩).1 :=
    ⟨Subtype.val.extend (fun z : S => star (ψ z) • ρ z) 1, fun z m => congrArg Subtype.val (Subtype.val_injective.extend_apply _ _ (⟨z, m⟩ : S))⟩
  have one (z) : star (ψ z).1 * ψ z = 1 := (ψ z).2.1
  refine ⟨σ, o, fun {x y} l r => Subtype.ext ?_, ?_, fun k p M c => strong k p M fun g => ?_, trace.mono fun p t θ m f => ?_⟩
  · rw [Submonoid.coe_mul, e _ l, e _ r, e _ (mul_mem l r), smul_mul_smul, ← Submonoid.coe_mul, ← map_mul, map_mul ψ, Submonoid.coe_mul, star_mul']; rfl
  · exact continuousOn_iff_continuous_domRestrict.2 (continuous_induced_rng.2
      (((ψ.continuous.comp continuous_subtype_val).subtype_val.star.smul ρ.continuous.subtype_val).congr fun z => (e z z.2).symm))
  · have := (c g).smul_right (ψ (g.1 ^ k)).1
    rwa [e _ (pow_mem g.2 k), smul_smul, mul_comm, one, one_smul] at this
  · rw [e θ m, Matrix.trace_smul, t ⟨θ, m⟩ f, smul_eq_mul, ← mul_assoc, one, one_mul]

variable (N S) in
def Splits (q a : ℕ) : Prop := ∀ᶠ p : Nat.Primes in cofinite, p.1 ≡ a [MOD q] → ∀ θ, IsFrobenius N p θ → θ ∈ S

variable [Integers.Large L]

theorem le_of_frobenius (s : IsOpen (S : Set Z)) (t : IsOpen (T : Set Z)) (h : ∀ᶠ p : Nat.Primes in cofinite, ∀ θ : S, IsFrobenius N p θ → θ.1 ∈ T) : S ≤ T := fun z m => by
  obtain ⟨k, y, a, b⟩ := (dense_in_subgroup s h (z := ⟨z, m⟩) ((t.preimage (f := fun y : S => z * y.1⁻¹) (by fun_prop)).mem_nhds (by simp))).exists
  exact (T.mul_mem_cancel_right (inv_mem ((T.mul_mem_cancel_right (T.pow_mem (RayClassTheory.real_mem t 1) k)).1 b))).1 a

variable (world : Equipped L) (abs : IsAbsolute N)
include world abs

theorem exists_residue (q : ℕ) [NeZero q] :
    ∃ κ : Z →* (ZMod q)ˣ, IsOpen (κ.ker : Set Z) ∧ ∀ᶠ p : Nat.Primes in cofinite, ∀ θ, IsFrobenius N p θ → (κ θ).1 = p.1 := by
  obtain ⟨_, inf⟩ := FiniteCoverTheory.Main.setting.infinite N world
  obtain ⟨γ, -, -, near⟩ := FiniteCoverTheory.Main.components world abs inf
  obtain ⟨c, o, val⟩ := Motives.Conductors.exists_cyclotomic q
  refine ⟨c.comp γ.1, o.preimage γ.continuous, ?_⟩
  filter_upwards [near _ (o.mem_nhds (one_mem _)), Nat.Primes.coe_nat_injective.tendsto_cofinite.eventually (Nat.cofinite_eq_atTop ▸ eventually_gt_atTop q)] with p near l θ f
  obtain ⟨σ, f, m⟩ := near θ f
  exact (congrArg _ (c.eq_iff.2 m)).trans ((val p p.2 (Nat.coprime_of_lt_prime (NeZero.ne q) l p.2)).2 σ f)

theorem exists_character (χ) : ∃ ψ : Z →ₜ* unitary ℂ, ∀ᶠ p : Nat.Primes in cofinite, ∀ θ, IsFrobenius N p θ → ψ θ = charAt (place p) χ := by
  obtain ⟨d, ρ, e⟩ := ((Analysis.represents_charAt world χ).absolute abs).2 (Forms.rationalLabels N)
  let π := ρ.comp ⟨Subgroup.topEquiv.symm.toMonoidHom, continuous_id.subtype_mk _⟩
  refine ⟨⟨.mk' (fun z => ⟨_, Matrix.det_of_mem_unitary (π z).2⟩) fun _ _ => Subtype.ext (by simp), π.continuous.subtype_val.matrix_det.subtype_mk _⟩,
    (eventually_split e).mono fun p e θ f => ?_⟩
  obtain ⟨v, k, e⟩ := e ⟨θ, trivial⟩ f
  obtain rfl : v = place p := SteinbergRankThree.Full.injective_pnorm_rat (by simpa)
  exact (Matrix.det_eq_prod_roots_charpoly _).trans (congr(($e).prod).trans (Multiset.prod_singleton _))

variable [HasCovers] (transfer : Transfer) (three : 3 ≤ n) (st : f.Steinberg ℓ)
include transfer three st

theorem exists_pieces : ∃ B, ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ B < p) → ∃ (q : ℕ) (S : Subgroup Z) (ρ : Z → U n),
    S.Normal ∧ IsPiece N (fun p => (f.satake (place p)).sum) S ρ ∧ Splits N S q 1 ∧ ∀ p ∈ P, ¬p ∣ q ∧ Splits N S q p := by
  obtain ⟨B, twist⟩ := exists_twists f (by omega) st
  refine ⟨B, fun P big => ?_⟩
  replace big : ∀ p ∈ insert (pnorm ℓ) P, p.Prime ∧ (p = pnorm ℓ ∨ B < p) :=
    (Finset.forall_mem_insert ..).2 ⟨⟨(SteinbergRankThree.Full.place_rat ℓ).1, .inl rfl⟩, fun p m => (big p m).imp_right .inr⟩
  obtain ⟨χ, M, ne, ω, one, central⟩ := twist _ big
  have := NeZero.mk ne
  obtain ⟨q, F, _, _, _, D, _, _, a, ⟨pres⟩, triv, cop, split⟩ := exists_algebra ω three (fun p m => (big p m).1) (P.mem_insert_self _) one
  have apart (p m) := (big p m).1.coprime_iff_not_dvd.1 (cop p m)
  have : NeZero q := ⟨fun z => apart _ (P.mem_insert_self _) (by simp [z])⟩
  obtain ⟨g, base, st⟩ := transfer n f ℓ χ F D a pres st
  have pull {Q : Place ℚ → Prop} (h : ∀ᶠ v in cofinite, Q v) :
      ∀ᶠ w in cofinite, ∃ v, Q v ∧ pnorm w = pnorm v ^ primeDegree w ∧ ∀ i, g.α w i = (charAt v χ * f.α v i) ^ primeDegree w :=
    eventually_primesAbove.1 <| ((eventually_place.2 h).and (eventually_primesAbove.2 base)).mono fun p e w m =>
      have pow := (pnorm_eq_pow m).trans (congrArg (· ^ _) (pnorm_place p).symm)
      ⟨_, e.1, pow, e.2 w m _ _ pow⟩
  replace st := st <| ((pull central).and triv).mono fun w ⟨⟨v, c, pow, e⟩, t⟩ => by
    rwa [Finset.prod_congr rfl fun i _ => e i, Finset.prod_pow, c, ← map_pow, ← Nat.cast_pow, ← pow]
  have r : g.Ramanujan := (pull ((eventually_charAt χ).and f.eigen)).mono fun w ⟨v, k, _, e⟩ i => by simp [e, k.1, RamanujanBound.Main.ramanujan n ℚ v _ _ f.cusp k.2 i]
  obtain ⟨Λ⟩ := ((Analysis.represents_one (F := F) world).absolute abs).1
  obtain ⟨ρ, eigen, strong⟩ := HasCovers.out Λ world abs a st r
  obtain ⟨ψ, val⟩ := exists_character world abs χ
  obtain ⟨σ, piece⟩ := exists_isPiece (N := N) (a := fun p => (f.satake (place p)).sum) Λ.isOpen ψ strong <| by
    filter_upwards [val, eventually_split ((Eventually.and eigen base).mono fun _ e u f => And.intro (e.1 u f) e.2)] with p val e θ f
    obtain ⟨w, k, roots, e⟩ := e θ f
    rw [Matrix.trace_eq_sum_roots_charpoly, roots, val θ f]
    simp [Eigenform.satake, CuspForm.satake, e (place p) 1 (k.trans ((pow_one _).trans (pnorm_place p)).symm), Finset.mul_sum, -Fin.univ_val_map]
  obtain ⟨κ, o, res⟩ := exists_residue world abs q
  let S := (span (insert (pnorm ℓ) P) q).comap κ
  replace o : IsOpen (S : Set Z) := Subgroup.isOpen_mono (Subgroup.ker_le_comap ..) o
  have splits {a : ℕ} (h : ∀ u, Units.val u = (a : ZMod q) → u ∈ span (insert (pnorm ℓ) P) q) : Splits N S q a :=
    res.mono fun p e k θ f => h _ ((e θ f).trans ((ZMod.natCast_eq_natCast_iff ..).2 k))
  refine ⟨q, S, σ, inferInstance, piece.mono o (le_of_frobenius (N := N) o Λ.isOpen ?_), splits (by simp),
    fun p m => ⟨apart p (P.mem_insert_of_mem m), splits fun u e => Subgroup.subset_closure ⟨p, P.mem_insert_of_mem m, e⟩⟩⟩
  filter_upwards [res, Λ.eventually_prime] with p res prime θ f
  obtain ⟨w, m, dvd, -⟩ := prime θ f
  simpa using (dvd 1).2 (by rw [primeDegree, split p p.2 _ θ.2 (res θ f) w (Maass.Legs.mem_primesAbove.1 m), ArithmeticFunction.cardFactors_apply_prime p.2])

theorem exists_generic : ∀ᶠ p : Nat.Primes in cofinite, ∀ (T : Subgroup Z) (m : ℕ), m ≠ 0 → IsOpen (T : Set Z) → Splits N T m 1 → ∃ (q : ℕ) (S : Subgroup Z) (ρ : Z → U n),
    S.Normal ∧ IsPiece N (fun p => (f.satake (place p)).sum) S ρ ∧ Splits N S q 1 ∧ (∀ z, ∃ s ∈ S, s⁻¹ * z ∈ T) ∧ ¬p.1 ∣ q ∧ Splits N S q p := by
  obtain ⟨B, h⟩ := exists_pieces world abs transfer three st
  filter_upwards [Nat.Primes.coe_nat_injective.tendsto_cofinite.eventually (Nat.cofinite_eq_atTop ▸ eventually_gt_atTop B)] with p l T m ne o splits
  have := NeZero.mk ne
  choose r big prime val using fun u : (ZMod m)ˣ => Nat.forall_exists_prime_gt_and_eq_mod u.isUnit B
  obtain ⟨q, S, ρ, normal, piece, one, all⟩ := h (insert p.1 (.image r .univ))
    ((Finset.forall_mem_insert ..).2 ⟨⟨p.2, l⟩, Finset.forall_mem_image.2 fun u _ => ⟨prime u, big u⟩⟩)
  refine ⟨q, S, ρ, normal, piece, one, fun z => ?_, all _ (Finset.mem_insert_self ..)⟩
  obtain ⟨κ, k, res⟩ := exists_residue world abs m
  have le : κ.ker ≤ T := le_of_frobenius k o <| (res.and splits).mono fun p e θ f =>
    e.2 ((ZMod.natCast_eq_natCast_iff ..).1 (by rw [← e.1 θ f, κ.mem_ker.1 θ.2]; simp)) θ f
  obtain ⟨apart, mem⟩ := all (r (κ z)) (by simp)
  obtain ⟨s, ⟨prime, same⟩, e⟩ := ((Nat.frequently_atTop_prime_and_modEq (q := q * m) (mul_ne_zero (fun z => apart (by simp [z])) ne)
    (.mul_right ((prime _).coprime_iff_not_dvd.2 apart) ((ZMod.isUnit_iff_coprime ..).1 ⟨_, (val _).symm⟩))).and_eventually (eventually_prime (res.and mem))).exists
  have f := isFrobenius_frob N ⟨s, prime⟩
  exact ⟨_, (e prime).2 (same.of_mul_right _) _ f, le (κ.eq_iff.1 (Units.ext
    (((e prime).1 _ f).trans (((ZMod.natCast_eq_natCast_iff ..).2 (same.of_mul_left _)).trans (val _))).symm))⟩

theorem exists_patched : ∃ τ : Z →ₜ* U n, ∀ᶠ p : Nat.Primes in cofinite, ∃ q S, IsPiece N (fun p => (f.satake (place p)).sum) S τ ∧ ¬p.1 ∣ q ∧ Splits N S q p := by
  have : NeZero n := ⟨by omega⟩
  have all := exists_generic world abs transfer three st
  obtain ⟨p, get⟩ := all.exists
  have ne {q} (h : ¬p.1 ∣ q) : q ≠ 0 := fun z => h (by simp [z])
  obtain ⟨q, T, _, -, k, t, -, a, -⟩ := get ⊤ 1 one_ne_zero isOpen_univ (by simp [Splits])
  obtain ⟨r, S, _, _, h, s, top, b, -⟩ := get T q (ne a) k.isOpen t
  obtain ⟨τ, h, k⟩ := h.patch k top
  refine ⟨τ, all.mono fun p get => ?_⟩
  obtain ⟨m, V, _, -, j, -, apart, rest⟩ := get (S ⊓ T) _ (mul_ne_zero (ne a) (ne b)) (h.isOpen.inter k.isOpen)
    ((Eventually.and s t).mono fun _ e c θ f => ⟨e.1 (c.of_mul_left _) θ f, e.2 (c.of_mul_right _) θ f⟩)
  exact ⟨m, V, j.third h k top apart, rest⟩

end Patch

open Patch in
theorem exists_rational [Integers.Large L] [HasCovers] [NoExceptions] (transfer : Transfer) (world : Equipped L) (abs : IsAbsolute N) (Λ : Labels N ℚ) (three : 3 ≤ n)
    (st : f.Steinberg ℓ) : ∃ ρ : Λ.group →ₜ* Matrix.unitaryGroup (Fin n) ℂ, FiniteCoverTheory.Statement.HasEigenvalues Λ ρ f.satake ∧ IsStrong ρ := by
  obtain ⟨τ, all⟩ := exists_patched world abs transfer three st
  let ρ := τ.comp ⟨Λ.group.subtype, continuous_subtype_val⟩
  obtain ⟨_, inf⟩ := FiniteCoverTheory.Main.setting.infinite N world
  obtain ⟨frob, spec⟩ := (FiniteCoverTheory.Main.setting.labels world abs inf ℚ).2 Λ
  obtain ⟨β, eigen⟩ := spec n ρ
  have same := NoExceptions.out f world three (f.eigen.mono fun v => RamanujanBound.Main.ramanujan n ℚ v _ _ f.cusp) ⟨_, _, Λ, _, ρ, eigen⟩ <|
    eventually_place.1 <| all.mono fun p ⟨q, S, h, apart, splits⟩ => ⟨q, by simpa, eventually_place.1 <| by
      filter_upwards [h.trace, splits, eventually_place.2 (frob.and eigen)] with r trace splits ⟨⟨u, k⟩, e⟩ c
      obtain ⟨s, θ, m, f, pow⟩ := k.power
      obtain rfl : r = s := Subtype.ext ((pnorm_place r).symm.trans (Forms.pnorm_of_mem m))
      obtain rfl : u = θ := by rwa [Forms.primeDegree_rat, pow_one] at pow
      rw [← e u k, ← Matrix.trace_eq_sum_roots_charpoly]
      exact (trace u (splits (by simpa using c) u f) f).symm⟩
  obtain ⟨_, _, _, h, -⟩ := all.exists
  obtain ⟨j, pos, mem⟩ := exists_pow_mem Λ.isOpen
  exact ⟨ρ, (Eventually.and eigen same).mono fun v e => e.2 ▸ e.1, fun k p M c => h.strong _ (mul_pos pos p) M fun z => pow_mul z j k ▸ c ⟨_, mem z⟩⟩

end SteinbergForms.Actual

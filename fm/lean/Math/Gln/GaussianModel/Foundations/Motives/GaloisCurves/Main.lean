import Gln.GaussianModel.Foundations.Motives.GaloisCurves.Energy
import Gln.GaussianModel.Foundations.Motives.GaloisCurves.ThetaCode
import Gln.GaussianModel.Foundations.Statement.GaloisExtensions

noncomputable section
namespace GaussianFoundations.Motives
open Filter Set Integers Galois Places MeasureTheory GaloisCurveConstruction

namespace GaloisCurveConstruction
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {Θ : Integers.Theta L}

theorem Inside.periods_eq {N : Cover Θ Z} {D} {C : FullCurve D Z} (i : Inside N.act (.ofHom (.id Z)) C)
    (h : ∀ p, ∀ᵐ v ∂placesOver D p, C.frob (p, v) ∈ N.act.periods v) (p) (g : p ∈ C.good) :
    ∀ᵐ v ∂placesOver D p, N.act.periods v = Subgroup.zpowers (C.frob (p, v)) := by
  filter_upwards [h p, C.apart_all p g] with v h s
  let H : Subgroup Z := ⟨⟨⟨N.act.periods v, fun a b ι _ B m => (N.act.val_mul b m _).trans (a ι B m)⟩, fun _ _ _ m => by rw [N.act.one_apply m]⟩,
    fun {u} a ι _ B m => by simpa [m] using (N.act.val_mul a m u⁻¹).symm⟩
  refine subset_antisymm (fun u m => ⟨⌊Z.pos u / Real.log p⌋, (mul_inv_eq_one.1 ?_).symm⟩) (Subgroup.zpowers_le (H := H).2 h)
  refine Separates.eq_one s C.rk_K ?_ fun w ψ o l =>
    (congrArg (val v ·) (i.act _ o l).symm).trans (H.mul_mem m (H.inv_mem (H.zpow_mem h _)) _ _ (i.mem ..))
  rw [Z.pos_mul, Z.pos_inv, Z.pos_zpow, C.pos_frob, ← sub_eq_add_neg, abs_of_nonneg (Int.sub_floor_div_mul_nonneg _ (log_prime_pos p))]
  exact Int.sub_floor_div_mul_lt _ (log_prime_pos p)

theorem belongsTo {N : Cover Θ Z} {C : FullCurve Θ.primes Z} (i : Inside N.act (.ofHom (.id Z)) C)
    (h : ∀ p, ∀ᵐ v ∂placesOver Θ.primes p, C.frob (p, v) ∈ N.act.periods v) : C.BelongsTo N := ⟨i.mem, i.act, i.periods_eq h⟩

structure Energies (Θ : Integers.Theta L) (F : Frobenii Θ.primes) (E : ∀ ⦃Z⦄, Cover Θ Z → (Z → ℝ) → ENNReal) : Prop where
  pull {Z Z' : Flow} {M : Cover Θ Z} {N : Cover Θ Z'} {q ψ} : Z'.Lie → Restricts M N q → Rules.IsOpenProfile ψ → E M (ψ ∘ q) = E N ψ
  curve {Z : Flow} (N : Cover Θ Z) : Z.Lie → ∃ c : FullCurve Θ.primes Z, c.BelongsTo N ∧ c.energy = E N ∧
    ∀ p, (∀ᵐ v ∂placesOver Θ.primes p, ∀ u ∈ N.act.periods v, Z.pos u = 0 → u = 1) → p ∈ c.good
  tower : ∃ (Z : Flow) (M : Cover Θ Z) (T : Tower F M.act), ∀ {Z' : Flow} {N : Cover Θ Z'} {q} (h), Restricts M N q →
    (T.curve q h).BelongsTo N ∧ ∀ ψ, Rules.IsOpenProfile ψ → (T.curve q h).energy ψ = E N ψ

end GaloisCurveConstruction

structure Supplies {L : Lin} [World L] [Sheaves L] [Places L] (Θ : Integers.Theta L) (F : Frobenii Θ.primes) : Prop where
  curves {Z : Flow} (N : Cover Θ Z) : Z.Lie → ∃ c : FullCurve Θ.primes Z, c.BelongsTo N
  composita (Z : ℕ → Flow) (N : ∀ i, Cover Θ (Z i)) : ∃ (Z' : Flow) (M : Cover Θ Z'), HasTower F M ∧ ∀ i, (N i).field ≤ M.field
  countable {Ω : SubField L} {ι α : Type} [Finite ι] [Countable α] {X : α → L.Sub ι} : IsClosure Θ.field Ω → (∀ a, Ω (X a)) →
    ∃ (Z : Flow) (M : Cover Θ Z), HasTower F M ∧ ∀ a, M.field (X a)
  energies : ∃ E, Energies Θ F E
  spread : Spread Θ Θ.primes

theorem exists_supplies [NumberFields] [AllCrossings] : ∃ (L : Lin) (_ : World L) (_ : Sheaves L) (_ : Places L) (Θ : Integers.Theta L) (F : Frobenii Θ.primes),
    Integers.Large L ∧ HasReadings L ∧ Supplies Θ F := by
  obtain ⟨L₀, _, Θ₀, swaps, h⟩ := NumberFields.out
  obtain ⟨L, _, _, _, φ, D, large, _, s⟩ := exists_spread Θ₀ swaps
  obtain ⟨readings, M₀, t⟩ := h L φ
  generalize Θ₀.map φ.weak = Θ at s M₀ t
  choose L' _ _ _ R using fun Z (N : Cover Θ Z) => CoversAreCurves.out N
  replace R Z N := (R Z N).some
  have curves {Z : Flow} (N : Cover Θ Z) (lie : Z.Lie) : ∃ C : FullCurve D Z, Inside N.act (.ofHom (.id Z)) C ∧
      (∀ p, ∀ᵐ v ∂placesOver D p, C.frob (p, v) ∈ N.act.periods v) ∧ C.energy = (R Z N).curve.energy ∧
      ∀ p, (∀ᵐ v ∂placesOver D p, ∀ u ∈ N.act.periods v, Z.pos u = 0 → u = 1) → p ∈ C.good := by
    obtain ⟨θ⟩ := s.nonempty_choice N
    obtain ⟨C, i, e, -, energy, good⟩ := s.exists_curve (R Z N) θ (.ofHom (.id Z)) lie
    exact ⟨C, i, by rw [e]; exact θ.period, funext energy, fun p h => (good p).2 (ae_stab _ 0 isClosed_singleton h)⟩
  have pull {Z Z' : Flow} {M : Cover Θ Z} {N : Cover Θ Z'} {q ψ} {L' : Lin} [World L'] [Sheaves L'] [Places L'] (R' : Realisation M L') (lie : Z'.Lie)
      (r : Restricts M N q) (o : Rules.IsOpenProfile ψ) : R'.curve.energy (ψ ∘ q) = (R Z' N).curve.energy ψ :=
    let ⟨_, i, h, _⟩ := curves N lie; s.energy_eq R' r (i.periods_eq h) _ o
  obtain ⟨C, i, -⟩ := curves Θ.cover Flow.line.lie
  obtain ⟨F, tower⟩ := s.exists_tower t
  have same := i.sameField
  have towers {Z : Flow} (M : Cover (bandTheta C) Z) (le : M₀.field ≤ M.field) : ∃ T : Tower F M.act, ∀ {Z' : Flow} {N : Cover (bandTheta C) Z'} {q} (h),
      Restricts M N q → (T.curve q h).BelongsTo N ∧ ∀ ψ, Rules.IsOpenProfile ψ → (T.curve q h).energy ψ = (R Z' (same.symm.cover N)).curve.energy ψ := by
    obtain ⟨T, ⟨_, _, _, _, R', e⟩, per⟩ := tower (same.symm.cover M) le
    refine ⟨T, fun {Y N q} lie r => ⟨?_, fun ψ o => (T.energy_curve q lie o).trans (e ▸ pull R' lie ⟨r.1, r.2⟩ o)⟩⟩
    have mem w ψ : N.field ((T.curve q lie).K w ψ) := r.mem.2 ⟨T.mem_K q lie w ψ, per.2 q lie w ψ⟩
    exact belongsTo ⟨mem, q.surjective.forall.2 fun u _ _ o m => (r.act (mem ..) u).trans (T.act_K q lie u o m)⟩
      fun p => (per.1 p).mono fun v h => T.frob_curve q lie _ ▸ r.period h
  have composita (Z : ℕ → Flow) (N : ∀ i, Cover (bandTheta C) (Z i)) : ∃ (Z' : Flow) (M : Cover (bandTheta C) Z'), HasTower F M ∧ ∀ i, (N i).field ≤ M.field := by
    obtain ⟨Z', M, le⟩ := GaloisCurveConstruction.exists_compositum (Z := fun i : Option ℕ => i.elim (.prod GalQ) Z) (Option.rec (same.cover M₀) N)
    obtain ⟨T, h⟩ := towers M (le none)
    exact ⟨Z', M, ⟨T, fun Y q lie => (exists_quotient M q).imp fun N r => ⟨(h lie r).1, fun _ _ _ => ⟨r.mem, r.act⟩⟩⟩, fun i => le (some i)⟩
  refine ⟨L, _, _, _, bandTheta C, F, large, readings, fun N lie => (curves (same.symm.cover N) lie).imp fun _ h => belongsTo h.1 h.2.1, composita, fun c m => ?_,
    ⟨fun Z N => (R Z (same.symm.cover N)).curve.energy, fun lie r => pull _ lie ⟨r.1, r.2⟩,
      fun N lie => (curves (same.symm.cover N) lie).imp fun _ h => ⟨belongsTo h.1 h.2.1, h.2.2⟩, _, _, towers (same.cover M₀) le_rfl⟩, fun p ε e => ?_⟩
  swap
  · obtain ⟨X, Y, x, y, act, s⟩ := s p ε e
    have k u {B : L.Sub Unit} (m : Θ.field B) := (same.symm.cover (bandTheta C).cover).apply_eq Θ.cover.toAbove (u := u) (u' := u) rfl m
    exact ⟨X, Y, same.field.ge x, same.field.ge y, fun u => ⟨(k u x).trans (act u).1, (k u y).trans (act u).2⟩, s⟩
  obtain ⟨G, _, _, _, _, _, ⟨E⟩⟩ := c.1
  obtain ⟨Z, N, -, m⟩ := exists_cover_mem (bandTheta C).cover.toAbove E m
  obtain ⟨Z', M, t, le⟩ := composita _ fun _ => N
  exact ⟨Z', M, t, fun a => le 0 (m a)⟩

end GaussianFoundations.Motives

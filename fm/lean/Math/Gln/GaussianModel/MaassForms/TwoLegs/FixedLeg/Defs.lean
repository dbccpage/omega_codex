import Gln.GaussianModel.Foundations.Integers.Basic
import Gln.GaussianModel.Foundations.Fibres.Point
import Gln.GaussianModel.Foundations.Zeros.Defs

noncomputable section
namespace Maass.Legs
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Filter Topology

variable {L Ω Ω' : Lin} [World L] [Tensor Ω] [Tensor Ω'] {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z} {ι : Type} [Finite ι] {u : Z} {ℓ : ℝ}

abbrev CoverPoint (N : Cover Θ Z) (Ω : Lin) [Tensor Ω] := GaussianFoundations.PPoint Neutral N.field.toClass Ω

namespace CoverPoint
variable (x : CoverPoint N Ω)

def periods : Subgroup Z where
  carrier := {u | ∀ (ι : Type) [Finite ι] (X : L.Sub ι), N.field X → x (N.act u X) = x X}
  one_mem' _ _ _ m := by rw [N.act.one_apply m]
  mul_mem' h h' _ _ X m := by rw [N.act.mul_apply _ _ m, h' _ _ (N.act.mem _ m), h _ _ m]
  inv_mem' {u} h _ _ X m := by rw [← h _ _ (N.act.mem u⁻¹ m), N.act.apply_apply _ _ m, inv_mul_cancel, N.act.one_apply m]

theorem mem_periods : u ∈ x.periods ↔ ∀ (ι : Type) [Finite ι] (X : L.Sub ι), N.field X → x (N.act u X) = x X := .rfl

def Unramified : Prop := ∀ u ∈ x.periods, Z.pos u = 0 → u = 1

theorem unramified_line {N : Cover Θ .line} (x : CoverPoint N Ω) : x.Unramified := fun _ _ h => Flow.line.ext h

theorem isClosed_periods : IsClosed (x.periods : Set Z) := isClosed_of_closure_subset fun _ h ι _ X m =>
  closure_minimal (fun _ (h : _ ∈ x.periods) => h ι X m) (isClosed_eq (x.continuous (N.act.mem · m) (N.act.continuous m)) continuous_const) h

variable (N) in
def place [Sheaves L] [Places L] (v : L.Place) : CoverPoint N (Places.Fib v) :=
  ⟨fun X => Places.val v X, N.act.constants_le, by simp, fun _ _ => (Places.val v).le_comap, fun g _ _ => Places.val_perm v g _, fun f _ => Places.val_map v f⟩

end CoverPoint

class ConstantOrbits : Prop where
  prime {L Ω : Lin} [World L] [Integers.Large L] [Tensor Ω] {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z} (x : CoverPoint N Ω) {ℓ} :
    Z.HasLength x.periods ℓ → ∃ p : ℕ, p.Prime ∧ ℓ = Real.log p
  const {L Ω : Lin} [World L] [Integers.Large L] [Tensor Ω] {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z} (x : CoverPoint N Ω) {ℓ}
    {ι : Type} [Finite ι] {X : L.Sub ι} : Z.HasLength x.periods ℓ → x.Unramified → N.field X → ∃ C, Neutral C ∧ x X = x C
  meet {L Ω Ω' : Lin} [World L] [Integers.Large L] [Tensor Ω] [Tensor Ω'] {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z}
    (x : CoverPoint N Ω) (x' : CoverPoint N Ω') {ℓ} : Z.HasLength x.periods ℓ → x.Unramified → Z.HasLength x'.periods ℓ →
      ∃ g, ∀ (ι : Type) [Finite ι] (X : L.Sub ι), N.field X → ∃ C, Neutral C ∧ x (N.act g X) = x C ∧ x' X = x' C

theorem length_cases {H : Subgroup Z} (c : IsClosed (H : Set Z)) : (∀ u ∈ H, Z.pos u = 0) ∨ (∃ ℓ, Z.HasLength H ℓ) ∨ ∀ t, ∃ u ∈ H, Z.pos u = t := by
  let P : AddSubgroup ℝ := ⟨⟨⟨Z.pos '' H, fun ⟨a, m, e⟩ ⟨b, n, f⟩ => ⟨a * b, H.mul_mem m n, by simp [e, f]⟩⟩, 1, H.one_mem, by simp⟩,
    fun ⟨a, m, e⟩ => ⟨a⁻¹, H.inv_mem m, by simp [e]⟩⟩
  obtain d | ⟨a, e⟩ := P.dense_or_cyclic
  · exact .inr (.inr fun t => (Z.isProperMap_pos.isClosedMap _ c).closure_subset (d t))
  rw [← AddSubgroup.zmultiples_eq_closure, ← zmultiples_abs] at e
  have dvd u (m : u ∈ H) : ∃ n : ℤ, Z.pos u = n * |a| := (e.le ⟨u, m, rfl⟩).imp fun n h => by simpa using h.symm
  obtain z | z := (abs_nonneg a).eq_or_lt
  exacts [.inl fun u m => by simpa [← z] using dvd u m, .inr (.inl ⟨_, z, e.ge (AddSubgroup.mem_zmultiples _), dvd⟩)]

namespace CoverPoint
variable [ConstantOrbits] [Integers.Large L] (x : CoverPoint N Ω)

theorem hasLength {p : ℕ} (prime : p.Prime) (m : u ∈ x.periods) (e : Z.pos u = Real.log p) (h : ¬∀ t, ∃ u ∈ x.periods, Z.pos u = t) :
    Z.HasLength x.periods (Real.log p) := by
  have pos : 0 < Real.log p := Real.log_pos (mod_cast prime.one_lt)
  obtain ⟨ℓ, l⟩ := ((length_cases x.isClosed_periods).resolve_left fun z => by linarith [z u m]).resolve_right h
  obtain ⟨q, hq, rfl⟩ := ConstantOrbits.prime x l
  obtain ⟨n, d⟩ := l.dvd u m
  lift n to ℕ using Int.cast_nonneg_iff.1 (nonneg_of_mul_nonneg_left (d ▸ e ▸ pos.le) l.pos)
  have : (p : ℝ) = q ^ n := Real.log_injOn_pos (by simp [prime.pos]) (by simp [hq.pos]) (by simp [← e, d])
  rwa [(Nat.prime_dvd_prime_iff_eq prime hq).1 (prime.dvd_of_dvd_pow (n := n) (dvd_of_eq (mod_cast this)))]

theorem exists_conj (x' : CoverPoint N Ω') (l : Z.HasLength x.periods ℓ) (n : x.Unramified) (l' : Z.HasLength x'.periods ℓ) :
    ∃ g, ∀ u, u ∈ x.periods ↔ g * u * g⁻¹ ∈ x'.periods := by
  obtain ⟨g, h⟩ := ConstantOrbits.meet x x' l n l'
  have key {ι : Type} [Finite ι] {X : L.Sub ι} (m : N.field X) (a b) : x (N.act (a * g) X) = x (N.act (b * g) X) ↔ x' (N.act a X) = x' (N.act b X) := by
    obtain ⟨C, c, e, e'⟩ := h _ _ (N.act.mem a m); obtain ⟨D, d, f, f'⟩ := h _ _ (N.act.mem b m)
    rw [N.act.mul_apply _ _ m, N.act.mul_apply _ _ m, e, e', f, f']
    exact (x.const.eq_iff c d).trans (x'.const.eq_iff c d).symm
  refine ⟨g, fun u => ⟨fun p ι _ X m => ?_, fun p ι _ X m => ?_⟩⟩
  · simpa [N.act.one_apply m] using (key m (g * u * g⁻¹) 1).1 (by simpa [m] using p _ _ (N.act.mem g m))
  · simpa [N.act.one_apply m] using (key m (u * g⁻¹) g⁻¹).2 (by simpa [m, mul_assoc] using p _ _ (N.act.mem g⁻¹ m))

end CoverPoint
end Maass.Legs

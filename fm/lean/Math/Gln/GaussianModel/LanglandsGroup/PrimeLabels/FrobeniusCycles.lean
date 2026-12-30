import Gln.GaussianModel.LanglandsGroup.PrimeLabels.Defs
import Gln.GaussianModel.LanglandsGroup.Group.Main
import Gln.GaussianModel.Foundations.Ideles.Main
import Gln.GaussianModel.RankTwo.Automorphic.Covers.WeilGroup.FrobeniusChoice

namespace LanglandsGroupTheory
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Filter Topology
open GaussianFoundations.Ideles (Place pnorm primeClass)
open Maass.Legs (primesAbove eventually_primesAbove)
open Automorphic.Tower (Through)

variable {L : Lin} [World L] {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z} {E : Type} [Field E] [NumberField E] {𝔭 𝔮 : Place E}
  {p q : Nat.Primes} {θ x : Z} {H : Type} [Group H] [TopologicalSpace H]

theorem primeDegree_pos (𝔭 : Place E) : 0 < primeDegree 𝔭 := Automorphic.Tower.degree_pos 𝔭

theorem pnorm_eq_pow (m : 𝔭 ∈ primesAbove E p) : pnorm 𝔭 = p.1 ^ primeDegree 𝔭 := Automorphic.Tower.pnorm_eq_pow m

theorem eq_of_primesAbove (m : 𝔭 ∈ primesAbove E p) (n : 𝔭 ∈ primesAbove E q) : p = q :=
  Subtype.ext <| (Nat.prime_dvd_prime_iff_eq p.2 q.2).1 <| p.2.dvd_of_dvd_pow (n := primeDegree 𝔭) <| by
    rw [← pnorm_eq_pow n, pnorm_eq_pow m]; exact dvd_pow_self _ (primeDegree_pos 𝔭).ne'

variable (E) in
noncomputable abbrev classFlow : Flow := Ideles.quotient (Ideles.U E 1) Ideles.isCompact_U.isClosed fun _ => Ideles.pos_of_U

noncomputable def toClassFlow : IdeleClasses E →ₜ* classFlow E :=
  ⟨QuotientGroup.lift _ (Ideles.toQuotient _ _ _).map.toMonoidHom fun _ m => Ideles.toQuotient_eq_one.2 m,
    continuous_quot_lift _ (Ideles.toQuotient _ _ _).map.continuous⟩

theorem injective_toClassFlow : Function.Injective (toClassFlow (E := E)) :=
  (injective_iff_map_eq_one _).2 <| QuotientGroup.mk_surjective.forall.2 fun _ e => (QuotientGroup.eq_one_iff _).2 (Ideles.toQuotient_eq_one.1 e)

theorem pos_toClassFlow (𝔭 : Place E) : (classFlow E).pos (toClassFlow (primeClass 𝔭 : IdeleClasses E)) = Real.log (pnorm 𝔭) :=
  ((Ideles.toQuotient _ _ _).pos_map _).trans (Ideles.pos_primeClass 𝔭)

theorem lie_ideleClasses : NoSmallSubgroups (IdeleClasses E) :=
  noSmallSubgroups_of_injective _ injective_toClassFlow (Ideles.lie_quotient one_ne_zero le_rfl)

theorem eq_of_pow_eq {m n : ℕ} (pos : 0 < m) (e : (primeClass 𝔭 : IdeleClasses E) ^ m = (primeClass 𝔮 : IdeleClasses E) ^ n) : 𝔭 = 𝔮 ∧ m = n := by
  obtain rfl : 𝔭 = 𝔮 := by_contra fun ne => pos.ne' <| mod_cast
    (Ideles.independent (N := 1) ne (m := m) (n := n) (QuotientGroup.eq_iff_div_mem.1 (by simpa using e))).1
  have := congr((classFlow E).pos (toClassFlow $e))
  simp only [map_pow, Flow.pos_pow, pos_toClassFlow] at this
  exact ⟨rfl, Nat.cast_injective (mul_right_cancel₀ (Real.log_pos (Nat.one_lt_cast.2 (Ideles.one_lt_pnorm 𝔭))).ne' this)⟩

def Takes {S : Subgroup Z} {X : Type} (φ : S → X) (z : Z) (c : X) : Prop := ∃ u : S, u = z ∧ φ u = c

section
variable {S : Subgroup Z} {X : Type} {φ : S → X} {z z' : Z} {c c' : X}

theorem takes_iff : Takes φ z c ↔ ∃ h : z ∈ S, φ ⟨z, h⟩ = c := ⟨by rintro ⟨u, rfl, e⟩; exact ⟨u.2, e⟩, fun ⟨h, e⟩ => ⟨_, rfl, e⟩⟩

theorem Takes.mem (h : Takes φ z c) : z ∈ S := (takes_iff.1 h).1

theorem Takes.unique (h : Takes φ z c) (k : Takes φ z c') : c = c' := (takes_iff.1 h).2.symm.trans (takes_iff.1 k).2

theorem Takes.pow {ρ : S →ₜ* H} {c} (h : Takes ρ z c) (n : ℕ) : Takes ρ (z ^ n) (c ^ n) := by
  obtain ⟨u, rfl, rfl⟩ := h; exact ⟨u ^ n, rfl, map_pow ..⟩

theorem Takes.conj {ρ : S →ₜ* IdeleClasses E} {c} (h : Takes ρ z c) (m : x ∈ S) : Takes ρ (x * z * x⁻¹) c := by
  obtain ⟨u, rfl, rfl⟩ := h; exact ⟨⟨x, m⟩ * u * ⟨x, m⟩⁻¹, rfl, by rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm]⟩

theorem Takes.through {Y : Type} [Group Y] {π : Z →* Y} (h : Takes φ z c) (t : Through π φ) (e : π z = π z') : Takes φ z' c := by
  obtain ⟨u, rfl, rfl⟩ := h; exact takes_iff.2 (t u z' e)

theorem exists_through {H' : Type} [Group H'] [TopologicalSpace H'] (o : IsOpen (S : Set Z)) (ρ : S →ₜ* H) (σ : S →ₜ* H')
    (l : NoSmallSubgroups H) (l' : NoSmallSubgroups H') : ∃ (Y : Flow) (π : Z →ₜ* Y), Y.Lie ∧ Through (π : Z →* Y) ρ ∧ Through (π : Z →* Y) σ := by
  obtain ⟨V, v, h⟩ := Automorphic.Tower.exists_through o ρ l
  obtain ⟨W, w, k⟩ := Automorphic.Tower.exists_through o σ l'
  obtain ⟨Y, π, lie, small⟩ := exists_lie_hom (inter_mem v w)
  exact ⟨Y, π.1, lie, h _ fun g e => (small g e).1, k _ fun g e => (small g e).2⟩

end

namespace Labels
variable (Λ : Labels N E)

structure IsCycleOfPrime (𝔭 : Place E) (θ : Z) : Prop where
  mem_iff (k : ℕ) : θ ^ k ∈ Λ.group ↔ primeDegree 𝔭 ∣ k
  takes : Takes Λ.cls (θ ^ primeDegree 𝔭) (primeClass 𝔭)

structure Good (p : Nat.Primes) : Prop where
  prime {θ : Z} : IsFrobenius N p θ → ∃ 𝔭 ∈ primesAbove E p, Λ.IsCycleOfPrime 𝔭 θ
  cycle {θ : Z} : IsFrobenius N p θ → ∀ 𝔭 ∈ primesAbove E p, ∃ x, Λ.IsCycleOfPrime 𝔭 (x * θ * x⁻¹)
  unique {θ : Z} {𝔭 : Place E} {x : Z} : IsFrobenius N p θ → Λ.IsCycleOfPrime 𝔭 θ → Λ.IsCycleOfPrime 𝔭 (x * θ * x⁻¹) → ∃ j : ℤ, x * θ ^ j ∈ Λ.group

variable {Λ} {u : Λ.group}

theorem IsCycleOfPrime.conj (h : Λ.IsCycleOfPrime 𝔭 θ) (m : x ∈ Λ.group) : Λ.IsCycleOfPrime 𝔭 (x * θ * x⁻¹) :=
  ⟨fun k => by rw [conj_pow, mul_mem_cancel_right (inv_mem m), mul_mem_cancel_left m, h.mem_iff], by rw [conj_pow]; exact h.takes.conj m⟩

theorem IsCycleOfPrime.through {Y : Type} [Group Y] {π : Z →* Y} (h : Λ.IsCycleOfPrime 𝔭 θ) (t : Through π Λ.cls) (e : π θ = π x) : Λ.IsCycleOfPrime 𝔭 x :=
  ⟨fun k => .trans ⟨fun m => (t ⟨_, m⟩ _ (by simp [e])).1, fun m => (t ⟨_, m⟩ _ (by simp [e])).1⟩ (h.mem_iff k), h.takes.through t (by simp [e])⟩

theorem IsCycleOfPrime.eq_of_takes (h : Λ.IsCycleOfPrime 𝔭 θ) {m n : ℕ} (pos : 0 < m) (k : Takes Λ.cls (θ ^ m) ((primeClass 𝔮 : IdeleClasses E) ^ n)) : 𝔭 = 𝔮 :=
  (eq_of_pow_eq pos (n := n * primeDegree 𝔭) <| (h.takes.pow m).unique (by rw [pow_right_comm, pow_mul]; exact k.pow _)).1

theorem IsCycleOfPrime.unique (h : Λ.IsCycleOfPrime 𝔭 θ) (k : Λ.IsCycleOfPrime 𝔮 θ) : 𝔭 = 𝔮 := h.eq_of_takes (primeDegree_pos 𝔮) (n := 1) (by simpa using k.takes)

variable (Λ) in
theorem eventually_good : ∀ᶠ p in cofinite, Λ.Good p := Λ.cycles.mono fun p h => by
  replace h {θ} (f : IsFrobenius N p θ) : ∃ g : primesAbove E p → Z, (∀ 𝔭, Λ.IsCycleOfPrime 𝔭.1 ((g 𝔭)⁻¹ * θ * g 𝔭)) ∧
      ∀ x, ∃ (𝔭 : _) (j : ℕ), x * (θ ^ j * g 𝔭) ∈ Λ.group ∧ Λ.IsCycleOfPrime 𝔭.1 (x * θ * x⁻¹) := by
    obtain ⟨g, b, t⟩ := h θ f
    have pow (𝔭) (k : ℕ) : ((g 𝔭)⁻¹ * θ * g 𝔭) ^ k = (g 𝔭)⁻¹ * θ ^ k * g 𝔭 := by simpa using conj_pow (a := (g 𝔭)⁻¹) (b := θ) (i := k)
    replace t (𝔭) : Takes Λ.cls (((g 𝔭)⁻¹ * θ * g 𝔭) ^ primeDegree 𝔭.1) (primeClass 𝔭.1) := pow 𝔭 _ ▸ t 𝔭
    have names (𝔭) : Λ.IsCycleOfPrime 𝔭.1 ((g 𝔭)⁻¹ * θ * g 𝔭) := by
      refine ⟨fun k => ⟨fun m => Nat.dvd_of_mod_eq_zero ?_, by rintro ⟨j, rfl⟩; rw [pow_mul]; exact pow_mem (t 𝔭).mem j⟩, t 𝔭⟩
      rw [← Nat.mod_add_div k (primeDegree 𝔭.1), pow_add, pow_mul, mul_mem_cancel_right (pow_mem (t 𝔭).mem _), pow] at m
      exact congr(($(b.1 (a₁ := ⟨𝔭, 0, primeDegree_pos _⟩) (a₂ := ⟨𝔭, k % _, Nat.mod_lt _ (primeDegree_pos _)⟩)
        (QuotientGroup.eq.2 (by simpa [mul_assoc] using m)))).2.1).symm
    refine ⟨g, names, fun x => ?_⟩
    obtain ⟨⟨𝔭, j⟩, e⟩ := b.2 ↑x⁻¹
    have m : x * (θ ^ j.1 * g 𝔭) ∈ Λ.group := by simpa using QuotientGroup.eq.1 e.symm
    exact ⟨𝔭, j, m, by convert (names 𝔭).conj m using 1; group⟩
  refine ⟨fun f => ?_, fun f 𝔭 m => ?_, fun {θ 𝔭 x} f a b => ?_⟩ <;> obtain ⟨g, names, all⟩ := h f
  · obtain ⟨𝔭, _, -, n⟩ := all 1; exact ⟨_, 𝔭.2, by simpa using n⟩
  · exact ⟨(g ⟨𝔭, m⟩)⁻¹, by simpa using names ⟨𝔭, m⟩⟩
  obtain ⟨𝔮, i, m, n⟩ := all 1
  obtain ⟨𝔯, j, m', n'⟩ := all x
  obtain rfl : 𝔮 = 𝔯 := Subtype.ext ((a.unique (by simpa using n)).symm.trans (b.unique n'))
  exact ⟨j - i, by convert mul_mem m' (inv_mem m) using 1; group⟩

theorem Good.mem_iff (h : Λ.Good p) (f : IsFrobenius N p θ) (m : θ ∈ Λ.group) (n : Λ.IsCycleOfPrime 𝔭 θ) : x ∈ Λ.group ↔ Λ.IsCycleOfPrime 𝔭 (x * θ * x⁻¹) :=
  ⟨n.conj, fun k => (h.unique f n k).elim fun j => (mul_mem_cancel_right (zpow_mem m j)).1⟩

theorem IsFrob.pos (h : Λ.IsFrob 𝔭 u) : Z.pos u = Real.log (pnorm 𝔭) := by
  obtain ⟨p, θ, m, f, e⟩ := h.power; simp [e, f.pos, pnorm_eq_pow m]

theorem IsFrob.conj (h : Λ.IsFrob 𝔭 u) (g) : Λ.IsFrob 𝔭 (g * u * g⁻¹) :=
  have ⟨p, θ, m, f, e⟩ := h.power
  ⟨by rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm, h.cls], p, _, m, f.conj g, by simp [e]⟩

theorem Good.isFrob_iff (h : Λ.Good p) (m : 𝔭 ∈ primesAbove E p) : Λ.IsFrob 𝔭 u ↔ ∃ θ, IsFrobenius N p θ ∧ Λ.IsCycleOfPrime 𝔭 θ ∧ u = θ ^ primeDegree 𝔭 := by
  refine ⟨fun ⟨c, q, θ, n, f, e⟩ => ?_, fun ⟨θ, f, n, e⟩ => ⟨Takes.unique ⟨u, e, rfl⟩ n.takes, p, θ, m, f, e⟩⟩
  obtain rfl := eq_of_primesAbove m n
  obtain ⟨𝔮, -, k⟩ := h.prime f
  exact ⟨θ, f, k.eq_of_takes (primeDegree_pos 𝔭) (n := 1) ⟨u, e, c.trans (pow_one _).symm⟩ ▸ k, e⟩

variable (Λ)

theorem eventually_prime : ∀ᶠ p in cofinite, ∀ θ, IsFrobenius N p θ → ∃ 𝔭 ∈ primesAbove E p,
    (∀ k : ℕ, θ ^ k ∈ Λ.group ↔ primeDegree 𝔭 ∣ k) ∧ ∃ u : Λ.group, u = θ ^ primeDegree 𝔭 ∧ Λ.IsFrob 𝔭 u :=
  Λ.eventually_good.mono fun _ h θ f =>
    have ⟨𝔭, m, n⟩ := h.prime f; ⟨𝔭, m, n.mem_iff, ⟨_, n.takes.mem⟩, rfl, (h.isFrob_iff m).2 ⟨θ, f, n, rfl⟩⟩

variable [Integers.Large L]

theorem eventually_exists : ∀ᶠ 𝔭 in cofinite, ∃ u, Λ.IsFrob 𝔭 u := eventually_primesAbove.1 <| Λ.eventually_good.mono fun p h 𝔭 m =>
  have ⟨x, n⟩ := h.cycle (isFrobenius_frob N p) 𝔭 m; ⟨⟨_, n.takes.mem⟩, (h.isFrob_iff m).2 ⟨_, (isFrobenius_frob N p).conj x, n, rfl⟩⟩

theorem eventually_conj (ρ : Λ.group →ₜ* H) (lie : NoSmallSubgroups H) :
    ∀ᶠ 𝔭 in cofinite, ∀ u u', Λ.IsFrob 𝔭 u → Λ.IsFrob 𝔭 u' → ∃ g, ρ u' = ρ (g * u * g⁻¹) := by
  obtain ⟨Y, π, l, a, b⟩ := exists_through Λ.isOpen Λ.cls ρ lie_ideleClasses lie
  refine eventually_primesAbove.1 ?_
  filter_upwards [Λ.eventually_good, LanglandsGroupTheory.eventually_conj N π l] with p good conj 𝔭 m u u' h h'
  obtain ⟨θ, f, n, e⟩ := (good.isFrob_iff m).1 h
  obtain ⟨θ', f', n', e'⟩ := (good.isFrob_iff m).1 h'
  obtain ⟨x, c⟩ := conj θ θ' f f'
  obtain ⟨j, k⟩ := good.unique f n (n'.through a c)
  refine ⟨⟨_, k⟩, (b u' _ ?_).2.symm⟩
  show π u' = π (x * θ ^ j * u * (x * θ ^ j)⁻¹)
  rw [e', map_pow, c, ← map_pow, e, conj_pow]; congr 1; group

end Labels

end LanglandsGroupTheory

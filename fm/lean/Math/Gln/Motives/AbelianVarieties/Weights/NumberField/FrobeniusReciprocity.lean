import Gln.Motives.Weights.Statement
import Gln.Motives.AbelianVarieties.ArithmeticSquare.Galois.CharacterCoefficient

noncomputable section
namespace Weights.Field
open Weights.Statement Motives.Galois Function

variable {k G H V : Type} [Field k] [Group G] [Group H] [AddCommGroup V] [Module k V]
  {φ : H →* G} (hφ : Injective φ) (ρ : Representation k H V)

variable (φ) in
def byZero : G → Module.End k V := extend φ ρ 0

theorem byZero_of_notMem {g : G} (h : g ∉ φ.range) : byZero φ ρ g = 0 := extend_apply' _ _ _ h

theorem out_mem_iff (g : G) (c c' : G ⧸ φ.range) : c'.out⁻¹ * g * c.out ∈ φ.range ↔ c' = g • c := by
  rw [mul_assoc, ← QuotientGroup.eq, ← smul_eq_mul, MulAction.Quotient.mk_smul_out, QuotientGroup.out_eq']

include hφ

theorem byZero_apply (h : H) : byZero φ ρ (φ h) = ρ h := hφ.extend_apply _ _ _

theorem byZero_one : byZero φ ρ 1 = 1 := by rw [← φ.map_one, byZero_apply hφ, map_one]

theorem byZero_mul {g g' : G} (h : g ∈ φ.range ∨ g' ∈ φ.range) :
    byZero φ ρ (g * g') = byZero φ ρ g * byZero φ ρ g' := by
  by_cases a : g ∈ φ.range <;> by_cases b : g' ∈ φ.range
  · obtain ⟨g, rfl⟩ := a
    obtain ⟨g', rfl⟩ := b
    simp only [← map_mul, byZero_apply hφ]
  · rw [byZero_of_notMem ρ b, byZero_of_notMem ρ (by rwa [Subgroup.mul_mem_cancel_left _ a]), mul_zero]
  · rw [byZero_of_notMem ρ a, byZero_of_notMem ρ (by rwa [Subgroup.mul_mem_cancel_right _ b]), zero_mul]
  · tauto

def induce : Representation k G (G ⧸ φ.range → V) where
  toFun g := LinearMap.pi fun c => byZero φ ρ (c.out⁻¹ * g * (g⁻¹ • c).out) ∘ₗ LinearMap.proj (g⁻¹ • c)
  map_one' := LinearMap.ext fun f => funext fun c => by simp [byZero_one hφ]
  map_mul' g g' := LinearMap.ext fun f => funext fun c => by
    change byZero φ ρ _ (f _) = (byZero φ ρ _ * byZero φ ρ _) (f _)
    rw [← byZero_mul hφ ρ (.inl ((out_mem_iff ..).2 (smul_inv_smul ..).symm)), mul_inv_rev, mul_smul]
    group

theorem induce_apply (g : G) (f : G ⧸ φ.range → V) (c) :
    induce hφ ρ g f c = byZero φ ρ (c.out⁻¹ * g * (g⁻¹ • c).out) (f (g⁻¹ • c)) := rfl

theorem induce_single [DecidableEq (G ⧸ φ.range)] (g : G) (c c' : G ⧸ φ.range) (x : V) :
    induce hφ ρ g (Pi.single c x) c' = byZero φ ρ (c'.out⁻¹ * g * c.out) x := by
  rw [induce_apply]
  by_cases h : c' = g • c
  · rw [h, inv_smul_smul, Pi.single_eq_same]
  · rw [byZero_of_notMem ρ ((out_mem_iff ..).not.2 h), Pi.single_eq_of_ne (by rwa [Ne, inv_smul_eq_iff])]
    simp

theorem exists_corner : ∃ (j : V →ₗ[k] G ⧸ φ.range → V) (π : (G ⧸ φ.range → V) →ₗ[k] V),
    (∀ h x, induce hφ ρ (φ h) (j x) = j (ρ h x)) ∧ ∀ g x, π (induce hφ ρ g (j x)) = byZero φ ρ g x := by
  classical
  let c : G ⧸ φ.range := (1 : G)
  refine ⟨induce hφ ρ c.out⁻¹ ∘ₗ LinearMap.single k (fun _ => V) c, LinearMap.proj c ∘ₗ induce hφ ρ c.out,
    fun h x => funext fun c' => ?_, fun g x => ?_⟩
  · simp only [LinearMap.comp_apply, ← Module.End.mul_apply, ← map_mul, LinearMap.single_apply, induce_single]
    rw [← byZero_apply hφ, ← byZero_mul hφ ρ (.inr ⟨h, rfl⟩)]
    group
  · simp only [LinearMap.comp_apply, ← Module.End.mul_apply, ← map_mul, LinearMap.single_apply, induce_single,
      LinearMap.proj_apply]
    group

theorem trace_induce [Fintype (G ⧸ φ.range)] [FiniteDimensional k V] (g : G) :
    LinearMap.trace k _ (induce hφ ρ g) = ∑ c : G ⧸ φ.range, LinearMap.trace k V (byZero φ ρ (c.out⁻¹ * g * c.out)) := by
  classical
  have : induce hφ ρ g = ∑ c, LinearMap.single k (fun _ => V) c ∘ₗ LinearMap.proj c ∘ₗ induce hφ ρ g :=
    LinearMap.ext fun f => by simp [Finset.univ_sum_single]
  rw [this, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [LinearMap.trace_comp_comm']
  exact congrArg _ (LinearMap.ext (induce_single hφ ρ g c c))

theorem induce_eq_one {g : G} (h : ∀ y : G, ∃ σ, φ σ = y * g * y⁻¹ ∧ ρ σ = 1) : induce hφ ρ g = 1 := by
  refine LinearMap.ext fun f => funext fun c => ?_
  obtain ⟨σ, h1, h2⟩ := h c.out⁻¹
  rw [inv_inv] at h1
  rw [induce_apply, inv_smul_eq_iff.2 ((out_mem_iff ..).1 ⟨σ, h1⟩), ← h1, byZero_apply hφ, h2]
  rfl

theorem isContinuous_induce [TopologicalSpace k] [IsTopologicalRing k] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace H] [Finite (G ⧸ φ.range)] (ho : Topology.IsOpenEmbedding φ) (h : IsContinuous ρ) :
    IsContinuous (induce hφ ρ) := by
  classical
  have := Fintype.ofFinite (G ⧸ φ.range)
  have key (x : V) (l : V →ₗ[k] k) : Continuous fun g => l (byZero φ ρ g x) := by
    refine continuous_iff_continuousAt.2 fun g => ?_
    by_cases hg : g ∈ φ.range
    · obtain ⟨g, rfl⟩ := hg
      refine ho.continuousAt_iff.1 ?_
      simpa only [comp_def, byZero_apply hφ] using (h x l).continuousAt
    · refine (continuousAt_const (y := 0)).congr ?_
      filter_upwards [(φ.range.isClosed_of_isOpen ho.isOpen_range).compl_mem_nhds hg] with g hg
      simp [byZero_of_notMem ρ hg]
  intro f l
  have (g : G) : l (induce hφ ρ g f) = ∑ c : G ⧸ φ.range, ∑ c' : G ⧸ φ.range,
      (l ∘ₗ LinearMap.single k (fun _ => V) c') (byZero φ ρ (c'.out⁻¹ * g * c.out) (f c)) := by
    simp only [← induce_single hφ, LinearMap.comp_apply, LinearMap.single_apply, ← map_sum, Finset.univ_sum_single]
  simp only [this]
  exact continuous_finsetSum _ fun c _ => continuous_finsetSum _ fun c' _ => (key _ _).comp (by fun_prop)

omit hφ

theorem isNilpotent_of_traces [CharZero k] [FiniteDimensional k V] {f : Module.End k V}
    (h : ∀ n, LinearMap.trace k V (f ^ (n + 1)) = 0) : IsNilpotent f := by
  open Polynomial in
  have tr (q : k[X]) : LinearMap.trace k V (aeval f (q * X)) = 0 := by
    induction q using Polynomial.induction_on' with
    | add p q hp hq => rw [add_mul, map_add, map_add, hp, hq, add_zero]
    | monomial n a => rw [monomial_mul_X, aeval_monomial, ← Algebra.smul_def, map_smul, h, smul_zero]
  open Polynomial in
  obtain ⟨q, h1, h2⟩ := f.charpoly.exists_eq_pow_rootMultiplicity_mul_and_not_dvd f.charpoly_monic.ne_zero 0
  rw [map_zero, sub_zero] at h1 h2
  generalize f.charpoly.rootMultiplicity 0 = n at h1
  obtain ⟨a, b, e⟩ := (Polynomial.prime_X.coprime_iff_not_dvd.2 h2).pow_left (m := n + 1)
  open Polynomial in
  have fix (r : k[X]) : aeval f (r * X ^ n) * aeval f (a * X ^ n * X) = aeval f (r * X ^ n) := by
    have : r * X ^ n * (a * X ^ n * X) = r * X ^ n - r * b * f.charpoly := by
      rw [h1]; linear_combination r * X ^ n * e
    rw [← map_mul, this, map_sub, map_mul _ _ f.charpoly, f.aeval_self_charpoly, mul_zero, sub_zero]
  open Polynomial in
  have idem : IsIdempotentElem (aeval f (a * X ^ n * X)) := by
    have := fix (a * X)
    rwa [mul_right_comm a X] at this
  have := fix 1
  rw [LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero idem (tr _)] at this
  exact ⟨n, by simpa using this.symm⟩

local notation "δ" => MonoidAlgebra.of k G

def subring (k : Type) [Field k] (N : Subgroup G) : Subalgebra k (MonoidAlgebra k G) :=
  (MonoidAlgebra.lift k _ N ((MonoidAlgebra.of k G).comp N.subtype)).range

theorem of_mem_subring {N : Subgroup G} {n : G} (h : n ∈ N) : δ n ∈ subring k N :=
  ⟨MonoidAlgebra.of k N ⟨n, h⟩, MonoidAlgebra.lift_of _ _⟩

@[elab_as_elim] theorem subring_induction {N : Subgroup G} {P : ∀ a, a ∈ subring k N → Prop}
    (of : ∀ n (h : n ∈ N), P (δ n) (of_mem_subring h))
    (add : ∀ x y hx hy, P x hx → P y hy → P (x + y) (add_mem hx hy))
    (smul : ∀ (r : k) x hx, P x hx → P (r • x) (Subalgebra.smul_mem _ hx r)) {a} (h : a ∈ subring k N) : P a h := by
  obtain ⟨a, rfl⟩ := (AlgHom.mem_range _).1 h
  induction a using ring_induction with
  | of n => simpa only [MonoidAlgebra.lift_of, MonoidHom.comp_apply, Subgroup.subtype_apply] using of n n.2
  | add x y hx hy => simpa only [map_add] using add _ _ _ _ (hx ⟨x, rfl⟩) (hy ⟨y, rfl⟩)
  | smul r x hx => simpa only [map_smul] using smul r _ _ (hx ⟨x, rfl⟩)

theorem of_mul_inv (g : G) : δ g * δ g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]

theorem subring_comm {N : Subgroup G} [hN : N.Normal] {a} (h : a ∈ subring k N) (g : G) :
    ∃ b ∈ subring k N, a * δ g = δ g * b := by
  refine ⟨δ g⁻¹ * a * δ g, ?_, by simp only [← mul_assoc, of_mul_inv, one_mul]⟩
  induction h using subring_induction with
  | of n h => simpa only [map_mul] using of_mem_subring (k := k) (hN.conj_mem' n h g)
  | add x y _ _ hx hy => simpa only [mul_add, add_mul] using add_mem hx hy
  | smul r x _ hx => simpa only [mul_smul_comm, smul_mul_assoc] using Subalgebra.smul_mem _ hx r

theorem char_ne_zero (ψ : G →* k) (g : G) : ψ g ≠ 0 := ((Group.isUnit g).map ψ).ne_zero

theorem ev_lift (φ : H →* G) (f : G → k) (x) :
    ev f (MonoidAlgebra.lift k _ H ((MonoidAlgebra.of k G).comp φ) x) = ev (fun h => f (φ h)) x := by
  induction x using ring_induction with
  | of n => simp only [MonoidAlgebra.lift_of, MonoidHom.comp_apply, ev_of]
  | add x y hx hy => simp only [map_add, hx, hy]
  | smul r x hx => simp only [map_smul, hx]

variable (φ) in
def byZeroₗ : MonoidAlgebra k G →ₗ[k] Module.End k V := (MonoidAlgebra.basis G k).constr k (byZero φ ρ)

theorem byZeroₗ_of (g : G) : byZeroₗ φ ρ (δ g) = byZero φ ρ g := (MonoidAlgebra.basis G k).constr_basis k _ g

variable (φ) in
def traceZero (g : G) : k := LinearMap.trace k V (byZero φ ρ g)

theorem ev_traceZero (x) : ev (traceZero φ ρ) x = LinearMap.trace k V (byZeroₗ φ ρ x) := by
  induction x using ring_induction with
  | of n => rw [ev_of, byZeroₗ_of, traceZero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | smul r x hx => simp only [map_smul, hx]

include hφ

theorem byZeroₗ_mul {N : Subgroup G} (le : N ≤ φ.range) {a} (h : a ∈ subring k N) (x) :
    byZeroₗ φ ρ (x * a) = byZeroₗ φ ρ x * byZeroₗ φ ρ a ∧ byZeroₗ φ ρ (a * x) = byZeroₗ φ ρ a * byZeroₗ φ ρ x := by
  induction h using subring_induction with
  | of n h =>
    induction x using ring_induction with
    | of g =>
      simp only [← map_mul, byZeroₗ_of]
      exact ⟨byZero_mul hφ ρ (.inr (le h)), byZero_mul hφ ρ (.inl (le h))⟩
    | add x y hx hy => simp only [mul_add, add_mul, map_add, hx, hy, and_self]
    | smul r x hx => simp only [mul_smul_comm, smul_mul_assoc, map_smul, hx, and_self]
  | add x y _ _ hx hy => simp only [mul_add, add_mul, map_add, hx, hy, and_self]
  | smul r x _ hx => simp only [mul_smul_comm, smul_mul_assoc, map_smul, hx, and_self]

variable [CharZero k] [FiniteDimensional k V]

theorem radical_le {N : Subgroup G} [N.Normal] [N.FiniteIndex] (le : N ≤ φ.range) {a} (ha : a ∈ subring k N)
    (h : ∀ b ∈ subring k N, ev (traceZero φ ρ) (b * a) = 0) (x) : ev (traceZero φ ρ) (x * a) = 0 := by
  induction x using ring_induction with
  | add x y hx hy => rw [add_mul, map_add, hx, hy, add_zero]
  | smul r x hx => rw [smul_mul_assoc, map_smul, hx, smul_zero]
  | of g =>
  rw [ev_traceZero]
  by_cases hg : g ∈ φ.range
  swap
  · rw [(byZeroₗ_mul hφ ρ le ha _).1, byZeroₗ_of, byZero_of_notMem ρ hg, zero_mul, map_zero]
  have pow (n : ℕ) : byZeroₗ φ ρ (δ g * a) ^ n = byZeroₗ φ ρ ((δ g * a) ^ n) := by
    induction n with
    | zero => rw [pow_zero, pow_zero, ← map_one δ, byZeroₗ_of, byZero_one hφ]
    | succ n ih =>
      rw [pow_succ, pow_succ, ih, ← mul_assoc _ (δ g), (byZeroₗ_mul hφ ρ le ha _).1, (byZeroₗ_mul hφ ρ le ha _).1,
        (byZeroₗ_mul hφ ρ le_rfl (of_mem_subring hg) _).1, mul_assoc]
  have shape (n : ℕ) : ∃ b ∈ subring k N, (δ g * a) ^ (n + 1) = δ (g ^ (n + 1)) * b * a := by
    induction n with
    | zero => exact ⟨1, one_mem _, by simp only [zero_add, pow_one, mul_one]⟩
    | succ n ih =>
      obtain ⟨b, hb, e⟩ := ih
      obtain ⟨c, hc, e'⟩ := subring_comm (mul_mem hb ha) g
      refine ⟨c, hc, ?_⟩
      rw [pow_succ, e, pow_succ g (n + 1), map_mul, mul_assoc _ _ c, ← e']
      simp only [mul_assoc]
  refine (LinearMap.isNilpotent_trace_of_isNilpotent (IsNilpotent.of_pow (m := N.index)
    (isNilpotent_of_traces fun n => ?_))).eq_zero
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_one_of_ne_zero (mul_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H := N))
    n.add_one_ne_zero)
  obtain ⟨b, hb, e⟩ := shape m
  rw [← pow_mul, pow, ← ev_traceZero, hm, e, ← hm, pow_mul]
  exact h _ (mul_mem (of_mem_subring (pow_mem (N.pow_index_mem g) _)) hb)

theorem exists_constantOfNorm [φ.range.FiniteIndex] (ψ : G →* k) (s : Finset G) : ∃ ν, ev ψ ν = 1 ∧
    ∀ y ∈ s, ∀ x, ev (traceZero φ ρ) (x * (ν * δ y)) = ev ψ x * ev (traceZero φ ρ) (ν * δ y) := by
  classical
  obtain ⟨N, _, _, le⟩ : ∃ N : Subgroup G, N.Normal ∧ N.FiniteIndex ∧ N ≤ φ.range :=
    ⟨φ.range.normalCore, inferInstance, inferInstance, φ.range.normalCore_le⟩
  set t := ev (traceZero φ ρ) with ht
  let I (z) : Prop := ∀ n ∈ N, ∀ x, t (x * (δ n * z)) = ψ n * t (x * z)
  have left (u z) (h : I z) : I (u * z) := by
    intro n hn x
    induction u using ring_induction with
    | of g =>
      have := h _ (‹N.Normal›.conj_mem' n hn g) (x * δ g)
      rw [map_mul ψ, map_mul ψ, mul_right_comm (ψ _), ← map_mul ψ, inv_mul_cancel, map_one, one_mul] at this
      simpa only [map_mul, mul_assoc, ← mul_assoc (δ g) (δ g⁻¹), of_mul_inv, one_mul] using this
    | add u v hu hv => simp only [mul_add, add_mul, map_add, hu, hv]
    | smul r u hu => simp only [mul_smul_comm, smul_mul_assoc, map_smul, hu]
  have comm (b) (hb : b ∈ subring k N) (x) : t (x * b) = t (b * x) := by
    simp only [ht, ev_traceZero, byZeroₗ_mul hφ ρ le hb]
    exact LinearMap.trace_mul_comm _ _ _
  have right (z b) (hb : b ∈ subring k N) (h : I z) : I (z * b) := fun n hn x => by
    rw [← mul_assoc _ z, ← mul_assoc x, ← mul_assoc x z, comm b hb, comm b hb, ← mul_assoc b, ← mul_assoc b, h n hn]
  obtain ⟨μ₀, m₀, e₀, I₀⟩ : ∃ μ ∈ subring k N, ev ψ μ = 1 ∧ I μ := by
    let ρN : Representation k N V :=
      ⟨⟨fun n => byZero φ ρ n, byZero_one hφ ρ⟩, fun a b => byZero_mul hφ ρ (.inl (le a.2))⟩
    obtain ⟨m, ⟨μ, h1, h2⟩, -⟩ := coeff_trace (ψ.comp N.subtype) ρN
    let i := MonoidAlgebra.lift k _ N ((MonoidAlgebra.of k G).comp N.subtype)
    have h3 (b) (hb : b ∈ subring k N) : t (b * i μ) = m * ev ψ b := by
      obtain ⟨b, rfl⟩ := (AlgHom.mem_range _).1 hb
      rw [← map_mul, ht, ev_lift, ev_lift]
      exact h2 b
    refine ⟨i μ, ⟨μ, rfl⟩, (ev_lift ..).trans h1, fun n hn x => ?_⟩
    have mem : δ n - ψ n • 1 ∈ subring k N := sub_mem (of_mem_subring hn) (Subalgebra.smul_mem _ (one_mem _) _)
    have := radical_le hφ ρ le (a := (δ n - ψ n • 1) * i μ) (mul_mem mem ⟨μ, rfl⟩) (fun b hb => by
      rw [← mul_assoc, h3 _ (mul_mem hb mem), ev_mul, map_sub, map_smul, ev_of, ev_one]
      simp) x
    rwa [sub_mul, mul_sub, map_sub, sub_eq_zero, smul_mul_assoc, one_mul, mul_smul_comm, map_smul] at this
  obtain ⟨μ, e, hI⟩ : ∃ μ, ev ψ μ = 1 ∧ ∀ y ∈ s, I (μ * δ y) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, ev_one ψ, by simp⟩
    | insert y s _ ih =>
      obtain ⟨μ, e, hI⟩ := ih
      obtain ⟨b, hb, eb⟩ := subring_comm m₀ y⁻¹
      have eb' : b = δ y * (μ₀ * δ y⁻¹) := by rw [eb, ← mul_assoc, of_mul_inv, one_mul]
      refine ⟨μ * b, ?_, (Finset.forall_mem_insert ..).2 ⟨?_, fun y' hy' => ?_⟩⟩
      · rw [eb', ev_mul, ev_mul, ev_mul, e, e₀, one_mul, one_mul, ← ev_mul, of_mul_inv, ev_one]
      · simpa only [eb', mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one] using left (μ * δ y) _ I₀
      · obtain ⟨c, hc, ec⟩ := subring_comm hb y'
        rw [mul_assoc, ec, ← mul_assoc]
        exact right _ _ hc (hI y' hy')
  have := Fintype.ofFinite (G ⧸ N)
  let α := ∑ q : G ⧸ N, (ψ q.out)⁻¹ • δ q.out
  have avg (z) (h : I z) (x) : t (x * (α * z)) = ev ψ x * t (α * z) := by
    induction x using ring_induction with
    | add u v hu hv => simp only [add_mul, map_add, hu, hv]
    | smul r u hu => simp only [smul_mul_assoc, map_smul, hu]
    | of g =>
      simp only [α, Finset.sum_mul, Finset.mul_sum, map_sum, smul_mul_assoc, mul_smul_comm, map_smul, ev_of]
      refine Fintype.sum_equiv (MulAction.toPerm g) _ _ fun q => ?_
      obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul N (g • q.out)
      rw [MulAction.Quotient.mk_smul_out, smul_eq_mul] at hn
      rw [MulAction.toPerm_apply, hn, map_mul δ _ n.1, mul_assoc _ _ z, h n n.2]
      have := char_ne_zero ψ g
      have := char_ne_zero ψ n
      simp only [map_mul, smul_eq_mul, mul_assoc]
      field_simp
  refine ⟨(Fintype.card (G ⧸ N) : k)⁻¹ • (α * μ), ?_, fun y hy x => ?_⟩
  · simp only [map_smul, ev_mul, e, α, map_sum, ev_of]
    simp [char_ne_zero]
  · simp only [smul_mul_assoc, mul_smul_comm, map_smul, mul_assoc, avg _ (hI y hy)]

theorem coeff_induce [φ.range.FiniteIndex] {ψ : G →* k} {m : k}
    (h : Coeff (ψ.comp φ) (fun σ => LinearMap.trace k V (ρ σ)) m) :
    Coeff ψ (fun g => LinearMap.trace k _ (induce hφ ρ g)) m := by
  classical
  have := Fintype.ofFinite (G ⧸ φ.range)
  obtain ⟨μ, h1, h2⟩ := h
  obtain ⟨ν, e, hν⟩ := exists_constantOfNorm hφ ρ ψ (Finset.univ.image fun c : G ⧸ φ.range => c.out)
  replace hν (c : G ⧸ φ.range) := hν c.out (by simp)
  let i := MonoidAlgebra.lift k _ H ((MonoidAlgebra.of k G).comp φ)
  have inside (σ : H) : ev (traceZero φ ρ) (i μ * δ (φ σ)) = m * ψ (φ σ) := by
    rw [show δ (φ σ) = i (MonoidAlgebra.of k H σ) from (MonoidAlgebra.lift_of ((MonoidAlgebra.of k G).comp φ) σ).symm, ← map_mul, ev_lift]
    simp only [traceZero, byZero_apply hφ]
    rw [ev_comm (fun a b => by rw [map_mul ρ, map_mul ρ, LinearMap.trace_mul_comm]), h2, ev_of, MonoidHom.comp_apply]
  have outside (g) (hg : g ∉ φ.range) (x) : ev (traceZero φ ρ) (i x * δ g) = 0 := by
    induction x using ring_induction with
    | of σ =>
      rw [MonoidAlgebra.lift_of, MonoidHom.comp_apply, ← map_mul, ev_of, traceZero,
        byZero_mul hφ ρ (.inl ⟨σ, rfl⟩), byZero_of_notMem ρ hg, mul_zero, map_zero]
    | add x y hx hy => rw [map_add, add_mul, map_add, hx, hy, add_zero]
    | smul r x hx => rw [map_smul, smul_mul_assoc, map_smul, hx, smul_zero]
  let L := ∑ c : G ⧸ φ.range, ψ c.out • (i μ * δ c.out⁻¹)
  have hL (z) : ev (traceZero φ ρ) (L * z) = m * ev ψ z := by
    induction z using ring_induction with
    | add u v hu hv => simp only [mul_add, map_add, hu, hv]
    | smul r u hu => simp only [mul_smul_comm, map_smul, hu]
    | of g =>
      have mem (c : G ⧸ φ.range) : c.out⁻¹ * g ∈ φ.range ↔ c = g := by rw [← QuotientGroup.eq, QuotientGroup.out_eq']
      simp only [L, Finset.sum_mul, map_sum, smul_mul_assoc, map_smul, mul_assoc, ← map_mul δ, ev_of]
      rw [Fintype.sum_eq_single (g : G ⧸ φ.range) fun c hc => by rw [outside _ ((mem c).not.2 hc), smul_zero]]
      obtain ⟨σ, hσ⟩ := (mem g).2 rfl
      rw [← hσ, inside, hσ, smul_eq_mul, mul_left_comm, ← map_mul, mul_inv_cancel_left]
  have eL : ev ψ L = Fintype.card (G ⧸ φ.range) := by
    have : ev ψ (i μ) = 1 := (ev_lift ..).trans h1
    simp only [L, map_sum, map_smul, ev_mul, this, ev_of]
    simp [char_ne_zero]
  refine ⟨ν, e, fun x => ?_⟩
  have sum (z) : ev (fun g => LinearMap.trace k _ (induce hφ ρ g)) z =
      ∑ c : G ⧸ φ.range, ev (traceZero φ ρ) (δ c.out⁻¹ * z * δ c.out) := by
    induction z using ring_induction with
    | of g => simp only [← map_mul, ev_of, trace_induce, traceZero]
    | add u v hu hv => simp only [mul_add, add_mul, map_add, hu, hv, Finset.sum_add_distrib]
    | smul r u hu => simp only [mul_smul_comm, smul_mul_assoc, map_smul, hu, Finset.smul_sum]
  have n0 : (Fintype.card (G ⧸ φ.range) : k) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have each (c : G ⧸ φ.range) :
      ev (traceZero φ ρ) (δ c.out⁻¹ * (x * ν) * δ c.out) = m * ev ψ x / Fintype.card (G ⧸ φ.range) := by
    have h := hL (ν * δ c.out)
    rw [hν, eL, ev_mul, e, ev_of] at h
    rw [← mul_assoc, mul_assoc _ ν, hν, ev_mul, ev_of, map_inv]
    have := char_ne_zero ψ c.out
    field_simp
    linear_combination ev ψ x * h
  rw [sum]
  simp only [each, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

end Weights.Field

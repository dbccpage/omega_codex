import Gln.GaussianModel.Foundations.SlidingFunctions.Packets.Traces

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Packets
open GaussianFoundations.Motives Systems Filter Topology Set

section
variable {G : Type} [Group G] [TopologicalSpace G] {H : Subgroup G} {χ : G → ℂ} {d : ℕ} {P : Finset (G → ℂ)}

open scoped Matrix.Norms.L2Operator in
theorem IsUnitary.norm_eigen (h : IsUnitary H χ) {g a} (m : g ∈ H) (e : a ∈ eigen χ g) : ‖a‖ = 1 := by
  obtain ⟨n, π, -, rfl⟩ := h
  exact spectrum.norm_eq_one_of_unitary (π ⟨g, m⟩).2 <| Matrix.mem_spectrum_iff_isRoot_charpoly.2 <|
    Polynomial.isRoot_of_mem_roots (Multiset.subset_of_le (eigen_char (matrices π) ⟨g, m⟩).le e)

theorem IsPacket.mem_classes (h : IsPacket H d P) : packet d P ∈ classes ℂ H :=
  Submodule.sum_smul_mem _ _ fun χ m => (h.unitary χ m).isIrr.isChar.mem_classes

open Classical in
theorem IsPacket.coefs_eq [Characters G] (h : IsPacket H d P) : coefs H (packet d P) χ = if χ ∈ P then (dim χ / d : ℂ) else 0 :=
  coefs_sum (fun χ m => (h.unitary χ m).isIrr) _

theorem IsPacket.mem_iff [Characters G] (h : IsPacket H d P) (pos : 0 < d) : χ ∈ P ↔ coefs H (packet d P) χ ≠ 0 := by
  simpa [h.coefs_eq, pos.ne'] using fun m => (h.unitary χ m).isIrr.dim_pos.ne'

end

theorem exists_filter_tendsto_powerSum : ∃ f ≤ (atTop : Filter ℕ), f.NeBot ∧ ∀ s : Multiset ℂ, (∀ z ∈ s, ‖z‖ = 1) → Tendsto (fun j => (s.map (· ^ j)).sum) f (𝓝 s.sum) := by
  obtain ⟨u, le, lim⟩ := mapClusterPt_iff_ultrafilter.1 (mapClusterPt_self_atTop_pow (id : Circle → Circle))
  refine ⟨u, le, inferInstance, fun s h => ?_⟩
  simpa using tendsto_multiset_sum (f := fun z (j : ℕ) => z ^ j) (a := id) s fun z m =>
    (continuous_subtype_val.tendsto _).comp (tendsto_pi_nhds.1 lim ⟨z, mem_sphere_zero_iff_norm.2 (h z m)⟩)

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (T : Tower D Z) {ℓ : ℕ} [Fact ℓ.Prime]
  {k : IntermediateField ℚ Qbar} [NumberField k] {S : System k ℓ} {ι : ℚ_[ℓ] →+* ℂ} {H : Subgroup GalQ} {u v : GalQ → ℂ} {w : ℤ} {φ ψ χ : Z → ℂ}
  {P Q : Finset (Z → ℂ)}

def Matches (w : ℤ) (u : GalQ → ℂ) (φ : Z → ℂ) : Prop := ∀ᶠ z in cofiniteFrobeniusFilter T, ∀ j : ℕ, u (T.galois (z ^ j)) = size w (z ^ j) * φ (z ^ j)

structure HasPacket (H : Subgroup GalQ) (w : ℤ) (u : GalQ → ℂ) (P : Finset (Z → ℂ)) : Prop extends IsPacket (pre T H) (dim u) P where
  periodic : packet (dim u) P ∈ periodic Z
  fades : TendsToZeroInMeanSquare T atTop (normalised T u w - packet (dim u) P)
  agrees : Matches T w u (packet (dim u) P)

variable {T}

namespace Matches

theorem zero : Matches T w 0 0 := by simp [Matches]

theorem add (h : Matches T w u φ) (k : Matches T w v ψ) : Matches T w (u + v) (φ + ψ) :=
  (Eventually.and h k).mono fun _ h j => by simp only [Pi.add_apply, h, mul_add]

theorem mul (h : Matches T w u φ) (f : GalQ → ℂ) : Matches T w (f * u) (f ∘ T.galois * φ) :=
  Eventually.mono h fun _ h j => by simp only [Pi.mul_apply, h, mul_left_comm, Function.comp]

theorem smul (h : Matches T w u φ) (c : ℂ) : Matches T w (c • u) (c • φ) := h.mul fun _ => c

theorem sum {I : Type} {s : Finset I} {u : I → _} {φ : I → _} (h : ∀ i ∈ s, Matches T w (u i) (φ i)) : Matches T w (∑ i ∈ s, u i) (∑ i ∈ s, φ i) := by
  filter_upwards [s.eventually_all.2 h] with z h j
  simp +contextual only [Finset.sum_apply, h, Finset.mul_sum]

protected theorem conjugate (h : Matches T w u φ) (g : Z) : Matches T w (conjugate (T.galois g) u) (conjugate g φ) :=
  (frobs_conj h g).mono fun z h j => by
    have e := conj_pow (a := g⁻¹) (b := z) (i := j)
    rw [inv_inv] at e
    simpa [e, Systems.conjugate, size] using h j

theorem unique (h : Matches T w u φ) (k : Matches T w u ψ) (p : φ ∈ periodic Z) (q : ψ ∈ periodic Z) : φ = ψ := funext fun z =>
  have ⟨_, le, _, _, lim⟩ := exists_approach T z
  tendsto_nhds_unique_of_eventuallyEq (lim φ p) (lim ψ q) (le ((Eventually.and h k).mono fun _ h => by simpa using (h.1 1).symm.trans (h.2 1)))

theorem inj (h : Matches T w u φ) (k : Matches T w v φ) (a : u ∈ adic ι) (b : v ∈ adic ι) : u = v := funext <| T.surjective.forall.2 fun z =>
  have ⟨_, le, _, lim, _⟩ := exists_approach T z
  (isClosed_eq_of_adic a b).mem_of_tendsto lim (le ((Eventually.and h k).mono fun _ h => by simpa using (h.1 1).trans (h.2 1).symm))

theorem dim_eq (h : Matches T w u φ) : dim u = dim φ := by
  obtain ⟨f, le, _, -⟩ := exists_approach T 1
  obtain ⟨z, e⟩ := (Eventually.filter_mono le h).exists
  rw [dim, dim, show u 1 = φ 1 by simpa [size] using e 0]

end Matches

theorem eigen_of_powers {z : Z} (c : IsChar H u) (m : T.galois z ∈ H) (h : ∀ j : ℕ, u (T.galois (z ^ j)) = size w (z ^ j) * φ (z ^ j)) (j : ℕ) :
    φ (z ^ j) = (((eigen u (T.galois z)).map (· / (size w z : ℂ))).map (· ^ j)).sum := by
  simp only [Multiset.map_map, Function.comp, div_pow, Multiset.sum_map_div, ← c.apply_pow m, ← map_pow, h]
  simp [size_pow]

variable [Calculus]

theorem IsPacket.periodic {d} (h : IsPacket (pre T k.fixingSubgroup) d P) : packet d P ∈ periodic Z :=
  Submodule.sum_smul_mem _ _ fun χ m => (h.unitary χ m).periodic (isOpen_pre T k.fixingSubgroup_isOpen)

variable [IntegerFacts] [Relations] [Weights] [Earlier T]
set_option quotPrecheck false in
local notation "𝓤" => parts k.fixingSubgroup (S.char ι)

theorem every_prime (wt : OfWeight (S.char ι) w) {P : 𝓤 → Finset (Z → ℂ)}
    (h : ∀ u : 𝓤, IsPacket (pre T k.fixingSubgroup) (dim u.1) (P u) ∧ TendsToZeroInMeanSquare T atTop (normalised T u w - packet (dim u.1) (P u))) {p : Nat.Primes}
    (good : S.Good p) (un : ∀ u : 𝓤, T.inertia p ≤ kernel (packet (dim u.1) (P u))) (u : 𝓤) {z} (cls : T.InClass p z) (j : ℕ) :
    u.1 (T.galois (z ^ j)) = size w (z ^ j) * packet (dim u.1) (P u) (z ^ j) := by
  have m := mem_parts.1 u.2
  have c := (isIrr_of_mem m).isChar
  obtain ⟨v, ⟨g, i, e⟩, lim, frob⟩ := ((frequently_orbit cls k.fixingSubgroup_isOpen).and_eventually
    ((tendsto_powers T wt (fun u => (h u).1.periodic) (fun u => (h u).2) good un u).and (T.isFrobenius p))).exists
  suffices u.1 (T.galois (T.θ (p, v) ^ j)) = size w (T.θ (p, v) ^ j) * packet (dim u.1) (P u) (T.θ (p, v) ^ j) by
    have e : (g * z ^ j * g⁻¹)⁻¹ * T.θ (p, v) ^ j ∈ T.inertia p := QuotientGroup.eq.1 (by rw [← conj_pow]; exact congr($(QuotientGroup.eq.2 e) ^ j))
    rw [eq_of_mem_kernel (un u e), eq_of_mem_kernel (σ := T.galois (g * z ^ j * g⁻¹))
      (((good.isGood ι).of_mem (S.isChar ι) m).le (by simpa using T.galois_inertia p _ e))] at this
    simpa [mul_assoc, (h u).1.mem_classes.2 g i, c.mem_classes.2 (T.galois g) i, size, T.pos_θ, pos_of_inClass cls] using this
  by_cases i : T.galois (T.θ (p, v) ^ j) ∈ k.fixingSubgroup; swap
  · rw [c.eq_zero i, (h u).1.mem_classes.1 _ i, mul_zero]
  have norm := PureSystem.norm_eigen m (wt.of_mem (S.isChar ι) m) good frob (map_pow T.galois .. ▸ i)
  rw [← map_pow, ← size_eq (T.pos_θ (p, v)) p.2, ← size_pow] at norm
  obtain rfl | pos := j.eq_zero_or_pos
  · have := congrArg (Nat.cast : ℕ → ℂ) (h u).1.sum
    simp only [Nat.cast_sum, sq, Nat.cast_mul] at this
    simp +contextual [size, packet, ← c.cast_dim, fun χ m => ((h u).1.unitary χ m).isIrr.isChar.cast_dim.symm, div_mul_eq_mul_div, ← Finset.sum_div, this]
  have lim := lim.comp (tendsto_id.const_mul_atTop' pos)
  simp only [Function.comp_def, pow_mul, id] at lim
  generalize T.θ (p, v) ^ j = y at *
  obtain ⟨f, le, _, back⟩ := exists_filter_tendsto_powerSum
  have e := eigen_of_powers (w := w) (φ := fun z => u.1 (T.galois z) / size w z) c i (by simp [mul_div_cancel₀])
  have a := back ((eigen u.1 (T.galois y)).map (· / (size w y : ℂ))) (by simp +contextual [norm])
  simp only [← e, Multiset.sum_map_div, Multiset.map_id', c.sum_eigen i] at a
  rw [mul_comm, ← div_eq_iff (by simp), ← sub_eq_zero]
  refine tendsto_nhds_unique (a.sub ?_) (lim.mono_left le)
  simp only [packet, Finset.sum_apply]
  refine tendsto_finsetSum _ fun χ m => .const_mul _ ?_
  have un := (h u).1.unitary χ m
  simpa only [← un.isIrr.isChar.apply_pow i, un.isIrr.isChar.sum_eigen i] using back _ fun _ => un.norm_eigen (g := y) i

variable (T) in
theorem hasPackets_of_system (wt : OfWeight (S.char ι) w) (pos : 0 < S.r) :
    ∃ P : 𝓤 → Finset (Z → ℂ), (∀ u v, ∀ χ ∈ P u, χ ∈ P v → u = v) ∧ ∀ u : 𝓤, HasPacket T k.fixingSubgroup w u (P u) := by
  obtain ⟨P, disj, h⟩ := packets_of_system T wt pos
  refine ⟨P, disj, fun u => ⟨(h u).1, (h u).1.periodic, (h u).2, eventually_frobs.2 ?_⟩⟩
  filter_upwards [Rankin.eventually_good S, eventually_all.2 fun u => unramified T (h u).1.periodic] with p good un z using every_prime wt h good un u

omit [IntegerFacts] in
theorem exists_pure (m : u ∈ 𝓤) (wt : OfWeight u w) : ∃ S' : System k ℓ, OfWeight (S'.char ι) w ∧ u ∈ parts k.fixingSubgroup (S'.char ι) ∧
    parts k.fixingSubgroup (S'.char ι) ⊆ 𝓤 ∧ ∀ p, S.Good p → S'.Good p := by
  obtain ⟨S', good, mem, all, -⟩ := (S.relations ι).orbit u (mem_parts.1 m)
  exact ⟨S', (S'.isChar ι).sum_pieces ▸ .multiset_sum fun v i => ((PureSystem.conjugates (mem_parts.1 m) ((all v).1 i).choose_spec).2 w).1 wt,
    mem_parts.2 mem, fun v i => mem_parts.2 ((all v).1 (mem_parts.1 i)).choose_spec.mem, good⟩

variable (T) in
theorem exists_hasPacket (h : IsMotive ι H u) (wt : OfWeight u w) : ∃ P, HasPacket T H w u P := by
  obtain ⟨_, ⟨k, _, S, rfl, rfl⟩, m⟩ := h
  obtain ⟨S, wt, m, -⟩ := exists_pure (mem_parts.2 m) wt
  obtain ⟨P, -, h⟩ := hasPackets_of_system T wt (Rankin.r_pos (mem_parts.1 m))
  exact ⟨_, h ⟨u, m⟩⟩

theorem HasPacket.eq_of_mem (p : HasPacket T H w u P) (q : HasPacket T H w v Q) (h : IsMotive ι H u) (h' : IsMotive ι H v) (wt : OfWeight u w)
    (wt' : OfWeight v w) (m : χ ∈ P) (n : χ ∈ Q) : u = v := by
  obtain ⟨⟨f, s, a⟩, f', s', b⟩ := And.intro h h'
  obtain ⟨k, _, S, rfl, e⟩ := PureMotives.isSystem_part (s.add s') w
  have mem : u ∈ parts k.fixingSubgroup (S.char ι) ∧ v ∈ parts k.fixingSubgroup (S.char ι) := by
    simp [e, pieces_weightPart, s.isChar.pieces_add s'.isChar, a, b, wt, wt']
  obtain ⟨R, disj, has⟩ := hasPackets_of_system T (e ▸ ofWeight_weightPart) (Rankin.r_pos (mem_parts.1 mem.1))
  have same {P} (u) (p : HasPacket T k.fixingSubgroup w (Subtype.val u) P) (m : χ ∈ P) : χ ∈ R u := by
    have pos := (isIrr_of_mem (mem_parts.1 u.2)).dim_pos
    rwa [(has u).mem_iff pos, (has u).agrees.unique p.agrees (has u).periodic p.periodic, ← p.mem_iff pos]
  exact congrArg Subtype.val (disj ⟨u, mem.1⟩ ⟨v, mem.2⟩ χ (same _ p m) (same _ q n))

theorem every_good {p : Nat.Primes} (good : S.Good p) (un : ∀ v ∈ 𝓤, OfWeight v w → ∃ ψ ∈ periodic Z, Matches T w v ψ ∧ T.inertia p ≤ kernel ψ)
    (m : u ∈ 𝓤) (wt : OfWeight u w) (h : Matches T w u φ) (per : φ ∈ periodic Z) {z} (cls : T.InClass p z) (j : ℕ) :
    u (T.galois (z ^ j)) = size w (z ^ j) * φ (z ^ j) := by
  obtain ⟨S', wt, m, sub, more⟩ := exists_pure m wt
  obtain ⟨P, -, has⟩ := hasPackets_of_system T wt (Rankin.r_pos (mem_parts.1 m))
  rw [h.unique (has ⟨u, m⟩).agrees per (has _).periodic]
  refine every_prime wt (fun v => ⟨(has v).1, (has v).fades⟩) (more p good) (fun v => ?_) ⟨u, m⟩ cls j
  obtain ⟨ψ, per, h, le⟩ := un v (sub v.2) (wt.of_mem (S'.isChar ι) (mem_parts.1 v.2))
  rwa [(has v).agrees.unique h (has v).periodic per]

end GaussianFoundations.SlidingFunctions.Packets

import Gln.GaussianModel.TensorProducts.CutsAndConvexity.Points

noncomputable section
namespace GaussianTensorProducts
open Grand Grand.𝔸 Grand.Limit Real Set Ages
open FormsAsCovers.Tube (hour hour_le mem_window_iff_mem_lattice mem_adelicLattice_one_iff mem_stab_inv atomic_smul mulVec_inv real_eq_zero)
open scoped Matrix

section
variable {n d q : ℕ} {c : Chain n} {w x t r B : ℝ} {v : Fin n → 𝔸} {g : GL (Fin n) 𝔸} {S : Set ℕ}

namespace Ages

theorem den_inv (h : HasDen d g) : HasDen d g⁻¹ := fun i j => (h i j).symm

theorem framed_inv (f : Framed S B g) : Framed S B g⁻¹ := ⟨fun i j => (f.real i j).symm, f.den.imp fun _ h => ⟨h.1, h.2.1, den_inv h.2.2⟩⟩

theorem row_mem (h : HasDen d g) (z : d ≠ 0) (i) : finite (g.1 i) ∈ lattice (Fin n) (d : ℚ)⁻¹ := by
  simpa using (smul_mem_lattice_iff (q := d) (y := finite (g.1 i)) (by simpa)).1 (mem_lattice_one.2 fun j => by simpa [Nat.cast_smul_eq_nsmul] using (h i j).1)

theorem den_mem (h : HasDen d g) (z : d ≠ 0) {k : ℚ} (m : finite v ∈ lattice (Fin n) k) : finite ((d : ℚ) • g.1 *ᵥ v) ∈ lattice (Fin n) k := by
  rw [map_smul, smul_mem_lattice_iff (by simpa)]
  exact mem_lattice.2 fun i => by simpa only [finite_apply, Matrix.mulVec, 𝔸.dotProduct_eq] using dotProduct_mem (row_mem h z i) m

theorem norm_frame_le (f : Framed S B g) (l : d ≤ B) (v) : ‖real ((d : ℚ) • g.1 *ᵥ v)‖ ≤ n ^ 2 * B ^ 2 * ‖real v‖ := by
  have e : real (g.1 *ᵥ v) = realMap g.1 (real v) := by ext; simp [realMap_apply, Matrix.mulVec, dotProduct, Prod.fst_sum]
  have := d.cast_nonneg.trans l
  grw [map_smul, Nat.cast_smul_eq_nsmul, norm_nsmul_le, l, e, Test.norm_realMap_le fun i j => (f.real i j).1, Fintype.card_fin]; linarith

theorem Off.hour (o : Off c d) (h : HasDen d g) (A : c.Atomic r) : (g⁻¹ • c).time 1 r + c.G (g • Chain.origin n) = c.time 1 r := by
  have z : (d : ℚ) ≠ 0 := by simpa using o.ne_zero
  have back {y : Fin n → 𝔸} (m : finite ((d : ℚ) • y) ∈ lattice (Fin n) d) : finite y ∈ lattice (Fin n) 1 := by simpa [z] using smul_mem_lattice (d : ℚ)⁻¹ m
  refine (le_antisymm (hour_le (g := g) (h := 1) o.sharp A fun y m e i => ?_) (hour_le o.sharp A fun y m e i => ?_)).trans FormsAsCovers.Tube.hour_one <;>
    rw [← A.group_time 1] at m
  · exact mem_adelicLattice_one_iff.2 (back (o.mem_lattice (A.time_mem 1) (o.smul_mem.2 m) (by simp [e]) (mulVec_inv g y ▸ den_mem h o.ne_zero (mem_window_iff_mem_lattice.1 i))))
  exact mem_window_iff_mem_lattice.2 (back (den_mem (den_inv h) o.ne_zero (o.mem_lattice (A.time_mem 1) m e (mem_adelicLattice_one_iff.1 i))))

end Ages

theorem HasDen.mem_times (h : HasDen d g) (pos : 0 < c.zp q) (a : d ∈ away c) : t ∈ (g⁻¹ • c).times 1 ↔ t + c.G (g • Chain.origin n) ∈ c.times 1 := by
  refine exists_congr fun r => ?_
  simp only [mem_ofPred_eq, atomic_smul]
  exact and_congr_right fun A => by rw [← (off pos a).hour h A, add_left_inj]

theorem HasDen.mem_group (h : HasDen d g) (pos : 0 < c.zp q) (a : d ∈ away c) :
    v ∈ (g⁻¹ • c).group 1 t ↔ g.1 *ᵥ v ∈ c.group 1 (t + c.G (g • Chain.origin n)) := by
  by_cases T : t ∈ (g⁻¹ • c).times 1
  · obtain ⟨r, A, rfl⟩ := Chain.exists_time _ T
    rw [(off pos a).hour h (atomic_smul.1 A), A.group_time 1, (atomic_smul.1 A).group_time 1, mem_stab_inv]
  rw [Chain.group_of_notMem _ _ T, c.group_of_notMem _ (mt (h.mem_times pos a).2 T)]
  simp only [Chain.mem_core, mem_stab_inv, atomic_smul]

theorem Dirty.smul (h : Dirty c w x) (pos : 0 < c.zp q) (f : Framed (away c) B g) : Dirty (g⁻¹ • c) (n ^ 2 * B ^ 2 * w) (x - c.G (g • Chain.origin n)) := by
  obtain ⟨d, a, l, k⟩ := f.den
  intro T
  obtain ⟨_, ⟨v, m, rfl, i⟩, z, s⟩ := h (by simpa using (k.mem_times pos a).1 T)
  refine ⟨_, ⟨_, (k.mem_group pos a).2 ?_, rfl, den_mem (den_inv k) a.1 i⟩, ?_, by grw [norm_frame_le (framed_inv f) l, s]⟩
  · rwa [Matrix.mulVec_smul, mulVec_inv, sub_add_cancel, (off pos a).smul_mem]
  rw [map_smul]; exact smul_ne_zero (by simpa using a.1) (mt real_eq_zero.1 z)

theorem Clean.smul (h : Clean c (n ^ 2 * B ^ 2 * w) x) (pos : 0 < c.zp q) (f : Framed (away c) B g) : Clean (g⁻¹ • c) w (x - c.G (g • Chain.origin n)) := by
  obtain ⟨d, a, l, k⟩ := f.den
  refine fun t lt => (h _ (lt_sub_iff_add_lt.1 lt)).imp (k.mem_times pos a).2 ?_
  rintro H _ ⟨v, m, rfl, i⟩ s
  have := H _ ⟨_, (off pos a).smul_mem.2 ((k.mem_group pos a).1 m), rfl, den_mem k a.1 i⟩ (by grw [norm_frame_le f l, s])
  rwa [map_smul, smul_eq_zero_iff_right (by simpa using a.1), real_eq_zero] at this
end

variable {ι κ P : Type} {n : ℕ} [Divisors P] {R Q B : ι → ℝ} {c : ι → P → Chain n} {x : ι → P → ℝ}

theorem IsChains.family {c : P → Chain n} (h : IsChains c) (R : ι → ℝ) : Chains R fun _ => c :=
  let ⟨k, C, b⟩ := h.bound; ⟨fun _ => h.unit, k, _, .const C, fun _ => b⟩

theorem Chains.isChains (h : Chains R c) (i) : IsChains (c i) := let ⟨k, _, _, b⟩ := h.bound; ⟨h.unit i, k, _, b i⟩

theorem Chains.comp (h : Chains R c) (e : κ → ι) : Chains (fun k => R (e k)) fun k => c (e k) :=
  let ⟨k, _, a, b⟩ := h.bound; ⟨fun _ => h.unit _, k, _, a.comp e, fun _ => b _⟩

theorem Chains.exists_pos (h : Chains R c) :
    ∃ (k : ℕ) (C : ι → ℝ), Bounded R C ∧ (∀ i, 0 < C i) ∧ ∀ i (φ : Test (Fin n) ℝ) p, |(c i p).G φ| ≤ φ.gauge k * (C i * majorant p) := by
  obtain ⟨k, C, a, b⟩ := h.bound
  refine ⟨k, _, a.big, fun _ => big_pos _, fun i φ p => ?_⟩
  have := majorant_pos p
  have := φ.gauge_nonneg k
  grw [b, ← le_big]; linarith

theorem Chains.mirror (h : Chains R c) : Chains R fun i p => (c i p).mirror := by
  obtain ⟨k, C, a, pos, b⟩ := h.exists_pos
  obtain ⟨l, D, -, le⟩ := Test.gauge_mirror_le (Fin n) k
  refine ⟨fun i φ => by simpa only [Chain.mirror_G] using h.unit i _, l, fun i => D * C i, by bounded, fun i φ p => ?_⟩
  have := majorant_pos p
  have := pos i
  grw [Chain.mirror_G, b, le]; linarith

theorem Chains.size (h : Chains R c) {φ : ι → Test (Fin n) ℝ} (b : ∀ k, Bounded R fun i => (φ i).gauge k) : BoundedSize R fun i p => (c i p).G (φ i) :=
  let ⟨k, _, a, _, l⟩ := h.exists_pos; ⟨_, (b k).mul a, fun i p => (l i _ p).trans_eq (mul_assoc ..).symm⟩

variable {S : ι → Set ℕ} {g : ι → GL (Fin n) 𝔸}

theorem Ages.exists_gauge_le (b : Bounded R B) (z : ∀ i, 0 ∉ S i) (f : ∀ i, Framed (S i) (B i) (g i)) :
    ∃ A : ι → ℝ, Bounded R A ∧ (∀ i, 0 ≤ A i) ∧ ∀ i k (φ : Test (Fin n) ℝ), (g i • φ).gauge k ≤ A i ^ k * φ.gauge k := by
  choose d m l h using fun i => (f i).den
  have : Bounded R fun i => (d i : ℝ) := b.of_nonneg (by simp) l
  refine ⟨fun i => d i * max 1 (n * n * B i) ^ 2, by bounded, fun _ => by positivity, fun i k φ => ?_⟩
  have z : d i ≠ 0 := fun e => z i (e ▸ m i)
  simpa using (Test.LevelSeminormBound.of_entries (mulVec_inv (g i)) z (fun a j => ⟨mem_lattice.1 (row_mem (den_inv (h i)) z a) j, ((f i).real a j).2⟩)
    fun a j => ⟨mem_lattice.1 (row_mem (h i) z a) j, ((f i).real a j).1⟩).gauge_le (Test.act_apply (g i) φ) k

theorem Ages.bounded_gauge (b : Bounded R B) (z : ∀ i, 0 ∉ S i) (f : ∀ i, Framed (S i) (B i) (g i)) (φ : Test (Fin n) ℝ) (k) :
    Bounded R fun i => (g i • φ).gauge k :=
  let ⟨_, a, _, l⟩ := exists_gauge_le b z f; ((a.pow k).mul (.const _)).of_nonneg (fun _ => Test.gauge_nonneg ..) (l · k φ)

theorem Chains.smul (h : Chains R c) {S : ι → Set ℕ} {g : ι → GL (Fin n) 𝔸} (b : Bounded R B) (z : ∀ i, 0 ∉ S i) (f : ∀ i, Framed (S i) (B i) (g i)) :
    Chains R fun i p => (g i)⁻¹ • c i p := by
  obtain ⟨k, C, a, pos, bd⟩ := h.exists_pos
  obtain ⟨A, hA, A0, le⟩ := exists_gauge_le b z f
  obtain ⟨D, D0, int⟩ := Test.norm_integral_le (Fin n) ℝ
  refine ⟨fun i φ => ?_, k + (Fintype.card (Fin n) + 1),
    fun i => A i ^ k * C i * (1 + (Chain.origin n).gauge k + D * (Test.mirror (Chain.origin n)).gauge k), by bounded, fun i φ p => ?_⟩
  · simp only [Chain.smul_G]
    exact sub_mem (sub_mem (h.unit i _) (Submodule.smul_mem _ (φ 0) (h.unit i _))) (Submodule.smul_mem _ (∫ x, φ x) (h.unit i _))
  have := majorant_pos p
  have := pos i
  have := A0 i
  have := φ.gauge_nonneg (k + (Fintype.card (Fin n) + 1))
  grw [Chain.smul_G, inv_inv, abs_sub, abs_sub, abs_mul, abs_mul, ← norm_eq_abs (φ 0), φ.norm_le_gauge (k + (Fintype.card (Fin n) + 1)),
    ← norm_eq_abs (∫ x, φ x), int, φ.gauge_mono (Nat.le_add_left (Fintype.card (Fin n) + 1) k), bd, bd, bd, le, le, le,
    φ.gauge_mono (k.le_add_right (Fintype.card (Fin n) + 1))]
  linarith

theorem IsStop.comp (h : IsStop R c Q x) (e : κ → ι) : IsStop (fun k => R (e k)) (fun k => c (e k)) (fun k => Q (e k)) fun k => x (e k) :=
  let ⟨_, a, b, k⟩ := h.clean; ⟨h.chains.comp e, fun _ => h.convex _, h.size.comp e, ⟨_, a.comp e, fun _ => b _, fun _ => k _⟩, fun _ => h.dirty _⟩

end GaussianTensorProducts

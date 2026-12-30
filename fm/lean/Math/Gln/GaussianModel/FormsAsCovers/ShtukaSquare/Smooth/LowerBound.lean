import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Smooth.UpperBound

noncomputable section
namespace FormsAsCovers.Blur.Image
open GaussianFoundations.Laurent QuaternionForms Filter
open Gens (all mul_subset)
open scoped ENNReal NNReal

variable {R 𝔾 ℒ : Type} [OpField R] [Group 𝔾] [Preorder ℒ] {𝒮 : ℝ × ℝ → AddSubgroup R} {D D' Dc E F F' : ℝ × ℝ} {m : ℝ≥0}

namespace Space₂
variable (N : Space₂ 𝒮) {B : Space₂ 𝒮} {𝔞 𝔞' 𝔟 𝔟' 𝔫 : Gens R} {X Z : ℝ × ℝ → Submodule N.Λ N.Amb} {σ : R} {P : N.Amb →ₗ[N.Λ] N.Amb}

def colen (Z : ℝ × ℝ → Submodule N.Λ N.Amb) (𝔫 : Gens R) (D : ℝ × ℝ) : ℝ≥0∞ := N.G (N.Γ D) (N.ideal N.Γ 𝔫 D ⊔ Z D)

@[simp] theorem colen_bot : N.colen ⊥ 𝔫 D = N.G (N.Γ D) (N.ideal N.Γ 𝔫 D) := by simp [colen]

def Multiple (B : Space₂ 𝒮) (m : ℝ≥0) : Prop := ∀ 𝔞 ⊆ all 𝒮, ∀ 𝔟 ⊆ all 𝒮, ∀ D, N.excess 𝔞 𝔟 D = m * B.excess 𝔞 𝔟 D

structure Injects (𝔫 : Gens R) (E : ℝ × ℝ) (σ : R) : Prop where
  mem : σ ∈ 𝒮 E
  mul : ∀ p ∈ 𝔫, (E + p.1, σ * p.2) ∈ 𝔫
  len (D : ℝ × ℝ) : N.excess {(E, σ)} 𝔫 (E + D) = N.excess {(0, 1)} 𝔫 D

@[gcongr] theorem excess_mono (h : 𝔞 ⊆ 𝔞') (k : 𝔟' ⊆ 𝔟) : N.excess 𝔞 𝔟 D ≤ N.excess 𝔞' 𝔟' D := N.G.mono (N.ideal_mono h) (N.ideal_mono k)

theorem excess_union (𝔞 𝔞' 𝔟 D) : N.excess (𝔞 ∪ 𝔞') 𝔟 D = N.excess 𝔞 𝔟 D + N.excess 𝔞' (𝔞 ∪ 𝔟) D := by simp only [excess, ideal_union, N.G.sup_left]

theorem excess_le_add (𝔞 𝔠 𝔟 D) : N.excess 𝔞 𝔟 D ≤ N.excess 𝔠 𝔟 D + N.excess 𝔞 (𝔠 ∪ 𝔟) D := (N.excess_mono Set.subset_union_right subset_rfl).trans (N.excess_union ..).le

theorem ideal_singleton (X p D) : N.ideal X {p} D = (X (D - p.1)).map (DistribSMul.toLinearMap N.Λ N.Amb p.2) := iSup_singleton

@[simp] theorem ideal_unit (X D) : N.ideal X {(0, 1)} D = X D := by ext; simp [ideal_singleton]

variable {N}

theorem Injects.multiple (h : B.Injects 𝔫 E σ) (k : N.Multiple B m) (n : 𝔫 ⊆ all 𝒮) (one : 1 ∈ 𝒮 0) : N.Injects 𝔫 E σ :=
  ⟨h.mem, h.mul, fun D => by rw [k {(E, σ)} (Set.singleton_subset_iff.2 h.mem) _ n, k {(0, 1)} (Set.singleton_subset_iff.2 one) _ n, h.len]⟩

theorem Injects.map (h : N.Injects 𝔫 E σ) {A} (l : A ≤ N.Γ D) :
    N.G (A.map (DistribSMul.toLinearMap N.Λ N.Amb σ)) (N.ideal N.Γ 𝔫 (E + D)) = N.G A (N.ideal N.Γ 𝔫 D) := by
  have e := N.G.map_add_comap (DistribSMul.toLinearMap N.Λ N.Amb σ) (Y := N.ideal N.Γ 𝔫 D) (Y' := N.ideal N.Γ 𝔫 (E + D))
    (N.ideal_le_iff.2 fun p k ξ x => by simpa [mul_smul] using N.smul_mem_ideal (X := N.Γ) (D := E + D) (ξ := ξ) (h.mul p k) (by simpa))
  have z := h.len D
  rw [excess, excess, ideal_unit, ideal_singleton, add_sub_cancel_left] at z
  replace z := (ENNReal.add_right_inj (N.len_ne_top le_rfl)).1 ((z ▸ e (N.Γ D)).trans (add_zero _).symm)
  rw [← e A, nonpos_iff_eq_zero.1 ((N.G.mono_left (inf_le_inf_right _ l)).trans z.le), add_zero]

variable (N) in
structure IsGeneratorCongruence (𝔫 : Gens R) (F F' : ℝ × ℝ) {ι : Type} (s b : ι → R) : Prop where
  left (i : ι) : s i ∈ 𝒮 F
  right (i : ι) : b i ∈ 𝒮 F'
  out : ∃ E E' σ σ', N.Injects 𝔫 E σ ∧ N.Injects 𝔫 E' σ' ∧ E + F = E' + F' ∧ ∀ i, (E + F, σ * s i - σ' * b i) ∈ 𝔫

def _root_.FormsAsCovers.Blur.Image.Gens.of {ι : Type} (F : ℝ × ℝ) (s : ι → R) : Gens R := .range fun i => (F, s i)

variable {ι : Type} {s b : ι → R}

variable (N) in
theorem ideal_of (X F) (s : ι → R) (D) : N.ideal X (.of F s) (F + D) = ⨆ i, (X D).map (DistribSMul.toLinearMap N.Λ N.Amb (s i)) := by
  simp only [ideal, Gens.of, iSup_range, add_sub_cancel_left]

theorem IsGeneratorCongruence.len (h : N.IsGeneratorCongruence 𝔫 F F' s b) (l : X D ≤ N.Γ D) :
    N.G (N.ideal X (.of F s) (F + D)) (N.ideal N.Γ 𝔫 (F + D)) = N.G (N.ideal X (.of F' b) (F' + D)) (N.ideal N.Γ 𝔫 (F' + D)) := by
  obtain ⟨E, E', σ, σ', x, y, deg, eq⟩ := h.out
  have le {F} {s : ι → R} (h : ∀ i, s i ∈ 𝒮 F) : N.ideal X (.of F s) (F + D) ≤ N.Γ (F + D) :=
    (N.ideal_of ..).trans_le (iSup_le fun i => Submodule.map_le_iff_le_comap.2 fun _ k => N.smul_mem (h i) (l k))
  rw [← x.map (le h.left), ← y.map (le h.right), ← add_assoc, ← add_assoc, ← deg, ← N.G.sup_self, ← N.G.sup_self (X := Submodule.map _ (N.ideal X (.of F' b) _))]
  have mem (i ξ) (k : ξ ∈ X D) := N.smul_mem_ideal (X := N.Γ) (D := E + F + D) (ξ := ξ) (eq i) (by simpa using l k)
  simp only [ideal_of, Submodule.map_iSup]
  congr 1
  refine le_antisymm (sup_le (iSup_le fun i => ?_) le_sup_right) (sup_le (iSup_le fun i => ?_) le_sup_right) <;> rintro _ ⟨_, ⟨ξ, k, rfl⟩, rfl⟩
  · exact Submodule.mem_sup.2 ⟨_, Submodule.mem_iSup_of_mem i ⟨_, ⟨ξ, k, rfl⟩, rfl⟩, _, mem i ξ k, by simp [sub_smul, mul_smul]⟩
  · exact Submodule.mem_sup.2 ⟨_, Submodule.mem_iSup_of_mem i ⟨_, ⟨ξ, k, rfl⟩, rfl⟩, _, neg_mem (mem i ξ k), by simp [sub_smul, mul_smul]⟩

variable (N) in
theorem len_add {A A'} (l : A' ≤ A) (W : Submodule N.Λ N.Amb) : N.G A' W + N.G A (W ⊔ A') = N.G A W := by rw [sup_comm, ← N.G.sup_left, sup_eq_right.2 l]

theorem IsGeneratorCongruence.image (h : N.IsGeneratorCongruence 𝔫 F F' s b) (z : N.IsSub Z) (D) : N.image Z (.of F s) 𝔫 (.of F s) (F + D) = N.image Z (.of F' b) 𝔫 (.of F' b) (F' + D) := by
  have a := N.len_add (N.ideal_mono_left (𝔞 := .of F s) (D := F + D) z.le) (N.ideal N.Γ 𝔫 (F + D))
  rw [h.len (X := N.Γ) le_rfl, ← N.len_add (N.ideal_mono_left (𝔞 := .of F' b) z.le), ← h.len (z.le D)] at a
  exact (ENNReal.add_right_inj (N.len_ne_top ((z.ideal_le (Set.range_subset_iff.2 h.left)).trans (z.le _)))).1 a

theorem Injects.image_le (h : N.Injects 𝔫 E σ) {𝔞} (gen : N.G (N.ideal Z {(E, σ)} (E + D)) (N.ideal Z 𝔞 (E + D)) = 0) :
    N.image Z 𝔞 𝔫 𝔞 (E + D) ≤ N.image Z 𝔞 ({(E, σ)} ∪ 𝔫) 𝔞 (E + D) + N.colen Z 𝔫 D := by
  refine (N.G.triangle ..).trans (add_le_add le_rfl ?_)
  rw [N.ideal_union, sup_assoc, N.G.sup_self]
  rw [ideal_singleton, add_sub_cancel_left] at gen ⊢
  refine (N.G.triangle ..).trans ((add_le_add (N.G.map_le _ _ (N.ideal N.Γ 𝔫 D ⊔ Z D)) ?_).trans (add_zero _).le)
  grw [Submodule.map_sup, N.G.sup_sup, gen, add_zero]
  exact (N.G.eq_zero (Submodule.map_le_iff_le_comap.2 (N.ideal_le_iff.2 fun p k ξ x => by
    simpa [mul_smul] using N.smul_mem_ideal (X := N.Γ) (D := E + D) (ξ := ξ) (h.mul p k) (by simpa)))).le

theorem colen_le (z : N.IsSub Z) {𝔞} (a : 𝔞 ⊆ all 𝒮) : N.colen Z 𝔫 D ≤ N.colen Z (𝔞 ∪ 𝔫) D + N.image Z 𝔞 𝔫 𝔞 D :=
  (N.G.triangle ..).trans (add_le_add le_rfl (by rw [N.ideal_union, sup_assoc, N.G.sup_self]; exact N.G.anti_right (sup_le_sup_left (z.ideal_le a) _)))

end Space₂

namespace Levels
variable {B N : Space₂ 𝒮} {𝓛 : Levels 𝔾 ℒ B} {𝔫 : ℒ → Gens R} {Z : ℝ × ℝ → Submodule N.Λ N.Amb} {P : N.Amb →ₗ[N.Λ] N.Amb} {l l' : ℒ} {δ ε : ℝ≥0∞} {y : Bool}

theorem IsRing.grow (ring : 𝓛.IsRing 𝔫 D) (le : l ≤ l') (y) : ∃ γ, γ + 𝓛.index l * B.colen ⊥ (𝔫 l) D ≤ 𝓛.index l' * B.colen ⊥ (𝔫 l') D ∧
    ∀ {N : Space₂ 𝒮} {m} (P : N.Amb →ₗ[N.Λ] N.Amb) (W : Gens R → Submodule N.Λ N.Amb), N.Below B m → Monotone W → (∀ 𝔞, (N.ideal N.Γ 𝔞 D).map P ≤ W 𝔞) →
      (∀ c, N.G ((N.Γ D).map P) (W ((𝔫 l').map (𝓛.act (onSide y c)))) = N.G ((N.Γ D).map P) (W (𝔫 l'))) →
        𝓛.index l' * N.G ((N.Γ D).map P) (W (𝔫 l')) ≤ m * γ + 𝓛.index l * N.G ((N.Γ D).map P) (W (𝔫 l)) := by
  obtain ⟨k, c, index, inj⟩ := ring.split y le
  let C (i) := (𝔫 l').map (𝓛.act (onSide y (c i).1))
  have one : {(0, 1)} ⊆ all 𝒮 := Set.singleton_subset_iff.2 𝓛.one_mem
  refine ⟨𝓛.index l * B.gap {(0, 1)} (fun _ => {(0, 1)}) C D, ?_, fun {N m} P W below mono sub same => ?_⟩ <;> rw [index, Nat.cast_mul, mul_assoc]
  · have := B.gap_add (𝔞 := {(0, 1)}) (fun _ => subset_rfl) C D
    rw [Finset.sum_congr rfl fun i _ => by simpa [C, Gens.map] using (𝓛.respects (onSide y (c i).1)).excess one (ring.subset l') D] at this
    rw [← mul_add]; refine mul_le_mul_right (le_of_le_of_eq (add_le_add le_rfl ?_) (this.trans (by simp [Space₂.excess]))) _
    rw [B.colen_bot, B.ideal_unit]; exact (B.G.triangle _ (⨅ i, _) _).trans (by rw [inj, add_zero])
  · rw [mul_left_comm (m : ℝ≥0∞), ← mul_add]; refine mul_le_mul_right ?_ _
    refine le_of_eq_of_le (b := N.G (.pi .univ fun _ => N.Γ D) (.pi .univ fun i => (W (C i)).comap P)) (by simp [← N.G.map_left, C, same]) ?_
    have := below.gap one (fun _ => one) (C := C) (fun _ => (𝓛.respects _).subset (ring.subset l')) D
    simp only [Space₂.gap.eq_1 N, N.ideal_unit] at this
    refine (N.G.triangle ..).trans (add_le_add this ((N.G.sup_le_add ..).trans ?_))
    rw [N.G.eq_zero (Submodule.pi_mono fun i _ => Submodule.map_le_iff_le_comap.1 (sub (C i))), add_zero, N.G.map_left, N.G.map_left]
    exact N.G.anti_right fun _ k i _ => mono (Gens.subset_map (ring.back le y (c i))) k

variable (𝓛) in
structure IsCoker (N : Space₂ 𝒮) (Z : ℝ × ℝ → Submodule N.Λ N.Amb) (E : ℝ × ℝ) (m : ℝ≥0) : Prop extends 𝓛.IsFree true N Z m where
  multiple (g : 𝔾) : (𝓛.move N g).Multiple B m
  out : ∃ P, N.IsMap P E ∧ Z = fun D => (N.Γ (D - E)).map P

variable [Nonempty ℒ]

theorem IsRing.settles (ring : 𝓛.IsRing 𝔫 D) (pos : 0 < δ) :
    ∀ᶠ l in atTop, ∀ {l' γ}, γ + 𝓛.index l * B.colen ⊥ (𝔫 l) D ≤ 𝓛.index l' * B.colen ⊥ (𝔫 l') D → γ ≤ δ := by
  obtain ⟨L, fin⟩ := ring.finite
  simp only [← B.colen_bot] at fin
  obtain ⟨l₀, near⟩ := lt_iSup_iff.1 ((ENNReal.lt_add_right (ne_top_of_le_ne_top (by simp) (iSup_le fin)) pos.ne').trans_eq (ENNReal.iSup_add _))
  refine (eventually_ge_atTop l₀).mono fun l le l' γ h => ENNReal.le_of_add_le_add_right (ne_top_of_le_ne_top (by simp) (fin l)) ?_
  obtain ⟨_, k, -⟩ := ring.grow le true
  exact h.trans ((iSup_le_iff.1 near.le l').trans ((add_comm ..).trans_le (add_le_add le_rfl (le_add_self.trans k))))

variable (ring : ∀ D, 𝓛.IsRing 𝔫 D) (h : 𝓛.IsCoker N Z E m)
include ring h

theorem IsCoker.law (pos : 0 < ε) (D) : ∀ᶠ l in atTop, ∀ g, ∀ᶠ l' in atTop,
    𝓛.index l' * N.colen Z (𝔫 l') D ≤ ε + 𝓛.index l * (𝓛.move N g).colen Z (𝔫 l) D ∧ 𝓛.index l * (𝓛.move N g).colen Z (𝔫 l) D ≤ ε + 𝓛.index l' * N.colen Z (𝔫 l') D := by
  obtain ⟨δ, p, small⟩ := ENNReal.exists_nnreal_pos_mul_lt (a := m) (by simp) pos.ne'
  filter_upwards [(ring D).settles (ENNReal.coe_pos.2 p), (ring (D - E)).settles (ENNReal.coe_pos.2 p)] with l a b g
  have key {N : Space₂ 𝒮} {Z P l'} (free : 𝓛.IsFree true N Z m) (mult : N.Multiple B m) (map : N.IsMap P E) (eq : Z = fun D => (N.Γ (D - E)).map P) (le : l ≤ l') :
      𝓛.index l' * N.colen Z (𝔫 l') D ≤ ε + 𝓛.index l * N.colen Z (𝔫 l) D ∧ 𝓛.index l * N.colen Z (𝔫 l) D ≤ ε + 𝓛.index l' * N.colen Z (𝔫 l') D := by
    have one : {(0, 1)} ⊆ all 𝒮 := Set.singleton_subset_iff.2 𝓛.one_mem
    have n := (ring D).subset
    have unit (φ : RingAut R) : Gens.map φ {(0, 1)} = {(0, 1)} := by simp [Gens.map]
    have same (c) : N.colen Z ((𝔫 l').map (𝓛.act (onSide true c))) D = N.colen Z (𝔫 l') D := by
      simpa only [unit, Space₂.image, N.ideal_unit, Space₂.colen] using (free.respects c).image free.toIsSub one (n l') one D
    have total {𝔞} (k : 𝔞 ⊆ all 𝒮) : N.G (Z D) (N.ideal N.Γ 𝔞 D) + N.colen Z 𝔞 D = m * B.excess {(0, 1)} 𝔞 D := by
      rw [← mult _ one _ k, Space₂.excess, N.ideal_unit]; exact N.len_add (free.le D) _
    obtain ⟨γ, mono, up⟩ := (ring D).grow le true
    obtain ⟨γ', mono', low⟩ := (ring (D - E)).grow le true
    replace up := up .id (N.ideal N.Γ · D ⊔ Z D) free.self (fun _ _ k => sup_le_sup_right (N.ideal_mono k) _) (by simp) (by simpa [Space₂.colen] using same)
    replace low := low P (N.ideal N.Γ · D) free.self (fun _ _ => N.ideal_mono) fun _ => (map.ideal ..).ge.trans (N.ideal_mono_left map.le)
    rw [← congrFun eq D] at low
    replace low := low fun c => (ENNReal.add_left_inj (a := N.colen Z (𝔫 l') D) (N.len_ne_top le_rfl)).1 <| by
      rw [total (n l'), ← same c, total ((𝓛.respects _).subset (n l')), ← (𝓛.respects (onSide true c)).excess one (n l'), unit]
    rw [Submodule.map_id] at up
    refine ⟨up.trans (add_le_add_left (by grw [a mono, mul_comm, small]) _), ENNReal.le_of_add_le_add_left (a := 𝓛.index l * N.G (Z D) (N.ideal N.Γ (𝔫 l) D))
      (ENNReal.mul_ne_top (by simp) (N.len_ne_top (free.le D))) ?_⟩
    simp only [Space₂.excess, B.ideal_unit, ← B.colen_bot] at total
    grw [← mul_add, total (n l), mul_left_comm, le_add_self.trans mono, mul_left_comm, ← total (n l'), mul_add, low, b mono', ← small]
    exact le_of_eq (by ring)
  obtain ⟨P, map, eq⟩ := h.out
  refine ((ring D).conj g l).mono fun l'' ⟨l', le, index, e⟩ => ?_
  rw [← index, ← e, ← show (𝓛.move N g).colen Z (𝔫 l') D = N.colen Z ((𝔫 l').map (𝓛.act (g, g))) D from
    congrArg (fun X : Submodule N.Λ N.Amb => N.G (N.Γ D) (X ⊔ Z D)) (N.ideal_twist ..)]
  exact key (N := 𝓛.move N g) (h.twist g) (h.multiple g) ⟨fun _ => map.smul _, map.le⟩ eq le

theorem IsCoker.eventually_ge [IsDirectedOrder ℒ] {ι : Type} {s b : ι → R} {θ : R} {W : ℝ × ℝ} {c k r : ℝ≥0∞} (trade : ∀ l, B.IsGeneratorCongruence (𝔫 l) F F' s b)
    (inj : ∀ l, B.Injects (𝔫 l) W θ) (gen : ∀ D' ∈ [D, D - E, Dc], B.excess {(W, θ)} (.of F s) (W + (F + D')) = 0) (pF : 0 ≤ F) (pF' : 0 ≤ F')
    (spans : B.excess {(0, 1)} (.of F' fun x : 𝒮 F' => x) (F' + (W + D)) = 0) (left : 𝓛.General N Z F (W + (F + Dc)) (W + (F + D)) k)
    (right : 𝓛.General N Z F' (F' + (W + Dc)) (F' + (W + D)) k) (count : ∀ l, 𝓛.index l * B.colen ⊥ (𝔫 l) (F' + (W + Dc)) ≤ 𝓛.index l * B.colen ⊥ (𝔫 l) (F + Dc) + r)
    (low : ∀ l, ∃ g, c ≤ 𝓛.index l * (𝓛.move N g).colen Z (𝔫 l) (F' + (W + D))) (pos : 0 < ε) : ∀ᶠ l in atTop, c ≤ 𝓛.index l * N.colen Z (𝔫 l) (F + D) + k * r + ε := by
  obtain ⟨δ, p, small⟩ := ENNReal.exists_nnreal_pos_mul_lt (a := 4) (by simp) pos.ne'
  replace p := ENNReal.coe_pos.2 p
  obtain ⟨l, a, a'⟩ := ((h.law ring p (F + D)).and (h.law ring p (F' + (W + D)))).exists
  have one : {(0, 1)} ⊆ all 𝒮 := Set.singleton_subset_iff.2 𝓛.one_mem
  have mθ : {(W, θ)} ⊆ all 𝒮 := Set.singleton_subset_iff.2 (inj l).mem
  have n := (ring D).subset l
  have ms : Gens.of F s ⊆ all 𝒮 := Set.range_subset_iff.2 (trade l).left
  have mb : Gens.of F' b ⊆ all 𝒮 := Set.range_subset_iff.2 (trade l).right
  have ma : (Gens.of F' fun x : 𝒮 F' => x.1) ⊆ all 𝒮 := Set.range_subset_iff.2 Subtype.prop
  obtain ⟨g₀, low⟩ := low l
  obtain ⟨g, up⟩ := ((right.usually (J := Unit) (fun _ => ma) (fun _ => Set.forall_mem_range.2 fun _ => ⟨pF', le_rfl⟩) (fun _ => Set.union_subset mb n) (𝓛.index l)).add
    (left.usually (J := Unit) (fun _ => ms) (fun _ => Set.forall_mem_range.2 fun _ => ⟨pF, le_rfl⟩) (fun _ => Set.union_subset mθ n) (𝓛.index l))).exists_le p
  generalize (Gens.of F' fun x : 𝒮 F' => x.1) = 𝔞 at ma up spans
  simp only [Fintype.sum_unique, ← mul_add] at up
  have coker : 𝓛.index l * (B.excess 𝔞 (.of F' b ∪ 𝔫 l) (F' + (W + Dc)) + B.excess (.of F s) ({(W, θ)} ∪ 𝔫 l) (W + (F + Dc))) ≤ r := by
    refine ENNReal.le_of_add_le_add_left (a := _ * B.colen ..) (ENNReal.mul_ne_top (by simp) (B.len_ne_top le_rfl)) (le_trans ?_ (count l))
    have x := B.excess_union {(W, θ)} (.of F s) (𝔫 l) (W + (F + Dc))
    rw [(inj l).len, Set.union_comm, B.excess_union, nonpos_iff_eq_zero.1 ((B.excess_mono subset_rfl Set.subset_union_left).trans (gen Dc (by simp)).le), add_zero] at x
    have y := (trade l).image B.isSub_bot (W + Dc)
    rw [B.image_bot, B.image_bot, add_left_comm, x, Space₂.excess, B.ideal_unit] at y
    rw [← mul_add, B.colen_bot, B.colen_bot, add_left_comm, y, ← B.len_add (B.isSub_Γ.ideal_le mb), add_comm]
    exact mul_le_mul_right (add_le_add le_rfl (B.G.mono (B.isSub_Γ.ideal_le ma) (by rw [B.ideal_union, sup_comm]))) _
  have key {N : Space₂ 𝒮} {Z P} (z : N.IsSub Z) (mult : N.Multiple B m) (map : N.IsMap P E) (eq : Z = fun D => (N.Γ (D - E)).map P) : N.colen Z (𝔫 l) (F' + (W + D)) ≤
      N.image Z 𝔞 (.of F' b ∪ 𝔫 l) 𝔞 (F' + (W + D)) + N.image Z (.of F s) ({(W, θ)} ∪ 𝔫 l) (.of F s) (W + (F + D)) + N.colen Z (𝔫 l) (F + D) := by
    obtain ⟨x, y, _, _, σ, σ', i, i', out⟩ := trade l
    have t : N.IsGeneratorCongruence (𝔫 l) F F' s b := ⟨x, y, _, _, σ, σ', i.multiple mult n 𝓛.one_mem, i'.multiple mult n 𝓛.one_mem, out⟩
    rw [add_assoc (N.image ..)]; refine (Space₂.colen_le z mb).trans (add_le_add ?_ ?_)
    · have := (mult _ one _ ma _).trans (mul_eq_zero_of_right _ spans)
      rw [Space₂.excess, N.ideal_unit] at this
      exact (N.G.triangle ..).trans ((add_le_add this.le (N.G.anti_right (sup_le_sup_left (z.ideal_le ma) _))).trans (zero_add _).le)
    rw [← t.image z, add_left_comm F]; refine ((inj l).multiple mult n 𝓛.one_mem).image_le ?_
    rw [eq, map.ideal, map.ideal, add_sub_assoc, add_sub_assoc]
    exact nonpos_iff_eq_zero.1 ((N.G.map_le ..).trans ((mult _ mθ _ ms _).trans (mul_eq_zero_of_right _ (gen _ (by simp)))).le)
  obtain ⟨P, map, eq⟩ := h.out
  replace key := (mul_le_mul_right (key (N := 𝓛.move N g) (h.twist g).toIsSub (h.multiple g) ⟨fun _ => map.smul _, map.le⟩ eq) _).trans
    ((mul_add ..).trans_le (add_le_add_left up _))
  filter_upwards [a g, a' g, a' g₀] with l' x y z
  grw [low, z.2, y.1, key, x.2, coker, ← small]
  exact le_of_eq (by ring)

end Levels
end FormsAsCovers.Blur.Image

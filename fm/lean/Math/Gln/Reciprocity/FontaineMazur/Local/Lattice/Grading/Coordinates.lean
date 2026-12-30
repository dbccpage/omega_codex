import Gln.Reciprocity.FontaineMazur.Local.Lattice.Grading.SubgroupBarycentres
import Gln.Reciprocity.FontaineMazur.Local.Lattice.Digits

noncomputable section

open Real CatZeroCone EuclideanCone FontaineMazurTheory.Traces Finset Function
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Local.Lattice.Grading

variable {σ R : Type} [Fintype σ] [DecidableEq σ] [CommRing R] {M : ℕ} {kind : Bool} {N : Ideal R} {ϖ : R} {n n' : σ → Ideal R}

theorem mem_tail {z : Digit R M} : z ∈ tail M kind N ↔ z.1 ∈ N ∧ (kind = false → z.2 = 0) := by
  cases kind <;> simp [tail, AddSubgroup.mem_prod]

def layer (M : ℕ) (kind : Bool) (n : σ → Ideal R) : AddSubgroup (σ → Digit R M) := .pi .univ fun l => tail M kind (n l)

theorem mem_layer {x : σ → Digit R M} : x ∈ layer M kind n ↔ ∀ l, (x l).1 ∈ n l ∧ (kind = false → (x l).2 = 0) := by
  simp [layer, AddSubgroup.mem_pi, mem_tail]

theorem layer_mono (le : n' ≤ n) : layer M kind n' ≤ layer M kind n := fun _ h =>
  mem_layer.2 fun l => (mem_layer.1 h l).imp_left (le l ·)

theorem mem_layer_update {x : σ → Digit R M} {i} (h : x ∈ layer M kind n) (k : (x i).1 ∈ N) : x ∈ layer M kind (update n i N) :=
  mem_layer.2 fun l => (mem_layer.1 h l).imp_left fun h => by by_cases e : l = i <;> simp [e, h, k]

theorem logIndex_layer : logIndex (layer M kind fun _ : σ => N) = Fintype.card σ * logIndex (tail M kind N) := by
  simp [logIndex, layer]

structure IsAxis (ϖ : R) (ψ : σ → R) (j : σ) : Prop where
  unit : IsUnit (ψ j)
  dvd : ∀ l ≠ j, ϖ ∣ ψ l

def wholeLine (M : ℕ) (N : Ideal R) (ψ : σ → R) : AddSubgroup (σ → Digit R M) where
  carrier := {x | ∃ c, ∀ l, (x l).1 - ψ l * c ∈ N}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨c, h⟩ ⟨d, k⟩ => ⟨c + d, fun l => by simpa [mul_add, add_sub_add_comm] using add_mem (h l) (k l)⟩
  neg_mem' := fun ⟨c, h⟩ => ⟨-c, fun l => by simpa [neg_add_eq_sub] using neg_mem (h l)⟩

theorem layer_le_wholeLine (ψ : σ → R) : (layer M true fun _ => N) ≤ wholeLine M N ψ := fun _ h =>
  ⟨0, fun l => by simpa using (mem_layer.1 h l).1⟩

def dot (M : ℕ) (ψ : σ → R) : (σ → Digit R M) →+ R := .mk' (fun x => ∑ l, ψ l * (x l).1) (by simp [mul_add, sum_add_distrib])

theorem dot_single (ψ : σ → R) (j) (c : R) : dot M ψ (Pi.single j (c, 0)) = ψ j * c := by
  simp [dot, Pi.single_apply, apply_ite Prod.fst]

theorem single_mem {j} {c : R} (h : c ∈ n j) : Pi.single j (c, 0) ∈ layer M kind n :=
  mem_layer.2 fun l => by by_cases e : l = j <;> simp [e, h]

theorem descend (nil : IsNilpotent ϖ) (F : (σ → Ideal R) → ℝ) {lo hi : Ideal R} (le : lo ≤ hi)
    (step : ∀ (P : Ideal R) (n : σ → Ideal R) i, lo ≤ P → (∀ l, P ≤ n l) → (∀ l, n l ≤ hi) →
      (∀ {l x c}, x ∈ n l → ϖ ∣ c → c * x ∈ P) → F (update n i P) ≤ F n) : (F fun _ => lo) ≤ F fun _ => hi := by
  obtain ⟨j, hj⟩ := nil
  let P (j : ℕ) : Ideal R := hi ⊓ Submodule.comap (LinearMap.mulLeft R (ϖ ^ j)) lo
  have mem j x : x ∈ P j ↔ x ∈ hi ∧ ϖ ^ j * x ∈ lo := Iff.rfl
  have mono j : P j ≤ P (j + 1) := fun x h => (mem _ _).2 ⟨h.1, by rw [pow_succ', mul_assoc]; exact lo.mul_mem_left _ h.2⟩
  have key j (S : Finset σ) : F (S.piecewise (fun _ => P j) fun _ => P (j + 1)) ≤ F fun _ => P (j + 1) := by
    induction S using Finset.induction with
    | empty => simp
    | insert i S _ ih =>
      have both l : S.piecewise (fun _ => P j) (fun _ => P (j + 1)) l ∈ Set.Icc (P j) (P (j + 1)) := by
        by_cases h : l ∈ S <;> simp [h, mono]
      rw [piecewise_insert]
      refine (step _ _ i (fun x h => (mem _ _).2 ⟨le h, lo.mul_mem_left _ h⟩) (fun l => (both l).1) (fun l => (both l).2.trans inf_le_left) ?_).trans ih
      rintro l x _ h ⟨c, rfl⟩
      have h := (mem _ _).1 ((both l).2 h)
      exact (mem _ _).2 ⟨hi.mul_mem_left _ h.1, by convert lo.mul_mem_left c h.2 using 1; ring⟩
  have := monotone_nat_of_le_succ (f := fun j => F fun _ => P j) (fun j => by simpa using key j univ) j.zero_le
  have a : P 0 = lo := by ext x; simpa [mem] using @le x
  have b : P j = hi := by ext; simp [mem, hj]
  simpa only [a, b] using this

variable [Finite R] [NeZero M] [Nonempty σ] {X : Points} {V : Type} [Fintype V]
  (m : BarycentreData X V (σ → Digit R M) (Fintype.card σ)) {cls : V → σ} {ψ : V → σ → R} {ε : ℝ}
  {z : V → X.Point (σ → Digit R M)} (nil : IsNilpotent ϖ) (axis : ∀ k, IsAxis ϖ (ψ k) (cls k))
  (weight : ∀ j, |∑ k with cls k = j, (m.w k : ℝ) - 1| ≤ ε) (const : ∀ k, Const (z k))
  (norm : ∀ k, ‖z k‖ ^ 2 ≤ log (Nat.card (σ → Digit R M)))

include nil axis weight const norm

theorem BarycentreData.lines (eq : ∀ k, z k ∔ X.infoMod (layer M true fun _ => N) = X.infoMod (wholeLine M N (ψ k))) :
    ‖m.bar z‖ ^ 2 + ⟪m.bar z, X.infoMod (layer M true fun _ => N)⟫ ≤ Fintype.card σ * ε * log (Nat.card (σ → Digit R M)) := by
  obtain ⟨t, ht⟩ : ∃ t : ℝ≥0, (t : ℝ) + 1 = Fintype.card σ := ⟨(Fintype.card σ - 1 : ℕ), by simp [Nat.cast_pred Fintype.card_pos, -Nat.cast_tsub]⟩
  have chain := descend nil (fun n => m.energy (fun k => wholeLine M N (ψ k)) t ε (layer M true n)) (le_top (a := N))
    fun P n i lo le _ mul => m.energy_le _ (layer_mono (update_le_self_iff.2 (le i))) (fun k => ¬cls k = i) (by
      have := sum_filter_add_sum_filter_not univ (cls · = i) fun k => (m.w k : ℝ)
      rw [m.total, NNReal.coe_natCast] at this
      have w := abs_le.1 (weight i)
      rw [abs_le]; constructor <;> linarith)
    (fun k ne x ⟨c, hc⟩ hx => mem_layer_update hx <| (Submodule.sub_mem_iff_left _ (mul (l := cls k)
      ((Ideal.unit_mul_mem_iff_mem _ (axis k).unit).1 ((Submodule.sub_mem_iff_right _ (mem_layer.1 hx _).1).1 (le _ (lo (hc _)))))
      ((axis k).dvd i (Ne.symm ne)))).1 (lo (hc i)))
    fun k e x hx => by
      obtain rfl := not_not.1 e
      obtain ⟨c, hc⟩ := (axis k).unit.dvd (a := (x (cls k)).1)
      have mem := (Ideal.unit_mul_mem_iff_mem _ (axis k).unit).1 (hc ▸ (mem_layer.1 hx (cls k)).1)
      refine ⟨fun l => (ψ k l * c, 0), ⟨c, by simp⟩, mem_layer_update (sub_mem hx (mem_layer.2 fun l => ⟨?_, by simp⟩)) (by simp [hc])⟩
      by_cases e : l = cls k
      · exact e ▸ Ideal.mul_mem_left _ _ mem
      · exact le l (mul mem ((axis k).dvd l e))
  have top : (layer M true fun _ : σ => (⊤ : Ideal R)) = ⊤ := by ext; simp [mem_layer]
  have zero : X.infoMod (⊤ : AddSubgroup (σ → Digit R M)) = 0 := X.info_of_forall_eq fun _ _ => QuotientAddGroup.eq.2 trivial
  simp only [top] at chain
  have := m.norm_sq_le _ (t' := 1) (by simpa using ht) ((abs_nonneg _).trans (weight Classical.ofNonempty)) le_top
    (fun _ => layer_le_wholeLine _) (fun _ => le_top) chain const (const_info _) eq norm
  simp only [zero, one_smul, zero_coneAdd, EuclideanCone.inner_smul_right, NNReal.coe_natCast] at this
  rw [← ht] at this ⊢
  unfold Points.infoMod at this ⊢
  linarith

theorem BarycentreData.planes (eq : ∀ k, z k ∔ X.infoMod (layer M false fun _ => N) =
      X.infoMod ((layer M false fun _ => N) ⊓ (dot M (ψ k)).ker)) :
    ‖m.bar z‖ ^ 2 + ⟪m.bar z, X.infoMod (layer M false fun _ => N)⟫ ≤
      X.mass (m.bar z) + Fintype.card σ * ε * log (Nat.card (σ → Digit R M)) := by
  obtain ⟨t, ht⟩ : ∃ t : ℝ≥0, 1 + (t : ℝ) = Fintype.card σ := ⟨(Fintype.card σ - 1 : ℕ), by simp [Nat.cast_pred Fintype.card_pos, -Nat.cast_tsub]⟩
  have chain := descend nil (fun n => m.energy (fun k => (layer M false fun _ => N) ⊓ (dot M (ψ k)).ker) 1 ε (layer M false n)) (bot_le (a := N))
    fun P n i _ le hi mul => m.energy_le _ (layer_mono (update_le_self_iff.2 (le i))) (cls · = i) (weight i)
    (by
      rintro k rfl x h hx
      have : ∑ l, ψ k l * (x l).1 = 0 := h.2
      rw [← add_sum_erase _ _ (mem_univ (cls k)), add_eq_zero_iff_eq_neg] at this
      exact mem_layer_update hx ((Ideal.unit_mul_mem_iff_mem _ (axis k).unit).1
        (this ▸ neg_mem (sum_mem fun l hl => mul (mem_layer.1 hx l).1 ((axis k).dvd l (ne_of_mem_erase hl))))))
    fun k ne x hx => by
      obtain ⟨c, hc⟩ := (axis k).unit.dvd (a := ψ k i * (x i).1)
      have xi := (mem_layer.1 hx i).1
      have mem := (Ideal.unit_mul_mem_iff_mem _ (axis k).unit).1 (hc ▸ mul xi ((axis k).dvd i (Ne.symm ne)))
      have hy := sub_mem (single_mem (M := M) (kind := false) xi) (single_mem (le (cls k) mem))
      exact ⟨_, ⟨layer_mono hi hy, by simp [dot_single, hc]⟩, mem_layer_update (sub_mem hx hy) (by simp [ne])⟩
  have bot : (layer M false fun _ : σ => (⊥ : Ideal R)) = ⊥ := by ext; simp [mem_layer, funext_iff, Prod.ext_iff]
  have whole : X.infoMod (⊥ : AddSubgroup (σ → Digit R M)) = X.whole _ :=
    X.info_of_injective fun x y h => neg_add_eq_zero.1 (QuotientAddGroup.eq.1 h)
  simp only [bot] at chain
  have := m.norm_sq_le _ (t := 1) (t' := t) (by simpa using ht) ((abs_nonneg _).trans (weight Classical.ofNonempty)) bot_le
    (fun _ => bot_le) (fun _ => inf_le_left) chain const (const_info _) eq norm
  simp only [whole, one_smul, Points.inner_coneAdd_whole, EuclideanCone.inner_smul_right, NNReal.coe_natCast] at this
  rw [← ht] at this ⊢
  unfold Points.infoMod at this ⊢
  linarith

end FontaineMazurTheory.Local.Lattice.Grading

import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.Tactic.Linarith
noncomputable section
namespace SteinbergRankThree.Isogeny.Limit.Bell
open Module Function
variable {α β Z : Type} {j : α → β → Z}

def rows (j : α → β → Z) (F : α → Submodule ℂ (β → ℂ)) : Submodule ℂ (Z → ℂ) := ⨅ a, (F a).comap (.funLeft ℂ ℂ (j a))

theorem mem_rows {F w} : w ∈ rows j F ↔ ∀ a, (fun b => w (j a b)) ∈ F a := Submodule.mem_iInf _

def box (j : α → β → Z) (E : Submodule ℂ (α → ℂ)) (F : Submodule ℂ (β → ℂ)) : Submodule ℂ (Z → ℂ) := rows (swap j) (fun _ => E) ⊓ rows j fun _ => F

theorem mem_box {E F w} : w ∈ box j E F ↔ (∀ b, (fun a => w (j a b)) ∈ E) ∧ ∀ a, (fun b => w (j a b)) ∈ F := and_congr mem_rows mem_rows

theorem box_inf (E E' F F') : box j E F ⊓ box j E' F' = box j (E ⊓ E') (F ⊓ F') := by
  ext; simp only [Submodule.mem_inf, mem_box, forall_and]; exact and_and_and_comm

theorem box_mono {E E' F F'} (h : E ≤ E') (k : F ≤ F') : box j E F ≤ box j E' F' := by
  rw [← inf_eq_left, box_inf, inf_of_le_left h, inf_of_le_left k]

theorem exists_rows (h : Bijective (uncurry j)) (v : α → β → ℂ) : ∃ w : Z → ℂ, ∀ a b, w (j a b) = v a b :=
  (h.1.surjective_comp_right (uncurry v)).imp fun _ e a b => congrFun e (a, b)

theorem ext_rows (h : Bijective (uncurry j)) {v w : Z → ℂ} (e : ∀ a b, v (j a b) = w (j a b)) : v = w := funext (h.2.forall.2 fun _ => e _ _)

variable [Fintype α] [Fintype β]

theorem finrank_rows (h : Bijective (uncurry j)) (F) : finrank ℂ (rows j F) = ∑ a, finrank ℂ (F a) := by
  let L : rows j F →ₗ[ℂ] ∀ a, F a := ⟨⟨fun w a => ⟨_, mem_rows.1 w.2 a⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  rw [← finrank_pi_fintype]
  refine (LinearEquiv.ofBijective L ⟨fun v w e => Subtype.ext (ext_rows h fun a b => congr(($e a).1 b)), fun v => ?_⟩).finrank_eq
  obtain ⟨w, e⟩ := exists_rows h fun a => v a
  exact ⟨⟨w, by simp [mem_rows, e]⟩, by ext a b; exact e a b⟩

omit [Fintype β] in
theorem finrank_box [Finite β] (h : Bijective (uncurry j)) (E F) : finrank ℂ (box j E F) = finrank ℂ E * finrank ℂ F := by
  classical
  let b := finBasis ℂ E
  choose l hl using fun i => (b.coord i).exists_extend
  have k (i) (v : E) : l i v = b.repr v i := LinearMap.congr_fun (hl i) v
  have m (w : box j E F) (i) : (fun y => l i fun x => w.1 (j x y)) ∈ F := by
    convert F.sum_mem (t := .univ) fun x _ => F.smul_mem (l i fun z => if x = z then 1 else 0) ((mem_box.1 w.2).2 x) using 1
    ext y; rw [LinearMap.pi_apply_eq_sum_univ]; simp [mul_comm]
  let L : box j E F →ₗ[ℂ] Fin (finrank ℂ E) → F :=
    ⟨⟨fun w i => ⟨_, m w i⟩, fun _ _ => by ext i y; exact (l i).map_add _ _⟩, fun r _ => by ext i y; exact (l i).map_smul r _⟩
  refine (LinearEquiv.ofBijective L ⟨fun v w e => Subtype.ext (ext_rows h fun x y => ?_), fun v => ?_⟩).finrank_eq.trans (by simp [finrank_pi_fintype])
  · have : (⟨_, (mem_box.1 v.2).1 y⟩ : E) = ⟨_, (mem_box.1 w.2).1 y⟩ := b.ext_elem fun i => by rw [← k, ← k]; exact congr(($e i).1 y)
    exact congr(($this).1 x)
  obtain ⟨w, e⟩ := exists_rows h fun x y => (∑ i, (v i).1 y • b i).1 x
  refine ⟨⟨w, mem_box.2 ⟨fun y => by simp only [e]; exact Submodule.coe_mem _, fun x => ?_⟩⟩, ?_⟩
  · convert F.sum_mem (t := .univ) fun i _ => F.smul_mem ((b i).1 x) (v i).2 using 1
    ext y; simp [e, mul_comm]
  · ext i y
    change l i (fun x => w (j x y)) = _
    simp only [e]
    rw [k, b.repr_sum_self]

variable [Finite Z]

def complexValue (L L' S S' : Submodule ℂ (Z → ℂ)) : ℝ := finrank ℂ ↥(L ⊔ L') - finrank ℂ ↥((L ⊔ L') ⊓ (S ⊓ S'))

theorem complexValue_le (h : Bijective (uncurry j)) (L S : Submodule ℂ (α → ℂ)) (L' S' : Submodule ℂ (β → ℂ)) {d d' : ℝ}
    (hd : d ≤ finrank ℂ ↥(S ⊓ L)) (hd' : d' ≤ finrank ℂ ↥(S' ⊓ L')) :
    complexValue (rows (swap j) fun _ => L) (rows j fun _ => L') (rows (swap j) fun _ => S) (rows j fun _ => S') ≤
      finrank ℂ L * Fintype.card β + Fintype.card α * finrank ℂ L' - finrank ℂ L * finrank ℂ L' - finrank ℂ S * finrank ℂ S' +
        (finrank ℂ S - d) * (finrank ℂ S' - d') := by
  have sup (E E' F F') : (finrank ℂ ↥(box j E F ⊔ box j E' F') : ℝ) + finrank ℂ ↥(E ⊓ E') * finrank ℂ ↥(F ⊓ F') =
      finrank ℂ E * finrank ℂ F + finrank ℂ E' * finrank ℂ F' := by
    have := Submodule.finrank_sup_add_finrank_inf_eq (box j E F) (box j E' F')
    rw [box_inf, finrank_box h, finrank_box h, finrank_box h] at this
    exact mod_cast this
  have a := sup L ⊤ ⊤ L'
  have b := sup (S ⊓ L) S S' (S' ⊓ L')
  rw [inf_top_eq, top_inf_eq, finrank_top, finrank_top, finrank_pi, finrank_pi] at a
  rw [inf_of_le_left (inf_le_left (a := S)), inf_left_idem] at b
  have c : box j (S ⊓ L) S' ⊔ box j S (S' ⊓ L') ≤ (box j L ⊤ ⊔ box j ⊤ L') ⊓ box j S S' :=
    le_inf (sup_le_sup (box_mono inf_le_right le_top) (box_mono le_top inf_le_right)) (sup_le (box_mono inf_le_left le_rfl) (box_mono le_rfl inf_le_left))
  have c := Nat.cast_le (α := ℝ).2 (Submodule.finrank_mono c)
  have p := Nat.cast_le (α := ℝ).2 (Submodule.finrank_mono (inf_le_left : S ⊓ L ≤ S))
  have q := Nat.cast_le (α := ℝ).2 (Submodule.finrank_mono (inf_le_left : S' ⊓ L' ≤ S'))
  have := mul_le_mul (sub_le_sub_left hd _) (sub_le_sub_left hd' _) (sub_nonneg.2 q) (sub_nonneg.2 (hd.trans p))
  rw [show rows (swap j) (fun _ => L) = box j L ⊤ by simp [box, rows], show rows j (fun _ => L') = box j ⊤ L' by simp [box, rows]]
  change (_ - finrank ℂ ↥(_ ⊓ box j S S') : ℝ) ≤ _
  linarith

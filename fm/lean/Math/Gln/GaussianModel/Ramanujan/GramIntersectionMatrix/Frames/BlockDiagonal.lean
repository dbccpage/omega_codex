import Gln.GaussianModel.Ramanujan.GramIntersectionMatrix.Frames.Basic
import Gln.GaussianModel.Ramanujan.Tube.Components.BlockMatrices

noncomputable section
namespace RamanujanBound.Gram
open Matrix Tube Function Sum Module
variable {k S S' T : Type} [Field k] [CommRing S] [CommRing S'] [Fintype T] [DecidableEq T] {m₀ m r r' : ℕ} (e : Fin (m₀ + 1) ⊕ T ≃ Fin (m + 1))
  {I₀ K₀ : Finset (Fin (m₀ + 1))} {I K : Finset (Fin (m + 1))}

def pad : Matrix (Fin (m₀ + 1)) (Fin (m₀ + 1)) S →* Matrix (Fin (m + 1)) (Fin (m + 1)) S where
  toFun M := (fromBlocks M 0 0 1).submatrix e.symm e.symm
  map_one' := by simp
  map_mul' _ _ := by simp [fromBlocks_multiply]

@[simp] theorem pad_apply (M : Matrix _ _ S) (x y) : pad e M (e x) (e y) = fromBlocks M 0 0 1 x y := by simp [pad]

theorem pad_map {f : S → S'} (zero : f 0 = 0) (one : f 1 = 1) (M) : (pad e M).map f = pad e (M.map f) :=
  Matrix.ext <| e.surjective.forall₂.2 <| by rintro (i | i) (j | j) <;> simp [one_apply, apply_ite f, *]

theorem keeps_pad (h : ∀ i, e (inl i) ∈ K ↔ i ∈ K₀) {M : Matrix _ _ S} : Keeps K (pad e M) ↔ Keeps K₀ M := by
  simp only [Keeps, e.surjective.forall]
  simp [h, one_apply]; grind

theorem keeps_pow (h : ∀ i, e (inl i) ∈ K ↔ i ∈ K₀) (ne : r ≠ 0) {A B : GL (Fin (m₀ + 1)) S} :
    Keeps K ((Units.map (pad (S := S) e) B)⁻¹.1 * (Units.map (pad (S := S) e) A).1.map (· ^ r)) ↔ Keeps K₀ (B⁻¹.1 * A.1.map (· ^ r)) := by
  simp only [Units.coe_map, Units.coe_map_inv, pad_map e (f := (· ^ r : S → S)) (zero_pow ne) (one_pow _), ← map_mul, keeps_pad e h]

variable (I₀ I) in
structure Fits (r r' : ℕ) : Prop where
  zero : e (inl 0) = 0
  mem (i) : e (inl i) ∈ I ↔ i ∈ I₀
  pos : r ≠ 0
  pos' : r' ≠ 0

theorem finrank_restrict (h : ∀ i, e (inl i) ∈ K ↔ i ∈ K₀) {A : GL _ k} (low : ∀ t, e (inr t) ∈ K → Pi.single (e (inr t)) 1 ∈ cols A K)
    (high : ∀ t, e (inr t) ∉ K → ∀ v ∈ cols A K, v (e (inr t)) = 0) : finrank k ((cols A K).map (LinearMap.funLeft k k (e ∘ inl))) = K₀.card := by
  let J := K₀.image (e ∘ inl)
  have sub : J ⊆ K := by simp [J, Finset.image_subset_iff, h]
  have ker : cols A K ⊓ (LinearMap.funLeft k k (e ∘ inl)).ker = cols 1 (K \ J) := by
    refine le_antisymm ?_ ?_
    · rintro v ⟨a, b⟩
      refine mem_cols.2 (e.surjective.forall.2 ?_)
      rintro (i | t) n
      · simpa using congr($b i)
      · simpa using high t (by simpa [J] using n) v a
    · refine Submodule.span_le.2 (Set.image_subset_iff.2 (e.surjective.forall.2 ?_))
      rintro (i | t) n <;> simp [J, h] at n
      rw [Set.mem_preimage, show (1 : GL _ k).1.col (e (inr t)) = Pi.single (e (inr t)) 1 by ext; simp [one_apply, Pi.single_apply]]
      exact ⟨low t n, by ext; simp⟩
  have := ((LinearMap.funLeft k k (e ∘ inl)).domRestrict (cols A K)).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype, ker, finrank_cols,
    finrank_cols, ← Finset.card_sdiff_add_card_eq_card sub, Finset.card_image_of_injective _ (e.injective.comp inl_injective)] at this
  omega

namespace Fits
variable {e} (h : Fits e I₀ I r r') {w w' : Frame S r r' I₀}
include h

omit [Fintype T] [DecidableEq T] in
theorem mem' (i) : e (inl i) ∈ insert 0 I ↔ i ∈ insert 0 I₀ := by simp [← h.zero, h.mem]

def frame (w : Frame S r r' I₀) : Frame S r r' I where
  A := Units.map (pad (S := S) e) w.A
  B := Units.map (pad (S := S) e) w.B
  upper := by rw [keeps_pow e h.mem' h.pos]; exact w.upper
  lower := by rw [keeps_pow e h.mem h.pos']; exact w.lower

theorem frame_map (f : S →+* S') : (h.frame w).map f = h.frame (w.map f) :=
  Frame.ext (Units.ext (pad_map e f.map_zero f.map_one _)) (Units.ext (pad_map e f.map_zero f.map_one _))

theorem rel_frame (b) : (rel (h.frame w) (h.frame w') b).1 = pad e (rel w w' b).1 := by cases b <;> exact (map_mul ..).symm

theorem same_frame : (h.frame w).Same (h.frame w') ↔ w.Same w' := by
  simp only [same_iff, rel_frame, triangular_iff, keeps_pad e h.mem, keeps_pad e h.mem']

theorem splits (t) : (h.frame w).Splits (e (inr t)) := e.surjective.forall.2 <| by
  rintro (i | i) <;> simp +contextual [frame, one_apply, eq_comm (a := t)]

theorem exists_pad (zero : 0 ∉ I₀) {A : GL _ k} (low : ∀ t, e (inr t) ∈ I → Pi.single (e (inr t)) 1 ∈ cols A I)
    (high : ∀ t, e (inr t) ∉ I → ∀ v ∈ cols A (insert 0 I), v (e (inr t)) = 0) :
    ∃ A₀ : GL _ k, (A⁻¹ * Units.map (pad e) A₀).1.BlockTriangular (block I) := by
  have le : cols A I ≤ cols A (insert 0 I) := Submodule.span_mono (Set.image_mono (by simp))
  have ins t : e (inr t) ∈ insert 0 I ↔ e (inr t) ∈ I := by simp [← h.zero]
  have high₁ t n v (m : v ∈ cols A I) := high t n v (le m)
  have high₂ t n := high t (mt (ins t).2 n)
  obtain ⟨A₀, a, b⟩ := exists_cols (Submodule.map_mono le) zero (finrank_restrict e h.mem low high₁)
    ((finrank_restrict e h.mem' (fun t m => le (low t ((ins t).1 m))) high₂).trans (Finset.card_insert_of_notMem zero))
  have key {K₀ K} (mem : ∀ i, e (inl i) ∈ K ↔ i ∈ K₀) (high : ∀ t, e (inr t) ∉ K → ∀ v ∈ cols A K, v (e (inr t)) = 0)
      (c : cols A₀ K₀ = (cols A K).map (LinearMap.funLeft k k (e ∘ inl))) : Keeps K (A⁻¹ * Units.map (pad e) A₀).1 := by
    refine cols_eq.1 (cols_eq.2 (cols_le.1 fun v m => mem_cols.2 (e.surjective.forall.2 ?_))).symm
    simp only [Units.coe_map_inv, mulVec, dotProduct, ← e.sum_comp, Fintype.sum_sum_type]
    rintro (i | t) n
    · simpa [mulVec, dotProduct] using mem_cols.1 (c.ge ⟨v, m, rfl⟩) i (mt (mem i).2 n)
    · simpa [one_apply] using high t n v m
  exact ⟨A₀, triangular_iff.2 ⟨key h.mem high₁ a, key h.mem' high₂ b⟩⟩

theorem exists_same (zero : 0 ∉ I₀) (hr : IsPower k r) (hr' : IsPower k r') {w : Frame k r r' I}
    (low : ∀ t, e (inr t) ∈ I → Pi.single (e (inr t)) 1 ∈ cols w.A I) (high : ∀ t, e (inr t) ∉ I → ∀ j ∈ insert 0 I, w.A.1 (e (inr t)) j = 0) :
    ∃ u, w.Same (h.frame u) := by
  obtain ⟨σ, hσ⟩ := hr k
  obtain ⟨σ', hσ'⟩ := hr' k
  have span {A : GL _ k} {K : Finset _} {i : Fin (m + 1)} (z : ∀ j ∈ K, A.1 i j = 0) : ∀ v ∈ cols A K, v i = 0 := fun _ m =>
    Submodule.span_le (s := A.1.col '' K) (p := (LinearMap.proj (R := k) i).ker).2 (Set.image_subset_iff.2 z) m
  have lower : cols (.map σ' w.B) I = cols w.A I := cols_eq.2 (show Keeps I (_ * w.B.1.map σ') from hσ' ▸ w.lower)
  have upper : cols (.map σ w.A) _ = cols w.B _ := cols_eq.2 (show Keeps (insert 0 I) (_ * w.A.1.map σ) from hσ ▸ w.upper)
  obtain ⟨A, a⟩ := h.exists_pad zero low fun t n => span (high t n)
  obtain ⟨B, b⟩ := h.exists_pad zero (A := w.B)
    (fun t m => (comp_mem_cols σ').1 (by rw [lower]; convert low t m; ext; simp [Pi.single_apply]))
    fun t n => upper ▸ span fun j m => by simp [high t n j m]
  obtain ⟨⟨_, _, up, lo⟩, s, eq⟩ := exists_change hr hr' w (fun c => (mat w c)⁻¹ * Units.map (pad e) (cond c A B))
    (by rintro (_ | _) <;> assumption)
  simp only [mul_inv_cancel_left, Bool.forall_bool, mat, cond] at eq
  obtain ⟨rfl, rfl⟩ := eq
  exact ⟨⟨A, B, (keeps_pow e h.mem' h.pos).1 up, (keeps_pow e h.mem h.pos').1 lo⟩, s⟩
end Fits
end RamanujanBound.Gram

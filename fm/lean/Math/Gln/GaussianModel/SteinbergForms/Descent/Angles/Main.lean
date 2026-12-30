import Gln.GaussianModel.SteinbergForms.Descent.Angles.ConeMassBound
import Gln.GaussianModel.SteinbergForms.Descent.Angles.FactorBlocks
import Gln.GaussianModel.SteinbergForms.Descent.Angles.ProductsStretches

noncomputable section

namespace SteinbergForms.Descent.Angle
open SteinbergRankThree.Picard.Slices Angles Filter Topology Real Finset Form

universe u
variable {I : Type} [DecidableEq I] {C : Type u} [Triangles C]
  {h s n : ℕ} (c : (Fin h × Fin s) × Fin n ↪ I) (e : Fin h ↪ I) {γ η : ℝ} (P : Finset ((Fin h × Fin s) × Fin n)) (T : Finset (Fin h))

theorem moves_compl {α : Type} [Fintype α] [DecidableEq α] (f : Finset α → Angles C) (H : ∀ P, ∀ k ∉ P, Moves (f (insert k P)) (f P) (-η) η) (P) :
    Moves (f univ) (f P) (-(#Pᶜ * η)) (#Pᶜ * η) := by
  obtain ⟨Q, rfl⟩ := compl_surjective P
  rw [compl_compl]
  induction Q using Finset.induction with
  | empty => simpa using Moves.of_le le_rfl
  | insert k Q n ih =>
    have := H (insert k Q)ᶜ k (by simp)
    rw [insert_compl_insert n] at this
    rw [card_insert_of_notMem n, Nat.cast_succ]
    exact (ih.trans this).mono

theorem card_picked_le (pick : Fin h → Fin n) : #(unselectedIndices (s := s) pick)ᶜ ≤ h * s := by
  simpa using card_le_card_of_injOn (s := (unselectedIndices (s := s) pick)ᶜ) (t := univ) Prod.fst (by simp) fun a p b q _ => by simp [unselectedIndices] at p q; grind

theorem moves_vertex (h s : ℕ) (p : 0 < η) : ∀ᶠ γ in 𝓝[>] 0, ∀ (I : Type) [DecidableEq I] [Fintype I] (n) (c : (Fin h × Fin s) × Fin n ↪ I),
    ∃ M > 0, ∀ (C : Type u) [Triangles C] (K : Conditions I C) (pick T S θ E),
      (K.at (vertex c γ (unselectedIndices pick) T) S).above (θ + η) E ≤ M * (K.at (factor c γ) S).above θ E ∧
        (K.at (vertex c γ (unselectedIndices pick) T) S).below (θ - η) E ≤ M * (K.at (factor c γ) S).below θ E := by
  obtain ⟨δ, q, small⟩ := exists_pos_mul_lt (lt_min (half_pos p) pi_pos) (4 * (h * s) + h + 4)
  obtain ⟨_, _⟩ := lt_min_iff.1 small
  have : 0 ≤ (4 * (h * s) + h) * δ := by positivity
  obtain ⟨k, _, uni⟩ := exists_uniform.{u} (half_pos p)
  filter_upwards [moves_step.{u} q (by linarith), self_mem_nhdsWithin] with γ m pγ I _ _ n c
  have H := isHeavy_vertex_of_pos c univ univ pγ
  obtain ⟨M, _, l⟩ := H.total_le.{u}
  obtain ⟨N, _, hN⟩ := ((eventually_gt_atTop 0).and
    (eventually_all.2 fun P => eventually_all.2 fun T => eventually_ge_atTop (spread (vertex c γ P T) (factor c γ)))).exists
  refine ⟨k * (N * M), by positivity, fun C _ K pick T S θ E => ?_⟩
  have x := moves_compl (fun P => K.at (vertex c γ P univ) S) (fun P => (m K c P S).1) (unselectedIndices pick)
  have y := moves_compl (fun T => K.at (vertex c γ (unselectedIndices pick) T) S) (m K c _ S).2 T
  have : #(unselectedIndices (s := s) pick)ᶜ * (4 * δ) + #Tᶜ * δ ≤ η / 2 := by grw [card_picked_le, card_le_univ]; simp; linarith
  rw [← add_halves η]
  refine uni (H.cuts K S) (x.trans y).mono (by positivity) (fun E => ?_) θ E
  have := (K.at (factor c γ) S).mass_nonneg E
  have := spread_pos (vertex c γ (unselectedIndices pick) T) (factor c γ)
  grw [mass_le_spread K (F := factor c γ) (isHeavy_vertex_of_pos c _ T pγ).stable (by simp), l, hN, mul_assoc]

theorem sum_defect_le (h s : ℕ) (p : 0 < γ) : ∃ M > 0, ∀ (I : Type) [DecidableEq I] [Fintype I] (n) (c : (Fin h × Fin s) × Fin n ↪ I)
    (C : Type u) [Triangles C] (K : Conditions I C) (i : Fin h → Fin s) (S₀) (S : (Fin h → Fin n) → Finset I) (E),
    (∀ pick, ∀ k ∉ univ.map c, k ∈ S pick ↔ k ∈ S₀) →
      ∑ pick, (K.at (delta (univ.image fun b => c ((b, i b), pick b)) + plain ((unselectedIndices pick).map c) fun _ => bias γ) (S pick)).mass E ≤
        M * √n ^ h * (K.at (factor c γ) S₀).mass E := by
  obtain ⟨M, one, toss⟩ := exists_mass_le_pow_mul_mass_plain.{u} p
  refine ⟨M ^ (h * s) * (√(s + 1) / γ) ^ h, by positivity, fun I _ _ n c C _ K i S₀ S E o => ?_⟩
  have mem (b j) : c ((b, i b), j) ∈ part c univ b := by simp [part]
  have := sum_mass_le K (G := 0) (V := fun b => heavy (part c univ b) (fun _ => bias γ) (fun _ => γ) Complex.I)
    (W := fun b j => plain ((part c univ b).erase (c ((b, i b), j))) (fun _ => bias γ) + delta {c ((b, i b), j)}) (part c univ)
    (fun b => ⟨IsBlockProduct.weak (.heavy (fun _ _ => ⟨p, p.le⟩) one_pos), Subset.rfl⟩)
    (fun b j => ⟨(isHeavy_plain_const _ p).weak.add (weak_delta _) (by simp), by simp [mem]⟩) (disjoint_part c _ _) (M := √(s + 1) / γ * √n) (by positivity)
    (S := S₀) (E := E) (fun b G H d => by
      refine le_trans ?_ ((H.sum_delta_le K d p S₀ E).trans (mul_le_mul_of_nonneg_right ?_ (mass_nonneg ..)))
      · refine le_of_eq_of_le ?_ (sum_le_sum_of_subset_of_nonneg (s := univ.image fun j => c ((b, i b), j)) (by simp [image_subset_iff, mem])
          fun _ _ _ => mass_nonneg ..)
        rw [sum_image (by simp [Function.Injective])]; simp only [add_assoc]
      have : #(part c univ b) ≤ s * n := by
        simpa [part] using card_le_card_of_injOn (s := {k : (Fin h × Fin s) × Fin n | k.1.1 = b}) (t := univ) (fun k => (k.1.2, k.2)) (by simp)
          fun a p b q _ => by simp at p q; grind
      grw [this, div_mul_eq_mul_div, Nat.cast_mul, sqrt_mul s.cast_nonneg]; gcongr; linarith) (IsBlockProduct.const 0).weak (by simp)
  simp only [zero_add] at this
  grw [mul_assoc (M ^ _), ← mul_pow, mul_assoc, show factor c γ = ∑ b, heavy (part c univ b) (fun _ => bias γ) (fun _ => γ) Complex.I by simp [vertex, part],
    ← this, mul_sum]
  refine sum_le_sum fun pick _ => ?_
  let e : Fin h ↪ I := ⟨fun b => c ((b, i b), pick b), fun _ _ => by simp +contextual⟩
  have he (b) : e b = c ((b, i b), pick b) := rfl
  let X := univ.biUnion fun b => (part c univ b).erase (e b)
  have hX (x) : x ∈ X ↔ ∃ k, c k = x ∧ ∀ b, ((b, i b), pick b) ≠ k := by
    simp only [X, he, part, mem_biUnion, mem_erase, Finset.mem_map]
    refine ⟨by grind, ?_⟩
    rintro ⟨k, rfl, n⟩
    exact ⟨k.1.1, mem_univ _, c.injective.ne (n _).symm, k, by simp, rfl⟩
  have sub : (unselectedIndices pick).map c ⊆ X := fun x m => by
    obtain ⟨k, m, rfl⟩ := Finset.mem_map.1 m
    exact (hX _).2 ⟨k, rfl, by grind [unselectedIndices]⟩
  have d : Disjoint (univ.map e) X := by simp [disjoint_left, hX, he, -Prod.exists, -Prod.forall]
  have card : #(X \ (unselectedIndices pick).map c) ≤ h * s := by
    grw [← card_picked_le pick, ← card_map c]
    refine card_le_card fun x m => ?_
    obtain ⟨k, rfl, -⟩ := (hX x).1 (mem_sdiff.1 m).1
    simpa using (mem_sdiff.1 m).2
  have eq : (delta (univ.map e) + plain ((unselectedIndices pick).map c) fun _ => bias γ) + plain (X \ (unselectedIndices pick).map c) (fun _ => bias γ) =
      ∑ b, (plain ((part c univ b).erase (e b)) (fun _ => bias γ) + delta {e b}) := by
    rw [sum_add_distrib, sum_delta, sum_plain fun _ _ n => (disjoint_part c univ univ n).mono (erase_subset ..) (erase_subset ..), add_rotate]
    congr 1; rw [add_comm]
    exact Form.ext (sdiff_union_of_subset sub) (funext fun _ => sum_sdiff sub)
  have l := toss K (J := X \ (unselectedIndices pick).map c) ((weak_delta (univ.map e)).add (isHeavy_plain_const ((unselectedIndices pick).map c) p).weak (d.mono_right sub))
    (disjoint_union_left.2 ⟨d.mono_right sdiff_subset, disjoint_sdiff⟩) (S pick) E
  rw [eq, map_eq_image e, at_congr K (F := ∑ _, _) (T := S₀) fun k n => o pick k (by rw [← biUnion_part]; simpa [he, mem, -biUnion_part] using n)] at l
  exact l.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one card) (mass_nonneg ..))

variable [Fintype I] (K : Conditions I C)

theorem vertex_le (p : 0 < γ) (S) : K.at (vertex c γ P T) S ≤ ∑ R ∈ P.powerset, rot (coef γ T R) (K.at (delta (R.map c)) (S \ P.map c)) := by
  have := blocks_le c P K (κ := fun b => if b ∈ T then Complex.I else Complex.I - γ) p (fun _ => by split <;> simp) (G := 0) (IsBlockProduct.const 0).weak (by simp)
    (sdiff_disjoint (t := S))
  simp only [zero_add] at this
  rw [at_congr K (T := S \ P.map c) (by rw [vertex_coins]; grind)]
  refine this.trans_eq (sum_congr rfl fun R _ => congrArg (fun x => rot (_ + x) _) (sum_congr rfl fun b _ => congrArg _ ?_))
  split <;> linear_combination -Complex.I_sq

theorem mass_wide_le (p : 0 < γ) (d : ∀ b k, e b ≠ c k) {R : Finset I} (r : Disjoint R (P.map c ∪ univ.map e)) (S) {E : C}
    (H : ∀ b (v : Weight I), v.IsStable → (K.σ ((delta {e b}).weight.mul v {e b})).mass E = 0) :
    (K.at (delta R + wide c e γ P) S).mass E ≤ γ ^ h * (K.at (delta R + plain (P.map c) fun _ => bias γ) (S \ univ.map e)).mass E := by
  rw [at_congr K (T := S \ univ.map e) (by rw [add_coins, wide_coins]; grind), wide_eq, ← biUnion_part, ← sum_plain (disjoint_part c P P)]
  simpa using sum_mass_le K (V := fun b => plain (part c P b) fun _ => bias γ) (W := fun b (_ : Unit) => extra (part c P b) (fun _ => bias γ) (fun _ => γ) (e b) γ) _
    (fun b => ⟨(isHeavy_plain_const _ p).weak, subset_insert ..⟩) (fun b _ => ⟨⟨_, tends_extra (fun _ _ => ⟨p, p.le⟩) p (notMem_part c e P d b b)⟩, Subset.rfl⟩)
    (disjoint_extra c e P d) p.le (S := S \ univ.map e) (E := E)
    (fun b G g o => by simpa using g.mass_extra_le K (τ := fun _ => bias γ) (fun _ _ => ⟨p, p.le⟩) p o (notMem_part c e P d b b) (by simp) (H b)) (weak_delta R)
    fun b => r.mono_right (insert_subset (by simp) ((part_subset ..).trans subset_union_left))

end SteinbergForms.Descent.Angle

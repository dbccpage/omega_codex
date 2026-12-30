import Gln.GaussianModel.FormsAsCovers.SheavesAsTuples.StableRankField.HiddenCopies

noncomputable section

namespace FormsAsCovers.Tuples.Stab
open GaussianFoundations GaussianFoundations.Laurent Lin.Sub Filter Topology Function
open GaussianFoundations.Galois (SitedFieldEmbedding)

variable {R : Type} [OpField R] {N : ℕ} {F F' : Finset Site} {x y : R} {S T : Set Site} {p : ℕ → Bool}

variable (R N) in
def chosen (F : Finset Site) : Subring R where
  carrier := {x | ∀ u : Fin (N + 1), Commute x (miss R u F) ∧ flips (· == u.1) • x * miss R u F = x * miss R u F}
  mul_mem' a b u := ⟨(a u).1.mul_left (b u).1, by rw [smul_mul', mul_assoc, (b u).2, mul_assoc, (b u).1.eq, ← mul_assoc, (a u).2, mul_assoc]⟩
  one_mem' := by simp
  add_mem' a b u := ⟨(a u).1.add_left (b u).1, by simp only [smul_add, add_mul, (a u).2, (b u).2]⟩
  zero_mem' := by simp
  neg_mem' a u := ⟨(a u).1.neg_left, by simp only [smul_neg, neg_mul, (a u).2]⟩

theorem mem_chosen (l : Lies (zone ∅ S T) x) (c : ∀ u : Fin (N + 1), Commute x (miss R u F)) : x ∈ chosen R N F := fun u => ⟨c u, by rw [flips_eq l]⟩

theorem chosen_mono {H} (m : x ∈ chosen R N F) (l : Lies (zone H S F) x) (sub : F ⊆ F') : x ∈ chosen R N F' := fun u => by
  rw [← Finset.union_sdiff_of_subset sub, miss_union Finset.disjoint_sdiff, ← mul_assoc, ← mul_assoc, (m u).2]
  exact ⟨(m u).1.mul_right (apart_zone l (lies_miss u _) (c := Finset.disjoint_coe.2 Finset.disjoint_sdiff)).commute, rfl⟩

theorem chosen_mv (m : x ∈ chosen R N F) (g π : Laurent.Sym) : mv g π • x ∈ chosen R N (F.image π) := fun u => by
  rw [← mv_miss (g := g), ← mul_smul, flips_mv, mul_smul, ← smul_mul', (m u).2, smul_mul']
  exact ⟨(m u).1.map (MulSemiringAction.toRingHom _ R _), rfl⟩

theorem chosen_flips (m : x ∈ chosen R N F) (p) : flips p • x ∈ chosen R N F := fun u => by
  rw [← flips_eq (p := p) (lies_miss u F), ← mul_smul, show flips _ * flips p = flips p * flips (· == u.1) by simp only [flips_mul, Bool.xor_comm],
    mul_smul, ← smul_mul', (m u).2, smul_mul']
  exact ⟨(m u).1.map (MulSemiringAction.toRingHom _ R _), rfl⟩

structure IsStage (A : Subring R) (r : R → ℝ) : Prop where
  mem {x : R} : Lies (zone ∅ .univ .univ) x → x ∈ A
  flips_mem (p : ℕ → Bool) {x : R} : x ∈ A → flips p • x ∈ A
  flips_eq (p : ℕ → Bool) {x : R} : x ∈ A → r (flips p • x) = r x
  split {x z : R} : x ∈ A → z ∈ A → IsIdempotentElem z → Commute x z → r x = r (x * z) + r (x * (1 - z))
  bound {x z : R} : x ∈ A → z ∈ A → 0 ≤ r (x * z) ∧ r (x * z) ≤ r z
  const {x : R} : Lies (zone ∅ .univ .univ) x → r x = ‖x‖

namespace IsStage
variable {A : Subring R} {r : R → ℝ} (h : IsStage A r) (d : Disjoint F F')
include h d

theorem step (u : Fin (N + 1)) (a : x ∈ A) (b : y ∈ A) (cx : Commute x (miss R u F) ∧ Commute x (miss R u F'))
    (cy : Commute y (miss R u F) ∧ Commute y (miss R u F')) (e : flips p • x * miss R u F = y * miss R u F) (f : x * miss R u F' = y * miss R u F') :
    |r x - r y| ≤ F.card / (N + 1) * (F'.card / (N + 1)) := by
  have l (F) : Lies (zone ∅ .univ .univ) (miss R u F) := widen (lies_miss u F)
  have l' (F : Finset Site) : Lies (zone ∅ ∅ F) (1 - miss R u F) := (lying R _).sub_mem (one_mem _) (lies_miss u F)
  have m (F) := h.mem (l F); have m' (F) := sub_mem A.one_mem (m F)
  have c := (apart_zone (l' F) (lies_miss u F') (c := by simpa)).commute
  have key {x} (a : x ∈ A) (cx : Commute x (miss R u F) ∧ Commute x (miss R u F')) :
      r x - r (x * miss R u F) - r (x * miss R u F' * (1 - miss R u F)) ∈ Set.Icc 0 (F.card / (N + 1) * (F'.card / (N + 1)) : ℝ) := by
    have := h.bound a (mul_mem (m' F) (m' F'))
    rw [h.const ((lying R _).mul_mem (widen (l' F)) (widen (l' F'))), (apart_zone (l' F) (l' F') (c := by simpa)).rank_mul, ← mul_assoc] at this
    rw [h.split a (m F) miss_idem cx.1, h.split (mul_mem a (m' F)) (m F') miss_idem (cx.2.mul_left c), c.right_comm]
    simpa using ⟨this.1, this.2.trans (by gcongr <;> exact norm_miss)⟩
  have p := key a cx; have q := key b cy
  rw [← h.flips_eq ‹ℕ → Bool› (mul_mem a (m F)), smul_mul', Stab.flips_eq (l F), e, f] at p
  rw [abs_le]; constructor <;> linarith [p.1, p.2, q.1, q.2]

theorem hybrid {S'} {H H'} (a : x ∈ A) (b : y ∈ A) (lx : Lies (zone H S F) x) (ly : Lies (zone H' S' F') y) (cx : x ∈ chosen R N F) (cy : y ∈ chosen R N F')
    (w : FreeRing (R ⊕ Bool)) :
    |r (FreeRing.lift (Sum.elim con (cond · x y)) w) - r (FreeRing.lift (Sum.elim con (cond · x (flips (· < N + 1) • y))) w)| ≤
      F.card * F'.card / (N + 1) := by
  let W (n : ℕ) : _ →+* R := FreeRing.lift (Sum.elim con (cond · x (flips (· < n) • y)))
  have all {C : Subring R} (c : ∀ x, con x ∈ C) (a : x ∈ C) (b : ∀ p, flips p • y ∈ C) (n w) : W n w ∈ C :=
    FreeRing.induction_on w (by simp) (by rintro (_ | _ | _) <;> simp [W, *]) (fun _ _ => by simpa using add_mem) fun _ _ => by simpa using mul_mem
  have lc (x : R) := lies_con (Nominal.lies x)
  have mem := all (fun x => h.mem (widen (lc x))) a fun p => h.flips_mem p b
  have comm (u : Fin (N + 1)) (n w) : Commute (W n w) (miss R u F) ∧ Commute (W n w) (miss R u F') := by
    have z {x z : R} : x ∈ Subring.centralizer {z} ↔ Commute x z := by simp [Subring.mem_centralizer_iff, commute_iff_eq, eq_comm]
    have c (F x) := z.2 (apart_zone (lc x) (lies_miss u F)).commute
    exact ⟨z.1 (all (c F) (z.2 (cx u).1) (fun p => z.2 (apart_zone (lies_flips (H' := .univ) ly (by simp)) (lies_miss u F)
      (c := by simpa using d.symm)).commute) n w),
      z.1 (all (c F') (z.2 (apart_zone lx (lies_miss u F') (c := by simpa)).commute) (fun p => z.2 (chosen_flips cy p u).1) n w)⟩
  have succ (n : ℕ) : flips (· < n + 1) • y = flips (· == n) • flips (· < n) • y := by
    rw [← mul_smul, flips_mul]; congr 2; ext; grind
  have eq (φ ψ : FreeRing (R ⊕ Bool) →+* R) {z} (c : ∀ w, Commute (ψ w) z) (e : ∀ i, φ (.of i) * z = ψ (.of i) * z) : φ w * z = ψ w * z :=
    FreeRing.induction_on w (by simp) e (by simp +contextual [add_mul]) fun v w p q => by
      rw [map_mul, map_mul, mul_assoc, q, mul_assoc, (c w).eq, ← mul_assoc, p, mul_assoc]
  suffices dist (r (W 0 w)) (r (W (N + 1) w)) ≤ F.card * F'.card / (N + 1) by simpa [W, Real.dist_eq] using this
  refine (dist_le_range_sum_of_dist_le (f := fun n => r (W n w)) (N + 1) fun {n} lt => h.step d ⟨n, lt⟩ (p := (· == n)) (mem ..) (mem ..) (comm ..) (comm ..)
    (eq ((MulSemiringAction.toRingHom _ R _).comp (W n)) _ (fun _ => (comm ..).1) ?_) (eq _ _ (fun _ => (comm ..).2) ?_)).trans_eq ?_
  · rintro (c | _ | _) <;> simp only [W, RingHom.comp_apply, FreeRing.lift_of]
    exacts [congrArg (· * _) (Stab.flips_eq (lc c)), congrArg (· * _) (succ n).symm, (cx ⟨n, lt⟩).2]
  · rintro (c | _ | _) <;> simp only [W, FreeRing.lift_of]
    exacts [rfl, (chosen_flips cy _ ⟨n, lt⟩).2.symm.trans (congrArg (· * _) (succ n).symm), rfl]
  · simp; field_simp

end IsStage

end FormsAsCovers.Tuples.Stab

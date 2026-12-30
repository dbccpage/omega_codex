import Gln.GaussianModel.Foundations.Classes.LinearRelations

namespace SteinbergRankThree.Separation.Matching
open GaussianFoundations Lin.Sub

variable {L : Lin} [Ranked L] {ι κ J : Type} [Finite ι] [Finite κ] [Finite J]

theorem rk_prod_sup (X : L.Sub (ι ⊕ κ)) (B A) : rk (B.prod A ⊔ X) = rk (B ⊔ X.map .fst) + rk (A ⊔ X.relImage B) := by
  have e : (B.prod A).map .fst = B := le_antisymm (map_le_iff.2 inf_le_left) fun x h => ⟨Sum.elim x 0, by simpa using h, by simp⟩
  rw [← rk_exact .fst (B.prod A ⊔ X), Lin.Sub.map_sup, e, add_comm, ← rk_map_eq (f := (.inr : Mat κ (ι ⊕ κ))) (X := A ⊔ _) (by simp [funext_iff])]
  congr 2; ext x; simp only [mem_inf, mem_sup, mem_map, mem_prod, mem_relImage, mem_comap, mem_bot]
  constructor
  · rintro ⟨⟨a, ⟨p, q⟩, b, r, rfl⟩, z⟩
    have z i : b (.inl i) = -a (.inl i) := eq_neg_of_add_eq_zero_right (by simpa using congrFun z i)
    refine ⟨_, ⟨_, q, fun k => b (.inr k), ⟨_, neg_mem p, ?_⟩, rfl⟩, by simp [funext_iff, z]⟩
    unfold Lin.Sub.Rel; convert r; simp [funext_iff, z]
  · rintro ⟨_, ⟨a, p, b, ⟨c, q, r⟩, rfl⟩, rfl⟩
    exact ⟨⟨Sum.elim (-c) a, ⟨neg_mem (s := B) q, p⟩, _, r, by simp [funext_iff]⟩, by simp [funext_iff]⟩

theorem exists_eq_exc_sub_exc_add (X : L.Sub (J × Unit ⊕ Unit)) : ∃ Y Z c, ∀ (B : J → L.Sub Unit) A,
    rk (A ⊔ X.relImage (pi B)) = exc (pi fun j : Option J => j.elim A B) Y - exc (pi B) Z + c := by
  let e : J × Unit ⊕ Unit ≃ Option J × Unit := ⟨Sum.elim (fun j => (j.1, ())) fun _ => (none, ()), fun j => j.1.elim (.inr ()) fun j => .inl (j, ()),
    by rintro (_ | _) <;> rfl, by rintro ⟨_ | _, _⟩ <;> rfl⟩
  refine ⟨X.reindex e, X.map .fst, rk X - rk (X.map .fst), fun B A => ?_⟩
  have : (pi fun j : Option J => j.elim A B) = ((pi B).prod A).reindex e := by ext; simp [Option.forall, e, and_comm]
  rw [this, exc, reindex_eq_map, reindex_eq_map, ← Lin.Sub.map_sup, ← reindex_eq_map, ← reindex_eq_map]
  simp only [rk_reindex, rk_prod_sup, exc]; ring

theorem dist_eq_rk_sup (A B : L.Sub ι) : dist A B = 2 * rk (A ⊔ B) - rk A - rk B := by linarith [dist_eq_rk A B, rk_sup_add_inf A B]

theorem exists_dist_eq_excess_combination (X : L.Sub (J × Unit ⊕ Unit)) : ∃ Y Z Z₁ Z₂ c, ∀ (B : J → L.Sub Unit) A,
    dist A (X.relImage (pi B)) = 2 * exc (pi fun j : Option J => j.elim A B) Y - 2 * exc (pi B) Z - exc (pi B) Z₁ + exc (pi B) Z₂ - rk A + c := by
  obtain ⟨Y, Z, c, h⟩ := exists_eq_exc_sub_exc_add X
  refine ⟨Y, Z, X.comap .inl, X.map .fst, 2 * c - rk (X.comap .inr), fun B A => ?_⟩
  rw [dist_eq_rk_sup, h, rk_relImage]; simp only [excess_eq_rank_sub_rank_inf₂]; ring

end SteinbergRankThree.Separation.Matching

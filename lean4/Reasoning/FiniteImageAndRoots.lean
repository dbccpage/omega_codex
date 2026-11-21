/-! Image defects and the square root obstruction in lowest terms. -/
namespace Reasoning.FiniteImageAndRoots

def imageList [DecidableEq β] (f : α → β) : List α → List β
  | [] => []
  | x::xs => let rest := imageList f xs; if f x ∈ rest then rest else f x :: rest

theorem image_mem [DecidableEq β] (f : α → β) (b : β) (xs : List α) :
    b ∈ imageList f xs ↔ ∃ a ∈ xs, f a = b := by
  induction xs generalizing b with
  | nil => simp [imageList]
  | cons x xs ih =>
    by_cases h : f x ∈ imageList f xs
    · rw [imageList,if_pos h,ih b]
      constructor
      · rintro ⟨a,ha,he⟩; exact ⟨a,.tail x ha,he⟩
      · rintro ⟨a,ha,he⟩
        rcases List.mem_cons.mp ha with rfl | hm
        · rw [← he]; exact (ih (f a)).mp h
        · exact ⟨a,hm,he⟩
    · rw [imageList,if_neg h,List.mem_cons,ih b]
      constructor
      · rintro (rfl | ⟨a,ha,rfl⟩)
        · exact ⟨x,.head _,rfl⟩
        · exact ⟨a,.tail _ ha,rfl⟩
      · rintro ⟨a,ha,rfl⟩
        rcases List.mem_cons.mp ha with rfl | hm
        · exact .inl rfl
        · exact .inr ⟨a,hm,rfl⟩

theorem image_bound [DecidableEq β] (f : α → β) (xs : List α) :
    (imageList f xs).length ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih => simp only [imageList,List.length_cons]; split <;> (try simp only [List.length_cons]) <;> omega

theorem full_image [DecidableEq β] (f : α → β) (xs : List α) :
    (imageList f xs).length = xs.length ↔ (xs.map f).Nodup := by
  induction xs with
  | nil => simp [imageList]
  | cons x xs ih =>
    have hm : f x ∈ imageList f xs ↔ f x ∈ xs.map f := (image_mem f _ xs).trans List.mem_map.symm
    have bound := image_bound f xs
    by_cases h : f x ∈ imageList f xs
    · have hh := hm.mp h
      simp [imageList,h,hh,show (imageList f xs).length ≠ xs.length+1 by omega]
    · have hh := fun hy => h (hm.mpr hy)
      simp only [imageList,if_neg h,List.length_cons,Nat.add_right_cancel_iff,List.map_cons,
        List.nodup_cons,ih]
      exact ⟨fun t => ⟨hh,t⟩,fun t => t.2⟩

/-- Enumerate X once. Injectivity on X says that no output occurs twice. -/
theorem defect_zero [DecidableEq β] (f : α → β) (xs : List α) :
    xs.length - (imageList f xs).length = 0 ↔ (xs.map f).Nodup := by
  rw [← full_image]
  constructor
  · intro h
    exact Nat.le_antisymm (image_bound f xs) (Nat.le_of_sub_eq_zero h)
  · intro h
    rw [h,Nat.sub_self]

theorem defect_iff_injective [DecidableEq β] (f : α → β) (xs : List α) (hx : xs.Nodup) :
    xs.length - (imageList f xs).length = 0 ↔ ∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b := by
  rw [defect_zero]
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp hx
    simp only [List.map_cons,List.nodup_cons]
    constructor
    · rintro ⟨no,rest⟩ a ha b hb he
      rcases List.mem_cons.mp ha with ax | am
      · subst a
        rcases List.mem_cons.mp hb with bx | bm
        · exact bx.symm
        · exact False.elim (no (List.mem_map.mpr ⟨b,bm,he.symm⟩))
      · rcases List.mem_cons.mp hb with bx | bm
        · subst b; exact False.elim (no (List.mem_map.mpr ⟨a,am,he⟩))
        · exact (ih nd).mp rest a am b bm he
    · intro inj
      constructor
      · rintro h
        obtain ⟨a,ha,he⟩ := List.mem_map.mp h
        exact fresh ((inj a (.tail x ha) x (.head _) he) ▸ ha)
      · exact (ih nd).mpr (fun a ha b hb he => inj a (.tail x ha) b (.tail x hb) he)

theorem dvd_of_square (n : Nat) (h : 3 ∣ n*n) : 3 ∣ n := by
  have rem := Nat.mod_lt n (by decide : 0<3)
  have z := Nat.mod_eq_zero_of_dvd h
  rw [Nat.mul_mod] at z
  apply Nat.dvd_of_mod_eq_zero
  have cases : n%3=0 ∨ n%3=1 ∨ n%3=2 := by omega
  rcases cases with h0|h1|h2
  · exact h0
  · rw [h1] at z; contradiction
  · rw [h2] at z; contradiction

theorem sqrt_three (a b : Nat) (coprime : a.gcd b = 1) : a*a ≠ 3*(b*b) := by
  intro h
  obtain ⟨k,hk⟩ := dvd_of_square a ⟨b*b,h⟩
  have h2 : b*b = 3*(k*k) := by
    subst a
    rw [show 3*k*(3*k) = 3*(3*(k*k)) by simp [Nat.mul_assoc,Nat.mul_left_comm]] at h
    exact (Nat.eq_of_mul_eq_mul_left (by decide : 0<3) h).symm
  have div := Nat.dvd_gcd (show 3 ∣ a from ⟨k,hk⟩) (dvd_of_square b ⟨k*k,h2⟩)
  rw [coprime] at div
  exact (by decide : ¬ 3 ∣ 1) div

end Reasoning.FiniteImageAndRoots

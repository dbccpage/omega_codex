import Gln.GaussianModel.MaassForms.Variety.Hull.Product
import Gln.GaussianModel.MaassForms.RichFields.Complement

namespace SteinbergRankThree.Pads.Shares
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hulls

variable {Ω : Lin} [Tensor Ω] {k k' F : SubField Ω} {A A' B B' C M N X Y Z : Ω.Sub Unit} {θ ν q : ℝ} {U T : Set Site}

structure Absorbed (k k' F : SubField Ω) (θ ν q : ℝ) (U T : Set Site) (A N B B' M Z : Ω.Sub Unit) : Prop where
  (le : k ≤ k') (le_field : k ≤ F) (rich : k'.Rich)
  learn {N A K : Ω.Sub Unit} {Λ c : ℝ} : F N → F A → 0 ≤ Λ → (∀ X, k X → On Uᶜ X → c ≤ exc N X + Λ * exc X A) →
    k' K → On Uᶜ K → c ≤ exc N K + Λ * exc K A
  (θ_pos : 0 < θ) (θ_le : θ ≤ 1) (ν_pos : 0 < ν) (q_pos : 0 < q)
  (countable : U.Countable) (disjoint : Disjoint U T)
  (top_mem : k N) (ker_mem : F B') (sum_mem : F M) (rel_mem : k Z)
  (on : On (U ∪ T)ᶜ A) (on_top : On T N) (on_ker : On T B) (on_ker' : On (U ∪ T) B') (on_rel : On Uᶜ Z)
  (ker_le : B' ≤ M) (rel_le : Z ≤ N)
  full : rawHull k' ν N B = ν * exc N B
  cost : exc N Z + 2 * ν * exc Z (B ⊔ A) ≤ (1 + 2 * θ) * ν * (exc N B * exc ⊤ A)
  near {Y : Ω.Sub Unit} : k Y → On Uᶜ Y → Y ≤ N → |exc Y B' - exc Y B * q| ≤ θ ^ 2 * exc N B * q
  near_sum {Y : Ω.Sub Unit} : k Y → On Uᶜ Y → Y ≤ N → |exc Y M - exc Y (B ⊔ A) * q| ≤ θ * exc N B * (exc ⊤ A * q)

theorem excess_sub_excess_le_of_le (l : X ≤ Y) (a : A ≤ B) : exc Y B - exc X B ≤ exc Y A - exc X A := by rw [← exc_sup_eq_sub_of_le l, ← exc_sup_eq_sub_of_le l]; gcongr

variable [Complete Ω]

theorem exists_generator (r : k.Rich) (a : old k A) (n : k N) (c : U.Countable) (oa : On Uᶜ A) (o : On Uᶜ N) :
    ∃ g, k g ∧ g ≤ N ∧ On Uᶜ g ∧ rk g = exc N A ∧ exc g A = exc N A := by
  obtain ⟨C, m, off, i⟩ := r.exists_isCompl_off ((old k).inf (le_baseConstantPart n) a) c (Class.inf _ o oa)
  have z : C ⊓ N ⊓ A = ⊥ := by rw [← i.inf_eq_bot]; ac_rfl
  have e : exc (C ⊓ N) A = exc N A := by
    have s : N ⊓ A ⊔ C ⊓ N = N := by rw [← sup_inf_assoc_of_le _ inf_le_left, i.sup_eq_top, top_inf_eq]
    rw [exc, exc, show C ⊓ N ⊔ A = N ⊔ A by order]
  exact ⟨_, k.inf m n, inf_le_right, Class.inf _ off o, by simp [← e, excess_eq_rank_sub_rank_inf₂ (C ⊓ N), z, rk_bot], e⟩

namespace Absorbed
variable (h : Absorbed k k' F θ ν q U T A N B B' M Z)
include h

theorem mul_exc_mul_exc_le_exc_inf_add_for_cost (y : k' Y) (x : k' X) (o : On Tᶜ Y) (c : On Tᶜ C) : ν * exc N B * exc Y C ≤ exc (N ⊓ Y) X + ν * exc X (B ⊔ C) :=
  h.full ▸ (le_unnormalisedHull_inf_sup h.rich h.ν_pos.le (h.le h.top_mem) y h.on_top h.on_ker o c).trans (rawHull_le h.ν_pos.le x)

theorem lower (y : k' Y) (o : On (U ∪ T)ᶜ Y) : (exc Y A - 4 * θ * exc ⊤ A) * exc N B * q ≤ exc (N ⊓ Y) M := by
  have p := h.ν_pos
  have := h.q_pos
  have a : On Tᶜ A := by sites [h.on]
  have l := h.learn (c := ν * (1 - θ) * exc N B * exc ⊤ A) (h.le_field h.top_mem) h.sum_mem (div_pos p this).le (fun X x u => by
    have b := h.mul_exc_mul_exc_le_exc_inf_add_for_cost k'.top (h.le (k.inf h.top_mem x)) (Class.top _) a
    have n := (abs_le.1 (h.near_sum (k.inf h.top_mem x) (by sites [h.on_top, h.disjoint]) inf_le_left)).1
    rw [inf_top_eq, excess_self_inf₃] at b
    have m := excess_mono₃ (inf_le_right : N ⊓ X ≤ X) (le_refl M)
    field_simp
    linear_combination q * b + ν * (n + m)) (k'.sup (h.le h.rel_mem) (k'.inf (h.le h.top_mem) y)) (by sites [h.on_top, h.disjoint, h.on_rel])
  grw [exc_sup_eq_sub_of_le inf_le_left, excess_sup_le₂] at l
  field_simp at l
  refine le_of_mul_le_mul_left ?_ p
  linear_combination l + q * (h.cost + h.mul_exc_mul_exc_le_exc_inf_add_for_cost (C := A) y (h.le h.rel_mem) (by sites) a) + ν * (abs_le.1 (h.near_sum h.rel_mem h.on_rel h.rel_le)).2

theorem upper : ∃ K, k K ∧ K ≤ N ∧ On T K ∧ (1 - 2 * θ) * exc N B ≤ exc K B ∧
    ∀ {Y}, k' Y → On (U ∪ T)ᶜ Y → exc (K ⊓ Y) M ≤ (exc Y A + 6 * θ * exc ⊤ A) * exc N B * q := by
  have p := h.ν_pos
  have := h.θ_pos
  obtain ⟨u, pos, rfl⟩ : ∃ u > 0, u * ν = q := ⟨_, div_pos h.q_pos p, div_mul_cancel₀ q p.ne'⟩
  have t : 0 < (1 + θ) * u := by positivity
  obtain ⟨K, m, on, -⟩ := exists_isPetridis k t.le h.countable (Class.top _) N B'
  replace on := on T h.on_top (by sites [h.on_ker'])
  have off : On Uᶜ N := by sites [h.on_top, h.disjoint]
  have min {Y} (y : k' Y) (l : Y ≤ N) (o : On Uᶜ Y) : exc K B' - (1 + θ) * u * rk K ≤ exc Y B' - (1 + θ) * u * rk Y := by
    generalize (1 + θ) * u = s at t m
    have c := h.learn (c := exc N K + s⁻¹ * exc K B') (h.le_field h.top_mem) h.ker_mem (inv_pos.2 t).le (fun X x o => by
      have b := m.min (k.inf h.top_mem x) inf_le_left (Class.inf _ off o)
      simp only [inf_top_eq] at b
      rw [excess_of_ge₂ m.le, excess_eq_rank_sub_rank_inf₂ N]
      field_simp
      linarith [excess_mono₃ (inf_le_right : N ⊓ X ≤ X) (le_refl B')]) y o
    rw [excess_of_ge₂ m.le, excess_of_ge₂ l] at c
    field_simp at c
    linarith
  refine ⟨K, m.mem, m.le, on, le_of_mul_le_mul_left ?_ (mul_pos this h.q_pos), fun {Y} y o => ?_⟩
  · linear_combination min (h.le h.top_mem) le_rfl off + (abs_le.1 (h.near m.mem m.off m.le)).1 + (abs_le.1 (h.near h.top_mem off le_rfl)).2 +
      (1 + θ) * u * (h.full.ge.trans (rawHull_le p.le (h.le m.mem)) + excess_of_ge₂ m.le)
  have petridis := IsPetridis.exc_le_petridis (k := k') (P := ⊤) (t := (1 + θ) * u)
    ⟨h.countable, Class.top _, h.le m.mem, m.le, m.off, fun y l o => by simpa only [inf_top_eq] using min y l o⟩
    h.rich Set.subset_union_left (On.inr on) h.on_ker' y o (h.le h.rel_mem) h.on_rel
  rw [inf_top_eq, inf_top_eq] at petridis
  have quot := h.mul_exc_mul_exc_le_exc_inf_add_for_cost (C := A ⊔ Y) k'.top (k'.sup (h.le h.rel_mem) (k'.inf (h.le m.mem) y)) (Class.top _) (by sites [h.on])
  rw [inf_top_eq, exc_sup_eq_sub_of_le le_top, exc_sup_eq_sub_of_le (inf_le_left.trans m.le), ← sup_assoc] at quot
  have z := (excess_mono₃ (sup_le_sup_left (inf_le_right : K ⊓ Y ≤ Y) Z) le_rfl).trans (excess_sup_right_le Z (B ⊔ A) Y)
  have := exc_nonneg N B
  have := exc_nonneg ⊤ A
  grw [excess_triangle₄ (K ⊓ Y) (B' ⊔ Z) M, excess_sup_le₂, excess_eq_zero₂.2 h.ker_le]
  linear_combination petridis + (1 + θ) * u * (quot + ν * z + h.cost) + (abs_le.1 (h.near_sum h.rel_mem h.on_rel h.rel_le)).2 +
    θ * u * ν * (exc N B * excess_mono₃ (le_top : Y ≤ ⊤) (le_refl A) + 2 * exc N B * exc ⊤ A * h.θ_le + exc_nonneg Z (B ⊔ A))

theorem share (r : k.Rich) (b : old k B) (a : old k' A) (c : T.Countable) (pos : 0 < exc N B) (o' : On Tᶜ A') (l : A' ≤ M)
    (e : exc ⊤ A' = exc ⊤ A * q) (y : k' Y) (o : On (U ∪ T)ᶜ Y) : |exc Y A' - exc Y A * q| ≤ 9 * θ * (exc ⊤ A * q) := by
  obtain ⟨_, _, _, _, _, _, _, _⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ := ⟨h.θ_pos, h.q_pos, h.on, h.on_top, h.on_ker, h.on_ker', h.disjoint, exc_nonneg ⊤ A⟩
  obtain ⟨K, m, le, on, share, upper⟩ := h.upper
  obtain ⟨Y₀, y₀, sub, o₀, size, same⟩ := exists_generator h.rich a y (h.countable.union c) h.on o
  obtain ⟨S, s, cS, all⟩ := On.exists_countable_family (S := Tᶜ) (X := ![A, A', Y, Y₀]) (by
    simp only [Fin.forall_fin_succ]; simp; refine ⟨?_, ?_, ?_, ?_⟩ <;> sites)
  obtain ⟨_, _, _, _⟩ : On S A ∧ On S A' ∧ On S Y ∧ On S Y₀ := ⟨all 0, all 1, all 2, all 3⟩
  clear all
  obtain ⟨g, mem, gK, off, rank, gen⟩ := exists_generator r b m (h.countable.union cS) (by sites) (by sites)
  have gN := gK.trans le
  have mul {X} (x : On S X) : exc (g ⊓ X) A' = exc X A' * exc K B := by rw [inf_comm, excess_inf_eq_mul_rk₂ x ‹_› (by sites), rank]
  rw [abs_sub_le_iff]
  constructor <;> refine le_of_mul_le_mul_left ?_ pos
  · have n := (abs_le.1 (h.near_sum mem (by sites) gN)).1
    have d := excess_sub_excess_le_of_le (inf_le_inf_left g (le_top : Y ≤ ⊤)) l
    rw [← inf_top_eq g, excess_inf_sup_of_on_compl₂ (S := Sᶜ) (by sites) (by sites) (Class.top _) (by sites), gen] at n
    rw [mul ‹On S Y›, mul (Class.top _), e] at d
    have top := (excess_mono₃ (le_top : Y ≤ ⊤) (le_refl A')).trans e.le
    linear_combination n + d + upper y o + excess_mono₃ (inf_le_inf_right Y gK) (le_refl M) + mul_le_mul_of_nonneg_left share (exc_nonneg Y A') +
      2 * θ * exc N B * top
  · have d := excess_sub_excess_le_of_le (inf_le_inf_right Y₀ gN) h.ker_le
    rw [excess_inf_eq_mul_rk₂ (S := U ∪ T) (A := B') (N := N) (by sites) (by sites) o₀,
      excess_inf_eq_mul_rk₂ (S := U ∪ Sᶜ) (A := B') (by sites) (by sites) (by sites), size] at d
    have rest : exc N B' - exc g B' ≤ 4 * θ * exc N B * q := by
      linear_combination (abs_le.1 (h.near mem (by sites) gN)).1 + (abs_le.1 (h.near h.top_mem (by sites) le_rfl)).2 +
        q * (share - gen) + 2 * θ * exc N B * q * h.θ_le
    have last : exc (g ⊓ Y₀) M ≤ exc Y A' * exc N B := by
      refine (excess_mono₃ le_rfl l).trans ((mul ‹_›).le.trans (mul_le_mul ?_ ?_ (exc_nonneg ..) (exc_nonneg ..))) <;> gcongr
    have : 0 ≤ θ * exc N B * exc ⊤ A * q := by positivity
    linear_combination h.lower y₀ o₀ - exc N B * q * same + d + last + mul_le_mul_of_nonneg_left rest (exc_nonneg Y A) +
      4 * θ * exc N B * q * excess_mono₃ (le_top : Y ≤ ⊤) (le_refl A) + this

end Absorbed
end SteinbergRankThree.Pads.Shares

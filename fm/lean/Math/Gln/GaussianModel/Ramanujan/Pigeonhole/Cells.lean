import Gln.GaussianModel.Ramanujan.Pigeonhole.GeneralRanks
import Gln.GaussianModel.Ramanujan.Pigeonhole.Entropy

noncomputable section
namespace RamanujanBound.Pigeon
open CategoryTheory Limits Finset Preadditive

attribute [local instance] Abelian.hasFiniteBiproducts

section
variable {B D : Type*} [Category B] [Abelian B] [Category D] [Abelian D] (Φ : Bool → B ⥤ D) [∀ b, (Φ b).Additive] {ι : Type} [Fintype ι] {P Q : B}

theorem defect_sum {μ : Type} (s : Finset μ) (g : μ → (P ⟶ Q)) (φ ψ) : defect Φ (∑ j ∈ s, g j) φ ψ = ∑ j ∈ s, defect Φ (g j) φ ψ := by
  simp [defect, Preadditive.sum_comp, comp_sum]

theorem defect_sub (f g : P ⟶ Q) (φ ψ) : defect Φ (f - g) φ ψ = defect Φ f φ ψ - defect Φ g φ ψ := by simp [defect]; abel

structure Pieces (e : ι → (P ⟶ P)) where
  obj : ι → B
  i (j) : obj j ⟶ P
  r (j) : P ⟶ obj j
  ir (j) : i j ≫ r j = 𝟙 _
  ri (j) : r j ≫ i j = e j
  zero {j k} : j ≠ k → i j ≫ r k = 0

omit [Fintype ι] in
theorem _root_.RamanujanBound.SetRules.pieces {𝔅 : Type} [BooleanAlgebra 𝔅] {e : 𝔅 → (P ⟶ P)} (h : SetRules e) {c : ι → 𝔅}
    (d : Pairwise (Function.onFun Disjoint c)) : Nonempty (Pieces fun j => e (c j)) := by
  choose X i r ir ri using fun j => IsIdempotentComplete.idempotents_split P _ (h.idem (c j))
  refine ⟨X, i, r, ir, ri, fun {j k} n => ?_⟩
  simpa [← ri, ir, reassoc_of% ir] using i j ≫= h.disjoint (d n) =≫ r k

namespace Pieces
variable {e : ι → (P ⟶ P)} {e' : ι → (Q ⟶ Q)} (p : Pieces e) (q : Pieces e') {Φ} (φ : ∀ j, (Φ true).obj (p.obj j) ⟶ (Φ false).obj (p.obj j))
  (ψ : ∀ j, (Φ true).obj (q.obj j) ⟶ (Φ false).obj (q.obj j))

def glue : (Φ true).obj P ⟶ (Φ false).obj P := ∑ j, (Φ true).map (p.r j) ≫ φ j ≫ (Φ false).map (p.i j)

@[reassoc] theorem i_glue (j) : (Φ true).map (p.i j) ≫ p.glue φ = φ j ≫ (Φ false).map (p.i j) := by
  simp only [glue, comp_sum, ← Functor.map_comp_assoc]
  rw [Fintype.sum_eq_single j fun k n => by simp [p.zero n.symm], p.ir]; simp

@[reassoc] theorem glue_r (j) : p.glue φ ≫ (Φ false).map (p.r j) = (Φ true).map (p.r j) ≫ φ j := by
  simp only [glue, Preadditive.sum_comp, Category.assoc, ← Functor.map_comp]
  rw [Fintype.sum_eq_single j fun k n => by simp [p.zero n], p.ir]; simp

theorem defect_glue {j k} (g : p.obj j ⟶ q.obj k) :
    defect Φ (p.r j ≫ g ≫ q.i k) (p.glue φ) (q.glue ψ) = (Φ true).map (p.r j) ≫ defect Φ g (φ j) (ψ k) ≫ (Φ false).map (q.i k) := by
  simp [defect, i_glue, glue_r_assoc]

theorem defect_self (j) : defect Φ (e j) (p.glue φ) (p.glue φ) = 0 := by
  have := p.defect_glue p φ φ (𝟙 (p.obj j))
  rw [Category.id_comp, p.ri] at this; rw [this]; simp [defect]

theorem defect_off {g : P ⟶ P} (a : ∀ j, g ≫ e j = 0) (b : ∀ j, e j ≫ g = 0) : defect Φ g (p.glue φ) (p.glue φ) = 0 := by
  replace a (j) : g ≫ p.r j = 0 := by simpa [← p.ri, p.ir] using a j =≫ p.r j
  replace b (j) : p.i j ≫ g = 0 := by simpa [← p.ri, reassoc_of% p.ir] using p.i j ≫= b j
  simp only [defect, glue, comp_sum, Preadditive.sum_comp, Category.assoc, ← Functor.map_comp, ← Functor.map_comp_assoc, a, b]; simp

theorem isoError_glue [SemiLength D] {ε : ℝ} (h : ∀ b, rank ((Φ b).map (𝟙 P - ∑ j, e j)) ≤ ε) : isoError (p.glue φ) ≤ ∑ j, isoError (φ j) + 2 * ε := by
  have a (b) : len ((Φ b).obj P) ≤ ε + ∑ j, len ((Φ b).obj (p.obj j)) := by
    refine le_of_eq_of_le (by simp) ((rank_add_le _ (∑ j, (Φ b).map (e j))).trans (add_le_add (h b) ((rank_sum_le ..).trans (sum_le_sum fun j _ => ?_))))
    simpa only [← Functor.map_comp, p.ri] using rank_comp_le_mid ((Φ b).map (p.r j)) ((Φ b).map (p.i j))
  have b : ∑ j, rank (φ j) ≤ rank (p.glue φ) := by
    refine le_of_eq_of_le (.symm ?_) (rank_comp_comp_le (biproduct.desc fun j => (Φ true).map (p.i j)) _ (biproduct.lift fun j => (Φ false).map (p.r j)))
    refine (rank_eq_len (biproduct.map fun j => factorThruImage (φ j)) (biproduct.map fun j => image.ι (φ j)) ?_).trans (by simp)
    refine biproduct.hom_ext' _ _ fun j => biproduct.hom_ext _ _ fun k => ?_
    obtain rfl | n := eq_or_ne j k <;> simp [i_glue_assoc, -Functor.map_comp, ← Functor.map_comp, p.ir, p.zero, *]
  simp only [isoError_eq, sum_sub_distrib, sum_add_distrib, ← mul_sum]; linarith [a true, a false]

end Pieces
end

variable {p : ℕ} {F : Fld p} {K : Type} [Field K] {A V X ι : Type} [Fintype A] [Fintype V] [Fintype X] [Fintype ι] {C : LenCat K}

theorem Means.defect_le (P : Means F A C 1) {Y Z : A → C} {f g : Y ⟶ Z} {ε : ℝ} (h : ∀ a, rank (f a - g a) ≤ ε) (φ ψ) :
    rank (defect P.Φ f φ ψ) ≤ rank (defect P.Φ g φ ψ) + 2 * ε := by
  have := le_of_abs_le (abs_rank_sub_le (defect P.Φ f φ ψ) (defect P.Φ g φ ψ))
  rw [← defect_sub] at this
  have l : rank (defect P.Φ (f - g) φ ψ) ≤ ε + ε := (rank_sub_le ..).trans
    (add_le_add ((rank_comp_le_left ..).trans (P.rank_le _ h)) ((rank_comp_le_right ..).trans (P.rank_le _ h)))
  linarith

variable {Ω : Type} [MeasurableSpace Ω] {𝒞 : Colours Ω} {Γ : Type*} [Group Γ] [MulAction Γ Ω] [𝒞.Invariant Γ] {s t : X → V} (γ : X → Γ) (c : ι → 𝒞)

abbrev Block := {x : X × ι × ι // 𝒞.mass (γ x.1 • c x.2.1 ⊓ c x.2.2) ≠ 0}

variable {γ c} {G : Finset Γ} {ε ε' η r : ℝ} {d : ℕ} {𝔅 : Finset 𝒞} (h : 𝒞.IsCells c G ε d 𝔅 ε')
include h

omit [Fintype V] in
theorem degree_blocks (m : ∀ x, γ x ∈ G ∧ (γ x)⁻¹ ∈ G) : Degree (fun x : Block γ c => (s x.1.1, x.1.2.1)) (Fintype.card X * d) ∧
    Degree (fun x : Block γ c => (t x.1.1, x.1.2.2)) (Fintype.card X * d) := by
  have one (s : X → V) (γ : X → Γ) (m : ∀ x, γ x ∈ G) : Degree (fun x : Block γ c => (s x.1.1, x.1.2.1)) (Fintype.card X * d) := .of_card fun v => by
    refine (Nat.card_le_card_of_injective (β := Σ x, {j // 𝒞.mass (γ x • c v.2 ⊓ c j) ≠ 0})
      (fun x => ⟨x.1.1.1, x.1.1.2.2, by obtain ⟨x, rfl⟩ := x; exact x.2⟩) fun x y e => ?_).trans ?_
    · ext; exacts [congrArg (·.1) e, congrArg (·.2) (x.2.trans y.2.symm), congrArg (·.2.1) e]
    · simp only [Nat.card_eq_fintype_card, Fintype.card_sigma, Fintype.card_subtype]
      exact (sum_le_sum fun x _ => h.meets _ (m x) _).trans (by simp)
  obtain ⟨k, i⟩ := one t _ (m · |>.2)
  refine ⟨one s γ (m · |>.1), fun x => k ⟨(x.1.1, x.1.2.swap), ?_⟩, fun x y a b => ?_⟩
  · rw [← 𝒞.mass_smul (γ x.1.1), Colours.smul_inf, smul_inv_smul, inf_comm]; exact x.2
  · exact Subtype.ext (congrArg (fun x => (x.1.1, x.1.2.swap)) (i _ _ a b))

theorem of_cells {E : V → A → C} {f : ∀ x, E (s x) ⟶ E (t x)} {e : ∀ v, 𝒞 → (E v ⟶ E v)} (rules : ∀ v, SetRules (e v)) (r0 : 0 ≤ r)
    (dense : ∀ v a B, rank (e v B a) ≤ r * 𝒞.mass B) (maps : ∀ x B, e _ B ≫ f x = f x ≫ e _ (γ x • B)) (q : ∀ v, Pieces fun j => e v (c j))
    (rel : Related F (fun x : Block γ c => (s x.1.1, x.1.2.1)) (fun x => (t x.1.1, x.1.2.2)) (fun v => (q v.1).obj v.2)
      (fun x => (q _).i _ ≫ f x.1.1 ≫ (q _).r _) η) :
    ∃ (P : Means F A C 1) (φ : _), err P.Φ s t E f φ ≤ η + (2 * Fintype.card V + 4 * Fintype.card X) * (r * ε) ∧
      ∀ v, ∀ B ∈ 𝔅, rank (defect P.Φ (e v B) (φ v) (φ v)) ≤ 2 * (r * ε') := by
  obtain ⟨P, φ, rel⟩ := rel
  have sum (v) (u : Finset ι) := (rules v).sum (s := u) (h.disjoint.set_pairwise _)
  have rest (v a) : rank ((𝟙 (E v) - e v (univ.sup c) : E v ⟶ E v) a) ≤ r * ε := by grw [← (rules v).compl, dense, h.cover]
  refine ⟨P, fun v => (q v).glue fun j => φ (v, j), ?_, fun v B m => ?_⟩
  · have a (v) := (q v).isoError_glue (fun j => φ (v, j)) fun b => P.rank_le b (sum v univ ▸ rest v)
    have b (x) := P.defect_le (f := f x) (g := e _ (univ.sup c) ≫ f x ≫ e _ (univ.sup c)) (fun a => le_of_eq_of_le (congrArg rank (by simp))
      ((rank_add_le ..).trans (add_le_add ((rank_comp_le_left _ (f x a)).trans (rest _ a)) ((rank_comp_le_right (e _ (univ.sup c) a ≫ f x a) _).trans (rest _ a)))))
      ((q _).glue fun j => φ (s x, j)) ((q _).glue fun j => φ (t x, j))
    have blocks : ∑ x, rank (defect P.Φ (e _ (univ.sup c) ≫ f x ≫ e _ (univ.sup c)) ((q _).glue fun j => φ (s x, j)) ((q _).glue fun j => φ (t x, j))) ≤
        ∑ x : Block γ c, rank (defect P.Φ ((q _).i _ ≫ f x.1.1 ≫ (q _).r _) (φ (s x.1.1, x.1.2.1)) (φ (t x.1.1, x.1.2.2))) := by
      rw [← sum_subtype {x : X × ι × ι | 𝒞.mass (γ x.1 • c x.2.1 ⊓ c x.2.2) ≠ 0} (by simp)
        fun x => rank (defect P.Φ ((q _).i _ ≫ f x.1 ≫ (q _).r _) (φ (s x.1, x.2.1)) (φ (t x.1, x.2.2))), sum_filter_of_ne, Fintype.sum_prod_type]
      · refine sum_le_sum fun x _ => ?_
        rw [show e _ (univ.sup c) ≫ f x ≫ e _ (univ.sup c) = ∑ j : ι × ι, (q _).r j.1 ≫ ((q _).i j.1 ≫ f x ≫ (q _).r j.2) ≫ (q _).i j.2 by
          simp [sum, Fintype.sum_prod_type_right, Pieces.ri, reassoc_of% (q _).ri, comp_sum, Preadditive.sum_comp], defect_sum]
        exact (rank_sum_le ..).trans (sum_le_sum fun j _ => by rw [Pieces.defect_glue]; exact rank_comp_comp_le ..)
      · rintro ⟨x, j, k⟩ - n z
        have a : e (t x) (γ x • c j ⊓ c k) = 0 := funext fun a => rank_eq_zero_iff.1 (((dense ..).trans_eq (mul_eq_zero_of_right _ z)).antisymm (rank_nonneg _))
        have b : (q _).i j ≫ (((q _).r j ≫ (q _).i j) ≫ f x ≫ (q _).r k ≫ (q _).i k) ≫ (q _).r k = 0 := by
          rw [Pieces.ri, Pieces.ri, reassoc_of% maps, ← (rules _).inf, a]; simp
        simp only [Category.assoc, reassoc_of% (q _).ir, Pieces.ir, Category.comp_id] at b
        simp [b, defect] at n
    refine (add_le_add (sum_le_sum fun v _ => a v) (sum_le_sum fun x _ => b x)).trans ?_
    simp only [err, Fintype.sum_prod_type, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at rel ⊢; linarith
  · obtain ⟨u, near⟩ := h.fine B m
    have dis (j) : Disjoint (B \ univ.sup c) (c j) := disjoint_sdiff_self_left.mono_right (le_sup (mem_univ j))
    have off := (q v).defect_off (fun j => φ (v, j)) (fun j => (rules v).disjoint (dis j)) fun j => (rules v).disjoint (dis j).symm
    rw [(rules v).sdiff, defect_sub, sub_eq_zero] at off
    beta_reduce; rw [off]
    refine (P.defect_le (g := e v (u.sup c)) (ε := r * ε') (fun a => ?_) ..).trans_eq ?_
    · exact (((rules v).map (Pi.eval _ a)).rank_sub ..).trans ((dense ..).trans (by gcongr))
    · rw [sum, defect_sum, sum_eq_zero fun j _ => (q v).defect_self _ j]; simp

end RamanujanBound.Pigeon

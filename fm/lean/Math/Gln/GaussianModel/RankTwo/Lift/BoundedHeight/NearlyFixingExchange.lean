import Gln.GaussianModel.RankTwo.Lift.BoundedHeight.ScalarCancellation
import Gln.GaussianModel.RankTwo.Lift.Basic.LengthsAndDimensions
import Gln.GaussianModel.RankTwo.Heights.Basic
import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.Generators
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.HallLemma.Packing

noncomputable section
namespace RankTwoForms.Lift
open GaussianFoundations hiding Apart
open GaussianFoundations.Galois Maass Lin.Sub ValuedField Heights

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {U : Set Site} {τ : K.Mod Unit → K.Mod Unit} {t : K.Sub Unit → K.Sub Unit}
  {X Y Z J : K.Mod Unit} {A A' L : K.Sub Unit} {N B : Amb K P} {θ δ μ : ℝ}

structure IsSwap (U : Set Site) (τ : K.Mod Unit → K.Mod Unit) (t : K.Sub Unit → K.Sub Unit) : Prop where
  sup : ∀ X Y, τ (X ⊔ Y) = τ X ⊔ τ Y
  inf : ∀ X Y, τ (X ⊓ Y) = τ X ⊓ τ Y
  map_sub : ∀ A, τ (sub A) = sub (t A)
  len_eq : ∀ {X Y}, X ≲ Y → len (τ X) (τ Y) = len X Y
  off (X : K.Mod Unit) (x : Lies Uᶜ X := by sites) : τ X = X
  lies : ∀ {V X}, Lies V X → Lies (U ∪ V) (τ X)

theorem turn_eq_relImage {L : Lin} (Θ) (X : L.Sub Unit) : turn Θ X = Θ.relImage X := by
  ext; simp [mem_turn, Lin.Sub.Rel, Unique.forall_iff]

theorem isSwap_turn {Θ : K.Sub (Unit ⊕ Unit)} {σ : Equiv.Perm Site} (p : IsPacking Θ) (c : Hall.Unimodular Θ) (o : On U Θ) (f : ∀ x ∉ U, σ x = x) :
    IsSwap U (fun X => turn (sub Θ) (move σ X)) fun A => turn Θ (perm σ A) := by
  have k : Packs (sub Θ) ⊤ := by
    simpa [← Hom.map_packBase, show packBase Θ = ⊤ from rk_eq_card.1 (by simp [p.rk_base])] using (p.hom sub).packs
  have sup (X Y : K.Mod Unit) : (sub Θ).relImage (X ⊔ Y) = (sub Θ).relImage X ⊔ (sub Θ).relImage Y :=
    (Sections.relImage_sup_of_total (top_le_iff.1 fun x _ => let ⟨y, m⟩ := (k.source x).2 (by simp); ⟨_, m, by simp⟩) X Y).antisymm
      (sup_le (by gcongr; simp) (by gcongr; simp))
  have inf (X Y : K.Mod Unit) : (sub Θ).relImage (X ⊓ Y) = (sub Θ).relImage X ⊓ (sub Θ).relImage Y := by
    refine le_antisymm (le_inf (by gcongr; simp) (by gcongr; simp)) fun y ⟨a, b⟩ => ?_
    obtain ⟨⟨x, a, r⟩, x', b, r'⟩ := And.intro (mem_relImage.1 a) (mem_relImage.1 b)
    exact mem_relImage.2 ⟨x, ⟨a, (k.eq_iff r r').2 rfl ▸ b⟩, r⟩
  refine ⟨by simp [turn_eq_relImage, sup], by simp [turn_eq_relImage, inf], by simp [move_sub], fun {X Y} w => ?_, fun X x => ?_, fun {V X} x => ?_⟩
  · refine (Hall.len_packed' p _ _ (w.move σ).left).trans ?_
    simp [show packBase Θ = ⊤ from rk_eq_card.1 (by simp [p.rk_base]), len_left _ _ (w.move σ), len_move]
  · rw [Lies.fixed x f]; exact Hall.packed_left p c
  · have : Lies (U ∪ V) (move σ X) := lies_move.2 (Lies.mono x fun a => by have := fun h => σ.injective (f (σ a) h); grind)
    exact Hall.lies_packed (by sites) (by sites)

theorem len_le_of_le_sup_sub (p : 0 ≤ θ) (k : twist θ X ≤ Z) (l : X ≤ Z ⊔ sub A') (a : sub A ≤ Z) : len X Z ≤ θ * exc A' A := by
  have e : X ⊔ Z = (X ⊔ Z) ⊓ sub A' ⊔ sub A ⊔ Z := by
    rw [sup_assoc, sup_of_le_right a, inf_sup_assoc_of_le _ le_sup_right]; apply le_antisymm <;> order
  rw [len_congr_left e]
  refine (len_le_mul_freeRk p ?_).trans (mul_le_mul_of_nonneg_left (sub_le_sub (rk_mono ?_) (rk_mono ?_)) p)
  · have := twist_le Z p
    simp only [Hom.map_sup, Hom.map_inf, twist_sub]; order
  · simp only [Hom.map_sup, Hom.map_inf, span_sub]; order
  · simp

theorem len_sup_inf_sub (p : 0 ≤ θ) (k : twist θ X ≤ Z) (l : X ≤ sub A') (A) : len X (X ⊓ sub A ⊔ Z) ≤ θ * exc A' A := by
  grw [← k, inf_comm, len_inf_sup_twist _ _ p]
  exact len_le_of_le_sup_sub p le_sup_right (le_sup_of_le_right l) le_sup_left

theorem exists_le_sup_sub (b : X ≲ ball 0) (l : X ≤ sub A') (A) : ∃ G, X ≤ X ⊓ sub A ⊔ sub G ∧ rk G ≤ exc A' A := by
  obtain ⟨Y, -, i, r⟩ := exists_generators X (X ⊓ sub A)
  refine ⟨span Y, i.trans (sup_le_sup_left (le_sub_span Y) _), ?_⟩
  rw [r, gens_inf]
  exact le_of_tendsto (tendsto_gens ..) (eventually_nhdsWithin_of_forall fun θ p =>
    (div_le_iff₀' p).2 (len_le_of_le_sup_sub (le_of_lt p) le_sup_right (le_sup_of_le_right l) le_sup_left))

theorem excess_inf_left₂ (C A' A : K.Sub Unit) (c : On Uᶜ C := by sites) (a' : On U A' := by sites) (a : On U A := by sites) : exc (C ⊓ A') A = rk C * exc A' A := by
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, inf_assoc, (show Indep C A' by sites).rk_inf, (show Indep C (A' ⊓ A) by sites).rk_inf, mul_sub]

namespace IsSwap
variable (h : IsSwap U τ t)
include h

theorem mono (l : X ≤ Y) : τ X ≤ τ Y := by rw [← sup_eq_right, ← h.sup, sup_of_le_right l]

theorem on_sites (o : On U A) : On U (t A) := by simpa [h.map_sub] using h.lies (V := U) (X := sub A) (by sites)

theorem len_comm (l : J ≤ X) (w : X ≲ J) (x : Lies Uᶜ X := by sites) : len J (τ J) = len (τ J) J := by
  have v : X ≲ τ J := w.imp fun t l => (h.off _).ge.trans (h.mono l)
  have e := h.len_eq w
  rw [h.off X] at e
  linarith [len_sub_len_of_ge l ((h.mono l).trans (h.off X).le)]

variable (n : N.Valid) (b : B.Valid) (e : B.source = lat L) (s : B.sites ⊆ U) (d : Disjoint N.sites U)
include n b e s d

theorem exists_defect (p : 0 ≤ θ) (lo : twist θ (N * B).source ≤ J) (hi : J ≤ (N * B).source) : ∃ X ≤ (N * B).source,
    len (τ (J ⊔ twist θ N.source)) (J ⊔ twist θ N.source) ≤ θ * (rk (span N.source) * exc (t L) L) + len X J ∧
    ∀ z, (N * B).val θ X z ≤ (N * B).val θ J z + θ * (rk (span N.source) * (exc (t L) L + exc (t (B.kernel z)) (B.kernel z))) := by
  have o : On U L := by have := b.lies; rw [← span_lat L, ← e]; sites
  have o' := h.on_sites o; have := n.integral
  have src : (N * B).source = N.source ⊓ sub L := by rw [Amb.mul_source, e, mul_lat]
  have l : τ J ≤ N.source ⊓ sub (t L) := by rw [← h.map_sub, ← h.off N.source, ← h.inf, ← src]; exact h.mono hi
  have big : N.source ⊓ sub (t L) ≤ sub (span N.source ⊓ t L) := by rw [Hom.map_inf]; gcongr; exact le_sub_span _
  have k : twist θ (τ J) ≤ twist θ N.source := (twist θ).mono (l.trans inf_le_left)
  have x : τ J ⊓ sub L ≤ (N * B).source := src ▸ inf_le_inf_right _ (l.trans inf_le_left)
  refine ⟨_, x, ?_, fun z => ?_⟩
  · rw [h.sup, h.off (twist θ _), len_sup_of_le le_sup_right, len_eq_of_le_left (inf_le_left (b := sub L)) _ ⟨θ, k.trans le_sup_right⟩,
      ← excess_inf_left₂ (U := U) _ _ _]
    exact add_le_add (len_sup_inf_sub p (k.trans le_sup_right) (l.trans big) L) (len_mono_right _ le_sup_left (x.trans_within ⟨θ, lo⟩))
  have a : On U (B.kernel z) := by sites
  have a' := h.on_sites a
  have a₀ : On Uᶜ (N.kernel z) := by sites
  have m : Lies Uᶜ N.source := by sites
  have w : J ≲ twist θ (N * B).source ⊔ sub ((N * B).kernel z) := by within
  simp only [Amb.val, ← h.len_eq w]
  simp only [src, Amb.mul_kernel, Hom.map_inf, Hom.map_sup, twist_sub, h.sup, h.inf, h.off (twist θ N.source), h.off (sub (N.kernel z))] at x ⊢
  simp only [h.map_sub]
  have i := Heights.inf_inf_sup (T := Uᶜ) (N := span N.source) (A := N.kernel z) (N' := ⊤) (A' := t (B.kernel z)) (by sites) a₀ (by simp) (by simpa)
  obtain ⟨G, g, r⟩ := exists_le_sup_sub (by within) big L
  rw [excess_inf_left₂ (U := U) _ _ _] at r
  have r' := excess_inf_left₂ (U := U) (span N.source) (t (B.kernel z)) (B.kernel z)
  generalize N.source = M, N.kernel z = A₀, t (B.kernel z) = A', t L = L', τ J = I at l x g r r' i ⊢
  generalize B.kernel z = A at r' ⊢
  clear * - l x g r r' i p
  have k : twist θ I ≤ twist θ M ⊓ sub L' ⊔ (sub A₀ ⊔ sub A') := le_sup_of_le_left (by simpa using (twist θ).mono l)
  have k' : twist θ (I ⊓ sub L) ≤ twist θ M ⊓ sub L ⊔ (sub A₀ ⊔ sub A) :=
    le_sup_of_le_left (((twist θ).mono x).trans (by simp))
  have v := (inf_le_left.trans_within ⟨θ, k⟩).inf ⟨θ, k'⟩
  refine ((len_mono_right _ inf_le_right v).trans_eq (len_inf_eq _ _ _ v)).trans (add_le_add (len_mono_left inf_le_left _ ⟨θ, k⟩) ?_)
  refine (len_le_of_le_sup_sub (A' := G ⊔ span M ⊓ A') (A := A) p (((twist θ).mono inf_le_left).trans k') ?_ (by order)).trans ?_
  · have c := le_sub_span M
    replace g := (twist θ).mono g
    replace i := congr(sub $i)
    simp only [inf_top_eq, top_inf_eq, Hom.map_inf, Hom.map_sup, twist_sub] at g i ⊢
    grw [x.trans (inf_le_left.trans c), inf_comm, sup_inf_assoc_of_le _ (inf_le_left.trans ((twist_le M p).trans c)), inf_comm (_ ⊔ _), i, g]
    order
  · grw [excess_sup_le₂, excess_le_rk₂ G, r, r', mul_add (rk _)]

theorem defect_le {𝒦 : Kit K P} {w : Weight P} [w.IsMean] (p : 𝒦.Priced (N * B) w θ J μ) (l : exc (t L) L ≤ δ) (k : (w fun z => exc (t (B.kernel z)) (B.kernel z)) ≤ δ)
    (small : θ * (rk (span N.source) * δ) ≤ 𝒦.η * (N * B).rank) :
    len (τ (J ⊔ twist θ N.source)) (J ⊔ twist θ N.source) ≤ 3 * (𝒦.H ^ 2 * 𝒦.η) * (𝒦.unit (N * B).gen * (N * B).rank) := by
  obtain ⟨X, x, a, c⟩ := h.exists_defect n b e s d p.depth p.twist_le p.le
  have := p.depth; have := p.price; have r := p.valid.rank_pos; have := rk_nonneg (span N.source); have η := 𝒦.η_pos; have u := 𝒦.scale_pos p.valid
  have share : (N * B).share w θ X ≤ 3 * 𝒦.η := by
    have j := p.share_le
    have := Amb.bdd_val θ p.le
    rw [Amb.share_eq, div_le_iff₀ r] at j ⊢
    grw [w.mono c (Amb.bdd_val θ x)]
    simp only [Weight.map_add, Weight.const_mul, Weight.const, show w.mass = 1 by simp]
    grw [k, l]; linarith
  have len := p.length_le x
  grw [share, Kit.Data.length, div_le_iff₀ u] at len
  grw [a, l, small, len, ← p.coeffAddOneLeSq]
  nlinarith [mul_le_mul_of_nonneg_right (𝒦.one_le_unit (N * B).gen) (mul_pos η r).le, mul_pos η u]

end IsSwap
end RankTwoForms.Lift

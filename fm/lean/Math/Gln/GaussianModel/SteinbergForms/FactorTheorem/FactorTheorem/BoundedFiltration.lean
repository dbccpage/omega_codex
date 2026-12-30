import Gln.GaussianModel.SteinbergForms.FactorTheorem.FactorTheorem.Equation
import Gln.GaussianModel.SteinbergForms.FactorTheorem.FactorTheorem.NeighbourhoodsOfTranslates

noncomputable section

namespace SteinbergForms.Twin

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset SteinbergRankThree.CoordinateGeneration.Modules

section

variable {α : Type*} [Preorder α] (p : α → Prop) (pot : α → α → ℝ)

def Drops (Y Y' : α) (D : ℝ) : Prop := ∀ A B, p A → p B → A ≤ Y → B ≤ A → Y' ≤ B → pot Y Y' - (pot Y A + pot A B + pot B Y') ≤ D

variable {p pot}

theorem descent {σ : ℕ → α → ℝ} {r : α → ℝ} {K : ℝ} {n : ℕ} (q : 0 ≤ K) (pos : ∀ Y Y', 0 ≤ pot Y Y') (zero : ∀ Y, pot Y Y = 0)
    (h : ∀ i < n, ∀ Y Y' D, p Y → p Y' → Y' ≤ Y → Drops p pot Y Y' D → σ (i + 1) Y' ≤ σ i Y + (r Y - r Y') + K * D) (k : ℕ) :
    ∀ i Y Y', i + 3 ^ k ≤ n → p Y → p Y' → Y' ≤ Y → k * (σ (i + 3 ^ k) Y' - σ i Y - (r Y - r Y')) ≤ K * pot Y Y' := by
  have all Y Y' : Drops p pot Y Y' (pot Y Y') := fun A B _ _ _ _ _ => by linarith [pos Y A, pos A B, pos B Y']
  induction k with
  | zero => intro _ Y Y' _ _ _ _; simpa using mul_nonneg q (pos Y Y')
  | succ k ih =>
    intro i Y Y' le y y' l
    have one : 1 ≤ 3 ^ k := Nat.one_le_pow _ _ three_pos
    rw [show i + 3 ^ (k + 1) = i + 3 ^ k + 3 ^ k + 3 ^ k by ring] at le ⊢
    have mono j (a : i + 1 ≤ j) : j ≤ n → σ j Y' ≤ σ (i + 1) Y' := by
      induction j, a using Nat.le_induction with
      | base => simp
      | succ j _ a => exact fun b => le_trans (by simpa [zero] using h j b _ _ _ y' y' le_rfl (all Y' Y')) (a (by omega))
    replace h D d := (mono _ (by omega) le).trans (h i (by omega) Y Y' D y y' l d)
    obtain rfl | q := q.eq_or_lt
    · rw [zero_mul]; exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith [h _ (all Y Y')])
    have := h ((K * pot Y Y' - k * (σ (i + 3 ^ k + 3 ^ k + 3 ^ k) Y' - σ i Y - (r Y - r Y'))) / K) fun A B a b l₁ l₂ l₃ => (le_div_iff₀ q).2 <| by
      linarith [ih i Y A (by omega) y a l₁, ih (i + 3 ^ k) A B (by omega) a b l₂, ih _ B Y' le b y' l₃]
    rw [mul_div_cancel₀ _ q.ne'] at this
    push_cast; linarith

end

variable {Ω N : Lin} [Tensor Ω] [Complete Ω] [Sited N] {G : DimGroup} {P ι : Type} [MulAction G P] [Finite ι] {S : Variety Ω G P} {v : S.Var}
  {𝔽 : SubField Ω} {H : Set G} {c δ : ℝ} {Y Y' Q K : N.Sub Unit} {𝒜 : Class N}

theorem sup_inf_pow (h : IsFree 𝒜) {A A' : N.Sub ι} (a : 𝒜 A) (a' : 𝒜 A') (d : Indep A Y) (d' : Indep A' Y) :
    (A ⊔ A') ⊓ Y.pow ι = A ⊓ Y.pow ι ⊔ A' ⊓ Y.pow ι := by
  refine (eq_of_le_of_rk_le (sup_le (by gcongr; simp) (by gcongr; simp)) ?_).symm
  have e := rk_sup_add_inf (A ⊓ Y.pow ι) (A' ⊓ Y.pow ι)
  rw [← inf_inf_distrib_right, h.rk_inf a d, h.rk_inf a' d', h.rk_inf (𝒜.inf a a') (d.inf_left d')] at e
  rw [h.rk_inf (𝒜.sup a a') (d.sup_left d')]
  linear_combination rk Y * rk_sup_add_inf A A' - e

theorem excessOnPiece_add_le (l : Q ≤ Y) (k : Y' ≤ Q) (A B : N.Sub ι) : excessOnPiece Y Q A B + excessOnPiece Q Y' A B ≤ excessOnPiece Y Y' A B := by
  rw [← le_sub_iff_add_le, excessOnPiece, excessOnPiece, excessOnPiece, ← excess_sup_eq_sub_of_le₂ (inf_le_inf_left A (Lin.Sub.pow_mono l))]
  exact excess_mono₃ le_rfl (sup_le (le_sup_of_le_right inf_le_right) (sup_le_sup_left (Lin.Sub.pow_mono k) _))

theorem quotRank_inf_pow_le_graded (h : IsFree 𝒜) {W A B : N.Sub ι} (b : 𝒜 B) (d : Indep B Q) (d' : Indep B K) (l : W ⊓ Q.pow ι ≤ A ⊓ Y.pow ι ⊔ (B ⊔ K.pow ι)) :
    exc (W ⊓ Q.pow ι) (K.pow ι) ≤ rk B * exc Q K + (excessOnPiece Y K A B - excessOnPiece Y (Q ⊔ K) A B) := by
  have k := sup_le_sup_left (Lin.Sub.pow_mono (κ := ι) (le_sup_right (a := Q) (b := K))) B
  have x := excess_sub_le l k
  have y := excess_sub_le (inf_le_right (a := W) (b := Q.pow ι)) (le_sup_right (a := B) (b := K.pow ι))
  rw [quotRank_pow_sup_eq_mul h b d d', excess_pow, excess_of_ge₂ le_top, rk_top] at y
  have e {Z} (l : B ⊔ K.pow ι ≤ Z) : exc (A ⊓ Y.pow ι ⊔ (B ⊔ K.pow ι)) Z = exc (A ⊓ Y.pow ι) Z := by rw [exc, sup_assoc, sup_eq_right.2 l, exc]
  rw [e k, e le_rfl, excess_eq_zero₂.2 (show W ⊓ Q.pow ι ≤ B ⊔ (Q ⊔ K).pow ι from le_sup_of_le_right (inf_le_right.trans (Lin.Sub.pow_mono le_sup_left)))] at x
  unfold excessOnPiece; linarith

variable (t : Twin N 𝔽 v.field) {U : Finset G} {B E : Ω.Sub ι} {T T' : Frame Ω G P} {α : Cell G} {Z : Set Site}

variable (U E) in
def potential (Y Y' : N.Sub Unit) : ℝ := ∑ u ∈ U, excessOnPiece Y Y' (t.a (v.act u E)) (t.b (v.act u E))

theorem Drops.le {R A : Set Site} {D u} (h : Drops (fun Y => On Rᶜ Y) (potential t U E) Y Y' D) (e : v.field E) (o : On (R \ Z) E) (r : R.Countable)
    (z : Z ⊆ R) (a : A.Countable) (s : A ⊆ Rᶜ) (y : On A Y) (y' : On A Y') (q : On (Z ∪ A) Q) (k : On (Z ∪ A) K) (l₁ : Q ≤ Y) (l₂ : K ≤ Q)
    (l₃ : Y' ≤ K) (m : u ∈ U) :
    excessOnPiece Y K (t.a (v.act u E)) (t.b (v.act u E)) - excessOnPiece Y Q (t.a (v.act u E)) (t.b (v.act u E)) ≤ excessOnPiece Q K (t.a (v.act u E)) (t.b (v.act u E)) + D := by
  obtain ⟨g, f, d⟩ := exists_copy ((r.mono (Set.sdiff_subset (t := Z))).union a) (r.mono z) r
    (Set.disjoint_sdiff_left.union_left (Set.disjoint_left.2 fun _ m n => s m (z n)))
  have off {Q : N.Sub Unit} (q : On (Z ∪ A) Q) : On Rᶜ (perm g Q) := On.mono (On.image q g) <| by
    rw [Set.image_union, Site.image_of_fix fun s (m : s ∈ A) => f s (.inr m)]; exact Set.union_subset d.subset_compl_left s
  have same (Q K : N.Sub Unit) : excessOnPiece Q K (t.a (v.act u E)) (t.b (v.act u E)) = excessOnPiece (perm g Q) (perm g K) (t.a (v.act u E)) (t.b (v.act u E)) := by
    rw [excessOnPiece, ← (perm g).excess_hom_eq, Hom.map_inf, Hom.map_sup, Lax.map_pow, Lax.map_pow, On.fixed (On.inl (t.a.on ((v.act u).on e o))) f,
      On.fixed (On.inl (t.b.on (v.act.mem u e) ((v.act u).on e o))) f, excessOnPiece]
  rw [← (perm g).le_iff] at l₁ l₂ l₃
  rw [On.fixed (On.inr y) f] at l₁; rw [On.fixed (On.inr y') f] at l₃
  rw [same Y K, same Y Q, same Q K, On.fixed (On.inr y) f]
  have := h _ _ (off q) (off k) l₁ l₂ l₃
  simp only [potential, ← sum_add_distrib, ← sum_sub_distrib] at this
  have := le_trans (single_le_sum (fun u _ => by
    linarith [excessOnPiece_add_le l₁ l₂ (t.a (v.act u E)) (t.b (v.act u E)), excessOnPiece_add_le (l₂.trans l₁) l₃ (t.a (v.act u E)) (t.b (v.act u E))]) m) this
  linarith [excessOnPiece_add_le (l₂.trans l₁) l₃ (t.a (v.act u E)) (t.b (v.act u E))]

theorem trial_le (l : v.const ≤ 𝔽) (m : T ∈ v.frames) (m' : T' ∈ v.frames) (z : Z.Countable) (sub : T.sites ⊆ Z) (sub' : T'.sites ⊆ Z)
    (g : Gap v 𝔽 H c Z B E) (s : Solves v T T' α E δ) (h : ↑U ⊆ H) : ∀ᶠ R in Site.large, ∀ Y Y' D, On Rᶜ Y → On Rᶜ Y' → Y' ≤ Y →
    Drops (fun Y => On Rᶜ Y) (potential t U E) Y Y' D →
      c * exc Y (U.inf fun u => t.a (T.K v.pt (α.about u)) ⊔ t.b (T'.K v.pt (α.about u)) ⊔ Y') ≤ δ * exc Y Y' + #U * D := by
  obtain ⟨X, X', x, x', full, jets, jets'⟩ := s
  obtain ⟨b, e⟩ := g.field
  filter_upwards [show ∀ᶠ R : Set Site in Site.large, R.Countable from ⟨Z, z, fun _ _ => id⟩,
    Site.eventually_subset z, eventually_on B, eventually_on E, eventually_on X, eventually_on X']
    with R r zr ob oe ox ox' Y Y' D y y' le drops
  replace ob : On (R \ Z) B := On.inter ob g.on.1; replace oe : On (R \ Z) E := On.inter oe g.on.2
  obtain ⟨A, ar, a, o⟩ := On.exists_countable ((On _).prod y y')
  have oy : On A Y := map_fst_prod Y Y' ▸ (On A).map o
  have oy' : On A Y' := map_snd_prod Y Y' ▸ (On A).map o
  have indep {κ : Type} [Finite κ] {Q : N.Sub Unit} (q : On (Z ∪ A) Q) {X : N.Sub κ} (x : On (R \ Z) X) : Indep X Q :=
    On.indep x q (Set.disjoint_sdiff_left.union_right (Set.disjoint_right.2 fun _ m n => ar m n.1))
  have move {T X} (m : T ∈ v.frames) (x : v.const X) (l : X ≤ E ⊔ (T.K v.pt α).pow ι) (u) : X ≤ v.act u E ⊔ (T.K v.pt (α.about u)).pow ι := by
    have k := v.field_K m α
    have := (v.act u).mono (v.const_le x) (Class.sup _ e (Class.pow _ k)) l
    rwa [v.act_const u x, (v.act u).map_sup e (Class.pow _ k), (v.act u).map_pow k, v.act_K u m, T.K_smul] at this
  set K := fun u => t.a (T.K v.pt (α.about u)) ⊔ t.b (T'.K v.pt (α.about u)) ⊔ Y'
  have oa ψ : On Z (t.a (T.K v.pt ψ)) := On.mono (t.a.on (T.on_K ..)) sub
  have oa' ψ : On Z (t.b (T'.K v.pt ψ)) := On.mono (on_K t m' _) sub'
  have ok u : On (Z ∪ A) (K u) := Class.sup _ (On.inl (Class.sup _ (oa _) (oa' _))) (On.inr oy')
  have step u (mu : u ∈ U) {Q} (q : On (Z ∪ A) Q) (lq : Q ≤ Y) :
      exc (t.a (X ⊔ X') ⊓ Q.pow ι) ((Y ⊓ K u).pow ι) ≤ (Nat.card ι - c) * exc Q (Y ⊓ K u) + D := by
    have k := Class.inf _ (On.inr oy) (ok u); have qk := Class.sup _ q k
    have fe := v.act.mem u e; have fb := v.act.mem u b
    have e₁ := t.a.on ((v.act u).on e oe); have e₂ := t.b.on fe ((v.act u).on e oe)
    have i {X : N.Sub ι} {Z} (x : On Z X) (s : Z ⊆ R) : Indep X Y := ⟨R, On.mono x s, y⟩
    refine (quotRank_inf_pow_le_graded (Y := Y) (A := t.a (v.act u E)) t.free_b (t.mem_b fe) (indep q e₂) (indep k e₂) ?_).trans ?_
    · have k := v.field_K m' (α.about u)
      have j := t.a.mono (move m x jets u)
      have j' := t.b.mono (v.const_le x') (Class.sup _ fe (Class.pow _ k)) (move m' x' jets' u)
      rw [t.agree (l x'), t.b.map_sup fe (Class.pow _ k), t.b.map_pow k] at j'
      rw [t.a.map_sup, Lax.map_pow] at j
      grw [lq, t.a.map_sup, sup_inf_pow t.free_a (t.mem_a X) (t.mem_a X') (i (t.a.on ox) le_rfl) (i (t.a.on ox') le_rfl), j, j',
        sup_inf_pow t.free_a (t.mem_a _) (Class.pow _ (t.mem_a _)) (i e₁ Set.sdiff_subset) (i (Class.pow _ (oa _)) zr),
        sup_inf_pow t.free_b (t.mem_b fe) (Class.pow _ (t.mem_b k)) (i e₂ Set.sdiff_subset) (i (Class.pow _ (oa' _)) zr)]
      simp only [K, Lin.Sub.pow_inf, Lin.Sub.pow_sup]
      exact sup_le (sup_le le_sup_left (le_sup_of_le_right (le_sup_of_le_right (le_inf inf_le_right (inf_le_left.trans (le_sup_of_le_left le_sup_left))))))
        (le_sup_of_le_right (sup_le_sup inf_le_left (le_inf inf_le_right (inf_le_left.trans (le_sup_of_le_left le_sup_right)))))
    have d := drops.le t e oe r zr a ar oy oy' qk k (sup_le lq inf_le_left) le_sup_right (le_inf le le_sup_right) mu
    have b₁ := t.a.on ((v.act u).on b ob); have b₂ := t.b.on fb ((v.act u).on b ob)
    have i {A B : N.Sub ι} (a : On (R \ Z) A) (b : On (R \ Z) B) : Indep (A.prod B) ((Q ⊔ Y ⊓ K u).prod (Y ⊓ K u)) :=
      On.indep (Class.prod _ a b) (Class.prod _ qk k) (Set.disjoint_sdiff_left.union_right (Set.disjoint_right.2 fun _ m n => ar m n.1))
    have near := excessOnPiece_triangle (le_sup_right (a := Q) (b := Y ⊓ K u)) (t.a (v.act u E)) (t.a (v.act u B)) (t.b (v.act u E))
    conv_rhs at near => rw [excessOnPiece, t.free_a.excess_mul_left_of_indep (t.mem_a _) (t.mem_a _) (i e₁ b₁), t.a.excess_hom_eq, ← t.agree (g.mem u (h mu)), excessOnPiece,
      t.free_b.excess_mul_left_of_indep (t.mem_b fb) (t.mem_b fe) (i b₂ e₂), t.b.exc_apply_apply fb fe, (v.act u).exc_apply_apply e b, (v.act u).exc_apply_apply b e, excess_eq_zero₂.2 g.le,
      excess_of_ge₂ g.le, excess_of_ge₂ le_sup_right, ← exc]
    rw [t.b.rk_eq fe, (v.act u).rk_eq e]
    rw [exc] at near ⊢
    linarith [mul_le_mul_of_nonneg_right g.gap (sub_nonneg.2 (rk_mono (le_sup_right (a := Q) (b := Y ⊓ K u))))]
  have all (V : Finset G) (s : V ⊆ U) :
      exc (t.a (X ⊔ X') ⊓ Y.pow ι) ((V.inf K).pow ι) ≤ (Nat.card ι - c) * exc Y (V.inf K) + #V * D := by
    induction V using Finset.cons_induction with
    | empty => simp [exc]
    | cons u V n ih =>
      rw [cons_subset] at s
      have a := step u s.1 (Class.inf _ (On.inr oy) (Class.finsetInf _ (s := V) fun u _ => ok u)) inf_le_left
      have b := ih s.2
      simp only [GaussianFoundations.excess_eq_rank_sub_rank_inf₂, inf_assoc (t.a _), ← Lin.Sub.pow_inf, inf_cons, card_cons, Nat.cast_succ] at a b ⊢
      rw [← inf_inf_distrib_left, inf_comm (V.inf K)] at a
      linarith
  have i {Y : N.Sub Unit} (y : On Rᶜ Y) : Indep (t.a (X ⊔ X')) Y := ⟨R, t.a.on (Class.sup _ ox ox'), y⟩
  have k := excess_sub_le (inf_le_right (a := t.a (X ⊔ X')) (b := Y.pow ι)) (Lin.Sub.pow_mono (κ := ι) (Finset.le_inf (s := U) (f := K) fun _ _ => le_sup_right))
  rw [excess_inf_pow_of_indep t.free_a (t.mem_a _) (i y) (i y'), excess_pow, excess_pow, t.a.rk_eq] at k
  rw [excess_of_ge₂ le_top, rk_top] at full
  linarith [all U le_rfl, mul_le_mul_of_nonneg_right full (exc_nonneg Y Y')]

end SteinbergForms.Twin

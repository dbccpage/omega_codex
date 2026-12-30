import Gln.GaussianModel.RankTwo.Descent.Modules.FlatSubspaces

noncomputable section
namespace RankTwoForms.Descent
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub
variable {L : Lin} [Sited L] {P : Type} {w : Weight P} {R S : Set Site} {X J F C D : L.Sub Unit} {Q A : P → L.Sub Unit} {t t' m ζ : ℝ}

namespace Flat

theorem excess_inf_of_flat (q : Flat C) (i : Indep X C) (j : Indep J C) : exc (X ⊓ C) J = exc X J * rk C := by simpa using q.excess_inf_pow i j

theorem rankModulo_sup_flat_eq_mul_corank (q : Flat C) (i : Indep X C) (j : Indep J C) : exc X (J ⊔ C) = exc X J * (1 - rk C) := by simpa [sup_comm] using q.excess_pow_sup i j

theorem split (c : Flat C) (d : Flat D) (h : IsCompl C D) (i : Indep X C) (j : Indep X D) : X ⊓ C ⊔ X ⊓ D = X := by
  have a := rk_sup_add_inf C D
  have b := rk_sup_add_inf (X ⊓ C) (X ⊓ D)
  have := c i; have := d j
  rw [← inf_inf_distrib_left] at b
  simp [h.inf_eq_bot, h.sup_eq_top] at *
  exact eq_of_le_of_rk_le (by simp) (by nlinarith [congrArg (rk X * ·) a])

theorem excess_inf_sup_le_of_flat {B Z : L.Sub Unit} (fc : Flat C) (fb : Flat B) (le : B ≤ C) (c : On Sᶜ C) (b : On Sᶜ B) (j : On S J) (z : On S Z) :
    exc (J ⊓ C) (Z ⊔ B) ≤ (rk C - rk B) * exc J Z := by
  have : exc (J ⊓ C) (J ⊓ B ⊔ Z) = exc (J ⊓ C) Z - exc (J ⊓ B) Z := by
    simp only [exc]; rw [← sup_assoc (J ⊓ C), sup_of_le_left (inf_le_inf_left J le)]; ring
  rw [fc.excess_inf_of_flat (J := Z) (by sites) (by sites), fb.excess_inf_of_flat (by sites) (by sites)] at this
  grw [← show J ⊓ B ⊔ Z ≤ Z ⊔ B by order]; linarith

end Flat

theorem le_hull_off [HasLim A] {Λ : ℝ} (c : R.Countable) (x : On Rᶜ X) (a : ∀ z, On Rᶜ (A z)) (l : 0 ≤ Λ)
    (h : ∀ Y ≤ X, On Rᶜ Y → m ≤ exc X Y + Λ * w.share A Y) : m ≤ w.hull Λ X A := w.le_hull_of_le fun Y le => by
  obtain ⟨⟨S, s, x'⟩, ⟨T, t, a'⟩, W, cW, y⟩ := And.intro (exists_on X) (And.intro (HasLim.exists_on A) (exists_on Y))
  obtain ⟨p, fix, d⟩ := exists_perm_disjoint ((s.union t).mono (Set.sdiff_subset (t := R))) cW c Set.disjoint_sdiff_right
  have e := On.fixed (On.inter (On.inl x') x) fix
  rw [← (perm p).excess_hom_eq, ← w.share_emb (perm p)]
  simpa only [e, On.fixed (On.inter (On.inr (a' _)) (a _)) fix] using h _ (e ▸ (perm p).mono le) (On.compl (On.image y p) d)

def Grows (R : Set Site) (X J : L.Sub Unit) (t m : ℝ) : Prop := ∀ F ≤ X, On Rᶜ F → m ≤ t * exc X F + exc F J

theorem exists_grows (c : R.Countable) (c' : S.Countable) (d : Disjoint R S) (x : On Sᶜ X) (j : On Sᶜ J) (t0 : 0 ≤ t) (p : 0 < ζ) :
    ∃ F ≤ X, On (R ∪ S)ᶜ F ∧ Grows R X J t (t * exc X F + exc F J - ζ) := by
  let f (F : {F // F ≤ X ∧ On Rᶜ F}) := t * exc X F.1 + exc F.1 J
  have : Nonempty {F // F ≤ X ∧ On Rᶜ F} := ⟨⊥, bot_le, Class.bot _⟩
  obtain ⟨⟨F, l, o⟩, lt : _ + _ < _⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (⨅ F, f F) p)
  obtain ⟨⟨T₁, l₁, c₁, x⟩, ⟨T₂, l₂, c₂, j⟩, T₃, l₃, c₃, o⟩ := And.intro (On.exists_countable x) (And.intro (On.exists_countable j) (On.exists_countable o))
  obtain ⟨g, e, d'⟩ := exists_perm_disjoint (c.union (c₁.union c₂)) c₃ c' (by sites)
  have ex := On.fixed (On.inr (On.inl x)) e
  rw [← (perm g).excess_hom_eq X, ← (perm g).excess_hom_eq _ J, ex, On.fixed (On.inr (On.inr j)) e] at lt
  refine ⟨perm g F, ex ▸ (perm g).mono l, On.compl (On.image o g) (Set.disjoint_union_left.2 ⟨?_, d'⟩), fun G l o => (sub_le_iff_le_add.2 lt.le).trans ?_⟩
  · rw [← Site.image_of_fix (S := R) fun s m => e s (.inl m), Set.disjoint_image_iff g.injective]; sites
  · exact ciInf_le (f := f) ⟨0, Set.forall_mem_range.2 fun F => add_nonneg (mul_nonneg t0 (exc_nonneg ..)) (exc_nonneg ..)⟩ ⟨G, l, o⟩

theorem Grows.sup {G} (h : Grows R X J t (t * exc X F + exc F J - ζ)) (h' : Grows R X J t' (t' * exc X G + exc G J - ζ)) (le : t ≤ t') (f : F ≤ X) (g : G ≤ X)
    (o : On Rᶜ (F ⊓ G)) : Grows R X J t' (t' * exc X (F ⊔ G) + exc (F ⊔ G) J - 2 * ζ) := fun Z l z => by
  have a := h _ (inf_le_of_left_le f) o
  have b := h' Z l z
  have s := Hulls.excess_submodular₄ F J G J
  rw [sup_idem, inf_idem] at s
  simp only [excess_of_ge₂ f, excess_of_ge₂ g, excess_of_ge₂ (sup_le f g), excess_of_ge₂ (inf_le_of_left_le f), eq_sub_of_add_eq (rk_sup_add_inf F G)] at a b ⊢
  nlinarith [rk_mono (inf_le_left (a := F) (b := G))]

theorem Grows.petridis {Y : L.Sub Unit} (h : Grows R X J t (t * exc X F + exc F J - ζ)) (p : 0 ≤ t) (l : F ≤ X) (c : Flat C) (d : Flat D) (i : IsCompl C D)
    (o : On S C) (o' : On S D) (s : Disjoint R S) (f : On (R ∪ S)ᶜ F) (j : On Sᶜ J) (le : Y ≤ F ⊓ C) (y : On Rᶜ Y) :
    exc (F ⊓ C) (Y ⊔ J ⊓ C) ≤ t * exc (F ⊓ C) Y + ζ := by
  have l' : Y ⊔ F ⊓ D ≤ F := by order
  have a := h _ (l'.trans l) (by sites)
  have e : exc F (Y ⊔ F ⊓ D) ≤ exc (F ⊓ C) Y := by simpa only [c.split (X := F) d i (by sites) (by sites)] using excess_sup_right_le (F ⊓ C) Y (F ⊓ D)
  have k : (Y ⊔ F ⊓ D ⊔ J) ⊓ C ≤ Y ⊔ J ⊓ C := by
    have := c.split (X := J) d i (by sites) (by sites)
    calc _ ≤ (Y ⊔ J ⊓ C ⊔ D) ⊓ C := by gcongr 1; order
      _ = _ := by rw [sup_inf_assoc_of_le _ (by order), i.symm.inf_eq_bot, sup_bot_eq]
  have r : exc F (Y ⊔ F ⊓ D ⊔ J) = exc F J - exc (Y ⊔ F ⊓ D) J := by simp only [exc]; rw [← sup_assoc F, sup_of_le_left l']; ring
  grw [excess_triangle₄ X F (_ ⊔ _), e] at a
  grw [← k, excess_inf_right_le, r]; linarith

def SubsequentFrameCondition (w : Weight P) (R : Set Site) (X : L.Sub Unit) (Q A : P → L.Sub Unit) (α Λ μ η e : ℝ) : Prop := ∃ κ > 0, ∃ ρ > 0, ∀ S : Set Site, S.Countable →
  ∃ (U : Set Site) (C D : L.Sub Unit) (B : P → L.Sub Unit), U.Countable ∧ Disjoint S U ∧ Flat C ∧ Flat D ∧ IsCompl C D ∧ On U C ∧ On U D ∧
    (∀ z, Flat (B z) ∧ On U (B z) ∧ B z ≤ C ∧ rk C - rk (B z) ≤ ρ) ∧ ∀ F ≤ X, On (R ∪ U)ᶜ F →
      w.hull (2 * μ * κ) (F ⊓ C) (fun z => Q z ⊔ B z) ≤ κ * ρ * (μ * w.share Q F + e) ∧
      κ * ρ * (Λ * α * (w.share Q F - η)) ≤ w.hull (Λ * κ) (F ⊓ C) fun z => Q z ⊔ B z ⊔ A z

variable {α Λ μ η e δ E u v : ℝ}

theorem exists_chain {σ H : L.Sub Unit → ℝ} {c : ℝ} (cR : R.Countable) (cS : S.Countable) (d : Disjoint R S) (x : On Sᶜ X) (j : On Sᶜ J) (c0 : 0 < c) (E0 : 0 < E)
    (p : 0 < ζ) (zero : 2 * σ ⊥ ≤ H ⊥) (dim : ∀ F, v ≤ exc X F + σ F)
    (step : ∀ τ ∈ Set.Icc (1 / 2) 1, ∀ G ≤ X, ∀ F ≤ G, On (R ∪ S)ᶜ F → On (R ∪ S)ᶜ G → Grows R X J (τ * c) (τ * c * exc X G + exc G J - ζ) →
      σ G - σ F - E ≤ τ * (H G - H F)) (n : ℕ) {τ : ℝ} (hτ : τ = n / (n + 1)) {ξ : ℝ} (q : 0 < ξ) :
    ∃ F ≤ X, On (R ∪ S)ᶜ F ∧ Grows R X J (τ * c) (τ * c * exc X F + exc F J - ξ) ∧ Grows R X J (τ * c) ((τ * v - (H F - (2 - τ) * σ F + 3 * n * E)) * c) := by
  induction n generalizing τ ξ with
  | zero =>
    obtain rfl : τ = 0 := by simpa using hτ
    exact ⟨⊥, bot_le, Class.bot _, fun F _ _ => by linarith [excess_mono₃ (bot_le (a := F)) (le_refl J)], fun F _ _ => by push_cast; nlinarith [exc_nonneg F J]⟩
  | succ n ih =>
    obtain ⟨β, β0, small⟩ := exists_between (half_pos (lt_min (lt_min p q) (mul_pos E0 c0)))
    simp only [lt_div_iff₀ (two_pos (α := ℝ)), lt_min_iff] at small
    obtain ⟨F, l, o, near, g⟩ := ih rfl β0
    have s0 : (0 : ℝ) ≤ n / (n + 1) := by positivity
    have s1 : (n / (n + 1) : ℝ) ≤ 1 := by bound
    replace hτ : τ * (2 - n / (n + 1)) = 1 := by rw [hτ]; push_cast; field
    generalize (n / (n + 1) : ℝ) = s at s0 s1 hτ near g
    have lo : 1 / 2 ≤ τ := by nlinarith
    have le : s ≤ τ := by nlinarith [sq_nonneg (1 - s)]
    obtain ⟨G, l', o', near'⟩ := exists_grows (t := τ * c) cR cS d x j (by positivity) β0
    replace near := near.sup near' (by gcongr) l l' (by sites)
    have key := step τ ⟨lo, by nlinarith⟩ _ (sup_le l l') F le_sup_left o (by sites) fun Z l o => by linarith [near Z l o]
    replace key := mul_le_mul_of_nonneg_left key (show 0 ≤ 2 - s by linarith)
    rw [← mul_assoc, mul_comm _ τ, hτ] at key
    refine ⟨_, sup_le l l', by sites, fun Z l o => by linarith [near Z l o], fun Z i z => ?_⟩
    push_cast
    linarith [near Z i z, g _ (sup_le l l') (by sites), mul_le_mul_of_nonneg_right key c0.le,
      mul_le_mul_of_nonneg_right (dim (F ⊔ G)) (mul_nonneg (sub_nonneg.2 le) c0.le), mul_nonneg s0 (mul_pos E0 c0).le]

set_option maxHeartbeats 400000 in
theorem SubsequentFrameCondition.grows [HasLim Q] (h : SubsequentFrameCondition w R X Q A α Λ μ η e) (c : R.Countable) (q : ∀ z, On Rᶜ (Q z)) (a : ∀ z, Flat (A z) ∧ On R (A z) ∧ 1 - rk (A z) = α)
    (α0 : 0 < α) (Λ0 : 0 < Λ) (μ0 : 0 < μ) (u0 : 0 < u) (E0 : 0 < E) (j : w.share (fun z => Q z ⊔ A z) J ≤ α * δ) (lt : μ * (η + δ) < E)
    (dim : v ≤ w.hull (u * μ) X Q) (n : ℕ) : Grows R X J (n / (n + 1) * (Λ * α / μ)) ((n / (n + 1) * v - u * (e + 3 * n * E)) * (Λ * α / μ)) := by
  obtain ⟨⟨κ, κ0, ρ, ρ0, h⟩, ⟨S, cS, oX, oJ⟩, T, cT, oQ⟩ := And.intro h (And.intro (Sys.exists_sites X J) (HasLim.exists_on Q))
  obtain ⟨U, C, D, B, cU, d, fc, fd, i, oC, oD, b, h⟩ := h _ (c.union (cS.union cT))
  have := HasLim.of_on cU fun z => (b z).2.1
  have := sub_pos.2 lt
  have prod {F} {Z : P → L.Sub Unit} (f : On Uᶜ F) (o : ∀ z, On Uᶜ (Z z)) : w.share (fun z => Z z ⊔ B z) (F ⊓ C) ≤ ρ * w.share Z F := (w.mono fun z =>
    (fc.excess_inf_sup_le_of_flat (b z).1 (b z).2.2.1 (by simpa) (by simpa using (b z).2.1) f (o z)).trans (mul_le_mul_of_nonneg_right (b z).2.2.2 (exc_nonneg ..))).trans_eq (w.const_mul ..)
  refine (exists_chain (X := X) (J := J) (σ := fun F => u * μ * w.share Q F) (H := fun F => u / (κ * ρ) * w.hull (2 * μ * κ) (F ⊓ C) fun z => Q z ⊔ B z)
    (c := Λ * α / μ) (ζ := κ * ρ * (Λ * α / μ) * (E - μ * (η + δ))) c cU (by sites) (by sites) (by sites) (by positivity) (mul_pos u0 E0) (by positivity)
    (by simp (disch := positivity)) (fun F => dim.trans (w.hull_le ..)) ?_ n rfl one_pos).elim fun F ⟨l, o, _, g⟩ Z i z => le_trans ?_ (g Z i z)
  · rintro τ ⟨lo, hi⟩ G l F le f o g
    have τ0 : 0 < τ := by linarith
    have t0 : 0 < τ * (Λ * α / μ) := by positivity
    have main : κ * ρ * (μ * w.share Q G - E) / τ ≤ w.hull (μ * κ / τ) (G ⊓ C) fun z => Q z ⊔ B z := by
      refine le_hull_off c (by sites) (fun z => by sites [q z, (b z).2.1]) (by positivity) fun Y le y => ?_
      have s₁ : w.share (fun z => Q z ⊔ B z ⊔ A z) Y = w.share (fun z => Q z ⊔ B z) Y * α := (w.congr fun z => by
        obtain ⟨fa, oa, r⟩ := a z
        rw [fa.rankModulo_sup_flat_eq_mul_corank (by sites) (by sites [q z, (b z).2.1]), r]).trans (w.mul_const ..)
      have s₂ := prod (F := J) (Z := fun z => Q z ⊔ A z) (by sites) fun z => by sites [oQ z, (a z).2.1]
      have low := (h G l o).2
      simp only [sup_right_comm _ (A _)] at s₂
      grw [w.hull_le _ _ _ (Y ⊔ J ⊓ C), g.petridis t0.le l fc fd i oC oD (by sites) o (by sites) le y, w.share_sup_le, s₁, s₂, j] at low
      field_simp at low ⊢; linarith
    have sum := w.hull_add_quot (Λ := 2 * μ * κ) (inf_le_inf_right C le) fun z => Q z ⊔ B z
    grw [w.hull_le_quot_add _ (F ⊓ C) _, w.hull_mono_left _ (show μ * κ / τ ≤ 2 * μ * κ by grw [← lo]; linarith) le_rfl, le_sub_left_of_add_le sum,
      prod (by sites) fun z => by sites [oQ z]] at main
    generalize w.hull _ (G ⊓ C) _ = x, w.hull (2 * μ * κ) (F ⊓ C) _ = y at main ⊢
    field_simp at main ⊢; linarith
  · have := w.share_nonneg Q F
    grw [(h F l o).1, ← show (1 : ℝ) ≤ 2 - n / (n + 1) by linarith [show (n / (n + 1) : ℝ) ≤ 1 by bound]]
    apply le_of_eq; field

end RankTwoForms.Descent

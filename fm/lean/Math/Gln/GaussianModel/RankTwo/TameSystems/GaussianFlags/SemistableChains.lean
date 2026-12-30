import Gln.GaussianModel.RankTwo.TameSystems.GaussianFlags.IteratedSums
import Gln.GaussianModel.MaassForms.Variety.Axiomatic.Sheaves.Slopes

namespace Maass.Gauss
open GaussianFoundations GaussianFoundations.Galois Lin.Sub MeasureTheory Set Varieties.Printed.Sheaves Varieties.Printed.Counting

variable {L : Lin} [World L] {x y z : GaussianFoundations.Flag (L.Sub Unit)} {A A' B B' Y Z : L.Sub Unit} {S S' : Set Site} {a b s T T' η η' Λ : ℝ}
  {Φ Ψ : (ℝ → L.Sub Unit → ℝ) → ℝ}

theorem rk_inf_layer (y : On S Y) (a : On S A) (a' : On S A') (z : On Sᶜ Z) (b : On Sᶜ B) (l : A ≤ A') :
    rk (Y ⊓ Z ⊓ (A ⊔ A' ⊓ B)) = rk (Y ⊓ A) * rk Z + (rk (Y ⊓ A') - rk (Y ⊓ A)) * rk (Z ⊓ B) := by
  have e (U V : L.Sub Unit) : exc U V = rk U - rk (U ⊓ V) := by rw [exc]; linarith [rk_sup_add_inf U V]
  have := excess_inf_sup_of_on_compl₂ (Class.inf _ y a') a z b
  rw [e, e, e, show Y ⊓ A' ⊓ A = Y ⊓ A by order, (On.indep_compl (Class.inf _ y a') z).rk_inf] at this
  rw [inf_comm A', ← sup_inf_assoc_of_le _ l, show Y ⊓ Z ⊓ ((A ⊔ B) ⊓ A') = Y ⊓ A' ⊓ Z ⊓ (A ⊔ B) by ac_rfl]
  linarith

theorem meanOn_layer (s : ∀ t, On S (y t)) (o : ∀ t, On Sᶜ (z t)) (a : On S A) (a' : On S A') (b : On Sᶜ B) (l : A ≤ A') :
    (y + z).meanOn (A ⊔ A' ⊓ B) = y.meanOn A + rk B * (y.meanOn A' - y.meanOn A) + (rk A * z.mean + (rk A' - rk A) * z.meanOn B) := by
  have F := Flag.factors_on (L := L) (disjoint_compl_right (a := S))
  have v := (F.left.ind a).add (F.left.ind a') F.left F.closed_left
  have w := F.right.ind b
  have ae := Flag.Integrates.zero.ae_eq (Flag.integrates_pair_add y z (.ind A + .ind A' + .ind B)) (fun t => sub_nonneg.2 (Flag.le_meanOn_add ..)) (by
    rw [F.pair_add s o v w, Flag.pair_comm y (_ + .ind B), F.pair_add_left v w s, Flag.pair_comm z (_ + _), add_comm _ (Flag.ind B),
      F.symm.pair_add_left w v o, Flag.pair_comm _ y, Flag.pair_comm _ z]
    linarith)
  obtain ⟨t, e, m⟩ := (Measure.dense_of_ae ae).exists_between one_lt_two
  have step : (Flag.ind A + .ind A' + .ind B) t = A ⊔ A' ⊓ B := by
    obtain ⟨c, rfl⟩ : ∃ c, t = 1 + 3 * c := ⟨(t - 1) / 3, by ring⟩
    have p : ¬c ≤ 0 := by grind
    have q : c ≤ 1 := by grind
    have r : ¬1 + c ≤ 0 := by grind
    have up (i j k) (h : i + j + k ≤ 1 + 3 * c) := (Flag.add_le_sup (.ind A + .ind A') (.ind B) h).trans (sup_le_sup_right (Flag.add_le_sup _ _ le_rfl) _)
    have down (i j k) (h : 1 + 3 * c ≤ i + j + k) := (inf_le_inf_right _ (Flag.inf_le_add _ _ le_rfl)).trans (Flag.inf_le_add (.ind A + .ind A') (.ind B) h)
    refine le_antisymm ?_ (sup_le ?_ ?_)
    · rw [inf_comm A', ← sup_inf_assoc_of_le _ l]
      exact le_inf (by simpa [Flag.ind_apply, p, q, r] using up c (1 + c) c (by linarith)) (by simpa [Flag.ind_apply, p, q, r, l] using up c c (1 + c) (by linarith))
    · simpa [Flag.ind_apply, l, zero_lt_one.not_ge] using down 1 1 0 (by grind)
    · simpa [Flag.ind_apply, zero_lt_one.not_ge] using down 0 1 1 (by grind)
  rw [mem_setOf, step, eq_comm, sub_eq_zero] at e
  rw [e]
  have r := rk_inf_layer (Class.top _) a a' (Class.top _) b l
  congr 1
  · refine (y.integrates_meanOn _).unique ((y.integrates_meanOn A).add (((y.integrates_meanOn A').sub (y.integrates_meanOn A)).mul _)) fun t => ?_
    have := rk_inf_layer (s t) a a' (Class.top _) b l
    simp at this r; split_ifs <;> linarith
  · refine (z.integrates_meanOn _).unique ((z.integrates_mean.mul _).add ((z.integrates_meanOn B).mul _)) fun t => ?_
    have := rk_inf_layer (Class.top _) a a' (o t) b l
    simp at this r ⊢; split_ifs <;> linarith

theorem adds_layer (a : IsSubbundlePair A A') (b : IsSubbundlePair B B') (o : On S A) (o' : On S A') (p : On Sᶜ B) (p' : On Sᶜ B') : Adds A A' B B' (A ⊔ A' ⊓ B) (A ⊔ A' ⊓ B') := by
  have h := adds_inf a b
  obtain ⟨a, a', l⟩ := a
  obtain ⟨b, b', m⟩ := b
  have e {B Z} (b : Bdl B) (p : On Sᶜ B) (z lo hi) := staircase (Z := Z) ht_sup_add_inf a a' b z l lo hi (by
    rw [(On.indep_compl o p).ht_sup a b, (On.indep_compl o p).ht_inf a b]; linarith)
  refine h.alike (alike_of_sup_inf h.isSubbundlePair_tensor ⟨by in_class, by in_class, by gcongr⟩ (by order) ?_ ?_)
  · rw [← inf_sup_assoc_of_le _ (inf_le_inf_left _ m)]; congr 1; order
  · linarith [e b p a inf_le_left le_rfl, e b' p' a inf_le_left le_rfl, e b p (Class.inf _ a b') (by gcongr) inf_le_left]

inductive Chain (S : Set Site) (T η : ℝ) : L.Sub Unit → L.Sub Unit → ((ℝ → L.Sub Unit → ℝ) → ℝ) → Prop
  | piece {A B : L.Sub Unit} (s : ℝ) : IsSubbundlePair A B → On S A → On S B → |s| ≤ T → ht A - ht B = s * (rk B - rk A) → SlopesLe 0 A B (s + η) →
    Chain S T η A B fun g => g s B - g s A
  | append {A B C Φ Ψ} : Chain S T η A B Φ → Chain S T η B C Ψ → Chain S T η A C fun g => Φ g + Ψ g

abbrev weight (Z : L.Sub Unit) (s : ℝ) (F : L.Sub Unit) : ℝ := s * rk (Z ⊓ F)

abbrev square (s : ℝ) (F : L.Sub Unit) : ℝ := s ^ 2 * rk F

noncomputable abbrev moment (y : GaussianFoundations.Flag (L.Sub Unit)) (s : ℝ) (F : L.Sub Unit) : ℝ := s * y.meanOn F

theorem abs_induced_sub (l : A ≤ B) (Y Z) : letI r (X : L.Sub Unit) := rk (X ⊓ B) - rk (X ⊓ A)
    |r Y - r Z| ≤ r (Y ⊔ Z) - r (Y ⊓ Z) ∧ |r Y - r Z| ≤ rk B - rk A := by
  have m {X X' : L.Sub Unit} (h : X ≤ X') := Flag.rectangle h l
  have a := m (bot_le (a := Y ⊓ Z))
  have b := m (le_top (a := Y ⊔ Z))
  simp only [bot_inf_eq, top_inf_eq, abs_le] at a b ⊢
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
    linarith [m (inf_le_left : Y ⊓ Z ≤ _), m (inf_le_right : Y ⊓ Z ≤ _), m (le_sup_left : _ ≤ Y ⊔ Z), m (le_sup_right : _ ≤ Y ⊔ Z)]

namespace Chain

section
variable (c : Chain S T η A B Φ)
include c

theorem le : A ≤ B := by
  induction c with
  | piece _ h => exact h.le
  | append _ _ p q => exact p.trans q

theorem weight_of_le (h : Z ≤ A) : Φ (weight Z) = 0 := by
  induction c with
  | piece _ q => simp [weight, h, h.trans q.le]
  | append c _ p q => simp [p h, q (h.trans c.le)]

theorem weight_of_ge (h : B ≤ Z) : Φ (weight Z) = ht A - ht B := by
  induction c with
  | piece _ q _ _ _ e => simp [weight, h, q.le.trans h, e, mul_sub]
  | append _ c p q => simp [q h, p (c.le.trans h)]

theorem square_le : Φ square ≤ T ^ 2 * (rk B - rk A) := by
  induction c with
  | piece s q _ _ l => simp only [square, ← mul_sub, ← sq_abs s]; have := sub_nonneg.2 (rk_mono q.le); gcongr
  | append _ _ p q => dsimp only; linarith

theorem integrates (y : GaussianFoundations.Flag (L.Sub Unit)) :
    Flag.Integrates (fun t => Φ (weight (y t)) - if t ≤ 0 then ht A - ht B else 0) (Φ (moment y)) := by
  induction c with
  | @piece A B s _ _ _ _ e =>
    exact (((y.integrates_meanOn B).mul s).sub ((y.integrates_meanOn A).mul s)).congr (fun t => by simp only [weight, e]; split_ifs <;> ring) rfl
  | append _ _ p q => exact (p.add q).congr (fun t => by split_ifs <;> ring) rfl

theorem le_weight (z : Bdl Z) (e : 0 ≤ η) : ht (Z ⊓ A) - ht (Z ⊓ B) ≤ Φ (weight Z) + η * (rk B - rk A) := by
  induction c with
  | @piece A B s q _ _ _ _ h =>
    have l : Z ⊓ B ⊔ A ≤ B := sup_le inf_le_right q.le
    have a := slopesLe_zero.1 h _ (Class.sup _ (Class.inf _ z q.2) q.1) le_sup_right l
    have b := ht_sup_add_inf (Class.inf _ z q.2) q.1
    have r := rk_sup_add_inf (Z ⊓ B) A
    rw [inf_assoc, inf_eq_right.2 q.le] at b r
    simp only [weight]
    linear_combination a + b + (s + η) * r + η * rk_mono l - η * r
  | append _ _ p q => dsimp only; linarith

theorem weight_sub_le {μ : ℝ} (l : 0 ≤ Λ) (m : 0 ≤ μ) (h : ∀ s : ℝ, |s| ≤ T → |s| ≤ Λ + μ * s ^ 2) (Y Z) : Φ (weight Y) - Φ (weight Z) ≤
    Λ * (rk ((Y ⊔ Z) ⊓ B) - rk ((Y ⊔ Z) ⊓ A) - (rk (Y ⊓ Z ⊓ B) - rk (Y ⊓ Z ⊓ A))) + μ * Φ square := by
  induction c with
  | @piece A B s q _ _ t =>
    obtain ⟨a, b⟩ := abs_induced_sub q.le Y Z
    have := le_abs_self (s * (rk (Y ⊓ B) - rk (Y ⊓ A) - (rk (Z ⊓ B) - rk (Z ⊓ A))))
    grw [abs_mul, h s t] at this
    simp only [weight, square]
    linear_combination this + Λ * a + μ * s ^ 2 * b
  | append _ _ p q => dsimp only; linarith

end

theorem layer (c : Chain S' T' η' B B' Ψ) (n : Disjoint S S') (oy : ∀ t, On S (y t)) (oz : ∀ t, On S' (z t)) (q : IsSubbundlePair A A') (a : On S A) (a' : On S A')
    (t : |s| ≤ T) (e : ht A - ht A' = s * (rk A' - rk A)) (h : SlopesLe 0 A A' (s + η)) :
    ∃ Φ, Chain (S ∪ S') (T + T') (η + η') (A ⊔ A' ⊓ B) (A ⊔ A' ⊓ B') Φ ∧
      Φ square = (rk A' - rk A) * (s ^ 2 * (rk B' - rk B) + 2 * s * (ht B - ht B') + Ψ square) ∧
      Φ (moment (y + z)) = (y.meanOn A' - y.meanOn A) * (s * (rk B' - rk B) + (ht B - ht B')) +
        (rk A' - rk A) * (s * (z.meanOn B' - z.meanOn B) + Ψ (moment z)) := by
  induction c with
  | @piece B B' s' q' b b' t' e' h' =>
    have p := adds_layer q q' a a' (On.compl b n) (On.compl b' n)
    have r := rk_inf_layer (Class.top _) a a' (Class.top _) (On.compl b n) q.le
    have r' := rk_inf_layer (Class.top _) a a' (Class.top _) (On.compl b' n) q.le
    simp at r r'
    have o {B : L.Sub Unit} (b : On S' B) : On (S ∪ S') (A ⊔ A' ⊓ B) := Class.sup _ (On.inl a) (Class.inf _ (On.inl a') (On.inr b))
    have m {B : L.Sub Unit} (b : On S' B) := meanOn_layer oy (fun t => On.compl (oz t) n) a a' (On.compl b n) q.le
    refine ⟨_, .piece (s + s') p.isSubbundlePair_tensor (o b) (o b') ((abs_add_le ..).trans (add_le_add t t')) ?_ (add_add_add_comm s η s' η' ▸ p.le h h'), ?_, ?_⟩
    · rw [p.ht_eq, e, e', r, r']; ring
    · simp only [square, r, r']; rw [e']; ring
    · simp only [moment, m b, m b']; rw [e']; ring
  | append _ _ p q =>
    obtain ⟨_, c, u, v⟩ := p
    obtain ⟨_, c', u', v'⟩ := q
    exact ⟨_, c.append c', by linear_combination u + u', by linear_combination v + v'⟩

theorem mul (c : Chain S T η A A' Φ) (c' : Chain S' T' η' ⊥ ⊤ Ψ) (n : Disjoint S S') (oy : ∀ t, On S (y t)) (oz : ∀ t, On S' (z t)) :
    ∃ Θ, Chain (S ∪ S') (T + T') (η + η') A A' Θ ∧ Θ square = Φ square + (rk A' - rk A) * Ψ square ∧
      Θ (moment (y + z)) = Φ (moment y) + (ht A - ht A') * z.mean + (rk A' - rk A) * Ψ (moment z) := by
  induction c with
  | piece s q a a' t e h =>
    obtain ⟨Θ, c, u, v⟩ := c'.layer n oy oz q a a' t e h
    exact ⟨Θ, by simpa [q.le] using c, by rw [u]; simp [square]; ring, by rw [v, e]; simp [moment]; ring⟩
  | append _ _ p q =>
    obtain ⟨_, c, u, v⟩ := p
    obtain ⟨_, c', u', v'⟩ := q
    exact ⟨_, c.append c', by linear_combination u + u', by linear_combination v + v'⟩

end Chain
end Maass.Gauss

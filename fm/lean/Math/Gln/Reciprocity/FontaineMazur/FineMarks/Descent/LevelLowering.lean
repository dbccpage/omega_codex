import Gln.Reciprocity.FontaineMazur.FineMarks.Descent.Degeneration

noncomputable section

open Set Function CatZeroCone EuclideanCone FontaineMazurTheory.Traces
open scoped NNReal

namespace FontaineMazurTheory.Fine

open Descent

variable {P : Points} {Θ Θ' H Ω A B S : Type}

namespace Descent

variable [AddCommGroup Θ] [AddCommGroup Θ'] {K K' : Set Θ} {ξ : A → Θ}

theorem invariant_range [AddCommGroup H] (ι : H →+ Θ) : Invariant (range ι) ι := by
  rintro _ ⟨h, rfl⟩; exact ⟨.addRight h, by simp⟩

theorem invariant_id : Invariant K id := fun h _ => ⟨.addRight h, by simp⟩

theorem Invariant.mono (h : Invariant K ξ) (le : K' ⊆ K) : Invariant K' ξ := fun k hk => h k (le hk)

theorem Invariant.left (h : Invariant K ξ) (d : S → Θ) : Invariant K (displace ξ d) := fun k hk =>
  let ⟨g, e⟩ := h k hk
  ⟨g.prodCongr (.refl S), fun x => by simp [e, add_right_comm]⟩

theorem Invariant.right (h : Invariant K ξ) (d : S → Θ) : Invariant K (displace d ξ) := fun k hk =>
  let ⟨g, e⟩ := h k hk
  ⟨(Equiv.refl S).prodCongr g, fun x => by simp [e, add_assoc]⟩

theorem Invariant.congr (h : Invariant K ξ) {η : Ω → Θ} (e : Ω ≃ A) (eq : ∀ x, η x = ξ (e x)) : Invariant K η :=
  fun k hk => let ⟨g, hg⟩ := h k hk; ⟨e.trans (g.trans e.symm), fun x => by simp [eq, hg]⟩

theorem Invariant.comp (h : Invariant K ξ) (f : Θ →+ Θ') {K' : Set Θ'} (le : K' ⊆ f '' K) :
    Invariant K' fun a => f (ξ a) := fun _ hk => by
  obtain ⟨k, mem, rfl⟩ := le hk
  obtain ⟨g, e⟩ := h k mem
  exact ⟨g, by simp [e]⟩

theorem Invariant.prod (h : Invariant K ξ) {K' : Set Θ'} {ξ' : B → Θ'} (h' : Invariant K' ξ') :
    Invariant (K ×ˢ K') (Prod.map ξ ξ') := fun k hk =>
  let ⟨g, e⟩ := h k.1 hk.1
  let ⟨g', e'⟩ := h' k.2 hk.2
  ⟨g.prodCongr g', fun x => Prod.ext (e x.1) (e' x.2)⟩

end Descent

variable [Finite Ω] [Nonempty Ω] [Finite A] [Nonempty A] [Finite B] [Nonempty B] [Finite S] [Nonempty S]

namespace Box

section Natural

variable (Y Y' : Box P Θ) (β : P.Pairing) {η η' : Ω → Θ} {ξ ξ' : A → Θ}

theorem relabel_eq (e : Ω ≃ A) (h : ∀ x, η x = ξ (e x)) : P.relabel e (Y.pt η) = Y.pt ξ := by
  simp [Y.relabel_pt, h]

theorem relabel_eq_sum (e : Ω ≃ A × B) (h : ∀ x, η x = ξ (e x).1) : P.relabel e (Y.pt η) = P.sum (Y.pt ξ) 0 :=
  (Y.relabel_eq e h).trans (Y.pt_fst ξ)

theorem pt_snd (ξ : A → Θ) : (Y.pt fun x : B × A => ξ x.2) = P.sum 0 (Y.pt ξ) := by
  rw [← P.relabel_prodComm, ← Y.pt_fst, Y.relabel_pt]; rfl

theorem disagreement_eq_of_joint_law (e : Ω ≃ A × B) (h : ∀ x, η x = ξ (e x).1) (h' : ∀ x, η' x = ξ' (e x).1) :
    β.dis (Y.pt η) (Y'.pt η') = β.dis (Y.pt ξ) (Y'.pt ξ') := by
  rw [← β.dis_relabel_relabel e, Y.relabel_eq_sum e h, Y'.relabel_eq_sum e h', β.dis_sum_sum_left]

theorem disagreement_pt_congr_equiv (e : Ω ≃ A) (h : ∀ x, η x = ξ (e x)) (h' : ∀ x, η' x = ξ' (e x)) :
    β.dis (Y.pt η) (Y'.pt η') = β.dis (Y.pt ξ) (Y'.pt ξ') := by
  rw [← β.dis_relabel_relabel e, Y.relabel_eq e h, Y'.relabel_eq e h']

@[simps] def comap (f : Θ' → Θ) : Box P Θ' where
  pt ξ := Y.pt fun x => f (ξ x)
  relabel_pt e _ := Y.relabel_pt e _
  pt_fst ξ := Y.pt_fst fun x => f (ξ x)

def prod (Y' : Box P Θ') : Box P (Θ × Θ') where
  pt ξ := (Y.pt fun x => (ξ x).1) ∔ Y'.pt fun x => (ξ x).2
  relabel_pt e _ := by rw [P.relabel_coneAdd, Y.relabel_pt, Y'.relabel_pt]
  pt_fst ξ := by rw [Y.pt_fst fun x => (ξ x).1, Y'.pt_fst fun x => (ξ x).2, P.sum_coneAdd_sum, coneAdd_zero]

theorem prod_pt (Y' : Box P Θ') (ξ : A → Θ) (ξ' : B → Θ') :
    (Y.prod Y').pt (Prod.map ξ ξ') = P.sum (Y.pt ξ) (Y'.pt ξ') := by
  simp [prod, Y.pt_fst ξ, Y'.pt_snd ξ', P.sum_coneAdd_sum]

theorem relabel_prod (Y' : Box P Θ') {η : Ω → Θ × Θ'} (ξ : A → Θ) (ξ' : B → Θ') (e : Ω ≃ A × B)
    (h : ∀ x, η x = (ξ (e x).1, ξ' (e x).2)) : P.relabel e ((Y.prod Y').pt η) = P.sum (Y.pt ξ) (Y'.pt ξ') :=
  ((Y.prod Y').relabel_eq (ξ := Prod.map ξ ξ') e h).trans (Y.prod_pt Y' ξ ξ')

end Natural

variable [AddCommGroup Θ] [AddCommGroup Θ'] {Y Y' : Box P Θ} {β : P.Pairing} {K K' : Set Θ} {Λ Λ' : ℝ≥0}
  {ξ ξ' : A → Θ} {ε ε' : ℝ}

theorem exists_relabel_displace (h : Invariant K ξ) {d : S → Θ} (mem : ∀ z, d z ∈ K) :
    ∃ e : Equiv.Perm (A × S), (∀ x, (e x).2 = x.2) ∧
      ∀ Y : Box P Θ, P.relabel e (Y.pt (displace ξ d)) = P.sum (Y.pt ξ) 0 := by
  choose g hg using fun z => h _ (mem z)
  exact ⟨Equiv.prodCongrLeft g, fun _ => rfl, fun Y => Y.relabel_eq_sum _ fun x => (hg x.2 x.1).symm⟩

theorem disagreement_displace_of_invariant (h : Invariant K ξ) {d : S → Θ} (mem : ∀ z, d z ∈ K) :
    β.dis (Y.pt (displace ξ d)) (Y'.pt (displace ξ d)) = β.dis (Y.pt ξ) (Y'.pt ξ) := by
  obtain ⟨e, -, he⟩ := exists_relabel_displace (P := P) h mem
  rw [← β.dis_relabel_relabel e, he, he, β.dis_sum_sum_left]

theorem mass_displace_id [Finite Θ] : P.mass (Y.pt (displace ξ id)) = P.mass (Y.pt id) := by
  let e : A × Θ ≃ Θ × A :=
    ⟨fun x => (ξ x.1 + x.2, x.1), fun x => (x.2, x.1 - ξ x.2), fun x => by simp, fun x => by simp⟩
  rw [← P.mass_relabel e, Y.relabel_eq_sum (ξ := id) e (by intro; rfl)]; simp

theorem excess_congr [Finite Θ] {η : Ω → Θ} (e : Ω ≃ A) (h : ∀ x, η x = ξ (e x)) : Y.excess β η = Y.excess β ξ := by
  rw [excess, ← β.pair_relabel (e.prodCongr (.refl Θ)), Y.relabel_eq (ξ := displace ξ id) _ (by simp [h]),
    P.relabel_prodCongr, P.relabel_neg, P.relabel_zero, excess]

theorem excess_prod [Finite Θ] [Finite Θ'] (Y' : Box P Θ') (ξ' : B → Θ') :
    (Y.prod Y').excess β (Prod.map ξ ξ') = Y.excess β ξ + Y'.excess β ξ' := by
  rw [excess, ← β.pair_relabel (Equiv.prodProdProdComm A B Θ Θ'),
    Y.relabel_prod Y' (displace ξ id) (displace ξ' id) _ (by intro; rfl), ← Prod.map_id, prod_pt, ← P.sum_neg,
    ← P.sum_zero, P.relabel_prodProdProdComm, β.pair_sum, P.mass_sum, excess, excess]
  ring

theorem sees_eq_zero [β.IsLocal] (h : Invariant univ ξ) (d : S → Θ) : Y.sees β ξ d = 0 := by
  obtain ⟨e, snd, he⟩ := exists_relabel_displace (P := P) h (d := d) fun _ => trivial
  rw [sees, ← β.pair_relabel e, he, ← P.noise_infoSubWhole_snd, P.noise_relabel_infoSubWhole_eq e (W := Prod.snd) (by simp [snd]), P.noise_infoSubWhole_snd]
  simp

namespace Reads

variable {η η' : ℝ} (r : Y.Reads K Λ η)
include r

theorem mono (sub : K ⊆ K') (le : Λ ≤ Λ') (le' : η ≤ η') : Y.Reads K' Λ' η' :=
  ⟨fun h => (r.norm_le (h.mono sub)).trans le, fun h d => (r.mass_le (h.mono sub) d).trans
    (mul_le_mul_of_nonneg_right le' (add_nonneg (norm_nonneg _) zero_le_one)),
    fun h d => (r.isOver (h.mono sub) d).mono le le', fun h d => (r.isOver_top h d).mono le le_rfl⟩

theorem top : Y.Reads univ Λ 0 := by
  refine ⟨fun h => r.norm_le (h.mono (subset_univ K)), fun h d => ?_, r.isOver_top, r.isOver_top⟩
  obtain ⟨e, -, he⟩ := exists_relabel_displace (P := P) h (d := d) fun _ => trivial
  rw [← P.mass_relabel e, he]; simp

theorem comap (f : Θ' →+ Θ) (onto : Surjective f) {K' : Set Θ'} (le : K ⊆ f '' K') : (Y.comap f).Reads K' Λ η where
  norm_le h := r.norm_le (h.comp f le)
  mass_le h d := by
    simp only [comap_pt, displace_apply, map_add]
    exact r.mass_le (h.comp f le) fun z => f (d z)
  isOver h d := by
    simp only [comap_pt, displace_apply, map_add]
    exact r.isOver (h.comp f le) fun z => f (d z)
  isOver_top h d := by
    simp only [comap_pt, displace_apply, map_add]
    exact r.isOver_top (h.comp f (by simp [onto.range_eq])) fun z => f (d z)

theorem prod {Y' : Box P Θ'} {K' : Set Θ'} (r' : Y'.Reads K' Λ' η') (zero : 0 ∈ K) (zero' : 0 ∈ K') :
    (Y.prod Y').Reads (K ×ˢ K') (Λ + Λ') (η + η') := by
  have a := r.comap (.fst Θ Θ') Prod.fst_surjective (K' := K ×ˢ K') fun k hk => ⟨(k, 0), ⟨hk, zero'⟩, rfl⟩
  have b := r'.comap (.snd Θ Θ') Prod.snd_surjective (K' := K ×ˢ K') fun k hk => ⟨(0, k), ⟨zero, hk⟩, rfl⟩
  refine ⟨fun h => (norm_coneAdd_le _ _).trans (add_le_add (a.norm_le h) (b.norm_le h)), fun h d => ?_,
    fun h d => ?_, fun h d => ?_⟩
  · simp only [Box.prod, P.mass_coneAdd]
    rw [add_sub_add_comm, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (a.mass_le h d) (b.mass_le h d))
  · have := (a.isOver h d).coneAdd (b.isOver h d)
    rwa [coneAdd_zero] at this
  · have := (a.isOver_top h d).coneAdd (b.isOver_top h d)
    rwa [coneAdd_zero, add_zero] at this

variable [β.IsLocal]

theorem pair_top_le (top : Invariant univ ξ) (d : S → Θ) (y : P.Point A) (z : P.Point S) :
    β.pair (P.sum y z) (Y.pt (displace ξ d)) ≤ β.pair y (Y.pt ξ) := by
  simpa using ((r.isOver_top top d).follows (β := β) le_rfl (by rw [← sees, sees_eq_zero top]; simp)).pair_sum_le y z

variable [Finite Θ] (inv : Invariant K ξ)

theorem pair_le (d : S → Θ) (y : P.Point A) (z : P.Point S) :
    β.pair (P.sum (P.sum y z) 0) (Y.pt (displace (displace ξ d) id)) ≤ β.pair (P.sum y 0) (Y.pt (displace ξ id)) := by
  let e : (A × S) × Θ ≃ (A × Θ) × S :=
    ((Equiv.prodAssoc A S Θ).trans ((Equiv.refl A).prodCongr (.prodComm S Θ))).trans (Equiv.prodAssoc A Θ S).symm
  have test : P.relabel e (P.sum (P.sum y z) 0) = P.sum (P.sum y 0) z := by
    rw [← P.relabel_relabel, ← P.relabel_relabel, P.relabel_prodAssoc, P.relabel_prodCongr, P.relabel_prodComm,
      P.relabel_refl, P.relabel_prodAssoc_symm]
  rw [← β.pair_relabel e, test, Y.relabel_eq (ξ := displace (displace ξ id) d) e (by intro; exact add_right_comm _ _ _)]
  exact r.pair_top_le (invariant_id.right ξ) d _ _

theorem excess_displace_le (d : S → Θ) : Y.excess β (displace ξ d) ≤ Y.excess β ξ := by
  rw [excess, excess, ← P.sum_neg]
  exact add_le_add (r.pair_le d _ _) le_rfl

include inv

theorem mass_sub_le : P.mass (Y.pt ξ) - P.mass (Y.pt id) ≤ η * (‖P.neg A‖ + 1) := by
  simpa only [mass_displace_id] using (abs_sub_le_iff.1 (r.mass_le inv id)).2

theorem sees_le (margin : Margin Λ ε) (card : Real.log (Nat.card A) ≤ Λ ^ 2) (hη : η = ε ^ 4)
    (le : Y.excess β ξ ≤ ε ^ 4) {d : S → Θ} (r' : Y.Reads K' Λ η') (inv' : Invariant K' (displace ξ d)) (nonneg : 0 ≤ η')
    (small : η' * (‖P.neg (A × S)‖ + 1) ≤ 2 * Λ * ε ^ 4) : Y.sees β ξ d ≤ ε := by
  have pos := margin.pos
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0, c = ε ^ 2 := ⟨⟨ε ^ 2, sq_nonneg ε⟩, rfl⟩
  have h1 := (r'.isOver inv' id).le_pair β (c • P.sum (P.neg A) 0)
  have e : c • P.sum (P.neg A) 0 ∔ Λ • P.neg (A × S) = P.sum ((c + Λ) • P.neg A) (Λ • P.neg S) := by
    rw [← P.sum_neg, P.smul_sum, P.smul_sum, P.sum_coneAdd_sum, smul_coneAdd_smul]; simp
  have e' : P.sum ((c + Λ) • P.neg A) (0 : P.Point Θ) = (c + Λ) • P.sum (P.neg A) 0 := by simp [P.smul_sum]
  have h2 := r.pair_le (β := β) (ξ := ξ) d ((c + Λ) • P.neg A) (Λ • P.neg S)
  rw [e', β.smul_pair, NNReal.coe_add, hc] at h2
  rw [e, β.smul_pair, EuclideanCone.norm_smul, P.norm_sum_zero, mul_pow, P.norm_neg_sq, hc] at h1
  have h3 : η' ≤ 2 * Λ := by
    linarith [mul_nonneg nonneg (norm_nonneg (P.neg (A × S))),
      mul_le_mul_of_nonneg_left (margin.pow 4).le_one Λ.coe_nonneg]
  refine le_of_mul_le_mul_left ?_ (pow_pos pos 2)
  have h4 : P.mass (Y.pt ξ) - P.mass (Y.pt id) ≤ ε ^ 2 * (Λ + 1) := (r.mass_sub_le inv).trans
    (mul_le_mul (hη.trans_le (margin.pow_le 4 2)) (add_le_add (norm_neg_le card) le_rfl)
      (add_nonneg (norm_nonneg _) zero_le_one) (sq_nonneg ε))
  unfold excess at le
  unfold sees
  linarith [mul_le_mul_of_nonneg_left h4 (sq_nonneg ε), mul_le_mul_of_nonneg_left (r'.mass_sub_le inv') Λ.coe_nonneg,
    mul_le_mul_of_nonneg_left le (by positivity : 0 ≤ ε ^ 2 + Λ), mul_le_mul_of_nonneg_left h3 nonneg,
    mul_le_mul_of_nonneg_left small Λ.coe_nonneg, mul_le_mul_of_nonneg_left card (pow_pos pos 4).le,
    margin.mul_pow_le 0 4 3, margin.mul_pow_le 1 4 3, margin.mul_pow_le 2 4 3, margin.pow_le 6 4, pow_pos pos 3]

end Reads

variable [Finite Θ] [Finite Θ']

structure BlindTopDigitInvariant (Y : Box P Θ) (β : P.Pairing) (Λ : ℝ≥0) (ε : ℝ) (ξ : A → Θ) : Prop where
  reads : ∃ K, 0 ∈ K ∧ Y.Reads K Λ ε ∧ Invariant K ξ
  excess_le : Y.excess β ξ ≤ ε

def Rounds (Y : Box P Θ) (Λ : ℝ≥0) (ε : ℝ) (ζ : B → Θ) : Prop :=
  ∃ K η, Y.Reads K Λ η ∧ Invariant K ζ ∧ 0 ≤ η ∧ η * (‖P.neg B‖ + 1) ≤ ε

theorem Tame.blindTopDigitInvariant_of_tame [AddCommGroup H] [Finite H] {ι : H →+ Θ} {T : ℕ} (h : Y.Tame β ι T) : Y.BlindTopDigitInvariant β T (tiny T) ι :=
  ⟨⟨range ι, ⟨0, map_zero ι⟩, h.reads, invariant_range ι⟩, h.excess_le⟩

namespace BlindTopDigitInvariant

variable (b : Y.BlindTopDigitInvariant β Λ ε ξ)
include b

theorem norm_le : ‖Y.pt ξ‖ ≤ Λ := let ⟨_, _, r, inv⟩ := b.reads; r.norm_le inv

theorem top : Y.Reads univ Λ 0 := let ⟨_, _, r, _⟩ := b.reads; r.top

theorem rounds {ζ : B → Θ} (h : Invariant univ ζ) (nonneg : 0 ≤ ε') : Y.Rounds Λ ε' ζ :=
  ⟨univ, 0, b.top, h, le_rfl, by simpa⟩

theorem isOver (d : S → Θ) : Over Λ ε (Y.pt (displace ξ d)) (Y.pt ξ) 0 := let ⟨_, _, r, inv⟩ := b.reads; r.isOver inv d

theorem mass_le (d : S → Θ) : P.mass (Y.pt (displace ξ d)) - P.mass (Y.pt ξ) ≤ ε * (‖P.neg A‖ + 1) :=
  let ⟨_, _, r, inv⟩ := b.reads; le_of_abs_le (r.mass_le inv d)

theorem mono (le : Λ ≤ Λ') (le' : ε ≤ ε') : Y.BlindTopDigitInvariant β Λ' ε' ξ :=
  let ⟨K, z, r, inv⟩ := b.reads; ⟨⟨K, z, r.mono le_rfl le le', inv⟩, b.excess_le.trans le'⟩

theorem inner : Y.BlindTopDigitInvariant P.innerPairing Λ ε ξ :=
  ⟨b.reads, le_trans (by simpa [excess] using β.inner_le_pair _ _) b.excess_le⟩

theorem congr {η : Ω → Θ} (e : Ω ≃ A) (h : ∀ x, η x = ξ (e x)) : Y.BlindTopDigitInvariant β Λ ε η :=
  let ⟨K, z, r, inv⟩ := b.reads; ⟨⟨K, z, r, inv.congr e h⟩, (excess_congr e h).trans_le b.excess_le⟩

theorem prod {Y' : Box P Θ'} {ξ' : B → Θ'} (b' : Y'.BlindTopDigitInvariant β Λ' ε' ξ') :
    (Y.prod Y').BlindTopDigitInvariant β (Λ + Λ') (ε + ε') (Prod.map ξ ξ') :=
  let ⟨K, z, r, inv⟩ := b.reads
  let ⟨K', z', r', inv'⟩ := b'.reads
  ⟨⟨K ×ˢ K', ⟨z, z'⟩, r.prod r' z z', inv.prod inv'⟩,
    (excess_prod Y' ξ').trans_le (add_le_add b.excess_le b'.excess_le)⟩

variable [β.IsLocal]

theorem displaced (d : S → Θ) : Y.BlindTopDigitInvariant β Λ ε (displace ξ d) :=
  let ⟨K, z, r, inv⟩ := b.reads
  ⟨⟨K, z, r, inv.left d⟩, (r.excess_displace_le d).trans b.excess_le⟩

theorem sees_seed_le (margin : Margin Λ ε') (le : ε ≤ ε' ^ 4) (card : Real.log (Nat.card (A × S)) ≤ Λ ^ 2)
    (d : S → Θ) : Y.sees β ξ d ≤ ε' := by
  obtain ⟨⟨K, -, r, inv⟩, sees⟩ := b.mono le_rfl le
  have pos := pow_pos margin.pos 4
  refine r.sees_le inv margin ?_ rfl sees r (inv.left d) pos.le ?_
  · linarith [log_card_prod (Ω := A) (Ω' := S), Real.log_natCast_nonneg (Nat.card S)]
  · nlinarith [norm_neg_le (P := P) card, margin.one_le]

theorem sees_level_le (margin : Margin Λ ε') (le : ε ≤ ε' ^ 4) (card : Real.log (Nat.card A) ≤ Λ ^ 2)
    {ζ : B → Θ} (h : Y.Rounds Λ ε ζ) : Y.sees β ξ ζ ≤ ε' := by
  obtain ⟨⟨K, -, r, inv⟩, sees⟩ := b.mono le_rfl le
  obtain ⟨K', η, r', inv', nonneg, small⟩ := h
  refine r.sees_le inv margin card rfl sees r' (inv'.right ξ) nonneg ?_
  have : ‖P.neg (A × B)‖ + 1 ≤ 2 * Λ * (‖P.neg B‖ + 1) := by
    rw [← P.sum_neg]
    nlinarith [P.norm_sum_le (P.neg A) (P.neg B), norm_neg_le (P := P) card, margin.one_le, norm_nonneg (P.neg B)]
  linarith [mul_le_mul_of_nonneg_left this nonneg, mul_le_mul_of_nonneg_left (small.trans le) Λ.coe_nonneg]

theorem disagreement_sq_le_displace (b' : Y'.BlindTopDigitInvariant β Λ ε ξ') (margin : Margin Λ ε') (le : ε ≤ ε' ^ 36)
    (card : Real.log (Nat.card A) ≤ Λ ^ 2) {ζ ζ' : B → Θ} (h : Y.Rounds Λ ε ζ) (h' : Y'.Rounds Λ ε ζ') :
    β.dis (Y.pt ξ) (Y'.pt ξ') ^ 2 ≤ β.dis (Y.pt (displace ξ ζ)) (Y'.pt (displace ξ' ζ')) ^ 2 + ε' := by
  have le' := le.trans (margin.pow_le 36 9)
  have le : ε ≤ (ε' ^ 9) ^ 4 := le.trans_eq (by ring)
  simpa using ((b.isOver ζ).mono le_rfl le').sum_disagreement_sq_le (β := β) ((b'.isOver ζ').mono le_rfl le') margin card
    (b.displaced ζ).norm_le (b'.displaced ζ').norm_le (b.sees_level_le (margin.pow 9) le card h)
    (b'.sees_level_le (margin.pow 9) le card h')

theorem disagreement_sq_le_lower_level (b' : Y'.BlindTopDigitInvariant β Λ ε ξ) (margin : Margin Λ ε') (le : ε ≤ ε' ^ 36)
    (card : Real.log (Nat.card (A × S)) ≤ Λ ^ 2) {ζ : B → Θ} (h : Y.Rounds Λ ε ζ) (h' : Y'.Rounds Λ ε ζ)
    (inv : Invariant (range ξ) ζ) (d d' : S → Θ) :
    β.dis (Y.pt (displace ξ d)) (Y'.pt (displace ξ d')) ^ 2 ≤
      β.dis (Y.pt (displace ζ d)) (Y'.pt (displace ζ d')) ^ 2 + ε' := by
  choose g hg using fun a => inv _ (mem_range_self a)
  let e : (A × S) × B ≃ (B × S) × A := ⟨fun x => ((g x.1.1 x.2, x.1.2), x.1.1),
    fun x => ((x.2, x.1.2), (g x.2).symm x.1.1), fun x => by simp, fun x => by simp⟩
  have eq (d : S → Θ) (x) : displace (displace ξ d) ζ x = displace ζ d (e x).1 := by
    change ξ x.1.1 + d x.1.2 + ζ x.2 = ζ (g x.1.1 x.2) + d x.1.2
    rw [hg]; abel
  rw [← disagreement_eq_of_joint_law Y Y' β e (eq d) (eq d')]
  exact (b.displaced d).disagreement_sq_le_displace (b'.displaced d') margin le card h h'

end BlindTopDigitInvariant

end Box

end FontaineMazurTheory.Fine

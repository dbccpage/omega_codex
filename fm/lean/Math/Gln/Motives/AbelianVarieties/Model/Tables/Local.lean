import Gln.Motives.AbelianVarieties.Model.Tables.FiniteCover
import Gln.Motives.AbelianVarieties.Model.Tables.Strip
import Gln.Motives.AbelianVarieties.Covers.Curve.CrossingSplitting
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace ShtukaTheory.ModelOverPrimes
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Real Scaling Set
open AbelianMotives.Cloth (IsRed Drawn InPeriod above fil kf lift)
open GaussianFoundations (Lin Sheaves Places Flow Bdl)
open GaussianFoundations.Rules (IsOpenProfile)
open GaussianFoundations.Flag (extendedHeight)
open GaussianFoundations.Motives (Onto RegularPlace redAt)
open GaussianFoundations.Crossings (IsFrob Arith)
open GaussianFoundations.Integers (PrimePlace placesOver)
variable {L : Lin} [GaussianFoundations.World L] [Sheaves L] [Places L] {Zn : Zones L} {𝒵 : Flow} {c : GaussianFoundations.Curve L 𝒵} {γ : 𝒵 →ₜ* GalQ}
  {G : Type} [Group G] [Fintype G] {r : GalQ →* G} {A : Finset ℕ}

namespace Deck
variable (D : Deck Zn c γ r A) {B B' : Strip G} {p : Nat.Primes} {w cost : ℝ}

theorem ker_eq (B p) : D.table.ker B = kf c p (D.stripProfile B) 1 := by rw [kf, AbelianMotives.Cloth.fil_one, inf_top_eq]; rfl

theorem cell_shift {x : D.Z'} {j : ℤ} (lo : B'.lo = B.lo + j * D.Z'.pos x) (hi : B'.hi = B.hi + j * D.Z'.pos x)
    (e : B.σ = D.down (D.κ x) ^ j * B'.σ) : (· * (x ^ (-j))⁻¹) ⁻¹' D.cell B' = D.cell B := by
  ext z
  simp [cell, lo, hi, e, eq_mul_inv_iff_mul_eq]

theorem ae_cross : ∀ᵐ ω ∂allPlaces Zn.D, ∀ (q : Nat.Primes) φ (B B' : Strip G) Δ w, q.val ∈ A → (Zn.pri ω).p = q → (Zn.pri ω).IsFrob φ →
    0 < Δ → Motives.Strip.Covers B B' q (r φ) Δ → B'.h * logPrime q ≤ w → w ≤ 1 →
    redTo Zn.D ω Δ (kf c q (D.stripProfile B) w) ≤ redTo Zn.D ω Δ (kf c q (D.stripProfile B') w) := by
  have := D.tied.arith
  filter_upwards [D.ae_good fun q m => AbelianMotives.Cloth.ae_cross (D.isFrob m) (D.tied.drawn (D.good m).2), D.tied.ae_isRed, D.ae_colour]
    with ω k red col q φ B B' Δ w m e f pos cov l l'
  obtain ⟨o, red⟩ := red q (D.good m).2 e
  obtain ⟨j, lo, hi, σ⟩ := cov.shift
  have := k q m e B'.lo (D.cell B') (-j) B'.h B.h Δ w (D.isOpen_cell _).measurableSet
    (fun z z' => ⟨(D.pos_cell z').1, by linarith [(D.pos_cell z').2, cov.ok'.short]⟩) cov.ok'.nonneg ⟨l, l'⟩ pos (by
      have : B'.lo + ((-j : ℤ) : ℝ) * log q.val = B.lo := by rw [lo, logPrime]; push_cast; ring
      rw [this, min_comm]; exact cov.depth)
  rw [D.cell_shift (B := B) (by rwa [D.pos_θ]) (by rwa [D.pos_θ]) (by rwa [col q φ m e f, D.down_s])] at this
  exact (red Δ pos).le (mul_pos pos o) this

theorem ae_vanish : ∀ᵐ ω ∂allPlaces Zn.D, ∀ (p : Nat.Primes) (B : Strip G) Δ w w', p.val ∈ A → (Zn.pri ω).p = p → B.Ok → 0 < Δ → 0 ≤ w' →
    w ≤ 1 → Δ ≤ (w - w' - B.h * logPrime p) * exp B.lo → redTo Zn.D ω Δ (fil c p w') ≤ redTo Zn.D ω Δ (kf c p (D.stripProfile B) w) := by
  have := D.tied.arith
  filter_upwards [D.ae_good fun q m => AbelianMotives.Cloth.ae_vanish (D.tied.drawn (D.good m).2), D.tied.ae_isRed]
    with ω k red p B Δ w w' m e ok pos n l d
  obtain ⟨o, red⟩ := red p (D.good m).2 e
  exact (red Δ pos).le (mul_pos pos o) (k p m e _ _ _ _ _ _ (D.inPeriod_stripProfile ok p) n l pos d)

theorem ae_unit : ∀ᵐ ω ∂allPlaces Zn.D, ∀ (p q : Nat.Primes) (B : Strip G) Δ w, q.val ∈ A → p ≠ q → (Zn.pri ω).p = q → B.Ok → 0 < Δ →
    B.h * logPrime q ≤ w → w ≤ 1 → redTo Zn.D ω Δ (fil c p w) ⊔ redTo Zn.D ω Δ (D.table.ker B) = ⊤ := by
  have := D.tied.arith
  filter_upwards [D.ae_good fun q _ => ae_all_iff.2 fun p => Filter.eventually_imp_distrib_left.2 fun ne : p ≠ q =>
    AbelianMotives.Cloth.ae_unit (c := c) ne, D.tied.ae_isRed] with ω k red p q B Δ w m ne e ok pos l l'
  obtain ⟨o, red⟩ := red q (D.good m).2 e
  obtain ⟨top, clean⟩ := k q m e p ne _ _ _ _ (D.inPeriod_stripProfile ok q) ⟨l, l'⟩
  have g := (red Δ pos).grade
  have i := (red Δ pos).inf (mul_pos pos o) clean
  have a := GaussianFoundations.rk_sup_add_inf (redTo Zn.D ω Δ (c.kernel 1 (D.stripProfile B))) (redTo Zn.D ω Δ (fil c p w))
  have b := GaussianFoundations.rk_sup_add_inf (c.kernel 1 (D.stripProfile B)) (fil c p w)
  rw [← i, g.rk_eq, g.rk_eq, g.rk_eq] at a
  rw [top] at b
  rw [sup_comm]
  refine GaussianFoundations.eq_of_le_of_rk_le le_top ?_
  rw [g.rk_top]
  change _ ≤ GaussianFoundations.rk (redTo Zn.D ω Δ (c.kernel 1 (D.stripProfile B)) ⊔ _)
  linarith

end Deck

theorem inPeriod_sup {Z : Flow} {p ξ h} {B C : Z → ℝ} (b : InPeriod p ξ h B) (k : InPeriod p ξ h C) : InPeriod p ξ h (B ⊔ C) :=
  ⟨b.profile.sup k.profile, fun z => sup_le (b.le z) (k.le z), fun {z} n => by
    by_cases e : B z = 0
    · exact k.mem fun e' => n (by simp [e, e'])
    · exact b.mem e⟩

theorem inPeriod_zero {Z : Flow} {p ξ h} (n : 0 ≤ h) : InPeriod p ξ h (0 : Z → ℝ) := ⟨.zero, fun _ => n, fun e => (e rfl).elim⟩

theorem Deck.ae_onto (D : Deck Zn c γ r A) : ∀ᵐ ω ∂allPlaces Zn.D, ∀ (p : Nat.Primes) (ι : Type) (s : Finset ι) (B : ι → Strip G) Δ w,
    p.val ∈ A → (Zn.pri ω).p = p → 0 < Δ → Motives.Strip.Family s B → Motives.Strip.InPeriod s B p w → 0 ≤ w → w ≤ 1 →
    GaussianFoundations.exc (redTo Zn.D ω Δ (fil c p w)) (s.inf fun i => redTo Zn.D ω Δ (kf c p (D.stripProfile (B i)) w)) = ∑ i ∈ s, (B i).mass := by
  have := D.tied.arith
  filter_upwards [D.ae_good fun q m => AbelianMotives.Cloth.ae_clean (D.isFrob m) (D.tied.drawn (D.good m).2), D.tied.ae_isRed]
    with ω k red p ι s B Δ w m e pos fam ⟨x, per⟩ n l
  obtain ⟨o, red⟩ := red p (D.good m).2 e
  have lp : 0 < log p.val := AbelianMotives.logPrime_pos p
  have hw : w / log p.val * log p.val = w := div_mul_cancel₀ _ lp.ne'
  have one {Z : Flow} (f : Onto Z D.Z') {i} (mi : i ∈ s) : InPeriod p x (w / log p.val) (lift f (B i).h (D.cell (B i))) :=
    have : InPeriod p x (B i).h (lift f (B i).h (D.cell (B i))) := AbelianMotives.Cloth.inPeriod_lift (D.isOpen_cell (B i)).measurableSet
      (fun z z' => ⟨(per i mi).1.trans (D.pos_cell z').1, (D.pos_cell z').2.trans (per i mi).2.1⟩) (fam.ok i mi).nonneg
    ⟨this.profile, fun z => (this.le z).trans ((le_div_iff₀ lp).2 (per i mi).2.2), this.mem⟩
  have key (t : Finset ι) (sub : t ⊆ s) : ∃ S : D.Z' → ℝ, InPeriod p x (w / log p.val) S ∧ InPeriod p x (w / log p.val) (S ∘ D.pr) ∧
      (∀ z, S z ≠ 0 → ∃ i ∈ t, z ∈ D.cell (B i)) ∧ GaussianFoundations.Rules.mass (S ∘ D.pr) = ∑ i ∈ t, (B i).mass ∧
      (redTo Zn.D ω Δ (fil c p w) ⊓ t.inf fun i => redTo Zn.D ω Δ (kf c p (D.stripProfile (B i)) w)) = redTo Zn.D ω Δ (kf c p (S ∘ D.pr) w) := by
    induction t using Finset.cons_induction with
    | empty =>
      refine ⟨0, inPeriod_zero (by positivity), inPeriod_zero (by positivity), fun z e => (e rfl).elim, GaussianFoundations.Rules.mass_zero, ?_⟩
      have : kf c p 0 w = fil c p w := GaussianFoundations.eq_of_le_of_rk_le inf_le_right (by
        rw [AbelianMotives.Cloth.rk_kf .zero ⟨n, l⟩, AbelianMotives.Cloth.rk_fil ⟨n, l⟩]; simp)
      rw [Finset.inf_empty, inf_top_eq, ← this]; rfl
    | cons i t ni ih =>
      obtain ⟨mi, sub⟩ := Finset.cons_subset.1 sub
      obtain ⟨S, a, b, supp, ms, eq⟩ := ih sub
      let f : D.Z' → ℝ := GaussianFoundations.Motives.constIndicatorProfile (B i).h (D.cell (B i))
      have a' : InPeriod p x (w / log p.val) f := one ⟨.id _, Function.surjective_id, fun _ => rfl⟩ mi
      have b' : InPeriod p x (w / log p.val) (f ∘ D.pr) := one D.pr mi
      have sf {z} (h : f z ≠ 0) : z ∈ D.cell (B i) := mem_of_indicator_ne_zero h
      refine ⟨S ⊔ f, inPeriod_sup a a', inPeriod_sup b b', fun z h => ?_, ?_, ?_⟩
      · by_cases e : S z = 0
        · exact ⟨i, Finset.mem_cons_self .., sf fun e' => h (by simp [e, e'])⟩
        · exact (supp z e).imp fun j h => ⟨Finset.mem_cons_of_mem h.1, h.2⟩
      · have z : (S ∘ D.pr) ⊓ (f ∘ D.pr) = 0 := funext fun z => by
          by_cases e : S (D.pr z) = 0
          · simpa [e] using a'.profile.1 _
          by_cases e' : f (D.pr z) = 0
          · simpa [e'] using a.profile.1 _
          obtain ⟨j, mj, ⟨u, u'⟩, cj⟩ := supp _ e
          obtain ⟨⟨v, v'⟩, ci⟩ := sf e'
          obtain h | h := fam.disj i mi j (sub mj) (by rintro rfl; exact ni mj) (inv_injective (ci.symm.trans cj)) <;> linarith
        have := GaussianFoundations.Rules.mass_sup_add_inf b.profile b'.profile
        rw [z, GaussianFoundations.Rules.mass_zero, add_zero, ms] at this
        rw [Finset.sum_cons, add_comm, ← D.mass_stripProfile (fam.ok i mi)]
        exact this
      · rw [Finset.inf_cons, inf_left_comm, eq, inf_comm]
        refine ((red Δ pos).inf (mul_pos pos o) (k p m e x _ w S f a a' ⟨hw.le, l⟩)).symm.trans ?_
        rw [← AbelianMotives.Cloth.kf_sup b.profile b'.profile]; rfl
  obtain ⟨S, -, b, -, ms, eq⟩ := key s (Finset.Subset.refl s)
  have g := (red Δ pos).grade
  have r1 : GaussianFoundations.rk (kf c p (S ∘ D.pr) w) = _ := AbelianMotives.Cloth.rk_kf b.profile ⟨n, l⟩
  have r2 : GaussianFoundations.rk (fil c p w) = _ := AbelianMotives.Cloth.rk_fil ⟨n, l⟩
  rw [min_eq_right (b.mass_le.trans hw.le), ms] at r1
  have := (congrArg GaussianFoundations.rk eq).trans (g.rk_eq _)
  have := g.rk_eq (fil c p w)
  rw [GaussianFoundations.excess_eq_rank_sub_rank_inf₂]
  linarith

end ShtukaTheory.ModelOverPrimes

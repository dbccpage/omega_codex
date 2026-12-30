import Gln.GaussianModel.RankTwo.Points.Cuts.OnePlace
import Gln.GaussianModel.RankTwo.Points.Rows.Discs
import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.Product

namespace RankTwoForms.Points.Knives
open GaussianFoundations Maass Lattices Planes Lin.Sub Rows
open Finset hiding pi
open GaussianFoundations.Motives (Qbar)
open Maass.Reduction.ValuationRanks.Valuations (ord)
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} (Y : Rules W) {k : ℕ}

theorem on_block (g : Fin k → Equiv.Perm Site) (m P) : On (⋃ a, g a '' Y.sites) (Line.product Y g m P) :=
  sup_induction (On _).bot (fun _ a _ b => (On _).sup a b) fun a _ => On.mono (On.image (Y.on _) (g a)) (Set.subset_iUnion (g · '' Y.sites) a)

theorem corank_block {g : Fin k → Equiv.Perm Site} (d : Pairwise fun a b => Disjoint (g a '' Y.sites) (g b '' Y.sites)) (m P) :
    1 - rk (Line.product Y g m P) = (2 ^ k)⁻¹ := by
  suffices ∀ s : Finset (Fin k), 1 - rk (s.sup fun a => perm (g a) (Y.member P (m a))) = (2 ^ #s)⁻¹ by simpa [Line.product] using this univ
  intro s; induction s using Finset.induction with
  | empty => simp
  | insert a s n ih =>
    have o : On (g a '' Y.sites)ᶜ (s.sup fun a => perm (g a) (Y.member P (m a))) := sup_induction (On _).bot (fun _ a _ b => (On _).sup a b)
      fun b h => On.mono (On.image (Y.on _) (g b)) (d (ne_of_mem_of_not_mem h n)).subset_compl_right
    have := rk_sup_pow (On.indep (On.image (Y.on ((m a).problem P)) (g a)) o disjoint_compl_right)
    rw [pow_unit] at this
    rw [sup_insert, card_insert_of_notMem n, pow_succ, mul_inv, ← ih, Rules.member, this]; simp [Y.rk_val]; ring

variable [Sheaves L] [Places L] {Q : Width τ} [Q.Linear] {Φ : Frame W Q} {A : Qbar → L.Sub Unit} {ε : ℝ}

omit [Sheaves L] [Places L] in
theorem rankOn_eq (a : ∀ z, On Φ.sitesᶜ (A z)) (e : 0 ≤ ε) (S : Finset Qbar) :
    Line.rankOn Φ.toActs Unit 1 ⊤ A S id (fun _ => ε) = exc ⊤ (univ.inf fun j : S => Φ.kernel Unit 1 j ε ⊔ A j) := by
  have top : Φ.polys Unit 1 = ⊤ := eq_of_le_of_rk_le le_top (by rw [Φ.rk_polys zero_le_one (by simp)]; simp)
  have this (z : Qbar) := Φ.polys_inf_preimage (κ := Unit) (Powers.adm z) e zero_le_one (Φ.stable (a z))
  simp only [top, top_inf_eq, pow_unit] at this
  simp only [Line.rankOn, Line.conditions, Line.condition, top, top_inf_eq, pow_unit, this, id, univ_eq_attach]
  rw [inf_attach S fun j => Φ.kernel Unit 1 j ε ⊔ A j]

variable {Y}

theorem Fills.card_le {p v m B} {D γ θ r d : ℝ} {n b u : ℕ} {X : ℕ → L.Sub Unit} {g : ℕ → Fin k → Equiv.Perm Site} [HasLim A]
    (h : Fills Y p v m k D γ θ B) (lies : 0 < ord (power W p 1) v) (t0 : 0 < θ) (D0 : 0 < D) (g0 : 0 < γ) (g1 : γ < 1) (r0 : 0 ≤ r) (d0 : 0 ≤ d) (u0 : 0 < u)
    (thin : γ * D ≤ u) (copies : ∀ l, Pairwise fun a b => Disjoint (g l a '' Y.sites) (g l b '' Y.sites))
    (x : ∀ l < n, On (⋃ a, g l a '' Y.sites)ᶜ (X l)) (a : ∀ l < n, ∀ z, On (⋃ a, g l a '' Y.sites)ᶜ (A z))
    (good : ∀ {Q : Width τ} [Q.Linear] (Φ : Frame W Q), 0 < Q.scale → Q.scale ≤ γ * (p.1 * D) → (∀ z, On Φ.sitesᶜ (A z)) →
      ∀ M : ℕ, M * Q.scale ≤ p.1 * D → GoodLine Φ A (p.1 * u : ℝ)⁻¹ (d * (p.1 / Q.scale)) (b * p.1) (p.1 * (M * u)))
    {U : Finset Qbar} (spread : Spread W p ((↑) : U → Qbar)) (rank : ∀ z ∈ U, 1 - rk (A z) ≤ r)
    (large : ∀ z ∈ U, γ * r + d / D + n * (γ * r / 2 ^ k) + ∑ l ∈ range n, (testAt (power W p 1) v).exc θ (X (l + 1)) (X l) < (1 - γ) *
      ∑ l ∈ range n, ((testAt (power W p 1) v).exc θ (X l) (A z ⊔ Line.product Y (g l) (fun _ => m) (Line.direction B (p.leg, 1) z)) -
        (testAt (power W p 1) v).exc θ (X (l + 1)) (A z ⊔ Line.product Y (g l) (fun _ => m) (Line.direction B (p.leg, 1) z)))) :
    #U ≤ (b + ⌈4 / γ⌉₊ * u) * p := by
  classical
  obtain ⟨S₁, c₁, o₁⟩ := HasLim.exists_on A
  obtain ⟨S₂, c₂, o₂⟩ := HasLim.exists_on X
  obtain ⟨Q, _, Φ, off, ⟨low, high⟩, fill⟩ := h (S₁ ∪ S₂ ∪ ⋃ l, ⋃ a, g l a '' Y.sites) <|
    (c₁.union c₂).union (Set.countable_iUnion fun _ => Set.countable_iUnion fun _ => Y.countable.image _)
  have p0 := p.2.pos
  have q0 : 0 < Q.scale := low.trans_lt' (by positivity)
  have a' (z) : On Φ.sitesᶜ (A z) := On.mono (On.inl (On.inl (o₁ z))) off.subset_compl_left
  obtain ⟨M, le, lt⟩ : ∃ M : ℕ, M * Q.scale ≤ p.1 * D ∧ p.1 * D < (M + 1) * Q.scale :=
    ⟨⌊p.1 * D / Q.scale⌋₊, (le_div_iff₀ q0).1 (Nat.floor_le (by positivity)), (div_lt_iff₀ q0).1 (Nat.lt_floor_add_one _)⟩
  have pD : 0 < p.1 * D := by positivity
  have M0 : 0 < M := Nat.pos_of_ne_zero fun e => by rw [e] at lt; push_cast at lt; nlinarith
  have M1 : M ≤ ⌈4 / γ⌉₊ := Nat.cast_le.1 <| le_trans ((le_div_iff₀ g0).2 <| le_of_mul_le_mul_right (by
    linarith [mul_le_mul_of_nonneg_left low M.cast_nonneg]) pD) (Nat.le_ceil _)
  obtain ⟨T, few, bezout⟩ := good Φ q0 high a' M le
  by_contra! many
  obtain ⟨S, i, card⟩ := exists_subset_card_eq (s := U \ T) (n := p.1 * (M * u)) (by grw [← M1] at many; linarith [card_le_card_sdiff_add_card (s := U) (t := T)])
  obtain ⟨S', i', card'⟩ := exists_subset_card_eq (s := S) (n := p.1 * u) (card ▸ Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ M0))
  have mem (j : S) : j.1 ∈ U := (mem_sdiff.1 (i j.2)).1
  replace bezout := bezout Unit S S' card.le i' (sdiff_disjoint.mono_left (i'.trans i))
  obtain ⟨ε, e⟩ : ∃ ε, (p.1 * u : ℝ)⁻¹ = ε := ⟨_, rfl⟩
  have e0 : 0 < ε := e ▸ by positivity
  have one : #S' * ε = 1 := by rw [card', ← e]; push_cast; field_simp
  have mass : #S * ε = M := by rw [card, ← e]; push_cast; field_simp
  grw [e, one, rankOn_eq a' e0.le, sum_le_card_nsmul S' _ r fun z m => rank z (mem ⟨z, i' m⟩), nsmul_eq_mul, ← mul_assoc, mul_comm ε, one] at bezout
  have jet (j : S) : 1 - rk (Φ.kernel Unit 1 j ε) = ε := by
    rw [Φ.rk_kernel (.adm _) e0.le (e ▸ inv_le_one_of_one_le₀ (mod_cast Nat.mul_pos p0 u0)) (by simp)]; ring
  have main := place_chain power_one_nonneg lies t0 (α := S) (fun l => On.mono (On.inl (On.inr (o₂ l))) off.subset_compl_left) x
    (fun l k j => Set.compl_union .. ▸ On.inter (a' j) (a l k j)) (fun l j => on_block Y (g l) (fun _ => m) (Line.direction B (p.leg, 1) j))
    (fun _ => Φ.on_kernel) (fun l => off.mono_right fun _ h => .inr (Set.mem_iUnion.2 ⟨l, h⟩)) (fun j => rank j (mem j)) jet
  have : Nonempty S := (card_pos.1 (card ▸ by positivity)).to_subtype
  replace large := sum_lt_sum_of_nonempty univ_nonempty fun (j : S) _ => large j (mem j)
  replace fill := sum_le_sum (s := range n) fun l _ => fill (g l) (copies l) (fun a _ h => .inr (Set.mem_iUnion₂.2 ⟨l, a, h⟩)) S (↑)
    ⟨fun j => spread.integral ⟨j, mem j⟩, fun j k n => @spread.distinct ⟨j, mem j⟩ ⟨k, mem k⟩ (by simpa using n), fun j => spread.irrational ⟨j, mem j⟩⟩
    ε e0 (by rw [← e, inv_mul_le_one₀ (by positivity)]; grw [high, ← thin]; linarith) (by rwa [Fintype.card_coe, mass])
  have nonneg : 0 ≤ ∑ l ∈ range n, (testAt (power W p 1) v).exc θ (X (l + 1)) (X l) := sum_nonneg fun _ _ => by simp [excess_testAt power_one_nonneg lies t0]
  rw [sum_const, ← mul_sum] at large
  generalize ∑ j : S, ∑ l ∈ range n, (_ - _ : ℝ) = total at main large
  simp only [corank_block Y (copies _), sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_const, card_range, card_univ, Fintype.card_coe, nsmul_eq_mul, mass]
    at main large fill
  generalize ∑ l ∈ range n, (testAt (power W p 1) v).exc θ (X (l + 1)) (X l) = loose at *
  generalize ∑ l ∈ range n, jointRank (testAt (power W p 1) v) θ (_ : S → _) = J at main fill
  obtain ⟨c, hc⟩ : ∃ c, γ * r + d / D + n * (γ * r / 2 ^ k) + loose = c := ⟨_, rfl⟩
  have c0 : 0 ≤ c := hc ▸ by positivity
  have upper : Q.scale * (ε * total) ≤ p.1 * D * c := by
    rw [← div_le_iff₀' (by positivity)] at fill
    have : Q.scale * loose ≤ p.1 * D * loose := by gcongr; nlinarith
    grw [main, bezout, ← fill, ← hc]
    have := add_le_add this (mul_le_mul_of_nonneg_right high r0)
    rw [← sub_nonneg] at this ⊢; refine this.trans_eq ?_; rw [← mass]; field_simp; ring
  have lower := mul_lt_mul_of_pos_left large (mul_pos q0 e0)
  rw [hc] at lower; rw [← mass] at lt
  linarith [mul_le_mul_of_nonneg_left upper (sub_pos.2 g1).le, mul_le_mul_of_nonneg_right lt.le c0, mul_le_mul_of_nonneg_right high c0]

end RankTwoForms.Points.Knives

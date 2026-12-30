import Gln.Reciprocity.FontaineMazur.Local.HodgeTate.FrobeniusDivisibility
import Gln.Reciprocity.FontaineMazur.Local.HodgeTate.Hecke
import Gln.Reciprocity.FontaineMazur.Local.HodgeTate.ExteriorPowerTraces

noncomputable section

open Filter Topology FontaineMazurTheory.Character

namespace FontaineMazurTheory.Local.Hodge

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω] {ℓ m w w' : ℕ} [Fact ℓ.Prime] {H T : Subgroup Gal(Ω/ℚ)}
  {τ c : Gal(Ω/ℚ) → PadicAlgCl ℓ} {χ : Gal(Ω/ℚ) →* PadicAlgCl ℓ} {E : Subfield (PadicAlgCl ℓ)} {ι : Type}

structure IsAngles (Θ : (Gal(Ω/ℚ) → PadicAlgCl ℓ) → Multiset ℤ) : Prop where
  card : ∀ {H w τ}, Arith H w τ → τ 1 = (Θ τ).card
  exponents : ∀ {H w τ}, Arith H w τ → ∀ k ∈ Θ τ, ∃ a b : ℕ, a + b = w ∧ k = a - b
  add : ∀ {H w τ τ'}, Arith H w τ → Arith H w τ' → Θ (τ + τ') = Θ τ + Θ τ'
  mul : ∀ {H w w' τ c θ}, Arith H w τ → Arith H w' c → Θ c = {θ} → Θ (τ * c) = (Θ τ).map (· + θ)
  res : ∀ {H T w τ}, Arith H w τ → T ≤ H → IsOpen (T : Set Gal(Ω/ℚ)) → Θ (res T τ) = Θ τ
  tate : ∀ {χ : Gal(Ω/ℚ) →* PadicAlgCl ℓ}, IsTate χ → Θ χ = {0}
  exterior : ∀ {w τ} k, Arith ⊤ w τ → Θ (exterior k τ) = ((Θ τ).powersetCard k).map Multiset.sum

def Detects (E : Subfield (PadicAlgCl ℓ)) (T : Subgroup Gal(Ω/ℚ)) (Θ : ι → (Gal(Ω/ℚ) → PadicAlgCl ℓ) → Multiset ℤ) : Prop :=
  ∀ ⦃w τ⦄, Arith T w τ → IsIrreducibleTrace T τ → HasTracesIn E τ → (∀ j, ∀ k ∈ Θ j τ, |k| + 2 ≤ w) → Divides 1 T τ

namespace IsAngles

variable {Θ : (Gal(Ω/ℚ) → PadicAlgCl ℓ) → Multiset ℤ} (h : IsAngles Θ)
include h

theorem twist (hχ : IsTate χ) (a : Arith H w (τ * (⇑χ)⁻¹)) (t : IsTrace H τ) : Θ (τ * (⇑χ)⁻¹) = Θ τ := by
  have b : Arith ⊤ 2 χ := ⟨_, hχ.isArithmetic⟩
  have e : τ * (⇑χ)⁻¹ * Character.res H χ = τ := funext fun g => by
    by_cases m : g ∈ H
    · simp [Character.res, m, ((Group.isUnit g).map χ).ne_zero]
    · simp [t.zero g m]
  simpa [e] using (h.mul a (b.res le_top a.isOpen) ((h.res b le_top a.isOpen).trans (h.tate hχ))).symm

theorem abs_le (a : Arith H w τ) (d : Divides m H τ) {k} (mem : k ∈ Θ τ) : |k| + 2 * m ≤ w := by
  obtain ⟨χ, hχ⟩ := exists_isTate Ω ℓ
  induction m generalizing w τ with
  | zero => obtain ⟨x, y, rfl, rfl⟩ := h.exponents a k mem; grind
  | succ m ih =>
    obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le' (a.two_le d.one (h.card a ▸ Nat.cast_ne_zero.2 (Multiset.card_pos_iff_exists_mem.2 ⟨k, mem⟩).ne'))
    have b := a.twist d.one hχ
    have := ih b ((divides_twist hχ a.isTrace).2 d) (h.twist hχ b a.isTrace ▸ mem)
    push_cast; linarith

theorem pow (a : Arith H w c) {θ} (e : Θ c = {θ}) (n : ℕ) : Arith H ((n + 1) * w) (c ^ (n + 1)) ∧ Θ (c ^ (n + 1)) = {(n + 1) * θ} := by
  induction n with
  | zero => simpa using ⟨a, e⟩
  | succ n ih => rw [pow_succ, add_one_mul]; exact ⟨ih.1.mul a, by simp [h.mul ih.1 a e, ih.2, add_mul]⟩

end IsAngles

namespace Detects

variable {Θ : ι → (Gal(Ω/ℚ) → PadicAlgCl ℓ) → Multiset ℤ} (d : Detects E T Θ) (h : ∀ j, IsAngles (Θ j))
include d h

theorem divides (a : Arith T w τ) (irr : IsIrreducibleTrace T τ) (values : HasTracesIn E τ)
    (le : ∀ j, ∀ k ∈ Θ j τ, |k| + 2 * m ≤ w) : Divides m T τ := by
  obtain ⟨χ, hχ⟩ := exists_isTate Ω ℓ
  induction m generalizing w τ with
  | zero => exact a.divides_zero
  | succ m ih =>
    have one := d a irr values fun j k mem => by have := le j k mem; omega
    obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le' (a.two_le one irr.one_ne_zero)
    have b := a.twist one hχ
    refine (divides_twist hχ a.isTrace).1 (ih b ((isCharacterOn_hom χ).inv.isIrreducible irr) (values.mul (.inv (.of_isTate hχ))) fun j k mem => ?_)
    have := le j k ((h j).twist hχ b a.isTrace ▸ mem)
    omega

theorem divides_of_split (a : Arith T w τ) (split : τ ∈ splitOver w T E) (le : ∀ j, ∀ k ∈ Θ j τ, |k| + 2 * m ≤ w) : Divides m T τ := by
  have zero : Arith T w (0 : Gal(Ω/ℚ) → PadicAlgCl ℓ) := a.of_isSummand ⟨isTrace_zero, by simpa using a.isTrace⟩
  refine (AddSubmonoid.closure_induction (motive := fun τ _ => Arith T w τ ∧ ((∀ j, ∀ k ∈ Θ j τ, |k| + 2 * m ≤ w) → Divides m T τ))
    (fun t k => ⟨k.1, d.divides h k.1 k.2.1 k.2.2⟩) ⟨zero, fun _ => .zero⟩ (fun s t _ _ x y => ⟨x.1.add y.1, fun le => ?_⟩) split).2 le
  simp only [(h _).add x.1 y.1, Multiset.mem_add] at le
  exact .add x.1.isTrace y.1.isTrace (x.2 fun j k e => le j k (.inl e)) (y.2 fun j k e => le j k (.inr e))

end Detects

theorem mul_mem_splitOver (split : τ ∈ splitOver w T E) (a : Arith T w' c) (one : c 1 = 1) (values : HasTracesIn E c) :
    τ * c ∈ splitOver (w + w') T E :=
  (AddSubmonoid.closure_le (S := (splitOver (w + w') T E).comap (.mulRight c : _ →+ _))).2
    (fun _ k => AddSubmonoid.subset_closure ⟨k.1.mul a, (of_rank_one a.isTrace one).1.isIrreducible k.2.1, k.2.2.mul values⟩) split

theorem Hecke.divides_of_le {σ} (X : Hecke Ω E σ) {Θ : X.ι → _} [n : T.Normal] (isOpen : IsOpen (T : Set Gal(Ω/ℚ))) (sub : T ≤ X.H)
    (d : Detects E T Θ) (h : ∀ j, IsAngles (Θ j)) (a : Arith ⊤ w τ) (split : res T τ ∈ splitOver w T E)
    (le : ∀ k ∈ Θ X.base τ, 2 * m ≤ w + k) : Divides m ⊤ τ := by
  have b := a.res le_top isOpen
  have := b.finiteIndex
  have ar t : Arith X.H X.w (X.χ t) := ⟨_, X.arithmetic t⟩
  have one t : res T (X.χ t) 1 = 1 := (Set.indicator_of_mem T.one_mem _).trans (X.one t)
  choose θ eq using fun t j => Multiset.card_eq_one.1 (Nat.cast_eq_one.1 (((h j).card (ar t)).symm.trans (X.one t)))
  have eq' t j := ((h j).res (ar t) sub isOpen).trans (eq t j)
  have signs (k x y : ℤ) : |k| + x ≤ y ↔ ∀ ε : ℤˣ, ε * k + x ≤ y :=
    ⟨fun l ε => by rcases Int.units_eq_one_or ε with rfl | rfl <;> simp <;> grind, fun l => by
      have := l 1; have := l (-1); simp only [Units.val_neg, Units.val_one] at *; grind⟩
  have top t : ∃ x : X.ι × ℤˣ, x.2 * θ t x.1 = X.w := by
    by_contra! ne
    have r := (ar t).res sub isOpen
    refine X.not_divides t (.of_res (ar t).isTrace (d r (of_rank_one r.isTrace (one t)).2 (X.values t).res fun j k mem => ?_))
    obtain rfl : k = θ t j := by simpa [eq'] using mem
    obtain ⟨x, y, e, e'⟩ := (h j).exponents r _ mem
    have p := ne (j, 1)
    have q := ne (j, -1)
    simp only [Units.val_neg, Units.val_one] at p q
    rcases abs_choice (θ t j) with c | c <;> omega
  choose f hf using top
  have low {t t'} (ne : t ≠ t') : (f t').2 * θ t (f t').1 + 2 ≤ X.w := by
    have := (signs ..).1 ((h (f t').1).abs_le ((ar t).mul (ar t')) (X.divides ne) (k := θ t (f t').1 + θ t' (f t').1)
      (by simp [(h _).mul (ar t) (ar t') (eq ..), eq])) (f t').2
    push_cast at this; linarith [hf t']
  have inj : Function.Injective f := fun t t' e => by_contra fun ne => by have := low ne; rw [← e, hf] at this; omega
  have onto := (inj.bijective_of_nat_card_le (by simpa [mul_comm] using X.card_le)).2
  have power t j := (h j).pow ((ar t).res sub isOpen) (eq' t j) m
  have prod t j : Θ j (res T τ * res T (X.χ t) ^ (m + 1)) = (Θ j τ).map (· + (m + 1) * θ t j) := by
    rw [(h j).mul b (power t j).1 (power t j).2, (h j).res a le_top isOpen]
  obtain ⟨t, base⟩ := onto (X.base, -1)
  have first : Divides m T (res T τ * res T (X.χ t) ^ (m + 1)) := by
    refine d.divides_of_split h (b.mul (power t X.base).1)
      (mul_mem_splitOver split (power t X.base).1 (by simp [one]) ((X.values t).res.pow _)) fun j => ?_
    rw [prod, Multiset.forall_mem_map_iff]
    refine fun k mem => (signs ..).2 fun ε => ?_
    obtain ⟨t', e⟩ := onto (j, ε)
    rcases eq_or_ne t t' with rfl | ne
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (base.symm.trans e)
      have := hf t
      rw [base] at this
      push_cast at this ⊢
      rw [← this]; linarith [le k mem]
    · have p := mul_le_mul_of_nonneg_left (e ▸ low ne) (show (0 : ℤ) ≤ m + 1 by positivity)
      have q := (signs ..).1 ((h j).abs_le a a.divides_zero mem) ε
      push_cast at p q ⊢; linarith
  refine .of_res a.isTrace (d.divides_of_split h b split fun j k mem => (signs ..).2 fun ε => ?_)
  obtain ⟨t', e⟩ := onto (j, ε)
  obtain ⟨γ, conj⟩ := X.conjugate t t'
  have each : Divides m T (res T τ * res T (X.χ t') ^ (m + 1)) := first.conjugate γ fun g => by
    classical
    have iff : γ⁻¹ * g * γ ∈ T ↔ g ∈ T := by rw [n.mem_comm_iff, mul_inv_cancel_left]
    simp only [Pi.mul_apply, Pi.pow_apply, res, Set.indicator_apply, SetLike.mem_coe, iff, conj, a.isTrace.conj γ trivial]
  have p := (signs ..).1 ((h j).abs_le (b.mul (power t' j).1) each (k := k + (m + 1) * θ t' j)
    (by rw [prod, ← (h j).res a le_top isOpen]; exact Multiset.mem_map_of_mem _ mem)) ε
  have q := e ▸ hf t'
  push_cast at p q
  rw [← q] at p; linarith

theorem isPolygon_of_angles {σ₀ : PadicAlgCl ℓ →+* ℂ} {e : Multiset ℕ} (a : Arith ⊤ w τ) (extra : Arith H w' c)
    (systems : ∀ (E : Subfield (PadicAlgCl ℓ)) (ι : Type) [Fintype ι] (σ : ι → _), HasTracesIn E c → Covers E σ →
      ∃ Θ : ι → _, (∀ j, IsAngles (Θ j)) ∧ (∀ j, σ j = σ₀ → Θ j τ = e.map fun a : ℕ => (2 * a - w : ℤ)) ∧
        ∃ U ∈ 𝓝 (1 : Gal(Ω/ℚ)), ∀ T : OpenNormalSubgroup Gal(Ω/ℚ), ↑T ⊆ U → Detects E T.toSubgroup Θ) : IsPolygon τ e := by
  suffices ∀ k, τ 1 = e.card ∧ ∀ m, Divides m ⊤ (exterior k τ) ↔ ∀ s ∈ e.powersetCard k, m ≤ s.sum from ⟨(this 0).1, fun k => (this k).2⟩
  intro k
  have b : Arith ⊤ (k * w) (exterior k τ) := a.imp fun _ h => isArithmetic_exterior h k
  obtain ⟨s, fin, ar, U, hU, split⟩ := b.exists_splitOver
  obtain ⟨E, all, -, ⟨X⟩⟩ := exists_hecke (fin.insert c) (Set.forall_mem_insert.2 ⟨⟨_, _, _, extra.choose_spec⟩, ar⟩) σ₀
  obtain ⟨root, values⟩ := Set.forall_mem_insert.1 all
  obtain ⟨Θ, h, eq, U', hU', detects⟩ := systems E X.ι X.σ root X.covers
  replace eq := eq _ X.σ_base
  obtain ⟨t⟩ : Nonempty X.κ := Fintype.card_pos_iff.1 (by have := X.card_le; have := Fintype.card_pos_iff.2 ⟨X.base⟩; omega)
  obtain ⟨O, le, isOpen, one⟩ := mem_nhds_iff.1 (inter_mem (inter_mem hU hU') ((X.arithmetic t).isOpen.mem_nhds X.H.one_mem))
  obtain ⟨T, sub⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen one
  have angles : Θ X.base (exterior k τ) = (e.powersetCard k).map fun s => 2 * (s.sum : ℕ) - ((k * w : ℕ) : ℤ) := by
    rw [(h _).exterior k a, eq, Multiset.powersetCard_map, Multiset.map_map]
    refine Multiset.map_congr rfl fun s mem => ?_
    simp [Multiset.sum_map_sub, Multiset.sum_map_mul_left, (Multiset.mem_powersetCard.1 mem).2]
  refine ⟨by rw [(h X.base).card a, eq, Multiset.card_map], fun m => ⟨fun d s mem => ?_, fun l => ?_⟩⟩
  · have := (h X.base).abs_le b d (angles ▸ Multiset.mem_map_of_mem _ mem)
    have := neg_abs_le (2 * (s.sum : ℕ) - ((k * w : ℕ) : ℤ))
    omega
  refine X.divides_of_le (T := T.toSubgroup) T.isOpen (fun _ g => (le (sub g)).2) (detects T fun _ g => (le (sub g)).1.2) h b
    (split E values _ T.isOpen fun _ g => (le (sub g)).1.1) ?_
  rw [angles, Multiset.forall_mem_map_iff]
  intro s mem
  have := l s mem
  omega

end FontaineMazurTheory.Local.Hodge

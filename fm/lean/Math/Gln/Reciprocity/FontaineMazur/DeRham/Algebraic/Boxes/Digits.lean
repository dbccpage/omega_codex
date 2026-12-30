import Gln.Reciprocity.FontaineMazur.DeRham.Algebraic.Boxes.NegligibleNumbers

noncomputable section

open Function Set Real FontaineMazurTheory.Traces FontaineMazurTheory.Fine FontaineMazurTheory.Fine.Scale
open scoped Pointwise

namespace FontaineMazurTheory.DeRham.Algebraic

theorem exists_digits {ℓ n k : ℕ} [Fact ℓ.Prime] (le : k ≤ n) {Ψ : Set (ZMod (ℓ ^ n))} (zero : 0 ∈ Ψ)
    (inj : ∀ x ∈ Ψ, ∀ y ∈ Ψ, (ℓ : ZMod (ℓ ^ n)) ^ k ∣ x - y → x = y) :
    ∃ (D : Digits ℓ n) (F : Finset (ZMod (ℓ ^ n))), D.k = k ∧ log F.card ≤ k * log ℓ - log Ψ.ncard + log 2 ∧
      D.set ⊆ F + (Ψ - Ψ) := by
  classical
  obtain ⟨D, rfl, -⟩ := Digits.exists_subset (ℓ := ℓ) le (mem_univ _) fun u => ⟨u, trivial, by simp⟩
  have pos : (0 : ℝ) < Ψ.ncard := mod_cast (ncard_pos (toFinite _)).2 ⟨0, zero⟩
  have := NeZero.pos ℓ
  have card : Nat.card (Ψ × D.primePowerIdeal₂) ≤ Nat.card ↑(Ψ + (D.primePowerIdeal₂ : Set (ZMod (ℓ ^ n)))) :=
    Nat.card_le_card_of_injective (fun x => ⟨x.1 + x.2, add_mem_add x.1.2 x.2.2⟩) fun x y e => by
      have e : (x.1 + x.2 : ZMod (ℓ ^ n)) = y.1 + y.2 := congrArg Subtype.val e
      have := inj _ x.1.2 _ y.1.2 (D.mem_primePowerIdeal_iff_pow_dvd.1 (by convert sub_mem y.2.2 x.2.2 using 1; linear_combination e))
      ext
      exacts [this, by linear_combination e - this]
  obtain ⟨F, -, few, cover, -⟩ := ruzsa_covering_add (A := univ) (B := Ψ + (D.primePowerIdeal₂ : Set (ZMod (ℓ ^ n)))) (K := ℓ ^ D.k / Ψ.ncard)
    (toFinite _) (toFinite _) ⟨_, add_mem_add zero D.primePowerIdeal₂.zero_mem⟩ (by
      grw [← card, Finite.card_subtype_le, Nat.card_congr D.split, Nat.card_prod, Nat.card_prod, D.card_set,
        Nat.card_coe_set_eq]
      push_cast; field_simp; rfl)
  lift F to Finset (ZMod (ℓ ^ n)) using toFinite F
  obtain ⟨D', eq, sub⟩ := Digits.exists_subset (ℓ := ℓ) le (T := (insert 0 F : Finset (ZMod (ℓ ^ n))) + (Ψ - Ψ))
    ⟨0, by simp, _, sub_mem_sub zero zero, by simp⟩ fun u => by
      obtain ⟨f, hf, _, ⟨_, ⟨x, hx, t, ht, rfl⟩, _, ⟨y, hy, t', ht', rfl⟩, rfl⟩, rfl⟩ := cover (mem_univ u)
      exact ⟨f + (x - y), add_mem_add (Finset.mem_insert_of_mem hf) (sub_mem_sub hx hy),
        D.mem_primePowerIdeal_iff_pow_dvd.1 (by convert D.primePowerIdeal₂.sub_mem ht ht' using 1; ring)⟩
  refine ⟨D', _, eq, ?_, sub⟩
  obtain ⟨f, hf, -⟩ := cover (mem_univ 0)
  have one := Finset.card_pos.2 ⟨f, hf⟩
  rw [Nat.card_coe_set_eq, ncard_coe_finset] at few
  grw [log_natCast_mono (n := F.card * 2) ((Finset.card_insert_le ..).trans (by omega)), log_natCast_mul_le,
    log_le_log (by positivity) few, log_div (by positivity) pos.ne', log_pow]
  rfl

namespace Setting

variable {R : Rep} (s : Setting R)

structure AreDigits (D : ∀ i, Digits R.ℓ (s.n i)) (Ψ : ∀ i, Set (ZMod (R.ℓ ^ s.n i))) : Prop where
  approx : s.scale.IsApprox Ψ
  le_k : ∀ i, R.copyLevel ≤ (D i).k
  k_le : ∀ i, (D i).k + R.copyLevel ≤ s.n i
  within_low : s.scale.Within (fun i => (D i).low) Ψ
  inj : ∀ i, ∀ x ∈ Ψ i, ∀ y ∈ Ψ i, x - y ∈ (D i).primePowerIdeal₂ → x = y

variable {D : ∀ i, Digits R.ℓ (s.n i)} {Ψ K : ∀ i, Set (ZMod (R.ℓ ^ s.n i))} {Ω : ℕ → Type}
  {f : ∀ i, Ω i → ZMod (R.ℓ ^ s.n i)}

theorem exists_areDigits (h : ∀ i, IsSeed (s.n i / s.Λ i ^ s.C i) (Ψ i)) : ∃ D, s.AreDigits D Ψ := by
  have approx := isApprox_of_doubling s.small_slack fun i => (h i).toDoubling
  choose k half size inj using fun i => (h i).exists_level
  have le i : k i + R.copyLevel + R.copyLevel ≤ s.n i := by have := half i; have := s.le_n i; omega
  have inj' i x hx y hy (d : (R.ℓ : ZMod (R.ℓ ^ s.n i)) ^ (k i + R.copyLevel) ∣ x - y) :=
    inj i x hx y hy ((pow_dvd_pow _ le_self_add).trans d)
  choose D F eq few sub using fun i => exists_digits (le_self_add.trans (le i)) (h i).zero_mem (inj' i)
  refine ⟨D, approx, by simp [eq], by simpa [eq], ?_, by simpa only [Digits.mem_primePowerIdeal_iff_pow_dvd, eq]⟩
  obtain ⟨g, c, mem⟩ := within_of_mem_add (F := F) ((s.small_slack.add (small_const _ (R.copyLevel * log R.ℓ + log 2))).mono
    fun i => by grw [few]; push_cast; linarith [size i]) fun i x => sub i ((D i).low_mem x)
  exact c.within (approx.of_mem_sub mem)

namespace AreDigits

variable {s} (h : s.AreDigits D Ψ)
include h

theorem smallRange_of_within_of_mem_powerIdeal (w : s.scale.Within f Ψ) (mem : ∀ i x, f i x ∈ (D i).primePowerIdeal₂) : s.scale.HasSmallRange f :=
  small_range_of_injOn (fun i => (Ideal.Quotient.mk (D i).primePowerIdeal₂).toAddMonoidHom)
    (fun i x hx y hy e => h.inj i x hx y hy (Ideal.Quotient.eq.1 e)) w
    (fewValues_of_eq_zero fun i x => Ideal.Quotient.eq_zero_iff_mem.2 (mem i x))

theorem within_of_diff (mem : ∀ i x, f i x ∈ (D i).diff) : s.scale.Within f Ψ := by
  choose a ha b hb eq using mem
  exact (h.approx.sub (h.within_low.comp a) (h.within_low.comp b)).of_eq fun i x => by
    rw [(D i).low_of_mem (ha i x), (D i).low_of_mem (hb i x), ← eq]

theorem within_of_smul_diff {a : ∀ i, ZMod (R.ℓ ^ s.n i)} (mem : ∀ i x, f i x ∈ a i • (D i).diff) :
    s.scale.Within f fun i => a i • Ψ i := by
  choose b hb eq using mem
  exact (maps_image.within (isAlmostHom fun i => .mulLeft (a i)) (h.within_of_diff hb)).of_eq eq

theorem isAlmostHom_low : s.scale.IsAlmostHom fun i => (D i).low := by
  refine ⟨⟨h.smallRange_of_within_of_mem_powerIdeal (h.approx.sub (h.within_low.comp _) (h.approx.add (h.within_low.comp _) (h.within_low.comp _)))
    fun i x => ?_⟩⟩
  convert sub_mem (add_mem ((D i).top_mem x.1) ((D i).top_mem x.2)) ((D i).top_mem (x.1 + x.2)) using 1
  simp only [Digits.top]; ring

theorem exists_of_carries (mem : ∀ i x, f i x ∈ (D i).carries (K i)) :
    ∃ g, s.scale.Within g Ψ ∧ ∀ i x, f i x - g i x ∈ K i := by
  choose g hg c hc eq using fun i x => (mem i x).2
  choose a ha b hb eq' using hg
  exact ⟨g, (h.approx.add (h.within_of_diff ha) (h.within_of_diff hb)).of_eq eq', fun i x => by simpa [← eq] using hc i x⟩

theorem small_carry (w : s.scale.Within (fun i (x : K i) => x.1) Ψ) : s.scale.Small fun i => (D i).carry (K i) := by
  obtain ⟨g, wg, mem⟩ := h.exists_of_carries fun i (x : (D i).carries (K i)) => x.2
  have few := h.smallRange_of_within_of_mem_powerIdeal (f := fun i (x : (D i).carries (K i)) => x.1)
    (by simpa using h.approx.add (w.comp fun i x => ⟨_, mem i x⟩) wg) fun i x => x.2.1
  exact few.small.mono fun i => by rw [logRange, Subtype.range_val]; rfl

theorem small_carry_diff : s.scale.Small fun i => (D i).carry (D i).diff := h.small_carry (h.within_of_diff fun _ x => x.2)

theorem carry_le_gain (a : ℕ → ℤ_[R.ℓ]) :
    s.scale.Small fun i => (D i).carry (PadicInt.toZModPow (s.n i) (a i) • (D i).diff) - gain (a i) (Ψ i) (Ψ i) := by
  let T i := (D i).carries (PadicInt.toZModPow (s.n i) (a i) • (D i).diff)
  have (i : ℕ) : Nonempty (T i) := ⟨_, (D i).top_add_sub_mem 0 (smul_mem_smul_set (D i).zero_mem_diff)⟩
  have (i : ℕ) : Nonempty (Ψ i) := (h.approx.nonempty i).to_subtype
  obtain ⟨g, wg, mem⟩ := h.exists_of_carries fun i (x : T i × Ψ i) => x.1.2
  have w : s.scale.Within (fun i (x : T i × Ψ i) => x.1.1 + x.2.1) fun i => Ψ i + PadicInt.toZModPow (s.n i) (a i) • Ψ i :=
    within_sum.2 ⟨_, h.approx.add wg (within_of_mem fun _ x => x.2.2), by simpa using h.within_of_smul_diff mem⟩
  refine w.logRange_le.mono fun i => ?_
  rw [logRange, Nat.card_range_of_injective, Nat.card_prod, Nat.cast_mul,
    log_mul (mod_cast Nat.card_pos.ne') (mod_cast Nat.card_pos.ne')]
  · simp only [gain, Digits.carry, Nat.card_coe_set_eq, T]; linarith
  · intro x y (e : x.1.1 + x.2.1 = y.1.1 + y.2.1)
    have := h.inj i _ x.2.2 _ y.2.2 (by convert (D i).primePowerIdeal₂.sub_mem y.1.2.1 x.1.2.1 using 1; linear_combination e)
    ext
    exacts [by linear_combination e - this, this]

variable {σ : Type} [Fintype σ] {𝒞 : ℕ → σ → R.Copy} (g : ℕ → R.Γ)

theorem isAlmostHom_kept (𝒞 : ℕ → σ → R.Copy) : s.scale.IsAlmostHom fun i => R.kept (D i) (𝒞 i) (g i) :=
  isAlmostHom_id.sub <| isAlmostHom_sum _ fun a _ =>
    (isAlmostHom_of_add (θ := fun i (z : ZMod (R.ℓ ^ s.n i)) => z • R.vec (s.n i) (𝒞 i a) (g i)) (by simp [add_smul])).comp
      (h.isAlmostHom_low.comp (isAlmostHom_of_add fun _ => map_add _))

theorem represents_kept (inj : ∀ i, Injective (𝒞 i)) :
    s.scale.Represents (fun i => (s.M i).noise (R.kept (D i) (𝒞 i) (g i))) fun i => almostKer (R.kept (D i) (𝒞 i) (g i)) :=
  (h.isAlmostHom_kept g 𝒞).represents_ker fun i => R.isUniform_kept _ (inj i) _

theorem maps_line (c : ℕ → R.Copy) : s.scale.Maps (fun i (z : ZMod (R.ℓ ^ s.n i)) => z • R.vec (s.n i) (c i) (g i)) Ψ
    fun i => almostKer (R.kept (D i) (fun _ : Unit => c i) (g i)) := by
  refine (h.isAlmostHom_kept g _).within_ker.2 (((h.smallRange_of_within_of_mem_powerIdeal (h.approx.sub within_self (h.within_low.comp fun i (x : Ψ i) => x.1))
    fun i x => (D i).top_mem x).map fun i z => z • R.vec (s.n i) (c i) (g i)).of_eq fun i x => ?_)
  simp [Rep.kept, Digits.kept, sub_smul]

theorem maps_read (𝒞 : ℕ → σ → R.Copy) (c : ℕ → R.Copy) : s.scale.Maps (fun i => R.read (s.n i) (c i) 1)
    (fun i => almostKer (R.kept (D i) (𝒞 i) (g i))) fun i => AddMonoidHom.mulLeft (R.trMod (s.n i) (g i)) '' Ψ i := by
  classical
  refine maps_of_within fun Ω f w => (isAlmostHom _).within_image.2
    ⟨fun i x => ∑ a, (D i).low (if c i = 𝒞 i a then (R.r : ZMod _)⁻¹ * R.read _ (𝒞 i a) (g i)⁻¹ (f i x) else 0), ?_,
      ⟨(((h.isAlmostHom_kept g 𝒞).within_ker.1 w).map fun i => R.read (s.n i) (c i) 1).of_eq fun i x => ?_⟩⟩
  · induction (Finset.univ : Finset σ) using Finset.induction with
    | empty => exact h.approx.zero
    | insert a t out ih => simpa only [Finset.sum_insert out] using h.approx.add (h.within_low.comp _) ih
  · simp only [Rep.kept, Digits.kept, map_sub, map_sum]
    congr! 2 with a
    split_ifs with e <;> simp [e, mul_comm, (D i).low_of_mem (D i).zero_mem]

end AreDigits

end Setting

end FontaineMazurTheory.DeRham.Algebraic

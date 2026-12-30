import Gln.Reciprocity.FontaineMazur.Local.WeilGroups.Degree
import Gln.Reciprocity.FontaineMazur.Local.Monodromy.Deligne
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.Defs
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.ReciprocityStatements

open NumberField Filter Topology FontaineMazurTheory.Local

namespace FontaineMazurTheory.Automorphy.CMFields.WeilGroup

theorem exists_monoidHom {G U : Type} [Group G] [Group U] {d : G → ℤ} (add : ∀ g h, d (g * h) = d g + d h) {a : G → U}
    (mul : ∀ g h, d g ≤ 0 → d h ≤ 0 → a (g * h) = a g * a h) : ∃ ρ : G →* U, ∀ g, d g ≤ 0 → ρ g = a g := by
  have zero : d 1 = 0 := by simpa using add 1 1
  have neg g : d g⁻¹ = -d g := eq_neg_of_add_eq_zero_left (by rw [← add, inv_mul_cancel, zero])
  have one : a 1 = 1 := by simpa using mul 1 1 zero.le zero.le
  obtain ⟨ρ, low, high⟩ : ∃ ρ : G → U, (∀ g, d g ≤ 0 → ρ g = a g) ∧ ∀ g, 0 ≤ d g → ρ g = (a g⁻¹)⁻¹ :=
    ⟨fun g => if d g ≤ 0 then a g else (a g⁻¹)⁻¹, fun _ k => if_pos k, fun g k => ite_eq_right_iff.2 fun le =>
      eq_inv_of_mul_eq_one_left (by rw [← mul _ _ le (by simpa [neg]), mul_inv_cancel, one])⟩
  have inv g : ρ g⁻¹ = (ρ g)⁻¹ := by
    rcases le_total (d g) 0 with k | k
    · rw [low g k, high _ (by simpa [neg]), inv_inv]
    · rw [high g k, low _ (by simpa [neg]), inv_inv]
  have both g h (k : d g ≤ 0) (k' : d h ≤ 0) : ρ (g * h) = ρ g * ρ h := by
    rw [low g k, low h k', low _ (by rw [add]; omega), mul g h k k']
  have key g h (le : d (g * h) ≤ 0) : ρ (g * h) = ρ g * ρ h := by
    rcases le_total (d g) 0 with k | k
    · rcases le_total (d h) 0 with k' | k'
      · exact both g h k k'
      · rw [← mul_inv_eq_iff_eq_mul, ← inv, ← both _ _ le (by simpa [neg]), mul_inv_cancel_right]
    · rw [← inv_mul_eq_iff_eq_mul, ← inv, ← both _ _ (by simpa [neg]) le, inv_mul_cancel_left]
  refine ⟨.mk' ρ fun g h => (le_total (d (g * h)) 0).elim (key g h) fun k => inv_injective ?_, low⟩
  rw [← inv, mul_inv_rev, key _ _ (by rw [← mul_inv_rev, neg]; omega), inv, inv, mul_inv_rev]

theorem isNilpotent_of_shifts {k A : Type} [Field k] [CharZero k] [Ring A] [Algebra k A] [FiniteDimensional k A] {u : Aˣ} {N : A} {q : ℕ}
    (hq : 1 < q) (h : Monodromy.Shifts u.val N (q : k)) : IsNilpotent N := by
  by_contra no
  refine (Module.End.finite_hasEigenvalue (LinearMap.mulLeftRight k (u.val, u⁻¹.val))).not_infinite
    (Set.infinite_of_injective_forall_mem (Nat.cast_injective.comp (Nat.pow_right_injective hq)) fun i =>
      Module.End.hasEigenvalue_of_hasEigenvector (x := N ^ i) ⟨Module.End.mem_eigenspace_iff.2 ?_, fun e => no ⟨i, e⟩⟩)
  rw [LinearMap.mulLeftRight_apply, h.pow i]
  simp

variable {ℓ r : ℕ} [hℓ : Fact ℓ.Prime] (x : WeilDeligneTheory.Pt) (mem : (ℓ : CharactersWithLocalConditions.Zb) ∈ x.P)

include mem

theorem exists_q_eq_pow : ∃ f > 0, x.q = ℓ ^ f := by
  have := x.max; have := WeilDeligneTheory.fin_res x.k x.P
  let _ := Ideal.Quotient.field (x.P.under (𝓞 x.k))
  let _ := Fintype.ofFinite (𝓞 x.k ⧸ x.P.under (𝓞 x.k))
  have : CharP (𝓞 x.k ⧸ x.P.under (𝓞 x.k)) ℓ := (CharP.charP_iff_prime_eq_zero hℓ.out).2 <| by
    rwa [← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_comap, map_natCast]
  obtain ⟨f, -, e⟩ := FiniteField.card (𝓞 x.k ⧸ x.P.under (𝓞 x.k)) ℓ
  exact ⟨f, f.2, Nat.card_eq_fintype_card.trans e⟩

theorem exists_degree : ∃ J : x.W → ℕ, (∀ j (φ : x.W), IsFrobeniusPow x.P ℓ j φ.val ↔ WeilDeligneTheory.deg x.k x.P φ ≤ 0 ∧ J φ = j) ∧
    ∀ φ : x.W, ℓ ^ J φ = x.q ^ (-WeilDeligneTheory.deg x.k x.P φ).toNat := by
  have := x.max
  obtain ⟨f, pos, eq⟩ := exists_q_eq_pow x mem
  obtain ⟨Φ, frob⟩ := WeilDeligneTheory.ex_frob x.k x.P
  refine ⟨fun φ => f * (-WeilDeligneTheory.deg x.k x.P φ).toNat, fun j φ => ⟨fun h => ?_, ?_⟩, fun φ => by rw [eq, pow_mul]⟩
  · have k : WeilDeligneTheory.IsDeg x.k x.P (φ.val ^ f)⁻¹ j := ⟨(WeilDeligneTheory.weilGroup_le_loc (φ ^ f)⁻¹.2).2, j, 0, by simp, fun z => by
      rw [pow_zero, pow_one, show GaloisComparison.qq x.k x.P = _ from eq, ← pow_mul']; exact h.pow f z⟩
    have e := k.deg_eq
    rw [← zpow_natCast, ← zpow_neg, WeilDeligneTheory.deg_zpow φ.2] at e
    have le : WeilDeligneTheory.deg x.k x.P φ ≤ 0 := by nlinarith
    refine ⟨le, Int.natCast_inj.1 ?_⟩
    rw [← e, Nat.cast_mul, Int.toNat_of_nonneg (by omega), neg_mul_comm]
  · rintro ⟨le, rfl⟩
    have first : IsFrobeniusPow x.P ℓ f Φ⁻¹ := fun z => by rw [inv_inv, ← eq]; exact frob.2 z
    have := (first.pow (-WeilDeligneTheory.deg x.k x.P φ).toNat).mul (isFrobeniusPow_zero.2 (WeilDeligneTheory.frob_dec frob φ.2).1)
    rwa [← zpow_natCast, Int.toNat_of_nonneg (by omega), inv_zpow', neg_neg, mul_inv_cancel_left] at this

theorem exists_weilDeligne {k : Type} [Field k] [CharZero k] (act : ℕ → x.W → Matrix (Fin r) (Fin r) k) (N : Matrix (Fin r) (Fin r) k)
    (unit : ∀ j (φ : x.W), IsFrobeniusPow x.P ℓ j φ.val → IsUnit (act j φ))
    (mul : ∀ i j (φ ψ : x.W), IsFrobeniusPow x.P ℓ i φ.val → IsFrobeniusPow x.P ℓ j ψ.val → act (i + j) (φ * ψ) = act i φ * act j ψ)
    (shifts : ∀ j (φ : x.W), IsFrobeniusPow x.P ℓ j φ.val → N * act j φ = (ℓ : k) ^ j • (act j φ * N)) (smooth : ∀ᶠ φ in 𝓝 1, act 0 φ = 1) :
    ∃ V : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P k r, V.N = N ∧ ∀ j (φ : x.W), IsFrobeniusPow x.P ℓ j φ.val → V.ρ φ = act j φ := by
  have := x.max
  obtain ⟨J, iff, pow⟩ := exists_degree x mem
  have has (φ : x.W) (le : WeilDeligneTheory.deg x.k x.P φ ≤ 0) := (iff _ φ).2 ⟨le, rfl⟩
  choose! a val using unit
  obtain ⟨ρ, low⟩ := exists_monoidHom (d := fun φ : x.W => WeilDeligneTheory.deg x.k x.P φ) (a := fun φ => a (J φ) φ) (fun φ ψ => WeilDeligneTheory.deg_mul φ.2 ψ.2)
    fun φ ψ h h' => Units.ext <| by
      have both := (has φ h).mul (has ψ h')
      rw [((iff _ (φ * ψ)).1 both).2, Units.val_mul, val _ (φ * ψ) both, val _ _ (has φ h), val _ _ (has ψ h'), mul _ _ _ _ (has φ h) (has ψ h')]
  have eq j (φ : x.W) (h : IsFrobeniusPow x.P ℓ j φ.val) : (ρ φ).val = act j φ := by
    obtain ⟨le, rfl⟩ := (iff j φ).1 h
    rw [low φ le, val _ _ h]
  have half (φ : x.W) (le : WeilDeligneTheory.deg x.k x.P φ ≤ 0) : N * ρ φ = (x.q : k) ^ (-WeilDeligneTheory.deg x.k x.P φ) • (ρ φ * N) := by
    rw [eq _ _ (has φ le), shifts _ _ (has φ le), ← Nat.cast_pow, pow, Nat.cast_pow, ← zpow_natCast, Int.toNat_of_nonneg (by omega)]
  have large : 1 < x.q := WeilDeligneTheory.one_lt_residueCard₁₃ x.k x.P
  have rel (φ : x.W) : ρ φ * N = (x.q : k) ^ WeilDeligneTheory.deg x.k x.P φ • (N * ρ φ) := by
    rcases le_total (WeilDeligneTheory.deg x.k x.P φ) 0 with le | le
    · rw [half φ le, zpow_neg, smul_inv_smul₀ (zpow_ne_zero _ (Nat.cast_ne_zero.2 (by omega)))]
    · have neg : WeilDeligneTheory.deg x.k x.P φ⁻¹.val = _ := WeilDeligneTheory.deg_inv φ.2
      simpa only [neg, neg_neg, map_inv, mul_smul_comm, smul_mul_assoc, mul_assoc, Units.inv_mul, mul_one, Units.mul_inv_cancel_left] using
        congrArg ((ρ φ).val * · * ρ φ) (half φ⁻¹ (by omega))
  obtain ⟨Φ, frob⟩ := WeilDeligneTheory.ex_frob x.k x.P
  obtain ⟨U, near, sub⟩ := (mem_nhds_subtype ..).1 smooth
  obtain ⟨L, finite, le⟩ := (krullTopology_mem_nhds_one_iff ..).1 near
  exact ⟨⟨(Units.coeHom _).comp ρ, N, ⟨L, finite, fun φ inertia m => (eq 0 φ (isFrobeniusPow_zero.2 inertia.1)).trans (sub (le m))⟩,
    isNilpotent_of_shifts (k := k) large ((rel ⟨Φ, WeilDeligneTheory.mem_weilGroup_of_isFrob frob⟩).trans (by rw [WeilDeligneTheory.deg_frob frob, zpow_one])), rel⟩, rfl, eq⟩

end FontaineMazurTheory.Automorphy.CMFields.WeilGroup

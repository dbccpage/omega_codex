import Gln.GaussianModel.Ramanujan.HardFields.WireCrossingDiagonalArgument.IntegerWeights
import Gln.GaussianModel.Foundations.PlanarCrossing.Division.Main
import Gln.GaussianModel.Foundations.PlanarCrossing.Surface.Main
import Gln.GaussianModel.Foundations.PlanarCrossing.UniversalSystem.Main
import Gln.GaussianModel.Foundations.PlanarCrossing.RibbonCutting.Main

open Classical Finset Filter GaussianFoundations.Seed

namespace RamanujanBound.HardFields.Seed

open Universal Surface in
theorem exists_input {h w V : ℕ} {P : CountedTileSet} (hh : 25 ≤ h) (hb : numLegs h w ≤ 2 ^ h) (hP : P.Fits (numLegs h w) h h)
    (hV : P.Size h w V) (hW : Whole P) : ∃ x, (∀ R ∈ (system h).runs h x, #R ≤ 2 ^ h * (V + 1)) ∧
      WholeAt (system h) h x ∧ (system h).value h x = P.value h w x := by
  obtain ⟨name, inj, hn⟩ := exists_name hP
  obtain ⟨x, U, h1, h2⟩ := exists_uses hh hb hP hn
  obtain ⟨val, surf⟩ := surfaceClaim P h w _ x (by omega) hP.good hP.tight
  have tally (X) : (system h).systemCounterSum h x (U.run X) = P.frameTotalCount X.val := by
    rw [U.tally_run, sum_congr rfl h1, sum_const, card_range, sum_congr rfl fun t _ => (h2 t).1]; rfl
  have fit (X) : U.Fit X ↔ X.val ∈ P.surfaces h w x := by
    have : U.Fit X ↔ ∀ f : ℕ → ℤ,
        ((outerVertex (inputLegs h x) ::ₘ X.val.map CountedTileSet.Placed.ports).map (flux fun z => f (enc h name z))).sum = 0 := by
      simp only [Uses.Fit, sum_flux_nodePorts_input name, (h2 _).2, flux_map_eq_flux_comp, Multiset.map_cons, Multiset.sum_cons,
        Multiset.map_map, sum_map_val, Function.comp_apply]
    refine this.trans (.trans ⟨fun H f => ?_, fun H f => H _⟩ paired_iff_sum_flux_eq_zero.symm)
    rw [← H fun n => f (Function.invFunOn (enc h name) {z | Dom h (used P) z} n)]
    refine congrArg _ (Multiset.map_congr rfl fun v hv => congrArg List.sum (List.map_congr_left fun d hd => ?_))
    suffices Dom h (used P) d.1 by simp only [(enc_injOn_dom (h := h) inj).leftInvOn_invFunOn this]
    rcases Multiset.mem_cons.1 hv with rfl | hv
    · obtain ⟨⟨i, k, y⟩, hl, rfl⟩ := List.mem_map.1 hd
      obtain ⟨hi, hk, rfl⟩ := mem_inputLegs.1 (List.mem_reverse.1 hl)
      exact ⟨hi, (lt_numLegs hk).trans_le hb, Bool.toNat_lt _⟩
    · obtain ⟨t, -, rfl⟩ := Multiset.mem_map.1 hv
      obtain ⟨d, hd', rfl⟩ := List.mem_map.1 hd
      exact dom_gp hb t t.1 hd'
  refine ⟨x, fun R hR => ?_, fun R hR => ?_, ?_⟩
  · obtain ⟨X, rfl⟩ := U.exists_run hR
    rw [U.run_mem, tally, fit] at hR
    exact (U.card_run X).trans (Nat.add_le_add_right ((surf _ hR.2).2.2.2 V hV hR.1) _)
  · obtain ⟨X, rfl⟩ := U.exists_run hR
    rw [tally, hW.frameTotalCount]
  · rw [U.value_eq, val]
    refine finsum_mem_eq_of_bijOn Finset.val ⟨fun X => (fit X).1, val_injective.injOn, fun R hR => ?_⟩
      fun X _ => by rw [tally]
    refine ⟨⟨R, Multiset.nodup_iff_ne_cons_cons.2 ?_⟩, (fit _).2 hR, rfl⟩
    rintro t R rfl
    obtain ⟨nd, -, closed, -⟩ := surf _ hR
    rcases e : t.ports with _ | ⟨d, v⟩
    · simpa using closed {t} (by simp) (by simp [Paired, allPorts, e])
    · rw [Multiset.map_cons, Multiset.map_cons, allPorts_cons, allPorts_cons, e, Multiset.nodup_add] at nd
      exact Multiset.disjoint_left.1 nd.2.2 (Multiset.mem_coe.2 List.mem_cons_self) (by simp)

theorem universal : ∃ K : ℕ, ∀ B : ℕ, ∀ᶠ t : ℕ in atTop, ∀ h w : ℕ, h = 16 ^ t → w ≤ h ^ B →
    ∃ S : System, S.Fits h (2 ^ t) K (h ^ (B + 4)) ∧ ∀ P : CountedTileSet, P.Fits (numLegs h w) h h → P.Size h w (h ^ B) →
      Whole P → ∃ x, S.Small h (h ^ (B + 4)) x ∧ WholeAt S h x ∧ S.value h x = P.value h w x := by
  obtain ⟨K, hK⟩ := Universal.system_fits.exists
  refine ⟨K, fun B => ?_⟩
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by omega : 1 < 16)).eventually
    ((Round.eventually_le_two_pow 1 (B + 4)).and (eventually_ge_atTop 25)), eventually_ge_atTop 1]
    with t ⟨poly, hh⟩ ht h w e hw
  rw [← e] at poly hh; clear e
  rw [one_mul] at poly
  have hB : 1 ≤ h ^ B := Nat.one_le_pow _ _ (by omega)
  have mono {a b : ℕ} (e : a < b) : 25 * h ^ a ≤ h ^ b :=
    (Nat.mul_le_mul_right _ hh).trans (pow_succ' h a ▸ Nat.pow_le_pow_right (by omega) e)
  refine ⟨_, hK h _ _ hh (Nat.pow_le_pow_right two_pos ht) (Nat.pow_le_pow_right (by omega) (by omega)),
    fun P hP hV hW => ?_⟩
  obtain ⟨x, hx, e⟩ := exists_input hh (by
    unfold numLegs
    linarith [@mono 3 (B + 4) (by omega), @mono (B + 1) (B + 4) (by omega), Nat.mul_le_mul_left h hw, pow_succ h B,
      Nat.zero_le (2 ^ h)]) hP hV hW
  refine ⟨x, fun R hR => ⟨Set.injOn_id _, ?_⟩, e⟩
  calc _ ≤ #R • 6 := sum_le_card_nsmul _ _ _ fun a _ => by
        dsimp only [Universal.system, Universal.tileDeg]; split_ifs <;> omega
    _ ≤ 2 ^ h * (h ^ B + 1) * 6 := Nat.mul_le_mul_right _ (hx R hR)
    _ ≤ _ := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ (by have := @mono B (B + 4) (by omega); omega)

theorem narrow (C : ℕ) : ∃ B K : ℕ, ∀ᶠ t : ℕ in atTop, ∀ (h n w : ℕ) (P : CountedTileSet), h = 16 ^ t → 2 ^ t ≤ n → n ≤ h →
    w ≤ h ^ (B + C) → P.Fits (numLegs h w) h n → P.Size h w (h ^ (B + C)) → Whole P →
    ∃ S : System, S.Fits h n K (h ^ B) ∧ ∀ x, S.Small h (h ^ B) x ∧ WholeAt S h x ∧ S.value h x = P.value h w x := by
  obtain ⟨A, hA⟩ : ∃ A, A = 69 * (C + 1) + 3 := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ := Narrow.fits (A + 1 + C)
  have grow (m c : ℕ) : ∀ᶠ t : ℕ in atTop, c * t ^ m ≤ 2 ^ t := by
    filter_upwards [((isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) m one_lt_two).const_mul_left c).bound one_pos] with t h
    simp at h; exact_mod_cast h
  have lim := tendsto_pow_atTop_atTop_of_one_lt (show 1 < 16 by norm_num)
  refine ⟨A + 1, K, ?_⟩
  filter_upwards [eventually_ge_atTop 1, grow 1 (276 * (C + 1) + 140), lim.eventually (grow (A + C + 2) 3),
    lim.eventually_ge_atTop (2 ^ 138)] with t t1 t2 t3 t4 h n w P e n1 n2 hw hF hV hW
  rw [← e] at t3 t4
  have pos : 1 ≤ h := by omega
  have le {i j} (c : i ≤ j) : h ^ i ≤ h ^ j := Nat.pow_le_pow_right pos c
  let F : Narrow.Framed := ⟨P, h, w, n, 4 * t * (C + 1), hF, n2, pos⟩
  have H : F.Large := by
    constructor <;> dsimp only [F]
    · nlinarith
    · have : h * w ≤ h ^ (A + C + 2) := (Nat.mul_le_mul_left _ hw).trans_eq (by ring)
      have := le (show 3 ≤ A + C + 2 by omega)
      unfold numLegs; linarith
  have eg : 2 ^ F.k = h ^ (C + 1) := by simp only [F, e, pow_mul]; rfl
  have hQ : h * F.par.Q ≤ h ^ A := calc
    h * 2 ^ (69 * (F.k + 2)) = h * ((2 ^ F.k) ^ 69 * 2 ^ 138) := by rw [← pow_mul, ← pow_add]; congr 2; omega
    _ ≤ h * ((2 ^ F.k) ^ 69 * h) := by gcongr
    _ = h ^ (69 * (C + 1) + 2) := by rw [eg]; ring
    _ ≤ _ := le (by omega)
  have h3 := le (show 3 ≤ A by omega)
  have h8 : h ^ A * 8 ≤ h ^ (A + 1) := Nat.mul_le_mul_left _ (by omega)
  have hQ' := (Nat.le_mul_of_pos_left _ pos).trans hQ
  refine ⟨F.system, hK ⟨F, H, (Nat.pow_le_pow_right two_pos t1).trans n1, hw, hQ'.trans (le (by omega))⟩ _
    (show 3 * F.par.Q ≤ _ by omega) (le (by omega)), fun x =>
    ⟨H.small surfaceClaim Division.piecesClaim (V := h ^ A) ?_ ?_ x, fun R _ => ?_,
      H.value_eq surfaceClaim Division.piecesClaim x⟩⟩
  · rw [eg, show h ^ (C + 1) * h ^ A = h ^ (A + 1 + C) by ring]; exact hV
  · change 2 * (2 * h ^ A + h * F.par.Q + h ^ 3) ≤ _; omega
  · have hW : Whole F.P := hW
    have z (i : ℕ) : F.count i 0 = 0 := by unfold Narrow.Framed.count; split <;> simp [hW.count]
    refine (congrFun (H.tally_eq x R) 0).trans ?_
    simp [Narrow.Framed.graphCounter, Round.sum_map_apply, z, hW.start]

end RamanujanBound.HardFields.Seed

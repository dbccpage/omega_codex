import Gln.GaussianModel.SteinbergForms.AbsoluteConstants.GroundFields.NearlyGenericJoint
import Gln.GaussianModel.SteinbergForms.AbsoluteConstants.GroundFields.EnlargementRanks
import Gln.GaussianModel.SteinbergForms.AbsoluteConstants.GroundFields.PlacesAndEmbeddings

namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass RankTwoForms ValuedField SteinbergRankThree SteinbergRankThree.Half Filter Topology GroundFieldExtension
open GaussianFoundations.Motives (Qbar)
open Maass.Reduction.ValuationRanks.Valuations (ord)

variable [SteinbergRankThree.Datum] {O : Origin} {Z : GaussianFoundations.Flow} {Θ : Integers.Theta O.L} {N : Cover Θ Z} {k K : Lin} [Tensor k] [Complete k] [IsRich k]
  [Tensor K] [Complete K]

structure GroundField.IsLimit [Sheaves O.L] [Places O.L] {S : O.Stretch} {𝒱} (𝔊 : GroundField S 𝒱) (𝒰 : Ultrafilter (ℕ × O.L.Place)) : Prop where
  tendsto_fst : Tendsto Prod.fst 𝒰.1 S.𝒯
  ord_pos : ∀ᶠ x in 𝒰.1, 0 < ord (ellDiv O.W) x.2
  tendsto_test {ι κ : Type} [Finite ι] [Finite κ] (f : GaussianFoundations.Mat ι κ) {Y X} {θ : ℝ} : S.Λ.To Y X → 0 < θ →
    Tendsto (fun x => testAt (ellDiv O.W) x.2 (θ * S.e x.1) f (Y x.1)) 𝒰.1 (𝓝 (test θ f (𝔊.point X)))

theorem exists_groundField_along [Sheaves O.L] [Places O.L] (𝓔 : Constants.Enlargement N k K) (abs : AbsoluteOver 𝓔.base) {F : Type} [Field F]
    [NumberField F] (i : F →+* Qbar) {φ : F →+* Cl} {𝔭 : Ideles.Place F}
    (prime : (ℓ : NumberField.RingOfIntegers F) ∈ 𝔭.asIdeal ∧ ∀ a, ‖φ a‖ ≤ 1 → Spot.abs (some 𝔭) a ≤ 1)
    {r : Set (RankTest K)} (c : r.Countable) {𝓕 : Filter ℕ+} [𝓕.NeBot] (big : Tendsto PNat.val 𝓕 atTop) (stable : Tendsto (· * 8) 𝓕 𝓕) :
    ∃ S : O.Stretch, Tendsto S.e S.𝒯 𝓕 ∧ ∀ ⦃𝒱 : Ultrafilter ℕ⦄, (𝒱 : Filter ℕ) ≤ atTop → ∀ ⦃s : Set (RankTest S.L)⦄, s.Countable →
      ∀ bad : ℕ → Set O.L.Place, (∀ᶠ t in S.𝒯, placesOf (ellDiv O.W) (bad t) ≤ (4 * Module.finrank ℚ F : ENNReal)⁻¹) →
        ∃ (𝔊 : GroundField S 𝒱) (𝓒 : 𝔊.Enlarged 𝓔), KeepsRanks (fun Y => 𝓒.point Y) r ∧ KeepsRanks (fun Y => 𝔊.point Y) s ∧ 𝔊.deep.num.comp i = φ ∧
          ∃ 𝒰, 𝔊.IsLimit 𝒰 ∧ ∀ᶠ x in 𝒰.1, x.2 ∉ bad x.1 ∧ 0 < ord ((O.W.wide i).div (some 𝔭)) x.2 := by
  obtain ⟨P, many, o, A, num⟩ := exists_selecting O.W Nat.hyperfilter_le_atTop O.dvd i prime
  have pos : placesOf (ellDiv O.W) P ≠ 0 := ne_bot_of_le_ne_bot (by simp) many
  have J v := (nonempty_joint abs (o v).1 (A v)).some
  have := (placeLaw_ellDiv O.W).isProbability
  have := c.to_subtype
  choose α _ B X b enough using fun j : r × ℕ => exists_pair 𝓔 j.1.1.2.2.1 j.1.1.2.2.2 (Nat.one_div_pos_of_nat (n := j.2))
  obtain ⟨𝒮, 𝓖, le, mem, sure, good, large⟩ := exists_scales pos stable _
    fun j _ => exists_mostly_lt_excMod 𝓔 J (b j) (X j) (Nat.one_div_pos_of_nat (n := j.2))
  have t : Tendsto Nat.succPNat (𝒮.map PNat.natPred) 𝓕 := tendsto_map'_iff.2 ((tendsto_id.mono_left le).congr (by simp))
  obtain ⟨L', _, ⟨Λ⟩⟩ := HasLimits.out (𝒮.map PNat.natPred) (fun _ => O.L) (fun n => n.succPNat)
    ((tendsto_sub_atTop_nat 1).comp (big.mono_left le)) fun n => mod_cast n.succPNat.2
  let S : O.Stretch := ⟨_, Nat.succPNat, big.comp t, L', Λ⟩
  refine ⟨S, t, fun 𝒱 free s c bad small => ?_⟩
  have half : (4 * Module.finrank ℚ F : ENNReal)⁻¹ + (4 * Module.finrank ℚ F : ENNReal)⁻¹ ≤ placesOf (ellDiv O.W) P / 2 := by
    have : (4 * Module.finrank ℚ F : ENNReal)⁻¹ = (Module.finrank ℚ F : ENNReal)⁻¹ / 2 / 2 := by
      rw [show (4 : ENNReal) = 2 * 2 by norm_num, ENNReal.mul_inv (by simp) (.inl (by finiteness)), ENNReal.mul_inv (by simp) (by simp)]
      simp only [div_eq_mul_inv]; ring
    grw [this, ENNReal.add_halves, many]
  obtain ⟨C, lim, keeps⟩ := exists_choice S (m := (4 * Module.finrank ℚ F : ENNReal)⁻¹) (ENNReal.inv_ne_zero.2 (by finiteness)) (P := P)
    (𝓖 := 𝓖.comap (Prod.map Nat.succPNat id) ⊓ 𝓟 {x | x.2 ∉ bad x.1}) (mem_inf_of_left (mem.comap _)) (fun G g => by
      obtain ⟨H, h, l⟩ := mem_inf_principal.1 g
      refine eventually_map.2 (((large H h).and (eventually_map.1 small)).mono fun e ⟨a, b⟩ => ENNReal.le_of_add_le_add_right
        (by simp [Module.finrank_pos.ne']) (half.trans (a.trans (le_trans ?_ (add_le_add le_rfl b)))))
      exact le_trans (MeasureTheory.measure_mono fun v m => or_iff_not_imp_right.2 (@l (e.natPred, v) (by simpa using m)))
        (MeasureTheory.measure_union_le ..)) c
  rw [tendsto_inf, tendsto_comap_iff, tendsto_principal] at lim
  obtain ⟨lim, avoids⟩ := lim
  obtain ⟨𝔊₀, same, tests, ranks, joins⟩ := C.exists_ground A free
  obtain ⟨𝔊, ⟨hom⟩, ⟨l⟩⟩ := joins J
  let x (i : ℕ × P) := (J i.2).pair 𝓔 i.1.succPNat
  have const {ι : Type} [Finite ι] (X : k.Sub ι) : HasLim fun i : ℕ × P => (J i.2).const X := .fEmb (X := fun _ => X) _
  obtain ⟨ξ, val⟩ := Pair.exists_point_eq_ultralimit x C.𝒰
  obtain ⟨σ, e, old⟩ := exists_emb_of_point 𝓔 ξ (.ulim C.𝒰 fun i => (J i.2).const) fun _ _ B b X => by
    have := Pair.hasLim x b
    rw [val b, SitedFieldEmbedding.ultralimit_apply]
    refine le_antisymm (le_of_forall_pos_le_add fun ε p => excess_ultralimit_le ?_) (le_of_forall_sub_le fun ε p => le_excess_ultralimit ?_)
    · exact (lim.eventually_mem (sure _ fun _ => mostly_excess_joint_lt_add 𝓔 J b X p)).mono fun i h => (h i.2.2).le
    refine (lim.eventually_mem (sure {x | ∀ m, exc (𝓔.old B) (𝓔.const X) - ε ≤ exc (((J ⟨x.2, m⟩).pair 𝓔 x.1).old B) ((J _).const X)}
      fun δ q => ?_)).mono fun i h => h i.2.2
    obtain ⟨θ, h⟩ := exists_mostly_lt_excMod 𝓔 J b X p q
    exact h.mono le_rfl fun x h m => (h m).le.trans (reducedExcess_le_excess _ _ (mul_pos θ.2 (mod_cast x.1.2)))
  let 𝓒 : 𝔊.Enlarged 𝓔 := ⟨l.toContains, l.point.comp σ.toPoint, fun X => (congrArg (fun f : SitedFieldEmbedding k _ => l.point (f X)) e).trans (l.point_const X),
    fun b => (congrArg (l.point ·) ((old _ _ b).trans (val b))).trans (l.point_old (S.stretches N b))⟩
  refine ⟨𝔊, 𝓒, fun t m => le_of_forall_pos_le_add fun ε p => ?_, fun t m => (ranks s keeps t m).trans_eq ?_,
    RingHom.ext fun a => (same (i a)).elim fun v h => hom.num_eq ▸ h.symm.trans (num v a), C.𝒰.map fun i : ℕ × P => (i.1, i.2.1),
    ⟨C.tendsto, eventually_map.2 (.of_forall fun i => (o i.2).1), fun f _ X _ t p => ?_⟩, eventually_map.2 (avoids.mono fun i h => ⟨h, (o i.2).2⟩)⟩
  · obtain ⟨n, small⟩ := exists_nat_one_div_lt (div_pos p three_pos)
    obtain ⟨θ, g⟩ := good (⟨t, m⟩, n)
    refine (enough (⟨t, m⟩, n) 𝓒.point 𝓒.emb 𝓒.point_const (le_trans ?_ (reducedExcess_le_excess _ _ θ.2))).trans (by linarith)
    have := Pair.hasLim x (b (⟨t, m⟩, n))
    have k := l.tendsto (fun i => (x i).old (B (⟨t, m⟩, n))) (fun i => (J i.2).const (X _)) θ.2
    rw [𝓒.point_old (b _), GroundField.leg_apply, ← l.point_old (S.stretches N (b _)), ← l.point_const]
    exact ge_of_tendsto k ((lim.eventually_mem g).mono fun i h => (h i.2.2).le)
  · simp only [GroundField.point_apply, ← hom.map_hat, ← Hom.map_map, Emb.rk_eq]
  · rw [GroundField.point_apply, ← hom.map_hat, hom.isScalingEmbedding₂.test_eq f _ p, mul_one, ← GroundField.point_apply, tests f X p]
    exact C.lim f _ t

def divisibleScales : Filter ℕ+ := ⨅ n : ℕ+, 𝓟 {e | n ∣ e}

theorem divisibleScales.basis : divisibleScales.HasBasis (fun _ => True) fun n => {e : ℕ+ | n ∣ e} :=
  hasBasis_iInf_principal fun a b => ⟨a * b, fun _ => dvd_of_mul_right_dvd, fun _ => dvd_of_mul_left_dvd⟩

instance : divisibleScales.NeBot := divisibleScales.basis.neBot_iff.2 fun _ => ⟨_, dvd_rfl⟩

theorem divisibleScales.dvd (n : ℕ+) : ∀ᶠ e in divisibleScales, n ∣ e := basis.mem_of_mem trivial

theorem divisibleScales.big : Tendsto PNat.val divisibleScales atTop :=
  (basis.tendsto_iff atTop_basis).2 fun n _ => ⟨n.succPNat, trivial, fun _ d => n.le_succ.trans (PNat.le_of_dvd d)⟩

theorem divisibleScales.stable : Tendsto (· * 8) divisibleScales divisibleScales :=
  (basis.tendsto_iff basis).2 fun n _ => ⟨n, trivial, fun _ d => Dvd.dvd.mul_right d _⟩

theorem exists_groundField (𝓔 : Constants.Enlargement N k K) (abs : AbsoluteOver 𝓔.base) {F : Type} [Field F] [NumberField F] (i : F →+* Qbar)
    (φ : F →+* Cl) {r : Set (RankTest K)} (c : r.Countable) :
    ∃ S : O.Stretch, (∀ n : ℕ+, ∀ᶠ t in S.𝒯, n ∣ S.e t) ∧ ∀ ⦃𝒱 : Ultrafilter ℕ⦄, (𝒱 : Filter ℕ) ≤ atTop → ∀ ⦃s : Set (RankTest S.L)⦄, s.Countable →
      ∃ (𝔊 : GroundField S 𝒱) (𝓒 : 𝔊.Enlarged 𝓔), KeepsRanks (fun Y => 𝓒.point Y) r ∧ KeepsRanks (fun Y => 𝔊.point Y) s ∧ 𝔊.deep.num.comp i = φ := by
  obtain ⟨S, t, h⟩ := exists_groundField_along 𝓔 abs i (exists_prime φ).choose_spec c divisibleScales.big divisibleScales.stable
  refine ⟨S, fun n => t (divisibleScales.dvd n), fun 𝒱 free s c => ?_⟩
  obtain ⟨𝔊, 𝓒, a, b, e, -⟩ := h free c (fun _ => ∅) (by simp)
  exact ⟨𝔊, 𝓒, a, b, e⟩

end SteinbergForms

import Gln.Reciprocity.LocalLanglands.Characters.QuasiCharacters

open NumberField Filter Matrix Topology
open scoped Classical Pointwise
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalLanglandsTheory.Chars
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory BaseChangeAndInduction
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (CF Isob satI SphI twI dualI cf isobaricSupport localComponentClass sat tens)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open IsDedekindDomain
theorem idele_char (k : Fld) [NumberField k] (S : Finset (HeightOneSpectrum (𝓞 k)))
    (ω : ∀ w : HeightOneSpectrum (𝓞 k), (w.adicCompletion k)ˣ →* ℂˣ) (h1 : ∀ w ∈ S, ∀ᶠ b in 𝓝 (1 : (w.adicCompletion k)ˣ), ω w b = 1)
    (h2 : ∀ w ∈ S, ∃ n, 0 < n ∧ ∀ b, ω w b ^ n = 1) : ∃ μ : IdeleGroup₄ k →* ℂˣ, Continuous μ ∧ (∀ u, μ (principalIdele₄ k u) = 1) ∧ (∃ N, 0 < N ∧ ∀ a, μ a ^ N = 1) ∧
      ∀ w ∈ S, ∀ a : IdeleGroup₄ k, (∀ v, v ≠ w → evI v a = 1) → μ a = ω w (evI w a) := by
  choose! n n0 hn using h2
  obtain ⟨l, hl⟩ : ∃ l : IdeleGroup₄ k →* ℂˣ, ∀ a, l a = ∏ w ∈ S, ω w (evI w a) :=
    ⟨MonoidHom.mk' (fun a => ∏ w ∈ S, ω w (evI w a)) fun a b => by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun w _ => by rw [map_mul, map_mul], fun _ => rfl⟩
  have lo : IsOpen (l.ker : Set (IdeleGroup₄ k)) := by
    refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
    have : ∀ᶠ a : IdeleGroup₄ k in 𝓝 1, ∀ w ∈ S, ω w (evI w a) = 1 := (eventually_all_finset S).2 fun w hw =>
      (continuous_ideleComponent₄ w).continuousAt.eventually (p := fun b => ω w b = 1) (by rw [map_one]; exact h1 w hw)
    filter_upwards [this] with a ha
    exact MonoidHom.mem_ker.2 ((hl a).trans (Finset.prod_eq_one ha))
  obtain ⟨μ, -, -, ho, hp, hN, -, hμ⟩ := exists_hecke_character_extension_finite_order LocalCoefficients.wlf.cheb k S (A := ℂˣ) (fun m hm y => by
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (y : ℂ) (Nat.pos_of_ne_zero hm)
      exact ⟨Units.mk0 z (by rintro rfl; exact y.ne_zero (by rw [← hz, zero_pow hm])), Units.ext (by simpa using hz)⟩) l lo
    (n := ∏ w ∈ S, n w) (Finset.prod_pos n0) fun a => by
      rw [hl, ← Finset.prod_pow]
      refine Finset.prod_eq_one fun w hw => ?_
      obtain ⟨c, e⟩ := Finset.dvd_prod_of_mem n hw
      rw [e, pow_mul, hn w hw, one_pow]
  refine ⟨μ, ?_, hp, hN, fun w hw a ha => ?_⟩
  · refine continuous_of_continuousAt_one μ (tendsto_const_nhds.congr' ?_)
    filter_upwards [ho.mem_nhds (one_mem _)] with y hy
    rw [map_one]; exact (MonoidHom.mem_ker.1 hy).symm
  · rw [hμ a fun v hv => ha v (by rintro rfl; exact hv hw), hl]
    exact Finset.prod_eq_single w (fun v _ e => by rw [ha v e, map_one]) fun e => (e hw).elim
theorem grunwald (k : Fld) [NumberField k] (S : Finset (AutomorphicTensorProduct.Pl k)) (ω : ∀ w : AutomorphicTensorProduct.Pl k, Chr (ptV k w))
    (h : ∀ w ∈ S, Continuous (ω w) ∧ IsOfFinOrder (ω w)) : ∃ ξ : Hecke k, UH ξ ∧ IsOfFinOrder ξ.χ ∧ ∀ w ∈ S, lch ξ w = ω w := by
  obtain ⟨μ, hc, hp, ⟨N, N0, hN⟩, hμ⟩ := idele_char k S ω (fun w hw => ker_nhds (x := ptV k w) (ω := ω w) (h w hw).1) fun w hw => by
    obtain ⟨n, n0, e⟩ := isOfFinOrder_iff_pow_eq_one.1 (h w hw).2
    exact ⟨n, n0, fun b => DFunLike.congr_fun e b⟩
  have e1 : ∀ v y, evI v (AutomorphicRepresentationsGL.localIdeleEmbedding₂ (K := k) v y) = y := fun v y => Units.ext (AutomorphicRepresentationsGL.ev_update_self v 1 y.val)
  have e2 : ∀ v w y, w ≠ v → evI w (AutomorphicRepresentationsGL.localIdeleEmbedding₂ (K := k) v y) = 1 := fun v w y e => Units.ext (AutomorphicRepresentationsGL.ev_update_ne e 1 y.val)
  refine ⟨⟨μ, hc, hp⟩, fun a => ?_, isOfFinOrder_iff_pow_eq_one.2 ⟨N, N0, MonoidHom.ext hN⟩, fun w hw => MonoidHom.ext fun y => ?_⟩
  · refine Complex.norm_eq_one_of_pow_eq_one ?_ N0.ne'
    rw [← Units.val_pow_eq_pow_val]
    exact congrArg Units.val (hN a)
  · have e3 := hμ w hw (AutomorphicRepresentationsGL.localIdeleEmbedding₂ (K := k) w y) fun v hv => e2 w v y hv
    rw [e1] at e3
    exact ((((LocalCoefficients.habs k).2 ⟨μ, hc, hp⟩).2 w).2 y).trans e3
end LocalLanglandsTheory.Chars

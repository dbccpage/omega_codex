import Gln.Functoriality.SmallRank.GaloisRepresentations.GlobalLifts.Adequacy
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.SymmetricPowerProducts.InertialBlockPurity
import Gln.Reciprocity.RegularWeight.ClassFieldTheory.AlgebraicCharacters.PrescribedNorm
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace DeRhamReciprocity.F.KummerCharacterTameGenerator

variable {p : ℕ} [Fact p.Prime] {Q : Ideal Zb}

theorem kummer_character_ne_zero_of_tame_generator {K : Fld} [FiniteDimensional ℚ K] [Q.IsMaximal] (hp : (p : Zb) ∉ Q) {t : G → ℤ_[p]}
    (ht : WeilDeligneTheory.IsKum p Q t) {τ : G} (hτ : TameTaylorWilesSystems.GeneratesProLInertia p K Q τ) : t τ ≠ 0 := by
  have T : TotallyRealModularity.Kb.IsEquivariantInertiaCharacter K Q t := ⟨fun a x b _ => ht.add hp x.1 b, fun g _ a x => ht.conj hp g x.1, fun n =>
    (TotallyRealModularity.Kb.smz ht.cont n).imp fun N h => ⟨h.1, fun g _ b => by simpa [ht.one] using h.2 g b⟩⟩
  have ap : ∀ n : ℕ, ∀ g ∈ Ine Q ⊓ Gal K, ∃ i : ℤ, (p : ℤ_[p]) ^ n ∣ i * t τ - t g := fun n g hg => by
    obtain ⟨a, b, c⟩ := T.mq (Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ n})) (n := n) (by
      rw [← map_natCast (Ideal.Quotient.mk _), ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_span_singleton_self _) 1 _ fun _ => rfl
    obtain ⟨i, hi⟩ := hτ.2 _ _ a b c g hg
    refine ⟨i, Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 ?_)⟩
    simp only [← ofAdd_zsmul, one_mul] at hi
    simpa using hi
  intro z
  obtain ⟨σ, a, b⟩ := ht.ne K inferInstance
  refine b (PadicInt.ext_of_toZModPow.1 fun n => ?_)
  obtain ⟨i, w, hi⟩ := ap n σ a
  rw [z, mul_zero, zero_sub, neg_eq_iff_eq_neg] at hi
  rw [hi, map_zero, map_neg, map_mul, neg_eq_zero, map_pow, map_natCast, ← Nat.cast_pow,
    ZMod.natCast_self, zero_mul]

end KummerCharacterTameGenerator
end DeRhamReciprocity.F
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)
open IsNilpotent hiding pow_succ

noncomputable section
namespace DeRhamReciprocity.F
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
namespace LocalFrobeniusWeights

theorem upY_holds : UpY := by
  intro p _ ι M Q Y w hQ hpQ hYr hPur
  obtain ⟨N0, hMN0, hN0f, hN0⟩ := hPur
  haveI : Q.IsMaximal := hQ
  have := hN0f
  haveI : FiniteDimensional ℚ M := FiniteDimensional.of_injective
    (IntermediateField.inclusion hMN0).toLinearMap (IntermediateField.inclusion hMN0).injective
  set r : G → WeilDeligneTheory.Mat 2 (Ql p) := fun g => (gen Y g).val with hr
  have hom : ∀ a ∈ Gal M, ∀ b ∈ Gal M, r (a * b) = r a * r b := fun a ha b hb => by
    simp [r, gen, hYr.1 a ha b hb]
  have Y1 : Y 1 = 1 := by
    have := hYr.1 1 (one_mem _) 1 (one_mem _)
    rw [one_mul] at this
    simpa using this
  have r1 : r 1 = 1 := by
    simp [r, gen, Y1, Matrix.map_one (algebraMap (Ol p) (Ql p)) (map_zero _) (map_one _)]
  have hpow : ∀ g ∈ Gal M, ∀ k : ℕ, r (g ^ k) = r g ^ k := by
    intro g hg k
    induction k with
    | zero => simpa using r1
    | succ k ih => rw [pow_succ, hom _ (pow_mem hg k) _ hg, ih, pow_succ]
  have ginj : ∀ g, r g = 1 → Y g = 1 := fun g h => by
    ext i j
    have := congrFun (congrFun h i) j
    simp only [r, gen, Matrix.GeneralLinearGroup.map_apply] at this
    by_cases e : i = j <;> simpa [Matrix.one_apply, e] using this
  obtain ⟨V, F, t, hF, htT, hrw⟩ := WeilDeligneTheory.exists_isAttachedWeilDeligne (k := M) (P := Q) hpQ (r := r)
    (fun a ha b hb => hom a ha.2 b hb.2) r1 (hYr.2.mono fun g hg => hg.2)
  obtain ⟨N1, hN1f, hN1⟩ := V.smooth
  have := hN1f
  obtain ⟨z, hz0, hz⟩ := WeilDeligneTheory.central V.smooth
  obtain ⟨tk, htk⟩ := WeilDeligneTheory.exists_kummer_character₃ hpQ
  obtain ⟨c, c0, hc⟩ := htk.prop hpQ htT
  refine ⟨N0 ⊔ N1, hMN0.trans le_sup_left, inferInstance, ?_⟩
  intro K hK hKf φ τ hφ hτ
  have := hKf
  have hMK : M ≤ K := hMN0.trans (le_sup_left.trans hK)
  have hN1K : N1 ≤ K := le_sup_right.trans hK
  have hτII : τ ∈ WeilDeligneTheory.LocalInertiaGroup M Q := WeilDeligneTheory.inertia_le_of_le hMK hτ.1
  have hτN : τ ∈ Gal N1 := galMono hN1K hτ.1.2
  have eτ : r τ = exp (t τ • V.N) := InertiaWeilForm.eq_exp_smul_monodromy_of_mem_inertia hrw hN1 hτII hτN
  obtain ⟨f, fpos, hf⟩ := WeilDeligneTheory.exists_residueCard_eq_pow₃ hMK Q
  have hφW : φ ∈ WeilDeligneTheory.WW M Q := WeilDeligneTheory.weilGroup_le_of_le hMK (WeilDeligneTheory.mem_weilGroup_of_isFrob hφ)
  have dφ : WeilDeligneTheory.deg M Q φ = f := by rw [WeilDeligneTheory.deg_sub hMK hf (WeilDeligneTheory.mem_weilGroup_of_isFrob hφ), WeilDeligneTheory.deg_frob hφ, mul_one]
  have unip : IsNilpotent ((gen Y τ).val - 1) := by
    change IsNilpotent (r τ - 1); rw [eτ]; exact isNilpotent_exp_sub_one (V.nil.smul _)
  have tameR : (gen Y φ).val * (gen Y τ).val = (gen Y τ).val ^ GaloisComparison.qq K Q * (gen Y φ).val := by
    change r φ * r τ = r τ ^ GaloisComparison.qq K Q * r φ
    rw [hf]; exact InertiaWeilForm.tame hF hrw hN1 hφW dφ hτII hτN
  have nz : (gen Y τ).val ≠ 1 → InertiaImageInfinite M Q Y := by
    intro hne N hN
    have := hN
    obtain ⟨m, m0, hm⟩ := WeilDeligneTheory.exists_pow_Gal N τ
    refine ⟨τ ^ m, ⟨⟨pow_mem hτ.1.1 m, pow_mem hτII.2 m⟩, hm⟩, fun h1 => hne ?_⟩
    have h2 : r (τ ^ m) = 1 := by
      simp [r, gen, h1, Matrix.map_one (algebraMap (Ol p) (Ql p)) (map_zero _) (map_one _)]
    rw [hpow τ hτII.2 m] at h2
    exact WeilDeligneTheory.unip_fin unip m0.ne' h2
  have nnz : (gen Y τ).val = 1 → ¬ InertiaImageInfinite M Q Y := by
    intro h1 hNZ
    have ht0 : t τ ≠ 0 := by
      rw [hc τ hτII]; exact mul_ne_zero c0 (WeilDeligneTheory.iQ_ne_zero (KummerCharacterTameGenerator.kummer_character_ne_zero_of_tame_generator hpQ htk hτ))
    have hN0' : t τ • V.N = 0 :=
      WeilDeligneTheory.exp_inj (V.nil.smul _) IsNilpotent.zero (by rw [← eτ, exp_zero]; exact h1)
    have hV0 : V.N = 0 := (smul_eq_zero.1 hN0').resolve_left ht0
    obtain ⟨g, ⟨⟨hgI, hgM⟩, hgK⟩, hg⟩ := hNZ K hKf
    apply hg
    have eg := InertiaWeilForm.eq_exp_smul_monodromy_of_mem_inertia hrw hN1 (⟨hgI, hgM⟩ : g ∈ WeilDeligneTheory.LocalInertiaGroup M Q) (galMono hN1K hgK)
    rw [hV0, smul_zero, exp_zero] at eg
    exact ginj g eg
  obtain ⟨φ0, hφ0⟩ := WeilDeligneTheory.ex_frob N0 Q
  obtain ⟨f0, f00, hf0⟩ := WeilDeligneTheory.exists_residueCard_eq_pow₃ hMN0 Q
  have hφ0W : φ0 ∈ WeilDeligneTheory.WW M Q := WeilDeligneTheory.weilGroup_le_of_le hMN0 (WeilDeligneTheory.mem_weilGroup_of_isFrob hφ0)
  have dφ0 : WeilDeligneTheory.deg M Q φ0 = f0 := by
    rw [WeilDeligneTheory.deg_sub hMN0 hf0 (WeilDeligneTheory.mem_weilGroup_of_isFrob hφ0), WeilDeligneTheory.deg_frob hφ0, mul_one]
  obtain ⟨m, m0, hmpow⟩ := InertiaWeilForm.exists_pow_mul_degree_eq hN1 hz0 hz (w1 := ⟨φ, hφW⟩) (w2 := ⟨φ0, hφ0W⟩) dφ dφ0
  have cp : ∀ (x : WeilDeligneTheory.WW M Q) (d : ℕ), 0 < d → WeilDeligneTheory.deg M Q x = d → (r x).charpoly = (V.ρ x).charpoly := by
    intro x d d0 hd
    obtain ⟨s, hs⟩ := InertiaWeilForm.w_form hF hrw x
    rw [hs]
    refine ExponentialCharpolyNorm.charpoly_exp V.nil ?_ ?_ (V.rel x) s
    · rw [hd, zpow_natCast]
      exact_mod_cast (Nat.one_lt_pow d0.ne' (WeilDeligneTheory.one_lt_residueCard₁₃ M Q)).ne'
    · exact zpow_ne_zero _ WeilDeligneTheory.residueCard_cast_ne_zero₆
  refine ⟨unip, tameR, nz, fun α hα => ?_⟩
  have hα' : (V.ρ ⟨φ, hφW⟩).charpoly.IsRoot α := by rw [← cp _ f fpos dφ]; exact hα
  obtain ⟨β, hβ, hαβ⟩ := ExponentialCharpolyNorm.root_pow (Nat.mul_pos m0 fpos) hmpow hα'
  have hβ' : (gen Y φ0).val.charpoly.IsRoot β := by
    change (r (⟨φ0, hφ0W⟩ : WeilDeligneTheory.WW M Q)).charpoly.IsRoot β
    rw [cp ⟨φ0, hφ0W⟩ f0 f00 dφ0]; exact hβ
  obtain ⟨i, hi1, hi2, hi3⟩ := hN0 φ0 hφ0 β hβ'
  refine ⟨i, hi1, ?_, fun h1 => hi3 (nnz h1)⟩
  exact ExponentialCharpolyNorm.norm_transfer (α := ι α) (β := ι β) m0 f00 (by rw [← map_pow, ← map_pow, hαβ]) hi2 hf0 hf

end LocalFrobeniusWeights
end DeRhamReciprocity.F
end
end

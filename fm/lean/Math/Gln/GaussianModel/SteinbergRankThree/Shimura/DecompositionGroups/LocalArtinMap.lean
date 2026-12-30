import Gln.GaussianModel.SteinbergRankThree.Shimura.DecompositionGroups.CompatiblePrimes
import Gln.GaussianModel.SteinbergRankThree.Shimura.DecompositionGroups.Support

noncomputable section
namespace SteinbergRankThree.Decomposition
open GaussianFoundations GaussianFoundations.Motives NumberField
open GaussianFoundations.Ideles (Place pnorm pos)

variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F] {p : ℕ} [hp : Fact p.Prime] {Z : Flow} {H : Subgroup Z} {c : Ideles.Class F}

theorem mem_completion_padic {j : F →+* ℚ_[p]} : c ∈ completion (padicPlace j) ↔ ∃ x, padicIdele j x = c :=
  (Units.mapEquiv (padicEquiv j).symm.toMulEquiv).surjective.exists

theorem norm_eq_exp (j : F →+* ℚ_[p]) (x : ℚ_[p]ˣ) : ‖x.1‖ = (Real.exp (pos (padicIdele j x : Ideles.Class F)))⁻¹ := by
  rw [← Real.exp_neg, ← Ideles.inorm_eq_exp, inorm_padicIdele]

theorem padicPlace_rat {v : Place ℚ} (m : (p : 𝓞 ℚ) ∈ v.asIdeal) : padicPlace (Rat.castHom ℚ_[p]) = v :=
  IsDedekindDomain.HeightOneSpectrum.ext <| (padicPlace _).isMaximal.eq_of_le v.isPrime.ne_top fun a k => by
    obtain ⟨n, rfl⟩ := Rat.ringOfIntegersEquiv.symm.surjective a
    obtain ⟨n, rfl⟩ : (p : ℤ) ∣ n := by simpa [Padic.norm_intCast_lt_one_iff] using ((padicPlace_eq_iff _).1 rfl _).1 k
    simpa using v.asIdeal.mul_mem_right (n : 𝓞 ℚ) m

theorem Decomposes.exists_val {A : Artin Z ℚ} (h : Decomposes A p H) (top : A.group = ⊤) (closed : IsClosed (H : Set Z)) :
    ∃ val : H →ₜ* ℚ_[p]ˣ, Function.Surjective val ∧ ∀ z, (z.1, (padicIdele (Rat.castHom _) (val z) : Ideles.Class ℚ)) ∈ A.rel := by
  let ι : ℚ_[p]ˣ →* Ideles.Class ℚ := (QuotientGroup.mk' _).comp (padicIdele (Rat.castHom _))
  have emb : Topology.IsClosedEmbedding ι := isClosedEmbedding_padicIdele _
  have le : H ≤ A.group := top ▸ le_top
  let f : H →ₜ* Ideles.Class ℚ := (hom A).comp ⟨Subgroup.inclusion le, continuous_inclusion le⟩
  have r z : (z.1, f z) ∈ A.rel := hom_mem A ⟨z, _⟩
  have (z : H) : ∃ x, ι x = f z := mem_completion_padic.1 (padicPlace_rat h.mem_prime ▸ h.mem_completion z.2 (r z))
  choose v e using this
  let val : H →ₜ* ℚ_[p]ˣ := ⟨.mk' v fun z w => emb.injective (by simp only [map_mul, e]), emb.continuous_iff.2 (f.2.congr fun z => (e z).symm)⟩
  have norm z : ‖(val z).1‖ = (Real.exp (Z.pos z))⁻¹ := by rw [A.pos_eq (r z), ← e]; exact norm_eq_exp ..
  have unit (x : ℚ_[p]ˣ) (one : ‖x.1‖ = 1) : ∃ z, val z = x := by
    have cl : IsClosed (f.1.range : Set (Ideles.Class ℚ)) := (isProperMap_of_comp_of_t2 (g := pos) f.2 Ideles.continuous_pos (by
      convert Z.isProperMap_pos.comp closed.isProperMap_subtypeVal; exact funext fun z => (A.pos_eq (r z)).symm)).isClosed_range
    have zero : pos (ι x) = 0 := Real.exp_eq_one_iff _ |>.1 (inv_eq_one.1 ((norm_eq_exp _ x).symm.trans one))
    by_contra no
    obtain ⟨χ, triv, ne⟩ := exists_separating cl zero fun ⟨z, k⟩ => no ⟨z, emb.injective ((e z).trans k)⟩
    obtain ⟨w, m, u⟩ := h.inertia top fun z m c k => triv c ⟨⟨z, m⟩, A.unique (r _) k⟩
    exact ne (u _ (padicPlace_rat m ▸ mem_completion_padic.2 ⟨x, rfl⟩) zero)
  refine ⟨val, fun x => ?_, fun z => show (z.1, ι (v z)) ∈ _ from e z ▸ r z⟩
  obtain ⟨θ, m, l⟩ := h.length.mem
  obtain ⟨z, k⟩ := unit (x / val ⟨θ, m⟩ ^ x.1.valuation) (by
    rw [Units.val_div_eq_div_val, norm_div, div_eq_one_iff_eq (Units.norm_pos _).ne', Units.val_zpow_eq_zpow_val, norm_zpow, norm, l,
      Real.exp_log (mod_cast hp.out.pos), Padic.norm_eq_zpow_neg_valuation x.ne_zero, inv_zpow'])
  exact ⟨z * ⟨θ, m⟩ ^ x.1.valuation, by rw [map_mul, k, map_zpow, div_mul_cancel]⟩

variable {W : Weil Z} (h : ∀ {F : Type} [Field F] [NumberField F] (i : F →+* Qbar), Decomposes (W.artin i) p H)
include h

omit hp in
theorem prime_comp (i : F →+* Qbar) (f : K →+* F) : (h (i.comp f)).prime = primeUnder f (h i).prime := by
  obtain ⟨z, m, c, r, q⟩ := (h i).exists_gt 0
  refine (h _).prime_eq m (W.norm f r) (by simpa) ?_
  obtain ⟨x, rfl⟩ := (h i).mem_completion m r
  obtain ⟨y, e, -⟩ := ideleNorm_atFin f _ x
  exact ⟨y, ((classNorm_mk f _).trans (congrArg _ e)).symm⟩

omit hp in
theorem prime_conj (i : F →+* Qbar) (g : H) : (h ((W.gal g : Qbar →+* Qbar).comp i)).prime = (h i).prime :=
  let ⟨_, m, _, r, q⟩ := (h i).exists_gt 0
  (h _).prime_eq (mul_mem (mul_mem g.2 m) (inv_mem g.2)) (W.conj g.1 r) q ((h i).mem_completion m r)

theorem nonempty_local (closed : IsClosed (H : Set Z)) : Nonempty (W.Local p H) := by
  obtain ⟨e, prime⟩ := exists_emb (p := p) (fun i => (h i).prime) (h _).mem_prime (prime_comp h)
  obtain ⟨val, onto, r⟩ := (h (Rat.castHom _)).exists_val (eq_top_iff.2 fun z _ => W.mem_group.2 fun a => by simp) closed
  refine ⟨e, val, onto, fun z => by rw [norm_eq_exp (Rat.castHom _), ← Artin.pos_eq _ (r z)]; rfl, fun {F _ _ i j} k z => ?_⟩
  have same : padicPlace j = (h i).prime := (padicPlace_eq_iff j).2 fun a => by rw [prime, k, norm_algebraMap']
  obtain ⟨c, s⟩ := (W.artin i).mem_group.1 <| (W.mem_group (z := z)).2 fun a => e.injective <|
    (emb_unique j (e.comp ((W.gal z : Qbar →+* Qbar).comp i)) (fun a => by rw [same, ← prime_conj h i z]; exact prime _ a) a).trans (k a).symm
  obtain ⟨x, rfl⟩ := (mem_completion_padic (j := j)).1 (same ▸ (h i).mem_completion z.2 s)
  have := W.norm (Rat.castHom F) s
  rw [classNorm_mk, ideleNorm_padicIdele, Subsingleton.elim (i.comp _) (Rat.castHom _), Subsingleton.elim (j.comp _) (Rat.castHom _)] at this
  rwa [(isClosedEmbedding_padicIdele _).injective (Artin.unique _ (r z) this)]

end SteinbergRankThree.Decomposition

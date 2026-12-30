import Gln.GaussianModel.Foundations.Motives.Readings.Splitting.GradedLimits

noncomputable section
namespace GaussianFoundations.Motives.Split
open Filter Topology ProbabilityTheory GaussianFoundations.Flag
variable {L L' : Lin} [World L] [World L'] {ℓ : ℕ} {I I' : Type}

def restrict (R : SitedCharts L ℓ I') (e : I ↪ I') : SitedCharts L ℓ I where
  gate := R.gate.comp (pushHom e)
  q c := R.q (c.embDomain e)
  neutral_q _ := R.neutral_q _
  law_q c := by rw [R.law_q, Finsupp.sum_embDomain]
  pair_q c c' := by simp [R.pair_q, Finsupp.sum_embDomain]
  gate_q {γ _ _} r := by
    simp only [Finsupp.embDomain_eq_mapDomain]; exact R.gate_q ((moves_push e (gateOn_univ_of_gate γ)).relates e.injective.injOn le_top le_top r)
  site := e.trans R.site
  on_q c := by simpa [Set.image_image] using R.on_q (c.embDomain e)
  on_gate g := by simpa [Set.image_image, pushHom] using R.on_gate (moves_push e g).gateOn_image

def transport (R : SitedCharts L ℓ I) (φ : Emb L L') (u : I ↪ Site) (o : ∀ {ι : Type} [Finite ι] {T} {X : L.Sub ι}, On (R.site '' T) X → On (u '' T) (φ X))
    (n : ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, Neutral X → Neutral (φ X)) : SitedCharts L' ℓ I where
  gate := toAut ((φ.onEnd Unit).toMonoidHom.comp (ofAut.comp R.gate)) fun γ => by have := n (R.gate γ).2.1; rwa [Hom.map_graph] at this
  q c := (R.q c).map (.ofEmb φ)
  neutral_q c t := n (R.neutral_q c t)
  law_q c := ((Map.isEmb_ofEmb φ).law _).trans (R.law_q c)
  pair_q c c' := ((Map.isEmb_ofEmb φ).pair ..).trans (R.pair_q c c')
  gate_q r := Flag.ext fun t => φ.map_image.symm.trans congr(φ ($(R.gate_q r) t))
  site := u
  on_q c t := o (R.on_q c t)
  on_gate g := by have := o (R.on_gate g); rwa [Hom.map_graph] at this

theorem exists_limit {J : Type} {𝒰 : Ultrafilter J} {L : J → Lin} {a : J → ℝ} [∀ n, World (L n)] [Countable I] [NeZero ℓ] (Λ : EquivariantLimit 𝒰 L a L')
    (R : ∀ n, SitedCharts (L n) ℓ I) : Nonempty (SitedCharts L' ℓ I) := by
  obtain ⟨u, inj, -⟩ := Site.exists_new I Set.countable_empty
  have ex n : ∃ R : SitedCharts (L n) ℓ I, R.site = ⟨u, inj⟩ := by
    obtain ⟨g, e⟩ := Site.exists_perm (u := (R n).site) (v := u) (by simp [inj.eq_iff])
    exact ⟨transport (R n) (perm g) ⟨u, inj⟩ (fun h => by simpa [Set.image_image, e] using On.image h g) (neutral_perm g).2, rfl⟩
  choose R e using ex
  obtain ⟨τ, g⟩ := exists_hom Λ (fun n => (R n).gate) (by simp) fun γ =>
    ⟨u '' .univ, Set.countable_univ.image _, fun n => by simpa [e] using (R n).on_gate (gateOn_univ_of_gate γ)⟩
  choose q U t law n o using fun c : I →₀ ℝ => exists_tends_of_law Λ (y := fun n => (R n).q c) (S := u '' c.support)
    (memLp_id_gaussianReal (μ := 0) (v := (c.sum fun _ a => a ^ 2).toNNReal) 2) (by simp [Charts.law_q]) ((Set.to_countable _).image _)
    (fun n => by simpa [e] using (R n).on_q c) fun n => (R n).neutral_q c
  exact ⟨⟨τ, q, n, law, fun c c' => tendsto_nhds_unique ((t c).pair (t c') (U c) (U c')) (by simp [Charts.pair_q]),
    fun r => smul_eq_of_tends (g _) (t _) (t _) (U _) (U _) (by simp [Charts.gate_q _ r])⟩, ⟨u, inj⟩, o,
    fun k => Λ.on_of_to (g _) fun n => e n ▸ (R n).on_gate k⟩

theorem hasReadings [h : Readings.HasEntropy] (k : ∀ (ℓ) [Fact (1 < ℓ)] (I : Type) [Countable I] [Infinite I], Nonempty (SitedCharts L ℓ I)) : HasReadings L :=
  ⟨fun ℓ _ I _ _ => (k ℓ I).elim fun R => ⟨R, h.out R⟩⟩

end GaussianFoundations.Motives.Split

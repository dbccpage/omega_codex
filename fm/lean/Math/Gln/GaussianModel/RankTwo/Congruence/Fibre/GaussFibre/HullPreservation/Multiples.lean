import Gln.GaussianModel.RankTwo.Congruence.Fibre.GaussFibre.HullPreservation.HullComparison

namespace RankTwoForms.Congruence.Fibre
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Component Heights Heights.Complete Keeps
variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {𝓢 : Surface K P} {X : Frame K P} {S M : K.Mod Unit} {Z : Samp K P} {m : Level} {b η θ Λ v t : ℝ}

theorem Between.hull_mul_le (h : Between 𝓢 X m b 0 η M) (x : X.Valid) (c : Chart S) (i : M ≤ S) (s : S ≤ X.lat) (rank : ∀ z, Z.rank z = v) (v0 : 0 < v)
    (p : 0 ≤ θ) (l : 0 ≤ Λ)
    (bound : ∀ V : Space K P, V.Valid → V.toSample₂ = Z → Disjoint V.sites X.sites → Lies V.sitesᶜ M → (V • X).hull 𝓢 (b + θ) Λ (V.lat * M) ≤ t) :
    θ * (c.fibre X.kernel M * Z.map red).hull 𝓢.g (Λ * X.κ) ≤ (t + Λ * η) * (X.κ * (v * X.rank)) := by
  obtain ⟨⟨T, tc, o⟩, U, uc, y⟩ := And.intro c.exists_sits (exists_lies M)
  obtain ⟨V, w, off, rfl, rfl⟩ := Space.exists_off rank v0 ((tc.union uc).union x.countable)
  simp only [Set.disjoint_union_left] at off
  have dj := off.2.symm
  replace o := o.mono off.1.1.subset_compl_right
  replace y := Lies.mono y off.1.2.subset_compl_right
  have a (z) := On.compl (x.kernel_on z) dj
  let d : Chart V.lat := ⟨1, V.source, act_one _⟩
  have o' : d.Sits V.sites := ⟨Class.HasMap.one, w.source_on⟩
  have := x.hasLim; have := w.hasLim; have := x.κ_pos; have := x.rank_pos; have := h.within
  have := w.lies; have := Lies.compl x.lies dj; have := o.lies; have := o.E; have := o'.E
  have lat : (V • X).lat = V.lat * X.lat := Space.lat_mul w x.1 dj
  have coords : Lies V.sitesᶜ (ValuedField.lat c.E ⊓ c.φ.submodulePreimage M) := Class.inf _ (lies_lat.2 o.E) (Lies.lies_submodulePreimage y o.φ)
  have small : excess 𝓢.g (V • X).1 (twist b (V • X).lat) (V.lat * M) ≤ η := by
    have e := 𝓢.g.lenShare_smul_vanish (A' := V.kernel) a (by simpa using w.kernel_on) V.lat M (twist b X.lat) (fun _ => 0)
    simp only [← mul_eq_smul, span_lat, w.rank_eq, Weight.const_mul, Lin.Sub.pow_unit, sup_comm (X.kernel _), Weight.lenShare, vanish, twist_zero,
      mul_twist, ← lat] at e
    exact ((congrArg (· / (V.rank * X.rank)) e).trans (mul_div_mul_left _ _ v0.ne')).trans_le (h.excess_twist_le x)
  have H := hull_leads_le 𝓢 (x.smul w dj) (Chart.mul o' o) (M := V.lat * M) (by gcongr) (by rw [lat]; gcongr) (by rw [lat]; gcongr) b θ Λ
  have := (x.smul w dj).unit_pos
  grw [small, bound V w rfl dj y] at H
  refine le_trans (mul_le_mul_of_nonneg_left ?_ p) H
  rw [show V.toSample₂ = d.plain V.kernel by simp [Chart.plain, d, Space.toSample₂]; unfold Chart.ker; simp, ← d.fibre_self, mul_comm (c.fibre ..), Chart.fibre, d.leads_self,
    Chart.fibre, sampledSystem_mul (A := d.kernel _) (A' := c.kernel _) (N' := c.leads M) (red.on o'.E) (red.on <| o'.ker <| w.kernel_on ·) (Lies.fib coords)
      (red.on <| o.ker <| a ·), Samp.hull_sampled ..]
  refine 𝓢.g.hull_mono le_rfl ?_ fun z => ?_
  · rw [← fib_lat, Chart.leads, ← fib_mul (lat_le_ball d.E) (inf_le_of_left_le (b := c.φ.submodulePreimage M) (lat_le_ball c.E)), Chart.leads]
    refine fib.mono (le_inf ?_ (act_le_iff.1 ?_))
    · rw [Chart.mul_E, ← lat_mul_lat]; gcongr; exact inf_le_left
    rw [Chart.mul_φ, Chart.act_mul_mul o' o, d.act, c.act_coords i]
  exact (red.mono ((Chart.ker_mul o' o w.kernel_on a z).trans_le inf_le_right)).trans (red.map_sup_of_indep ⟨_, o'.ker (w.kernel_on z), o.ker (a z)⟩).le

end RankTwoForms.Congruence.Fibre

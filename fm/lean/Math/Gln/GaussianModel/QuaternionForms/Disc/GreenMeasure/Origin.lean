import Gln.GaussianModel.QuaternionForms.Disc.GreenMeasure.Measure

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory Green
open scoped ENNReal PowerSeries

variable {F E E' D R R' κ : Type} [VField F] [VComplete F] [VField E] [VField E'] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D]
  [NRing R] [NRing R'] {c : Const F →ᵣ R} {e : Const F →ᵣ 𝒪 E} {S : Scaling F D} (Δ : Disc S) {B C P Q : Profile D} {σ : D} {s r : ℝ} {a : Pair F}
  {x y : Point e}

theorem Green.basis_of_span [Fintype κ] {I : RIdeal (𝒪 E)⟦X⟧} {p : κ → 𝒪 E} {b} (i : ∀ j, p j * p j = p j) (m : ∀ j, b j * PowerSeries.C (p j) = b j)
    (h : (comb b).range ⊔ sub I = ⊤) (k : SRk ⊤ I = ∑ j, .ofReal ‖(p j : E)‖) : IsBasisMod PowerSeries.C I p b := by
  have o r : comb b (p * r) = comb b r := by simp [comb_apply, ← mul_assoc, m]
  let Z : Submodule (𝒪 E)ᵐᵒᵖ (κ → 𝒪 E) := .pi univ fun j => img (p j)
  have z r : p * r ∈ Z := by simp [Z]
  have e : Z.map (comb b) = (comb b).range := LinearMap.map_le_range.antisymm fun _ ⟨r, e⟩ => ⟨_, z r, (o r).trans e⟩
  have t := Rk.map_add_comap (comb b) (bot_le (a := (sub I).comap _)) Z
  rw [← Gauge.sup_self, e, h, ← sub_top, ← along_eq, k, show Rk Z ⊥ = ∑ j, .ofReal ‖(p j : E)‖ by rw [← Submodule.pi_univ_bot, Rk.pi]; simp] at t
  refine ⟨i, m, fun f => ?_, fun r m => congrFun (saturated_bot_pi ((ENNReal.add_right_inj (by simp)).1 (t.trans (add_zero _).symm)) ⟨z r, show comb b _ ∈ I from (o r).symm ▸ m⟩)⟩
  obtain ⟨_, ⟨r, rfl⟩, g, m, rfl⟩ := Submodule.mem_sup.1 (h.ge (Submodule.mem_top (x := f)))
  exact ⟨r, by simpa [comb_apply] using m⟩

namespace Disc

theorem G_origin_right (h : y.depth = ∞) : Δ.G P x y = .ofReal P.mass * x.depth := by
  by_cases d : x.depth = 0
  · rw [G_of_depth Δ (.inl d), d, mul_zero]
  have i : (Point.id F).depth ≠ 0 := by simp [Point.depth]
  have o : (Δ.residue.origin (𝒪.ofConst F)).depth ≠ 0 := by rw [ConstResidue.depth_origin]; simp
  have le : lower Δ P (.id F) (Δ.residue.origin _) ≤ .ofReal P.mass := (lower_le Δ).2 fun Q l f k => (len_le_mass_of_spans Δ k).trans (by gcongr; exact l.le)
  rw [(spec Δ d (h ▸ ENNReal.top_ne_zero)).2, ← le.antisymm, mul_comm]
  · simp only [Green.lower, pair_origin Δ h, x.hom.len_depth (.inl d), ENNReal.mul_iSup, atO]
  refine P.lintegral_haar ▸ le_of_inside continuous_id fun Q l => ?_
  obtain ⟨A, l, m⟩ := l.exists_between
  obtain ⟨f, -, k⟩ := Δ.exists_eqn l ()
  exact Q.lintegral_haar.trans_le ((mass_le_len_of_vanishes Δ k.vanishes (Δ.within_of_spans k.spans m i o
    ((spec Δ i o).2 P ▸ ne_top_of_le_ne_top (by simp) le))).trans (le_lower Δ k.spans m))

theorem G_origin_left (h : x.depth = ∞) : Δ.G P x y = .ofReal P.adj.mass * y.depth := Δ.G_adj.symm.trans (Δ.G_origin_right h)

theorem green_origin (h : y.depth = ∞) (k : x.depth ≠ ∞) : Δ.green x y = x.depth • haar D :=
  (tame Δ).ext (tame_of_finite.smul k) fun P => (Δ.G_origin_right h).trans (by simp [P.lintegral_haar, mul_comm])

theorem _root_.QuaternionForms.Green.red_eq : Green.red Δ P = Δ.order P.mass := by
  have o : (Δ.residue.origin (𝒪.ofConst F)).depth = ∞ := Δ.residue.depth_origin
  have i : (Point.id F).depth = 1 := NHom.depth_id
  have le Q (l : P ⋐ Q) : Δ.order Q.mass ≤ Green.red Δ P := by
    obtain ⟨A, l, m⟩ := l.exists_between
    obtain ⟨z, h⟩ := (series_origin Δ).and (far_apart Δ.frames)
    obtain ⟨f, p, k⟩ := Δ.exists_eqn l z
    obtain ⟨h, p⟩ := h f p
    have w := Δ.within_of_spans k.spans m (i ▸ one_ne_zero) (o ▸ ENNReal.top_ne_zero)
    rw [Δ.G_origin_right o, i] at w
    exact (Δ.order_le_img (a := atO Δ f) (NHom.apart _ (Δ.apart_frame p)) (by simpa [atO] using w)).trans (h ▸ img_le.2 (k.vanishes.mem_ker p _))
  obtain ⟨m, p, b, -, B⟩ := exists_basis Δ.toPreDisc P
  have le : Δ.order P.mass ≤ Green.red Δ P := le_of_rk (basis_red Δ (B F _ _ (o ▸ ENNReal.top_ne_zero))) <| bot_unique <| ENNReal.le_of_forall_pos_le_add fun ε p _ => by
    obtain ⟨Q, l, m⟩ := P.exists_mass_outside (a := P.mass + ε) (by simpa)
    refine (SRk.anti_right (le Q l)).trans ?_
    simp [Δ.rk_order]; linarith
  obtain ⟨f, m, -, e, d⟩ := Δ.exists_order_eq P.mass
  obtain ⟨q, -, -, h⟩ := QuaternionForms.exists_division d apart_unit
  have t := SRk.add_of_le le_top le
  rw [rk_red, ← Δ.order_of_nonpos le_rfl, Δ.rk_order le_rfl, sub_zero] at t
  exact (le_of_rk (e ▸ h.toIsBasisMod) ((ENNReal.add_right_inj (by simp)).1 (t.trans (add_zero _).symm))).antisymm le

theorem ker_origin : Δ.ker P (Δ.residue.origin c) = Δ.orderOver c P.mass := by rw [ker_eq_push, red_eq]; rfl

theorem constReduction (P) : ConstReduction (Δ.K P) :=
  (exists_generator Δ.toPreDisc P (.id F)).imp fun _ h => ⟨by simpa using h.2.symm, fun _ => Δ.residue _⟩

theorem covering [VComplete E] (f : B.Fits C P) (h : .ofReal s ≤ Δ.G C x y) : Δ.ker P y ≤ Δ.ker B x ⊔ deep s :=
  Δ.ker_le_sup_deep_of_vanishes f fun _ k => le_trans (by simp) ((EReal.coe_ennreal_le_coe_ennreal_iff.2 h).trans (Δ.G_le_v k))

theorem exists_X_pow_mem (P : Profile D) (s : ℝ) : ∃ m, PowerSeries.X ^ m ∈ Δ.K P ⊔ deep s := by
  obtain ⟨β, n⟩ := (Profile.thin_ne_zero (1 : D)).exists
  obtain ⟨Q, f⟩ := P.exists_fitsInside (s • β.mass⁻¹ • β)
  refine (Δ.exists_X_pow_mem_origin (c := 𝒪.ofConst F) Q).imp fun m h => Δ.ker_id ▸ Δ.covering f.fits ?_ h
  rw [G_smul, Δ.G_origin_right Δ.residue.depth_origin]; simp [Point.depth, n]

theorem isBasisMod_ker [VComplete E] [Fintype κ] {p : κ → Const F} {b : κ → (Const F)⟦X⟧} (h : IsBasisMod PowerSeries.C (Δ.order P.mass) p b) (d : x.depth ≠ 0) :
    IsBasisMod PowerSeries.C (Δ.ker P x) (fun i => e (p i)) fun i => e.series (b i) := by
  refine basis_of_span (by simp [← map_mul, h.idem]) (fun i => by simpa using congrArg e.series (h.mul i)) ?_ ?_
  · obtain ⟨m, q, β, -, B⟩ := exists_basis Δ.toPreDisc P
    have B₁ := B F _ (.id F) (by simp [Point.depth])
    have B₀ := basis_red Δ (B F _ _ (by rw [ConstResidue.depth_origin]; simp))
    have B := B E e x d
    have small φ (m : φ ∈ Δ.order P.mass) : B.rem (e.series φ) ∈ rad (⊤ : Submodule (𝒪 E)ᵐᵒᵖ _) := mem_rad_top_pi.2 fun i => by
      have j {R} [NRing R] {c : Const F →ᵣ R} (x : Point c) {q' β'} (k : IsBasisMod PowerSeries.C (Δ.ker P x) q' β') (l : ∀ i, c (q i) = q' i)
          (n : ∀ i, c.series (β i) = β' i) : k.rem (c.series φ) i = x (B₁.rem ((𝒪.ofConst F).series φ) i) := by
        simpa using B₁.rem_map k x.hom.toRingHom x.hom.series.toRingHom (by simp) (fun f m => RIdeal.mem_push (φ := x.hom.series) (by simpa using m))
          (by simpa) (by simpa) ((𝒪.ofConst F).series φ) i
      have o := j _ B₀ (by simp) (by simp)
      rw [NHom.series_id, B₀.rem_eq_zero.2 (red_eq Δ ▸ m)] at o
      rw [j x B (by simp) (by simp), x.hom.rks_zero_depth d, ← Δ.residue.rank_red]; exact (congrArg norm o.symm).trans (by simp)
    have : (comb fun i => e.series (β i)).range ≤ (comb fun i => e.series (b i)).range ⊔ sub (Δ.ker P x) := nakayama (Submodule.fg_range _) <| by
      rintro _ ⟨r, rfl⟩
      rw [show comb (fun i => e.series (β i)) r = ∑ j, MulOpposite.op (r j) • e.series (β j) by simp [comb_apply, op_smul]]
      refine sum_mem fun j _ => Submodule.smul_mem _ _ ?_
      rw [← Submodule.map_top, ← map_rad]
      convert Submodule.add_mem_sup (Submodule.mem_map_of_mem (f := comb fun i => e.series (β i)) (small _ (h.sub_rem (β j))))
        (Submodule.add_mem_sup (LinearMap.mem_range_self (comb fun i => e.series (b i)) fun i => e (h.rem (β j) i))
          (mem_sub.2 (B.sub_rem (e.series (β j - ∑ i, b i * .C (h.rem (β j) i)))))) using 1
      rw [add_left_comm, comb_apply, comb_apply, add_sub_cancel]; simp
    exact top_unique fun f _ => add_sub_cancel _ f ▸ add_mem (this ⟨B.rem f, rfl⟩) (Submodule.mem_sup_right (mem_sub.2 (B.sub_rem f)))
  · have := rk_basis h
    rw [← Δ.order_of_nonpos le_rfl, Δ.rk_order le_rfl] at this
    rw [← Δ.ker_zero x, Δ.rk_ker d]; simpa using this

end Disc
end QuaternionForms

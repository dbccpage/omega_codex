import Gln.GaussianModel.Foundations.Nullstellensatz.Symmetry.Classical
import Gln.GaussianModel.Foundations.Nullstellensatz.Symmetry.Grading
import Gln.GaussianModel.Foundations.Nullstellensatz.Symmetry.MaximaOrbit
import Gln.GaussianModel.Foundations.Nullstellensatz.Shadow.Defs
import Gln.GaussianModel.Foundations.Statement.Nullstellensatz.GaloisSymmetry
import Gln.GaussianModel.Foundations.Galois.CompactGaloisGroups.Main

noncomputable section
namespace GaussianFoundations.Nullstellensatz
open Galois MeasureTheory _root_.GaussianFoundations.Flag Set
open scoped RealInnerProductSpace

namespace Symmetry
variable {K L Ω : Lin} [Tensor K] [Complete K] [Tensor L] [Complete L] [Tensor Ω] [Complete Ω] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {M : MatrixGroup G} {P : Spins} {β : ℝ} {ξ : M.E}
  {i : SitedFieldEmbedding K L} {γ : Galois.Action G L} {u : Label L G} {C : RankOneConstantFlag K}

theorem Ψ_eq (μ : Measure G) [IsProbabilityMeasure μ] : Ψ M β μ ξ = (gaussianOrbitIntegral M μ β ξ).log + β * ‖(1 : M.E)‖ ^ 2 := by
  have e g : 2 * (β * ⟪ξ, M g⟫) = -β * ‖ξ - M g‖ ^ 2 + β * (‖ξ‖ ^ 2 + ‖(1 : M.E)‖ ^ 2) := by rw [norm_sub_sq_real, M.norm_apply]; ring
  simp only [Ψ, e, Real.exp_add, integral_mul_const]
  rw [← gaussianOrbitIntegral, Real.log_mul (gaussianOrbitIntegral_pos M μ).ne' (by simp), Real.log_exp]; ring

theorem transfer (j : SitedFieldEmbedding L Ω) {ρ C : RankOneConstantFlag L} (h : IsState (P.sites {0}) ρ) :
    IsState (P.sites {0}) (img j.toEmb ρ) ∧ P.Φ 2 (img j.toEmb C) (img j.toEmb ρ) = P.Φ 2 C ρ :=
  have e := Map.isEmb_ofEmb (ι := Unit) j.toEmb
  ⟨⟨fun t => j.on (h.on t), IsWeight.map h.bounded _, (e.mean ρ).trans h.mean⟩, by
    simp only [Spins.Φ, ← P.img_statePower h.bounded, e.pair, entropy, e.law]⟩

variable (s : P.IsSpin i γ u)
include s

theorem act_order (h) : img (γ h).toEmb (order M β u ξ) = order M β u (ξ * M h) := by
  rw [img_order, s.normal.image_eq, order, energy, flagOf_map .of_continuous]
  simp only [order, energy, ← M.inner_mul_right h ξ, ← M.map_mul, inv_mul_cancel_right]

variable [TopologicalSpace.MetrizableSpace G]

variable (M β) in
theorem exists_test : ∃ C, P.IsTest 2 C ∧ Coupled M P β u (img i.toEmb C) := by
  obtain ⟨w, a, b⟩ : ∃ w : Label L (G × G), w.map Prod.fst = u ∧ w.map Prod.snd = u.image (P.copy 1) :=
    ⟨u.prod (u.image (P.copy 1)) fun V V' => P.indep (s.on V) (P.on_copy (s.on V') 1), by simp, by simp⟩
  have o : w.In (On (P.sites (Ici 2))ᶜ) :=
    Label.in_of_coordinates (On.closed _) (a ▸ fun V => P.on_compl (s.on V)) (b ▸ fun V => P.on_compl (P.on_copy (s.on V) 1))
  have m g : w.image (γ g).toEmb = w.map fun p => (p.1 * g⁻¹, p.2 * g⁻¹) := Label.ext_prod
    (by rw [← Label.image_map, a, s.normal.image_eq, ← a]; simp) (by rw [← Label.image_map, b, (s.normal.copy _).image_eq, ← Spins.copy, ← b]; simp)
  obtain ⟨C, e⟩ := Shadow.exists_img i.toEmb (C := flagOf w fun p => β * ⟪M p.1, M p.2⟫) fun t => i.range_apply.1 <| s.fixed ▸ γ.fixed_apply.2 fun g =>
    show img (γ g).toEmb _ t = _ by rw [img_flagOf, m, flagOf_map .of_continuous]; simp [M.map_mul]
  obtain ⟨x, y, k⟩ := bounded w (f := fun p => β * ⟪M p.1, M p.2⟫) .of_continuous
  refine ⟨C, ⟨fun t => i.on_iff.1 (show On _ (img i.toEmb C t) from e ▸ flagOf_mem o _ t), x, y, ?_⟩, w, a, b, e⟩
  rwa [← e, LawSupportedIn, (Map.isEmb_ofEmb _).law] at k

theorem maximises_iff [u.law.IsMulRightInvariant] (r : Rich K) (c : Coupled M P β u (img i.toEmb C))
    (orbit : ∀ η, gaussianOrbitIntegral M u.law β ξ ≤ gaussianOrbitIntegral M u.law β η → ∃ h, ξ * M h = η) (b : 0 ≤ β) (j : SitedFieldEmbedding L Ω) (ρ) :
    P.Maximises 2 C (j.comp i) ρ ↔ ∃ h, img j.toEmb (order M β u (ξ * M h)) = ρ := by
  have inv h : Ψ M β u.law (ξ * M h) = Ψ M β u.law ξ := by simp only [Ψ_eq, heat_mul_right_invariant]
  replace orbit η (l : Ψ M β u.law ξ ≤ Ψ M β u.law η) := orbit η (by simpa [Ψ_eq, Real.log_le_log_iff, gaussianOrbitIntegral_pos] using l)
  have max η : Ψ M β u.law η ≤ Ψ M β u.law ξ := (le_total ..).elim id fun l => let ⟨h, e⟩ := orbit η l; e ▸ (inv h).le
  refine ⟨fun ⟨h, m⟩ => ?_, ?_⟩
  · obtain ⟨η, l⟩ := (c.image j).Φ_le (s.on.emb j) h
    replace l := ((c.le_Φ ξ s.on b).trans (m ⟨L, i⟩ _ (isState_order ξ s.on))).trans l
    obtain ⟨g, rfl⟩ := orbit η (l.trans (sub_le_self _ (by positivity)))
    rw [Label.law_image, inv, ← img_order] at l
    exact ⟨g, (dist_eq_zero.1 ((sq_nonpos_iff _).1 (by linarith))).symm⟩
  rintro ⟨g, rfl⟩
  have t := transfer j (C := img i.toEmb C) (isState_order (β := β) (ξ * M g) s.on)
  refine ⟨t.1, fun E ρ h => le_trans ?_ (((inv g).ge.trans (c.le_Φ _ s.on b)).trans t.2.ge)⟩
  obtain ⟨N, _, _, k, a⟩ := amalgamate (K := fun _ : Unit => K) (L := fun _ => L) (fun _ => i)
    (fun _ => ⟨G, _, _, ‹_›, ‹_›, inferInstance, γ, s.faithful, s.fixed⟩) (fun _ => r) fun _ => E.j
  obtain ⟨τ, e⟩ := a ()
  have t := transfer k (C := img E.j.toEmb C) h
  obtain ⟨η, l⟩ := (c.image τ).Φ_le (s.on.emb τ) t.1
  rw [show img τ.toEmb (img i.toEmb C) = img k.toEmb (img E.j.toEmb C) from Flag.ext fun _ => e _, t.2] at l
  exact l.trans ((sub_le_self _ (by positivity)).trans (max η))

theorem breaks [u.law.IsMulRightInvariant] [u.law.IsOpenPosMeasure] (r : Rich K) (c : Coupled M P β u (img i.toEmb C)) (b : 0 < β)
    (orbit : ∀ η, gaussianOrbitIntegral M u.law β ξ ≤ gaussianOrbitIntegral M u.law β η → ∃ h, ξ * M h = η) (peak : ∀ g, ‖ξ - M g‖ ≤ ‖ξ - 1‖ → g = 1) : P.Breaks C i γ := by
  let o h := order M β u (ξ * M h)
  have m ρ : P.Maximises 2 C i ρ ↔ ∃ h, o h = ρ := maximises_iff s r c orbit b.le (.id L) ρ
  have act g h : img (γ g).toEmb (o h) = o (h * g) := by simp [o, act_order s, M.map_mul, mul_assoc]
  have free g (e : img (γ g).toEmb (order M β u ξ) = order M β u ξ) : g = 1 := by
    rw [order_eq, img_flagOf, s.normal.image_eq, flagOf_map .of_continuous, flagOf_eq_iff u .of_continuous .of_continuous] at e
    have e : ⟪ξ, 1⟫ = ⟪ξ, M g⟫ := by simpa [b.ne'] using congrFun (Measure.eq_of_ae_eq e (by fun_prop) (by fun_prop)) g
    exact peak g (le_of_sq_le_sq (by rw [norm_sub_sq_real, norm_sub_sq_real, e, M.norm_apply]) (norm_nonneg _))
  have inj g h (e : o g = o h) : g = h := mul_inv_eq_one.1 <| free _ <| (act_order s _).trans <| (act h⁻¹ g).symm.trans (by rw [e, act]; simp [o])
  refine ⟨⟨_, (m _).2 ⟨1, rfl⟩⟩, fun E ρ => by simp [maximises_iff s r c orbit b.le, m, o], fun ρ k => ?_, fun ρ k => ?_⟩ <;> obtain ⟨h, rfl⟩ := (m ρ).1 k
  · obtain ⟨H, -, e⟩ := (theorem_A γ s.faithful (s.fixed ▸ r.image i)).surjOn (a := i.range ⊔ ⨆ t, .single (o h t)) (s.fixed.le.trans le_sup_left)
    have f t : γ.fixedBy H (o h t) := e.ge (SubField.sup_right (SubField.mem_iSup t (SubField.single_self _)))
    refine top_unique (le_trans (fun ι _ X _ => γ.fixedBy_apply.2 fun g k => ?_) e.le)
    rw [mul_eq_left.1 (inj _ h ((act g h).symm.trans (Flag.ext fun t => γ.fixedBy_apply.1 (f t) g k))), γ.one_apply]
  · simp only [act, m]
    exact ⟨fun _ _ => ⟨_, rfl⟩, fun _ _ _ _ e => mul_left_cancel (inj _ _ e), fun _ ⟨g, e⟩ => ⟨h⁻¹ * g, trivial, by simpa⟩⟩

end Symmetry

theorem theorem73 : CompactGroupAsGaloisGroup := by
  intro G _ _ _ _ _ _ n π c inj
  obtain ⟨M, e⟩ : ∃ M : MatrixGroup G, ∀ g h, ⟪M g, M h⟫ = ((π g).1.conjTranspose * (π h).1).trace.re := ⟨_, MatrixGroup.inner_ofUnitary π c inj⟩
  have := M.isClosedEmbedding.metrizableSpace
  obtain ⟨ν, _, _⟩ := Galois.exists_haar G
  have : IsProbabilityMeasure ν.inv := ⟨by simp⟩
  refine Filter.eventually_atTop.1 ?_
  filter_upwards [Symmetry.eventually_orbit M ν.inv, Filter.eventually_gt_atTop 0] with β ⟨ξ, orbit, peak⟩ b K L _ _ _ _ P i γ u r s
  have : u.law.IsMulRightInvariant := ⟨fun g => by simpa using congrArg Label.law (s.normal.image_eq g⁻¹).symm⟩
  have law : u.law = ν.inv := by
    have k := Measure.isMulInvariant_eq_smul_of_compactSpace u.law.inv ν
    rw [show u.law.inv.haarScalarFactor ν = 1 by simpa using congrArg (· univ) k.symm, one_smul] at k; simp [← k]
  have : u.law.IsOpenPosMeasure := law ▸ inferInstance
  obtain ⟨C, t, k⟩ := Symmetry.exists_test M β s
  exact ⟨C, t, k.imp fun w h => ⟨h.1, h.2.1, fun t => by rw [h.2.2, flagOf_apply w .of_continuous]; simp only [e]⟩, Symmetry.breaks s r k b (law ▸ orbit) peak⟩

theorem example73 : CompactLieGroupMeetsHypotheses := by
  intro G _ _ _ _ _ _ _ lie
  obtain ⟨M⟩ := MatrixGroup.nonempty lie
  have := M.isClosedEmbedding.metrizableSpace
  obtain ⟨V, v, h⟩ := lie
  obtain ⟨n, ρ, c, s, k⟩ := exists_rep v
  obtain ⟨L, _, _, γ, f, r⟩ := every_group_occurs G
  obtain ⟨u, S, normal, t, -, o⟩ := γ.exists_normal_on f r countable_empty
  obtain ⟨P, rfl, -⟩ := exists_spins t countable_empty
  exact ⟨⟨n, ρ.codRestrict _ fun g => by simp [Matrix.mem_unitaryGroup_iff, s, ← map_mul], c.subtype_mk _,
    fun _ _ e => ρ.ker_eq_bot_iff.1 (h _ k) (congrArg Subtype.val e)⟩, γ.fixed.lin, L, _, inferInstance, _, ‹_›, P, γ.fixed.incl, γ, u,
    .of_image γ.fixed.incl (by rwa [← SitedFieldEmbedding.range, SubField.range_incl]), f, by simp, normal, o⟩

end GaussianFoundations.Nullstellensatz

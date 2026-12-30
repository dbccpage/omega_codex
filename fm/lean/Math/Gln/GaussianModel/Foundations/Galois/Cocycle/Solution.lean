import Gln.GaussianModel.Foundations.Galois.Cocycle.Specialisation
import Gln.GaussianModel.Foundations.Galois.Label.Haar

noncomputable section
namespace GaussianFoundations.Galois.Label
open Lin.Sub MeasureTheory Filter Topology Set
variable {L Ω : Lin} [Tensor L] [Tensor Ω] {T G : Type} [MeasurableSpace T] [MeasurableSpace G] {S : Set Site} {g π : Equiv.Perm Site}

theorem map_congr_ae {w : Label L T} {f f' : T → G} {m m'} (e : f =ᵐ[w.law] f') : w.map f m = w.map f' m' := ext fun V v => by
  rw [map_apply _ v, map_apply _ v, ← dist_eq_zero, w.dist_eq (m v) (m' v), measureReal_eq_zero_iff, measure_symmDiff_eq_zero_iff]
  exact e.preimage V

variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G] [SecondCountableTopology G] {a b c u u' : Label L G}

theorem IsMul.image (φ : Emb L Ω) : IsMul a b c → IsMul (a.image φ) (b.image φ) (c.image φ) := by
  rintro ⟨w, rfl, rfl, rfl⟩; exact ⟨w.image φ, by simp [image_map]⟩

theorem Solves.image (h : u.Solves c S g) (σ : SitedFieldEmbedding L Ω) : (u.image σ.toEmb).Solves (c.image σ.toEmb) S g :=
  ⟨h.1.emb σ, image_perm (u := u) σ ▸ h.2.image σ.toEmb⟩

theorem IsCocycle.image (h : c.IsCocycle S g) (σ : SitedFieldEmbedding L Ω) : (c.image σ.toEmb).IsCocycle S g :=
  ⟨h.1, h.2, h.on.emb σ, fun k l e => by simpa only [image_perm] using (h.mul k l e).image σ.toEmb⟩

theorem IsCocycle.exists_factor (h : c.IsCocycle S g) (f : ∀ s ∈ g '' S, π s = s) (d : Disjoint S (π '' S)) :
    ∃ k : Equiv.Perm Site, (∀ s ∈ S, k s = s) ∧ (∀ s ∈ S, k (g s) = π s) ∧ IsMul (c.image (perm k)) (c.image (perm π)) c := by
  obtain ⟨k, p, q⟩ := Site.exists_glue₂ h.1 (h.1.image g) 1 (π * g⁻¹) h.2 (by simpa [image_image] using d)
  replace q s (m : s ∈ S) : k (g s) = π s := by simpa using q _ ⟨s, m, rfl⟩
  exact ⟨k, p, q, by simpa using (h.mul (k⁻¹ * π) k⁻¹ fun s m => by simp [Equiv.symm_apply_eq, p s m, q s m, f _ ⟨s, m, rfl⟩]).image (perm k)⟩

variable [Complete L] [CompactSpace G]

theorem solves_iff (d : Disjoint S (g '' S)) : u.Solves c S g ↔ u.In (On S) ∧ u * (u.image (perm g))⁻¹ = c := by
  refine and_congr_right fun o => isMul_iff.trans ⟨fun h => by simpa only [h.2] using h.1.mul_inv_cancel_right, ?_⟩
  rintro rfl
  have k := o.commute (o.copy g) d
  exact ⟨k.mul_left (Commute.refl _).inv_left, k.inv_mul_cancel_right⟩

theorem Solves.isCocycle (h : u.Solves c S g) (n : S.Countable) (d : Disjoint S (g '' S)) : c.IsCocycle S g := by
  obtain ⟨o, rfl⟩ := (solves_iff d).1 h
  refine ⟨n, d, (o.subset subset_union_left).mul ((o.copy g).subset subset_union_right).inv (On.closed _), fun h k e => ?_⟩
  have e₁ := o.congr fun s m => (e s m).1
  have e₂ := o.fixed fun s m => (e s m).2.1
  have e₃ := o.congr (g := h * g) (h := k * g) fun s m => (e s m).2.2
  have c₁ := o.commute (o.copy g) d
  have c₂ := (commute_image (perm h)).2 c₁
  have c₃ := (commute_image (perm k)).2 c₁
  simp only [image_mul, image_inv, perm_perm, e₁, e₂, e₃] at c₂ c₃ ⊢
  obtain ⟨w, -, p, q, r⟩ := exists_joint₄ (.refl u) c₁ c₃ c₁ c₃ c₂
  rw [← q, ← r, ← p]; simp [isMul_iff]

variable [T2Space G]

theorem Solves.exists_eq_map (h : u.Solves c S g) (h' : u'.Solves c S g) (d : Disjoint S (g '' S)) : ∃ x : G, u' = u.map (· * x) := by
  obtain ⟨o, rfl⟩ := (solves_iff d).1 h
  have k {a b : Label L G} (x : a.In (On S)) (y : b.In (On S)) := x.commute (y.copy g) d
  have e := (isMul_iff.1 h'.2).2
  have c : u.Commute u' := e ▸ ((Commute.refl u).mul_right (k o o).inv_right).mul_right (k o h'.1)
  have fix : (u⁻¹ * u').image (perm g) = u⁻¹ * u' := by
    obtain ⟨w, -, p, q, r⟩ := exists_joint₄ (.refl u) (k o o) (k o h'.1) (k o o) (k o h'.1) ((commute_image _).2 c)
    conv_rhs => rw [← e]
    rw [image_mul, image_inv, ← q, ← r, ← p]; simp [mul_assoc]
  have s := o.inv.mul h'.1 (On.closed _)
  have : IsZeroOneMeasure (u⁻¹ * u').law := ⟨fun V v => by
    have := (On.indep (s V) (s.copy g V) d).rk_inf
    rw [fix, inf_idem, Label.rk_eq _ v] at this
    exact (IsIdempotentElem.iff_eq_zero_or_one.1 this.symm).imp (measureReal_eq_zero_iff (by simp)).1 (ENNReal.toReal_eq_one_iff _).1⟩
  let _ := TopologicalSpace.metrizableSpaceMetric G
  obtain ⟨x, l⟩ := IsZeroOneMeasure.exists_eq_dirac (μ := (u⁻¹ * u').law)
  obtain ⟨w, rfl, rfl⟩ := c.exists_joint
  rw [inv_map, map_mul_map, law_map] at l
  have : ∀ᵐ p ∂w.law, p.1⁻¹ * p.2 = x := ae_of_ae_map (f := fun p : G × G => p.1⁻¹ * p.2) (p := (· = x)) (by fun_prop) (by simp [l])
  exact ⟨x, by rw [map_map]; exact map_congr_ae (this.mono fun _ => eq_mul_of_inv_mul_eq)⟩

omit [T2Space G] in
theorem isMul_of_twist (o : u.In (On S)) (oa : a.In (On S)) (d : Disjoint S (π '' S)) (k : a.Commute c)
    (k' : c.Commute (a.image (perm π))) (e : u * (u.image (perm π))⁻¹ = a * c * (a.image (perm π))⁻¹) :
    IsMul c ((a⁻¹ * u).image (perm π)) (a⁻¹ * u) := by
  obtain ⟨c₁, e⟩ := isMul_iff.1 ((solves_iff d).2 ⟨o, e⟩).2
  have c₂ := oa.commute (oa.copy π) d
  have c₃ := oa.commute (o.copy π) d
  have c₄ : (a.image (perm π)).Commute (u.image (perm π)) :=
    (commute_image _).2 (e ▸ (((Commute.refl a).mul_right k).mul_right c₂.inv_right).mul_right c₃)
  have c₅ := c₃.inv_left.mul_left (c₁.mul_left c₄)
  rw [(c₂.mul_left k').inv_mul_cancel_right, k.inv_mul_cancel_left] at c₅
  rw [image_mul, image_inv]
  generalize u.image (perm π) = v at *; generalize a.image (perm π) = b at *
  obtain ⟨w, rfl, rfl, rfl, rfl⟩ := exists_joint₄ k c₂ c₃ k' c₅ c₄
  simp [← e, isMul_iff, mul_assoc]

theorem exists_haar {K : SubField L} (p : K.HasPackings) (n : S.Countable) : ∃ (a : Label L G) (A : Set Site),
    a.law.IsMulRightInvariant ∧ a.law.IsOpenPosMeasure ∧ a.In K.toClass ∧ A.Countable ∧ Disjoint S A ∧ a.In (On A) := by
  let _ := TopologicalSpace.metrizableSpaceMetric G
  have : IsProbabilityMeasure (Measure.haarMeasure (G := G) ⊤).inv := ⟨by simpa using Measure.haarMeasure_self (G := G) (K₀ := ⊤)⟩
  obtain ⟨a, A, l, h⟩ := p.exists_label (Measure.haarMeasure (G := G) ⊤).inv n
  exact ⟨a, A, l ▸ inferInstance, l ▸ inferInstance, h⟩

theorem IsCocycle.exists_solution (h : c.IsCocycle S g) (p : (⊤ : SubField L).HasPackings) :
    ∃ (Ω : Lin) (_ : Tensor Ω) (_ : Complete Ω) (j : SitedFieldEmbedding L Ω) (u : Label Ω G), u.Solves (c.image j.toEmb) S g := by
  have cR := h.1.image g
  obtain ⟨a, A, _, -, -, cA, dA, o⟩ := exists_haar (G := G) p (h.1.union cR)
  have cT := h.1.union cA
  have dS := h.2
  have dR : Disjoint (g '' S) (S ∪ A) := dS.symm.union_right (dA.mono_left subset_union_right)
  have off {k : Equiv.Perm Site} (f : ∀ s ∈ g '' S, k s = s) : Disjoint (g '' S) (k '' (S ∪ A)) := by
    simpa only [Site.image_of_fix f] using (disjoint_image_iff k.injective).2 dR
  have ox : (a * c).In (On (g '' S ∪ (S ∪ A))) := (o.subset (by grind)).mul (h.on.subset (by grind)) (On.closed _)
  have gen : (a * c).Generic (g '' S) (S ∪ A) := by
    refine ⟨cR, cT, dR, ox, c.Inv ⊓ On Aᶜ, fun k f d V => ⟨?_, ?_⟩, fun Y y =>
      ⟨inv_mul (inv_of_indep fun V => (On.indep_compl (o V) y.2).symm) y.1, fair_mul_of_isMulRightInvariant o (h.on.subset dA.subset_compl_right) y.2 y.1⟩⟩
    · obtain ⟨_, -, -, w, -, q, r⟩ := h.exists_factor f (d.mono subset_union_left (image_mono subset_union_left))
      rw [image_mul]
      refine Commute.mul_right (h.on.commute (o.copy k) ?_) (by rw [← q, ← r]; exact commute_map) V
      exact ((d.mono_left subset_union_left).union_left (off f)).mono_right (image_mono subset_union_right)
    · exact On.compl (On.copy (ox V) f) ((dA.mono_left subset_union_right).symm.union_right (d.mono_left subset_union_right))
  obtain ⟨π, f, d⟩ := exists_copy cR cT cT dR
  obtain ⟨k, k₁, k₂, m⟩ := h.exists_factor f (d.mono subset_union_left (image_mono subset_union_left))
  have oc : (c.image (perm k)).In (On (S ∪ π '' S)) := by
    simpa only [image_union, Site.image_of_fix k₁, image_image, image_congr k₂] using h.on.copy k
  have d₁ := d; have d₂ := off f; have d₃ := (disjoint_image_iff π.injective).2 (dA.mono_left subset_union_left)
  have oc' : (c.image (perm π)).In (On (π '' S ∪ g '' S)) := by simpa only [image_union, Site.image_of_fix f] using h.on.copy π
  simp only [image_union, disjoint_union_left, disjoint_union_right] at d₁ d₂ dA
  have c₁ := o.commute oc (dA.1.symm.union_right d₁.1.2)
  have c₂ := oc.commute (o.copy π) (d₁.2.1.union_left d₃)
  have e : a * c * ((a * c).image (perm π))⁻¹ = a * c.image (perm k) * (a.image (perm π))⁻¹ := by
    obtain ⟨c₃, e⟩ := isMul_iff.1 m
    obtain ⟨w, p, q, r, s⟩ := exists_joint₄ c₁ (o.commute (o.copy π) d₁.2.2) (o.commute oc' (d₁.1.2.union_right dA.2.symm)) c₂ c₃
      ((o.copy π).commute oc' (d₃.union_left d₂.2).symm)
    rw [image_mul]; nth_rw 1 [← e]; rw [← q, ← r, ← s, ← p]; simp [mul_assoc]
  obtain ⟨Ω, _, _, j, u, ou, q⟩ := gen.exists_solution f d <| e ▸ ((o.subset dA.2.subset_compl_left).mul
    (oc.subset (dS.symm.union_right d₂.1).subset_compl_left) (On.closed _)).mul ((o.copy π).subset d₂.2.subset_compl_left).inv (On.closed _)
  have oa := (o.emb j).subset (subset_union_right (s := S))
  have r := isMul_of_twist ou oa d ((commute_image _).2 c₁) (image_perm (u := a) j ▸ (commute_image _).2 c₂)
    (by rw [q, e, image_mul, image_mul, image_inv, image_perm (u := a)])
  have ov := oa.inv.mul ou (On.closed _)
  generalize (a.image j.toEmb)⁻¹ * u = v at r ov
  have ov' : v.In (On (S ∪ π '' (S ∪ A))) :=
    (isMul_iff.1 r).2 ▸ ((oc.emb j).subset (by gcongr; simp)).mul ((ov.copy π).subset subset_union_right) (On.closed _)
  replace ov : v.In (On S) := fun V => On.mono (On.inter (ov V) (ov' V)) fun s m => m.2.resolve_right (d.notMem_of_mem_left m.1)
  refine ⟨Ω, _, ‹_›, j, v, ov, ?_⟩
  simpa [image_perm, ov.fixed (g := k⁻¹) fun s m => k.symm_apply_eq.2 (k₁ s m).symm,
    ov.congr (g := k⁻¹ * π) (h := g) fun s m => k.symm_apply_eq.2 (k₂ s m).symm] using r.image (perm k⁻¹)

end GaussianFoundations.Galois.Label

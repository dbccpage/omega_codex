import Gln.GaussianModel.Foundations.Galois.Cocycle.Solution
import Gln.GaussianModel.Foundations.Galois.Closure

noncomputable section
namespace GaussianFoundations.Galois
open Lin.Sub MeasureTheory Filter Topology Set Label
variable {L Ω : Lin} [Tensor L] [Tensor Ω] {G H : Type} [MeasurableSpace G] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G]
  [SecondCountableTopology G] [CompactSpace G] [Group H] [TopologicalSpace H] {S : Set Site} {g : Equiv.Perm Site} {a b c u : Label L G}
  {K N : SubField L}

def Label.field {T : Type*} [MeasurableSpace T] (u : Label L T) : SubField L := ⨆ V, .single (u V)

theorem Label.field_le {T : Type*} [MeasurableSpace T] {u : Label L T} : u.field ≤ K ↔ u.In K.toClass := by simp [field, In]

theorem Label.continuous_translate [u.law.IsMulRightInvariant] {V : Set G} (v : MeasurableSet V) : Continuous fun t => u ((· * t⁻¹) ⁻¹' V) := by
  let f : C(G, C(G, G)) := .curry ⟨fun p => p.2 * p.1⁻¹, by fun_prop⟩
  refine continuous_iff_continuousAt.2 fun t => tendsto_iff_dist_tendsto_zero.2 ?_
  have := tendsto_measure_symmDiff_preimage_nhds_zero (f.continuous.tendsto t) (.of_forall fun s => measurePreserving_mul_right u.law s⁻¹)
    (measurePreserving_mul_right u.law t⁻¹) v.nullMeasurableSet (by simp)
  exact ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp this).congr fun s => (u.dist_eq (measurable_mul_const _ v) (measurable_mul_const _ v)).symm

variable [Complete L] [Complete Ω]

namespace Label

theorem IsMul.of_image (φ : Emb L Ω) (h : IsMul (a.image φ) (b.image φ) (c.image φ)) : IsMul a b c := by
  rwa [isMul_iff, commute_image, ← image_mul, image_inj, ← isMul_iff] at h

theorem Solves.of_image (σ : SitedFieldEmbedding L Ω) (h : (u.image σ.toEmb).Solves (c.image σ.toEmb) S g) : u.Solves c S g :=
  ⟨fun V => σ.on_iff.1 (h.1 V), .of_image σ.toEmb (image_perm (u := u) σ ▸ h.2)⟩

theorem IsCocycle.of_image (σ : SitedFieldEmbedding L Ω) (h : (c.image σ.toEmb).IsCocycle S g) : c.IsCocycle S g :=
  ⟨h.1, h.2, fun V => σ.on_iff.1 (h.on V), fun k l e => .of_image σ.toEmb (by simpa only [image_perm] using h.mul k l e)⟩

theorem Solves.mem (h : u.Solves c S g) (d : Disjoint S (g '' S)) (m : u.In N.toClass) : c.In N.toClass :=
  ((solves_iff d).1 h).2 ▸ m.mul (m.perm_mem g).inv N.closed

variable [T2Space G]

omit [CompactSpace G] in
theorem translate_injective {s t : G} (h : u.map (· * s⁻¹) = u.map (· * t⁻¹)) : s = t := by
  have := congrArg (fun v => ((u.map (·⁻¹) measurable_inv : Label L G) * v) {s⁻¹}) h
  by_contra n
  simpa [Ne.symm n] using congrArg rk this

theorem Solves.isGaloisExt (h : u.Solves c S g) (n : S.Countable) (d : Disjoint S (g '' S)) (p : K.HasPackings) (m : c.In K.toClass) :
    IsGaloisExt K (K ⊔ u.field) := by
  refine SubField.Splits.isGaloisExt ⟨le_sup_left, fun F l roots => sup_le l (field_le.2 ?_)⟩ p
  obtain ⟨ou, rfl⟩ := (solves_iff d).1 h
  obtain ⟨a, A, inv, full, ma, cA, dA, o⟩ := exists_haar (G := G) p (n.union (n.image g))
  rw [disjoint_union_left] at dA
  have law := law_mul o (ou.subset dA.1.subset_compl_right)
  rw [← law] at inv full
  obtain ⟨π, e, d'⟩ : ∃ π : Equiv.Perm Site, (∀ s ∈ S, π s = g s) ∧ Disjoint (S ∪ A) (π '' (S ∪ A)) := by
    obtain ⟨k, f, e⟩ := exists_copy (n.image g) (cA.image g) (n.union cA) ((disjoint_image_iff g.injective).2 dA.1)
    refine ⟨k * g, fun s m => f _ ⟨s, m, rfl⟩, ?_⟩
    rw [image_union, Equiv.Perm.coe_mul, image_comp, image_comp, Site.image_of_fix f]; exact (d.union_left dA.2.symm).union_right e
  have k := o.commute ou dA.1.symm
  have oa := o.subset (subset_union_right (s := S))
  have ou' := ou.subset (subset_union_left (t := A))
  have ox := oa.mul ou' (On.closed _)
  have mx : (a * u * ((a * u).image (perm π))⁻¹).In K.toClass := by
    have f {a b : Label L G} (x : a.In (On (S ∪ A))) (y : b.In (On (S ∪ A))) := x.commute (y.copy π) d'
    obtain ⟨w, p, q, r, s⟩ := exists_joint₄ k (f oa oa) (f oa ou') (f ou' oa) (f ou' ou') ((commute_image _).2 k)
    convert (ma.mul m K.closed).mul (ma.perm_mem π).inv K.closed using 1
    rw [image_mul, ← ou.congr e, ← r, ← s, ← p, ← q]; simp [mul_assoc]
  have nx : (a * u).In (K ⊔ u.field).toClass := .mul (fun V => SubField.sup_left (ma V)) (field_le.1 le_sup_right) (SubField.closed _)
  rw [← k.inv_mul_cancel_left]
  refine (ma.mono l).inv.mul (in_of_measurable _ fun V v => ?_) F.closed
  generalize a * u = x at *
  have j V W : Indep (x.image (perm π) V) (x W) := On.indep (ox.copy π V) (ox W) d'.symm
  have i := (x.image (perm π)).hasIntegral_prod x j (measurable_snd.mul measurable_fst.inv v)
  have e : ((x.image (perm π)).prod x j).map (fun p => p.2 * p.1⁻¹) = x * (x.image (perm π))⁻¹ := by
    rw [← map_mul_map (m := measurable_snd) (k := by fun_prop), ← inv_map (m := measurable_fst), prod_fst, prod_snd]
  refine roots (R := range fun t => x ((· * t⁻¹) ⁻¹' V)) ⟨⟨x.image (perm π), full⟩, _, continuous_translate v, fun s t => ?_,
    .of_hasIntegral (ox.copy π) (fun _ => On.compl (ox _) d'.symm) i (by simpa [← e, v] using! mx V), rfl⟩ (forall_mem_range.2 fun _ => nx _) _ ⟨1, by simp⟩
  simp [x.rk_eq (measurable_mul_const _ v), Measure.real]

theorem Solves.exists_hom (h : u.Solves c S g) (n : S.Countable) (d : Disjoint S (g '' S)) (ρ : Action H L) (p : ρ.fixed.HasPackings)
    (m : c.In ρ.fixed.toClass) : ∃ f : H →* G, Continuous f ∧ ∀ k, u.image (ρ k).toEmb = u.map (· * (f k)⁻¹) := by
  have fix {a : Label L G} (m : a.In ρ.fixed.toClass) k : a.image (ρ k).toEmb = a := ext fun V _ => ρ.fixed_apply.1 (m V) k
  choose f e using fun k => inv_surjective.exists.1 (h.exists_eq_map (fix m k ▸ h.image (ρ k)) d)
  refine ⟨.mk' f fun k l => translate_injective (u := u) ?_, ?_, e⟩
  · rw [← e, show u.image (ρ (k * l)).toEmb = (u.image (ρ k).toEmb).image (ρ l).toEmb from ext fun _ _ => ρ.mul_apply .., e, image_map, e]
    simp [mul_assoc]
  obtain ⟨a, A, inv, -, ma, -, dA, o⟩ := exists_haar (G := G) p n
  rw [← law_mul o (h.1.subset dA.subset_compl_right)] at inv
  have e' k : (a * u).image (ρ k).toEmb = (a * u).map (· * (f k)⁻¹) := by
    rw [image_mul, fix ma, e]
    obtain ⟨w, rfl, rfl⟩ := (o.commute h.1 dA.symm).exists_joint; simp [mul_assoc]
  have i := (continuous_pi fun V : {V // MeasurableSet V} => continuous_translate (u := a * u) V.2).isClosedEmbedding
    fun s t q => translate_injective (u := a * u) (ext fun V v => by simpa [v] using congrFun q ⟨V, v⟩)
  exact i.continuous_iff.2 (continuous_pi fun V => (ρ.continuous ((a * u) V)).congr fun k => (Label.ext_iff.1 (e' k) V V.2).trans (map_apply _ V.2))

theorem Solves.exists_injection (h : u.Solves c S g) (n : S.Countable) (d : Disjoint S (g '' S)) (p : K.HasPackings) (m : c.In K.toClass)
    (E : GalExt K N H) (gen : N = K ⊔ u.field) :
    ∃ f : H →* G, Continuous f ∧ Function.Injective f ∧ ∀ k V, MeasurableSet V → E k (u V) = u ((· * (f k)⁻¹) ⁻¹' V) := by
  obtain ⟨u, rfl⟩ := exists_image N.incl.toEmb fun V => N.exists_incl (field_le.1 (le_sup_right.trans gen.ge) V)
  obtain ⟨c, rfl⟩ := exists_image N.incl.toEmb fun V => N.exists_incl (E.le (m V))
  have fix : E.action.fixed.image N.incl = K := by rw [E.fixed_action, SubField.image_preimage (by simpa using E.le)]
  obtain ⟨f, c, e⟩ := (h.of_image _).exists_hom n d E.action (.of_image N.incl (by rwa [fix])) (E.fixed_action ▸ m)
  replace e k V (v : MeasurableSet V) := (Label.ext_iff.1 (e k) V v).trans (u.map_apply v)
  refine ⟨f, c, (injective_iff_map_eq_one f).2 fun k q => E.faithful_action k fun ι _ X => ?_, fun k V v => by simp [← e k V v]⟩
  have l : N ≤ (SubField.equalizer (E.action k) (.id _)).image N.incl := gen.trans_le <| sup_le
    (fix.ge.trans ((SubField.gc _).monotone_l fun _ _ _ x => E.action.fixed_apply.1 x k))
    (field_le.2 (in_of_measurable _ fun V v => ⟨u V, by simpa [q] using! e k V v, rfl⟩))
  simpa using l (N.incl_mem X)

end Label

variable [T2Space G]

theorem IsClosure.exists_solution (h : IsClosure K N) (p : K.HasPackings) (k : c.IsCocycle S g) (m : c.In K.toClass) :
    ∃ u : Label L G, u.In N.toClass ∧ u.Solves c S g := by
  obtain ⟨Ω, _, _, j, u, s⟩ := k.exists_solution (p.mono le_top)
  have l := field_le.1 (le_sup_right.trans (h.2 Ω j _ (s.isGaloisExt k.1 k.2 (p.image j) fun V => ⟨_, m V, rfl⟩)))
  obtain ⟨u, rfl⟩ := exists_image j.toEmb fun V => (l V).imp fun _ h => h.2
  exact ⟨u, fun V => by simpa using l V, s.of_image j⟩

namespace Action.Normal
variable {ρ : Action G L} (n : ρ.Normal u)
include n

omit [T2Space G] in
theorem cocycle_fixed (h : u.Solves c S g) (d : Disjoint S (g '' S)) : c.In ρ.fixed.toClass := fun V => ρ.fixed_apply.2 fun k => by
  suffices c.image (ρ k).toEmb = c from congrArg (· V) this
  obtain ⟨o, rfl⟩ := (solves_iff d).1 h
  obtain ⟨w, p, q⟩ := (o.commute (o.copy g) d).exists_joint
  rw [Label.image_mul, Label.image_inv, n.image_eq, (n.copy g).image_eq, ← q, ← p]; simp [mul_assoc]

theorem generates (f : ρ.Faithful) (r : ρ.fixed.Rich) : ρ.fixed ⊔ u.field = ⊤ := by
  obtain ⟨E, e⟩ := ρ.exists_galExt f (.id L) (F := ρ.fixed) (N := ⊤) (by ext; simp) (by ext; simp)
  refine top_unique fun ι _ X x => E.intermediate r le_sup_left le_top x fun k h => ?_
  obtain rfl : k = 1 := translate_injective (u := u) <| (n.image_eq k).symm.trans <| Label.ext fun V _ => by
    simpa using (e k (u V)).symm.trans (h _ _ (field_le.1 le_sup_right V))
  exact E.one_apply x

end Action.Normal

theorem Action.exists_cocycle (ρ : Action G L) (f : ρ.Faithful) (r : ρ.fixed.Rich) :
    ∃ (c u : Label L G) (S g : _), c.In ρ.fixed.toClass ∧ c.IsCocycle S g ∧ u.Solves c S g ∧ ρ.Normal u ∧ ρ.fixed ⊔ u.field = ⊤ := by
  obtain ⟨u, n⟩ := ρ.exists_normal f r
  obtain ⟨S, c, o⟩ := u.exists_on
  obtain ⟨g, d⟩ := Site.exists_disjoint c c
  have s := (solves_iff d).2 ⟨o, rfl⟩
  exact ⟨_, u, S, g, n.cocycle_fixed s d, s.isCocycle c d, s, n, n.generates f r⟩

theorem GalExt.normalFacts {E : GalExt K N G} (r : K.Rich) (h : E.NormalBasis u S) : E.NormalFacts u S := by
  obtain ⟨u, rfl⟩ := exists_image N.incl.toEmb fun V => N.exists_incl (h.mem V)
  have n : E.action.Normal u := fun k V v => N.incl.eq_iff.1 ((E.incl_action ..).trans (h.normal k v))
  have o : u.In (On S) := fun V => N.incl.on_iff.1 (h.on V)
  have fix {ι : Type} [Finite ι] {X : N.lin.Sub ι} (x : E.action.fixed X) : K (N.incl X) := by rwa [E.fixed_action] at x
  refine ⟨fun b x => ?_, fun {g} d => ?_, fun {Ω₁ _ _} σ {g c c' u'} d s e s' => ?_⟩
  · obtain ⟨B, rfl⟩ := N.exists_incl b
    rw [N.incl.on_iff] at x
    have := ((hasIntegral_of_continuous (E.action.continuous B) o fun k => (E.action k).on x).image N.incl).eq
    simp only [E.incl_action] at this
    exact this ▸ fix (n.fixed_integral o x)
  · have s := (solves_iff d).2 ⟨o, rfl⟩
    exact ⟨_, fun V => fix (n.cocycle_fixed s d V), (s.image N.incl).isCocycle h.countable d, s.image N.incl⟩
  obtain ⟨c, rfl⟩ := exists_image N.incl.toEmb fun V => N.exists_incl (s.mem d h.mem V)
  replace s := s.of_image _
  obtain ⟨Ω₂, _, _, j, τ, t⟩ := E.isGaloisExt.extend r σ
  have : c.image τ.toSitedFieldEmbedding.toEmb = c'.image j.toEmb := Label.ext fun V _ => by simpa [e] using t (fix (n.cocycle_fixed s d V))
  obtain ⟨x, q⟩ := (s.image τ.toSitedFieldEmbedding).exists_eq_map (this ▸ s'.image j) d
  let τ' := τ.comp (E x⁻¹) fun _ _ _ => E.mem _
  have t' {ι : Type} [Finite ι] {X : L.Sub ι} (k : K X) : τ' X = j (σ X) := by simp [τ', E.fixes _ k, t k]
  have q' V : τ' (N.incl (u V)) = j (u' V) := by
    by_cases v : MeasurableSet V
    · simpa [τ', v, ← E.incl_action, n _ V v] using (Label.ext_iff.1 q V v).symm
    · simp [junk _ v]
  have l : ⊤ ≤ j.range.preimage τ'.toSitedFieldEmbedding := (n.generates E.faithful_action (E.rich_action_fixed r)).ge.trans <|
    sup_le (fun _ _ _ k => j.range_apply.2 ⟨_, (t' (fix k)).symm⟩) (field_le.2 fun V => j.range_apply.2 ⟨_, (q' V).symm⟩)
  obtain ⟨i, back⟩ := j.exists_inverse
  exact ⟨i.comp τ' fun _ _ _ k => let ⟨Y, e⟩ := N.exists_incl k; e ▸ l (X := Y) trivial,
    fun k => (congrArg (i ·) (t' k)).trans (back _), fun V => (congrArg (i ·) (q' V)).trans (back _)⟩

theorem isClosure_self (r : K.Rich) : IsClosure K K ↔
    ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
      [MeasurableSpace G] [BorelSpace G] (c : Label L G) (S g), c.In K.toClass → c.IsCocycle S g → ∃ u : Label L G, u.In K.toClass ∧ u.Solves c S g := by
  refine ⟨fun h G _ _ _ _ _ _ _ _ c S g m k => h.exists_solution r.1 k m, fun h => ⟨?_, fun Ω _ _ j N ⟨_, _, _, _, _, _, ⟨E⟩⟩ ι _ X x => ?_⟩⟩
  · exact SubField.Splits.isGaloisExt ⟨le_rfl, fun _ l _ => l⟩ r.1
  obtain ⟨X, rfl⟩ := N.exists_incl x
  obtain ⟨F, G, _, _, _, _, _, _, _, ρ, x, l, -, -, f, e, -⟩ := E.action.exists_small X
  obtain ⟨X, rfl⟩ := F.exists_incl x
  borelize G
  obtain ⟨c, u, S, g, m, k, s, -, gen⟩ := ρ.exists_cocycle f (e ▸ (E.rich_action_fixed (r.image j)).preimage (by simpa using l))
  let i := N.incl.comp F.incl
  have fix : ρ.fixed ≤ (K.image j).preimage i := by rw [e, E.fixed_action]; exact fun _ _ _ => id
  obtain ⟨c', q⟩ := exists_image (u := c.image i.toEmb) j.toEmb fun V => (fix (m V)).imp fun _ h => h.2
  obtain ⟨u', m', s'⟩ := h G c' S g (fun V => by simpa [← q] using (show K.image j (c.image i.toEmb V) from fix (m V))) (.of_image j (q ▸ k.image i))
  obtain ⟨t, p⟩ := (s'.image j).exists_eq_map (q ▸ s.image i) k.2
  have : (u.image i.toEmb).In (K.image j).toClass := by rw [p]; apply In.map; exact fun V => ⟨_, m' V, rfl⟩
  exact gen.ge.trans (sup_le fix (field_le.2 this)) (X := X) trivial

end GaussianFoundations.Galois

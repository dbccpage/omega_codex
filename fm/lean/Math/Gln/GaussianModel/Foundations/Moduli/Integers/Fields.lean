import Gln.GaussianModel.Foundations.Galois.Main
import Gln.GaussianModel.Foundations.Fibres.Point
import Gln.GaussianModel.Foundations.Integers.Basic

noncomputable section
namespace GaussianFoundations.Moduli.SpecZ
open Lin.Sub Filter Topology Galois Set
variable {L Ω Ω' : Lin} [Tensor L] [Tensor Ω] [Tensor Ω'] [Complete Ω'] {ι : Type} [Finite ι]

theorem exists_emb_of_type {P : SubField L} (x : PPoint ⊥ P.toClass Ω) (y : PPoint ⊥ P.toClass Ω')
    (h : ∀ {ι : Type} [Finite ι] {X Y : L.Sub ι}, P X → P Y → rk (y X ⊓ y Y) = rk (x X ⊓ x Y)) :
    ∃ (F : SubField Ω) (σ : PartialFieldEmb F Ω'), ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, P X → F (x X) ∧ σ (x X) = y X := by
  let G := Σ' (ι : Type) (_ : Finite ι) (X : L.Sub ι), P X
  have (g : G) : Finite g.1 := g.2.1
  have same : SameRanks (y.const.comp x.const.symm fun _ _ _ => x.const.symm_mem) (fun g : G => x g.2.2.1) fun g => y g.2.2.1 := by
    rintro α _ g _ ⟨K, k, rfl⟩
    rw [PartialRankEmbedding.comp_apply, x.const.symm_apply_apply k, ← x.map_sigma (g · |>.2.2.2), ← y.map_sigma (g · |>.2.2.2)]
    exact h (P.sigma (g · |>.2.2.2)) (x.le k)
  obtain ⟨Q, σ, closed, gen⟩ : ∃ (Q : Class Ω) (σ : PartialRankEmbedding Q Ω'), Q.Closed ∧ ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, P X → Q (x X) ∧ σ (x X) = y X :=
    ⟨_, same.extend, Class.closed_span _ _, fun m => ⟨Class.span_self _ (fun g : G => x g.2.2.1) ⟨_, _, _, m⟩, same.extend_gen ⟨_, _, _, m⟩⟩⟩
  let a g := σ.comp ((perm g).toPartialRankEmbedding (Q.preimage (perm g).toHom)) fun _ _ _ => id
  let b g := (perm g).compPEmb σ
  let F := ⨅ g, (a g).toPHom.equalizer (b g).toPHom
  have mem {ι : Type} [Finite ι] {U : Ω.Sub ι} : F U ↔ ∀ g, (Q (perm g U) ∧ Q U) ∧ σ (perm g U) = perm g (σ U) := Class.iInf_apply
  refine ⟨⟨F, Class.closed_iInf fun g ι _ => ((closed.preimage (perm g) ι).inter (closed ι)).isClosed_eq ((a g).continuousOn.mono inter_subset_left)
    ((b g).continuousOn.mono inter_subset_right), fun g U m => mem.2 fun k => ?_⟩, ⟨σ.restrict fun _ _ _ m => (mem.1 m 1).1.2, fun g _ m => (mem.1 m g).2⟩,
    fun m => ⟨mem.2 fun g => ?_, (gen m).2⟩⟩
  · simp [← perm_mul, mem.1 m]
  · simp [← x.map_perm g m, gen m, gen (P.perm_mem g m), y.map_perm g m]

variable [Complete Ω] {K N : SubField Ω} {K' N' : SubField Ω'}

def inverse (σ : PartialFieldEmb K Ω') : PartialFieldEmb σ.range Ω := ⟨σ.symm, by
  rintro ι _ g _ ⟨X, m, rfl⟩
  exact (congrArg (σ.symm ·) (σ.map_perm g m).symm).trans ((σ.symm_apply_apply (K.perm_mem g m)).trans (congrArg _ (σ.symm_apply_apply m).symm))⟩

omit [Complete Ω'] in
@[simp] theorem inverse_apply (σ : PartialFieldEmb K Ω') {X : Ω.Sub ι} (m : K X) : inverse σ (σ X) = X := σ.symm_apply_apply m

omit [Complete Ω'] in
theorem exists_factor [Complete L] {F : SubField L} (ρ : PartialFieldEmb F Ω') (σ : PartialFieldEmb K Ω') (l : ρ.range ≤ σ.range) :
    ∃ τ : PartialFieldEmb F Ω, ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, F X → K (τ X) ∧ σ (τ X) = ρ X :=
  ⟨(inverse σ).comp ρ fun _ _ _ m => l ⟨_, m, rfl⟩, fun m => by obtain ⟨Y, k, e⟩ := l ⟨_, m, rfl⟩; simp [← e, k]⟩

theorem isPacking_comap {κ : Type} [Finite κ] {Φ : L.Sub (ι ⊕ Unit)} (h : IsPacking Φ) (e : ι ≃ κ) : IsPacking (Φ.comap (.pull (Sum.map e id))) := by
  have ex {P : (κ ⊕ Unit → L.M) → Prop} : (∃ x, P x) ↔ ∃ x y, P (Sum.elim x y) := ⟨fun ⟨x, h⟩ => ⟨x ∘ .inl, x ∘ .inr, by simpa⟩, fun ⟨_, _, h⟩ => ⟨_, h⟩⟩
  have mem x y : Sum.elim x y ∈ Φ.comap (.pull (Sum.map e (id : Unit → Unit))) ↔ Sum.elim (x ∘ e) y ∈ Φ := by
    rw [Lin.Sub.mem_comap]; congr! 1; ext (_ | _) <;> simp
  have zero {z} (m : z ∈ Φ.comap (.pull (Sum.map e (id : Unit → Unit)))) : z ∘ Sum.inl = 0 ↔ z ∘ Sum.inr = 0 :=
    (e.surjective.injective_comp_right.eq_iff (b := 0)).symm.trans (h.packs.zero_iff ((mem _ _).1 (by rwa [Sum.elim_comp_inl_inr])))
  generalize Φ.comap (.pull (Sum.map e id)) = Ψ at *
  refine ⟨⟨packBase Φ, ?_⟩, top_unique fun y _ => ?_, bot_unique fun z ⟨m, k⟩ => ?_, bot_unique fun z ⟨m, k⟩ => ?_⟩
  · ext x; simp [ex, mem, h.packs.source, e.surjective.forall]
  · obtain ⟨x, m⟩ := h.packs.target y
    exact ⟨_, (mem (x ∘ e.symm) y).2 (by simpa [Function.comp_assoc]), by simp⟩
  · replace k : z ∘ Sum.inl = 0 := by simpa [Function.comp_def] using show z ∈ ker .fst from k
    exact funext (Sum.rec (congrFun k) (congrFun ((zero m).1 k)))
  · replace k : z ∘ Sum.inr = 0 := by simpa [Function.comp_def] using show z ∈ ker .snd from k
    exact funext (Sum.rec (congrFun ((zero m).2 k)) (congrFun k))

omit [Complete Ω'] in
theorem hasPackings_range (σ : PartialFieldEmb K Ω') (h : K.HasPackings) : σ.range.HasPackings :=
  ((SubField.HasPackings.of_image K.incl (k := ⊤) (h.mono K.range_incl.ge)).image σ.toSitedFieldEmbedding).mono fun _ _ _ ⟨X, _, e⟩ => ⟨_, K.incl_mem X, e⟩

theorem exists_equiv {G G' : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [Group G']
    [TopologicalSpace G'] [IsTopologicalGroup G'] [CompactSpace G'] [T2Space G'] (τ : PartialFieldEmb K Ω') (e : τ.range = K') (r : K.Rich) (r' : K'.Rich)
    (cl : IsClosure K N) (cl' : IsClosure K' N') (E : GalExt K N G) (E' : GalExt K' N' G') :
    ∃ (ρ : PartialFieldEmb N Ω') (f : G ≃ₜ* G'), (∀ ⦃ι : Type⦄ [Finite ι] ⦃X : Ω.Sub ι⦄, K X → ρ X = τ X) ∧ ρ.range = N' ∧
      ∀ g (ι : Type) [Finite ι] (X : Ω.Sub ι), N X → E' (f g) (ρ X) = ρ (E g X) := by
  subst e
  obtain ⟨ρ, into, ext⟩ := cl'.embeds cl.1 r τ le_rfl
  obtain ⟨ρ', into', ext'⟩ := cl.embeds cl'.1 r' (inverse τ) (by rintro _ _ _ ⟨_, ⟨X, m, rfl⟩, rfl⟩; rwa [inverse_apply τ m])
  have onto := cl.1.le_range ρ ρ' (by rintro _ _ _ ⟨X, m, rfl⟩; exact (into m).2) into' fun _ _ X m => by rw [ext m, ext' ⟨X, m, rfl⟩, inverse_apply τ m]
  let R g g' := ∀ (ι : Type) [Finite ι] (X : Ω.Sub ι), N X → E' g' (ρ X) = ρ (E g X)
  have ex g : ∃ g', R g g' := by
    obtain ⟨i, h⟩ := exists_factor ((SitedFieldEmbedding.id Ω').toPartialFieldEmb N') ρ (by rintro _ _ _ ⟨X, m, rfl⟩; exact onto m)
    have inv {ι : Type} [Finite ι] {X : Ω.Sub ι} (m : N X) : i (ρ X) = X := (ρ.eq_iff (h (into m).2).1 m).1 (h (into m).2).2
    refine (E'.conjugate ((SitedFieldEmbedding.id Ω').toPartialFieldEmb _) ((ρ.comp (E g) fun _ _ _ => E.mem g).comp i fun _ _ _ m => (h m).1) ?_).imp
      fun g' h ι _ X m => by simpa [inv m] using (h (into m).2).symm
    rintro ι _ _ ⟨X, m, rfl⟩
    simp [← ext m, inv (E.le m), (E.fixed_iff.1 m).2]
  have unique {g a b} (h : R g a) (h' : R g b) : a = b := mul_inv_eq_one.1 <| E'.faithful _ fun ι _ Y y => by
    obtain ⟨X, m, rfl⟩ := onto y
    rw [E'.mul_apply _ _ y, h ι X m, ← h' ι X m, ← E'.mul_apply _ _ y, mul_inv_cancel, E'.one_apply y]
  choose f hf using ex
  let F : G →* G' := .mk' f fun a b => unique (hf _) fun ι _ X m => by
    rw [E'.mul_apply _ _ (into m).2, hf a ι X m, hf b ι _ (E.mem a m), E.mul_apply _ _ m]
  have bij : Function.Bijective F := by
    refine ⟨(injective_iff_map_eq_one F).2 fun g (e : f g = 1) => E.faithful g fun ι _ X m => (ρ.eq_iff (E.mem g m) m).1 ?_, fun g' => ?_⟩
    · rw [← hf g ι X m, e, E'.one_apply (into m).2]
    refine (E.conjugate ρ ((E' g').comp ρ fun _ _ _ m => (into m).2) fun ι _ X m => ?_).imp fun g h => unique (hf g) fun _ _ _ m => h m
    exact (E'.fixed_iff.1 ⟨X, m, (ext m).symm⟩).2 g'
  have cont : Continuous f := continuous_of_isClosed_graph <| isClosed_of_closure_subset fun x h => unique (hf _) fun ι _ X m =>
    (isClosed_eq (E'.continuous (into m).2).snd' (ρ.continuous (E.mem · m) (E.continuous m)).fst').closure_subset_iff.2
      (by rintro ⟨g, _⟩ ⟨⟩; exact hf g ι X m) h
  exact ⟨ρ, ⟨.ofBijective F bij, cont, (cont.homeoOfEquivCompactToT2 (f := .ofBijective F bij)).symm.continuous⟩, fun _ _ _ m => ext m,
    onto.antisymm' (by rintro _ _ _ ⟨X, m, rfl⟩; exact (into m).2), hf⟩

end GaussianFoundations.Moduli.SpecZ

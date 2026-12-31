import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.Curve.Defs
import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.Points
import Gln.GaussianModel.Foundations.Moduli.Integers.Smooth

noncomputable section
namespace SteinbergRankThree.Constants
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Probe Maass Lin.Sub Filter

variable {L L' k : Lin} [World L] [Integers.Large L] [Tensor k] [Complete k] [IsRich k] {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z}

variable (N) in
theorem exists_realisation_rich_constants : ∃ (L' : Lin) (_ : World L') (R : Realisation N L'), (constOf R.curve).Rich := by
  obtain ⟨L₁, _, φ, k₁, s, all⟩ := CodesHaveTestExtension.out L
  obtain ⟨L₂, _, ψ, b', k₂, s, lip, isRich_field₂⟩ := (Θ.map φ.weak).exists_rich_extension₂ (s HasCopies.swaps)
  obtain ⟨A, a, fin, inj, gen⟩ := N.exists_generator
  obtain ⟨θ, -, code⟩ := N.exists_classes a inj
  obtain ⟨b, rich, sym, -⟩ := all θ (code a fin) fin
    (Set.eq_univ_of_forall fun u => ⟨(N.act u).restrict gen.le, fun _ _ _ => N.act.const u, fun z => N.act.apply_apply z u a⟩)
  replace sym := sym.map rich ψ
  replace rich := rich.map ψ (Q := Neutral) fun _ => ψ.neutral_iff.2
  obtain ⟨L₃, _, χ, c, k₃, s, e, const, swaps⟩ := Moduli.SpecZ.exists_curve (F := ⟨L₂, _⟩) rich sym (fun u u' e => inj (by simpa using e)) s
  let j := χ.comp (ψ.comp φ)
  have const' {ι : Type} [Finite ι] {X : L.Sub ι} (n : Neutral X) : c.C (j X) := const (by simpa)
  replace isRich_field₂ := isRich_field₂.map χ (Q := c.C.toClass) fun _ => const
  obtain ⟨S, count, o⟩ := exists_on_of_continuous c.continuous
  obtain ⟨T, count', o'⟩ := exists_on_of_continuous Θ.uniformContinuous.continuous
  obtain ⟨π, d⟩ := Site.exists_disjoint c.σ.countable (count.union count')
  refine ⟨L₃, _, ⟨j, k₃.comp (k₂.comp k₁.keeps), s, { c with σ := c.σ.copy π, off := fun z => On.compl (On.inl (o z)) d.symm }, const', fun m => ?_,
    ⟨A, a, congrFun e⟩, fun t => j.on_iff.2 (On.compl (On.inr (o' t)) d.symm), ⟨b', lip, isRich_field₂⟩, fun D G l cD cG => ?_⟩, c.C.ample.packing, swaps⟩
  · exact (fieldOf_le (F := .preimage j.toFieldEmbedding (algOf c))).2
      ⟨fun _ _ _ n => c.alg_of_const (const' n), fun z => by have := c.alg_code z; rwa [e] at this⟩ (gen.ge m)
  · obtain ⟨p, u, g⟩ := isRich_field₂.exists_generic (fun _ _ _ m => c.C.neutral (l m)) cD cG
    exact ⟨_, g, MeasureTheory.frequently_ae_iff.1 (frequently_pure p (j.continuous.comp Θ.code.uniformContinuous.continuous) u)⟩

variable [World L'] [Sheaves L'] [Places L'] (R : Realisation N L')

omit [Complete k] [IsRich k] in
theorem exists_amalgam (e : PartialFieldEmb (constants L) k) : ∃ (I : Type) (𝒰 : Ultrafilter I) (_ : Unbounded (𝒰 : Filter I))
    (e' : PartialFieldEmb (constants L') (FieldUltrapower 𝒰 k)), ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, Neutral X → e' (R.ext X) = udiag 𝒰 k (e X) := by
  classical
  have := R.ext.neBot_copies R.keeps R.swaps
  let T := Σ n, L'.Sub (Fin n) × L.Sub (Fin n)
  choose c h using fun i : Finset T × ℕ => (i.1.eventually_all.2 fun t _ => (R.ext.eventually_dom t.2.1).and (R.ext.eventually_fix t.2.2)).exists
  let l := (atTop : Filter (Finset T)) ×ˢ (atTop : Filter ℕ)
  have : Unbounded l := ⟨_, tendsto_snd⟩
  have ev (t : T) : ∀ᶠ i : Finset T × ℕ in Ultrafilter.of l, t ∈ i.1 :=
    (((eventually_ge_atTop {t}).prod_inl _).filter_mono (Ultrafilter.of_le l)).mono (by simp)
  have dom {ι : Type} [Finite ι] (X : L'.Sub ι) : ∀ᶠ i in Ultrafilter.of l, (c i).dom X :=
    (ev ⟨_, X.reindex (Finite.equivFin ι), ⊥⟩).mono fun i m => (Class.reindex_iff _).1 (h _ _ m).1
  let f {ι : Type} [Finite ι] (X : L'.Sub ι) i := if (c i).dom X then e (c i X) else ⊥
  have lim {ι : Type} [Finite ι] {X : L'.Sub ι} (n : Neutral X) : HasLim (f X) := by
    obtain ⟨S, s, o⟩ := exists_on X
    refine .of_on s fun i => ?_
    unfold f; split_ifs with d; exacts [e.on ((c i).neutral d n) ((on_iff s).2 fun g fix => by rw [← (c i).map_perm g d, On.fixed o fix]), Class.bot _]
  refine ⟨_, .of l, inferInstance, ⟨⟨⟨fun X => ulim _ (f X), fun {_ _ X Y} a b => ?_, fun m X a => ?_, fun m X a => ?_⟩, fun {_ _ X} a => ?_⟩,
    fun g X a => ?_⟩, fun ι _ X n => ?_⟩ <;> try have := lim a
  · have := lim b; have := lim (Neutral.inf a b)
    refine (ultralimit_congr₄ ?_).trans (ultralimit_inf ..)
    filter_upwards [dom X, dom Y] with i x y using by simp [f, x, y, (c i).dom.inf x y, (c i).neutral x a, (c i).neutral y b]
  · have := lim (Neutral.map (f := m) a)
    exact (ultralimit_congr₄ ((dom X).mono fun i x => by simp [f, x, (c i).dom.map x, (c i).neutral x a])).trans (ultralimit_map₂ ..)
  · have := lim (Neutral.comap (f := m) a)
    exact (ultralimit_congr₄ ((dom X).mono fun i x => by simp [f, x, (c i).dom.comap x, (c i).neutral x a])).trans (ultralimit_comap ..)
  · exact rk_ultralimit_eq (tendsto_nhds_of_eventually_eq ((dom X).mono fun i x => by simp [f, x, (c i).neutral x a]))
  · have := lim ((neutral_perm g).2 a)
    refine (ultralimit_congr₄ ((dom X).mono fun i x => ?_)).trans (ultralimit_perm ..)
    simp [f, x, (c i).dom_perm g x, (c i).map_perm g x, e.map_perm g ((c i).neutral x a)]
  · have := lim (R.ext.neutral_iff.2 n)
    refine (ultralimit_congr₄ ?_).trans (ulim_const_eq_ultrapowerDiagonal _)
    have r := Finite.equivFin ι
    filter_upwards [dom (R.ext X), ev ⟨_, ⊥, X.reindex r⟩] with i x m
    have fix : c i (R.ext X) = X := by simpa [x] using congrArg (reindex r.symm) (h _ _ m).2
    simp [f, x, fix]

def ofRealisation : Enlargement N (constOf R.curve).lin (algOf R.curve).lin := by
  let c := R.curve
  let F := algOf c
  let ρ : PAction Z F := ⟨fun z => ⟨c.tr z, fun _ _ _ => c.tr_perm ..⟩, fun z _ => c.alg_tr z, fun _ => c.tr_one _,
    fun _ _ _ _ => (c.tr_tr ..).symm, fun _ => c.continuous_tr _⟩
  let old := F.toLin.comp (R.ext.toFieldEmbedding.toPartialFieldEmb N.field) fun _ _ _ => R.alg
  have le : constOf c ≤ F := fun _ _ _ => c.alg_of_const
  let const := SubField.inclusion le
  have o {ι : Type} [Finite ι] {A : L.Sub ι} (a : N.field A) : F.incl (old A) = R.ext A := F.incl_toLin (R.alg a)
  refine ⟨(constOf c).toLin.comp (R.ext.toFieldEmbedding.toPartialFieldEmb _) fun _ _ _ => R.const, old, const, ρ.toAction, fun n => F.incl.eq_iff.1 ?_,
    top_unique fun _ _ X _ => (SubField.preimage_image F.incl).le ?_, fun z _ a => F.incl.eq_iff.1 ?_, fun z X => F.incl.eq_iff.1 ?_⟩
  · rw [o (N.act.constants_le n), SubField.incl_inclusion]
    exact ((constOf c).incl_toLin (R.const n)).symm
  · refine c.alg_le ((const.range ⊔ old.range).image F.incl).closed (fun _ _ Y y => ?_) (fun g z => SubField.perm_mem _ g ?_) (F.incl_mem X)
    · obtain ⟨Y, rfl⟩ := (constOf c).exists_incl y
      exact ⟨_, SubField.sup_left (const.range_self Y), SubField.incl_inclusion ..⟩
    · obtain ⟨A, a, e⟩ := R.code
      exact ⟨_, SubField.sup_right (old.range_self (N.act.mem z a)), (o (N.act.mem z a)).trans (e z).symm⟩
  · rw [ρ.incl_toAction, o a, o (N.act.mem z a)]; exact R.tr_ext a z
  · rw [ρ.incl_toAction, SubField.incl_inclusion]; exact c.tr_const ((constOf c).incl_mem X)

theorem exists_larger (rich : (constOf R.curve).Rich) (e : PartialFieldEmb (constants L) k) :
    ∃ (k' K : Lin) (_ : Tensor k') (_ : Complete k') (_ : IsRich k') (_ : Tensor K) (_ : Complete K) (j : SitedFieldEmbedding k k') (𝓔 : Enlargement N k' K)
      (B : Larger R.curve K), B.const = 𝓔.const.range ∧ (∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, N.field X → B.emb (R.ext X) = 𝓔.old X) ∧
        ∀ (ι : Type) [Finite ι] (X : L.Sub ι), Neutral X → 𝓔.base X = j (e X) := by
  have := rich.isRich_lin
  let F := algOf R.curve
  let 𝓕 := ofRealisation R
  obtain ⟨I, 𝒰, _, e', fix⟩ := exists_amalgam R e
  let j := e'.after (constOf R.curve).incl fun _ _ X => R.curve.C.neutral (SubField.incl_mem _ X)
  obtain ⟨K, _, _, 𝓔, base⟩ := exists_enlargement N ((j.toPartialFieldEmb ⊤).comp 𝓕.base fun _ _ _ _ => trivial)
  obtain ⟨i, const, act, old⟩ := 𝓕.exists_hom 𝓔 (f := .id Z) ⟨le_rfl, Function.surjective_id, fun _ => rfl, fun _ _ _ => rfl⟩ j
    fun _ _ _ _ => by rw [base]; rfl
  have incl {ι : Type} [Finite ι] (X : Lin.Sub _ ι) : F.incl (𝓕.const X) = (constOf R.curve).incl X :=
    SubField.incl_inclusion (F := constOf R.curve) (N := F) (fun _ _ _ => R.curve.alg_of_const) X
  refine ⟨_, K, _, inferInstance, inferInstance, _, ‹_›, udiag 𝒰 k, 𝓔, ⟨𝓔.const.range, .ofLin i, 𝓔.act, fun x => ?_, ?_, 𝓔.swaps,
    (𝓕.swaps.image F.incl).mono ?_ F.range_incl.ge, fun z X x => ?_, ?_⟩, rfl, old, fun _ _ X n => ?_⟩
  · obtain ⟨X, rfl⟩ := (constOf _).exists_incl x
    rw [← incl, PartialFieldEmb.ofLin_apply, F.toLin_incl]
    exact ⟨j X, trivial, (congrArg (fun f : SitedFieldEmbedding _ K => f X) const).symm⟩
  · exact top_unique (𝓔.generate.ge.trans (sup_le_sup_left (𝓔.old.range_le.2 fun _ _ X x => by exact ⟨_, R.alg x, old _ X x⟩) _))
  · rintro _ _ _ ⟨_, ⟨X, -, rfl⟩, rfl⟩; exact incl X ▸ SubField.incl_mem _ X
  · obtain ⟨X, rfl⟩ := F.exists_incl x
    rw [← show F.incl (𝓕.act z X) = R.curve.tr z (F.incl X) from PAction.incl_toAction .., PartialFieldEmb.ofLin_apply, PartialFieldEmb.ofLin_apply, F.toLin_incl, F.toLin_incl]
    exact congrArg (fun f : SitedFieldEmbedding _ K => f X) (act z)
  · rintro _ _ z _ ⟨X, -, rfl⟩; exact 𝓔.act_const z X
  · rw [base, ← fix n]
    exact congrArg (e' ·) ((constOf R.curve).incl_toLin (R.const n))

end SteinbergRankThree.Constants

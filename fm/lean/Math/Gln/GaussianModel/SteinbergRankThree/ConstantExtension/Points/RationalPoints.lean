import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.Points.LimitAtInfinity

namespace SteinbergRankThree.Constants.Points
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Lin.Sub Filter Topology

variable {L k Ω : Lin} [World L] [Tensor k] [Tensor Ω] {Θ : Integers.Theta L} {Z : Flow} (N : Cover Θ Z) (e : PartialFieldEmb (constants L) k)

theorem exists_partial [HasCopies L] (s : Finset (Σ n, L.Sub (Fin n))) : ∃ (P : Class L) (φ : PartialRankEmbedding P k),
    (∀ {ι : Type} [Finite ι] (g) {X : L.Sub ι}, P X → φ (perm g X) = perm g (φ X)) ∧
      ∀ t ∈ s, (N.field t.2 → P t.2) ∧ (Neutral t.2 → φ.equalizer e.toPHom t.2) := by
  obtain ⟨L', _, _, _, ⟨R⟩⟩ := CoversAreCurves.out N
  have := R.ext.neBot_copies R.keeps R.swaps
  obtain ⟨y, generic⟩ := (s.eventually_all.2 fun t _ => eventually_imp_distrib_left.2 fun m : N.field t.2 => R.curve.eventually_dom (R.alg m)).exists
  obtain ⟨c, large⟩ := (s.eventually_all.2 fun t _ => (R.ext.eventually_dom (y (R.ext t.2))).and (R.ext.eventually_fix t.2)).exists
  let P := (y.emb.preimage c.dom).preimage R.ext.toHom
  let v := y.emb.comp (R.ext.toPartialRankEmbedding P) fun _ _ _ => And.left
  refine ⟨P, e.toPartialRankEmbedding.comp (c.emb.comp v fun _ _ _ => And.right) fun _ _ _ m => c.neutral m.2 (y.neutral _), fun g X m => ?_, fun t m => ?_⟩
  · change e (c (y (R.ext _))) = perm g (e (c (y (R.ext X))))
    rw [R.ext.map_perm, y.map_perm, c.map_perm g m.2, e.map_perm g (c.neutral m.2 (y.neutral _))]
  have mem (x : N.field t.2) : P t.2 := ⟨generic t m x, (large t m).1⟩
  refine ⟨mem, fun n => ⟨⟨mem (N.act.constants_le n), n⟩, ?_⟩⟩
  change e (c (y (R.ext _))) = _
  rw [y.map_const (R.const n), (large t m).2]

theorem exists_point [HasCopies L] : ∃ (I : Type) (𝒰 : Ultrafilter I) (_ : Unbounded (𝒰 : Filter I)) (ξ : PartialFieldEmb N.field (FieldUltrapower 𝒰 k)),
    ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, Neutral X → ξ X = udiag 𝒰 k (e X) := by
  classical
  let T := Σ n, L.Sub (Fin n)
  choose P φ copy h using fun i : Finset T × ℕ => exists_partial N e i.1
  let l := (atTop : Filter (Finset T)) ×ˢ (atTop : Filter ℕ)
  have : Unbounded l := ⟨_, tendsto_snd⟩
  have ev (t : T) : ∀ᶠ i : Finset T × ℕ in Ultrafilter.of l, t ∈ i.1 :=
    (((eventually_ge_atTop {t}).prod_inl _).filter_mono (Ultrafilter.of_le l)).mono (by simp)
  have dom {ι : Type} [Finite ι] {X : L.Sub ι} (x : N.field X) : ∀ᶠ i in Ultrafilter.of l, P i X :=
    (ev ⟨_, X.reindex (Finite.equivFin ι)⟩).mono fun i m => (Class.reindex_iff _).1 ((h i _ m).1 (N.field.reindex x))
  let f {ι : Type} [Finite ι] (X : L.Sub ι) i := if P i X then φ i X else ⊥
  have lim {ι : Type} [Finite ι] (X : L.Sub ι) : HasLim (f X) := by
    obtain ⟨S, s, o⟩ := exists_on X
    refine .of_on s fun i => ?_
    unfold f; split_ifs with m; exacts [(on_iff s).2 fun g fix => by rw [← copy i g m, On.fixed o fix], Class.bot _]
  refine ⟨_, .of l, inferInstance, ⟨⟨⟨fun X => ulim _ (f X), fun x y => ?_, fun _ _ x => ?_, fun _ _ x => ?_⟩, fun x => ?_⟩, fun g _ x => ?_⟩,
    fun ι _ X n => ?_⟩
  · exact (ultralimit_congr₄ (((dom x).and (dom y)).mono fun i m => by simp [f, m, (P i).inf m.1 m.2])).trans (ultralimit_inf ..)
  · exact (ultralimit_congr₄ ((dom x).mono fun i m => by simp [f, m, (P i).map m])).trans (ultralimit_map₂ ..)
  · exact (ultralimit_congr₄ ((dom x).mono fun i m => by simp [f, m, (P i).comap m])).trans (ultralimit_comap ..)
  · exact rk_ultralimit_eq (tendsto_nhds_of_eventually_eq ((dom x).mono fun i m => by simp [f, m]))
  · exact (ultralimit_congr₄ (((dom x).and (dom (N.field.perm_mem g x))).mono fun i m => by simp [f, m, copy])).trans (ultralimit_perm ..)
  · refine (ultralimit_congr₄ ((ev ⟨_, X.reindex (Finite.equivFin ι)⟩).mono fun i m => ?_)).trans (ulim_const_eq_ultrapowerDiagonal _)
    obtain ⟨m, eq⟩ := (Class.reindex_iff _).1 ((h i _ m).2 (Neutral.reindex n))
    simpa [f, m.1] using eq

variable {N e} {j : SitedFieldEmbedding k Ω} {ξ : PartialFieldEmb N.field Ω}

def Stationary (j : SitedFieldEmbedding k Ω) (ξ : PartialFieldEmb N.field Ω) : Prop :=
  ∀ ⦃ι : Type⦄ [Finite ι] ⦃A : L.Sub ι⦄, N.field A → ∀ z X, rk (ξ (N.act z A) ⊓ j X) = rk (ξ A ⊓ j X)

noncomputable def limit {I : Type} (𝒰 : Ultrafilter I) (z : I → Z) (ξ : PartialFieldEmb N.field Ω) : PartialFieldEmb N.field (FieldUltrapower 𝒰 Ω) :=
  .ulim 𝒰 fun i => ξ.comp (N.act (z i)) fun _ _ _ => N.act.mem _

theorem tendsto_limit {I ι : Type} [Finite ι] (𝒰 : Ultrafilter I) (z : I → Z) (ξ : PartialFieldEmb N.field Ω) {A : L.Sub ι} (a : N.field A) (X) :
    Tendsto (fun i => rk (ξ (N.act (z i) A) ⊓ X)) 𝒰 (𝓝 (rk (limit 𝒰 z ξ A ⊓ udiag 𝒰 Ω X))) := by
  have := PartialFieldEmb.hasLim (fun i => ξ.comp (N.act (z i)) fun _ _ _ => N.act.mem _) a
  rw [limit, PartialFieldEmb.ultralimit_apply, ← ulim_const_eq_ultrapowerDiagonal, ← ultralimit_inf]
  exact tendsto_rk_ultralimit 𝒰 fun i => ξ.comp (N.act (z i)) _ A ⊓ X

theorem stationary_limit [HasCopies L] {I : Type} {𝒰 : Ultrafilter I} {z : I → Z} (far : Tendsto z 𝒰 (cocompact Z)) :
    Stationary ((udiag 𝒰 Ω).comp j) (limit 𝒰 z ξ) := by
  intro ι _ A a u X
  refine dist_eq_zero.1 (tendsto_nhds_unique ((tendsto_limit 𝒰 z ξ (N.act.mem u a) (j X)).dist (tendsto_limit 𝒰 z ξ a (j X))) ?_)
  simp only [N.act.apply_apply _ _ a]
  exact tendsto_dist (j := .id Ω) (j' := .id Ω) (fun _ _ X _ => ⟨ξ X, rfl, rfl⟩) a (j X)
    ((Homeomorph.mulLeft u).isClosedEmbedding.tendsto_cocompact.comp far) far

variable [Complete k] [Complete Ω]

theorem Stationary.exists_action (h : Stationary j ξ) : ∃ ρ : PAction Z (j.range ⊔ ξ.range),
    (∀ z {ι : Type} [Finite ι] {X : Ω.Sub ι}, j.range X → ρ z X = X) ∧
      ∀ z {ι : Type} [Finite ι] {A : L.Sub ι}, N.field A → ρ z (ξ A) = ξ (N.act z A) := by
  have ex z := (PartialFieldEmb.refl j.range).exists_sup ((ξ.comp (N.act z) fun _ _ _ => N.act.mem z).comp ξ.symm fun _ _ _ => ξ.symm_mem) <| by
    intro ι _ A X a x
    obtain ⟨A, m, rfl⟩ := ξ.range_apply.1 a; obtain ⟨X, rfl⟩ := j.range_apply.1 x
    simpa [m] using h m z X
  choose τ const old using ex
  simp only [PartialFieldEmb.refl_apply] at const
  replace old z {ι : Type} [Finite ι] {A : L.Sub ι} (a : N.field A) : τ z (ξ A) = ξ (N.act z A) := (old z (ξ.range_self a)).trans (by simp [a])
  have mem z : j.range ⊔ ξ.range ≤ into (τ z) (j.range ⊔ ξ.range) :=
    sup_le (fun _ _ _ x => into_apply.2 ⟨SubField.sup_left x, (const z x).symm ▸ SubField.sup_left x⟩) <| ξ.range_le.2 fun _ _ _ a =>
      into_apply.2 ⟨SubField.sup_right (ξ.range_self a), old z a ▸ SubField.sup_right (ξ.range_self (N.act.mem z a))⟩
  have cont : j.range ⊔ ξ.range ≤ PartialFieldEmb.continuity τ :=
    sup_le (fun _ _ _ x => PartialFieldEmb.continuity_apply.2 ⟨SubField.sup_left x, by simp only [const _ x, continuous_const]⟩) <|
      ξ.range_le.2 fun _ _ _ a => PartialFieldEmb.continuity_apply.2 ⟨SubField.sup_right (ξ.range_self a),
        by simpa only [old _ a] using ξ.continuous (N.act.mem · a) (N.act.continuous a)⟩
  refine ⟨⟨τ, fun z _ x => (mem z x).2, (τ 1).ext_sup (.refl _) (fun _ => const 1) fun X x => ?_,
    fun z u _ => (τ _).ext_sup ((τ u).comp (τ z) fun _ _ _ x => (mem z x).2) (fun _ x => by simp [const _ x]) fun X x => ?_,
    fun x => (PartialFieldEmb.continuity_apply.1 (cont x)).2⟩, const, old⟩ <;> obtain ⟨A, a, rfl⟩ := ξ.range_apply.1 x <;> simp [old, a, N.act.mem]

theorem Stationary.exists_enlargement (h : Stationary j ξ) (base : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, Neutral X → ξ X = j (e X)) :
    ∃ 𝓔 : Enlargement N k (j.range ⊔ ξ.range).lin, 𝓔.base = e := by
  obtain ⟨ρ, fix, move⟩ := h.exists_action
  let F := j.range ⊔ ξ.range
  let old := F.toLin.comp ξ fun _ _ _ a => SubField.sup_right (ξ.range_self a)
  let const := j.codRestrict F fun _ _ X => SubField.sup_left (j.range_self X)
  have o {ι : Type} [Finite ι] {A : L.Sub ι} (a : N.field A) : F.incl (old A) = ξ A := SubField.incl_retract (SubField.sup_right (ξ.range_self a))
  have c {ι : Type} [Finite ι] (X : k.Sub ι) : F.incl (const X) = j X := SitedFieldEmbedding.incl_codRestrict ..
  have le : F ≤ (const.range ⊔ old.range).image F.incl := sup_le (j.range_le.2 fun _ _ X => ⟨_, SubField.sup_left (const.range_self X), c X⟩)
    (ξ.range_le.2 fun _ _ _ a => ⟨_, SubField.sup_right (old.range_self a), o a⟩)
  refine ⟨⟨e, old, const, ρ.toAction, fun n => F.incl.eq_iff.1 ?_, top_unique fun _ _ X _ => (SubField.preimage_image F.incl).le (le (F.incl_mem X)),
    fun z _ a => F.incl.eq_iff.1 ?_, fun z X => F.incl.eq_iff.1 ?_⟩, rfl⟩
  · rw [o (N.act.constants_le n), c, base n]
  · rw [ρ.incl_toAction, o a, o (N.act.mem z a), move z a]
  · rw [ρ.incl_toAction, c, fix z (j.range_self X)]

end SteinbergRankThree.Constants.Points

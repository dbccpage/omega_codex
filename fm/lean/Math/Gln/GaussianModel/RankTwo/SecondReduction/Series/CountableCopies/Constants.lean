import Gln.GaussianModel.RankTwo.SecondReduction.Series.Statement
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Gauss.Main
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Gauss.Jets
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Layers.ExtensionFromSubbundles
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Minkowski.FactorExchange
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Sheaves.LimitsOfConstants
import Gln.GaussianModel.RankTwo.SecondReduction.Series.ValuedEmbeddings.SingleSiteAutomorphism

noncomputable section
namespace RankTwoForms.Integers.Series
open GaussianFoundations GaussianFoundations.Galois Maass Planes Points Filter ValuedField Gauss
open GaussianFoundations.Motives (Qbar)
open GaussianFoundations.Nullstellensatz.Constants (baseConstant_of_on_of_follows auxiliary_comparison le_baseConstantPart follows_turn)

variable {ι : Type} [Finite ι] {S : Set Site}

section
variable {K K' K'' : Lin} [Tensor K] [Tensor K'] [Tensor K''] {k F : SubField K} {F' : SubField K'}

def compose (e' : PartialFieldEmb F' K'') (e : PartialFieldEmb F K') (m : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : K.Sub ι⦄, F X → F' (e X)) : PartialFieldEmb F K'' :=
  ⟨e'.toPartialRankEmbedding.comp e.toPartialRankEmbedding m, fun g _ h => (congrArg (e' ·) (e.map_perm g h)).trans (e'.map_perm g (m h))⟩

theorem fibres_isRich [ValuedField K] (r : k.Rich) (l : k ≤ F) (o : F ≤ Maass.old k)
    (s : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X Y : K.Sub ι⦄, k X → k Y → red (X ⊔ Y) = red X ⊔ red Y) : F.fibres.Rich :=
  let σ := (ValuedField.red.toPPoint k).toPartialFieldEmb fun _ _ X Y x y => by simp [← s x y]
  (r.range σ).hasPackingsAndSwaps_of_le_of_le (σ.range_le.2 fun _ _ _ x => SubField.fibres_red (l x)) (SubField.fibres_le.2 fun _ _ _ x =>
    r.value_mem_overfield (y := ValuedField.red.toPPoint ⊤) (σ := σ) ⟨le_top, fun _ => rfl⟩ (fun _ _ _ => σ.range_self) trivial (o x))

end

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Q : Square Θ} [Q.Crossings] {W : AllFields τ L}
  {Φ : HugePrime Q W}

theorem eventually_names_const_of_isPart {O : SubField L} (h : IsPart O) : ∀ᶠ x in scenes Φ, ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, O X → x.σ.IsLimitRepresentation fun _ => X := by
  obtain ⟨I, _, s, _, A, a, rfl⟩ := h
  choose S f o using a
  refine (eventually_countable_forall.2 fun i => eventually_names_of_finite_support (f i) fun _ => o i).mono fun x n ι _ X m => ?_
  let j := Φ.diag.comp Φ.baseSubspaceEmb
  have e {ι : Type} [Finite ι] (X : L.Sub ι) : j X = Φ.named fun _ => X := congrArg (Φ.diag ·) (Φ.baseSubspaceEmb_apply X)
  have l : .gen A ≤ x.σ.field.preimage j := SubField.gen_le.2 fun i => by simpa only [SubField.preimage_apply, e] using (n i).mem
  refine ⟨e X ▸ l m, e X ▸ (eq_point_of_gen (compose x.σ.emb (j.toPartialFieldEmb (.gen A)) fun _ _ _ h => l h) x.F.limit.diagPoint (fun i => ⟨by simp, ?_⟩) m).trans
    (x.F.limit.diagPoint_apply X)⟩
  exact (congrArg (x.σ.emb ·) (e _)).trans ((n i).eq.trans (x.F.limit.diagPoint_apply _).symm)

theorem Scene.exists_fibre (x : Scene Φ) {O : SubField L} (n : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, O X → x.σ.IsLimitRepresentation fun _ => X) :
    ∃ j : PartialFieldEmb O x.F.K.Res, ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, O X → j X = fibre x.F fun _ => X :=
  let j := ((Φ.pow.isScalingEmbedding₂ one_pos).res.comp Φ.baseResidueEmb).toPartialFieldEmb O
  have e {ι : Type} [Finite ι] (X : L.Sub ι) : j X = red (Φ.named fun _ => X) :=
    (IsScalingEmbedding.res_red ..).trans (congrArg (red <| Φ.diag ·) (Φ.baseSubspaceEmb_apply X))
  ⟨compose x.σ.valued.resField j fun _ _ X h => e X ▸ SubField.fibres_red (n h).mem, fun h =>
    (congrArg (x.σ.valued.res ·) (e _)).trans ((x.σ.valued.res_red (n h).mem).trans (congrArg (red ·) (n h).eq))⟩

variable [HasCopies L]

theorem exists_associatedSubfield_lim {α : Type} [Countable α] {X : α → L.Sub ι} (f : S.Finite) (o : ∀ a, On S (X a)) : ∃ Ξ : L.Sub (Unit ⊕ Unit), finitary Ξ ∧
    ∀ᶠ x in scenes Φ, ∀ (k : SubField x.F.K) (a : x.F.I → α), k (value x.F fun _ => Ξ) → Maass.old k (x.F.limit.lim fun i => X (a i)) := by
  obtain ⟨g, -, d⟩ := exists_perm_off_family (α := Empty) (ι := fun _ => Unit) f.countable (X := fun _ => ⊤) (fun _ => Class.top _) X
  obtain ⟨A, -, -, p, e⟩ := Minkowski.exists_swap (fun a => perm g (X a)) g⁻¹ Set.countable_empty (by simp)
  have f' := f.union (f.image g)
  obtain ⟨t, n⟩ := f'.exists_notMem
  obtain ⟨M, -, off, q, m⟩ := exists_merge (fun _ : Unit => A) f'.countable n
  have fin : finitary (turn M A) := ⟨_, f'.insert t, m ()⟩
  replace p : IsPacking (turn M A) := turnEmb_apply q (X := A) ▸ p.hom (turnEmb q).toHom
  replace e (a) : turn (turn M A) (perm g (X a)) = X a := by
    have := o a; have := On.image this g
    have k := congrArg (turnEmb q ·) (e a)
    simp only [perm_inv_perm, map_turn] at k
    rwa [turnEmb_of_indep q (X := X a) (by sites), turnEmb_of_indep q (X := perm g (X a)) (by sites), turnEmb_apply] at k
  generalize turn M A = Ξ at *
  refine ⟨Ξ, fin, (eventually_names_const_of_isPart (.single fin)).mono fun x n k a h => baseConstant_of_on_of_follows f.countable (x.F.limit.on_lim (.of_forall fun _ => o _)) ?_⟩
  let O := SubField.single Ξ
  let j := ((x.F.limit.diagPoint.toPPoint O).toPartialFieldEmb fun _ _ X Y a b => by
    have k := (n (O.sup a b)).eq
    simp only [HugePrime.named, ← Φ.baseSubspaceEmb_apply, Hom.map_sup] at k
    simp only [Φ.baseSubspaceEmb_apply] at k
    rw [x.σ.emb.map_sup (n a).mem (n b).mem, (n a).eq, (n b).eq] at k
    simp only [← x.F.limit.diagPoint_apply] at k
    exact ((congrArg rk k).trans (x.F.limit.diagPoint.rk_eq _)).ge).toSitedFieldEmbedding
  have ov : (x.F.limit.point.toPPoint ⊤).Over ((udiag x.F.𝒰 L).comp O.incl) j := ⟨fun _ => trivial, fun _ => by rw [PartialFieldEmb.toFEmb_apply]; rfl⟩
  obtain ⟨Z, z⟩ := O.exists_incl (SubField.single_self Ξ)
  have := turn_value ov.extends (SitedFieldEmbedding.range_self _ Z) ((z ▸ p).hom (udiag x.F.𝒰 L).toHom) (X := ulim x.F.𝒰 fun i => perm g (X (a i))) trivial
  have u : ulim x.F.𝒰 (fun i => turn Ξ (perm g (X (a i)))) = turn (udiag x.F.𝒰 L Ξ) (ulim x.F.𝒰 fun i => perm g (X (a i))) := by
    rw [← ulim_const_eq_ultrapowerDiagonal]; simp only [turn]; simp [-ulim_const_eq_ultrapowerDiagonal]
  simp only [e] at u
  rw [SitedFieldEmbedding.transfer_apply, ← ov.eq, SitedFieldEmbedding.comp_apply, z, ← u] at this
  rw [← show _ = x.F.limit.lim fun i => X (a i) from this]
  exact follows_turn (x.F.limit.diagPoint_apply Ξ ▸ h : k (x.F.limit.diagPoint Ξ)) (x.F.limit.on_lim (.of_forall fun _ => d _))

theorem exists_adjoin_equation_le_associatedSubfield (A : Frame W (.N τ)) : ∃ O : SubField L, IsPart O ∧ ∀ᶠ x in scenes Φ, ∀ (P : x.F.Polys) (B : SubField x.F.K) (c : x.F.I → ℤ),
    P.frame = A → (∀ᶠ i in x.F.𝒰, ¬((x.F.q i : ℕ) : ℤ) ∣ c i) → (∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, O X → B (value x.F fun _ => X)) →
      adjoin P.low.toActs B (equation x.F c) ≤ Maass.old B := by
  choose Ξ f h using fun n : ℕ × ℚ => exists_associatedSubfield_lim (Φ := Φ) (X := fun r : Fld => (A.rem (Fin n.1) ((Width.N τ).root (datum.emb r) n.2)).graph) A.finite
    fun r => A.on_oper (isMonic_at (const_mem_integers _) _).rem
  refine ⟨.gen Ξ, .gen f, (eventually_countable_forall.2 h).mono ?_⟩
  rintro x h P B c rfl u b
  refine sInf_le ⟨le_baseConstantPart, fun κ _ k => ?_⟩
  have i : (fun i => k * equation x.F c i) ∈ integralFunctions₂ x.F.Integral := mul_mem (intCast_mem _ k) (equation_mem x.F u)
  refine kernelAt_mem i (Maass.old B).closed fun n ε => Class.HasMap.preimage ?_ (Class.bot _)
  have := h (n, ε) B (fun i => k * ((x.F.p i).gen / c i)) (b (SubField.gen_self Ξ _))
  simp only [map_mul, map_div₀, map_intCast] at this
  rw [Class.HasMap, Acts.rem, P.isLimit_low.oper (isMonic_at i _).rem]; exact this

variable [Φ.Bounds]

omit [HasCopies L] in
theorem consts_le : Φ.consts ≤ Φ.bounded := fun _ _ _ h =>
  have ⟨_, n, e⟩ := Φ.consts_iff.1 h; e ▸ HugePrime.Bounds.of_ht fun i => ⟨(n i).1, (n i).2.le⟩

variable (Φ) in
theorem merges_consts : Merges Φ.consts := ⟨Φ.rich_constants₂, fun x r => by
  obtain ⟨t, n⟩ := r.exists_notMem
  obtain ⟨Ξ, n, o, p, h⟩ := Φ.exists_merge (fun _ : Unit => consts_le x) r.countable n
  exact ⟨_, Φ.consts_iff.2 ⟨fun _ => Ξ, fun _ => n, (Φ.pow.diag_apply one_pos _).symm⟩, Φ.diag.on (Φ.baseSubspaceEmb_apply Ξ ▸ Φ.baseSubspaceEmb.on o),
    IsPacking.hom (Φ.baseSubspaceEmb_apply Ξ ▸ p.hom Φ.baseSubspaceEmb.toHom) Φ.diag.toHom, _, r.insert t, h ()⟩⟩

theorem exists_le_bounded_fibres_rich {B₀ : SubField Φ.Star} (p : IsPart B₀) (b : B₀ ≤ Φ.bounded) : ∃ B ≥ B₀, IsPart B ∧ B ≤ Φ.bounded ∧
    ∀ {F : Far W} (σ : Φ.Copy F) (l : B ≤ σ.field), ∀ E ≥ (σ.emb.restrict l).range, E ≤ Maass.old (σ.emb.restrict l).range → E.fibres.Rich := by
  obtain ⟨k, c, q, r, o⟩ := (merges_consts Φ).exists_isPart_rich_le p fun _ _ _ x => (HugePrime.Bounds.isBounded (b x)).old
  refine ⟨B₀ ⊔ k, le_sup_left, p.sup q, sup_le b (c.trans consts_le), fun σ l E le old => ?_⟩
  have m := le_sup_right.trans l
  let e := σ.emb.restrict m
  refine fibres_isRich (r.range e) (e.range_le.2 fun _ _ _ x => le ((σ.emb.restrict l).range_self (SubField.sup_right x)))
    (old.trans (auxiliary_comparison ((PartialFieldEmb.range_le _).2 fun _ _ _ x => r.compatible_with_map σ.emb m (fun _ _ _ => e.range_self) (l x) (sup_le o le_baseConstantPart x)))) ?_
  rintro ι _ _ _ ⟨X, x, rfl⟩ ⟨Y, y, rfl⟩
  change red (σ.emb X ⊔ σ.emb Y) = red (σ.emb X) ⊔ red (σ.emb Y)
  rw [← σ.emb.map_sup (m x) (m y), ← σ.valued.res_red (m (k.sup x y)), Φ.red_sup_consts (c x) (c y),
    σ.valued.res.map_sup (Class.fibres_red (m x)) (Class.fibres_red (m y)), σ.valued.res_red (m x), σ.valued.res_red (m y)]

end RankTwoForms.Integers.Series

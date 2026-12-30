import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Place.BaseChange.FunctionField
import Gln.GaussianModel.SteinbergRankThree.Surface.Extension

noncomputable section
namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

theorem Surface.Ground.Hom.generic_of_emb {Ω Ω' : Lin} [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω'] {G : HaarGroup} {P P' : Type} [MulAction G P]
    [MulAction G P'] {S : Surface Ω G P} {S' : Surface Ω' G P'} {F : S.Ground} {F' : S'.Ground} (f : F.Hom F') (b : S'.bound = S.bound)
    (n : S'.nhd = S.nhd) {i : SitedFieldEmbedding Ω Ω'} (e : f.emb = i.toPartialFieldEmb _) {x x'} (h : F'.Generic x')
    (k : ∀ T ∈ F.frames, ∀ ψ, i (T.K x ψ) = (f.frame T).K x' ψ) : F.Generic x := generic_iff.2 fun _ T ψ X t c y => by
  have m (a) := (t a).1
  have p (a) := f.fits_frame (m a) (n ▸ (t a).2.small) (b ▸ (t a).2.wide)
  have r := (h.excess_block_eq_iSup (f.mem <| m ·) p (f.const c)).trans (f.iSup_excess_block m (t · |>.2) p c)
  refine (le_ciSup (f := fun y => exc (Frame.block T ψ y) X) ⟨exc ⊤ X, Set.forall_mem_range.2 fun _ => by gcongr; exact le_top⟩ y).trans_eq (r.symm.trans ?_)
  rw [e, ← i.excess_hom_eq]; simp [Frame.block, k _ (m _)]

namespace Gauss
variable [Datum] {Z : Flow} {K L : Lin} [Tensor K] [Complete K] [Tensor L] [Complete L] {W : Weil Z} {σ : Action Z K} {𝓜 : Model W σ} {x : Place W σ}

theorem nonempty_over [IsRich L] (𝓜 : Model W σ) (j : SitedFieldEmbedding K L) : Nonempty (Over 𝓜 j) := by
  obtain ⟨N, _, _, _, P', _, S', i, v', f, b, n, vc, vf, fr, emb⟩ :=
    𝓜.v.toGround.exists_baseChange ((𝓜.const.transfer j).restrict 𝓜.const_eq.le) (Surface.Ground.connected_of_eq 𝓜.frames_eq)
  let φ := Surface.Var.Map.ofHom f b.le
  obtain ⟨F, _, _, _, incl, old, const, range, ho, hc⟩ : ∃ (F : Lin) (_ : Tensor F) (_ : Complete F) (_ : IsRich F) (incl : SitedFieldEmbedding F N) (old : SitedFieldEmbedding 𝓜.Fn F)
      (const : SitedFieldEmbedding L F), incl.range = v'.field ∧ (∀ {ι : Type} [Finite ι] (X : 𝓜.Fn.Sub ι), incl (old X) = φ.emb X) ∧
        ∀ {ι : Type} [Finite ι] (X : L.Sub ι), incl (const X) = i X :=
    ⟨v'.field.lin, _, inferInstance, v'.rich_field.isRich_lin, v'.field.incl,
      (φ.emb.after (.id _) fun _ _ _ => 𝓜.field_eq.ge trivial).codRestrict _ fun _ _ _ => φ.field (𝓜.field_eq.ge trivial),
      i.codRestrict _ (i.range_le.1 (vc.ge.trans v'.const_le)), v'.field.range_incl, fun _ => SitedFieldEmbedding.incl_codRestrict .., fun _ => SitedFieldEmbedding.incl_codRestrict ..⟩
  have comm {ι : Type} [Finite ι] (X : K.Sub ι) : old (𝓜.const X) = const (j X) := incl.eq_iff.1 <| by
    have c := 𝓜.const_eq.ge (𝓜.const.range_self X)
    rw [ho, hc, Surface.Var.Map.ofHom_const f _ c, emb c]; exact congrArg _ (𝓜.const.transfer_apply j)
  have ker {T} (m : T ∈ 𝓜.v.frames) (ψ) : incl (old (T.K 𝓜.v.pt ψ)) = (f.frame T).K v'.pt ψ := by
    rw [ho, Surface.Var.Map.ofHom_K f _ m, Scaling.one_app]
  obtain ⟨S, e, rfl, -, ef, sf, gen⟩ := 𝓜.S.exists_map old
  have l : (e.ground 𝓜.v.toGround).const ≤ const.range :=
    (SubField.gc _).l_le (𝓜.const_eq.trans_le (𝓜.const.range_le.2 fun _ _ X => ⟨j X, trivial, (comm X).symm⟩))
  let R := (e.ground 𝓜.v.toGround).enlarge _ l (SitedFieldEmbedding.rich_range _)
  obtain ⟨g, ge, gf⟩ := e.exists_hom_of_frames (F₁ := R) (ef ▸ Frame.map_injective _) rfl f (incl.toPartialFieldEmb _)
    (by rintro _ _ _ ⟨X, -, rfl⟩; exact vc.ge ⟨X, trivial, (hc X).symm⟩) fun X c => (ho X).trans (Surface.Var.Map.ofHom_const f _ c)
  let v : S.Var := ⟨R, 𝓜.v.pt, g.generic_of_emb (b.trans e.bound_eq.symm) (n.trans e.nhd_eq.symm) ge v'.generic <| by
    rintro _ ⟨T, m, rfl⟩ ψ; rw [gf, ef]; exact ker m ψ⟩
  have top : v'.field ≤ v.field.image incl := by
    refine v'.field_le.2 ⟨vc.trans_le (i.range_le.2 fun _ _ X => ⟨_, v.const_le (const.range_self X), hc X⟩), ?_⟩
    rw [vf, fr]; rintro _ ⟨T, m, rfl⟩ ψ
    exact ⟨_, v.field_K ⟨T, m, rfl⟩ ψ, by rw [ef]; exact ker m ψ⟩
  exact ⟨{
    F, old := e.emb, const, const_compatibility := comm, S, generic_eq := gen, v, const_eq := rfl, pt_eq := rfl
    toFrames_eq := by rw [← ef, ← sf, ← e.bound_eq, ← e.nhd_eq]
    frames_eq := by rw [sf, ← 𝓜.frames_eq]; rfl
    field_eq := top_unique (((SubField.gc incl).le_u (range.trans_le top)).trans_eq (SubField.preimage_image _))
    pointed := ⟨gen ▸ 𝓜.pointed.out.mono (by rintro y r _ ⟨T, m, rfl⟩ ψ; rw [ef]; exact l ⟨_, r T m ψ, rfl⟩)⟩ }⟩

theorem Place.exists_degree (x : Place W σ) : ∃ d : x.pairs → ℤ, Continuous d ∧ ∀ φ j, φ.1.1 = x.θ ^ j ↔ d φ = j := by
  have p : Z.pos x.θ ≠ 0 := fun h => x.prime.out.ne_one (Nat.cast_eq_one.1 (by rw [← x.exp_θ, Flow.exp, h, Real.exp_zero] : (x.p : ℝ) = 1))
  choose d e using fun φ : x.pairs => (φ.2.2 : ∃ j : ℤ, x.θ ^ j = φ.1.1)
  have k (φ) : Z.pos φ.1.1 / Z.pos x.θ = d φ := by rw [← show x.θ ^ d φ = φ.1.1 from e φ]; simp [p]
  exact ⟨d, Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff.2 (.congr (by fun_prop) k),
    fun φ j => ⟨fun h => by simpa [h, p] using (k φ).symm, fun h => h ▸ (e φ).symm⟩⟩

theorem Over.exists_action (𝓞 : Over 𝓜 x.old) : ∃ act : Action x.pairs 𝓞.F,
    (∀ {ι : Type} [Finite ι] (φ) (X : 𝓜.Fn.Sub ι), act φ (𝓞.old X) = 𝓞.old (𝓜.act ⟨φ.1, φ.2.1⟩ X)) ∧
      ∀ {ι : Type} [Finite ι] {φ : x.pairs} {j : ℤ}, φ.1.1 = x.θ ^ j → ∀ X : x.L.Sub ι, act φ (𝓞.const X) = 𝓞.const (x.frob j X) := by
  obtain ⟨d, cont, h⟩ := x.exists_degree
  have e (φ) := (h φ _).2 rfl
  choose f o c using fun φ : x.pairs => 𝓞.exists_emb 𝓞 ⟨φ.1, φ.2.1⟩ (x.frob (d φ)) fun X => by rw [x.frob_compat_base, ← e]
  refine ⟨⟨f, 𝓞.emb_ext _ (.id _) (fun X => ?_) fun X => ?_, fun φ ψ => 𝓞.emb_ext _ ((f ψ).comp (f φ)) (fun X => ?_) fun X => ?_, fun X => ?_⟩,
    fun φ => o φ, fun {_ _ φ j} k X => (h φ j).1 k ▸ c φ X⟩
  · rw [c, (h 1 0).1 (zpow_zero _).symm, x.frob_zero]; rfl
  · exact (o 1 X).trans (congrArg _ (𝓜.act.one_apply X))
  · simp only [SitedFieldEmbedding.comp_apply, c]; rw [← x.frob_add, (h (φ * ψ) (d ψ + d φ)).1 (by rw [add_comm, zpow_add, ← e, ← e]; rfl)]
  · simp only [SitedFieldEmbedding.comp_apply, o]; rw [← 𝓜.act.mul_apply]; rfl
  refine (PartialFieldEmb.continuity_apply.1 (𝓞.mem_subField (N := PartialFieldEmb.continuity fun φ => (f φ).toPartialFieldEmb ⊤) (fun X => ?_) (fun T _ ψ => ?_) X)).2
  all_goals refine PartialFieldEmb.continuity_apply.2 ⟨trivial, ?_⟩
  · exact ((continuous_of_discreteTopology (f := fun j => 𝓞.const (x.frob j X))).comp cont).congr fun φ => (c φ X).symm
  · exact (𝓞.old.toEmb.isometry.continuous.comp ((𝓜.act.continuous _).comp (continuous_subtype_val.subtype_mk _))).congr fun φ => (o φ _).symm

end Gauss
end SteinbergRankThree

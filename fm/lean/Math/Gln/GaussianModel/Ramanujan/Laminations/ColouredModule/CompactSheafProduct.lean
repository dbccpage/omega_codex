import Gln.GaussianModel.Ramanujan.Laminations.ColouredModule.Regular
import Gln.GaussianModel.Ramanujan.Laminations.ColouredModule.Functoriality
import Gln.GaussianModel.Ramanujan.Sheaf.HilbertPolynomial
import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.ClosedSubscheme
import Gln.GaussianModel.Ramanujan.Variety.Smooth.FrobeniusFlat

noncomputable section

namespace RamanujanBound.Start

open CategoryTheory Limits Variety GrMod LeafTransversalData Filter Topology

theorem tendsto_of_ray {G ι : Type} [AddCommGroup G] {l : Filter ι} {f : ι → G → ℝ} {P : G → ℝ} {g h : G} {n : ℕ} (hf : ∀ i, (fwdDiff h)^[n] (f i) = 0)
    (hP : (fwdDiff h)^[n] P = 0) (H : ∀ᶠ j : ℕ in atTop, Tendsto (f · (g + j • h)) l (𝓝 (P (g + j • h)))) (j : ℕ) :
    Tendsto (f · (g + j • h)) l (𝓝 (P (g + j • h))) := by
  induction n generalizing f P j with
  | zero => simp_all [tendsto_const_nhds]
  | succ n ih =>
    have step := ih (f := fun i => fwdDiff h (f i)) hf hP ((H.and ((tendsto_add_atTop_nat 1).eventually H)).mono fun j a => by
      simpa only [succ_nsmul, fwdDiff, add_assoc] using a.2.sub a.1)
    obtain ⟨m, a, le⟩ := (H.and (eventually_ge_atTop j)).exists
    induction le using Nat.decreasingInduction with
    | self => exact a
    | of_succ j _ a => simpa [succ_nsmul, fwdDiff, add_assoc] using a.sub (step j)

variable {k : Type} [Field k] {X : Variety k} [X.Projective] (V : X.Mod) [Module.Finite X.A V]

theorem rank_rTensor_map {C D : Type*} [Category C] [Abelian C] [Category D] [Abelian D] [SemiLength D] (T : C ⥤ D) [T.Additive]
    [PreservesFiniteColimits T] {E F : X.Sheaf C} (f : E ⟶ F) (a) : rank ((rTensor V ((mapCoefficientsFunctor _ T).map f)).app a) = rank (T.map ((rTensor V f).app a)) :=
  rank_congr (asIso ((E.tensorMap V T).app a)) (asIso ((F.tensorMap V T).app a)) (GrMod.congr_app (rTensor_tensorMap ..) a).symm

variable [PerfectField k] (p : ℕ) [hp : Fact p.Prime] [CharP k p] (e : ℕ)

omit [PerfectField k] in
theorem exists_push : ∃ u : (X.frobenius p e).push X.O ⟶ (X.frobenius p e).push (whole X), X.IsoOn .univ u.hom := by
  obtain ⟨u, i⟩ : ∃ u : X.O ⟶ whole X, X.IsoOn .univ u.hom := by rw [whole]; exact ⟨_, X.O.isoOn_univ_toH_hom⟩
  obtain ⟨n, q⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero e hp.out.ne_zero)
  refine ⟨Map.pushMap _ u, fun x z => ⟨Mod.injOn_of_deg _ (fun x z d m hm h => ?_) x z, Mod.surjOn_of_deg _ (fun x z d m hm => ?_) x z⟩⟩
  · obtain ⟨s, hs, a⟩ := (Mod.injOn_iff u).1 (fun x z => (i x z).1) x z (Map.fromPush _ _ m) (by rw [← Map.fromPush_pushMap, h, map_zero])
    exact ⟨_, hs, Map.push_eq _ (Mod.smul_mem _ s.mem hm) (zero_mem _) (by rw [map_smulₛₗ, frobenius_ring, q, pow_succ, mul_smul, a, smul_zero, map_zero])⟩
  · obtain ⟨s, hs, m', a⟩ := (Mod.surjOn_iff u).1 (fun x z => (i x z).2) x z (Map.fromPush _ _ m)
    exact ⟨_, hs, Map.exists_pushMap _ u (Mod.smul_mem _ s.mem hm) ⟨s.val ^ n • m', by rw [map_smul, a, map_smulₛₗ, frobenius_ring, q, pow_succ, mul_smul]⟩⟩

omit [PerfectField k] in
theorem exists_roots : Nonempty ((roots X p e 0).mod (forget₂ _ (ModuleCat k)) ≅ (X.frobenius p e).push (whole X)) := by
  let i (a) : Part p X e a ≃ₗ[k] (whole X).deg ((X.frobenius p e).deg a) := .ofEq _ _ (by simp)
  refine ⟨Mod.isoOfBijective ((roots X p e 0).descHom _ _ (fun a => ((X.frobenius p e).toPush _ a).comp (i a).toAddMonoidHom) (fun a b x h m => ?_)
    fun _ _ => Map.toPush_mem ..) ⟨(Mod.injective_iff _).2 fun a m h z => ?_, (Mod.surjective_iff _).2 fun a m h => ?_⟩⟩
  · refine Map.push_eq _ (Map.toPush_mem ..) (Mod.smul_mem' _ h (Map.toPush_mem ..)) ((Map.fromPush_toPush ..).trans ?_)
    rw [map_smulₛₗ, restrict_act _ _ _ _ h]
    refine .trans ?_ (congrArg _ (Map.fromPush_toPush ..).symm)
    change (((sections X).act (p ^ e • a + 0) (p ^ e • b + 0) (x ^ p ^ e)).hom.hom m).1 = _
    rw [mk'_act (by simpa [smul_sub] using X.pow_mem h (p ^ e))]; rfl
  · obtain ⟨m, rfl⟩ := (GrMod.mem_deg ..).1 h
    rw [descHom_of] at z
    exact (of_eq_zero ..).2 (Subtype.ext ((Map.fromPush_toPush _ _ (i a m)).symm.trans ((congrArg _ z).trans (map_zero _))))
  · obtain ⟨m, rfl⟩ := (Map.mem_push ..).1 h
    exact ⟨(roots X p e 0).of _ a ((i a).symm m), descHom_of ..⟩

theorem finrank_roots (a) : Module.finrank k ((roots X p e 0).tensorObj V a) = Module.finrank k ((V.tensor ((X.frobenius p e).push (whole X))).deg a) := by
  let U := forget₂ (FGModuleCat.{0} k) (ModuleCat k)
  let E := (roots X p e 0).tensor V
  obtain ⟨i⟩ := exists_roots (X := X) p e
  have j : E.mod U ≅ _ := (Mod.isoOfBijective (M := V.tensor _) ⟨_, (roots X p e 0).tensorElements_mem V U⟩ (tensorElements_bijective ..)).symm ≪≫
    Mod.tensorCongr (.refl V) i
  rw [← (Mod.partEquiv j a).finrank_eq]
  have act (c : k) : E.act a a (algebraMap k X.A c) = c ^ p ^ e • 𝟙 _ := tensor_ext fun b v hv => by
    have m (c : k) (g) : algebraMap k X.A c ∈ X.deg (g - g) := by simpa using SetLike.algebraMap_mem_graded X.deg c
    have : (roots X p e 0).act b b (algebraMap k X.A c) = c ^ p ^ e • 𝟙 _ := by
      rw [restrict_act _ _ _ _ (m c b), frobenius_ring, ← map_pow]
      change (sections X).act (p ^ e • b + 0) (p ^ e • b + 0) _ = _
      rw [mk'_act (m ..)]
      exact FGModuleCat.hom_ext (LinearMap.ext fun x : Part p X e b => Subtype.ext (algebraMap_smul X.A (c ^ p ^ e) x.1))
    refine (tmul_act' _ V hv _).trans ?_
    rw [← act_tmul _ (m c b), this, Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]
  refine congrArg Cardinal.toNat (rank_eq_of_equiv_equiv (iterateFrobeniusInv k p e) (M := U.obj (E.obj a))
    (.ofBijective ((E.of U a).codRestrict ((E.mod U).deg a) (E.of_mem U)) ⟨fun _ _ h => E.of_injective U a congr(($h).1),
      fun m => ((GrMod.mem_deg ..).1 m.2).imp fun _ => Subtype.ext⟩) (iterateFrobeniusEquiv k p e).symm.bijective fun c m => Subtype.ext ?_)
  change E.of U a (c • m) = iterateFrobeniusInv k p e c • E.of U a m
  rw [← algebraMap_smul X.A (iterateFrobeniusInv k p e c), E.smul_of U (SetLike.algebraMap_mem_graded X.deg _) (zero_add a), act,
    show iterateFrobeniusInv k p e c ^ p ^ e = c from (iterateFrobeniusEquiv k p e).apply_symm_apply c]; rfl

variable {V} {I : Ideal X.A} (sm : X.SmoothAlong I) (supp : X.supp V ⊆ X.zeros I)

include sm supp in
theorem euler_roots : ∀ᶠ a in X.large, ∀ᶠ e in atTop,
    (V.tensor ((X.frobenius p e).push X.O)).euler a = Module.finrank k ((roots X p e 0).tensorObj V a) := by
  obtain ⟨B, H⟩ := V.exists_good_tensor
  filter_upwards [B.eventually_all.2 fun b _ => (tendsto_add_large b).eventually Seed.large_ample] with a h
  filter_upwards [B.eventually_all.2 fun b m => (tendsto_pow p).eventually (good_whole (h b m))] with e h
  obtain ⟨u, i⟩ := exists_push (X := X) p e
  rw [finrank_roots, Mod.euler_congr (Mod.tensorMap (𝟙 V) u) (i.lTensor (Q := V))]
  refine ((Mod.good_congr (Mod.tensorComm _ V).hom (TensorProduct.comm ..).bijective).1 (H _ (fun x => ?_) a fun b m => ?_)).euler
  · by_cases z : x ∈ X.supp V
    · exact .inl ((IsoOn.flatOn_iff fun x _ => i x trivial).1 (RegularAlong.flatOn_push_frobenius p sm.regular e) x (supp z))
    · have := notMem_supp_iff_stalk.1 z
      exact .inr inferInstance
  · exact (Map.Tight.same_push (Map.tight_of_le _ ((X.map_frobenius_le p e _).trans
      ((Ideal.pow_le_self (pow_ne_zero e hp.out.ne_zero)).trans Ideal.le_radical)))).good.1 (h b m)

namespace Seed

variable {p} {U : Type} [AddCommGroup U] [Module k U] {δ : X.G} {D : ℕ → LenCat k} {R : ℕ → Type} [∀ e, Ring (R e)] [∀ e, Algebra k (R e)]
  [X.Integral] (S : Seed p X U δ D R)

variable (V) in
theorem tendsto_rank_tensor (f : ∀ e, S.W e ⟶ S.W e) (a) : Tendsto (fun e => Module.finrank k ((roots X p e 0).tensorObj V a) * rank (f e))
    (hyperfilter ℕ) (𝓝 (rank ((rTensor V (S.hom S f)).app a))) := by
  let φ (e) := (roots X p e 0).mapNat (timesNat (iterateFrobeniusInv k p e) (f e))
  let Φ : S.levels.family 0 ⟶ S.levels.family 0 :=
    ⟨fun b => BddFamily.homMk fun e => (φ e).app b, fun a b x => BddFamily.hom_ext fun e => (φ e).comm a b x⟩
  rw [show S.hom S f = (mapCoefficientsFunctor _ (NullSerreQuotient.Q _)).map Φ from rfl, rank_rTensor_map, rank_map (NullSerreQuotient.Q _), one_mul]
  refine (BddFamily.tendsto_rank _).congr fun e => (rank_rTensor_map V (BddFamily.eval _ _ e) Φ a).symm.trans ?_
  let i := asIso (((roots X p e 0).tensorMap V (timesLeft (iterateFrobeniusInv k p e) (S.W e))).app a)
  refine .trans (rank_congr (f := (rTensor V (φ e)).app a) i i (tensor_ext fun b v _ => ?_)) (rank_timesMap (iterateFrobeniusInv k p e) (f e))
  exact (tmul_tensorMap_assoc ..).trans (((timesNat _ (f e)).naturality _).trans ((tmul_rTensor_assoc V (φ e) ..).trans (_ ≫= tmul_tensorMap ..)).symm)

variable (V) in
theorem tendsto_len_tensor (a) :
    Tendsto (fun e => Module.finrank k ((roots X p e 0).tensorObj V a) * len (S.W e)) (hyperfilter ℕ) (𝓝 (len ((S.sheaf.tensor V).obj a))) := by
  simpa only [hom_id, rTensor_id, id_app, rank_id] using S.tendsto_rank_tensor V (fun _ => 𝟙 _) a

variable (V) in
theorem rank_tensor {f : ∀ e, S.W e ⟶ S.W e} {c : ℝ} (h : ∀ e, rank (f e) = c * len (S.W e)) (a) :
    rank ((rTensor V (S.hom S f)).app a) = c * len ((S.sheaf.tensor V).obj a) :=
  tendsto_nhds_unique (S.tendsto_rank_tensor V f a) (((S.tendsto_len_tensor V a).const_mul c).congr fun e => by rw [h]; ring)

include sm

theorem regularNear : S.sheaf.RegularNear (X.zeros I) := regularNear_of_flat _ (S.flatOn sm)

include supp in
theorem tendsto_euler (g) : Tendsto (fun e => ((V.tensor ((X.frobenius p e).push X.O)).euler g : ℝ) / (p ^ e : ℕ) ^ X.dim * S.size) (hyperfilter ℕ)
    (𝓝 ((S.sheaf.tensor V).euler g)) := by
  have := (S.regularNear sm).out V supp
  obtain ⟨h, hh⟩ := Projective.exists_polarises (X := X)
  obtain ⟨n, z⟩ := (S.sheaf.tensor V).isHilbert.exists_iterate h
  have cast (c : ℝ) (n) (f : X.G → ℤ) : (fwdDiff h)^[n] (fun a => f a / c * S.size) = fun a => (List.replicate n h).foldr fwdDiff f a / c * S.size := by
    induction n with
    | zero => rfl
    | succ n e => rw [Function.iterate_succ_apply', e]; ext; simp only [List.replicate_succ, List.foldr_cons, fwdDiff]; push_cast; ring
  convert tendsto_of_ray (f := fun e a => ((V.tensor ((X.frobenius p e).push X.O)).euler a : ℝ) / (p ^ e : ℕ) ^ X.dim * S.size) (g := g)
    (fun e => ?_) (Hilbert.iterate_of_le z (n.le_add_right (X.dim + 1))) ?_ 0 using 1
  iterate 2 simp only [zero_smul, add_zero]
  · rw [cast, Coherent.fwdDiff_euler .of_finite _ fun x _ => by have := x.dim_le; simp; omega]; ext; simp
  filter_upwards [(hh.tendsto_large g).eventually ((euler_roots p sm supp).and (S.sheaf.tensor V).isHilbert.eq)] with j H
  rw [H.2]
  refine (S.tendsto_len_tensor V _).congr' ((H.1.filter_mono Nat.hyperfilter_le_atTop).mono fun e h => ?_)
  simp only [h, S.len_W, Int.cast_natCast]; ring

end Seed

end RamanujanBound.Start

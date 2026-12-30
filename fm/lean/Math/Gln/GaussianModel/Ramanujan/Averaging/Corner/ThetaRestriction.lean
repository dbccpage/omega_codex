import Gln.GaussianModel.Ramanujan.Averaging.Corner.ChartFactorisation
import Gln.GaussianModel.Ramanujan.Averaging.DescentVariety.Cohomology
import Gln.GaussianModel.Ramanujan.Averaging.CornerPoleBound
import Gln.GaussianModel.Ramanujan.Laminations.Theta.Action

noncomputable section

namespace RamanujanBound.Average.Corner

open CategoryTheory Limits Variety GrMod Function Filter Topology Theta

attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits

variable {k K S : Type} [Field k] [Field K] [Ring S] {P : Variety k} [P.Projective] {B : P.Params} {β : B.generic.CMBound}

open Params in
theorem flatOn_mod {C : Type} [SmallCategory C] [Abelian C] {E : P.Sheaf C} (h : E.OnGeneric B β) (I : Ideal P.A) [P.Homog I] [G : B.Good I]
    (U : C ⥤ ModuleCat.{0} S) [U.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U] : P.FlatOn (P.zeros I) (E.mod U) := by
  obtain ⟨N, h, rfl⟩ := h
  have := G.integral
  exact (family B).flatOn_of_isCohenMacaulay isGeneric h ⟨injective_incl U B.genericMap N injective_id, surjective_incl U _ N surjective_id⟩ G.smooth

theorem exists_vertical {x : P.Point} (h : ¬ (family B).Horizontal x) : ∃ s : P.Form, s.val ∈ x.ideal ∧ ∀ z, (family B).Horizontal z → s.val ∉ z.ideal := by
  by_cases d : (family B).denom.val ∈ x.ideal
  · exact ⟨_, d, fun z h => (family B).denom_notMem.2 h.den_notMem⟩
  rw [Family.Horizontal, algebraicIndependent_iff] at h; push Not at h
  obtain ⟨q, e, n⟩ := h
  refine ⟨(family B).homog q, ?_, fun z h => ?_⟩ <;> rw [← Ideal.algebraMap_residueField_eq_zero]
  · obtain ⟨m, E⟩ := ((family B).over_coord ((family B).denom_notMem.1 d)).homog q
    exact E.trans (mul_eq_zero_of_left e _)
  · obtain ⟨m, E⟩ := ((family B).over_coord h.den_notMem).homog q
    exact E.trans_ne (mul_ne_zero (mt (algebraicIndependent_iff.1 h q) n)
      (pow_ne_zero _ (mt Ideal.algebraMap_residueField_eq_zero.1 ((family B).denom_notMem.2 h.den_notMem))))

variable [Algebra k K] [P.Integral] {Γ Ω : Type} [Group Γ] {π : P.Covering Γ} [MeasurableSpace Ω] [MulAction Γ Ω] {𝒞 : Colours Ω} [𝒞.Invariant Γ]
  {R : Roots B} {A : Type} [Fintype A] {D D' : LenCat K} (M : Mean A D D') (l : A → Lifted D R π 𝒞) {n : ℕ} (G : Graph (horizontal B π.I) n) {p : ℕ}
  [Fact p.Prime] (F : P.Frames p π.I) {C : ℕ → LenCat K} (T : ∀ n, LenFunctor K D' (C n) (((p : ℝ) ^ n) ^ P.dim)⁻¹) (Q : π.Patch)

theorem frame_mem (i) : F.s i ∈ P.deg (F.a + F.a) := by simpa only [F.zero] using ((F.level 0 0).frame i).s_mem

theorem frame_covers : ∀ x ∈ π.Z, ∃ i, F.s i ∉ x.ideal := (F.zero 0).2 ▸ (F.level 0 0).covers

theorem lies_corner : R.Lies G ((F.theta (R.toBase n) T).obj (corner M l G)).el := (Roots.Lies.mean M fun a => (l a).onFibre.lies G).theta F T _

theorem lies_chart : R.Lies G ((F.theta (R.toBase n) T).obj (cornerChart M l G Q).M).el :=
  Roots.Lies.theta (M := (cornerChart M l G Q).M) F T (Roots.Lies.mean M fun a => ((l a).onFibre_sec Q).lies G) _

variable {D'' : LenCat K} {Θ : (R.stage n).Sheaf D' ⥤ (R.stage n).Sheaf D''} (T' : LenFunctor K D' D'' 1)
  (sim : ∀ i, Nonempty (Theta.Similar Θ (mapCoefficientsFunctor _ T'.toFunctor) ((R.toBase n).deg F.a) ((R.toBase n).ring (F.s i))))

include sim in
theorem reduces [B.Good π.I] (h : ∀ a, (l a).E.OnGeneric B β) (U : D'' ⥤ ModuleCat.{0} S) [U.Additive] [PreservesFiniteLimits U]
    [PreservesFiniteColimits U] {x} (z : x ∈ horizontal B π.I) :
    Reduces x Q.J (modMap U (R.stageRestrictionFunctor.map (Θ.map (cornerJet M l G Q)))) := by
  obtain ⟨i, o⟩ := frame_covers F x z.1
  exact reduces_mean M U (LeftInverse.injective (R.δ_deg G)) (s := ⟨_, _, frame_mem F i⟩) (sim i).some rfl o _ fun a =>
    (reduces_jet _ ((l a).saturated (onPatch Q)) ((flatOn_mod (h a) π.I _).mono fun _ h => h.1) z).of_iso _ ((l a).onFibre.resIso G)
      (((l a).onFibre_sec Q).resIso G) (Roots.OnFibre.resIso_natural ..)

theorem term_H (le : π.I ≤ Q.J) (l : Lifted D R π 𝒞) (U : D ⥤ ModuleCat.{0} S) [U.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U] {h : P.G}
    (hh : P.Polarises h) (b) : ∀ᶠ m : ℕ in atTop, ∀ i, ((((l.onFibre_sec Q).spread G).mod U).H (i + 1)).deg (b + m • (R.toBase n).deg h) = ⊥ := by
  have := GrMod.IsRegular.of_iso ((l.onFibre_sec Q).resIso G).symm
  refine (eventually_large.1 (isRegular_mod (E := R.res ((l.onFibre_sec Q).spread G)) (𝟭 D) U) h hh (R.δ G b)).mono fun m good i => ?_
  have lies : R.Lies G (((l.onFibre_sec Q).spread G).mod U) := ((l.onFibre_sec Q).lies G).mod (𝟭 D) U
  refine (lies.H_eq_bot_iff (bijOn_incl U (R.toBase n) _) (r := 1) fun x hx m => ?_).2 (by rw [map_add, map_nsmul, R.δ_deg]; exact good.higher i)
  rw [← P.O.sum_proj x, map_sum, Finset.sum_smul]
  refine Finset.sum_eq_zero fun g _ => mod_induction (fun a m => ?_) (by simp +contextual) m
  rw [smul_of _ _ ((R.toBase n).map_mem (P.O.proj_mem g x)) rfl, show ((l.onFibre_sec Q).spread G).act _ _ _ = 0 from
    (l.chart G Q).kills a ((R.toBase n).deg g + a) _ (P.O.proj_mem_of_mem (le (pow_one π.I ▸ hx)) g)]
  simp

include sim in
theorem chart_H (le : π.I ≤ Q.J) (kills : ∀ j ∈ Q.J, ∀ m : (Θ.obj (cornerChart M l G Q).M).el, (R.toBase n).ring j • m = 0)
    {h : P.G} (hh : P.Polarises h) (b) :
    ∀ᶠ m : ℕ in atTop, ∀ i, ((Θ.obj (cornerChart M l G Q).M).el.H (i + 1)).deg (b + m • (R.toBase n).deg h) = ⊥ := by
  obtain ⟨r, top⟩ := exists_H_eq_zero (X := R.stage n)
  have mem (i) := map_add (R.toBase n).deg .. ▸ (R.toBase n).map_mem (frame_mem F i)
  filter_upwards [(Set.finite_Iic (r * (r + 1))).eventually_all.2 fun j _ => eventually_all.2 fun a =>
    term_H G Q le (l a) ((M.T a).toFunctor ⋙ T'.toFunctor ⋙ FreydMitchellEmbedding _) hh
      (b - j • ((R.toBase n).deg F.a + (R.toBase n).deg F.a) + (R.toBase n).deg F.a)] with m z j
  refine Mod.H_eq_bot_of_killed mem ?_ (top _) r _ (fun e le i j c hc => smul_H M (FreydMitchellEmbedding _) (sim i).some (mem i)
    (S := fun a => ((l a).onFibre_sec Q).spread G) (fun a => by convert z e le a j using 2; abel) hc) j (by simp)
  refine (avoids_univ (s := Sum.elim (fun i => (R.toBase n).form ⟨_, _, frame_mem F i⟩) fun s : {s : P.Form // s.val ∈ π.I} => (R.toBase n).form s)).1
    (fun y _ => ?_) |>.trans (Ideal.radical_mono (Ideal.span_le.2 (Set.range_subset_iff.2 (Sum.forall.2
      ⟨fun i => Ideal.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩), fun s => Ideal.mem_sup_right (Module.mem_annihilator.2 (kills _ (le s.2)))⟩))))
  by_cases z : (R.toBase n).pt y ∈ π.Z
  · obtain ⟨i, o⟩ := frame_covers F _ z
    exact ⟨.inl i, mt ((R.toBase n).mem_pt (frame_mem F i)).2 o⟩
  · obtain ⟨s, i, o⟩ := exists_form z
    exact ⟨.inr ⟨s, i⟩, mt ((R.toBase n).mem_pt s.mem).2 o⟩

theorem term_rank (l : Lifted D R π 𝒞) (c : 𝒞) (e : ℕ) (g : P.G) :
    letI S := (F.level e 0).system (R.toBase n)
    kerRank (fun i j => ((l.onFibre_sec Q).spread G).act ((R.toBase n).deg g + S.d) ((R.toBase n).deg g + S.e) (S.r i j))
      ((Roots.OnFibre.spreadMap G _ (l.onFibre_sec Q) (l.col.e (onPatch Q) c)).app _) = rank ((l.col.e ((F.dual e).times (onPatch Q)) c).app g) := by
  rw [(F.dual e).rank_colour _ _ l.col]
  have (a a' b b') (h : (R.toBase n).deg a = b) (h' : (R.toBase n).deg a' = b') (m : ∀ i j, ((F.level e 0).system (.id P)).r i j ∈ P.deg (a' - a)) :
      kerRank (fun i j => ((l.onFibre_sec Q).spread G).act b b' (((F.level e 0).system (R.toBase n)).r i j))
        ((Roots.OnFibre.spreadMap G _ (l.onFibre_sec Q) (l.col.e (onPatch Q) c)).app b) =
      kerRank (fun i j => (l.E.sec (onPatch Q).V).act a a' (((F.level e 0).system (.id P)).r i j)) ((l.col.e (onPatch Q) c).app a) := by
    subst h h'
    refine kerRank_congr ((GrMod.eval P.deg D a).mapIso ((l.onFibre_sec Q).resIso G)) ((GrMod.eval P.deg D a').mapIso ((l.onFibre_sec Q).resIso G))
      (fun i j => ?_) (by exact GrMod.congr_app ((l.onFibre_sec Q).resIso_natural G (l.onFibre_sec Q) (l.col.e (onPatch Q) c)) a)
    have := ((l.onFibre_sec Q).resIso G).hom.comm a a' (((F.level e 0).system (.id P)).r i j)
    rwa [restrict_act _ _ _ _ (m i j)] at this
  exact this _ _ _ _ (map_add ..) (map_add ..) (((F.level e 0).system (.id P)).mem' g)

theorem tendsto_rank (c : 𝒞) (g : P.G) :
    Tendsto (fun e => (∑ a, M.w a * rank (((l a).col.e ((F.dual e).times (onPatch Q)) c).app g)) / ((p : ℝ) ^ e) ^ P.dim) (hyperfilter ℕ)
      (𝓝 (rank (((F.theta (R.toBase n) T).map ((cornerChart M l G Q).e c)).app ((R.toBase n).deg g)))) := by
  refine (F.tendsto_rank _ T _ _).congr fun e => ?_
  rw [Frames.termMap, System.rank_map_eq_mul_kerRank, inv_mul_eq_div]
  simp only [← term_rank G F Q]
  let u (a) := Roots.OnFibre.spreadMap G ((l a).onFibre_sec Q) ((l a).onFibre_sec Q) ((l a).col.e (onPatch Q) c)
  rw [← kerRank_mean M _ (fun a => (u a).app _) (fun a => (u a).app _) fun a _ _ => (u a).comm ..]; rfl

end RamanujanBound.Average.Corner

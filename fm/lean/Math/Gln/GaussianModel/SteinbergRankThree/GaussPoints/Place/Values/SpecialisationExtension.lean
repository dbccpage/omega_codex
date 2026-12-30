import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Place.Values.Defs
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.PointTypes.BlockRanks
import Gln.GaussianModel.RankTwo.SecondReduction.Eigenvalues.PointExtension

noncomputable section
namespace SteinbergRankThree.Gauss
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField

variable {L F : Lin} [Tensor L] [ValuedField L] [Tensor F] {ι κ I : Type} [Finite ι] [Finite κ]

theorem Values.rk_inf_divided (c : SitedFieldEmbedding L F) (s) (f : Mat ι κ) (X : F.Sub ι) : rk (X.comap .fst ⊓ Eigen.divided (c (scalarGraph s)) f) = rk X := by
  have e := Eigen.graph_inv_smul ((Prevaluation.of L).ne_zero s) f
  rw [Prevaluation.val_power_of, graph_scalarMap, Prevaluation.scalarRel_unit] at e
  rw [← Eigen.map_divided c.toHom, ← e, Hom.map_graph, PSpec.rk_comap_fst_inf]; simp

theorem Values.eq_red {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] [Nonempty ι] {c : SitedFieldEmbedding L F} {j : SitedFieldEmbedding L Ω} {j' : SitedFieldEmbedding L.Res Ω'} {ξ : Galois.Point F Ω}
    {z : Galois.Point F Ω'} (o : ∀ X : L.Sub (ι ⊕ Unit), ξ (c X) = j X ∧ z (c X) = j' (red X)) (h : ∀ (X : F.Sub Unit) Y, ξ X = j Y → z X = j' (red Y))
    {X : F.Sub ι} {Y} (e : ξ X = j Y) : z X = j' (red Y) := by
  obtain ⟨Φ, p, m⟩ := (const_isRich (K := L)).packings ι
  obtain ⟨S, s, x⟩ := exists_on X
  have y : On S Y := j.on_iff.1 (e ▸ ξ.on x)
  obtain ⟨g, -, off⟩ := exists_perm_off s (Class.top (On (L := L) _) (ι := Unit)) Φ
  replace p := p.perm g
  replace m := Data.const.perm_mem g m
  generalize perm g Φ = Φ at p m off
  have q : IsPacking (red Φ) := (Prevaluation.of L).constants.extends.toFound.isPacking m p
  have i : Indep X (c Φ) := by have := c.on off; sites
  have k := h (pack (c Φ) X) (pack Φ Y) (by rw [point_pack ξ (p.hom c.toHom) ((o Φ).1 ▸ p.hom j.toHom) i, (o Φ).1, e, Hom.map_pack])
  rw [point_pack z (p.hom c.toHom) ((o Φ).2 ▸ q.hom j'.toHom) i, point_pack red p q (X := Y) (by sites), (o Φ).2, Hom.map_pack] at k
  have := z.on x; have := j'.on (red.on y); have := j'.on (red.on off)
  simpa [k, Nat.card_pos.ne'] using ((q.hom j'.toHom).dist_pack (X := z X) (X' := j' (red Y)) (by sites) (by sites)).symm

theorem exists_valued_point [Complete F] (c : SitedFieldEmbedding L F) {k : SubField F} (e : k = c.range) (o : ⊤ ≤ old k) (ext : ∀ B : Fibre k, B.Extends)
    {A : I → F.Sub Unit} {Y : I → L.Sub Unit} (h : Specialises (.refl k) A fun i => c (Y i)) :
    ∃ (V : ValuedExt L) (x : Galois.Point F V.Ω), x.Over c V.emb ∧ ∀ i, x (A i) = V.emb (Y i) := by
  subst e
  have _ : KeepsPackings c.invOn.toPPoint := ⟨fun ι _ _ =>
    let ⟨Φ, p, _⟩ := exists_packing_red L ι; ⟨c Φ, p.hom c.toHom, c.range_self Φ, by simpa⟩⟩
  have _ : KeepsPackings (((red (K := L)).toPPoint ⊤).comp c.invOn.toPPoint fun _ _ _ _ => trivial) := ⟨fun ι _ _ =>
    let ⟨Φ, p, q⟩ := exists_packing_red L ι; ⟨c Φ, p.hom c.toHom, c.range_self Φ, by simpa⟩⟩
  obtain ⟨⟨Ω, j, ξ, const⟩, val⟩ := Fibre.Extends.exists_pt (ext { κ := L, c := c.invOn.toPPoint }) (A := A) (Y := Y) ⟨by simpa using h.rk_eq, by
    rintro α _ p g _ ⟨X, -, rfl⟩
    refine (h.le_pi p g (c.range_self X)).trans_eq ?_
    rw [← c.rk_eq]; simp⟩
  replace const {ι : Type} [Finite ι] (X : L.Sub ι) : ξ (c X) = j X := by simpa using const (c.range_self X)
  obtain ⟨⟨Ω', j', z, const'⟩, val'⟩ := Fibre.Extends.exists_pt (ext { κ := L.Res, c := (red.toPPoint ⊤).comp c.invOn.toPPoint fun _ _ _ _ => trivial })
    (A := fun p : {p : F.Sub Unit × L.Sub _ // ξ p.1 = j p.2} => p.1.1) (Y := fun p => red p.1.2) ⟨fun p => by simpa using congrArg rk p.2.symm, by
    rintro α _ p g _ ⟨X, -, rfl⟩
    have a := ξ.le_rk_inf (.pi fun a => perm (p a) (g a).1.1) (c X)
    have b := red.le_rk_inf (.pi fun a => perm (p a) (g a).1.2) X
    rw [← j.rk_eq] at b
    refine a.trans (le_trans (le_of_eq ?_) (b.trans_eq ?_))
    · simp [const, fun a => (g a).2]
    · simp⟩
  replace const' {ι : Type} [Finite ι] (X : L.Sub ι) : z (c X) = j' (red X) := by simpa using const' (c.range_self X)
  obtain ⟨V, x, k, t⟩ := Eigen.Over.exists_valued_extension_test_eq_integral (j := c) (z := z) (fun X Y => by rw [const', const', ← j'.map_sup, j'.rk_eq]) fun _ => o trivial
  have key {X : F.Sub (Unit ⊕ Unit)} {X' : L.Sub _} (e : ξ X = j X') (f : Mat _ Unit) : rk ((x X).map f) = rk (X'.map f) := by
    have this (s : ℝ) : Eigen.count c z s f X = Eigen.count (.id L) red s f X' := by
      have r := Values.rk_inf_divided (.id L) s f X'
      have v : z (X.comap .fst ⊓ Eigen.divided (c (scalarGraph s)) f) = j' (red (X'.comap .fst ⊓ Eigen.divided (scalarGraph s) f)) :=
        Values.eq_red (fun X => ⟨const X, const' X⟩) (fun X Y e => val' ⟨(X, Y), e⟩) <|
          ξ.eq_of_le ((ξ.inf_le ..).trans (by rw [ξ.map_comap_fst, ← Eigen.map_divided c.toHom, const, e]; simp))
          (by rw [j.rk_eq, Values.rk_inf_divided]; exact r.le.trans (by simpa using (congrArg rk e).ge))
      rw [Eigen.count, v, ← j'.map_comap, j'.rk_eq]; rfl
    refine tendsto_nhds_unique_of_eventuallyEq (tendsto_test_atTop f _) (tendsto_test_atTop f X') ((eventually_gt_atTop 0).mono fun θ p => ?_)
    simp only [(t f X).2 θ p, Eigen.test_eq_count f X' p, this]
  refine ⟨V, x, ⟨k⟩, fun i => ?_⟩
  have := key (X := (A i).prod (c (Y i))) (X' := (Y i).prod (Y i)) (by simp only [Lax.map_prod, const]; exact congrArg (Lin.Sub.prod · _) (val i)) (.fst + .snd)
  rw [Lax.map_prod, ← Lin.Sub.sup_eq_map, ← Lin.Sub.sup_eq_map, sup_idem, k] at this
  exact x.eq_of_le (sup_eq_right.1 (eq_of_le_of_rk_le le_sup_right (by simp [this])).symm) (by simpa using (h.rk_eq i).le)

theorem exists_valued_limit (F : Lin) [Tensor F] (l : Filter I) [l.NeBot] (V : I → ValuedExt L) : ∃ U : ValuedExt L, ∀ x : ∀ i, Galois.Point F (V i).Ω,
    ∃ ξ : Galois.Point F U.Ω, ∀ {ι : Type} [Finite ι] (X : F.Sub ι),
      (∀ Y, (∀ᶠ i in l, x i X = (V i).emb Y) → ξ X = U.emb Y) ∧ ∀ Y, (∀ᶠ i in l, x i X = x i Y) → ξ X = ξ Y := by
  obtain ⟨𝒰, _, t⟩ := exists_unbounded l
  obtain ⟨A, s⟩ := exists_valuedLimit 𝒰 fun i => (V i.1).Ω
  refine ⟨.ofPoint (A.point.comp (.ulim 𝒰 fun i => (V i.1).emb.toPoint)) (fun f X p => ?_) fun t => ?_,
    fun x => ⟨A.point.comp (.ulim 𝒰 (x ·.1)), fun X => ⟨fun Y h => ?_, fun Y h => ?_⟩⟩⟩
  · exact A.test_lim_eq (X := fun i => (V i.1).emb X) (by simp only [(V _).test_eq f X p]; exact tendsto_const_nhds)
  · rw [s]; exact congrArg A.lim (funext fun i => (V i.1).scalar t)
  · exact A.lim_congr (X := fun i => x i.1 X) (Y := fun i => (V i.1).emb Y) (t.eventually h)
  · exact A.lim_congr (X := fun i => x i.1 X) (Y := fun i => x i.1 Y) (t.eventually h)

end SteinbergRankThree.Gauss

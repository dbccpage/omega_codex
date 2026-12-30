import Gln.GaussianModel.SteinbergForms.Canonical.GaussPointTypes.PositionLaw

noncomputable section
namespace SteinbergForms.Canonical
open Filter Topology MeasureTheory Matrix
open Cover.Points (OfLabels leafLattice Pos)
open scoped MatrixGroups
variable [SteinbergRankThree.Datum]

theorem le_keeps {n j : ℕ} [n.AtLeastTwo] {H : Submonoid SL(n, ℚ_[SteinbergRankThree.Datum.ℓ])} (le : (Cover.Points.level n {j}).toSubmonoid ≤ H) {C} (c : IsCompact C) (sub : (H : Set SL(n, ℚ_[SteinbergRankThree.Datum.ℓ])) ⊆ C) :
    H ≤ Cover.Points.keeps n {j} := by
  let R := Subring.closure (H.map Matrix.SpecialLinearGroup.coeMonoidHom : Set (Matrix (Fin n) (Fin n) ℚ_[SteinbergRankThree.Datum.ℓ]))
  have mem {k} (m : k ∈ H) : k.1 ∈ R := Subring.subset_closure ⟨k, m, rfl⟩
  have off {a b : Fin n} (h : a ≠ b) : single a b (Cover.Points.step j b / Cover.Points.step j a) ∈ R := by
    have key {t : ℚ_[SteinbergRankThree.Datum.ℓ]} (e : ‖t‖ = ‖Cover.Points.step j b / Cover.Points.step j a‖) : Matrix.SpecialLinearGroup.transvection h t ∈ Cover.Points.keeps n {j} := fun _ m i l => by
      rw [Finset.mem_singleton.1 m, Matrix.SpecialLinearGroup.transvection_coe, Matrix.add_apply, single_apply, one_apply]
      split_ifs <;> simp_all [mul_div_cancel₀]
    simpa [Matrix.SpecialLinearGroup.transvection_coe] using sub_mem (mem (le ⟨key rfl, Matrix.SpecialLinearGroup.transvection_inv h (_ : ℚ_[SteinbergRankThree.Datum.ℓ]) ▸ key (norm_neg _)⟩)) R.one_mem
  have all (a b : Fin n) : single a b (Cover.Points.step j b / Cover.Points.step j a) ∈ R := by
    obtain rfl | h := eq_or_ne a b; swap; exact off h
    obtain ⟨b, h⟩ := exists_ne a
    simpa using mul_mem (off h.symm) (off h)
  intro u m _ e a b
  obtain ⟨r, p, bound⟩ := (c.image (f := fun k : SL(n, ℚ_[SteinbergRankThree.Datum.ℓ]) => k.1 a a) (Continuous.matrix_elem continuous_induced_dom a a)).isBounded.exists_pos_norm_le
  replace bound {x} (m : x ∈ R) : ‖x a a‖ ≤ r := by
    rw [Subring.mem_closure_iff, Submonoid.closure_eq] at m
    exact AddSubgroup.closure_induction (fun _ ⟨k, m, e⟩ => e ▸ bound _ ⟨k, sub m, rfl⟩) (by simp [p.le])
      (fun _ _ _ _ a b => (Padic.nonarchimedean ..).trans (max_le a b)) (by simp) m
  have pow (k : ℕ) : single a a ((Cover.Points.step j a * u.1 a b / Cover.Points.step j b) ^ k) ∈ R := by
    induction k with
    | zero => simpa using all a a
    | succ k h => convert mul_mem (mul_mem h (mem m)) (all b a) using 1; rw [single_mul_mul_single]; congr 1; ring
  rw [Finset.mem_singleton.1 e, ← div_le_one (by simp), ← norm_div]
  exact not_lt.1 fun l => let ⟨k, h⟩ := pow_unbounded_of_one_lt r l; h.not_ge (by simpa using bound (pow k))

variable [Datum] (c : Local.Choice) {j : ℕ} {f : C(Position, ℂ)} (inv : OfLabels (leafLattice c.𝔭) {j} (f <| Types.place c ·)) {p q : Position} (ne : f p ≠ f q)
include inv ne

theorem mem_level {u} (h : ∀ w, f (Types.place c (w * (1, u))) = f (Types.place c w)) : u ∈ Cover.Points.level n {j} := by
  let H : Subgroup SL(n, ℚ_[SteinbergRankThree.Datum.ℓ]) :=
    { carrier := {u | ∀ w, f (Types.place c (w * (1, u))) = f (Types.place c w)}, one_mem' := by simp [Prod.mk_one_one]
      mul_mem' a b w := by simpa [mul_assoc] using (b _).trans (a w), inv_mem' {u} a w := (a _).symm.trans (congrArg (f <| Types.place c ·) (by ext : 1 <;> simp)) }
  suffices ∃ C, IsCompact C ∧ (H : Set SL(n, ℚ_[SteinbergRankThree.Datum.ℓ])) ⊆ C from this.elim fun C k =>
    have l := le_keeps (H := H.toSubmonoid) (fun k m w => by simpa using inv 1 (one_mem _) k m w) k.1 k.2; ⟨l h, l (H.inv_mem h)⟩
  by_contra big
  have freq : ∃ᶠ u in cocompact _, u ∈ H := fun e => big ((mem_cocompact'.1 e).imp fun _ => .imp_right fun l _ m => l (not_not.2 m))
  have : IsArith c.rat := ⟨_, Types.unlift_of c⟩
  let g : C(Position, ℝ) := ⟨(dist (f p) <| f ·), by fun_prop⟩
  have cont : Continuous fun w => g (Types.place c w) := g.2.comp (Types.isOpenQuotientMap_place c).continuous
  have key (ψ) (i : Integrable ψ) := tendsto_nhds_unique_of_frequently_eq (tendsto_const_nhds (x := ∫ w, g (Types.place c w) * ψ w))
    ((DirectFactor.snd.mixing c.rat (g <| Types.place c ·) ψ (fun γ _ => congrArg g ((Types.place_eq c).2 ⟨_, ⟨γ, rfl⟩, rfl⟩)) cont.measurable ⟨_, fun _ => g.norm_coe_le_norm _⟩ i).comp
      (f := Prod.mk 1) (tendsto_comap_iff.2 tendsto_id)) (freq.mono fun u (m : ∀ w, _) => by simp [g, m])
  have := (cont.ae_eq_iff_eq volume continuous_const).1 <| ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun _ _ l => Measure.integrableOn_of_bounded l.ne cont.aestronglyMeasurable (.of_forall fun _ => g.norm_coe_le_norm _)) (fun _ _ l => integrableOn_const l.ne)
    (g := fun _ => ∫ w, g (Types.place c w) ∂IsLattice.prob c.rat) fun s m l => by
      simpa [← Set.indicator_mul_right s (g <| Types.place c ·), integral_indicator m, mul_comm (volume.real s)] using
        key (s.indicator fun _ => 1) ((integrableOn_const l.ne).integrable_indicator m)
  obtain ⟨⟨a, rfl⟩, b, rfl⟩ := And.intro ((Types.isOpenQuotientMap_place c).surjective p) ((Types.isOpenQuotientMap_place c).surjective q)
  exact ne (by simpa [g] using (congrFun this b).trans (congrFun this a).symm)

theorem exists_translates {C} (compact : IsCompact C) : ∃ s : Finset SL(n, ℂ), ∃ ε > 0, ∀ᶠ g in 𝓝 1, ∀ w, ∀ u ∈ C,
    (∀ h ∈ s, dist (f (.of (c.lift (w * (g, u)) * (realSplit D ∅ CM.place).sl h))) (f (.of (c.lift w * (realSplit D ∅ CM.place).sl h))) ≤ ε) → u ∈ Cover.Points.level n {j} := by
  let R := realSplit D ∅ CM.place
  have cont : Continuous c.lift := by rw [Types.lift_eq]; fun_prop
  have one (w) {u} (o : u ∉ Cover.Points.level n {j}) : ∃ h, 0 < dist (f (.of (c.lift (w * (1, u)) * R.sl h))) (f (.of (c.lift w * R.sl h))) := by
    contrapose! o
    have e : (c.lift (1, u)).1 = c.adele u.toGL := c.adele_ext (by simp) (by simp)
    have comm (h) : c.lift (1, u) * R.sl h = R.sl h * c.lift (1, u) := Subtype.ext <| R.commute_gl <| by
      simp only [e, Local.Choice.adele, MonoidHom.comp_apply, ((c.𝔭.isAt_split _).apart_real _).symm.glAt_gl, R, Commute.one_left]
    have := (R.directFactor.denseRange (NormOneGroup.of FullAdeleRing)).equalizer (g := fun x => f (.of (x * c.lift w * c.lift (1, u)))) (h := fun x => f (.of (x * c.lift w)))
      (by fun_prop) (by fun_prop) <| funext fun ⟨γ, h⟩ => by
        have := dist_le_zero.1 (o (R.slAt (c.lift w)⁻¹ * h * (R.slAt (c.lift w)⁻¹)⁻¹))
        rw [map_mul c.lift, mul_assoc, comm, ← R.conj_sl] at this
        simpa [mul_assoc] using! this
    exact mem_level c inv ne fun v => by simpa [Types.place] using congrFun this (c.lift v * (c.lift w)⁻¹)
  obtain ⟨K, k, back⟩ := (Cover.Points.isLattice_leaf (P := c.𝔭)).cocompact
  have := (k.prod (compact.diff (Cover.Points.isOpen_level (J := {j})))).mem_prod_nhdsSet_of_forall (l := (atTop ×ˢ 𝓝[>] (0 : ℝ)) ×ˢ 𝓝 1)
    (s := {x : ((Finset _ × ℝ) × _) × _ | ∃ h ∈ x.1.1.1, x.1.1.2 < dist (f (.of (c.lift (x.2.1 * (x.1.2, x.2.2)) * R.sl h))) (f (.of (c.lift x.2.1 * R.sl h)))}) fun x m => by
      obtain ⟨h, p⟩ := one x.1 m.2.2
      exact ((tendsto_fst.fst.fst.eventually (eventually_ge_atTop {h})).and ((tendsto_fst.fst.snd.mono_right nhdsWithin_le_nhds).eventually_lt
        (((by fun_prop : Continuous fun x : _ × _ × _ => dist (f (.of (c.lift (x.2.1 * (x.1, x.2.2)) * R.sl h))) (f (.of (c.lift x.2.1 * R.sl h)))).tendsto (1, x)).comp
          (tendsto_fst.snd.prodMk_nhds tendsto_snd)) p)).mono fun _ k => ⟨h, k.1 (by simp), k.2⟩
  obtain ⟨x, h, p⟩ := ((Eventually.curry (Eventually.curry this)).and (eventually_mem_nhdsWithin.prod_inr _)).exists
  refine ⟨x.1, x.2, p, h.mono fun g h w u m l => by_contra fun o => ?_⟩
  obtain ⟨_, ⟨γ, rfl⟩, i⟩ : ∃ γ ∈ leafLattice c.𝔭, γ * w ∈ K := by simpa using back w
  obtain ⟨h, m, lt⟩ := h.self_of_nhdsSet (_, u) ⟨i, m, o⟩
  have e : c.lift (Cover.Points.flip.toMonoidHom.comp c.𝔭.diag γ) = NormOneGroup.of FullAdeleRing γ := by rw [Types.lift_eq]; exact (Types.unlift c).symm_apply_eq.2 (Types.unlift_of c γ).symm
  simp only [map_mul c.lift, e, mul_assoc, Position.of_mul] at lt l; exact lt.not_ge (l h m)

end SteinbergForms.Canonical

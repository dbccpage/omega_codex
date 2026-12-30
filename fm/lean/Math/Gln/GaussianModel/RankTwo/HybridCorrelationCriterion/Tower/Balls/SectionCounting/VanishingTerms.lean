import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Balls.SectionCounting.TermApproximation
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Balls.SectionCounting.RoofFrameProduct
import Gln.GaussianModel.RankTwo.Multipliers.IdealMultipliers.Jets

namespace RankTwoForms.Hybrid.Count
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology SubsystemClass Varieties Multi
variable {A : Multi} {n : ℕ} [NeZero n] {u v : ℕ → ℕ} {ε σ : ℝ}

theorem exists_complement {Ω : Lin} [Tensor Ω] [Complete Ω] {ι : Type} [Fintype ι] (V : Variety Ω ι) {N D : Ω.Sub Unit} (n : V.const N) (d : V.field D) :
    ∃ U, V.const U ∧ U ≤ N ∧ U ⊓ D = ⊥ ∧ N ≤ U ⊔ D ∧ rk U = exc N D := by
  obtain ⟨U, c, l, z, -, e⟩ := V.rich.exists_compl_in (V.rich.swaps_iff_le_exchangeable.1 V.swaps d) n
  rw [inf_comm] at z
  refine ⟨U, c, l, z, excess_eq_zero₂.1 ?_, e⟩
  rw [sup_comm, Hulls.exc_sup_eq_sub_of_le l, excess_eq_rank_sub_rank_inf₂ U, z, e]; simp

theorem ray_eq_zero {X : Sys (MultiSurfaceFunctions n A.k)} (x : A.Fixed X) (z : NS.cls (A.var n).family (fun _ => X) = 0) (pos : ∀ i, 0 < u i) : ray A u X = 0 := by
  rw [ray, line, cls_eq_zero fun i => ?_, map_zero]
  rw [deg_line x pos, ← degree_cls x, ← NS.degree_mk, ← NS.cls, z, map_zero]

theorem exists_trivial {X : Sys (MultiSurfaceFunctions n A.k)} (x : A.Fixed X) : ∃ g : SubsystemClass (MultiSurfaceFunctions n A.k), g.whole = X ∧ g.Over (A.var n).const (A.var n).field ∧ g.share = 1 ∧
    A.Fixed g.sub ∧ ∀ u, (∀ i, 0 < u i) → ray A u g.sub = 0 := by
  obtain ⟨N, D, rfl⟩ := X.exists_rep
  obtain ⟨k, f, p⟩ := Sys.over_sys.1 (Eventually.exists x.over).choose_spec
  obtain ⟨U, c, l, z, -, e⟩ := exists_complement (A.var n) k f
  have r : exc U D = exc N D := by rw [excess_eq_rank_sub_rank_inf₂ U, z, e]; simp
  have q : Spectator (A.var n).family fun _ => sys U ⊥ := .of_const (.of_forall fun _ => ⟨U, c, by rintro rfl; simp [← e] at p, rfl⟩)
  obtain ⟨fixed, null⟩ := Shifts.rational (W := fun _ => sys U D) ⟨0, le_rfl, tendsto_const_nhds, .of_forall fun _ => ⟨U, U, ⊥, D, by simp, by simp, by simp [z]⟩⟩
    q.rational (.of_forall fun _ => Sys.over_sys.2 ⟨c, f, r ▸ p⟩)
  refine ⟨subsystemClassMk U N D, by simp, over_subsystemClassMk.2 ⟨c, l, k, f, p⟩, by simp [r, p.ne'], by rwa [sub_subsystemClassMk], fun u pos => ?_⟩
  rw [sub_subsystemClassMk, ray_eq_zero fixed (null.trans q.cls) pos]

noncomputable abbrev padding (A : Multi) (v : ℕ → ℕ) (n) [NeZero n] : Padding (A.scaled v n) where
  τ := _
  late := Filter.pi fun j : Fin n => ((A.S j).V.family.scale v).late .univ
  sys T i := A.id.sys (MultiSurfaceFunctions.prod fun j => (T j).sys i)
  κ T i := ∏ j, (T j).κ i
  width T i := (T i.1).width i.2
  isPad := (A.id.eventually_pad_product .one).mono fun _ h => h.1
  thin i := (tendsto_width_free (Finset.mem_univ i.2)).comp (tendsto_eval_pi (fun j : Fin n => ((A.S j).V.family.scale v).late .univ) i.1)
  hull := A.id.tendsto_product

variable (pos : ∀ i, 0 < u i) (top : Tendsto u (hyperfilter ℕ) atTop)

include pos top in
theorem eventually_thin (A : Multi) (n) [NeZero n] (high : Tendsto v (hyperfilter ℕ) atTop) (e : 0 < ε) :
    ∀ᶠ T in (padding A v n).late, ∃ P, Shifts (A.scaled v n) ((padding A v n).sys T) P ∧
      ∀ᶠ i in hyperfilter ℕ, A.Fixed (P i) ∧ ray A u (P i) ≤ (v i : ℝ) • ε • NS.H _ := by
  refine (eventually_pi fun _ => eventually_width_le_of_mem .univ (ε := ε / 8) (by positivity)).mono fun T thin => ?_
  choose Y _ move terms using fun j : Fin n => Label.exists_moved (K := A.ground j) (T j).rational high
  refine ⟨fun i => ∏ j, (Fun.value A.k j).sysMap (Y j i), ?_, ?_⟩
  · have (X : Sys (MultiSurfaceFunctions n A.k)) : A.id.sys X = X := by obtain ⟨N, D, rfl⟩ := X.exists_rep; simp [Hom.sys]
    simp only [Shifts, this, MultiSurfaceFunctions.prod]
    induction (Finset.univ : Finset (Fin n)) using Finset.cons_induction with
    | empty => exact .refl _
    | cons j s _ h =>
      simp only [Finset.prod_cons]
      refine Shifts.times (.of_forall fun θ p => (move j θ p).mono fun i ⟨N, D, D', a, b, d⟩ => ?_) h
      simpa [← a, ← b] using Close.map ⟨N, N, D, D', rfl, rfl, d⟩ (Fun.value A.k j)
  filter_upwards [eventually_all.2 fun j => (terms j (ε / 4) fun i => (congrFun (T j).even.deg_eq i).trans_lt (by linarith [thin j i (Finset.mem_univ _)])).2] with i h
  obtain ⟨f, r⟩ := ray_prod (u := u) (fun j => fixed_value (h j).1) .univ
  rw [r, ← sum_pullback_one pos, smul_smul, Finset.smul_sum]
  refine ⟨f, Finset.sum_le_sum fun j _ => (pullback_cls pos (h j).1).ge.trans ((pullback_le pos top (Surf.nef_cls _) Surf.Nef.zero).trans ?_)⟩
  rw [map_zero, zero_add, sub_zero]
  exact smul_le_smul_of_nonneg_right (by linarith [(h j).2]) (steady_pullback pos top ((A.S j).nef_rulings zero_le_one)).nef.nonneg

theorem Vanishing.exists_terms {K g W} {ω V ρ : NS (A.scaled u n)} (h : Vanishing (A.scaled v n) K g W) (w : (A.scaled v n).Rational W)
    (k : IsIdeal (A.scaled v n) K) (ig : IsIdeal (A.scaled v n) g) (scalar : localShare (A.scaled v n) K K ≤ 0) (cg : divisor (A.scaled v n) (K + g) ≤ 0)
    (terms : ∀ᶠ i in hyperfilter ℕ, (A.Fixed (W i) ∧ ray A u (W i) ≤ (v i : ℝ) • ω) ∧ Under A u (K i).whole ((v i : ℝ) • V) ∧ Under A u (g i).sub 0 ∧ (g i).share = 1 ∧
      ∀ {C J N D}, subsystemClassMk C N D = full (W i) * K i → (A.var n).const J → J ≤ N → exc J D ≤ σ * exc N D → N ≤ C ⊔ J ⊔ D →
        ray A u (sys (C ⊔ J) D) ≤ ray A u (W i) + (v i : ℝ) • ρ) (s0 : 0 < σ) :
    ∃ Z E, (A.scaled v n).Rational Z ∧ (A.scaled v n).Rational E ∧ NS.cls (A.scaled v n) W ≤ NS.cls (A.scaled v n) Z + divisor (A.scaled v n) K ∧
      NS.cls (A.scaled v n) W + (NS.cls (A.scaled v n) fun i => (K i).whole) ≤ NS.cls (A.scaled v n) E ∧
      ∀ᶠ i in hyperfilter ℕ, A.Fixed (Z i) ∧ Under A u (E i) ((v i : ℝ) • (ω + V)) ∧ Under A u (E i * Z i) ((v i : ℝ) • (ω + ω + ρ)) := by
  obtain ⟨N, B, G, D, J, eg, ed, null, ideal, le⟩ := h
  have f := isIdeal_full w
  have en : ∀ᶠ i in hyperfilter ℕ, W i * (K i).whole = sys (N i) (B i) := ed.mono fun _ e => by simpa using congrArg whole e.symm
  have r := (w.mul k.whole).congr en
  have sg := (isIdeal_iff r).1 ((f.mul ig).congr (eg.mono fun _ => Eq.symm))
  have sd := (isIdeal_iff r).1 ((f.mul k).congr (ed.mono fun _ => Eq.symm))
  have o := Eventually.mono r.over fun _ => Sys.over_sys.1
  obtain ⟨U, h⟩ := skolem.1 ((sg.const.and (ideal.const.and o)).mono fun i ⟨g, z, o⟩ => exists_complement (A.var n) g (Class.sup _ o.2.1 ((A.var n).le z)))
  have wj := null.within.sup (Y := U) ((h.and sg.le).mono fun _ h => ⟨h.1.1, h.1.2.1.trans h.2⟩)
  have wd := sd.within.sup wj
  have l : ∀ᶠ i in hyperfilter ℕ, (G ⊓ (D ⊔ J)) i ≤ (G ⊓ (D ⊔ (J ⊔ U))) i := .of_forall fun _ => inf_le_inf_left _ (sup_le_sup_left le_sup_left _)
  refine ⟨_, _, ((sg.within.inf wd).ideal ideal l).rational r one_pos, ((sg.within.sup wd).ideal sg (by simp)).rational r one_pos,
    le.trans (add_le_add (clsMod_mono r ideal (sg.within.inf wd) l) le_rfl), ?_, ?_⟩
  · refine ((NS.cls_mul w k.whole).symm.trans (congrArg NS.mk (cls_congr en))).trans_le ((clsMod_le_sup k scalar f (divisor_full w).le (f.mul ig) ?_ eg ed).trans
      (clsMod_mono r (sg.sup sd) (sg.within.sup wd) (.of_forall fun _ => sup_le_sup_left le_sup_left _)))
    class_combination divisor_add_mul_le k f ig + cg + (divisor_add_comm K _).trans_le (divisor_add_le f k.1) + (divisor_full w).le
  filter_upwards [terms, h, eg, ed, en, o, sg.within, wj, wd, ((null.share.add sg.share).sub ideal.share).eventually_le_const (u := σ) (by simpa)]
    with i ⟨⟨fw, lw⟩, uv, ug, one, ball⟩ ⟨_, lu, _, gen, ru⟩ eg ed en o g j d small
  have un := en ▸ (Under.of_le fw lw).mul uv
  simp only [Pi.inf_apply, Pi.sup_apply] at gen ru j d small ⊢
  have all : exc (G i) (B i) = exc (N i) (B i) := eq_of_div_eq_one (by
    rw [← share_subsys, eg, share_mul, one, mul_one]; simpa [SubsystemClass.share] using (Eventually.exists fw.over).choose_spec.pos.ne')
  have ng : N i ≤ B i ⊔ G i := excess_eq_zero₂.1 (by rw [Hulls.exc_sup_eq_sub_of_le g.2, all, sub_self])
  replace gen : N i ≤ G i ⊓ (D i ⊔ (J i ⊔ U i)) ⊔ B i := by clear * - gen ng lu; order
  have sub {C} (c : (A.var n).const C) (hi : C ≤ N i) (lo : G i ⊓ (D i ⊔ (J i ⊔ U i)) ≤ C) : (A.var n).family.IsSubsystem (fun _ => N i) (fun _ => B i) (fun _ => C) 1 := by
    refine ⟨.of_forall fun _ => c, .of_forall fun _ => hi, tendsto_const_nhds.congr fun _ => ((div_eq_one_iff_eq o.2.2.ne').2 ?_).symm⟩
    linarith [Hulls.exc_sup_eq_sub_of_le hi (B i), excess_eq_zero₂.2 (gen.trans ((sup_le_sup_right lo _).trans (sup_comm ..).le))]
  have z := sub (Class.inf _ g.1 d.1) (inf_le_left.trans g.2) le_rfl
  have e := sub (Class.sup _ g.1 d.1) (sup_le g.2 d.2) inf_le_sup
  have x := sub g.1 g.2 inf_le_left
  have y := sub d.1 d.2 inf_le_right
  have rz := z.rational un.1 one_pos
  have re := e.rational un.1 one_pos
  have ud := Under.of_le (y.rational un.1 one_pos) ((ball ed j.1 j.2 (by
    rw [← add_div, ← sub_div, div_le_iff₀ o.2.2] at small
    rw [Hulls.exc_sup_eq_sub_of_le inf_le_left] at ru
    linarith [excess_sup_le₂ (J i) (U i) (B i), excess_le_rk₂ (U i) (B i)]) (gen.trans (sup_le_sup_right inf_le_right _))).trans (add_le_add lw le_rfl))
  replace ug : Under A u (sys (G i) (B i)) ((v i : ℝ) • ω) := by rw [← sub_subsystemClassMk _ (N i), eg]; simpa using (Under.of_le fw lw).mul ug
  refine ⟨rz, ⟨re, un.2.imp fun _ h => ⟨h.1, (clsMod_mono un.1 e un.1.over.isSubsystem.within e.le).trans h.2.1, h.2.2.trans (smul_add ..).ge⟩⟩,
    re.mul rz, (ug.mul ud).2.imp fun _ h => ⟨h.1, le_trans ?_ h.2.1, h.2.2.trans_eq (by module)⟩⟩
  exact (NS.cls_mul re rz).trans_le ((clsMod_submodular un.1 z x.within y.within (by simp) (by simp)).trans (NS.cls_mul ug.1 ud.1).ge)

end RankTwoForms.Hybrid.Count

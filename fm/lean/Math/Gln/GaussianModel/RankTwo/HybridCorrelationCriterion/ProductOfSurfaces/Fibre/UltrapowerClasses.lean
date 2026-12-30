import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.ProductOfSurfaces.Fibre.WeakLimit

noncomputable section
namespace RankTwoForms.Hybrid.Fibre
open GaussianFoundations GaussianFoundations.Galois Maass Surf Filter Topology

theorem skewHt_le_hull {Ω : Lin} [Tensor Ω] [Complete Ω] (V : Variety Ω (Fin 2)) (i : Fin 2) {Y : Ω.Sub Unit} {x b : ℝ} (y : V.field Y) (r : rk Y < 1) (p : 0 < x) (q : 0 < b) :
    skewHt x x ((V.height i).emb Y) ≤ (1 - rk Y) * (V.hull (sys ⊤ Y) (Function.update (fun _ => b) i x) ((x + x) * b) / b - x) := by
  have m := V.modest (Sys.over_sys.2 ⟨V.const.top, y, by simpa [exc] using r⟩)
  obtain ⟨B, v⟩ := V.family.exists_box (a := Pi.single i x) fun j => by rw [Pi.single_apply]; positivity
  have box {D : ℝ} (d : 0 < D) : ∃ W, V.family.Box W (Pi.single (i + 1) D) ∧
      V.hull (sys ⊤ Y) (Function.update (fun _ => D) i x) ((x + x) * D) = V.family.hullOver .univ (B * (fun _ => sys ⊤ Y) * W) (D * (x + x)) := by
    obtain ⟨W, w⟩ := V.family.exists_box (a := Pi.single (i + 1) D) fun j => by rw [Pi.single_apply]; positivity
    have e : Pi.single i x + Pi.single (i + 1) D = Function.update (fun _ => D) i x := by ext j; fin_cases i <;> fin_cases j <;> simp
    refine ⟨W, w, ?_⟩
    rw [← V.hullAt_family, m.hullAt_eq (e ▸ v.mul w) (fun j => by rw [Function.update_apply]; positivity) (by positivity),
      Varieties.hullOver_univ ((v.even.over.mul m.over).mul w.even.over) (by positivity), mul_right_comm, mul_comm D]
  have o := v.even.over.mul m.over
  have l : 0 ≤ x + x := by positivity
  have z := sub_pos.2 r
  rw [← div_le_iff₀' z]
  refine le_of_forall_pos_le_add fun ε e => le_of_tendsto ((V.tendsto_hull i y p p.le).div_const _) ?_
  filter_upwards [Varieties.eventually_hullOver_le (Finset.mem_univ (i + 1)) o l e, eventually_gt_atTop 0] with D h d
  obtain ⟨W, w, a⟩ := box d
  obtain ⟨W', w', a'⟩ := box q
  rw [mul_div_cancel_left₀ _ z.ne', a, a']
  linarith [(div_le_iff₀' d).2 (h W w), (le_div_iff₀' q).2 (Varieties.mul_hullOver_erase_le (Finset.mem_univ (i + 1)) o w' l)]

variable {I : Type} (𝒰 : Ultrafilter I) (A : Ground) {B : Ground}

@[irreducible] def terms : Terms (𝒰 := 𝒰) A.S (fun _ => .id A.k) (fun _ => A.S) (A.upow 𝒰).S := (nonempty_terms (fun _ => .refl _) (A.diag 𝒰).change).some

abbrev Units.one [Unbounded (𝒰 : Filter I)] : Units I := ⟨𝒰, fun _ => 1, fun _ => one_pos⟩

variable {𝒰 A}

theorem terms_map (g : A.Hom B) {Y : (Fun (FieldUltrapower 𝒰 A.k)).Sub Unit} (y : (A.upow 𝒰).S.V.field Y) :
    (terms 𝒰 B).toPartialFieldEmb (Fun.map (g.emb.upow 𝒰) Y) = (Fun.map g.emb).upow 𝒰 ((terms 𝒰 A).toPartialFieldEmb Y) := by
  have field {A B : Ground} (g : A.Hom B) ⦃ι : Type⦄ [Finite ι] ⦃Y : (Fun A.k).Sub ι⦄ (y : A.S.V.field Y) : B.S.V.field (Fun.map g.emb Y) :=
    g.change.toChange_apply Y ▸ g.change.toChange.field y
  refine (PartialFieldEmb.equalizer_apply (σ := (terms 𝒰 B).toPartialFieldEmb.comp ((Fun.map (g.emb.upow 𝒰)).toPartialFieldEmb _) (field (g.upow 𝒰)))
    (τ := ((Fun.map g.emb).upow 𝒰).compPartialFieldEmb (terms 𝒰 A).toPartialFieldEmb) |>.1 (A.S.fieldOver_le (fun ι _ X => ?_) (fun ι _ Y y => ?_) ((A.diag 𝒰).change.field_eq ▸ y))).2
  · have m := (A.upow 𝒰).S.const_le (SitedFieldEmbedding.range_self _ X)
    obtain ⟨X, _, rfl⟩ := exists_ultralimit_eq X
    refine PartialFieldEmb.equalizer_apply.2 ⟨⟨m, m⟩, ?_⟩
    change (terms 𝒰 B).toPartialFieldEmb (Fun.map _ _) = (Fun.map g.emb).upow 𝒰 ((terms 𝒰 A).toPartialFieldEmb _)
    rw [Fun.map_const, SitedFieldEmbedding.uprod_ultralimit, (terms 𝒰 A).const, (terms 𝒰 B).const, SitedFieldEmbedding.uprod_ultralimit]
    simp only [Fun.map_const]
  · have m := field (A.diag 𝒰) y
    refine PartialFieldEmb.equalizer_apply.2 ⟨⟨m, m⟩, ?_⟩
    change (terms 𝒰 B).toPartialFieldEmb (Fun.map _ (Fun.map (udiag 𝒰 _) Y)) = (Fun.map g.emb).upow 𝒰 ((terms 𝒰 A).toPartialFieldEmb (Fun.map (.ulim 𝒰 fun _ => .id _) Y))
    rw [(terms 𝒰 A).old y, Fun.map_map (f' := (udiag 𝒰 _).comp g.emb) (by simp), ← Fun.map_map rfl, SitedFieldEmbedding.uprod_ultralimit]
    refine ((terms 𝒰 B).old (field g y)).trans ?_
    rw [Fun.map_map rfl, Fun.map_map rfl]; rfl

variable [Unbounded (𝒰 : Filter I)] {X : Sys (Fun (FieldUltrapower 𝒰 A.k))} {Y : I → Sys (Fun A.k)}

theorem sq_terms (h : (terms 𝒰 A).IsLim X Y) (x : (A.upow 𝒰).S.Fixed X) (y : ((Units.one 𝒰).fam A.S).Rational Y) : letI 𝓕 := (Units.one 𝒰).fam A.S
    dot ((A.upow 𝒰).S.cls X) ((A.upow 𝒰).S.cls X) = 𝓕.inter (𝓕.cls Y * 𝓕.cls Y) := by
  have pow (m) (p : 1 ≤ m) : (terms 𝒰 A).IsLim (X ^ m) (Y ^ m) := by
    induction m, p using Nat.le_induction with
    | base => simpa
    | succ m _ e => rw [pow_succ, pow_succ]; exact e.mul h
  have := Cycles.volume_unique (fun Λ l ε e => ?_) ((Varieties.isInter _).volume y) (v := (A.upow 𝒰).S.V.family.vol ((A.upow 𝒰).S.V.family.cls fun _ => X))
  · simpa [Varieties.vol, dot_cls, sq] using this
  filter_upwards [(Varieties.isInter _).volume x Λ l ε e, eventually_mem_nhdsWithin] with η v (p : 0 < η)
  filter_upwards [v, eventually_gt_atTop 0] with m v q
  unfold Varieties.vol
  convert v using 4
  refine .trans ?_ (Variety.hullAt_family _ (X ^ m) ..).symm
  exact Varieties.lim_eq _ (by simpa using (pow m q).tendsto_hull (a := fun _ => η * m) (Λ := Λ * m ^ 2) (fun _ => by positivity) (by positivity))

theorem dot_terms (h : (terms 𝒰 A).IsLim X Y) (x : (A.upow 𝒰).S.Fixed X) (y : ((Units.one 𝒰).fam A.S).Rational Y) {Z} (z : A.S.Fixed Z) : letI 𝓕 := (Units.one 𝒰).fam A.S
    (Units.one 𝒰).Tends (fun _ => Z) (A.S.cls Z) ∧ dot ((A.diag 𝒰).cl (A.S.cls Z)) ((A.upow 𝒰).S.cls X) = 𝓕.inter (𝓕.cls (fun _ => Z) * 𝓕.cls Y) := by
  have e (i Λ) : ((Units.one 𝒰).fam A.S).tilt (fun _ => Z) i Λ = A.S.V.family.tilt (fun _ => Z) i Λ := by rw [Change.tilt_family]; simp [Varieties.tilt]
  have r : ((Units.one 𝒰).fam A.S).Rational fun _ => Z := ⟨.of_forall fun _ => z.isOver, by simpa only [e] using z.bdd⟩
  refine ⟨Units.tends_of_deg r (funext fun i => by simp only [z.cls_fst, Varieties.deg, e]) (fun _ => z) (by simp), ?_⟩
  have l := (terms 𝒰 A).isLim_toChange_sys_of_over z.isOver
  simp only [IsChange.toChange_sys, sys_toPoint, sysMap_id] at l
  change Terms.IsLim _ ((Fun.map (A.diag 𝒰).emb).sysMap Z) _ at l
  have z' := fixed_map (A.diag 𝒰).change z
  have := sq_terms (l.mul h) (z'.mul x) (r.mul y)
  rw [← cls_map _ z]
  simp only [cls_mul z' x, Varieties.cls_mul r y, Varieties.Cl.coe_add, add_mul, mul_add, map_add, dot_add_left, dot_add_right, sq_terms h x y, sq_terms l z' r] at this
  rw [dot_comm ((A.upow 𝒰).S.cls X), mul_comm (Varieties.cls _ Y).toChow (Varieties.cls _ fun _ => Z).toChow] at this
  linarith

theorem rational_terms {X : (Fun (FieldUltrapower 𝒰 A.k)).Sub Unit} {Y : I → (Fun A.k).Sub Unit} [HasLim Y] (x : (A.upow 𝒰).S.Fixed (sys ⊤ X)) (y : ∀ i, A.S.V.field (Y i))
    (e : (terms 𝒰 A).toPartialFieldEmb X = ulim 𝒰 Y) : (terms 𝒰 A).IsLim (sys ⊤ X) (fun i => sys ⊤ (Y i)) ∧ ((Units.one 𝒰).fam A.S).Rational fun i => sys ⊤ (Y i) := by
  obtain ⟨-, f, r, s⟩ := fixed_sys.1 x
  have t : Tendsto (fun i => rk (Y i)) 𝒰 (𝓝 (rk X)) := by rw [← (terms 𝒰 A).rk_eq f, e]; exact tendsto_rk_ultralimit ..
  replace r : rk X < 1 := by simpa [exc] using r
  have o : ((Units.one 𝒰).fam A.S).Over fun i => sys ⊤ (Y i) := (t.eventually_lt_const r).mono fun i h => Sys.over_sys.2 ⟨Class.top _, y i, by simpa [exc] using h⟩
  have l : (terms 𝒰 A).IsLim (sys ⊤ X) fun i => sys ⊤ (Y i) :=
    ⟨x.isOver, o, fun _ => ⊤, Y, inferInstance, ‹_›, .of_forall fun _ => rfl, (Sys.map_sys _ (Class.top _) f).trans (congrArg₂ _ (by simp) e)⟩
  rw [top_inf_eq] at s
  refine ⟨l, (o.rational (a := fun i => ht (((A.upow 𝒰).S.V.height i).emb X) / (1 - rk X)) fun i Λ => (o.tilt_mono i Λ.cast_nonneg (lt_add_one _).le).trans ?_).1⟩
  have p : (0 : ℝ) < Λ + 1 := by positivity
  rw [le_div_iff₀' (sub_pos.2 r)]
  refine le_trans (ge_of_tendsto ((A.upow 𝒰).S.V.tendsto_hull i f p p.le) ((eventually_gt_atTop 0).mono fun b q => ?_)) (by simpa using Norms.skewHt_le p.le p.le (s.2 i) (((A.upow 𝒰).S.V.height i).emb X))
  refine mul_le_mul_of_nonneg_left (le_of_tendsto_of_tendsto (o.tendsto_tilt i p.le)
    (((l.tendsto_hull (fun j => by rw [Function.update_apply]; positivity) (by positivity)).div_const _).sub_const _) ((t.eventually_lt_const r).mono fun n h => ?_)) (sub_pos.2 r).le
  simpa [Height.tilt_sys _ (Class.top _) (y n), exc, div_le_iff₀' (sub_pos.2 h), Norms.skewHt_self] using skewHt_le_hull A.S.V i (y n) h p q

theorem exists_down {β : (A.upow 𝒰).S.SystemClass₂} (n : Nef β) : ∃ q, Nef q ∧ q.1 = β.1 ∧ ∀ {B : Ground} (g : A.Hom B) γ, dot ((B.diag 𝒰).cl γ) ((g.upow 𝒰).cl β) = dot γ (g.cl q) := by
  let π : (A.upow 𝒰).S.SystemClass₂ →L[ℝ] A.S.SystemClass₂ := .prodMap (.id ..) (A.diag 𝒰).prim.toContinuousLinearMap.adjoint
  have adj (γ β) : dot γ (π β) = dot ((A.diag 𝒰).cl γ) β := by simp [π, dot, ContinuousLinearMap.adjoint_inner_right]; rfl
  suffices Nef (π β) ∧ ∀ (B : Ground) (g : A.Hom B) γ, dot ((B.diag 𝒰).cl γ) ((g.upow 𝒰).cl β) = dot γ (g.cl (π β)) from ⟨_, this.1, rfl, this.2 _⟩
  refine n.induction (.and (isClosed_nef.preimage π.continuous) ?_) fun X x => ?_
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_eq (by fun_prop) (by fun_prop)
  obtain ⟨X, t, p, e⟩ : ∃ X', ∃ t ≥ (0 : ℝ), (A.upow 𝒰).S.cls X = t • (A.upow 𝒰).S.cls (sys ⊤ X') := by
    obtain ⟨N, M, rfl⟩ := X.exists_rep
    obtain ⟨c, f, r, -⟩ := fixed_sys.1 x
    exact ⟨N ⊓ M, _, mul_nonneg (inv_pos.2 r).le (exc_nonneg ⊤ (N ⊓ M)), by rw [mul_smul, ← chern_eq, Chern.kernel c f, inv_smul_smul₀ r.ne']⟩
  rw [e]
  by_cases x : (A.upow 𝒰).S.Fixed (sys ⊤ X)
  swap; simp [cls_of_not x]
  have f := (fixed_sys.1 x).2.1
  obtain ⟨Y, _, y, e⟩ := SubField.uprod_apply.1 ((terms 𝒰 A).field f)
  have ⟨l, r⟩ := rational_terms x y e.symm
  obtain ⟨q, n, -, h⟩ := Units.exists_limit r
  obtain rfl : π ((A.upow 𝒰).S.cls (sys ⊤ X)) = q := ext_fixed fun Z z => by
    have ⟨a, b⟩ := dot_terms l x r z
    simpa only [adj, b, sysMap_id, cl_refl] using h (.refl _) a
  simp only [map_smul, dot_smul_right]
  refine ⟨n.smul p, fun B g γ => congrArg _ (dot_of_fixed _ (fun Z z => ?_) γ)⟩
  have x' := fixed_map (g.upow 𝒰).change x
  rw [← cls_map _ x]
  simp only [SitedFieldEmbedding.sysMap_sys, Lax.map_top] at x' h ⊢
  have ⟨l, r⟩ := rational_terms (Y := fun i => Fun.map g.emb (Y i)) x' (fun i => g.change.toChange_apply (Y i) ▸ g.change.toChange.field (y i))
    ((terms_map g f).trans (by rw [← e, SitedFieldEmbedding.uprod_ultralimit]))
  have ⟨a, b⟩ := dot_terms l x' r z
  exact b.trans (h g.change a)

end RankTwoForms.Hybrid.Fibre

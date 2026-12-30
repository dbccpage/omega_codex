import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.ExactRegularisation.RelationsAlongMaps
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.ExactRegularisation.GenericMatrixComplex

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace FormsAsCovers.Summit.Robustness.Exact
open CategoryTheory Limits Finset RamanujanBound RamanujanBound.Axes GenericFibreTheory.Rational FormsAsCovers.Rate.Fast
open CochainComplex (mappingCone)
open CochainComplex.mappingCone (inl inr fst snd)
open FormsAsCovers.Rate (Moves)
open scoped ENNReal NNReal

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] [Gauged R] {ι : Type} {M : Moves 𝒜 .univ} {F : List (Factor M)} {K L : ι → GradedComplex 𝒜 R} {γ : G → ℝ≥0∞} {δ : G → G → G → B → B → ℝ≥0∞}
  {a b c : G} {σ q : B}
local notation "ℓ" => Gauged.gauge (R := R)

def bulk (F : List (Factor M)) : ℕ := (F.map fun f => 3 * (f.a + 1) * (f.b + 1)).prod

def Bounds (F : List (Factor M)) (γ : G → ℝ≥0∞) (y : ℝ≥0∞) : Prop := ∀ ⦃x⦄, (∀ l : List _, l.Sublist F → γ (l.map (·.g)).sum ≤ x) → y ≤ bulk F * x

theorem Bounds.nil {y} (l : y ≤ γ 0) : Bounds (M := M) [] γ y := fun _ h => by simpa [bulk] using l.trans (h [] .slnil)

theorem Bounds.cons' {f : Factor M} {u v w y} (p : Bounds F γ u) (q : Bounds F (fun t => γ (f.g + t)) v) (s : Bounds F γ w) (l : y ≤ 3 * (f.a * (f.b * w) + f.a * u + f.b * v)) :
    Bounds (f :: F) γ y := fun x h => by
  grw [l, p fun l m => h l (m.cons _), s fun l m => h l (m.cons _), q fun l m => h _ (m.cons_cons _)]
  exact le_iff_exists_add.2 ⟨3 * bulk F * x, by rw [show bulk (f :: F) = 3 * (f.a + 1) * (f.b + 1) * bulk F from rfl]; push_cast; ring⟩

theorem Bounds.cons {f : Factor M} {u v w y} (p : Bounds F γ u) (q : Bounds F (fun t => γ (f.g + t)) v) (s : Bounds F γ w) (l : y ≤ f.a * (f.b * w) + f.a * u + f.b * v) :
    Bounds (f :: F) γ y := p.cons' q s (le_mul_of_one_le_of_le (by simp) l)

def strain {N : ι → GrMod 𝒜 (ModuleCat.{0} R)} (T : Rel N) (c a b : G) (σ q : B) : ℝ≥0∞ := ratio T c a b σ q + spill N c a σ

variable (F K γ δ) in
structure TermwiseRelation where
  T (j : ℤ) : Rel (K · |>.X j)
  rift (j i a) : Bounds F (fun t => γ (a + t)) (projectionDefect ℓ i (T j a))
  d (j a) : Bounds F (fun t => γ (a + t)) (mapsToDefect ℓ (fun i => (((K i).d j (j + 1)).app a).hom) (T j a) (T (j + 1) a))
  act (j) {c a b σ q} : σ ∈ 𝒜 (a - c) ∧ q ∈ 𝒜 (b - c) → Bounds F (fun t => δ (c + t) (a + t) (b + t) (M.map^[F.length] σ) (M.map^[F.length] q)) (strain (T j) c a b σ q)

theorem exists_cone (φ : ∀ i, K i ⟶ L i) (T : ∀ j, Rel (K · |>.X j)) (U : ∀ j, Rel (L · |>.X j)) : ∃ V : ∀ j, Rel fun i => (mappingCone (φ i)).X j,
    (∀ j i a, projectionDefect ℓ i (V j a) ≤ projectionDefect ℓ i (T (j + 1) a) + projectionDefect ℓ i (U j a)) ∧ (∀ j c a b σ q, strain (V j) c a b σ q ≤ strain (T (j + 1)) c a b σ q + strain (U j) c a b σ q) ∧
      ∀ j a, mapsToDefect ℓ (fun i => (((mappingCone (φ i)).d j (j + 1)).app a).hom) (V j a) (V _ a) ≤ mapsToDefect ℓ (fun i => (((φ i).f (j + 1)).app a).hom) (T _ a) (U _ a) +
        mapsToDefect ℓ (fun i => (((K i).d (j + 1) (j + 1 + 1)).app a).hom) (T _ a) (T _ a) + mapsToDefect ℓ (fun i => (((L i).d j (j + 1)).app a).hom) (U _ a) (U _ a) := by
  let p j i := (inl (φ i)).v (j + 1) j (by omega); let q j i := (inr (φ i)).f j
  refine ⟨fun j => (T _).map (p j) ⊔ (U j).map (q j), fun j i a => projectionDefect_sup_le ℓ (fun w => ⟨_, _, congr($(mappingCone.id_X (φ i) j _ rfl).app a w)⟩) fun u v z => ?_,
    fun j c a b σ s => ?_, fun j a => (mapDefect_sup_le ℓ).trans (add_le_add ?_ ?_)⟩
  · have k {N} (f : _ ⟶ N) : (p j i ≫ f).app a u + (q j i ≫ f).app a v = 0 := (map_add (f.app a).hom ..).symm.trans ((congrArg _ z).trans (map_zero _))
    exact ⟨by simpa [p, q, -GrMod.comp_app] using k ((fst (φ i)).1.v j _ rfl), by simpa [p, q, -GrMod.comp_app] using k ((snd (φ i)).v j j (add_zero j))⟩
  · let P (k : Bool) i := cond k ((K i).X (j + 1)) ((L i).X j)
    let u : ∀ k i, (mappingCone (φ i)).X j ⟶ P k i | true, i => (fst (φ i)).1.v j _ rfl | false, i => (snd (φ i)).v j j (add_zero j)
    let v : ∀ k i, P k i ⟶ (mappingCone (φ i)).X j | true => p j | false => q j
    let W : ∀ k, Rel (P k) | true => T (j + 1) | false => U j
    have total i : ∑ k, u k i ≫ v k i = 𝟙 _ := (Fintype.sum_bool _).trans (mappingCone.id_X (φ i) j _ rfl)
    have le k l : (W l).map (v l) ≤ (W k).comap (u k) := fun a => Submodule.map_le_iff_le_comap.2 fun w m => by
      change along (fun i => v l i ≫ u k i) a w ∈ W k a
      obtain rfl | n := eq_or_ne k l
      · rwa [funext fun i => show v k i ≫ u k i = 𝟙 _ by cases k <;> simp [u, v, p, q] <;> rfl]
      · rw [funext fun i => show v l i ≫ u k i = 0 by cases k <;> cases l <;> simp [u, v, p, q] at n ⊢]; exact zero_mem (W k a)
    refine (add_le_add (ratio_total total (U := W) (fun k => sup_le (le k true) (le k false)) ?_) (spill_total total)).trans (by rw [← sum_add_distrib, Fintype.sum_bool]; rfl)
    rintro (_ | _) a w m
    exacts [Submodule.mem_sup_right ⟨w, m, rfl⟩, Submodule.mem_sup_left ⟨w, m, rfl⟩]
  · refine (mapDefect_map ℓ).trans_le (le_of_eq_of_le (congrArg (mapsToDefect ℓ · _ _) (funext fun i => ?_)) ((mapsToDefect_add_le ℓ).trans (add_le_add (mapDefect_le_of_map_le ℓ le_sup_right fun _ => rfl)
      ((mapDefect_neg ℓ).trans_le (mapDefect_le_of_map_le ℓ le_sup_left fun _ => rfl)))))
    exact congr(($((mappingCone.inl_v_d (φ i) (j + 1) j (j + 1 + 1) (by omega) (by omega)).trans (sub_eq_add_neg ..)).app a).hom)
  · exact (mapDefect_map ℓ).trans_le (mapDefect_le_of_map_le ℓ le_sup_right fun i => congr(($(mappingCone.inr_f_d (φ i) j (j + 1)).app a).hom))

theorem tot_res (N : ι → GrMod 𝒜 (ModuleCat.{0} R)) (g) (m : σ ∈ 𝒜 (a - c)) : tot ((M.res 𝔸 R g).obj <| N ·) c a σ = tot N (c + g) (a + g) (M.map σ) :=
  congrArg LinearMap.piMap (funext fun i => congr($(M.res_act (𝔸 := 𝔸) g (N i) m).hom))

theorem strain_times {j} (T : Rel (K · |>.X j)) (n) :
    strain (N := fun i => (powers (Fin n)).obj ((K i).X j)) (times n <| T ·) c a b σ q ≤ n * strain T c a b σ q := by
  have total i := ((isSum (Fin n) (K i)).map (HomologicalComplex.eval _ _ j)).total
  refine (add_le_add (ratio_total total (U := fun _ => T) (fun k a => iSup_le fun l => Submodule.map_le_iff_le_comap.2 fun w m => ?_)
    fun k a w m => Submodule.mem_iSup_of_mem k ⟨w, m, ?_⟩) (spill_total total)).trans (by simp [strain, mul_add])
  · change (fun i => (Pi.single l (w i) : _ → _) k) ∈ T a
    by_cases e : k = l <;> simp [e]; exacts [m, zero_mem (T a)]
  · funext i; simp [along, isSum]; congr!

theorem TermwiseRelation.cone (t : TermwiseRelation F K γ δ) (f : Factor M) (odd : ∀ j i, (f.x j i).1 ∈ 𝒜 f.g ∧ ∀ a, δ a a (a + f.g) 1 (M.map^[F.length] (f.x j i)) ≤ γ a) :
    Nonempty (TermwiseRelation (f :: F) (fun i => (naturalConeFunctor (f.nat 𝔸 R)).obj (K i)) γ δ) := by
  obtain ⟨V, p, s, d⟩ := exists_cone (fun i => ((f.nat 𝔸 R).mapHomologicalComplex _).app (K i)) (fun j a => times f.a (t.T j (a + 0))) fun j a => times f.b (t.T j (a + f.g))
  refine ⟨V, fun j i a => .cons (w := 0) (by simpa only [add_assoc, zero_add] using t.rift (j + 1) i (a + 0)) (by simpa only [add_assoc] using t.rift j i (a + f.g)) (fun _ _ => bot_le)
      ((p j i a).trans (add_le_add (le_add_left (isoDefect_times_le ..)) (isoDefect_times_le ..))), fun j a => ?_, fun j c a b σ q m => ?_⟩
  · refine .cons (w := ⨆ k, ⨆ i, defect (t.T (j + 1)) (a + 0) (a + f.g) (f.x k i)) (fun x h => t.d (j + 1) (a + 0) (by simpa using h))
      (fun x h => t.d j (a + f.g) (by simpa only [add_assoc] using h))
      (fun x h => iSup₂_le fun k i => (ratio_one _).ge.trans (le_self_add.trans (t.act _ (by simpa [SetLike.one_mem_graded] using (odd k i).1) fun l m => ?_)))
      ((d j a).trans (add_le_add (add_le_add (mapDefect_matrix_le ℓ (x := fun k i n => (((K n).X (j + 1)).act (a + 0) (a + f.g) (f.x k i)).hom) fun k i => le_iSup₂_of_le k i le_rfl)
        (mapDefect_times_le ..)) (mapDefect_times_le ..)))
    dsimp only; rw [add_zero, add_right_comm, iterate_map_one]; exact ((odd k i).2 _).trans (h l m)
  have k g j : Bounds F (fun t => δ (c + (g + t)) (a + (g + t)) (b + (g + t)) (M.map^[F.length + 1] σ) (M.map^[F.length + 1] q))
      (strain (t.T j) (c + g) (a + g) (b + g) (M.map σ) (M.map q)) := by
    simpa only [add_assoc] using! t.act j (c := c + g) (a := a + g) (b := b + g) (by simpa using m.imp M.mem M.mem)
  have e n g j := (strain_times (K := fun i => ((M.res 𝔸 R g).mapHomologicalComplex _).obj (K i)) (c := c) (a := a) (b := b) (σ := σ) (q := q) (fun a => t.T j (a + g)) n).trans_eq
    (c := n * strain (t.T j) (c + g) (a + g) (b + g) (M.map σ) (M.map q))
    congr(n * (ℓ ((t.T j (a + g)).comap $(tot_res (𝔸 := 𝔸) (K · |>.X j) g m.1)) ((t.T j (b + g)).comap $(tot_res (𝔸 := 𝔸) (K · |>.X j) g m.2)) + off ℓ $(tot_res (𝔸 := 𝔸) (K · |>.X j) g m.1)))
  exact .cons (w := 0) (by simpa only [zero_add] using! k 0 (j + 1)) (k f.g j) (fun _ _ => bot_le) ((s ..).trans (add_le_add (le_add_left (e ..)) (e ..)))

variable (γ δ) in
def Fits : List (Factor M) → Prop
  | [] => True
  | f :: F => (∀ j i, (f.x j i).1 ∈ 𝒜 f.g ∧ ∀ a, δ a a (a + f.g) 1 (M.map^[F.length] (f.x j i)) ≤ γ a) ∧ Fits F

theorem TermwiseRelation.ops (t : TermwiseRelation (M := M) [] K γ δ) (fits : Fits γ δ F) : Nonempty (TermwiseRelation F (fun i => (ops 𝔸 R F).F.obj (K i)) γ δ) := by
  induction F with
  | nil => exact ⟨t⟩
  | cons f F ih => exact (ih fits.2).some.cone f fits.1

theorem TermwiseRelation.homology (t : TermwiseRelation F K γ δ) (j) : ∃ U : Rel (K · |>.homology j), (∀ c a b σ q, ratio U c a b σ q ≤ 2 * ⨆ j, strain (t.T j) c a b σ q) ∧
    ∀ i a x, (∀ l : List _, l.Sublist F → γ (a + (l.map (·.g)).sum) ≤ x) → Exact.projectionDefect ℓ i (U a) ≤ 5 * (bulk F * x) := by
  obtain ⟨j, rfl⟩ : ∃ k, k + 1 = j := ⟨_, sub_add_cancel ..⟩
  refine ⟨((t.T _).comap fun i => (K i).iCycles (j + 1)).map fun i => (K i).homologyπ _, fun c a b σ q => ?_, fun i a x h => ?_⟩
  · grw [ratio_map, ratio_comap, kernelCokernelLength, (areExact fun i => ShortComplex.exact_of_g_is_cokernel (.mk _ _ ((K i).toCycles_comp_homologyπ _ _))
      ((K i).homologyIsCokernel j (j + 1) (by simp))).coker_le, LinearMap.range_eq_top.2 (show Function.Surjective (along (K · |>.homologyπ (j + 1)) c) from
      .piMap fun i => (ModuleCat.epi_iff_surjective ((GrMod.eval _ _ c).map ((K i).homologyπ _))).1 inferInstance), QuaternionForms.Gauge.top_right, zero_add, two_mul]
    exact add_le_add (le_iSup_of_le _ le_self_add) (le_iSup_of_le j le_add_self)
  have p := isoDefect_comap_le ℓ (i := i) (S := t.T (j + 1) a) (t.T (j + 1 + 1) a) (fun i => (ModuleCat.mono_iff_injective ((GrMod.eval _ _ a).map ((K i).iCycles _))).1 inferInstance)
    fun i => exact_app (ShortComplex.exact_of_f_is_kernel (.mk _ _ ((K i).iCycles_d _ _)) ((K i).cyclesIsKernel (j + 1) (j + 1 + 1) (by simp))) a
  have q := isoDefect_map_le ℓ (i := i) (S := (t.T _).comap (fun i => (K i).iCycles (j + 1)) a) (t.T j a)
    ((ModuleCat.epi_iff_surjective ((GrMod.eval _ _ a).map ((K i).homologyπ _))).1 inferInstance)
    (g := fun i => (((K i).homologyπ _).app a).hom) fun i => exact_app (ShortComplex.exact_of_g_is_cokernel (.mk _ _ ((K i).toCycles_comp_homologyπ _ _)) ((K i).homologyIsCokernel j (j + 1) (by simp))) a
  refine (q.trans (add_le_add (p.trans (add_le_add (t.rift _ i a h) (add_le_add (t.d _ a h) (t.rift _ i a h)))) (add_le_add (le_of_eq_of_le ?_ (t.d j a h)) (t.rift _ i a h)))).trans_eq (by ring)
  exact (mapDefect_comap ℓ).trans (congrArg (mapsToDefect ℓ · _ _) (funext fun i => congr(($((K i).toCycles_i j (j + 1)).app a).hom)))

theorem TermwiseRelation.single (zero : ∀ i {n}, n ≠ 0 → IsZero ((K i).X n)) (T : Rel (K · |>.X 0)) (p : ∀ i a, Exact.projectionDefect ℓ i (T a) ≤ γ a) (q : ∀ c a b σ q, strain T c a b σ q ≤ δ c a b σ q) :
    Nonempty (TermwiseRelation (M := M) [] K γ δ) := by
  have z {n} (l : n ≠ 0) i a : Subsingleton (((K i).X n).obj a) := ModuleCat.subsingleton_of_isZero ((GrMod.eval _ _ a).map_isZero (zero i l))
  have null {V : Type} [AddCommGroup V] [Module R V] [Subsingleton V] (X Y : Submodule R V) : ℓ X Y = 0 := QuaternionForms.Gauge.eq_zero _ (Subsingleton.elim ..).le
  refine ⟨Function.update ⊥ 0 T, fun j i a => .nil ?_, fun j a => .nil ?_, fun j c a b σ s _ => .nil ?_⟩ <;> obtain rfl | l := eq_or_ne j 0
  · simpa using p i a
  · have := z l; rw [Exact.projectionDefect, null, null]; simp
  · have := z (n := 0 + 1) (by simp); rw [mapsToDefect, null]; simp
  · have := z l; rw [mapsToDefect_eq_comap, null]; simp
  · simpa using q c a b σ s
  · have := z l; rw [strain, ratio, spill, off, null, null, null]; simp

theorem slim_mappingCone_copies {K L : GradedComplex 𝒜 R} {u : K ⟶ L} {φ} (h : CohomologyBoundedBy φ (mappingCone u)) (n : ℕ) (g) :
    CohomologyBoundedBy (fun a => n * φ (a + g)) (mappingCone (((copies 𝔸 R M n g).mapHomologicalComplex _).map u)) := fun j a => by
  have e := ((isSum (Fin n) (((M.res 𝔸 R g).mapHomologicalComplex _).obj (mappingCone u))).map (PartCohomology 𝒜 R a j)).left (rowIso (mappingCone u) (a + g) j)
  grw [(e.right ((PartCohomology 𝒜 R a j).mapIso (mappingCone.mapHomologicalComplexIso u (copies 𝔸 R M n g)) ≪≫ rowIso ..)).elength_eq_card_mul_of_isSum, h j (a + g)]; simp

variable (𝔸 F) in
theorem exists_slim_mappingCone_ops {u : ∀ i, K i ⟶ L i} {φ} (h : ∀ i, CohomologyBoundedBy φ (mappingCone (u i))) : ∃ ψ : G → ℝ≥0, (∀ a, Bounds F (fun t => φ (a + t)) (ψ a)) ∧
    ∃ v : ∀ i, (ops 𝔸 R F).F.obj (K i) ⟶ (ops 𝔸 R F).F.obj (L i), ∀ i, CohomologyBoundedBy ψ (mappingCone (v i)) := by
  induction F with
  | nil => exact ⟨φ, fun _ => .nil (by simp), u, h⟩
  | cons f F ih =>
    obtain ⟨ψ, le, v, h⟩ := ih
    choose c k using fun i => exists_cohomologyBoundedBy_mappingCone (((f.nat 𝔸 R).mapHomologicalComplex _).naturality (v i)).symm (slim_mappingCone_copies (h i) f.a 0) (slim_mappingCone_copies (h i) f.b f.g)
    exact ⟨_, fun a => .cons (w := 0) (le a) (by simpa only [add_assoc] using le (a + f.g)) (fun _ _ => bot_le) (by simp), c, k⟩

theorem spills_copies (m : σ ∈ 𝒜 (a - c)) (n g) :
    spills (((copies 𝔸 R M n g).mapHomologicalComplex _).obj <| K ·) c a σ ≤ n * spills K (c + g) (a + g) (M.map σ) := iSup_le fun j => by
  have := comp_preservesFiniteLimits (GrMod.twistF 𝒜 (ModuleCat.{0} R) g) ((M.hom 𝔸).res R)
  have := comp_preservesFiniteColimits (GrMod.twistF 𝒜 (ModuleCat.{0} R) g) ((M.hom 𝔸).res R)
  refine (spill_total fun i => (((isSum (Fin n) (((M.res 𝔸 R g).mapHomologicalComplex _).obj (K i))).map (HomotopyCategory.quotient _ _ ⋙ naive 𝒜 R j)).left
    (homsIso (((M.res 𝔸 R g).mapHomologicalComplex _).obj <| K ·) j i ≪≫ ((K i).sc j).mapHomologyIso (M.res 𝔸 R g) ≪≫ (M.res 𝔸 R g).mapIso (homsIso K j i).symm)).total).trans ?_
  rw [sum_const, card_fin, nsmul_eq_mul]; gcongr
  exact (congrArg (off ℓ) (tot_res (𝔸 := 𝔸) (homs K j) g m)).trans_le (le_spills K j)

theorem spills_ops (m : σ ∈ 𝒜 (a - c)) : Bounds F (fun t => spills K (c + t) (a + t) (M.map^[F.length] σ)) (spills ((ops 𝔸 R F).F.obj <| K ·) c a σ) := by
  induction F generalizing c a σ with
  | nil => exact .nil (by simp; rfl)
  | cons f F ih =>
    have k g := ih (c := c + g) (a := a + g) (σ := M.map σ) (by simpa using M.mem m)
    simp only [add_assoc] at k
    refine .cons' (w := 0) (by simpa only [zero_add] using! k 0) (k f.g) (fun _ _ => bot_le) ((spills_cone fun i => ((f.nat 𝔸 R).mapHomologicalComplex _).app ((ops 𝔸 R F).F.obj (K i))).trans ?_)
    grw [spills_copies m f.a 0, spills_copies m f.b]; simp

open CochainComplex in
theorem exists_tied [Fintype ι] {φ} (flat : ∀ i, Flat φ (K i)) (T : Rel (K · |>.homology 0)) (rifts : ∀ i a, projectionDefect ℓ i (T a) ≤ γ a) (irregular : ∀ a, φ a ≤ γ a)
    (letters : ∀ c a b σ q, ratio T c a b σ q + spills K c a σ ≤ δ c a b σ q) (fits : Fits γ δ F) (o) : ∃ U : Rel fun i => ((ops 𝔸 R F).F.obj (K i)).homology o,
      (∀ {c a b σ q x}, σ ∈ 𝒜 (a - c) ∧ q ∈ 𝒜 (b - c) → (∀ l : List _, l.Sublist F → letI t := (l.map (·.g)).sum
        δ (c + t) (a + t) (b + t) (M.map^[F.length] σ) (M.map^[F.length] q) ≤ x) → ratio U c a b σ q ≤ 14 * bulk F * x) ∧
        ∀ i a x, (∀ l : List _, l.Sublist F → γ (a + (l.map (·.g)).sum) ≤ x) → projectionDefect ℓ i (U a) ≤ 21 * bulk F * Fintype.card ι * x := by
  have low c a σ : spills (fun i => truncLE (K i) 0) c a σ ≤ spills K c a σ := iSup_mono fun j => by
    obtain l | l := le_or_gt j 0
    · exact spill_iso fun i => have := quasiIsoAt_ιTruncLE (K i) 0 j l; homsIso .. ≪≫ isoOfQuasiIsoAt (ιTruncLE _ 0) j ≪≫ (homsIso K j i).symm
    · exact (spill_total (J := Empty) (P := fun _ => homs K j) (u := 0) (v := 0) fun i => ((isZero_of_isLE (truncLE (K i) 0) 0 j l).of_iso (homsIso (fun i => truncLE (K i) 0) j i)).eq_of_src ..).trans (by simp)
  have le i : Flat φ (truncLE (K i) 0) := (flat i).of fun j => (le_or_gt j 0).imp
    (fun l => have := quasiIsoAt_ιTruncLE (K i) 0 j l; ⟨isoOfQuasiIsoAt (ιTruncLE _ 0) j⟩) fun l => isZero_of_isLE _ 0 j l
  have ge {K : GradedComplex 𝒜 R} (h : Flat φ K) : Flat φ (truncGE K 0) := h.of fun j => (le_or_gt 0 j).imp
    (fun l => have := quasiIsoAt_πTruncGE K 0 j l; ⟨(isoOfQuasiIsoAt (πTruncGE K 0) j).symm⟩) fun l => isZero_of_isGE _ 0 j l
  have _l (K : GradedComplex 𝒜 R) := quasiIsoAt_ιTruncLE K 0 0 le_rfl
  have _g (K : GradedComplex 𝒜 R) := quasiIsoAt_πTruncGE K 0 0 le_rfl
  obtain ⟨ψ, p, _, h⟩ := exists_slim_mappingCone_ops 𝔸 F fun i => (le i).cohomologyBoundedBy_mappingCone (flat i) (ιTruncLE _ 0)
  obtain ⟨ψ', q, _, k⟩ := exists_slim_mappingCone_ops 𝔸 F fun i => (le i).cohomologyBoundedBy_mappingCone (ge (le i)) (πTruncGE _ 0)
  obtain ⟨⟨f, f₁, f₂⟩, g, g₁, -⟩ := And.intro (exists_near h o) (exists_near k o)
  replace h := (((Across.iso (homsIso _ o · |>.symm)).trans (Across.near g (fun _ => le_rfl) fun _ _ _ => le_rfl).2).trans (Across.near f (fun _ => le_rfl) f₂).1).trans (.iso (homsIso _ o))
  have zero i {n} (l : n ≠ 0) : IsZero ((truncGE (truncLE (K i) 0) 0).X n) :=
    have : IsStrictlyLE (truncGE (truncLE (K i) 0) 0) 0 := by unfold CochainComplex.truncGE; infer_instance
    l.lt_or_gt.elim (isZero_of_isStrictlyGE _ 0 n ·) (isZero_of_isStrictlyLE _ 0 n ·)
  have e i := ((truncGE (truncLE (K i) 0) 0).iCyclesIso 0 1 (by simp) ((zero i one_ne_zero).eq_of_tgt ..)).symm ≪≫
    HomologicalComplex.isoHomologyπ _ (-1) 0 (by simp) ((zero i (by simp)).eq_of_src ..) ≪≫ (isoOfQuasiIsoAt (πTruncGE _ 0) 0).symm ≪≫ isoOfQuasiIsoAt (ιTruncLE (K i) 0) 0
  obtain ⟨T₀, u, v⟩ := Across.iso (e · |>.symm) T
  obtain ⟨t⟩ : Nonempty (TermwiseRelation (M := M) [] (fun i => truncGE (truncLE (K i) 0) 0) γ δ) :=
    TermwiseRelation.single zero T₀ (fun i a => (u i a).trans (by simpa using rifts i a)) fun c a b σ q =>
      (letters ..).trans' (add_le_add (by simpa using v c a b σ q) ((spill_iso fun i => e i ≪≫ (homsIso K 0 i).symm).trans (le_spills K 0)))
  obtain ⟨t⟩ := t.ops (𝔸 := 𝔸) fits
  obtain ⟨U, a, b⟩ := t.homology o
  refine (h U).imp fun _ k => ⟨fun m l => ?_, fun i c x l => ?_⟩
  · have s n h := (le_add_self.trans (letters ..)).trans (l n h)
    grw [k.2, a, iSup_le fun j => t.act j m l]; simp only [Pi.add_apply, Pi.zero_apply]
    grw [spills_ops (K := K) m.1 s, spills_ops m.1 fun n h => (low ..).trans (s n h)]; exact le_of_eq (by ring)
  have two n m := add_le_add ((irregular _).trans (l n m)) ((irregular _).trans (l n m))
  grw [k.1, b i c x l]; simp only [Pi.add_apply, Pi.zero_apply]; grw [f₁, g₁, p c two, q c two]
  obtain ⟨n, e⟩ := Nat.exists_eq_add_one.2 (Fintype.card_pos_iff.2 ⟨i⟩)
  exact le_iff_exists_add.2 ⟨5 * bulk F * n * x, by rw [e]; push_cast; ring⟩

end FormsAsCovers.Summit.Robustness.Exact

import Gln.GaussianModel.Varieties.Heart.Sheaf.StabilityConditions
import Gln.GaussianModel.Varieties.Heart.Translation.Main

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianVarieties.Heart
open CategoryTheory RamanujanBound GaussianCohomology GaussianCohomology.Cx GaussianCohomology.Cut Jets GaussianFoundations.Laurent Submodule Marked MulOpposite
open Fintype (card)
open scoped TensorProduct
variable {X : Variety Qbar} {S : Blocks} [e : Embedded X S] {R α β U V W : Type} [OpField R] [Algebra Qbar R] [Fintype α] [Fintype β] {n m l : ℕ} [NeZero n] {s : Scale S.width}
  [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] {θ : ℝ} {a b b' c : ℤ} {g : X.G} {A : FiniteComplexes X R}

instance : Module.Finite R (((Γ X R).obj A.obj).Part g) := have := (space_H (cohomologyLength_ne_top A.2 g 0)).1; .of_surjective _ (bijective_part ((CohomologyZeroIsoSections X R).app A.obj) g).2

variable (R g) in
def sectionRank : FormsAsCovers.Hall.Angles.RankFn (FiniteComplexes X R) :=
  let u {A B : FiniteComplexes X R} (f : A ⟶ B) := ((Γ X R).map f.hom).part g
  have comp {A B C} (f : A ⟶ B) (h : B ⟶ C) : u (f ≫ h) = u h ∘ₗ u f := congr(Variety.Rep.Hom.part $((Γ X R).map_comp f.hom h.hom) g)
  { r f := rdim R (u f).range
    zero _ _ := by rw [show u 0 = 0 from congr(Variety.Rep.Hom.part $((Γ X R).map_zero ..) g), LinearMap.range_zero]; simp
    left _ _ := by rw [comp, LinearMap.range_comp]; exact realDim_map_le₂ ..
    right _ _ := by rw [comp]; exact realModuleDim_mono (LinearMap.range_comp_le_range ..)
    add_le f h := by
      rw [show u (f + h) = u f + u h from congr(Variety.Rep.Hom.part $((Γ X R).map_add) g)]
      exact (realModuleDim_mono (LinearMap.range_add_le ..)).trans ((le_add_of_nonneg_right realModuleDim_nonneg).trans_eq (realModuleDim_sup_add_inf ..))
    frobenius f h k := by
      rw [comp f, comp h, comp f, comp h, LinearMap.comp_assoc, LinearMap.range_comp _ (u k), LinearMap.range_comp _ (u k)]
      linarith [realModuleDim_inf_ker_add_map (u k) (u h).range, realModuleDim_inf_ker_add_map (u k) (u h ∘ₗ u f).range, realModuleDim_mono (inf_le_inf_right (u k).ker ((u f).range_comp_le_range (u h)))]
    exact' {_ B _ f h} t := by
      rw [← (Variety.Rep.part_exact (Γ_exact (FinPart.isTri_iff.1 t)) g).linearMap_ker_eq, show u (𝟙 B) = .id from congr(Variety.Rep.Hom.part $((Γ X R).map_id _) g),
        LinearMap.range_id, ← realModuleDim_inf_ker_add_map (u h) ⊤, top_inf_eq, Submodule.map_top] }

theorem dim_shift (j : ℤ) : (sectionRank R g).dim (A⟦j⟧) = (A.obj.hl g j).toReal :=
  (realModuleDim_congr ((LinearEquiv.ofTop _ (LinearMap.range_eq_top.2 (bijective_part ((Γ X R).mapIso (.refl _)) g).2)).trans
    (.ofBijective _ (bijective_part ((Γ X R).mapIso (((isFin _).ι.commShiftIso j).app A)) g))))

theorem rank_matrix {a b} (p : X.O.Good (g + a)) (q : X.O.Good (g + b)) {m : Matrix α β (Forms X R)} (h : Maps _ a b m) :
    (sectionRank R g).r (matrix m h) = rdim R ((rows α (forms X R (g + a))).map ((Probe.self X R).mat m)) := by
  let i {α : Type} [Fintype α] (a) := ((toΓ X R).app (Free R α a)).part g ∘ₗ partRows.toLinearMap
  let f := ((Probe.self X R).mat m).restrict fun _ => (Probe.self X R).mat_mem (a := g + a) (b := g + b) (by simpa [Maps] using h)
  have : ((Γ X R).map (matrix m h).hom).part g ∘ₗ i a = i b ∘ₗ f := LinearMap.ext fun v => congr(Variety.Rep.Hom.part $((toΓ X R).naturality (strict m h)) g (partRows v)).symm.trans
    (congrArg (((toΓ X R).app (Free R β b)).part g) (a₁ := (strict m h).part g (partRows v)) (a₂ := partRows (f v))
      (Variety.Rep.Part.ext ((strict_row m h v.1).trans (congrArg _ (Probe.self_mat ..).symm))))
  change rdim R (LinearMap.range _) = _
  rw [← LinearMap.range_comp_of_range_eq_top (f := i a) _ (LinearMap.range_eq_top.2 ((toΓ_part (good_free p)).2.comp partRows.surjective)), this, LinearMap.range_comp]
  refine (realDim_map_eq₂ (g := i b) (A := f.range) fun _ _ => (map_eq_zero_iff (i b) ((toΓ_part (good_free q)).1.comp partRows.injective)).1).trans ?_
  rw [← realDim_map_eq₂ (g := Submodule.subtype _) (by simp),
    ← LinearMap.range_comp, LinearMap.subtype_comp_restrict, LinearMap.range_domRestrict]; rfl

theorem dim_sheaf {a} (p : X.O.Good (g + a)) : (sectionRank R g).dim (sheaf R α a) = rdim R (rows α (forms X R (g + a))) :=
  realModuleDim_congr ((LinearEquiv.ofTop _ (LinearMap.range_eq_top.2 (bijective_part ((Γ X R).mapIso (.refl _)) g).2)).trans 
    (partRows.trans (.ofBijective _ (toΓ_part (M := Free R α a) (good_free p)))).symm)

abbrev Chain.cochains (C : Chain R (polar X n)) : Cochains X R := ⟨C.V, fun q _ => C.tw q • (polar X n).deg, C.d, C.maps, C.d_d⟩

abbrev Probe.times (x : Probe (formed X R) R V) (f : X.A) : Module.End R (α → V) := (x.act (op (1 ⊗ₜ f))).compLeft α

theorem Probe.times_mat (x : Probe (formed X R) R V) (f) (m : Matrix α β _) (v) : x.times f (x.mat m v) = x.mat m (x.times f v) :=
  x.mat_comm (fun _ _ v => congr($((central _ _).op.map x.act) v)) v

namespace Model
variable {f : A ⟶ sheaf R α (c • (polar X n).deg)} (M : Model (polar X n) m f b b' l) (x : Probe (formed X R) R V) (g : X.G)

def val := (x.ker (M.high.d 0) (g + M.high.tw 0 • (polar X n).deg)).map (x.mat M.out)

def lowVal := (x.ker (M.low.d 0) (g + M.low.tw 0 • (polar X n).deg)).map (x.mat (M.ψ 0 * M.out))

instance : FinDim R (M.val x g) := inferInstanceAs (FinDim R (Submodule.map ..))

variable {x g}

theorem val_mem {y : Probe (formed X R) R W} {u d} (h : x.Hom (y.shift d) u) : (M.val x g).map (u.compLeft α) ≤ M.val y (g + d) := by
  rintro _ ⟨_, ⟨v, k, rfl⟩, rfl⟩
  exact ⟨u.compLeft _ v, ⟨fun i t => (congrArg y.deg (add_right_comm ..)).le (h.mem (k.1 i t)), (h.mat ..).symm.trans ((congrArg _ k.2).trans (map_zero _))⟩, (h.mat ..).symm⟩

theorem yields (Z : Setup X R n m s) {l'} (G : Rig R s θ l') (z : Place X R n) {L : Layers X} {k} (near : ∀ i, k + L.ht i ≤ n)
    (h : 2 * S.width + 5 ≤ a ∧ a ≤ s.v ∧ m ≤ b ∧ m ≤ b' ∧ m ≤ c := by omega) :
    (G.view z L k).Yields a f (M.val (G.view z L k).probe (a • (polar X n).deg + k • e.step)) ∧
      (G.view z L k).Yields a f (M.lowVal (G.view z L k).probe (a • (polar X n).deg + k • e.step)) := by
  obtain ⟨⟨_, _, x, p⟩, ⟨_, _, y, q⟩, -⟩ := M.ranks _ ((Z.flat G z near (a := a) (abs_le.2 (by omega))).mono h.2.2.1)
  have := M.tw 0; have := M.tw (0 + 1)
  exact ⟨((View.yields_matrix Z.twist_bound Z.twist_bound y).push Z.twist_bound _).alike q, ((View.yields_matrix Z.twist_bound Z.twist_bound x).push Z.twist_bound _).alike p⟩

theorem hom_eq (flat : Flat (polar X n) m b' (sectionRank R g)) (good : ∀ q, X.O.Good (g + M.high.tw q • (polar X n).deg)) (q) :
    M.high.cochains.hom q g = (A.obj.hl g (q + 1)).toReal := by
  have := M.homology _ flat q
  rw [rank_matrix (good _) (good _), rank_matrix (good _) (good _), dim_shift, dim_sheaf (good _), ← realModuleDim_inf_ker_add_map ((Probe.self X R).mat (M.high.d (q + 1))) (rows ..)] at this
  rw [Cochains.hom, excess_of_ge₃ (Cochains.le_cycles _)]
  dsimp only [Cochains.cycles, Cochains.all, Probe.self_deg]; linarith

theorem sectionModel_rdim_bound {Φ : Fields e} {t} {P : Budget R Φ t} {B η η'} {Γ : Probe _ R U} {y : Probe _ R W} {p q} (hp : Γ.Hom x p) (hq : Γ.Hom y q)
    (inj : Function.Injective (y.act (op (1 ⊗ₜ (Φ.F ^ ((l + 1) * P.M)))))) (lift : Lifting P l g η Γ x p) (thin : Thin P l B M.low.cochains M.high.cochains 0 M.ψ)
    (small : rdim R ↥(Γ.deg (g + ((l + 1) * P.M) • (Φ.γ + 2) • e.step + c • (polar X n).deg) ⊓ p.ker) ≤ η') :
    exc ((rows α (Γ.deg (g + c • (polar X n).deg)) ⊓ (M.lowVal x g).comap (p.compLeft α)).map (q.compLeft α)) (M.val y g) ≤
      (3 * P.D) ^ l * B * η + card α * η' + (rdim R (M.val y (g + ((l + 1) * P.M) • (Φ.γ + 2) • e.step)) - rdim R (M.val y g)) := by
  replace lift := lift _ _ _ _ _ thin
  have mem := forms_tmul (1 : R) (SetLike.pow_mem_graded ((l + 1) * P.M) Φ.F_mem)
  rw [add_zero] at lift
  generalize Φ.F ^ _ = F, ((l + 1) * P.M) • (Φ.γ + 2) • e.step = d at *
  have up : (M.val y g).map (y.times F) ≤ M.val y (g + d) := M.val_mem ⟨fun _ v => congr($((central _ _).op.map y.act) v), y.mem (by simpa)⟩
  set D := rows α (Γ.deg (g + c • (polar X n).deg)) ⊓ (M.lowVal x g).comap (p.compLeft α)
  have comm {V} [AddCommGroup V] [Module R V] {x : Probe _ R V} {p} (h : Γ.Hom x p) : (D.map (p.compLeft α)).map (x.times F) = (D.map (Γ.times F)).map (p.compLeft α) := by
    simp only [← map_comp]; exact congrArg D.map (LinearMap.ext fun _ => funext fun _ => (h.comm ..).symm)
  grw [← excess_map_of_injective₂ (f := y.times F) inj.comp_left, excess_triangle₅ (M.val y (g + d)), excess_of_ge₃ up, realDim_map_eq₂ fun _ _ => (map_eq_zero_iff (y.times F) inj.comp_left).1,
    add_le_add_iff_right, comm hq, ← show (M.val Γ (g + d)).map (q.compLeft α) ≤ M.val y (g + d) by
      simpa only [add_zero] using M.val_mem (g := g + d) (y := y) (d := 0) ⟨hq.1, by simpa [Probe.shift] using @hq.2⟩,
    excess_map_le₄, excess_triangle₅ (rows α (Γ.deg (g + d + c • (polar X n).deg)) ⊓ ((M.val Γ (g + d)).map (p.compLeft α)).comap (p.compLeft α))]
  have le : M.val Γ (g + d) ≤ rows α (Γ.deg (g + d + c • (polar X n).deg)) := map_le_iff_le_comap.2 fun _ k => Γ.mat_mem (by simpa [Maps] using M.out_maps) k.1
  refine add_le_add ((excess_anti_of_mem (B := ((M.val Γ (g + d)).map (p.compLeft α)).comap (p.compLeft α)) (B' := _ ⊓ _) fun _ k h => ⟨?_, h⟩).trans (excess_map_eq_excess_comap.ge.trans ?_)) ?_
  · obtain ⟨v, k, rfl⟩ := k
    exact fun i t => Γ.mem (by simpa) (k.1 i t)
  · rw [← comm hp]
    refine (excess_mono₄ ?_ ?_).trans ((excess_map_le₄ (g := x.mat M.out)).trans lift)
    · rintro _ ⟨_, ⟨u, ⟨-, v, k, w⟩, rfl⟩, rfl⟩
      exact ⟨_, ⟨v, k, rfl⟩, by rw [← w, mat_form, x.times_mat, x.mat_mul]; rfl⟩
    rintro _ ⟨_, ⟨v, k, rfl⟩, rfl⟩
    exact ⟨_, ⟨v, k, rfl⟩, hp.mat ..⟩
  rw [comap_map_eq, inf_comm, sup_inf_assoc_of_le _ le, show (p.compLeft α).ker ⊓ _ = rows α (Γ.deg (g + d + c • (polar X n).deg) ⊓ p.ker) by ext; simp [funext_iff, forall_and, and_comm]]
  grw [exc_sup_le₂, excess_eq_zero_of_le₂ le_rfl, excess_mono₄ le_rfl bot_le, excess_bot_eq_realDim, rdim_pi_univ_eq_sum, small]; simp

end Model
end GaussianVarieties.Heart

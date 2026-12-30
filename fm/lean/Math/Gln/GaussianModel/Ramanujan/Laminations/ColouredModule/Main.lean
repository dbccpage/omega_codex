import Gln.GaussianModel.Ramanujan.Laminations.ColouredModule.Defs
import Gln.GaussianModel.Ramanujan.Laminations.ColouredModule.CompactSheafProduct
import Gln.GaussianModel.Ramanujan.Laminations.ColouredModule.Colours

noncomputable section

namespace RamanujanBound.Start

open CategoryTheory Limits Variety Covering GrMod LeafTransversalData Filter Topology

theorem eq_limUnder_mul {f : ℕ → ℝ} {c x : ℝ} (h : Tendsto (f · * c) (hyperfilter ℕ) (𝓝 x)) : x = limUnder (hyperfilter ℕ) f * c := by
  obtain rfl | z := eq_or_ne c 0
  · simpa [eq_comm] using h
  · rw [((h.div_const c).congr fun _ => mul_div_cancel_right₀ _ z).limUnder_eq, div_mul_cancel₀ _ z]

def appRing {C D : Type*} [Category C] [Category D] [Preadditive D] (T : C ⥤ D) (W : C) : End T →+* End (T.obj W) where
  toFun f := NatTrans.app f W
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

variable {k : Type} [Field k] [PerfectField k] {X : Variety k} [X.Projective] [X.Integral] {p : ℕ} [Fact p.Prime] [CharP k p] {Γ Ω : Type} [Group Γ]
  {C : X.Covering Γ} [MeasurableSpace Ω] {𝒞 : Colours Ω} [MulAction Γ Ω] [𝒞.Invariant Γ] {F : Fld p}

omit [PerfectField k] [X.Integral] in
theorem start_of_sheaves (O : C.Operators 𝒞) {D : LenCat k} {D' : Type} [SmallCategory D'] [Abelian D'] [Linear k D'] [Length D'] (M : D → X.Sheaf D')
    [r : ∀ W, (M W).IsRegular] [n : ∀ W, (M W).RegularNear C.Z] (m : ∀ {W W'}, (W ⟶ W') → (M W ⟶ M W')) (id : ∀ W, m (𝟙 W) = 𝟙 _)
    (comp : ∀ {W W' W''} (f : W ⟶ W') (g : W' ⟶ W''), m (f ≫ g) = m f ≫ m g) (add : ∀ {W W'} (f g : W ⟶ W'), m (f + g) = m f + m g)
    (smul : ∀ {W W'} (f : W ⟶ W') (c : k), m (c • f) = c • m f) (rk : ∀ {W W'} (f : W ⟶ W') g, rank ((m f).app g) = X.rootSections p g * rank f)
    (act : ∀ W g (c : k), (M W).act g g (algebraMap k X.A c) = c • 𝟙 _) (good : ∀ W {g}, X.Ample g → (M W).el.Good g)
    (deep : ∀ W {h}, X.Ample h → (M W).el.Deep X.dim h (-h)) (flat : ∀ W, X.FlatOn C.Z (M W).el) (α : ∀ W, O.Action (.id X) (M W))
    (nat : ∀ {W W'} (f : W ⟶ W') z x, (m f).el ((α W).ρ z x) = (α W').ρ z ((m f).el x))
    (H : ∀ W, ∃ K : (M W).Colouring C 𝒞, ∀ V B, O.ActsAs (α W) V B (K.e V B).el.hom ∧ (∀ z, Commute ((M W).secEnd V.V ((α W).ρ z)) (K.e V B).el.hom) ∧
      ∀ g, K.euler V B g = 𝒞.mass B * V.V.rootEuler p g * len W) : Nonempty (O.Start p D (.of D')) := by
  choose K a b e using H
  exact ⟨{ sheaf := ⟨M, m, id, comp⟩, additive := ⟨add ..⟩, linear := ⟨smul⟩, rank_map g _ _ f := rk f g, act_algebraMap := act, good, deep, flat
           regular := r, near := n, action := α, action_map := nat, colouring := K, actsAs := a, central := b, euler := e }⟩

section
variable {E : C.Coordinates 𝒞} {c c' : X.Form} {d : X.G} {D : LenCat k} (S : ∀ e, Standard E c c' d (iterateFrobeniusInv k p e) ((p ^ e : ℕ) ^ X.dim)⁻¹ D F) (W : D)

def seed : Seed p X E.U ((c * c').deg - E.deg) (fun e => (S e).D') fun e => (S e).R where
  W e := (S e).T.obj W
  ρ e := (appRing _ W).comp (S e).ρ
  ρ_algebraMap e c := (S e).ρ_algebraMap c W
  op e := (S e).op
  op_mem e := (S e).op_mem
  size := len W
  len_W e := ((S e).T.scales.len_obj W).trans (inv_mul_eq_div ..)

section
variable {W} {W' W'' : D} (f f' : W ⟶ W')

def seedMap : (seed S W).sheaf ⟶ (seed S W').sheaf := (seed S W).hom (seed S W') fun e => (S e).T.map f

theorem seedMap_id : seedMap S (𝟙 W) = 𝟙 _ := (congrArg (Seed.hom _ _) (funext fun e => (S e).T.map_id W)).trans (seed S W).hom_id

theorem seedMap_comp (g : W' ⟶ W'') : seedMap S (f ≫ g) = seedMap S f ≫ seedMap S g :=
  (congrArg (Seed.hom _ _) (funext fun e => (S e).T.map_comp f g)).trans (Seed.hom_comp (S' := seed S W') _ _)

theorem seedMap_add : seedMap S (f + f') = seedMap S f + seedMap S f' :=
  (congrArg (Seed.hom _ _) (funext fun e => (S e).T.map_add)).trans (Seed.hom_add _ _)

theorem seedMap_smul (a : k) : seedMap S (a • f) = a • seedMap S f :=
  (congrArg (Seed.hom _ _) (funext fun e => (S e).T.map_smul a f)).trans (Seed.hom_smul _ a)

theorem rank_seedMap (g) : rank ((seedMap S f).app g) = X.rootSections p g * rank f :=
  eq_limUnder_mul ((Seed.tendsto_rank_hom (S := seed S W) (S' := seed S W') fun e => (S e).T.map f).congr fun e =>
    (congrArg _ (rank_map (S e).T.toFunctor f)).trans (by ring))

theorem action_seedMap (z m) : (seedMap S f).el ((seed S W).levels.action.ρ z m) = (seed S W').levels.action.ρ z ((seedMap S f).el m) :=
  Seed.action_hom (S := seed S W) (S' := seed S W') _ rfl (fun e r => (NatTrans.naturality ((S e).ρ r) f).symm) z m

end

def colour (B : 𝒞) : (seed S W).sheaf ⟶ (seed S W).sheaf := Seed.hom _ _ fun e => (seed S W).ρ e ((S e).col B)

theorem rules : SetRules (colour S W) where
  top := by simp only [colour, Standard.col_top, map_one]; exact Seed.hom_id _
  inf A B := by simp only [colour, Standard.col_inf, map_mul]; exact Seed.hom_comp _ _
  sup h := by simp only [colour, Standard.col_sup _ h, map_add]; exact Seed.hom_add _ _

omit [𝒞.Invariant Γ] in
theorem Seed.frac_hom {U : Type} [AddCommGroup U] [Module k U] {δ : X.G} {D : ℕ → LenCat k} {R : ℕ → Type} [∀ e, Ring (R e)] [∀ e, Algebra k (R e)]
    (S : Seed p X U δ D R) (r : ∀ e, R e) : S.coefficients.Frac 0 1 (fun e => 1 ⊗ₜ r e) (S.hom S fun e => S.ρ e (r e)).el.hom := by
  refine ⟨one_ne, fun _ => tmul_mem_constDeg (by simpa using X.one_mem) _, fun b b' e => ?_⟩
  obtain rfl := (zero_add b).symm.trans e
  have : S.levels.Gives (fun e => S.coefficients.π e (1 ⊗ₜ r e)) ((S.hom S fun e => S.ρ e (r e)).app b) := ⟨_, fun e w =>
    ((matrices_tmul _ (S.ρ e) (S.ρ_algebraMap e) ..).trans ((one_smul ..).trans (freeMap_of _ (S.ρ e (r e)) (p ^ e • b + 0) w))).symm, rfl⟩
  refine ⟨_, fun w => modMap_of .., ?_⟩
  convert this.comp (S.levels.gives_root 1 b) using 2 with e
  rw [Pi.mul_apply, Form.val_one, map_one, one_mul]

variable [C.Small] (sm : X.SmoothAlong C.I) (hc : (c * c').val ∉ X.torsion X.A)

theorem exists_colouring [(seed S W).sheaf.RegularNear C.Z] : ∃ K : (seed S W).sheaf.Colouring C 𝒞, ∀ V B,
    (E.operators p sm hc).ActsAs (seed S W).levels.action V B (K.e V B).el.hom ∧
      (∀ z, Commute ((seed S W).sheaf.secEnd V.V ((seed S W).levels.action.ρ z)) (K.e V B).el.hom) ∧
        ∀ g, K.euler V B g = 𝒞.mass B * V.V.rootEuler p g * len W := by
  choose i H using Coefficients.exists_conjugate sm S (A := (seed S W).coefficients) (fun _ => rfl) hc
  replace H (V B) := H V B (colour S W B) ((seed S W).frac_hom _)
  obtain ⟨K, e, euler⟩ := Operators.exists_colouring (rules S W) i (fun V B => (H V B).1) fun V B => (seed S W).rank_tensor V.V fun e => (S e).rank_col W B
  refine ⟨K, fun V B => ⟨e V B ▸ (H V B).1, e V B ▸ (H V B).2, fun g => ?_⟩⟩
  rw [euler, mul_assoc]; exact congrArg _ (eq_limUnder_mul ((seed S W).tendsto_euler sm V.supp_subset g))

theorem nonempty_start : Nonempty ((E.operators p sm hc).Start p D (.ultra (hyperfilter ℕ) fun e => (S e).D')) := by
  have near (W) : (seed S W).sheaf.RegularNear C.Z := (seed S W).regularNear sm
  exact start_of_sheaves (E.operators p sm hc) (fun W => (seed S W).sheaf) (seedMap S) (fun _ => seedMap_id S) (seedMap_comp S) (seedMap_add S) (seedMap_smul S) (rank_seedMap S)
    (fun W _ => Seed.act_algebraMap) (fun W => (seed S W).good) (fun W => (seed S W).deep) (fun W => (seed S W).flatOn sm)
    (fun W => (seed S W).levels.action) (action_seedMap S) fun W => exists_colouring S W sm hc

end

theorem _root_.RamanujanBound.Variety.Covering.Lamination.exists_start [C.Small] (Λ : C.Lamination 𝒞 F) (w : X.WeakLefschetz₃ C.I) (sm : X.SmoothAlong C.I) :
    ∃ O : C.Operators 𝒞, (∀ s : List X.Form, X.RegularSeq X.A (s.map Form.val) → X.RegularSeq O.B (s.map Form.val)) ∧
      ∀ D : LenCat k, D.Over F → ∃ D' : LenCat k, D'.Over F ∧ Nonempty (O.Start p D D') := by
  obtain ⟨s, x, hs, H⟩ := exists_standard w Λ
  have ne := mul_ne (mul_ne (s := s) (fun h => hs (generic_le x (X.generic_ideal ▸ h))) Λ.c_ne) Λ.c'_ne
  refine ⟨Λ.operators p sm ne, fun _ => Words.regularSeq _ sm w.nonempty, fun D o => ?_⟩
  have S (e) := (H (iterateFrobeniusInv k p e) ((p ^ e : ℕ) ^ X.dim)⁻¹ (by positivity) D o).some
  exact ⟨_, .ultra _ fun e => (S e).lies, nonempty_start S sm ne⟩

end RamanujanBound.Start

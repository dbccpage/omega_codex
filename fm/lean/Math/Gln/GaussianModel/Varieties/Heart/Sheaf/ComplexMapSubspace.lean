import Gln.GaussianModel.Varieties.Heart.Sheaf.TranslatedSections
import Gln.GaussianModel.Varieties.Heart.Toric.Main

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianVarieties.Heart
open CategoryTheory Limits RamanujanBound GaussianCohomology Jets Submodule MulOpposite GaussianFoundations.Laurent GaussianVarieties.Heart.Graded Marked
open RamanujanBound.Axes (space)
open scoped TensorProduct
variable {X : Variety Qbar} {S : Blocks} [e : Embedded X S] {R ι κ V W : Type} [OpField R] [Algebra Qbar R] [Fintype ι] [Fintype κ] {n : ℕ} [NeZero n]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

instance : NeZero S.width := ⟨Fintype.card_ne_zero⟩

theorem excess_map_of_injective₂ {f : V →ₗ[R] W} (i : Function.Injective f) (A B) : exc (Submodule.map f A) (Submodule.map f B) = exc A B := by
  simp only [exc, ← Submodule.map_inf _ i, realDim_map_eq₂ fun _ _ => (map_eq_zero_iff f i).1]
  rw [← Submodule.map_inf _ i, realDim_map_eq₂ fun _ _ => (map_eq_zero_iff f i).1]

theorem kos_units {σ A : Type} [Fintype σ] [LinearOrder σ] [CommMonoid A] (θ : A →* Module.End R V) (x : σ → Module.End R V) (comm : ∀ a j v, x j (θ a v) = θ a (x j v))
    {p q : σ → A} (inv : ∀ j, θ (p j * q j) = 1) {U B : Submodule R V} [FinDim R U] (u : ∀ a, ∀ v ∈ U, θ a v ∈ U) (b : ∀ a, ∀ v ∈ B, θ a v ∈ B) :
    exc ((rows _ U).map (kos fun j => θ (p j) * x j)) (rows _ B) ≤ exc ((rows _ U).map (kos x)) (rows _ B) := by
  refine (excess_mono₄ ?_ ?_).trans (excess_map_le₄ (g := .pi fun T => θ (∏ j ∈ T, p j) ∘ₗ .proj T))
  swap; exact map_le_iff_le_comap.2 fun _ m T t => b _ _ (m T t)
  refine map_le_iff_le_comap.2 fun c m => ⟨_, ⟨fun T => θ (∏ j ∈ T, q j) (c T), fun T t => u _ _ (m T t), rfl⟩, funext fun T => ?_⟩
  simp only [LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply, kos_apply, map_sum, map_zsmul, comm]
  refine Finset.sum_congr rfl fun j k => ?_
  rw [← Module.End.mul_apply, ← map_mul, ← Finset.mul_prod_erase T p k, mul_assoc, ← Finset.prod_mul_distrib, map_mul, (MonoidHom.mker θ).prod_mem fun j _ => inv j]; rfl

theorem excess_koszul {C : Type*} [Category C] [Preadditive C] (y : C ⥤ ModuleCat.{0} R) [y.Additive] {M N : C} {σ : Type} [Fintype σ] [LinearOrder σ] {m : σ → (M ⟶ N)}
    {f : y.obj M →ₗ[R] V} {g : y.obj N →ₗ[R] V} (inj : Function.Injective g) {x : σ → Module.End R V} (h : ∀ j v, g ((y.map (m j)).hom v) = x j (f v)) (A B) :
    exc ((rows _ A).map (.pi fun U => ∑ T, (y.map (∑ i, State.koszul i T U • m i)).hom ∘ₗ .proj T)) (rows _ B) = exc ((rows _ (A.map f)).map (kos x)) (rows _ (B.map g)) := by
  rw [← excess_map_of_injective₂ (f := g.compLeft _) inj.comp_left, ← map_rows, ← map_rows, ← map_comp, ← map_comp, kos_eq]
  congr 2
  exact LinearMap.ext fun v => funext (by simp [h])

theorem Turn.exists_inv {r} (t : Turn r) (j) : ∃ q, t.t (.X j * q) = 1 := by
  have all (k : ℕ) : ∀ a b, ((t.t (.X j) - 1) ^ k) a b ≠ 0 → t.height a + k ≤ t.height b := k.rec (by simp +contextual [Matrix.one_apply]) fun k h a b n => by
    obtain ⟨c, -, n⟩ := Finset.exists_ne_zero_of_sum_ne_zero (pow_succ (t.t (.X j) - 1) k ▸ n)
    have := h a c (left_ne_zero_of_mul n); have := t.lt j c b (right_ne_zero_of_mul n); omega
  obtain ⟨k, l⟩ := Finite.exists_le t.height
  have z : (t.t (.X j) - 1) ^ (k + 1) = 0 := Matrix.ext fun a b => by_contra fun n => by have := all _ a b n; have := l b; omega
  refine ⟨∑ i ∈ .range (k + 1), (1 - .X j) ^ i, ?_⟩
  have := mul_neg_geom_sum (-(t.t (.X j) - 1)) (k + 1)
  rw [neg_pow _ (k + 1), z] at this
  simpa using this

section
variable {μ N : Type} [Fintype μ] [DecidableEq μ]

def mix (m : Matrix μ μ Qbar) : Module.End R (ι × μ → N → Forms X R) := .pi fun p => ∑ a, m a p.2 • .proj (p.1, a)

omit e [Fintype ι] in
theorem mix_apply (m : Matrix μ μ Qbar) (v : ι × μ → N → Forms X R) (p) : mix m v p = ∑ a, m a p.2 • v (p.1, a) := by simp [mix]
end

variable (X R n) in
structure View where
  z : Place X R n
  K : Bundle R S.width
  F : FormsAsCovers.Hall.Angles.RankFn ((space S.width).Mod R)
  same : SameRanks (Reg.derived S.width (-(S.width + 5)) z.e) (K.value _ z.e) F
  L : Layers X
  b : X.G

namespace View
variable (w : View X R n) (a : ℤ) {c c' : X.G} {M M' : X.Rep R} {E E' Y : FiniteComplexes X R}

abbrev Ψ := FinPart.map ((w.z.tilt w.L w.b).large R)
abbrev Φ := w.Ψ ⋙ Twist R _ a
abbrev rank := w.F.comap (w.Φ a)
abbrev probe := (w.z.kernel w.K).probe w.L
abbrev Space := w.K.cx.V 1 × w.z.μ → w.L.N → Forms X R
abbrev degree (c : X.G) := a • (polar X n).deg + w.b + c

def turn : MvPolynomial (Fin (S.width + 1)) Qbar →* Module.End R (ι → w.Space) :=
  ⟨⟨fun p => (mix (w.z.t p)).compLeft ι, LinearMap.ext fun _ => funext₂ (by simp [mix_apply, Matrix.one_apply])⟩, fun p q => LinearMap.ext fun _ => funext₂ fun _ _ => by
    rw [mul_comm p]; simp [mix_apply, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]; simp only [mul_comm]⟩

def inner (f : Forms X R) : Module.End R (ι → w.Space) := (((w.L.inner R).act (op f)).compLeft _).compLeft ι

theorem mix_mem (p) {g v} (m : v ∈ w.probe.deg g) : mix (w.z.t p) v ∈ w.probe.deg g := by
  have comm (f) : Commute ((Algebra.ofId Qbar (Forms X R)).mapMatrix (w.z.t p)) (w.z.φ f) := by
    induction f using toric_induction with
    | const c => exact Matrix.ext (by simp [w.z.const, Algebra.commutes, -Algebra.TensorProduct.algebraMap_apply])
    | add _ _ p q => rw [map_add]; exact p.add_right q
    | mul _ j h =>
      rw [map_mul]
      refine h.mul_right (Matrix.ext fun a b => ?_)
      simpa [w.z.axis, Matrix.mul_apply, Finset.sum_smul, ← Algebra.commutes, ← Algebra.smul_def, smul_smul, mul_comm, -Algebra.TensorProduct.algebraMap_apply] using
        congr($((Commute.all p (.X j)).map w.z.t) a b • (1 : R) ⊗ₜ[Qbar] (polar X n).val j)
  refine ⟨fun q t => mix_apply _ v q ▸ sum_mem fun _ _ => smul_of_tower_mem _ _ (m.1 _ t), .trans (funext fun q => ?_) ((congrArg (mix (w.z.t p)) m.2).trans (map_zero _))⟩
  have smul (c : Qbar) (f v) : (w.L.inner R).act (op (c • f)) v = c • (w.L.inner R).act (op f) v := funext fun i => by
    have this (i j) : lifted R w.L.τ (c • f) i j = c • lifted R w.L.τ f i j := f.inductionOn (by simp [TensorProduct.smul_tmul']) (by simp +contextual)
    simp [Probe.move_act, Probe.mat_apply, Finset.smul_sum, this, -op_smul]
  simp only [mix_apply, Probe.mat_apply, Fintype.sum_prod_type, Finset.smul_sum, map_sum, LinearMap.map_smul_of_tower]
  refine .trans (Finset.sum_congr rfl fun k _ => Finset.sum_comm.trans (.trans (Finset.sum_congr rfl fun a _ => ?_) Finset.sum_comm)) Finset.sum_comm
  simpa [Place.d, Matrix.mul_apply, ← Algebra.commutes, ← Algebra.smul_def, smul, -op_smul, -Algebra.TensorProduct.algebraMap_apply] using
    congr((w.L.inner R).act (op ($(comm (w.K.cx.d 0 k q.1)) a q.2)) (v (k, a)))

theorem coherent (fin : isFin _ ((Cx.of X R).obj M)) : Coherent (((w.z.tilt w.L w.b).graded R).obj M) :=
  ⟨(isFin _).prop_of_iso (((w.z.tilt w.L w.b).largeOf R).app M) (KeepsFin.fin (F := (w.z.tilt w.L w.b).large R) fin)⟩

def iso (fin : isFin _ ((Cx.of X R).obj M)) : haveI := w.coherent fin; (w.Φ a).obj ⟨_, fin⟩ ≅ (w.z.graded w.L w.b a M).obj :=
  haveI := w.coherent fin
  (Twist R _ a).mapIso (Y := Graded.obj _) (ObjectProperty.isoMk _ (((w.z.tilt w.L w.b).largeOf R).app M)) ≪≫ twistIso _ a

theorem iso_comm (p : isFin _ ((Cx.of X R).obj M)) (q : isFin _ ((Cx.of X R).obj M')) (f : M ⟶ M') : haveI := w.coherent p; haveI := w.coherent q
    (w.Φ a).map (X := ⟨_, p⟩) (Y := ⟨_, q⟩) (ObjectProperty.homMk ((Cx.of X R).map f)) ≫ (w.iso a q).hom = (w.iso a p).hom ≫ arrow (w.z.map w.L w.b a f) := by
  have := w.coherent p; have := w.coherent q
  simp only [iso, Iso.trans_hom, Functor.mapIso_hom, Category.assoc, ← twist_arrow, Functor.comp_map, ← Functor.map_comp_assoc]
  exact congr((Twist R _ a).map $(ObjectProperty.hom_ext _ (((w.z.tilt w.L w.b).largeOf R).hom.naturality f)) ≫ _)

structure Yields (f : E ⟶ sheaf R ι c) (B : Submodule R (ι → w.Space)) : Prop where
  fit : Fit n w.b a (Free R ι c)
  stable (p) : ∀ v ∈ B, w.turn p v ∈ B
  gives : ∃ A, Gives (Reg.derived _ _ w.z.e) (w.K.value _ w.z.e) w.F (M := w.z.reg w.L fit) ((w.Φ a).map f ≫ (w.iso a (sheaf R ι c).2).hom) A ∧ A.map (w.z.ev w.K w.L fit) = B

variable {w a} {f : E ⟶ sheaf R ι c} {g : E' ⟶ sheaf R ι c} {A B : Submodule R (ι → w.Space)}

theorem exact_map {X' Y' : (space S.width).Mod R} {f : E ⟶ E'} {u : E' ⟶ Y} (x : (w.rank a).IsExact f u) (i : (w.Φ a).obj E' ≅ X') (j : (w.Φ a).obj Y ≅ Y') {v}
    (h : (w.Φ a).map u ≫ j.hom = i.hom ≫ v) : w.F.IsExact ((w.Φ a).map f ≫ i.hom) v :=
  isExact_iso (f := (w.Φ a).map f) (g := (w.Φ a).map u) ⟨by rw [← Functor.map_comp, x.zero, Functor.map_zero], x.add.trans (w.F.comap_dim ..)⟩ i.symm (.refl _) j
    (by simp) (by rw [h]; simp)

theorem yields_ker [Module.Projective R M] [∀ g, Module.Finite R (M.Part g)] (h : Fit n w.b a (Free R ι c)) (k : Fit n w.b a M) (fin : isFin _ ((Cx.of X R).obj M))
    {d : Free R ι c ⟶ M} (x : (w.rank a).IsExact (C := ⟨_, fin⟩) f (ObjectProperty.homMk ((Cx.of X R).map d)))
    (mem : ∀ v, v ∈ B ↔ v ∈ rows ι (w.probe.deg (w.degree a c)) ∧ ∀ p i, (v · p i) ∈ rise (each (changeCoefficients (odd w.z.e) _) ι) (linear d ∘ₗ (row c).toLinearMap).ker) :
    w.Yields a f B := by
  refine ⟨h, fun p v m => (mem _).2 ⟨fun k t => w.mix_mem p (((mem v).1 m).1 k t), fun q i => ?_⟩, _, ⟨w.z.reg w.L h, .of (w.z.regular w.L k), w.z.map w.L w.b a d, 𝟙 _, _, _,
    exact_map x (w.iso a _) (w.iso a fin) (w.iso_comm a (sheaf R ι c).2 fin d), fun _ _ => by rw [CategoryTheory.Functor.map_id, Category.comp_id], rfl⟩, Submodule.ext fun v => ?_⟩
  · convert Submodule.sum_mem _ fun a (_ : a ∈ Finset.univ) => smul_of_tower_mem _ (w.z.t p a q.2) (((mem v).1 m).2 (q.1, a) i) using 1
    ext; simp [turn, mix_apply]
  rw [CategoryTheory.Functor.map_id, ModuleCat.hom_id, Submodule.map_id, mem, ← w.z.range_ev w.K w.L h]
  exact ⟨fun ⟨u, m, e⟩ => e ▸ ⟨⟨u, rfl⟩, (w.z.ev_ker ..).1 m⟩, fun ⟨⟨u, e⟩, m⟩ => ⟨u, (w.z.ev_ker ..).2 (e ▸ m), e⟩⟩

theorem linear_comp {N : Graded R S.width} [Coherent N] {A B Y} (i : B ≅ N.obj) (φ : _ → Matrix ι κ ℤ) (f : A ⟶ B) (u : (Twist R _ (a + 1)).obj B ⟶ Y) :
    (Angles.linearOn φ a (a + 1) A ≫ biproduct.map fun _ => (Twist R _ (a + 1)).map f ≫ u) = biproduct.matrix fun p q =>
      ((Twist R _ a).map f ≫ ((Twist R _ a).mapIso i ≪≫ N.twistIso a).hom) ≫ arrow (∑ j, φ j p q • N.axis j rfl) ≫ ((Twist R _ _).mapIso i ≪≫ N.twistIso (a + 1)).inv ≫ u := by
  refine biproduct.hom_ext _ _ fun q => biproduct.hom_ext' _ _ fun p => ?_
  simp only [Angles.linearOn, Category.assoc, biproduct.map_π, biproduct.matrix_π_assoc, biproduct.matrix_π, biproduct.ι_desc_assoc, biproduct.ι_desc, Iso.trans_hom, Iso.trans_inv,
    ← reassoc_of% linear_twistIso, Preadditive.sum_comp, Preadditive.comp_sum, Preadditive.zsmul_comp, Preadditive.comp_zsmul, Functor.mapIso_hom, Functor.mapIso_inv,
    reassoc_of% (Angles.twists (space S.width) R).natural, Iso.map_hom_inv_id_assoc]

theorem ev_axis (h : Fit n w.b a (Free R ι c)) (k : Fit n w.b (a + 1) (Free R ι c)) (j v) : w.z.ev w.K w.L k (((w.K.value _ w.z.e).map (X := w.z.reg w.L h) (Y := w.z.reg w.L k)
    ((((w.z.tilt w.L w.b).graded R).obj (Free R ι c)).axis j rfl)).hom v) = w.turn (.X j) (w.inner (1 ⊗ₜ (polar X n).val j) (w.z.ev w.K w.L h v)) := by
  have := Reg.up_eq (M := w.z.reg w.L h) (N := w.z.reg w.L k) ((((w.z.tilt w.L w.b).graded R).obj (Free R ι c)).axis j rfl) ((w.z.lifts w.L w.b a).axis j)
  refine funext₃ fun q p i => congr($this (v.1 p.1) q p.2 i).trans ?_
  change (w.L.inner R).mat (w.z.φ (1 ⊗ₜ .X j)) _ _ _ = _
  simp [w.z.axis, turn, inner, mix_apply, Probe.mat_apply, Probe.move_act, Finset.smul_sum, -TensorProduct.tmul_smul]
  simp only [TensorProduct.tmul_smul, mul_smul_comm]; rfl

theorem ev_kos (h : Fit n w.b a (Free R ι c)) (k : Fit n w.b (a + 1) (Free R ι c)) (A B) :
    exc ((rows _ A).map (.pi fun U => ∑ T, ((w.K.value _ w.z.e).map (X := w.z.reg w.L h) (Y := w.z.reg w.L k)
      (∑ i, State.koszul i T U • (((w.z.tilt w.L w.b).graded R).obj (Free R ι c)).axis i rfl)).hom ∘ₗ .proj T)) (rows _ B) =
    exc ((rows _ (A.map (w.z.ev w.K w.L h))).map (kos fun j => w.turn (.X j) * w.inner (1 ⊗ₜ (polar X n).val j))) (rows _ (B.map (w.z.ev w.K w.L k))) :=
  excess_koszul (w.K.value _ w.z.e) (w.z.ev_injective ..) (ev_axis h k) A B

namespace Yields
variable (h : w.Yields a f A)
include h

theorem le : A ≤ rows ι (w.probe.deg (w.degree a c)) := have ⟨_, _, e⟩ := h.gives; e ▸ LinearMap.map_le_range.trans (w.z.range_ev ..).le

theorem alike (k : Alike (w.rank a) g f) : w.Yields a g A := by
  refine ⟨h.1, h.2, h.3.imp fun _ => .imp_left (·.alike fun _ u => ?_)⟩
  have le {E E'} {f : E ⟶ sheaf R ι c} {g : E' ⟶ _} (k : Alike (w.rank a) g f) {Y} (u : _ ⟶ Y) : w.F.r ((w.Φ a).map g ≫ u) ≤ w.F.r ((w.Φ a).map f ≫ u) :=
    have ⟨_, v, t⟩ := IsTri.cone f
    rank_le_of_cone (t.map (w.Φ a)) (by rw [← Functor.map_comp]; exact (k v).trans (t.zero ▸ (w.rank a).zero ..)) u
  exact (congrArg w.F.r (Category.assoc ..)).trans (((le k _).antisymm (le (fun _ u => (k u).symm) _)).trans (congrArg w.F.r (Category.assoc ..)).symm)

theorem push (k : Fit n w.b a (Free R κ c')) {m : Matrix ι κ _} (p : Maps _ c c' m) : w.Yields a (f ≫ matrix m p) (A.map (w.probe.mat m)) := by
  obtain ⟨fit, s, A, g, rfl⟩ := h
  refine ⟨k, ?_, _, (g.push (N := w.z.reg w.L k) (w.z.map w.L w.b a (strict m p))).alike fun _ u => congrArg (w.F.r <| · ≫ u) ?_, ?_⟩
  · rintro q _ ⟨v, m, rfl⟩
    exact ⟨_, s q v m, funext₃ fun _ _ _ => by
      simpa [turn, mix_apply, Probe.mat_apply, Finset.sum_mul, Finset.smul_sum, (w.z.kernel w.K).testObject_act] using Finset.sum_comm (β := Forms X R)⟩
  · rw [Functor.map_comp, Category.assoc]; exact (_ ≫= w.iso_comm a (sheaf R ι c).2 (sheaf R κ c').2 (strict m p)).trans (Category.assoc ..).symm
  simp only [← map_comp]
  exact congrArg A.map (LinearMap.ext (w.z.ev_strict w.K w.L fit k m p))

theorem rank : (w.rank a).r f = rdim R A := by
  obtain ⟨_, -, A, g, rfl⟩ := h
  rw [realDim_map_eq₂ fun _ _ => (map_eq_zero_iff _ (w.z.ev_injective ..)).1, ← g.rank w.same, w.F.comp_iso]; rfl

theorem exc (k : w.Yields a g B) {u : _ ⟶ Y} (x : (w.rank a).IsExact g u) : (w.rank a).r (f ≫ u) = Marked.exc A B := by
  obtain ⟨_, -, A, p, rfl⟩ := h
  obtain ⟨_, -, B, q, rfl⟩ := k
  rw [excess_map_of_injective₂ (w.z.ev_injective ..), ← p.exc w.same q (exact_map x (w.iso a _) (.refl _) ((w.iso a _).hom_inv_id_assoc _).symm), Category.assoc, Iso.hom_inv_id_assoc,
    Iso.refl_hom, Category.comp_id, ← Functor.map_comp]; rfl

theorem koszul (k : w.Yields (a + 1) g B) {u : _ ⟶ Y} (x : (w.rank (a + 1)).IsExact g u) :
    w.F.r (Angles.linearOn State.koszul a (a + 1) (w.Ψ.obj E) ≫ biproduct.map fun _ => (w.Φ (a + 1)).map (f ≫ u)) ≤
      Marked.exc ((rows _ A).map (kos fun j => w.inner (1 ⊗ₜ (polar X n).val j))) (rows _ B) := by
  have := finDim_of_le h.le
  choose q inv using w.z.exists_inv
  refine le_trans (le_of_eq ?_) (kos_units w.turn _ (fun _ _ _ => funext₂ (by simp [inner, turn, mix_apply])) (p := .X) (q := q)
    (fun j => .trans (by simp only [turn, MonoidHom.coe_mk, OneHom.coe_mk, inv, map_one w.z.t]) w.turn.map_one) h.2 k.2)
  obtain ⟨_, -, A, p, rfl⟩ := id h
  obtain ⟨_, -, B, q, rfl⟩ := id k
  have := w.coherent (sheaf R ι c).2
  refine .trans (congrArg w.F.r ?_) ((p.matrix w.same q (exact_map x (w.iso _ _) (.refl _) ((w.iso _ _).hom_inv_id_assoc _).symm)
    fun T U => ∑ i, State.koszul i T U • (((w.z.tilt w.L w.b).graded R).obj (Free R ι c)).axis i rfl).trans ?_)
  · rw [Functor.map_comp, Iso.refl_hom, Category.comp_id]
    exact linear_comp (B := w.Ψ.obj (sheaf R ι c)) (ObjectProperty.isoMk _ (((w.z.tilt w.L w.b).largeOf R).app (Free R ι c))) _ (w.Ψ.map f) _
  exact ev_kos h.1 k.1 A B

end Yields
end View
end GaussianVarieties.Heart

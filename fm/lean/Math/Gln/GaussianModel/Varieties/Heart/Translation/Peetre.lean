import Gln.GaussianModel.Varieties.Heart.Translation.Lifting
import Gln.GaussianModel.Varieties.Jets.Dimension

noncomputable section
namespace GaussianVarieties.Heart
open RamanujanBound RamanujanBound.Variety GaussianCohomology Jets Submodule MulOpposite GaussianFoundations.Laurent Marked Matrix Filter
open Fintype (card)
open Module (finrank)
open scoped TensorProduct
variable {X : Variety Qbar} {S : Blocks} [e : Embedded X S] {R V W N ι : Type} [OpField R] [Algebra Qbar R] [Fintype ι] [Fintype N] [DecidableEq N]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] {Φ : Fields e} {t : S.ι → ℕ} {a b : X.G}

variable (X) in
def markIdeal (u : S.ι → ℕ) (p : S.Spot) : Submodule Qbar X.A := ((p.mark.ideal u).map e.reduce).restrictScalars Qbar

def based (g : X.G) (l : Fin (finrank Qbar (X.deg g))) : X.A := have := e; (Module.finBasis Qbar (X.deg g) l).1

theorem based_mem (g : X.G) (l) : based g l ∈ X.deg g := Subtype.prop _

def IsNearlyLocal (T : Move Φ t) (u : S.ι → ℕ) (s : Finset S.Spot) (gap : ℝ) (v v' w : X.G) : Prop := ∃ (I : Submodule Qbar (boundedMultiIndices t → X.A)) (_ : Module.Finite Qbar I)
  (E : S.Spot → Matrix (Fin (finrank Qbar (X.deg w))) (Fin (finrank Qbar (X.deg w))) Qbar), finrank Qbar I ≤ gap ∧
    (∀ f : _ → X.A, (∀ l, f l ∈ X.deg v) → ∑ l, f l • T.θ (based w l) T.o = 0 → ∀ p k, ∑ l, E p k l • f l ∈ markIdeal X u p) ∧
    ∀ f : _ → X.A, (∀ l, f l ∈ X.deg v') → (∀ p ∈ s, ∀ k, ∑ l, E p k l • f l ∈ markIdeal X u p) → ∑ l, f l • T.θ (based w l) T.o ∈ I

omit e in
theorem exists_conditions [DecidableEq ι] (φ : ι → X.A) (I J : Ideal X.A) : ∃ E : Matrix ι ι Qbar, ∀ f : ι → X.A,
    ∑ l, (X.snd X).ring (φ l) * (X.fst X).ring (f l) ∈ I.map (X.fst X).ring ⊔ J.map (X.snd X).ring ↔ ∀ k, ∑ l, E k l • f l ∈ I := by
  obtain ⟨g, inv⟩ := exists_quasi ((J.restrictScalars Qbar).mkQ ∘ₗ Fintype.linearCombination Qbar φ)
  let c := g ∘ₗ (J.restrictScalars Qbar).mkQ
  refine ⟨fun k l => c (φ l) k, fun f => ⟨fun h k => ?_, fun h => ?_⟩⟩
  · let π : (X.prod X).A →ₗ[Qbar] X.A := (TensorProduct.rid Qbar X.A).toLinearMap ∘ₗ (LinearMap.proj k ∘ₗ c).lTensor X.A
    have val (a b) : π ((X.snd X).ring b * (X.fst X).ring a) = c b k • a := congrArg π (a₂ := a ⊗ₜ b) ((Algebra.TensorProduct.tmul_mul_tmul 1 a b 1).trans (by rw [one_mul, mul_one]))
    rw [Ideal.map, Ideal.map, ← Ideal.span_union] at h
    simpa only [one_mul, map_sum, val] using span_induction (p := fun z _ => ∀ r, π (r * z) ∈ I) (by
      rintro _ (⟨x, m, rfl⟩ | ⟨x, m, rfl⟩) <;> refine box_induction (fun a b => ?_) (by simp +contextual only [add_mul, map_add, add_mem, implies_true])
      · rw [mul_assoc, ← map_mul, val]; exact I.smul_of_tower_mem _ (I.mul_mem_left _ m)
      · rw [mul_right_comm, ← map_mul, val, show c _ = 0 from (congrArg g ((Quotient.mk_eq_zero _).2 (J.mul_mem_left _ m))).trans (map_zero g)]; simp)
      (by simp) (by simp +contextual only [mul_add, map_add, add_mem, implies_true]) (fun a _ _ h r => mul_assoc r a _ ▸ h _) h 1
  have : ∑ l, (X.snd X).ring (∑ k, c (φ l) k • φ k) * (X.fst X).ring (f l) = ∑ k, (X.snd X).ring (φ k) * (X.fst X).ring (∑ l, c (φ l) k • f l) := by
    simp only [map_sum, Finset.sum_mul, Finset.mul_sum, Algebra.smul_def, map_mul, Map.Linear.commutes, mul_assoc, mul_left_comm]; exact Finset.sum_comm
  refine mem_sup.2 ⟨_, this ▸ sum_mem fun k _ => Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (h k)), _, ?_, add_sub_cancel (∑ l, (X.snd X).ring (∑ k, c (φ l) k • φ k) * _) _⟩
  simp only [← Finset.sum_sub_distrib, ← sub_mul, ← map_sub]
  exact sum_mem fun l _ => Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ((Submodule.Quotient.eq (J.restrictScalars Qbar)).1
    (by simpa only [LinearMap.comp_apply, Fintype.linearCombination_apply_single, one_smul] using! (inv (Pi.single l 1)).symm)))

def shearLin (τ : X.A →ₐ[Qbar] Matrix N N X.A) : Module.End Qbar (N → X.A) :=
  ⟨⟨shear τ, fun _ _ => by ext; simp [shear, Finset.sum_add_distrib]⟩, fun _ _ => by ext; simp [shear, Finset.smul_sum]⟩

theorem Move.jets_eq (T : Move Φ t) (f φ : ι → X.A) :
    ∑ l, f l • T.θ (φ l) T.o = shearLin T.θ fun j => (T.op j).choose.hom (∑ l, (X.snd X).ring (φ l) * (X.fst X).ring (f l)) := by
  have one (τ : X.A →ₐ[Qbar] Matrix _ _ X.A) (a) : shear τ (Pi.single T.o a) = τ a T.o := by rw [shear, Fintype.sum_eq_single T.o] <;> simp +contextual [funext_iff]
  simp only [map_sum, FirstVariableOperator.map_mul, fun j => (T.op j).choose_spec.2, ← Finset.sum_fn]
  refine Finset.sum_congr rfl fun l _ => ?_
  refine (single_vecMul (T.θ (φ l)) T.o (f l)).symm.trans ?_
  rw [← (T.inv (Pi.single _ _)).2, one]
  ext; simpa [shearLin, shear, mul_comm (φ l), vecMul, dotProduct, mul_apply, Finset.sum_mul] using Finset.sum_comm

variable (Φ) in
theorem eventually_isNearlyLocal : ∀ᶠ a : ℕ in atTop, ∀ b : ℕ, ∀ δ > (0 : ℝ), δ ≤ 1 → ∀ ε > 0, ∃ s, ∀ᶠ n : ℕ in atTop, ∀ (T : Move Φ fun i => ⌈δ * (S.units n i : ℕ)⌉₊),
    (reach fun i => ⌈δ * (S.units n i : ℕ)⌉₊) * (Φ.γ + 1) ≤ n → ∀ v ∈ Set.Icc (a • S.units n) (b • S.units n), ∀ v' ∈ Set.Icc (a • S.units n) (b • S.units n),
    ∀ w ∈ Set.Icc (a • S.units n) (b • S.units n), IsNearlyLocal T (S.units n) s (ε * S.vol (S.units n) ^ 2) (e.unit v) (e.unit v') (e.unit w) := by
  filter_upwards [eventually_mem_thick Φ, exists_spots X, finrank_thick_le X, eventually_gt_atTop 0] with a ker spots count pos b δ δ0 δ1 ε ε0
  obtain ⟨C, count⟩ := count b
  obtain ⟨ζ, ζ0, small⟩ := exists_pos_mul_lt ε0 |C|
  obtain ⟨δ', l, lt⟩ := exists_between (max_lt δ0 (show δ - ζ / 2 < δ by linarith))
  obtain ⟨δ0', l⟩ := max_lt_iff.1 l
  obtain ⟨s, spots⟩ := spots b δ' δ lt δ1
  use s
  filter_upwards [eventually_gt_atTop 0, (tendsto_natCast_atTop_atTop.const_mul_atTop ζ0).eventually_ge_atTop 2] with n n0 big T room v hv v' hv' w hw
  have u0 := S.units_pos n0
  let z : Size S := ⟨S.units n, fun i => ⌈δ * (S.units n i : ℕ)⌉₊, fun i => Nat.ceil_pos.2 (mul_pos δ0 (Nat.cast_pos.2 (u0 i))), fun _ => Nat.ceil_le.2 (mul_le_of_le_one_left (Nat.cast_nonneg _) δ1)⟩
  let t' (i) := ⌈δ' * (S.units n i : ℕ)⌉₊
  have le : t' ≤ z.t := fun _ => Nat.ceil_mono (by gcongr)
  have low : a • z.t ≤ a • S.units n := nsmul_le_nsmul_right z.le a
  replace count := count z t' ζ ζ0.le le (fun i => Nat.ceil_pos.2 (mul_pos δ0' (Nat.cast_pos.2 (u0 i)))) (fun i => by
    simp only [z, t', Blocks.units]; split
    · nlinarith [Nat.ceil_lt_add_one (show 0 ≤ δ * n by positivity), Nat.le_ceil (δ' * n), n.cast_nonneg (α := ℝ)]
    · exact le_add_of_le_of_nonneg (Nat.cast_le.2 ((Nat.ceil_le.2 (by simpa)).trans (Nat.one_le_ceil_iff.2 (by simpa)))) (by positivity))
    v' ⟨low.trans hv'.1, hv'.2⟩ w ⟨low.trans hw.1, hw.2⟩
  let D : (X.prod X).A →ₗ[Qbar] boundedMultiIndices z.t → X.A := .pi fun j => ⟨(T.op j).choose.hom, fun c r => by
    simpa only [Algebra.smul_def, Map.Linear.commutes] using! (T.op j).choose.map_mul (algebraMap _ _ c) r⟩
  let A (t) := (X.prod X).deg (e.unit v', e.unit w) ⊓ (e.thick t).restrictScalars Qbar
  choose E iff using fun p : S.Spot => exists_conditions (based (e.unit w)) ((p.mark.ideal (S.units n)).map e.reduce) (((p.dual δ).ideal (S.units n)).map e.reduce)
  have mem {v} {f : _ → X.A} (h : ∀ l, f l ∈ X.deg v) := Submodule.sum_mem _ fun l (_ : l ∈ Finset.univ) => box_mem (h l) (based_mem (e.unit w) l)
  refine ⟨(shearLin T.θ ∘ₗ D ∘ₗ (A t').subtype).range, inferInstance, E, ?_, fun f m zero p => (iff ..).1 (thick_le_pairIdeal _ _ _ ?_), 
    fun f m h => ⟨⟨_, mem m, ?_⟩, (T.jets_eq f (based _)).symm⟩⟩
  · have p := (shearLin T.θ ∘ₗ D ∘ₗ (A t').subtype).finrank_range_add_finrank_ker
    have q := (comapSubtypeEquivOfLe (p := A z.t) (q := A t') (inf_le_inf_left _ (iSup_mono (α := Ideal _) fun i => Ideal.pow_le_pow_right (le i)))).finrank_eq.ge.trans
      (finrank_mono (t := (shearLin T.θ ∘ₗ D ∘ₗ (A t').subtype).ker) fun f m => (congrArg _ (funext fun j => (T.op j).choose_spec.1 _ m.2)).trans (map_zero (shearLin T.θ)))
    have eq (t) : finrank Qbar (((X.prod X).O.sub (e.thick t)).deg (e.unit v', e.unit w)) = finrank Qbar (A t) :=
      LinearEquiv.finrank_eq ⟨⟨⟨fun x => ⟨x.1.1, x.2, x.1.2⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun x => ⟨⟨x.1, x.2.2⟩, x.2.1⟩, fun _ => rfl, fun _ => rfl⟩
    rw [eq, eq, show z.vol = S.vol (S.units n) by simp [Size.vol, z]] at count
    rify at p q
    grw [le_abs_self C, small.le] at count
    linarith
  · refine ker z T v (low.trans hv.1) w (low.trans hw.1) (e.unit_times .. ▸ e.sub_mem_cone fun i => le_trans ?_ (hv.1 i)) _ (mem m) (congrFun ?_)
    · simp only [Pi.smul_apply, Blocks.units]; split; exacts [(mul_one _).trans_le (room.trans (Nat.le_mul_of_pos_left _ pos)), by simp]
    exact (T.inv _).1.symm.trans ((congrArg (shearLin T.τ) ((T.jets_eq ..).symm.trans zero)).trans (map_zero _))
  obtain ⟨v', rfl⟩ := exists_add_of_le hv'.1
  obtain ⟨w, rfl⟩ := exists_add_of_le hw.1
  exact spots _ u0 v' (le_add_self.trans hv'.2) w (le_add_self.trans hw.2) _ (by simpa only [← e.unit_times, ← e.unit_plus] using mem m) fun p k => (iff ..).2 (h p k)

def slice {B : Type} [AddCommGroup B] [Module Qbar B] (φ : Module.Dual Qbar R) : R ⊗[Qbar] B →ₗ[Qbar] B := (TensorProduct.lid Qbar B).toLinearMap ∘ₗ φ.rTensor B

theorem mem_baseChange {B : Type} [AddCommGroup B] [Module Qbar B] {P : Submodule Qbar B} {f} : f ∈ P.baseChange R ↔ ∀ φ, slice φ f ∈ P := by
  classical
  refine ⟨fun h φ => baseChange_induction h (fun _ _ => P.smul_mem _) (by simp +contextual [add_mem]), fun h => ?_⟩
  have b := Module.Free.chooseBasis Qbar R
  obtain ⟨c, rfl⟩ := TensorProduct.eq_repr_basis_left b f
  exact sum_mem fun i m => tmul_mem_baseChange_of_mem _ (by simpa [slice, Finsupp.sum, Finsupp.single_apply, Finsupp.mem_support_iff.1 m] using h (b.coord i))

theorem realDim_baseChange₂ {B : Type} [AddCommGroup B] [Module Qbar B] (P : Submodule Qbar B) [Module.Finite Qbar P] : rdim R (P.baseChange R) = finrank Qbar P :=
  (realModuleDim_congr ((LinearEquiv.ofInjective (P.subtype.baseChange R) (Module.Flat.lTensor_preserves_injective_linearMap _ P.injective_subtype)).symm.trans
    ((Module.finBasis Qbar P).baseChange R).equivFun)).trans (by rw [realModuleDim_pi]; simp)

omit e in
theorem slice_mul (φ : Module.Dual Qbar R) (f) (a : X.A) : slice φ (f * 1 ⊗ₜ a) = slice φ f * a := f.inductionOn (by simp [slice]) (by simp +contextual [add_mul])

namespace Probe
variable (x : Probe (formed X R) R V) (y : Probe (formed X R) R W)

def shift (d : X.G) : Probe (formed X R) R V := ⟨x.act, (x.deg <| · + d), fun h => x.mem (by simpa)⟩

def prod : Probe (formed X R) R (V × W) := @mk _ _ _ _ _ _ _ _ _ _ ((LinearMap.prodMapRingHom R V W).comp (x.act.prod y.act)) (fun a => (x.deg a).prod (y.deg a))
  (fun h => And.imp (x.mem h) (y.mem h)) fun a => Module.Finite.iff_fg.2 (.prod (Module.Finite.iff_fg.1 (x.finite a)) (Module.Finite.iff_fg.1 (y.finite a)))

irreducible_def combine (g : X.G) : (Fin (finrank Qbar (X.deg g)) → V) →ₗ[R] V := ∑ l, x.act (op (1 ⊗ₜ based g l)) ∘ₗ .proj l

variable {x} {A : Submodule R V} (h : ∀ c, ∀ v ∈ A, x.act (op (c ⊗ₜ 1)) v ∈ A)
include h

theorem mem_combine {f v} (m : f ∈ forms X R a) (k : v ∈ A) : x.act (op f) v ∈ (rows _ A).map (x.combine a) := by
  refine baseChange_induction m (fun c f m => ⟨fun l => x.act (op (((Module.finBasis _ _).repr (⟨f, m⟩ : X.deg a) l • c) ⊗ₜ 1)) v, fun _ _ => h _ v k, ?_⟩)
    fun _ _ => by rw [op_add, map_add]; exact add_mem
  conv_rhs => rw [← show _ = f from congrArg Subtype.val ((Module.finBasis Qbar (X.deg a)).sum_repr ⟨f, m⟩)]
  simp [combine_def, ← Module.End.mul_apply, ← map_mul, ← op_mul, TensorProduct.tmul_sum, TensorProduct.smul_tmul', based, -Module.Basis.sum_repr, -op_smul]

def generate [Module.Finite R A] (g : X.G) : Probe (formed X R) R V := ⟨x.act, fun a => (rows _ A).map (x.combine (a - g)), by
  rintro a b f _ m ⟨v, k, rfl⟩
  rw [x.combine_def (a - g), LinearMap.sum_apply, map_sum]
  exact sum_mem fun l t => by simpa using mem_combine h (a := b - g) (forms_mul (forms_tmul 1 (based_mem (a - g) l)) m) (k l trivial)⟩

end Probe

namespace Kernel
variable {ε : R →ₐ[Qbar] R} (K K' : Kernel X ε) (u : S.ι → ℕ)

def marked (g : X.G) : Marked R R S.Spot (K.ι → Forms X R) := ⟨K.plain.act.comp Algebra.TensorProduct.includeLeftRingHom.op, K.plain.deg g,
  fun p => rows _ ((markIdeal X u p).baseChange R), fun _ _ => K.plain.mem (forms_tmul _ (by simpa using X.one_mem)),
  fun c _ v m i t => show v i * odd ε c.unop ⊗ₜ 1 ∈ _ from baseChange_induction (m i t) (by simp +contextual [tmul_mem_baseChange_of_mem]) (by simp +contextual [add_mul, add_mem])⟩

instance (g) : FinDim R (K.marked u g).top := inferInstanceAs (FinDim R (K.plain.deg g))

theorem exists_retraction (g) : ∃ p, (K.marked u g).Linear (K.marked u g) p ∧ (∀ v, p v ∈ K.plain.deg g) ∧ ∀ v ∈ K.plain.deg g, p v = v := by
  obtain ⟨d, w⟩ : ∃ d : Matrix K.ι K.κ _, ∀ i j, changeCoefficients (Heart.even ε) _ (d i j) = K.d i j := ⟨_, (K.even · · |>.choose_spec)⟩
  have ind (ι : Idx) := (isInduced_changeCoefficients (Heart.even ε) X.A).each ι
  have eq : K.plain.deg g = rise (each (changeCoefficients (Heart.even ε) X.A) _) ((Probe.self X R).ker d (K.b + g)) := by
    rw [rise_inf (ind _), rise_pi, rise_ker (f' := (Probe.self X R).mat K.d) (ind _) (ind K.κ) fun _ => funext (by simp [Probe.mat_apply, changeCoefficients_mul, w])]
    simp only [Probe.self_deg, forms, rise_baseChange]; rfl
  obtain ⟨p, mem, fix⟩ := exists_retraction_of_fg (A := (Probe.self X R).ker d (K.b + g)) (Module.Finite.iff_fg.1 inferInstance)
  have act (c v) : (K.marked u g).act c (each (changeCoefficients (Heart.even ε) X.A) _ v) = odd ε c.unop • each (changeCoefficients (Heart.even ε) X.A) _ v := funext fun i =>
    (commute_changeCoefficients (ε := ε) (v i) (c.unop ⊗ₜ 1)).eq.trans (.trans (congrArg (· ⊗ₜ _ * _) (mul_one _).symm) (smul_one_mul (odd ε c.unop) (changeCoefficients (Heart.even ε) X.A (v i))))
  rw [eq]
  let q := (ind K.ι).map (each (changeCoefficients (Heart.even ε) X.A) _) p
  refine ⟨q, fun c => LinearMap.congr_fun ((ind K.ι).hom_ext (f := q ∘ₗ (K.marked u g).act c) (g := (K.marked u g).act c ∘ₗ q) (by simp [act, q])), fun v => ?_,
    rise_le (B := LinearMap.eqLocus _ .id) |>.2 (by simp +contextual only [q, LinearMap.mem_eqLocus, IsInduced.map_apply, fix, LinearMap.id_apply, implies_true])⟩
  exact rise_mem (A := ⊤) ((ind _).map_apply p) (fun v _ => mem v) (by simp [rise, (ind _).span_eq])

variable {K K' u}

theorem combine_apply (T : Move Φ t) (v : _ → K.ι → Forms X R) (j p) :
    (K.plain.move T.moves').combine b (fun l => Pi.single T.o (v l)) j p = ∑ l, v l p * 1 ⊗ₜ T.θ (based b l) T.o j := by
  simp [Probe.combine_def, Probe.move_act, Probe.mat_apply, Pi.single_apply, ite_apply]

theorem peetre_jet_bound {T : Move Φ t} {s gap η g₀ g₁} (test : IsNearlyLocal T u s gap (K.b + g₀) (K'.b + g₁) b) {g : _ →ₗ[R] _} (top : ∀ v, g v ∈ K'.plain.deg g₁)
    (loc : ∀ p ∈ s, exc (((K.marked u g₀).part p).map g) ((K'.marked u g₁).mark p) ≤ η) :
    rdim R ((rows _ (K.plain.deg g₀) ⊓ ((K.plain.move T.moves').combine b ∘ₗ (LinearMap.single R _ T.o).compLeft _).ker).map
      ((K'.plain.move T.moves').combine b ∘ₗ (LinearMap.single R (fun _ => _) T.o ∘ₗ g).compLeft _)) ≤ s.card * finrank Qbar (X.deg b) * η + card K'.ι * gap := by
  obtain ⟨I, _, E, small, pass, all⟩ := test
  let c (K : Kernel X ε) (p : _ × _) : (_ → K.ι → Forms X R) →ₗ[R] K.ι → Forms X R := ∑ l, E p.1 p.2 l • .proj l
  rw [← exc_ker_eq_rdim_map]
  refine (excess_mono₄ le_rfl (inf_le_right (a := ⨅ p ∈ s ×ˢ Finset.univ, ((K'.marked u g₁).mark p.1).comap (g ∘ₗ c K p)))).trans (excess_inf₃.trans_le (add_le_add ?_ ?_))
  · refine (excess_iInf_le₂ ..).trans ((Finset.sum_le_card_nsmul _ _ η fun p m => le_trans ?_ (loc _ (Finset.mem_product.1 m).1)).trans (by simp))
    rw [← excess_map_eq_excess_comap, map_comp]
    refine excess_mono₄ (map_mono (map_le_iff_le_comap.2 fun v m => ⟨?_, fun i t => mem_baseChange.2 fun φ => ?_⟩)) le_rfl
    · rw [LinearMap.sum_apply]; exact Submodule.sum_mem _ fun l _ => (K.plain.deg g₀).smul_of_tower_mem (E p.1 p.2 l) (m.1 l trivial)
    simpa [c] using pass (fun l => slice φ (v l i)) (fun l => mem_baseChange.1 ((m.1 l t).1 i t) φ)
      (funext fun j => by simpa [slice_mul] using congrArg (slice φ) ((combine_apply T v j i).symm.trans (congrFun₂ m.2 j i))) p.1 p.2
  let π : R ⊗[Qbar] (boundedMultiIndices t → X.A) →ₗ[R] boundedMultiIndices t → Forms X R := .pi fun j => (LinearMap.proj j).baseChange R
  have pi (f : R ⊗[Qbar] (boundedMultiIndices t → X.A)) (φ j) : slice φ f j = slice φ (π f j) := f.inductionOn (by simp [slice, π]) (by simp +contextual)
  have onto : Function.Surjective π := fun v => ((TensorProduct.piRight Qbar Qbar R _).surjective v).imp fun f => Eq.trans (f.inductionOn (fun _ _ => rfl) (by simp +contextual only [map_add, implies_true]))
  have : Module.Finite R (I.baseChange R) := .range _
  rw [exc_ker_eq_rdim_map, ← realDim_map_eq₂ (g := (flipRows R _ (boundedMultiIndices t) K'.ι).toLinearMap) fun _ _ => (LinearEquiv.map_eq_zero_iff _).1, ← map_comp]
  refine (realModuleDim_mono (B := rows K'.ι ((I.baseChange R).map π)) ?_).trans (by grw [rdim_submodule_pi_eq_sum, realDim_map_le₂, realDim_baseChange₂, small]; simp)
  rintro _ ⟨v, ⟨-, m⟩, rfl⟩ i t
  refine (onto _).imp fun f w => ⟨mem_baseChange.2 fun φ => ?_, w⟩
  convert all (fun l => slice φ (g (v l) i)) (fun l => mem_baseChange.1 ((top _).1 i t) φ) fun p k l => by
    simpa [c] using mem_baseChange.1 ((mem_iInf _).1 ((mem_iInf _).1 m (p, l)) (by simpa) i t) φ using 1
  exact funext fun j => (pi ..).trans (congr(slice φ ($w j)).trans ((congrArg _ (combine_apply T (g <| v ·) j i)).trans (by simp [slice_mul])))

end Kernel
end GaussianVarieties.Heart

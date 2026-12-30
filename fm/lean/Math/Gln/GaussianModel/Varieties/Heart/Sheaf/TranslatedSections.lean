import Gln.GaussianModel.Varieties.Heart.Sheaf.DirectImage
import Gln.GaussianModel.Varieties.Heart.Translation.TranslatedBundle

noncomputable section
namespace GaussianVarieties.Heart
open CategoryTheory RamanujanBound GaussianCohomology Jets Submodule MulOpposite GaussianFoundations.Laurent GaussianVarieties.Heart.Graded
open scoped TensorProduct
variable {X : Variety Qbar} {S : Blocks} [e : Embedded X S] {R ι κ : Type} [OpField R] [Algebra Qbar R] [Fintype ι] [Fintype κ] {n : ℕ} [NeZero n]

variable (X R n) in
structure Place extends Stage R S.width where
  φ : Toric R S.width →ₐ[Qbar] Matrix μ μ (Forms X R)
  const (c) : φ (c ⊗ₜ 1) = .diagonal fun _ => even toStage.e c ⊗ₜ 1
  axis (j) : φ (1 ⊗ₜ .X j) = (t (.X j)).map fun c => 1 ⊗ₜ (c • (polar X n).val j)

instance (b : X.G) : Module.Projective R (Free R ι b) := .of_equiv' (row b)

theorem step_mem (k : ℕ) : k • e.step ∈ e.cone := nsmul_mem (e.mem_cone.2 ⟨_, rfl⟩) k

theorem polar_mem {a : ℤ} (h : 0 ≤ a) : a • (polar X n).deg ∈ e.cone := by
  lift a to ℕ using h
  exact natCast_zsmul (polar X n).deg a ▸ nsmul_mem (e.mem_cone.2 ⟨_, rfl⟩) a

theorem rise_equiv {U V W : Type} [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] {φ : R →+* R} (j : V →ₛₗ[φ] W) (u : U ≃ₗ[R] V) {A : Submodule R U} (B : Submodule R V)
    (h : ∀ w, u.symm w ∈ A ↔ w ∈ B) : rise (j.comp u.toLinearMap) A = rise j B :=
  congrArg (span R) ((Set.image_comp j u _).trans (congrArg _ ((u.image_eq_preimage_symm _).trans (Set.ext h))))

namespace Place
variable (z : Place X R n) (K : Bundle R S.width) (L : Layers X) (b : X.G) (a : ℤ) {c c' : X.G} {M M' : X.Rep R}

theorem φ_mem {a p} (h : p ∈ (toric R S.width).deg a) : ∀ i j, z.φ p i j ∈ forms X R (a • (polar X n).deg) :=
  line_induction (C := fun a p => ∀ i j, z.φ p i j ∈ forms X R (a • (polar X n).deg)) (by simp)
    (fun _ _ _ => by rw [z.const, Matrix.diagonal_apply, zero_smul]; split; exacts [forms_tmul _ X.one_mem, zero_mem _]) (by simp +contextual [add_mem])
    (fun _ j _ h _ _ => by rw [map_mul, toric_axis, z.axis]; exact sum_mem fun _ _ => forms_mul (h ..) (forms_tmul _ (smul_mem _ _ ((polar X n).mem j)))) h

theorem φ_even (p i j) : z.φ p i j ∈ (Algebra.TensorProduct.map (even z.e) (.id Qbar X.A)).range := by
  induction p using toric_induction generalizing j with
  | const c => rw [z.const, Matrix.diagonal_apply]; split; exacts [⟨c ⊗ₜ 1, rfl⟩, zero_mem _]
  | add _ _ p q => rw [map_add]; exact add_mem (p j) (q j)
  | mul _ j p => rw [map_mul, toric_axis, z.axis]; exact sum_mem fun _ _ => Subalgebra.mul_mem _ (p _) ⟨1 ⊗ₜ _, congrArg (· ⊗ₜ _) (map_one (even z.e))⟩

def d (p) := Matrix.comp _ _ _ _ _ ((K.cx.d p).map z.φ)

abbrev kernel : Kernel X z.e := ⟨⟨K.cx.V 1 × z.μ⟩, ⟨K.cx.V 0 × z.μ⟩, K.tw 1 • (polar X n).deg, z.d K 0, fun _ _ => z.φ_even ..⟩

abbrev tilt : Tilt X n where
  N := ⟨z.μ × L.N⟩
  tw i := b + L.ht i.2 • e.step
  ht i := z.height i.1 + L.ht i.2
  ξ j := Matrix.kronecker ((Algebra.ofId Qbar X.A).mapMatrix (z.t (.X j))) (L.τ ((polar X n).val j))
  comm _ _ := by simp only [commute_iff_eq, Matrix.kronecker, ← Matrix.mul_kronecker_mul, ← map_mul, mul_comm]
  mem j _ _ := X.O.smul_mem' (SetLike.algebraMap_mem_graded X.deg _) (L.moves.mem ((polar X n).mem j) ..) (by module)
  diag j := by
    rintro ⟨p, i⟩ ⟨q, l⟩ (h : z.height q + L.ht l ≤ z.height p + L.ht i)
    have t (h : z.height q ≤ z.height p) : z.t (.X j) p q = if p = q then 1 else 0 := sub_eq_zero.1 (by_contra fun n => (z.lt j p q n).not_ge h)
    obtain k | k := le_or_gt (z.height q) (z.height p)
    · obtain rfl | n := eq_or_ne p q
      exacts [by simp [t k, L.moves.diag _ (Nat.le_of_add_le_add_left h)], by simp [t k, n]]
    · simp [L.moves.diag _ (show L.ht l ≤ L.ht i by omega), show i ≠ l by grind]

abbrev graded (M : X.Rep R) := (((z.tilt L b).graded R).obj M).twist a

abbrev map (f : M ⟶ M') : z.graded L b a M ⟶ z.graded L b a M' := twistMap (((z.tilt L b).graded R).map f) a

def toric : Probe (Heart.toric R S.width).deg R (z.μ → L.N → Forms X R) := (L.inner R).along z.φ.toRingHom (fun a _ => a • (polar X n).deg + b) fun h i j => by
  simpa only [sub_smul, add_sub_add_right_eq_sub] using! z.φ_mem h i j

variable (ι c) in
def unfold : (z.μ × L.N → Free R ι c) ≃ₗ[R] ι → z.μ → L.N → Forms X R :=
  ⟨⟨⟨fun v k p i => (row c).symm (v (p, i)) k, by simp [Pi.add_def]⟩, by simp [Pi.smul_def]⟩, fun w p => row c (w · p.1 p.2), fun _ => by simp, fun _ => by simp⟩

theorem lifts : Lifts (even z.e) (z.graded L b a (Free R ι c)) ((z.toric L (b + c)).pi ι a)
    ((each (each (each (changeCoefficients (odd z.e) _) _) _) _).comp (z.unfold ι L c).toLinearMap) where
  induced := ((((isInduced_changeCoefficients ..).each _).each _).each _).congr (z.unfold ι L c).symm (.refl ..) (by simp)
  deg g := by
    refine .trans ?_ (rise_equiv _ _ (((z.toric L (b + c)).pi ι a).deg g) fun w => ?_).symm
    · simp only [Probe.pi_deg, toric, Probe.along, Probe.move_deg, rise_pi, Probe.self_deg, forms, rise_baseChange]
    have deg (i) : (g + a) • (polar X n).deg + (b + L.ht i • e.step) + c = (g + a) • (polar X n).deg + (b + c) + L.ht i • e.step := by abel
    exact ⟨fun h k t p _ i _ => (congrArg (forms X R) (deg i)).le (row_mem.1 (h (p, i) t) k), fun h p t => row_mem.2 fun k => (deg p.2).symm ▸ h k t p.1 t p.2 t⟩
  const t v := funext₃ fun k p i => by
    change (L.inner R).mat (z.φ (t ⊗ₜ 1)) _ p i = _
    rw [z.const, Probe.mat_diagonal]
    simp [Probe.move_act, Probe.mat_apply, Matrix.one_apply, TensorProduct.tmul_ite]
    exact (z.unfold ι L c v k p i).inductionOn (by simp [TensorProduct.smul_tmul', (commute_odd ..).eq]) (by simp +contextual [add_mul])
  axis j := (z.unfold ι L c).symm.surjective.forall.2 fun w => funext₃ fun k p i => by
    change (L.inner R).mat (z.φ _) _ p i = changeCoefficients _ _ ((row c).symm (((z.tilt L b).axial _).axis j (fun p => row c (w · p.1 p.2)) (p, i)) k)
    rw [Tilt.axis_apply]
    simp only [smul_row]
    simp [z.axis, Probe.move_act, Probe.mat_apply, changeCoefficients_mul, Fintype.sum_prod_type, ← Algebra.smul_def, -TensorProduct.tmul_smul]

variable (n) in
def _root_.GaussianVarieties.Heart.Fit (M : X.Rep R) : Prop := e.GoodFrom M.toMod ((a - (2 * S.width + 5)) • (polar X n).deg + b)

variable {b a}

theorem regular [Module.Projective R M] [∀ g, Module.Finite R (M.Part g)] (h : Fit n b a M) : (z.graded L b a M).Regular (-(S.width + 5)) :=
  ((z.tilt L b).regular fun g l i => h.at (by
    convert add_mem (polar_mem (X := X) (n := n) (a := g - (a - (2 * S.width + 5))) (by omega)) (step_mem (L.ht i.2)) using 1; dsimp only; module)).twist a le_rfl

abbrev reg (h : Fit n b a (Free R ι c)) : Reg S.width (-(S.width + 5)) z.e := ⟨z.lifts L b a, z.regular L h⟩

variable (ι) in
def shuffle : (K.cx.V 1 → ι → z.μ → L.N → Forms X R) ≃ₗ[R] ι → K.cx.V 1 × z.μ → L.N → Forms X R :=
  ⟨⟨⟨fun v k p => v p.1 k p.2, fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun w q k p => w k (q, p), fun _ => rfl, fun _ => rfl⟩

variable (h : Fit n b a (Free R ι c))

def ev : (K.value _ z.e).obj (z.reg L h) →ₗ[R] ι → K.cx.V 1 × z.μ → L.N → Forms X R := (z.shuffle ι K L).toLinearMap ∘ₗ Submodule.subtype _

theorem ev_injective : Function.Injective (z.ev K L h) := (z.shuffle ι K L).injective.comp Subtype.val_injective

theorem mat_toric (p v q) (k : ι) (i) : ((z.toric L b).pi ι a).mat (K.cx.d p) v q k i = (L.inner R).mat (z.d K p) (fun p => v p.1 k p.2) (q, i) := by
  simp only [Probe.mat_apply, Finset.sum_apply, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ => Probe.mat_apply (L.inner R) ..

theorem range_ev : (z.ev K L h).range = rows ι (((z.kernel K).probe L).deg (a • (polar X n).deg + b + c)) := by
  have deg : (K.tw 1 + a) • (polar X n).deg + (b + c) = K.tw 1 • (polar X n).deg + (a • (polar X n).deg + b + c) := by module
  rw [ev, LinearMap.range_comp, range_subtype]
  ext w
  rw [mem_map_equiv]
  exact ⟨fun m k t => ⟨fun p _ => deg ▸ m.1 p.1 t k t p.2 t, funext fun p => (z.mat_toric K L 0 ((z.shuffle ι K L).symm w) p.1 k p.2).symm.trans congr($(m.2) p.1 k p.2)⟩,
    fun m => ⟨fun q t k _ p _ => (congrArg (L.inner R).deg deg).ge ((m k t).1 (q, p) t), funext₃ fun q k p => (z.mat_toric ..).trans (congrFun (m k trivial).2 (q, p))⟩⟩

theorem ev_strict (h' : Fit n b a (Free R κ c')) (m : Matrix ι κ _) (k : Maps _ c c' m) (v) :
    z.ev K L h' (((K.value _ z.e).map (X := z.reg L h) (Y := z.reg L h') (z.map L b a (strict m k))).hom v) = ((z.kernel K).probe L).mat m (z.ev K L h v) := by
  have := Reg.up_eq (M := z.reg L h) (N := z.reg L h') (z.map L b a (strict m k)) (g := .pi fun q => ∑ p, Kernel.outer _ z.e (op (m p q)) ∘ₗ .proj p) <|
    (z.unfold ι L c).symm.surjective.forall.2 fun w => funext₃ fun q p i => by
      change _ = changeCoefficients _ _ ((row c').symm (strict m k (row c (w · p i))) q)
      simp [Matrix.vecMul, dotProduct, changeCoefficients_mul]; rfl
  exact funext₂ fun q p => congr($this (v.1 p.1) q p.2).trans (by simp [Probe.mat_apply]; rfl)

theorem ev_ker (d : Free R ι c ⟶ M) (r : (z.graded L b a M).Regular _) (v) : ((K.value _ z.e).map (X := z.reg L h) (Y := .of r) (z.map L b a d)).hom v = 0 ↔
    ∀ p i, (z.ev K L h v · p i) ∈ rise (each (changeCoefficients (odd z.e) _) ι) (linear d ∘ₗ (row c).toLinearMap).ker := by
  let π : (ι → z.μ → L.N → Forms X R) →ₗ[R] z.μ × L.N → ι → Forms X R := ⟨⟨fun w p k => w k p.1 p.2, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have : (Reg.up (M := z.reg L h) (N := .of r) (z.map L b a d)).ker = (rows _ (rise (each (changeCoefficients (odd z.e) _) ι) (linear d ∘ₗ (row c).toLinearMap).ker)).comap π := by
    rw [← rise_ker (z.reg L h).lifts.induced (Reg.of r).lifts.induced (Reg.up_apply _), rows, ← rise_pi,
      ← rise_comap (f := π) ((((isInduced_changeCoefficients ..).each _).each _).each _) (((isInduced_changeCoefficients ..).each _).each _) fun _ => rfl]
    exact rise_equiv _ _ _ fun w => ⟨fun h p _ => congrFun (LinearMap.mem_ker.1 h) p, fun h => LinearMap.mem_ker.2 (funext (h · trivial))⟩
  exact ⟨fun w p i => this.le congr($w.1 p.1) (p.2, i) trivial, fun w => Subtype.ext (funext fun q => this.ge fun p _ => w (q, p.1) p.2)⟩

theorem deg_eq (le : ∀ p, -(S.width + 3) ≤ K.tw p) (h : Fit n b a (Free R Unit c)) {g} (w : a • (polar X n).deg + b + c = g) :
    ((z.kernel K).probe L).deg g = (rows _ ((L.inner R).deg (K.tw 2 • (polar X n).deg + g))).map ((L.inner R).mat (z.d K 1)) := by
  have k := (z.lifts L b a (ι := Unit) (c := c)).ker_eq (a := 0) (z.regular L h) K (by grind) 0
  have deg (p) := congrArg (L.inner R).deg (show (K.tw p + 0 + a) • (polar X n).deg + (b + c) = K.tw p • (polar X n).deg + g by rw [← w]; module)
  have mat := z.mat_toric K L (ι := Unit) (b := b + c) (a := a)
  refine le_antisymm (fun v m => ?_) (map_le_iff_le_comap.2 fun v m => ⟨Probe.mat_mem _ (fun i j => ?_) m, ?_⟩)
  · obtain ⟨y, m, e⟩ := k.le (x := fun q _ p => v (q, p)) ⟨fun q t _ _ p _ => (deg 1).ge (m.1 (q, p) t), funext₃ fun q _ p => (mat ..).trans (congrFun m.2 (q, p))⟩
    exact ⟨fun p => y p.1 () p.2, fun p t => (deg 2).le (m p.1 t () t p.2 t), funext fun p => (mat 1 y p.1 () p.2).symm.trans (congrFun₃ e p.1 () p.2)⟩
  · simpa only [sub_smul, add_sub_add_right_eq_sub] using! z.φ_mem (K.cx.maps 1 i.1 j.1) i.2 j.2
  have : z.d K 1 * z.d K 0 = 0 := Matrix.ext fun i j => by
    simpa [d, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply] using congr(z.φ ($(K.cx.d_d 0) i.1 j.1) i.2 j.2)
  simp [← Probe.mat_mul, this]

end Place
end GaussianVarieties.Heart

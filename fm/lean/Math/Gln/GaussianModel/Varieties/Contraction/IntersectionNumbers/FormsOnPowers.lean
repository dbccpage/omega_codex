import Gln.GaussianModel.Varieties.Contraction.IntersectionNumbers.KernelChain
import Gln.GaussianModel.Varieties.Contraction.GradedSubmodules

set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianVarieties.Contract
open Module RamanujanBound Function Finset TensorProduct

variable {A : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [Algebra A Qbar] {S T : Blocks} (X Y : Variety A) [e : Embedded X S] [e' : Embedded Y T] (u : S.ι → ℕ)

def baseChangeToQbar (m : S.Mark) : Submodule Qbar (Qbar ⊗[A] X.A) := ((m.ideal u).map e.bar).restrictScalars Qbar

def cutBy (g : X.G) (s : Set S.Mark) := (X.deg g).baseChange Qbar ⊓ ⨅ m ∈ s, baseChangeToQbar X u m

instance (g) : FiniteDimensional Qbar ((X.deg g).baseChange Qbar) := LinearMap.finiteDimensional_range _
instance (g s) : FiniteDimensional Qbar (cutBy X u g s) := Submodule.finiteDimensional_inf_left ..

def join (m : S.Mark) (n : T.Mark) : (S.prod T).Mark := Sum.rec m n

theorem ideal_join (m : S.Mark) (n : T.Mark) (v) : (join m n).ideal (Sum.elim u v) = (m.ideal u).map (MvPolynomial.rename (R := Qbar) (S.inl T)) ⊔ (n.ideal v).map (MvPolynomial.rename (R := Qbar) (S.inr T)) := by
  simp only [Blocks.Mark.ideal, Ideal.map_iSup, Ideal.map_mapₐ, MvPolynomial.rename_comp_rename]; exact iSup_sum

theorem exists_evalBar : ∃ ev : Dual Qbar (Qbar ⊗[A] X.A) → Qbar ⊗[A] (X.A ⊗[A] Y.A) →ₗ[Qbar] Qbar ⊗[A] Y.A, (∀ φ c x y, ev φ (c ⊗ₜ (x ⊗ₜ y)) = φ (1 ⊗ₜ x) • c ⊗ₜ y) ∧
    ∀ u v m n z, z ∈ baseChangeToQbar (X.prod Y) (Sum.elim u v) (join m n) ↔ ∀ φ, baseChangeToQbar X u m ≤ φ.ker → ev φ z ∈ baseChangeToQbar Y v n := by
  let l : Qbar ⊗[A] X.A →ₐ[Qbar] Qbar ⊗[A] (X.A ⊗[A] Y.A) := Algebra.TensorProduct.map (.id ..) Algebra.TensorProduct.includeLeft
  let r : Qbar ⊗[A] Y.A →ₐ[Qbar] Qbar ⊗[A] (X.A ⊗[A] Y.A) := Algebra.TensorProduct.map (.id ..) Algebra.TensorProduct.includeRight
  have q : (Algebra.TensorProduct.productMap l r).toLinearMap = (AlgebraTensorModule.distribBaseChange A Qbar X.A Y.A).symm.toLinearMap := by ext; simp [l, r]
  obtain ⟨δ, h⟩ : ∃ δ : _ ≃ₐ[Qbar] _, ∀ x y, δ (x ⊗ₜ[Qbar] y) = l x * r y :=
    ⟨.ofBijective (Algebra.TensorProduct.productMap l r) (by rw [← AlgHom.coe_toLinearMap, q]; exact LinearEquiv.bijective _), fun _ _ => rfl⟩
  refine ⟨fun φ => (TensorProduct.lid ..).toLinearMap ∘ₗ φ.rTensor _ ∘ₗ δ.symm.toLinearMap, fun φ c x y => ?_, fun u v m n => δ.surjective.forall.2 fun z => ?_⟩
  · simp [show c ⊗ₜ (x ⊗ₜ y) = δ ((1 ⊗ₜ x) ⊗ₜ (c ⊗ₜ y)) by simp [h, l, r]]
  let I := (m.ideal u).map e.bar; let J := (n.ideal v).map e'.bar
  have k : ((join m n).ideal (Sum.elim u v)).map (Embedded.bar (X := X.prod Y) inferInstance) =
      (RingHom.ker (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ Qbar I) (Ideal.Quotient.mkₐ Qbar J))).map δ.toAlgHom := by
    rw [Algebra.TensorProduct.map_ker _ _ (Ideal.Quotient.mkₐ_surjective Qbar I) (Ideal.Quotient.mkₐ_surjective Qbar J), show RingHom.ker (Ideal.Quotient.mkₐ Qbar I) = I from I.mk_ker,
      show RingHom.ker (Ideal.Quotient.mkₐ Qbar J) = J from J.mk_ker]
    simp only [ideal_join, Ideal.map_sup, Ideal.map_mapₐ, I, J]
    congr 2 <;> ext x <;> change _ = δ (_ ⊗ₜ _)
    · simpa [h, l, Embedded.bar, Blocks.inl] using! congrArg ((1 : Qbar) ⊗ₜ[A] ·) (e.prodReduce_inl e' (.X x))
    · simpa [h, r, Embedded.bar, Blocks.inr] using! congrArg ((1 : Qbar) ⊗ₜ[A] ·) (e.prodReduce_inr e' (.X x))
  have c (φ : Dual Qbar (_ ⧸ I)) z : TensorProduct.lid _ _ (φ.rTensor _ (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ Qbar I) (Ideal.Quotient.mkₐ Qbar J) z)) =
      Ideal.Quotient.mkₐ Qbar J (TensorProduct.lid _ _ ((φ ∘ₗ (Ideal.Quotient.mkₐ Qbar I).toLinearMap).rTensor _ z)) := by
    induction z with | tmul => rfl | add _ _ a b => simp only [map_add, a, b]
  simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, δ.symm_apply_apply]
  refine ((SetLike.ext_iff.1 k _).trans (Ideal.apply_mem_of_equiv_iff (f := δ.toRingEquiv))).trans ⟨fun (m : _ = _) φ l => Ideal.Quotient.eq_zero_iff_mem.1 ?_, fun H => ?_⟩
  · exact (c ((I.restrictScalars Qbar).liftQ φ l) z).symm.trans (by rw [m, map_zero, map_zero])
  · classical exact (equivFinsuppOfBasisLeft (Free.chooseBasis Qbar (_ ⧸ I))).map_eq_zero_iff.1 <| Finsupp.ext fun i => (equivFinsuppOfBasisLeft_apply ..).trans <|
      (c ..).trans (Ideal.Quotient.eq_zero_iff_mem.2 (H _ fun x m => (congrArg _ (Ideal.Quotient.eq_zero_iff_mem.2 m)).trans (map_zero (Basis.coord ..))))

variable (S) in
@[reducible] def blocks : List ℕ → Blocks | [] => S | _ :: w => S.prod (blocks w)
@[reducible] def tower : List ℕ → Variety A | [] => X | _ :: w => X.prod (tower w)

instance embedded : ∀ w, Embedded (tower X w) (blocks S w) | [] => e | _ :: w => Embedded.prod (e' := embedded w)

def fold : ∀ {w}, (blocks S w).ι → S.ι | [] => id | _ :: _ => Sum.elim id fold
def degrees (b : ℕ) : ∀ w, (blocks S w).ι → ℕ | [] => fun _ => b | d :: w => Sum.elim (fun _ => d) (degrees b w)
def stack (m : S.Mark) : ∀ w, (ℕ → S.Mark) → (blocks S w).Mark | [], _ => m | _ :: w, n => join (n 0) (stack m w (n <| · + 1))

theorem fold_spec : ∀ {w} (k : (blocks S w).ι), (blocks S w).moving k = S.moving (fold k) ∧ (blocks S w).factor k = S.factor (fold k)
  | [], _ | _ :: _, .inl _ => ⟨rfl, rfl⟩
  | _ :: _, .inr k => fold_spec k

theorem fold_cons {Y : Type} (u : S.ι → Y) (d w) : u ∘ fold (w := d :: w) = Sum.elim u (u ∘ fold) := Sum.comp_elim ..

theorem vol_fold : ∀ w, (blocks S w).vol (u <| fold ·) = S.vol (u ·) ^ (w.length + 1)
  | [] => (pow_one _).symm
  | _ :: w => (Fintype.prod_sum_type _).trans ((congrArg _ (vol_fold w)).trans (pow_succ' ..).symm)

theorem turn_stack (σ) (m : S.Mark) : ∀ w n, (stack m w n).turn (σ ∘ fold) = stack (m.turn σ) w fun i => (n i).turn σ
  | [], _ => rfl
  | _ :: w, _ => funext (Sum.rec (fun _ => rfl) (congrFun (turn_stack σ m w _)))

def height (b : ℕ) (w) : (tower X w).G := (embedded X w).degree fun k => degrees b w k * u (fold k)

theorem height_nil (b) : height X u b [] = b • e.unit u := (e.degree.toAddMonoidHom.map_nsmul b (u ·) :)
theorem height_cons (b d w) : height X u b (d :: w) = (d • e.unit u, height X u b w) := Prod.ext (height_nil X u d) rfl

variable [Jets.Base X]

instance base : ∀ w, Jets.Base (tower X w) | [] => ‹_› | _ :: w => have := base w; inferInstanceAs (Jets.Base (X.prod _))

def dual (d) (p : Index X u d) : Dual A X.A := (basis X u d).coord p ∘ₗ (X.O.proj _).codRestrict _ (X.O.proj_mem _)

theorem sum_dual (d) (x : X.A) : ∑ p, dual X u d p x • (basis X u d p).1 = X.O.proj (d • e.unit u) x := by
  simpa [-Basis.sum_repr] using! congrArg Subtype.val ((basis X u d).sum_repr ⟨_, X.O.proj_mem _ x⟩)

@[simp] theorem dual_basis (d p q) : dual X u d p (basis X u d q) = if p = q then 1 else 0 :=
  (congrArg ((basis X u d).coord p) (Subtype.ext (X.O.proj_of_mem (basis X u d q).2))).trans (by simp [Finsupp.single_apply, eq_comm])

def put : ∀ w, Word X u w → X.A →ₗ[A] (tower X w).A | [], _ => .id | d :: w, p => TensorProduct.mk A _ _ (basis X u d p.1).1 ∘ₗ put w p.2
def get : ∀ w, Word X u w → (tower X w).A →ₗ[A] X.A | [], _ => .id | d :: w, p => TensorProduct.lift ((dual X u d p.1).smulRight (get w p.2))

@[simp] theorem put_cons_eq_tmul (d w p x) : put X u (d :: w) p x = (basis X u d p.1).1 ⊗ₜ[A] put X u w p.2 x := rfl
@[simp] theorem get_cons (d w p) (x : X.A) (y : (tower X w).A) : get X u (d :: w) p (x ⊗ₜ[A] y) = dual X u d p.1 x • get X u w p.2 y := rfl

theorem get_put : ∀ w p q x, get X u w p (put X u w q x) = if p = q then x else 0
  | [], _, _, _ => rfl
  | d :: w, p, q, x => (get_cons ..).trans <| by by_cases p.1 = q.1 <;> simp [get_put w, Prod.ext_iff, *]

theorem tensorInsert_mem {b x} (m : x ∈ X.deg (b • e.unit u)) : ∀ w p, put X u w p x ∈ (tower X w).deg (height X u b w)
  | [], _ => (congrArg X.deg (height_nil X u b)).ge m
  | d :: w, p => by rw [height_cons]; exact tmul_mem (basis X u d p.1).2 (tensorInsert_mem m w p.2)

theorem get_mem {b} : ∀ w, ∀ y ∈ (tower X w).deg (height X u b w), (∀ p, get X u w p y ∈ X.deg (b • e.unit u)) ∧ ∑ p, put X u w p (get X u w p y) = y
  | [], y, m => ⟨fun _ => (congrArg X.deg (height_nil X u b)).le m, Fintype.sum_unique (ι := Unit) _⟩
  | d :: w, y, m => by
    rw [height_cons] at m
    refine tens₂_induction m (by simp) (fun x m y n => ⟨fun _ => Submodule.smul_mem _ _ ((get_mem w y n).1 _), ?_⟩)
      fun _ _ a b => ⟨fun p => map_add (get X u _ p) .. ▸ add_mem (a.1 p) (b.1 p), by simp only [map_add, sum_add_distrib, a.2, b.2]⟩
    conv_rhs => rw [← (get_mem w y n).2, ← X.O.proj_of_mem m, ← sum_dual, sum_tmul]
    change ∑ p : _ × _, (basis X u d p.1).1 ⊗ₜ[A] put X u w p.2 (dual X u d p.1 x • get X u w p.2 y) = _
    simp [Fintype.sum_prod_type, tmul_sum, smul_tmul']

variable {X u}

theorem kills_iff {m : S.Mark} {φ : Dual Qbar _} : baseChangeToQbar X u m ≤ φ.ker ↔ ∀ f ∈ m.ideal u, φ (e.bar f) = 0 :=
  ⟨fun h _ m => h (Ideal.mem_map_of_mem _ m), fun h _ m => have ⟨f, m, q⟩ := (Ideal.mem_map_iff_of_surjective _ (bar_surjective X)).1 m; q ▸ h f m⟩

theorem sum_dual_bar (d) (φ : Dual Qbar (Qbar ⊗[A] X.A)) (x : X.A) : (φ ∘ₗ (X.O.proj (d • e.unit u)).baseChange Qbar) (1 ⊗ₜ x) = ∑ p, dual X u d p x • φ (1 ⊗ₜ basis X u d p) := by
  exact (congrArg (φ <| 1 ⊗ₜ ·) (sum_dual X u d x).symm).trans (by simp [tmul_sum])

theorem get_baseChangeToQbar {m} : ∀ w n y, y ∈ baseChangeToQbar (tower X w) (u ∘ fold) (stack m w n) → ∀ c, Kills X u w n c → ∑ p, c p • (get X u w p).baseChange Qbar y ∈ baseChangeToQbar X u m
  | [], _, y, h, c, _ => sum_mem fun _ _ => Submodule.smul_mem _ _ (by simpa [get] using! h)
  | d :: w, n, y, h, c, ⟨φ, z, c', k, q⟩ => by
    obtain ⟨ev, tm, mem⟩ := exists_evalBar X (tower X w)
    rw [fold_cons] at h
    convert get_baseChangeToQbar w _ _ ((mem ..).1 h (φ ∘ₗ (X.O.proj (d • e.unit u)).baseChange Qbar) fun _ m => kills_iff.2 z (proj_mem_mark X _ _ _ m)) c' k using 1
    rw [Fintype.sum_prod_type_right]; refine sum_congr rfl fun p _ => ?_
    simp only [← LinearMap.smul_apply, ← LinearMap.sum_apply, ← LinearMap.comp_apply]
    refine LinearMap.congr_fun (AlgebraTensorModule.curry_injective (LinearMap.ext_ring (TensorProduct.ext' fun x y => ?_))) y
    refine .trans ?_ (congrArg (c' p • (get X u w p).baseChange Qbar ·) ((tm _ 1 x y).trans (congrArg (· • _) (sum_dual_bar d φ x)))).symm
    refine (LinearMap.sum_apply ..).trans (?_ : ∑ r, c (r, p) • (1 : Qbar) ⊗ₜ[A] (dual X u d r x • get X u w p y) = _)
    simp [q, sum_smul, smul_sum, mul_comm (φ _), mul_smul, smul_comm (_ : Qbar) (dual X u d _ x)]

theorem sum_put_mem_tower_stack {m} : ∀ w n (f : Word X u w → _), (∀ c, Kills X u w n c → ∑ p, c p • f p ∈ baseChangeToQbar X u m) →
    ∑ p, (put X u w p).baseChange Qbar (f p) ∈ baseChangeToQbar (tower X w) (u ∘ fold) (stack m w n)
  | [], _, f, h => by simpa [put] using! h 1 trivial
  | d :: w, n, f, h => by
    obtain ⟨ev, tm, mem⟩ := exists_evalBar X (tower X w)
    rw [fold_cons]
    refine (mem ..).2 fun φ z => ?_
    have k p x : ev φ ((put X u (d :: w) p).baseChange Qbar x) = φ (1 ⊗ₜ basis X u d p.1) • (put X u w p.2).baseChange Qbar x := by
      induction x with | tmul => exact tm .. | add _ _ a b => simp only [map_add, smul_add, a, b]
    simpa [k, Fintype.sum_prod_type_right] using sum_put_mem_tower_stack w _ (fun q => ∑ p, φ (1 ⊗ₜ basis X u d p) • f (p, q)) fun c k => by
      simpa [Fintype.sum_prod_type_right, smul_sum, smul_smul, mul_comm (c _)] using h _ ⟨φ, kills_iff.1 z, c, k, fun _ => rfl⟩

variable (pos : ∀ k, 0 < u k)
include pos

theorem baseChangeToQbar_zero : baseChangeToQbar X u .zero = ⊥ := by rw [baseChangeToQbar, Layout.bar_zero e pos]; rfl

theorem kills_single : ∀ w p, Kills X u w (fun _ => .zero) (Pi.single p 1)
  | [], _ => trivial
  | d :: w, p => ⟨(dual X u d p.1).baseChange Qbar, kills_iff.1 ((baseChangeToQbar_zero pos).trans_le bot_le), _, kills_single w p.2, fun q => by
    by_cases p.1 = q.1 <;> simp [Pi.single_apply, Prod.ext_iff, eq_comm (b := p.1), *]⟩

theorem get_first {m w y} (h : y ∈ baseChangeToQbar (tower X w) (u ∘ fold) (stack m w fun _ => .zero)) (p) : (get X u w p).baseChange Qbar y ∈ baseChangeToQbar X u m := by
  simpa [Pi.single_apply] using get_baseChangeToQbar w _ y h _ (kills_single pos w p)

omit pos in
theorem put_baseChange_mem_markBaseChange {m w x} (h : x ∈ baseChangeToQbar X u m) (p) : (put X u w p).baseChange Qbar x ∈ baseChangeToQbar (tower X w) (u ∘ fold) (stack m w fun _ => .zero) := by
  simpa [apply_ite (LinearMap.baseChange ..)] using sum_put_mem_tower_stack w _ (fun q => if q = p then x else 0) fun c _ => by simpa using Submodule.smul_mem _ _ h

end GaussianVarieties.Contract

import Gln.Results.Clauses.PadicHodgeTheory.PeriodRings.WeakAdmissibilityMinors
import Gln.Results.Clauses.PadicHodgeTheory.PeriodRings.WeakAdmissibilitySlopes

set_option autoImplicit false

noncomputable section

open TensorProduct Matrix PadicHodge PadicHodge.W Module Submodule

namespace MainClauses.ArithmeticGeometry.Ring

namespace WeakAdmissibility

open WeakA WeakAdmissibilitySlopes

variable {p : ℕ} [Fact p.Prime] {n f e : ℕ} {K : PadicCoeffField p} {ρ : Γ p → GL (Fin n) (Qp p)} (g : Fin f × Fin e → Γ p)

theorem bc {B B' : Type} [CommRing B] [Algebra ℤ_[p] B] [CommRing B'] [Algebra ℤ_[p] B'] (u : B →ₐ[ℤ_[p]] B') (x) :
    u.toLinearMap.baseChange (Qp p) x = coeffTensorMap (Qp p) u x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add a b h h' => simp only [map_add, h, h']
  | tmul a b => rfl

theorem leibniz (x y : S p) : BstMonodromy.baseChange _ (x * y) = x * BstMonodromy.baseChange _ y + y * BstMonodromy.baseChange _ x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add a b h h' => simp only [add_mul, map_add, h, h']; ring
  | tmul a b =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add a b h h' => simp only [mul_add, map_add, h, h']; ring
    | tmul c d =>
      have : BstMonodromy (b * d) = b * BstMonodromy d + d * BstMonodromy b := by simp [BstMonodromy]; ring
      simp only [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.baseChange_tmul, this, tmul_add, mul_comm c a]

def ind : (Fin n → R p) →ₗ[Qp p] (Fin f × Fin e) × Fin n → R p := .pi fun x => (coeffTensorMap _ (σD (g x.1))).toLinearMap ∘ₗ .proj x.2
def blk (s : Fin e) : (Fin n → S p) →ₗ[Qp p] (Fin f × Fin e) × Fin n → S p :=
  .pi fun x => if x.1.2 = s then (coeffTensorMap _ (σS (g x.1))).toLinearMap ∘ₗ .proj x.2 else 0

theorem ind_apply (d : Fin n → R p) (x) : ind g d x = coeffTensorMap _ (σD (g x.1)) (d x.2) := rfl
theorem ind_smul (c : R p) (d : Fin n → R p) (x) : ind g (c • d) x = coeffTensorMap _ (σD (g x.1)) c * ind g d x :=
  map_mul (coeffTensorMap (Qp p) (σD (g x.1))) c (d x.2)
theorem ind_fR (a : Qp p) (d : Fin n → R p) (x) : ind g (oneTensorHom p a • d) x = oneTensorHom p (g x.1 a) * ind g d x := by
  rw [ind_smul, fR_apply, fR_apply, ← fZ_σ]; rfl
theorem blk_apply (s) (m : Fin n → S p) (x) : blk g s m x = if x.1.2 = s then coeffTensorMap _ (σS (g x.1)) (m x.2) else 0 := by
  simp only [blk, LinearMap.pi_apply]; split_ifs <;> rfl
theorem st_apply (m : Fin n → S p) (r) : semistableToDeRham p _ n m r = coeffTensorMap _ (semistableRingToDeRhamRing p) (m r) := bc _ _
theorem st_smul (c : S p) (m : Fin n → S p) : semistableToDeRham p _ n (c • m) = coeffTensorMap _ (semistableRingToDeRhamRing p) c • semistableToDeRham p _ n m := by
  ext r : 1; simp [st_apply]
theorem j_act (b : Base p) (g : Γ p) (x) : coeffTensorMap (Qp p) (semistableRingToDeRhamRing p) (coeffTensorMap _ (σS g) x) = coeffTensorMap _ (σD g) (coeffTensorMap _ (semistableRingToDeRhamRing p) x) := by
  simpa only [b.words.inducedMapEq] using cmap_tmap_eq_tmap_cmap (b.laws.toDeRham_act g) x
theorem j_blk (b : Base p) (s) (m : Fin n → S p) (x) :
    coeffTensorMap _ (semistableRingToDeRhamRing p) (blk g s m x) = oneTensorHom p (if x.1.2 = s then 1 else 0) * ind g (semistableToDeRham p _ n m) x := by
  rw [blk_apply, ind_apply, st_apply]; split_ifs <;> simp [j_act b]
theorem single_eq (x : (Fin f × Fin e) × Fin n) :
    (fun y => oneTensorHom p (if y.1 = x.1 then 1 else 0) * ind g (Pi.single x.2 1) y) = Pi.single x 1 := by
  ext y : 1
  simp only [ind_apply, Pi.single_apply, Prod.ext_iff (x := y)]
  by_cases h : y.1 = x.1 <;> by_cases h' : y.2 = x.2 <;> simp [h, h']

theorem scale {A ι : Type} [CommRing A] {T : Subring A} {W : Submodule T (ι → A)} {c : A} (hc : c ∈ T) {v w : ι → A} (hv : v ∈ W)
    (h : ∀ x, w x = c * v x) : w ∈ W := (funext h : w = (⟨c, hc⟩ : T) • v) ▸ W.smul_mem _ hv

theorem span_mem {V ι : Type} [AddCommGroup V] [Module (Qp p) V] {T : Subring (R p)} (hT : ∀ a : Qp p, algebraMap _ _ a ∈ T)
    (W : Submodule T (ι → R p)) (c : ι → R p) (u : V →ₗ[Qp p] ι → R p) {s : Set V} (h : ∀ v ∈ s, (fun x => c x * u v x) ∈ W) {v}
    (hv : v ∈ span (Qp p) s) : (fun x => c x * u v x) ∈ W := by
  induction hv using span_induction with
  | mem v hv => exact h v hv
  | zero => convert W.zero_mem using 1; ext x; simp
  | add a b _ _ h h' => convert W.add_mem h h' using 1; ext x; simp [mul_add]
  | smul r a _ h => exact scale (hT r) h fun x => by rw [map_smul, Pi.smul_apply, Algebra.smul_def, mul_left_comm]

variable {κ : Type}

def rows (z : κ → Fin n → R p) (a : κ → ℤ) : Matrix κ ((Fin f × Fin e) × Fin n) (R p) := fun k x => (oneTensorT p ^ (-a k)).val * ind g (z k) x

theorem rows_mem {α : Qp p} (hα : Function.Injective fun j => g j α) (z : κ → Fin n → R p) (a : κ → ℤ) (j : ℤ)
    (G : Submodule (Qp p) (Fin n → R p)) (st : ∀ d ∈ G, oneTensorHom p α • d ∈ G) (hG : G ≤ span _ (z '' {k | j ≤ a k}))
    (b : Fin f × Fin e → Qp p) (d) (hd : d ∈ G) :
    (fun x => oneTensorHom p (b x.1) * ((oneTensorT p ^ (-j)).val * ind g d x)) ∈ span (DeRhamPlusComponents p) (Set.range (rows g z a)) := by
  refine select (DeRhamPlusComponents p) (oneTensorHom p) ⊤ (fun a _ => fR_mem a) _ ((fun d x => (oneTensorT p ^ (-j)).val * ind g d x) '' G) ?_ (fun x => g x.1 α)
    (fun x => b x.1) (fun _ => trivial) (fun _ => trivial) (fun x x' h => congrArg b (hα h)) ?_ _ ⟨d, hd, rfl⟩
  · rintro _ ⟨d, hd, rfl⟩
    refine span_mem alg_mem _ _ (ind g) ?_ (hG hd)
    rintro _ ⟨k, hk, rfl⟩
    obtain ⟨q, hq⟩ := Int.le.dest hk
    have : (oneTensorT p).val ∈ DeRhamPlusComponents p := mem_R0.2 fun δ => ⟨tD p, by
      rw [← zpow_one (oneTensorT p), tR_pow, nz_tmul, map_one, map_one, one_mul, zpow_one]; rfl⟩
    refine scale (pow_mem this q) (subset_span ⟨k, rfl⟩) fun x => ?_
    rw [rows, ← mul_assoc, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← _root_.zpow_add, ← hq]
    congr 3; ring
  · rintro _ ⟨d, hd, rfl⟩
    exact ⟨_, st d hd, funext fun x => by simp only [ind_fR]; ring⟩

theorem over_smul (M) {α : Qp p} (hα : α ∈ K) (d : Fin n → R p) (hd : d ∈ scalarExtensionInDeRham K M) : oneTensorHom p α • d ∈ scalarExtensionInDeRham K M := by
  induction hd using span_induction with
  | mem v hv =>
    obtain ⟨a, ha, m, hm, rfl⟩ := hv
    exact subset_span ⟨α * a, mul_mem hα ha, m, hm, by rw [smul_smul, ← fR_apply, ← fR_apply, map_mul]⟩
  | zero => simp
  | add a b _ _ h h' => rw [smul_add]; exact add_mem h h'
  | smul r a _ h => rw [smul_comm]; exact smul_mem _ _ h

theorem strict (F : Filtration K ρ) (hD : scalarExtensionInDeRham K (FontaineDst K ρ) = FontaineDdR K ρ) {α : Qp p} (hK : α ∈ K) (hα : Function.Injective fun j => g j α)
    (z : κ → Fin n → R p) (a : κ → ℤ) (hz : ∀ j, FontaineDdR K ρ ⊓ DeRhamFiltrationTensor p _ n j ≤ span _ (z '' {k | j ≤ a k})) (x) :
    Pi.single x 1 ∈ span (DeRhamPlusComponents p) (Set.range (rows g z a)) := by
  have : (Pi.single x.2 1 : Fin n → R p) ∈ DeRhamFiltrationTensor p _ n 0 := fun r _ => by
    rw [Pi.single_apply]
    split_ifs
    exacts [tmul_mem_baseChange_of_mem _ ⟨1, by simp⟩, zero_mem _]
  rw [F.strict] at this
  rw [← single_eq g]
  refine span_mem alg_mem _ _ (ind g) ?_ this
  rintro _ ⟨j, c, hc, d, hd, rfl⟩
  refine scale (norm_mem (g x.1) (tmul_mem_baseChange_of_mem 1 hc)) (rows_mem g hα z a j (FontaineDdR K ρ ⊓ DeRhamFiltrationTensor p _ n j)
    (fun d hd => ⟨hD ▸ over_smul _ hK d (hD ▸ hd.1), fun r _ => fR_mul α (hd.2 r trivial)⟩) (hz j)
    (fun i => if i = x.1 then 1 else 0) d hd) fun y => ?_
  have : (oneTensorT p ^ (-(0 - j))).val * (oneTensorT p ^ (-j)).val = 1 := by rw [← Units.val_mul, ← _root_.zpow_add]; simp
  rw [ind_smul]
  split_ifs with h
  · rw [h]; linear_combination (-oneTensorHom p 1 * coeffTensorMap (Qp p) (σD (g x.1)) (1 ⊗ₜ c) * ind g d y) * this
  · simp

variable {M : Submodule (Qp p) (Fin n → S p)} {d : ℕ} (m : Basis (Fin d) (Qp p) M)

def blocks : Matrix (Fin d × Fin e) ((Fin f × Fin e) × Fin n) (S p) := fun k => blk g k.2 (m k.1)

theorem blocks_mem (b : Base p) (h : IsRep K ρ) (hM : IsSubobject K ρ M) {α : Qp p} (hK : α ∈ unramifiedPart K)
    (hα : ∀ j j', g j α = g j' α ↔ j.1 = j'.1) (T : Subring (R p)) (hT : ∀ a : Qp p, algebraMap _ _ a ∈ T) (U : Subfield (Qp p))
    (hU : ∀ a ∈ U, oneTensorHom p a ∈ T) (hg : ∀ j, g j α ∈ U) (c : Fin f × Fin e → Qp p) (hc : ∀ j, c j ∈ U) (v) (hv : v ∈ M) :
    (fun x => oneTensorHom p (c x.1) * ind g (semistableToDeRham p _ n v) x) ∈ span T (Set.range ((blocks g m).map (coeffTensorMap _ (semistableRingToDeRhamRing p)))) := by
  obtain ⟨y, hy⟩ := (b.const.semistable K h.finite).2 α hK
  rw [← b.laws.toDeRham_cris.2] at hy
  have k : ∀ s, (fun x => oneTensorHom p (c (x.1.1, s)) * (oneTensorHom p (if x.1.2 = s then 1 else 0) * ind g (semistableToDeRham p _ n v) x)) ∈
      span T (Set.range ((blocks g m).map (coeffTensorMap _ (semistableRingToDeRhamRing p)))) := fun s => by
    refine select T (oneTensorHom p) U hU _ ((fun v x => oneTensorHom p (if x.1.2 = s then 1 else 0) * ind g (semistableToDeRham p _ n v) x) '' M) ?_
      (fun x => g x.1 α) (fun x => c (x.1.1, s)) (fun _ => hg _) (fun _ => hc _) (fun x x' h => by rw [(hα _ _).1 h]) ?_ _ ⟨v, hv, rfl⟩
    · rintro _ ⟨v, hv, rfl⟩
      refine span_mem hT _ _ (ind g ∘ₗ semistableToDeRham p _ n ∘ₗ M.subtype) ?_ (m.mem_span ⟨v, hv⟩)
      rintro _ ⟨k, rfl⟩
      exact subset_span ⟨(k, s), funext fun x => j_blk g b _ _ _⟩
    · rintro _ ⟨v, hv, rfl⟩
      refine ⟨_, hM.smul α hK.1 _ hy v hv, funext fun x => ?_⟩
      have : coeffTensorMap _ (semistableRingToDeRhamRing p) (1 ⊗ₜ crisToSt p y) = oneTensorHom p α := by rw [fR_apply, ← hy]; rfl
      simp only [st_smul, this, ind_fR]; ring
  convert sum_mem (t := Finset.univ) fun s _ => k s using 1
  ext x
  rw [Finset.sum_apply, Finset.sum_eq_single x.1.2 (fun s _ h => by simp [h.symm]) (by simp)]
  simp

theorem blocks_map (T : S p →ₗ[Qp p] S p) (hT : ∀ g x, T (coeffTensorMap _ (σS g) x) = coeffTensorMap _ (σS g) (T x))
    (hM : ∀ v ∈ M, T.compLeft (Fin n) v ∈ M) (r : Fin d × Fin e → _) : ((blocks g m).submatrix id r).map T =
      (blockDiagonal fun _ => (LinearMap.toMatrix m m ((T.compLeft _).restrict hM))ᵀ).map (algebraMap _ _) *
        (blocks g m).submatrix id r := by
  ext ⟨k, s⟩ x
  have e1 : T (blk g s (m k) (r x)) = blk g s (T.compLeft _ (m k)) (r x) := by
    rw [blk_apply, blk_apply]; split_ifs
    exacts [hT _ _, map_zero _]
  have e2 := congrArg Subtype.val (m.sum_repr ((T.compLeft _).restrict hM (m k)))
  refine e1.trans ?_
  rw [show T.compLeft (Fin n) (m k).val = _ from e2.symm]
  simp only [mul_apply, Fintype.sum_prod_type, map_apply, blockDiagonal_apply, apply_ite (algebraMap (Qp p) (S p)), map_zero, ite_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, transpose_apply, LinearMap.toMatrix_apply, ← Algebra.smul_def, coe_sum,
    coe_smul, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply]
  rfl

theorem eigen (b : Base p) (hM : IsSubobject K ρ M) (r : Fin d × Fin e → _) (y) (hy : y = ((blocks g m).submatrix id r).det) :
    coeffTensorMap _ φS y = LinearMap.det ((semistableFrobenius p _ n).restrict hM.phi) ^ e • y ∧ ∃ c : Qp p, BstMonodromy.baseChange _ y = c • y := by
  subst hy
  constructor
  · have := blocks_map g m (φS.toLinearMap.baseChange _) (fun g x => by
      simpa only [b.words.inducedMapEq, bc] using (tmap_tmap_eq_of_comm_sq (b.laws.act_phi g) x).symm) hM.phi r
    rw [AlgHom.map_det, AlgHom.mapMatrix_apply, ← funext (bc φS), this, det_mul, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
      det_blockDiagonal, Algebra.smul_def]
    simp only [det_transpose, LinearMap.det_toMatrix, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rfl
  · have := der_det (BstMonodromy.baseChange (Qp p)).toAddMonoidHom leibniz _ _ (blocks_map g m (BstMonodromy.baseChange _) (fun g x => by
      simpa only [b.words.inducedMapEq] using baseChange_NS_tmap_comm g x) hM.mono r)
    rw [← AddMonoidHom.map_trace, ← Algebra.smul_def] at this
    exact ⟨_, this⟩

theorem rows_det [Fintype κ] [DecidableEq κ] (z : κ → Fin n → R p) (a : κ → ℤ) (r : κ → _) :
    ((rows g z a).submatrix id r).det = (oneTensorT p ^ (-∑ k, a k)).val * ((rows g z 0).submatrix id r).det := by
  have : (oneTensorT p ^ (-∑ k, a k)).val = ∏ k, (oneTensorT p ^ (-a k)).val := by
    rw [← Finset.sum_neg_distrib, ← Units.coe_prod]
    congr 1
    induction (Finset.univ : Finset κ) using Finset.induction_on with
    | empty => simp
    | insert k s hk ih => rw [Finset.sum_insert hk, Finset.prod_insert hk, _root_.zpow_add, ih]
  rw [this, ← det_mul_column]
  congr 1; ext k l; simp [rows]

theorem nontrivial : Nontrivial (R p) :=
  have : Nontrivial (BdR p) := dD_injective.nontrivial
  (nz (fZ p) 1).domain_nontrivial

theorem exists_minor [Fintype κ] [DecidableEq κ] (z : κ → Fin n → R p) (hz : LinearIndependent (Qp p) z)
    (w : (Fin f × Fin e) × Fin n → Fin n → R p) (u) (hw : ∀ k, z k ∈ span (Qp p) (Set.range w))
    (h : ∀ x, Pi.single x 1 ∈ span (DeRhamPlusComponents p) (Set.range (rows g w u))) : ∃ r : κ → _, ((rows g z 0).submatrix id r).det ≠ 0 := by
  have := nontrivial (p := p)
  obtain ⟨C, hC⟩ := exists_mul (DeRhamPlusComponents p) 1 (rows g w u) fun x => by
    convert h x using 1
    ext y; simp [one_apply, Pi.single_apply, eq_comm]
  obtain ⟨P, Q, hP, hQ⟩ := right_inv z hz w hw
  have e1 : rows g w u = diagonal (fun k => (oneTensorT p ^ (-u k)).val) * rows g w 0 := by ext k x; simp [rows]
  have e2 : rows g z 0 = P.map (algebraMap (Qp p) (R p)) * rows g w 0 := by
    ext k x
    simp only [rows, hP k, mul_apply, map_apply, ← Algebra.smul_def]
    simp [Finset.sum_apply]
  rw [e1, ← Matrix.mul_assoc, eq_comm, mul_eq_one_comm] at hC
  refine minor_ne (rows g z 0) ((C.map (DeRhamPlusComponents p).subtype * diagonal fun k => (oneTensorT p ^ (-u k)).val) * Q.map (algebraMap (Qp p) (R p))) ?_
  rw [e2, Matrix.mul_assoc, ← Matrix.mul_assoc (rows g w 0), hC, Matrix.one_mul, ← Matrix.map_mul, hQ]
  exact Matrix.map_one _ (map_zero _) (map_one _)

theorem unit_span (b : Base p) (h : IsRep K ρ) (hM : IsSubobject K ρ M) {β : Qp p} (βK : β ∈ unramifiedPart K)
    (hβ : ∀ j j', g j β = g j' β ↔ j.1 = j'.1) (top : span (S p) M.carrier = ⊤) (y) :
    Pi.single y 1 ∈ span (coeffTensorMap (Qp p) (semistableRingToDeRhamRing p)).toRingHom.range (Set.range ((blocks g m).map (coeffTensorMap _ (semistableRingToDeRhamRing p)))) := by
  let U := IntermediateField.fixedField (Subgroup.closure {g : Γ p | HasDegree g 0 0})
  have : ∀ v ∈ span (S p) M.carrier, (fun x => oneTensorHom p (if x.1 = y.1 then 1 else 0) * ind g (semistableToDeRham p _ n v) x) ∈
      span (coeffTensorMap (Qp p) (semistableRingToDeRhamRing p)).toRingHom.range (Set.range ((blocks g m).map (coeffTensorMap _ (semistableRingToDeRhamRing p)))) := fun v hv => by
    induction hv using span_induction with
    | mem v hv =>
      refine blocks_mem g m b h hM βK hβ (coeffTensorMap (Qp p) (semistableRingToDeRhamRing p)).toRingHom.range (fun a => ⟨_, AlgHom.commutes _ a⟩) U.toSubfield
        (fun a ha => ?_) (fun j => ?_) (fun j => if j = y.1 then 1 else 0)
        (fun j => by split_ifs; exacts [one_mem _, zero_mem _]) v hv
      · obtain ⟨x, hx⟩ := (b.const.semistable _ (IntermediateField.adjoin.finiteDimensional
          (Algebra.IsIntegral.isIntegral a))).2 a ⟨IntermediateField.mem_adjoin_simple_self _ _, ha⟩
        exact ⟨1 ⊗ₜ crisToSt p x, by rw [fR_apply, ← hx, ← b.laws.toDeRham_cris.2]; rfl⟩
      · refine (IntermediateField.mem_fixedField_iff _ _).2 fun s hs =>
          (Subgroup.closure_le (MulAction.stabilizer _ (g j β))).2 (fun s hs => ?_) hs
        have := (IntermediateField.mem_fixedField_iff _ _).1 βK.2 _
          (Subgroup.subset_closure ((b.words.deg _ _ _).1 (deg_conj (g j) ((b.words.deg _ _ _).2 hs))))
        change s (g j β) = g j β
        simpa using congrArg (g j) this
    | zero => convert Submodule.zero_mem _ using 1; ext x; simp
    | add a b _ _ h h' => convert add_mem h h' using 1; ext x; simp [mul_add]
    | smul c v _ h =>
      refine scale (c := coeffTensorMap _ (semistableRingToDeRhamRing p) (coeffTensorMap _ (σS (g y.1)) c)) (RingHom.mem_range_self (coeffTensorMap (Qp p) (semistableRingToDeRhamRing p)).toRingHom _) h fun x => ?_
      rw [st_smul, ind_smul, j_act b]
      split_ifs with h
      · rw [h]; ring
      · simp
  have e1 : semistableToDeRham p _ n (Pi.single y.2 1) = Pi.single y.2 (1 : R p) := by
    ext i : 1
    rw [st_apply, Pi.single_apply, Pi.single_apply]
    split_ifs
    exacts [map_one _, map_zero _]
  have := this (Pi.single y.2 1) (top ▸ trivial)
  rwa [e1, single_eq] at this

theorem inverse (b : Base p) {x y : S p} {D c : Qp p} {h : ℤ} {q c2 : R p} (e3 : coeffTensorMap _ φS x = D • x) (e4 : BstMonodromy.baseChange _ x = c • x)
    (hq : q ∈ DeRhamPlusComponents p) (h2 : c2 ∈ DeRhamPlusComponents p) (k0 : 1 = q * ((oneTensorT p ^ (-h)).val * (c2 * coeffTensorMap _ (semistableRingToDeRhamRing p) x)))
    (k1 : 1 = coeffTensorMap _ (semistableRingToDeRhamRing p) y * coeffTensorMap _ (semistableRingToDeRhamRing p) x) : (p : ℝ) ^ (-h) ≤ ‖D‖ := by
  have := nontrivial (p := p)
  have pp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have xy : y * x = 1 := coeffTensorMap_injective b.inj (by rw [map_mul, map_one, k1])
  have e5 : D • coeffTensorMap _ φS y = y := by
    have := congrArg (coeffTensorMap (Qp p) φS) xy
    rw [map_mul, e3, map_one, Algebra.smul_def] at this
    rw [Algebra.smul_def]
    linear_combination y * this - algebraMap _ _ D * coeffTensorMap (Qp p) φS y * xy
  have y0 : coeffTensorMap _ (semistableRingToDeRhamRing p) y ≠ 0 := fun h0 => by simp [h0] at k1
  have D0 : D ≠ 0 := fun h0 => y0 (by rw [← e5, h0, zero_smul, map_zero])
  have e6 : BstMonodromy.baseChange _ y = (-c) • y := by
    have l1 := leibniz (p := p) 1 1
    have l2 := leibniz y x
    rw [xy, e4, Algebra.smul_def] at l2
    rw [mul_one] at l1
    rw [Algebra.smul_def, map_neg]
    linear_combination -y * l2 - y * l1 - (BstMonodromy.baseChange (Qp p) y + algebraMap _ _ c * y) * xy
  have := key b.words y y0 D⁻¹ _ ((eq_inv_smul_iff₀ D0).2 e5) e6 (-h) (by
    convert mul_mem hq h2 using 1
    have : (oneTensorT p ^ (- -h)).val * (oneTensorT p ^ (-h)).val = 1 := by
      rw [← Units.val_mul, ← _root_.zpow_add]; simp
    linear_combination (oneTensorT p ^ (- -h)).val * coeffTensorMap (Qp p) (semistableRingToDeRhamRing p) y * k0 - q * c2 * k1 +
      q * c2 * coeffTensorMap (Qp p) (semistableRingToDeRhamRing p) y * coeffTensorMap (Qp p) (semistableRingToDeRhamRing p) x * this)
  rwa [norm_inv, _root_.zpow_neg, inv_le_inv₀ (norm_pos_iff.2 D0) (zpow_pos pp _)] at this

end WeakAdmissibility

open WeakA WeakAdmissibilitySlopes WeakAdmissibility in
theorem weaklyAdmissible {p : ℕ} [Fact p.Prime] {n : ℕ} (b : Base p) (_s : St_basis p) (K : PadicCoeffField p) (ρ : Γ p → GL (Fin n) (Qp p))
    (h : IsRep K ρ) (a : Admissibility K ρ) (F : Filtration K ρ) (hs : IsSemistable K ρ) : WeaklyAdmissible K ρ := by
  intro M hM
  have := h.finite
  have := a.finite.2.1
  have := a.finite.2.2
  have : IsGalois ℚ_[p] (Qp p) := {}
  obtain ⟨f, e, g, hf, he, ⟨α, αK, hα⟩, β, βK, hβ⟩ := cosets (unramifiedPart K) K inf_le_left
  obtain ⟨dR, hD⟩ := a.semistable.2.2.1 hs
  have : FiniteDimensional (Qp p) M := finiteDimensional_of_le hM.le
  have le : scalarExtensionInDeRham K M ≤ FontaineDdR K ρ := hD ▸ span_mono fun _ ⟨x, hx, v, hv, h⟩ => ⟨x, hx, v, hM.le hv, h⟩
  have : FiniteDimensional (Qp p) (scalarExtensionInDeRham K M) := finiteDimensional_of_le le
  let m := finBasis (Qp p) M
  have f0 : 0 < f := Nat.pos_of_ne_zero fun h0 => by
    have : 0 < finrank ℚ_[p] K := finrank_pos
    rw [← he, h0] at this; omega
  have c1 : Fintype.card (Fin (finrank (Qp p) M) × Fin e) = finrank (Qp p) (scalarExtensionInDeRham K M) := by
    have := a.overK_le.2.2 M hM
    rw [← hf, ← he, ← mul_assoc] at this
    simpa using (Nat.eq_of_mul_eq_mul_right f0 this).symm
  have c2 : Fintype.card ((Fin f × Fin e) × Fin n) = finrank (Qp p) (FontaineDdR K ρ) := by
    rw [dR, ← he]; simp; ring
  obtain ⟨z, t, z1, z2, z3⟩ := adapted (scalarExtensionInDeRham K M) _ Fil_anti Fil_all (Fil_sep b.laws) c1
  obtain ⟨w, u, -, w2, -⟩ := adapted (FontaineDdR K ρ) _ Fil_anti Fil_all (Fil_sep b.laws) c2
  replace z3 : ∑ k, t k = hodgeNumber (scalarExtensionInDeRham K M) := z3
  have zs : scalarExtensionInDeRham K M ≤ span _ (Set.range z) := fun x hx =>
    let ⟨i, hi⟩ := Fil_all x; span_mono (Set.image_subset_range _ _) (z2 i ⟨hx, hi⟩)
  have ws : FontaineDdR K ρ ≤ span _ (Set.range w) := fun x hx =>
    let ⟨i, hi⟩ := Fil_all x; span_mono (Set.image_subset_range _ _) (w2 i ⟨hx, hi⟩)
  have jd : ∀ r : Fin (finrank (Qp p) M) × Fin e → _, coeffTensorMap _ (semistableRingToDeRhamRing p) ((blocks g m).submatrix id r).det =
      (((blocks g m).map (coeffTensorMap _ (semistableRingToDeRhamRing p))).submatrix id r).det := fun r => AlgHom.map_det _ _
  have A1 := minor_span (DeRhamPlusComponents p) ((blocks g m).map (coeffTensorMap _ (semistableRingToDeRhamRing p))) (rows g z 0) fun k => by
    convert rows_mem g hα z 0 0 _ (over_smul M αK) (by simpa using zs) (fun j => if j.2 = k.2 then 1 else 0)
      (semistableToDeRham p _ n (m k.1)) (subset_span ⟨1, one_mem _, _, (m k.1).2, by rw [← fR_apply, map_one, one_smul]⟩) using 1
    ext x
    simpa [blocks] using j_blk g b k.2 (m k.1) x
  have A2 := minor_span (DeRhamPlusComponents p) (rows g z 0) ((blocks g m).map (coeffTensorMap _ (semistableRingToDeRhamRing p))) fun k => by
    refine span_mem alg_mem _ _ (ind g) ?_ (z1 k).1
    rintro _ ⟨x, hx, v, hv, rfl⟩
    convert blocks_mem g m b h hM βK hβ (DeRhamPlusComponents p) alg_mem ⊤ (fun a _ => fR_mem a) (fun _ => trivial) (fun j => g j x)
      (fun _ => trivial) v hv using 2 with y
    rw [← fR_apply, ind_fR]; simp
  set D := LinearMap.det ((semistableFrobenius p _ n).restrict hM.phi)
  have B1 : ‖D ^ e‖ ≤ (p : ℝ) ^ (-hodgeNumber (scalarExtensionInDeRham K M)) := by
    obtain ⟨r, hr⟩ := exists_minor g z (linearIndependent_iff_card_eq_finrank_span.2 (c1.trans (by
      rw [le_antisymm zs (span_le.2 (by rintro _ ⟨k, rfl⟩; exact (z1 k).1))]; rfl))) w u (fun k => ws (le (z1 k).1))
      (strict g F hD αK hα w u w2)
    obtain ⟨e3, c, e4⟩ := eigen g m b hM r _ rfl
    obtain ⟨c1, h1, k1⟩ := A1 r
    obtain ⟨c2, -, k2⟩ := A2 r
    refine key b.words _ (fun h0 => hr (by rw [k2, ← jd, h0, mul_zero])) _ _ e3 e4 _ ?_
    rw [jd, k1, mul_left_comm, ← z3, ← rows_det, det_apply']
    exact mul_mem h1 (sum_mem fun _ _ => mul_mem (intCast_mem _ _) (prod_mem fun k _ => norm_mem _ ((z1 _).2 _ trivial)))
  dsimp only
  rw [← he, ← hf, pow_mul, ← norm_pow, _root_.zpow_mul, zpow_natCast]
  refine ⟨pow_le_pow_left₀ (norm_nonneg _) B1 _, fun hM' => congrArg (· ^ f) (B1.antisymm ?_)⟩
  have eq : scalarExtensionInDeRham K M = FontaineDdR K ρ := by rw [hM', hD]
  let r := Fintype.equivOfCardEq (c1.trans ((congrArg (fun X : Submodule _ _ => finrank (Qp p) X) eq).trans c2.symm))
  have one : ((Matrix.of fun k => (Pi.single (r k) 1 : _ → R p)).submatrix id r).det = 1 := by
    refine (congrArg det ?_).trans det_one
    ext k l; simp [one_apply, Pi.single_apply, eq_comm]
  obtain ⟨q, hq, k0⟩ := minor_span (DeRhamPlusComponents p) (.of fun k => Pi.single (r k) 1) (rows g z t)
    (fun k => strict g F hD αK hα z t (eq ▸ z2) _) r
  obtain ⟨_, ⟨y, rfl⟩, k1⟩ := minor_span (coeffTensorMap (Qp p) (semistableRingToDeRhamRing p)).toRingHom.range (.of fun k => Pi.single (r k) 1)
    ((blocks g m).map (coeffTensorMap _ (semistableRingToDeRhamRing p))) (fun k => unit_span g m b h hM βK hβ (hM' ▸ a.semistable.1.1 hs) _) r
  obtain ⟨c2, h2, k2⟩ := A2 r
  obtain ⟨e3, c, e4⟩ := eigen g m b hM r _ rfl
  rw [one, ← jd] at k1
  rw [one, rows_det, k2, ← jd, z3] at k0
  exact inverse b e3 e4 hq h2 k0 k1

end MainClauses.ArithmeticGeometry.Ring

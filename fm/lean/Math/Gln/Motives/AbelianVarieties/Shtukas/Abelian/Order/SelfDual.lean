import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Order.Hull

noncomputable section
namespace ShtukaTheory.Abelian.Order
open Matrix Filter Submodule

variable {ℓ : ℕ} [Fact ℓ.Prime] {O : Type} [Ring O] [Algebra ℤ_[ℓ] O] {T : Traced ℓ O} {I : Index} {h : ℕ} {c₀ : ℝ}
  {H : Frames h c₀} {w : I → Weil h c₀} {F : I → O} {Λ : Set (I → Matrix (HomologyBasisIndex (8 * h)) (HomologyBasisIndex (8 * h)) O)}

namespace Hull

theorem V_mul (H : Frames h c₀) (w : Weil h c₀) : H.V w * (H.D w).F = w.p := by
  have ne : (H.D w).F.det ≠ 0 := fun e => by
    have := congrArg det (H.mul_V w)
    rw [det_mul, e, ← diagonal_natCast, det_diagonal, zero_mul] at this
    exact Finset.prod_ne_zero_iff.2 (fun _ _ => by exact_mod_cast w.prime.ne_zero) this.symm
  refine (isRegular_of_isLeftRegular_det (IsRegular.of_ne_zero ne).left).left ?_
  simp only [← mul_assoc, H.mul_V, Nat.cast_comm]

omit [Algebra ℤ_[ℓ] O] in
theorem linear_V {w : Weil h c₀} {F F' : O} (r : IsRoot w F F') {x} (hx : Linear (H.D w).F F x) : Linear (H.V w) F' x := by
  have a := congrArg (Int.castRingHom O).mapMatrix (H.mul_V w)
  have b := congrArg (Int.castRingHom O).mapMatrix (V_mul H w)
  have c := congrArg (scalar (HomologyBasisIndex (8 * h))) r.mul
  have d := congrArg (scalar (HomologyBasisIndex (8 * h))) r.mul'
  have u := r.unit.map (scalar (HomologyBasisIndex (8 * h)))
  rw [map_natCast] at a b c d u
  rw [map_mul] at a b c d
  change intMat O _ * intMat O _ = _ at a b
  constructor
  · refine u.mul_right_cancel ?_
    conv_lhs => rw [← c, ← mul_assoc, mul_assoc _ x, ← hx.1, ← mul_assoc, b, mul_assoc, Nat.cast_comm]
  · refine u.mul_right_cancel ?_
    conv_lhs => rw [← a, ← mul_assoc, mul_assoc _ x, ← hx.2, ← mul_assoc, d, mul_assoc, Nat.cast_comm]

variable (X : Hull T I)

theorem ext_π {M : Type} [AddCommGroup M] [Module X.K M] {f g : X.E →ₗ[X.K] M} (e : ∀ x, f (X.π x) = g (X.π x)) (d) :
    f d = g d := by
  have : d = ∑ k, X.A.tr (d * ((X.D.N : X.K)⁻¹ • X.π fun _ => X.D.b k)) • X.π fun _ => X.D.a k := X.A.ext fun z => by
    rw [← X.fixed z d]
    simp only [Finset.mul_sum, map_sum, mul_smul_comm _ z, map_smul, smul_eq_mul, mul_comm]
  rw [this]; simp only [map_sum, map_smul, e]

variable (Λ) in
def ord : Submodule X.Zn X.E := span _ {d | ∃ x ∈ Λ, ∃ a b, mat X.π x a b = d}

variable {X}

theorem entry_mem {x} (hx : x ∈ Λ) (a b) : mat X.π x a b ∈ X.ord Λ := subset_span ⟨x, hx, a, b, rfl⟩

theorem smul_mem_ord {c : X.K} {d} (hc : c ∈ X.Zn) (hd : d ∈ X.ord Λ) : c • d ∈ X.ord Λ := (X.ord Λ).smul_mem ⟨c, hc⟩ hd

theorem ord_induction (f : X.E →ₗ[X.K] X.K) (e : ∀ x ∈ Λ, ∀ a b, f (mat X.π x a b) ∈ X.Zn) {d} (hd : d ∈ X.ord Λ) :
    f d ∈ X.Zn := by
  induction hd using span_induction with
  | mem _ h => obtain ⟨x, hx, a, b, rfl⟩ := h; exact e x hx a b
  | zero => simp
  | add _ _ _ _ a b => simpa using add_mem a b
  | smul c _ _ a => simpa [Subring.smul_def] using mul_mem c.2 a

theorem left_mem {S : Subring X.K} {N : Submodule S X.E} {ι : Type} [Fintype ι] {f : Matrix ι ι X.K} {Y : Matrix ι ι X.E}
    (hf : ∀ a b, f a b ∈ S) (hY : ∀ a b, Y a b ∈ N) (a b) : (f.map (algebraMap _ X.E) * Y) a b ∈ N :=
  sum_mem fun k _ => by simpa [Subring.smul_def, Algebra.smul_def (f a k)] using N.smul_mem ⟨_, hf a k⟩ (hY k b)

theorem right_mem {S : Subring X.K} {N : Submodule S X.E} {ι : Type} [Fintype ι] {f : Matrix ι ι X.K} {Y : Matrix ι ι X.E}
    (hf : ∀ a b, f a b ∈ S) (hY : ∀ a b, Y a b ∈ N) (a b) : (Y * f.map (algebraMap _ X.E)) a b ∈ N :=
  sum_mem fun k _ => by
    simpa [Subring.smul_def, Algebra.smul_def (f k b), Algebra.commutes] using N.smul_mem ⟨_, hf k b⟩ (hY a k)

theorem mat_mem_Zm {ι κ : Type} {f : I → Matrix ι κ ℤ} (hf : HasModerateEntries f) (a b) : mat X.ζ f a b ∈ X.ModerateIntegerSubring := ⟨_, hf a b, rfl⟩

theorem mat_mem_Zn {ι κ : Type} {f : I → Matrix ι κ ℤ} (hf : HasModerateEntries f) (a b) : mat X.ζ f a b ∈ X.Zn := X.ζ_mem (hf a b)

variable (V : Vectors T H w F Λ)
include V

theorem ord_two {d d'} (hd : d ∈ X.ord Λ) (hd' : d' ∈ X.ord Λ) : X.A.tr (d * d') ∈ X.Zn :=
  ord_induction (X.A.tr ∘ₗ .mulRight _ d') (fun x hx a b =>
    ord_induction (X.A.tr ∘ₗ .mulLeft _ (mat X.π x a b)) (fun y hy c e => by
      simpa only [θ_tr, hom_mul] using! X.mem_of_equals (V.two a b c e hx hy)) hd') hd

theorem ord_three {d d' d''} (hd : d ∈ X.ord Λ) (hd' : d' ∈ X.ord Λ) (hd'' : d'' ∈ X.ord Λ) :
    X.A.tr (d * d' * d'') ∈ X.Zn :=
  ord_induction (X.A.tr ∘ₗ .mulRight _ d'' ∘ₗ .mulRight _ d') (fun x hx a b =>
    ord_induction (X.A.tr ∘ₗ .mulRight _ d'' ∘ₗ .mulLeft _ (mat X.π x a b)) (fun y hy c e =>
      ord_induction (X.A.tr ∘ₗ .mulLeft _ (mat X.π x a b * mat X.π y c e)) (fun z hz k l => by
        simpa only [θ_tr, hom_mul] using! X.mem_of_equals (V.three a b c e k l hx hy hz)) hd'') hd') hd

theorem involution_mem_order {d} (hd : d ∈ X.ord Λ) : X.A.dag d ∈ X.ord Λ := by
  refine (span_le (p := (X.ord Λ).comap (X.A.dag.restrictScalars X.Zn))).2 ?_ hd
  rintro _ ⟨x, hx, a, b, rfl⟩
  obtain ⟨-, -, m₁, m₂, -⟩ := H.moderate V.moderate
  have := right_mem (mat_mem_Zn m₂) (left_mem (mat_mem_Zn m₁) (entry_mem (X := X) (V.dagger hx))) b a
  have e (i) : intMat O (H.D (w i)).ψ * intMat O (H.D (w i)).ψ⁻¹ = 1 := by
    simpa only [map_mul, map_one] using! congrArg (Int.castRingHom O).mapMatrix
      (mul_nonsing_inv (H.D (w i)).ψ (by simp [(H.D (w i)).principal]))
  simp only [← mat_π_int, ← mat_mul, Traced.dagger, ← mul_assoc, e, one_mul] at this
  simp only [mul_assoc, e, mul_one] at this
  simpa [mat_apply, proj_involution] using this

variable (X) in
theorem casimir : ∃ (n : ℕ) (x y : Fin n → I → Matrix (HomologyBasisIndex (8 * h)) (HomologyBasisIndex (8 * h)) O) (m : I → ℤ), Den m ∧
    (∀ k, x k ∈ Λ ∧ y k ∈ Λ) ∧ ∀ z, X.ζ m • (mat X.π fun i => H.av T (w i) (F i) (z i)) =
      ∑ k, X.A.tr (mat X.π (x k) * mat X.π z).trace • mat X.π (y k) := by
  obtain ⟨n, x, y, m, hm, mem, e⟩ := V.casimir
  refine ⟨n, x, y, m, hm, mem, fun z => ?_⟩
  simpa only [mat_π_zsmul, mat_sum, mat_π_smul, θ_form] using X.mat_π_eq.2 (e z)

omit V in
theorem mat_linear {Ψ : I → Matrix (HomologyBasisIndex (8 * h)) (HomologyBasisIndex (8 * h)) ℤ} {F : I → O} {x : I → _}
    (hx : ∀ᶠ i in I.𝒰, Linear (Ψ i) (F i) (x i)) :
    (mat X.ζ Ψ).map (algebraMap _ X.E) * mat X.π x = mat X.π x * scalar _ (X.π F) ∧
      scalar _ (X.π F) * mat X.π x = mat X.π x * (mat X.ζ Ψ).map (algebraMap _ X.E) := by
  simp only [← mat_π_int, ← mat_scalar, ← mat_mul, mat_π_eq]
  exact ⟨fun n _ => hx.mono fun i e => by simp only [e.1, sub_self, zero_mem],
    fun n _ => hx.mono fun i e => by simp only [e.2, sub_self, zero_mem]⟩

variable (X F Λ) in
structure Lat where
  n : ℕ
  e : Module.Basis (Fin n) X.K X.E
  lift (k) : ∃ x, X.π x = e k
  mem_iff {d} : d ∈ X.ord Λ ↔ ∀ k, e.repr d k ∈ X.Zn
  dual {d} : (∀ d' ∈ X.ord Λ, X.A.tr (d' * d) ∈ X.Zn) → d ∈ X.ord Λ
  stable {f} : f = X.π F ∨ f = X.A.dag (X.π F) → ∀ k l, e.repr (f * e l) k ∈ X.ModerateIntegerSubring ∧ e.repr (e l * f) k ∈ X.ModerateIntegerSubring

variable (X) in
theorem nonempty_lat : Nonempty (Lat F Λ X) := by
  obtain ⟨r, x, y, m, hm, mem, cas⟩ := X.casimir V
  obtain ⟨mF, mV, -, -, mu⟩ := H.moderate V.moderate
  let N : Submodule X.ModerateIntegerSubring X.E := span _ (Set.range fun k : _ × _ × _ => mat X.π (y k.1) k.2.1 k.2.2)
  have gen (k a b) : mat X.π (y k) a b ∈ N := subset_span ⟨(k, a, b), rfl⟩
  have sub {d} (hd : d ∈ N) : d ∈ X.ord Λ ∧ ∃ x, X.π x = d := by
    induction hd using span_induction with
    | mem _ h => obtain ⟨k, rfl⟩ := h; exact ⟨entry_mem (mem _).2 _ _, _, rfl⟩
    | zero => exact ⟨zero_mem _, 0, map_zero _⟩
    | add _ _ _ _ a b => obtain ⟨⟨a, u, rfl⟩, b, v, rfl⟩ := a, b; exact ⟨add_mem a b, _, map_add ..⟩
    | smul c _ _ a =>
      obtain ⟨⟨a, u, rfl⟩, _, c, hc, rfl⟩ := a, c
      exact ⟨smul_mem_ord (X.ζ_mem hc) a, _, X.π_zsmul c u⟩
  obtain ⟨ξ, η, hξ, hη, exp⟩ : ∃ ξ η : Fin r → X.E, (∀ k, ξ k ∈ X.ord Λ) ∧ (∀ k, η k ∈ N) ∧
      ∀ d, ∑ k, X.A.tr (ξ k * d) • η k = d := by
    let ξ k := (X.ζ m)⁻¹ • (mat X.π (x k) * (mat X.ζ fun i => H.u (w i) 3).map (algebraMap _ X.E)).trace
    let η k := ((mat X.ζ fun i => H.u (w i) 2).map (algebraMap _ X.E) * mat X.π (y k)).trace
    refine ⟨ξ, η, fun k => smul_mem_ord (X.inv_mem hm) (sum_mem fun a _ => right_mem (mat_mem_Zn (mu 3)) (entry_mem (mem k).1) a a),
      fun k => sum_mem fun a _ => left_mem (mat_mem_Zm (mu 2)) (gen k) a a, fun d => ?_⟩
    refine Eq.trans (by simp) (X.ext_π (f := ∑ k, (X.A.tr ∘ₗ .mulLeft _ (ξ k)).smulRight (η k)) (g := .id) (fun d => ?_) d)
    have a := congrArg X.π (funext fun i => H.averageEntry (ℓ := ℓ) (d i) (V.root i))
    have b := cas fun i => intMat O (H.u (w i) 3) * scalar _ (d i)
    rw [← eq_inv_smul_iff₀ (X.ζ_ne_zero hm), mat_mul, mat_π_int, mat_scalar] at b
    rw [hom_trace, mat_mul, mat_π_int] at a
    erw [b] at a
    have t (Y : Matrix (HomologyBasisIndex (8 * h)) (HomologyBasisIndex (8 * h)) X.E) : (Y * scalar _ (X.π d)).trace = Y.trace * X.π d := by
      simp only [Matrix.trace, diag, scalar_apply, mul_diagonal, Finset.sum_mul]
    refine Eq.trans ?_ a
    simp only [← mul_assoc, t, Finset.smul_sum, Finset.mul_sum, mul_smul_comm, trace_sum, trace_smul]
    simp [ξ, η, mul_smul]
  obtain ⟨n, e, li, sp⟩ := exists_free (fun (c : X.ModerateIntegerSubring) (d : X.E) e => by simpa [Subring.smul_def] using e) X.bezout
    (N := N) (fg_span (Set.finite_range _))
  have eN (k) : e k ∈ N := sp ▸ subset_span ⟨k, rfl⟩
  have top : ⊤ ≤ span X.K (Set.range e) := fun d _ =>
    exp d ▸ sum_mem fun k _ => smul_mem _ _ (span_le_restrictScalars X.ModerateIntegerSubring X.K _ (sp ▸ hη k))
  have li' : LinearIndependent X.K e := by
    obtain ⟨m', hm', int⟩ := StarField.exists_den fun k : Fin n × Fin n => ord_two V (sub (eN k.1)).1 (sub (eN k.2)).1
    let G : Matrix (Fin n) (Fin n) X.ModerateIntegerSubring := .of fun k l => ⟨_, int (k, l)⟩
    have key (v : Fin n → X.K) (k) : (G.map X.ModerateIntegerSubring.subtype *ᵥ v) k = X.ζ m' * X.A.tr (e k * ∑ l, v l • e l) := by
      simp [G, mulVec, dotProduct, Finset.mul_sum, mul_comm (v _), mul_assoc]
    have ne : G.det ≠ 0 := fun z => by
      obtain ⟨v, v0, hv⟩ := exists_mulVec_eq_zero_iff.2 z
      refine v0 (funext <| Fintype.linearIndependent_iff.1 li v <| X.A.ext fun z => ?_)
      rw [mul_zero, map_zero]
      refine LinearMap.congr_fun (LinearMap.ext_on_range (top_unique top)
        (f := X.A.tr ∘ₗ .mulRight _ (∑ k, v k • e k)) (g := 0) fun k => ?_) z
      have := key (X.ModerateIntegerSubring.subtype ∘ v) k
      rw [← RingHom.map_mulVec, hv] at this
      exact (mul_eq_zero.1 this.symm).resolve_left (X.ζ_ne_zero hm')
    refine Fintype.linearIndependent_iff.2 fun v z => congrFun (eq_zero_of_mulVec_eq_zero (M := G.map X.ModerateIntegerSubring.subtype) ?_ ?_)
    · rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]; simpa using ne
    · ext k; rw [key, z]; simp
  obtain ⟨b, rfl⟩ : ∃ b : Module.Basis (Fin n) X.K X.E, b = e := ⟨.mk li' top, Module.Basis.coe_mk ..⟩
  have coord {d} (hd : d ∈ N) (k) : b.repr d k ∈ X.ModerateIntegerSubring := by
    obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun _).1 (sp ▸ hd)
    simp only [Subring.smul_def, b.repr_sum_self, SetLike.coe_mem]
  have one {d} (hd : ∀ k, b.repr d k ∈ X.Zn) : d ∈ X.ord Λ :=
    b.sum_repr d ▸ sum_mem fun k _ => smul_mem_ord (hd k) (sub (eN k)).1
  have two {d} (hd : ∀ d' ∈ X.ord Λ, X.A.tr (d' * d) ∈ X.Zn) (k) : b.repr d k ∈ X.Zn := by
    rw [← exp d]
    simpa using sum_mem fun l _ => mul_mem (hd _ (hξ l)) (X.moderateIntegers_le_hyperintegers (coord (hη l) k))
  have stable {Ψ : I → _} {F : I → O} (mΨ : HasModerateEntries Ψ) (lin : ∀ k, ∀ᶠ i in I.𝒰, Linear (Ψ i) (F i) (y k i)) {d} (hd : d ∈ N) :
      X.π F * d ∈ N ∧ d * X.π F ∈ N := by
    refine (span_le (p := N.comap (.mulLeft _ (X.π F)) ⊓ N.comap (.mulRight _ (X.π F)))).2 ?_ hd
    rintro _ ⟨⟨k, a, c⟩, rfl⟩
    have l := left_mem (mat_mem_Zm mΨ) (gen k) a c
    have r := right_mem (mat_mem_Zm mΨ) (gen k) a c
    rw [(mat_linear (lin k)).1] at l
    rw [← (mat_linear (lin k)).2] at r
    exact ⟨by simpa using r, by simpa using l⟩
  refine ⟨⟨n, b, fun k => (sub (eN k)).2, ⟨fun hd => two fun _ hd' => ord_two V hd' hd, one⟩, fun hd => one (two hd), ?_⟩⟩
  rintro _ (rfl | rfl) k l
  · exact (stable mF (fun k => V.linear (mem k).2) (eN l)).imp (coord · k) (coord · k)
  · rw [← proj_involution]
    exact (stable mV (fun k => (V.linear (mem k).2).mono fun i => linear_V (V.root i)) (eN l)).imp (coord · k) (coord · k)

namespace Lat
variable (B : Lat F Λ X)

omit V in
theorem mem (k) : B.e k ∈ X.ord Λ := B.mem_iff.2 fun l => by
  rw [B.e.repr_self, Finsupp.single_apply]; split_ifs <;> simp

omit V in
theorem dual_mem (k) : X.A.dual B.e k ∈ X.ord Λ := B.dual fun d hd => by rw [X.A.comm, X.A.tr_dual]; exact B.mem_iff.1 hd k

include B

theorem mul_mem {d d'} (hd : d ∈ X.ord Λ) (hd' : d' ∈ X.ord Λ) : d * d' ∈ X.ord Λ :=
  B.dual fun _ h => mul_assoc _ d d' ▸ ord_three V h hd hd'

omit V in
theorem exists_tensor {ι : Type} [Finite ι] (χ : X.E →ₗ[X.K] Matrix ι ι X.K) (int : ∀ d ∈ X.ord Λ, ∀ a b, χ d a b ∈ X.Zn) :
    ∃ y m, Den m ∧ ∀ z, X.A.app (mat X.π y) z = X.ζ m • χ z := by
  obtain ⟨Y, hY⟩ := X.A.exists_app χ
  obtain ⟨m, hm, f, -, e⟩ := StarField.exists_mats (X := X.toStarField) (A := fun k => Y.map (B.e.repr · k)) fun k a b =>
    B.mem_iff.1 (B.dual fun d hd => by have := int d hd a b; rwa [← hY] at this) k
  choose x hx using B.lift
  refine ⟨fun i => .of fun a b => ∑ k, f k i a b • x k i, m, hm, fun z => ?_⟩
  rw [← hY, ← X.A.app_smul]
  congr 1
  ext a b
  have (k : Fin B.n) : (X.ζ fun i => f k i a b) = X.ζ m * B.e.repr (Y a b) k := congrFun₂ (e k) a b
  simp only [mat_apply, of_apply, hom_sum, π_zsmul, hx, this, mul_smul, ← Finset.smul_sum, B.e.sum_repr, Matrix.smul_apply]

theorem exists_vector (χ : X.E →ₗ[X.K] Matrix (HomologyBasisIndex (8 * h)) (HomologyBasisIndex (8 * h)) X.K) (int : ∀ d ∈ X.ord Λ, ∀ a b, χ d a b ∈ X.Zn)
    (left : ∀ z, χ (X.π F * z) = (mat X.ζ fun i => (H.D (w i)).F) * χ z)
    (right : ∀ z, χ (z * X.π F) = χ z * mat X.ζ fun i => (H.D (w i)).F) :
    ∃ x ∈ Λ, ∃ m, Den m ∧ ∀ z, X.A.app (mat X.π x) z = X.ζ m • χ z := by
  obtain ⟨v, m', hm', hv⟩ := B.exists_tensor χ int
  obtain ⟨r, x, y, m, hm, mem, cas⟩ := X.casimir V
  obtain ⟨-, -, -, -, mu⟩ := H.moderate V.moderate
  have l := (X.mat_π_eq (x := fun i => intMat O (H.D (w i)).F * v i) (y := fun i => v i * scalar _ (F i))).1 <|
    X.A.app_injective <| funext fun z => by
      simp only [mat_mul, mat_π_int, mat_scalar, X.A.app_left, X.A.app_scalar_right, hv, left, mul_smul_comm]
  have r := (X.mat_π_eq (x := fun i => scalar _ (F i) * v i) (y := fun i => v i * intMat O (H.D (w i)).F)).1 <|
    X.A.app_injective <| funext fun z => by
      simp only [mat_mul, mat_π_int, mat_scalar, X.A.app_right, X.A.app_scalar_left, hv, right, smul_mul_assoc]
  have sec : (mat X.π fun i => H.av T (w i) (F i) (intMat O (H.u (w i) 0) * v i * intMat O (H.u (w i) 1))) = mat X.π v := by
    refine X.mat_π_eq.2 fun n hn => ?_
    filter_upwards [l n hn, r n hn] with i
    have e (Y : Matrix (HomologyBasisIndex (8 * h)) (HomologyBasisIndex (8 * h)) O) : Y ∈ mults ℤ_[ℓ] _ (n i) ↔ ∃ y, Y = ℓ ^ n i • y :=
      exists_congr fun y => by rw [eq_comm, ← Nat.cast_smul_eq_nsmul ℤ_[ℓ] (ℓ ^ _), Nat.cast_pow]; rfl
    rw [e, e, e]
    exact H.averageSection _ (V.root i)
  have ent (a b) : mat X.π v a b ∈ X.ord Λ := B.dual fun d hd => by
    have : X.A.tr _ = _ := congrFun₂ (hv d) a b
    rw [this]; exact X.Zn.mul_mem (X.ζ_mem hm'.1.moderate) (int d hd a b)
  have e := cas fun i => intMat O (H.u (w i) 0) * v i * intMat O (H.u (w i) 1)
  rw [sec, mat_mul, mat_mul, mat_π_int, mat_π_int] at e
  have ent' := right_mem (mat_mem_Zn (mu 1)) (left_mem (mat_mem_Zn (mu 0)) ent)
  generalize _ * mat X.π v * _ = Y at e ent'
  obtain ⟨m'', hm'', co⟩ := StarField.exists_den (X := X.toStarField) (t := fun k => X.A.tr (mat X.π (x k) * Y).trace) fun k => by
    simp only [Matrix.trace, diag, Matrix.mul_apply, map_sum]
    exact sum_mem fun a _ => sum_mem fun b _ => ord_two V (entry_mem (mem k).1 a b) (ent' b a)
  choose u mod hu using co
  refine ⟨∑ k, fun i => u k i • y k i,
    Finset.sum_induction _ (· ∈ Λ) (fun _ _ => V.add) V.zero fun k _ => V.smul (mod k) (mem k).2, _, (hm''.mul hm).mul hm', fun z => ?_⟩
  rw [Finset.sum_fn, mat_sum]
  simp only [mat_π_zsmul, hu, mul_smul, ← Finset.smul_sum, ← e, X.A.app_smul, hv, map_mul]

end Lat
end Hull
end ShtukaTheory.Abelian.Order

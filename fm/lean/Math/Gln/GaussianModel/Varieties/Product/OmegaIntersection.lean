import Gln.GaussianModel.Varieties.Product.Projection
import Gln.GaussianModel.Varieties.Product.BundleProductClass
import Gln.GaussianModel.Varieties.Product.OmegaSheaf
import Gln.GaussianModel.Varieties.CycleClasses.SmoothedSolutions

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
namespace GaussianVarieties.Product
open Filter GaussianCohomology GaussianFoundations.Laurent RamanujanBound RamanujanBound.Variety GaussianVarieties.Class Function CategoryTheory TensorProduct
open Omega (rows Sub contract expand)
open Fintype (card)

variable {F R α : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] [Fintype α] {S T : Blocks}

namespace Projection
variable (p : Projection S T)

local notation "𝔸" => Variety.A (Variety.prod (S.var Qbar) (S.var Qbar))
local notation "𝔹" => Variety.A (Variety.prod (S.var Qbar) (T.var Qbar))

def ring₂ : 𝔸 →+* 𝔹 := ((Algebra.TensorProduct.map (.id Qbar S.Ring) p.ring).comp (Algebra.TensorProduct.comm Qbar ..).toAlgHom).toRingHom

def slice₂ (c : p.Slice) : S.Ring ⊗[Qbar] T.Ring →ₗ[Qbar] S.Ring ⊗[Qbar] S.Ring := (TensorProduct.comm ..).toLinearMap ∘ₗ (p.slice c).lTensor _

@[simp] theorem slice₂_tmul (c x y) : p.slice₂ c (x ⊗ₜ y) = p.slice c y ⊗ₜ x := rfl

theorem slice₂_mulMat {ι κ : Type} [Fintype ι] (c) (f : Matrix ι κ 𝔸) (y : ι → 𝔹) : p.slice₂ c ∘ mulMat 𝔹 (f.map p.ring₂) y = mulMat 𝔸 f (p.slice₂ c ∘ y) := funext fun k => by
  have (r : S.Ring ⊗[Qbar] S.Ring) (z) : p.slice₂ c (Algebra.TensorProduct.map (.id Qbar S.Ring) p.ring (Algebra.TensorProduct.comm Qbar _ _ r) * z) = r * p.slice₂ c z :=
    r.inductionOn (fun _ _ => z.inductionOn (by simp [p.slice_mul]) (by simp +contextual [mul_add])) (by simp +contextual [add_mul])
  exact (congrArg _ (mulMat_apply ..)).trans ((map_sum ..).trans ((Finset.sum_congr rfl fun _ _ => this ..).trans (mulMat_apply (M := 𝔸) f ..).symm))

theorem eq_zero₂ {z} (h : ∀ c, p.slice₂ c z = 0) : z = 0 := left_ext fun μ => (p.eq_zero fun c => by
  rw [show p.slice c (left μ z) = left μ ((p.slice c).lTensor _ z) from z.inductionOn (by simp) (by simp +contextual), (TensorProduct.comm ..).map_eq_zero_iff (x := (p.slice c).lTensor _ z) |>.1 (h c), map_zero]).trans (map_zero _).symm

theorem exists_axis (n j) : letI x := (Embedded.prod (e := S.embedded Qbar) (e' := S.embedded Qbar)).axes (Sum.elim (S.units n) (S.units n))
    letI y := (Embedded.prod (e := S.embedded Qbar) (e' := T.embedded Qbar)).axes ((S.prod T).units n)
    ∃ k z, y.val j = p.ring₂ (x.val k) * z ∧ ∀ m : ℕ, ∀ f ∈ x.scale.deg m, p.ring₂ f * z ^ m ∈ y.scale.deg m := by
  obtain ⟨s, a⟩ := (exists_axes S T).1
  obtain ⟨k, z, c, d⟩ := p.axis n (s j).2
  obtain ⟨l, b⟩ := (exists_axes S S).2 k (s j).1
  replace a := (iso S T).injective ((iso_reduce _).trans ((a j n).trans (map_mul ..).symm))
  replace b := (iso S S).injective ((iso_reduce _).trans ((b n).trans (map_mul ..).symm))
  rw [show (S.prod S).units n = Sum.elim (S.units n) (S.units n) from funext (Sum.rec (fun _ => rfl) fun _ => rfl)] at b
  simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, c] at a b
  have this (x y) (m : ℕ) : p.ring₂ (x ⊗ₜ y) * (show 𝔹 from (1 : S.Ring) ⊗ₜ z) ^ m = y ⊗ₜ[Qbar] (p.ring x * z ^ m) :=
    (by simp : ∀ x y : S.Ring, y ⊗ₜ[Qbar] p.ring x * (1 ⊗ₜ z) ^ m = y ⊗ₜ[Qbar] (p.ring x * z ^ m)) x y
  refine ⟨l, (1 : S.Ring) ⊗ₜ z, a.trans (.trans (by simpa using (this _ _ 1).symm) (congrArg (p.ring₂ · * _) b.symm)), fun m f h => ?_⟩
  refine Omega.prod_induction (p := fun f => p.ring₂ f * _ ∈ _) h ?_ (fun x y u v => this x y m ▸ Submodule.apply_mem_map₂ (TensorProduct.mk ..) v (d m x u)) fun x y u v => ?_
  · erw [map_zero, zero_mul]; exact zero_mem _
  · erw [map_add, add_mul]; exact add_mem u v

variable {γ : Germs F R} {a l : ℕ} {δ : ℕ → ℝ}

set_option maxHeartbeats 600000 in
theorem exists_complexes (B : Block S γ id a l fun _ => δ) : ∃ K : Complexes (S.var Qbar) (T.var Qbar) γ (fun i => S.volAt (γ.n i) ^ l) fun i => .of (Middle S (γ.n i) a l),
    (K.c = 2 * (B.c + B.a.natAbs + B.b.natAbs) ∧ K.a = -(B.c + B.a.natAbs + B.b.natAbs : ℕ)) ∧ ∀ i, (∀ y c, Chained S (γ.n i) a δ l (p.slice₂ c ∘ mulMat 𝔹 (K.f i) y)) ∧ ∀ y, (∀ c, Chained S (γ.n i) a δ l (p.slice₂ c ∘ y)) → mulMat 𝔹 (K.g i) y = 0 := by
  classical
  choose k z eq mem using (p.exists_axis <| γ.n ·)
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = B.c + B.a.natAbs + B.b.natAbs := ⟨_, rfl⟩
  let x (i) := (((γ.stages S).comap id).axes₂ (S.var Qbar) i).scale
  let s (i j) (d : ℤ) := p.ring₂ ((x i).axis (k i j)) ^ (m - d).toNat * z i j ^ m
  have deg (i j) {d f} {t : ℤ} (h : f ∈ (x i).deg d) (l : d ≤ m) (e : m = t) : s i j d * p.ring₂ f ∈ (axesAt ((S.var Qbar).prod (T.var Qbar)) γ id i).scale.deg t := by
    have := (x i).mul_mem ((x i).pow_mem (k i j) (m - d).toNat) h
    rw [show (m - d).toNat + d = m by omega] at this
    subst e
    simpa only [s, map_mul, map_pow, mul_right_comm] using! mem i j m _ this
  obtain ⟨C, C0, hC⟩ := B.card_le
  refine ⟨{
    c := 2 * m, a := -m, b := m, ι i := .of (_ × B.ι i), κ i := .of (_ × B.κ i)
    f i := .of fun r w => s i r.1 (0 - B.a) * p.ring₂ (B.f i r.2 w), g i := .of fun w r => s i r.1 (B.b - 0) * p.ring₂ (B.g i w r.2)
    pos i := pow_pos (γ.volAt_pos S i) l, splits i := ⟨fun r w => deg i _ ((B.splits i).left _ _) (by omega) (by simp), fun r w => deg i _ ((B.splits i).right _ _) (by omega) (by simp), ?_, fun j => ?_⟩
    card_le := ⟨((S.prod T).width + 1 : ℕ) * C, by positivity, fun i => ?_⟩ }, by simp [← hm], fun i => ⟨fun y c => ?_, fun y h => funext fun r => ?_⟩⟩
  · ext r t
    simpa only [Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply, map_sum, map_mul, map_zero, mul_zero, Finset.mul_sum, mul_mul_mul_comm (s i r.1 _) (p.ring₂ _)] using! congr(s i r.1 (0 - B.a) * s i t.1 (B.b - 0) * p.ring₂ ($((B.splits i).zero) r.2 t.2))
  · obtain ⟨h, h', u, v, e⟩ := (B.splits i).out (k i j)
    refine ⟨.of fun r w => if r.1 = j then s i j (0 + B.c - B.b) * p.ring₂ (h r.2 w) else 0, .of fun w r => if r.1 = j then s i j (B.a + B.c - 0) * p.ring₂ (h' w r.2) else 0,
      fun _ _ => ite_mem.2 ⟨fun _ => deg i j (u _ _) (by omega) (by omega), fun _ => zero_mem _⟩, fun _ _ => ite_mem.2 ⟨fun _ => deg i j (v _ _) (by omega) (by omega), fun _ => zero_mem _⟩, ?_⟩
    have this (d d' : ℤ) (h : d + d' = B.c ∧ d ≤ m ∧ d' ≤ m) : s i j d * s i j d' = p.ring₂ ((x i).axis (k i j)) ^ (2 * m - B.c) * z i j ^ (2 * m) := by
      rw [show 2 * m - B.c = (m - d).toNat + (m - d').toNat by omega]; simp only [s]; ring
    ext w w'
    replace e := congr(p.ring₂ ($e w w'))
    simp only [Matrix.add_apply, Matrix.mul_apply, map_add, map_sum, map_mul] at e
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type_right, mul_ite, ite_mul, mul_zero, zero_mul, Fintype.sum_ite_eq',
      mul_mul_mul_comm (s i j _) (p.ring₂ _), ← Finset.mul_sum]
    rw [this _ _ (by omega), this _ _ (by omega), ← mul_add]
    refine (congrArg _ e).trans ?_
    simp only [Jets.Scale.pow, Matrix.diagonal_apply, apply_ite p.ring₂, map_zero, map_pow, mul_ite, mul_zero]
    rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel (by omega), ← mul_pow]
    exact if_congr .rfl (congrArg (· ^ _) (eq i j).symm) rfl
  · have k := hC i
    rw [show ((γ.stages S).comap id).vol i = S.volAt (γ.n i) by simp [Stages.vol, Germs.stages, Blocks.volAt], pow_succ, ← mul_assoc] at k
    rw [mul_assoc]
    refine .trans ?_ (mul_le_mul_of_nonneg_left (le_of_mul_le_mul_right k (γ.volAt_pos S i)) (Nat.cast_nonneg _))
    rw [← Nat.cast_mul, Nat.cast_le, mul_add]
    exact add_le_add (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) (by simp)
  · refine (congrArg (Chained S (γ.n i) a δ l) ?_).mpr (B.chained i (p.slice₂ c ∘ fun r => ∑ j, s i j (0 - B.a) * y (j, r)))
    refine .trans (congrArg _ (funext fun w => ?_)) (p.slice₂_mulMat ..)
    simp only [mulMat_apply, Fintype.sum_prod_type_right, smul_eq_mul, Finset.mul_sum, Matrix.of_apply, Matrix.map_apply, mul_assoc, mul_left_comm]
  · have : mulMat 𝔹 ((B.g i).map p.ring₂) y r.2 = 0 := p.eq_zero₂ fun c => congrFun ((p.slice₂_mulMat ..).trans (B.killed (h c))) r.2
    simpa [mulMat_apply, Finset.mul_sum, mul_assoc] using congr(s i r.1 (B.b - 0) * $this)

theorem forall_slice {V : Type} [AddCommGroup V] [Module Qbar V] {U : Submodule Qbar V} {b} {v : T.Index b → V} :
    (∀ c (φ : S.Ring →ₗ[Qbar] Qbar), ∑ q, φ (p.slice c (T.basis b q)) • v q ∈ U) ↔ ∀ q, v q ∈ U := by
  refine ⟨fun h q => (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff U _).1 fun ψ m => ?_, fun h _ _ => sum_mem fun q _ => U.smul_mem _ (h q)⟩
  refine Fintype.linearIndependent_iff.1 (T.basis b).linearIndependent (ψ <| v ·) (Subtype.ext (p.eq_zero fun c => (Module.forall_dual_apply_eq_zero_iff Qbar _).1 fun φ => ?_)) q
  simpa [mul_comm] using (U.mem_dualAnnihilator ψ).1 m _ (h c φ)

theorem exists_meet {P : Pairing Qbar R R R} {M : (S.var Qbar).Rep R} {N : (T.var Qbar).Rep R} [Spaced M] [Spaced N] {V' : Sub S R} {V : Submodule R (V'.ι → _)}
    {U U' : Submodule R (α → _)} {ι ι'} (r : Realises M V ι) (r' : Realises N U ι') {n g : ℕ} {d G b} (x : Extends P.left V V'.val (S.degree n g)) (x' : ∀ d, Extends P.right U U' d)
    (B : P.Boxes (M.twist ((S.embedded Qbar).degree (S.degree n g))) (N.twist ((T.embedded Qbar).degree d)) G b) :
    ∃ (j : (Middle S n a l → G) →ₗ[R] (tower n a g δ l V').ι × α → R ⊗[Qbar] T.Ring) (c : (V'.ι × α) × (R →ₗ[Qbar] Qbar) → G →ₗ[𝔹] 𝔹), (∀ (f : T.Ring) z k, j (((S.var Qbar).snd (T.var Qbar)).ring f • z) k = j z k * 1 ⊗ₜ f) ∧
      (∀ d, ∀ z ∈ G.deg d, (∀ k, c k z = 0) → z = 0) ∧ ∀ h, letI Z := rows T R _ (h + d) ⊓ p.meet (tower n a g δ l V').val U'
        (∀ s ∈ Z, ∃ z, (∀ w, z w ∈ G.deg (0, h)) ∧ j z = s) ∧ ∀ z, (∀ w, z w ∈ G.deg (0, h)) → (j z = 0 → z = 0) ∧ (j z ∈ Z ↔ ∀ k t, Chained S n a δ l (p.slice₂ t ∘ c k ∘ z)) := by
  obtain ⟨C, hC⟩ := exists_ambient (M := M.twist _) (M' := N.twist _) ι ι' B
  have key (q : ((S.var Qbar).prod (T.var Qbar)).G) {d₁ d₂} (h₁ : (S.embedded Qbar).degree d₁ = q.1 + (S.embedded Qbar).degree (S.degree n g))
      (h₂ : (T.embedded Qbar).degree d₂ = q.2 + (T.embedded Qbar).degree d) : ∃ J : G.Part q →ₗ[R] _ → _ → R, Injective J ∧
      (∀ z k, C z.1 k = ∑ q, ∑ p, J z (k.1, p) (k.2, q) ⊗ₜ ((S.basis d₁ p).1 ⊗ₜ (T.basis d₂ q).1)) ∧
      ∀ z, z ∈ J.range ↔ (∀ q, (z · q) ∈ spread P.left (V.comap (comb R _ d₁))) ∧ ∀ p, z p ∈ spread P.right (U.comap (comb R _ d₂)) := by
    obtain ⟨j, i, a, b⟩ := r.exists_coords h₁
    obtain ⟨j', i', a', b'⟩ := r'.exists_coords h₂
    rw [← show (j ∘ₗ (M.twistPart _ _).1).range = V.comap _ from (LinearEquiv.range_comp ..).trans (Submodule.ext b),
      ← show (j' ∘ₗ (N.twistPart _ _).1).range = U.comap _ from (LinearEquiv.range_comp ..).trans (Submodule.ext b')]
    exact hC.coords B (i.comp (M.twistPart _ _).injective) (i'.comp (N.twistPart _ _).injective) (fun _ => a _) fun _ => a' _
  have smul := hC.smul B r.smul r'.smul (.id _) fun _ _ => rfl
  obtain ⟨i, mem⟩ := exists_tower n a g δ V' l
  let j : (Middle S n a l → G) →ₗ[R] (tower n a g δ l V').ι × α → R ⊗[Qbar] T.Ring :=
    .pi fun y => onto R R (left (dual S _ (i.symm y.1).2.2)) ∘ₗ .proj ((i.symm y.1).2.1, y.2) ∘ₗ C ∘ₗ .proj (i.symm y.1).1
  refine ⟨j, fun k => ⟨⟨fun z => ev k.2 (C z k.1), by simp⟩, fun a z => (congrArg _ (smul a z k.1)).trans (ev_mul ..)⟩, fun f z k => ?_, fun q z m h => ?_, fun h => ?_⟩
  · have this (φ) (v : R ⊗[Qbar] (S.Ring ⊗[Qbar] T.Ring)) : onto R R (left φ) (v * 1 ⊗ₜ (1 ⊗ₜ f)) = onto R R (left φ) v * 1 ⊗ₜ f :=
      v.inductionOn (fun _ v => v.inductionOn (by simp [smul_tmul']) (by simp +contextual [add_mul, tmul_add])) (by simp +contextual [add_mul])
    exact (congrArg _ (smul ..)).trans (this ..)
  · obtain ⟨J, inj, hJ, -⟩ := key q rfl rfl
    refine congrArg Rep.Part.val ((injective_iff_map_eq_zero _).1 inj ⟨z, m⟩ (funext₂ fun p q => (Module.forall_dual_apply_eq_zero_iff Qbar _).1 fun r => ?_))
    simpa [Finsupp.single_apply] using congr(dual T _ q.2 (ev (dual S _ p.2) $((congrArg (ev r) (hJ ⟨z, m⟩ (p.1, q.1))).symm.trans (h ((p.1, q.1), r)))))
  obtain ⟨J, inj, hJ, range⟩ := key (0, h) (d₁ := S.degree n g) (d₂ := h + d) (zero_add _).symm rfl
  rw [← show _ = _ from x, ← show _ = _ from x' _] at range
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : (Middle S n a l → V'.ι × S.Index (S.degree n g) → α × T.Index (h + d) → R) → (tower n a g δ l V').ι × α → R ⊗[Qbar] T.Ring,
    ∀ z w q k, Φ z (i (w, q), k) = comb R α _ (z w q) k := ⟨fun z y => comb R α _ (z (i.symm y.1).1 (i.symm y.1).2) y.2, by simp⟩
  have ext {u v : _ × α → R ⊗[Qbar] T.Ring} (e : ∀ w q k, u (i (w, q), k) = v (i (w, q), k)) : u = v := funext (Prod.forall.2 (i.surjective.forall.2 fun _ => e _ _))
  have hj (z : _ → G.Part (0, h)) : j (z · |>.1) = Φ (J ∘ z) := ext fun w q k => by simp [j, hΦ, hJ, comb_apply, Finsupp.single_apply, tmul_ite]
  have cr (z) : Φ z ∈ p.meet (tower n a g δ l V').val U' ↔ (∀ w, z w ∈ J.range) ∧
      ∀ k' t k r, Chained S n a δ l fun w => p.slice₂ t (ev r (∑ q, ∑ y, z w (k, y) (k', q) ⊗ₜ[Qbar] ((S.basis _ y).1 ⊗ₜ[Qbar] (T.basis _ q).1))) := by
    have k (w k t φ) : contract _ φ (fun y => onto R R (p.slice t) (comb R α _ (z w y) k)) = ∑ q, φ (p.slice t (T.basis _ q)) • comb R _ _ (z w · (k, q)) := by
      simp only [contract_eq, ← LinearMap.map_smul_of_tower, ← map_sum]; exact congrArg _ (funext <| by simp [comb_apply])
    simp only [mem_meet, mem, column_apply, hΦ, k, range, forall_and, ← V'.val.restrictScalars_mem Qbar, forall_slice, i.surjective.forall, Prod.forall (α := Middle ..)]
    refine and_right_comm.trans (.and (and_congr_left' ⟨fun h _ q => (p.forall_slice (U := V'.val.restrictScalars Qbar)).1 (h q.1 · _) q.2,
      fun h k t w => (p.forall_slice (U := V'.val.restrictScalars Qbar)).2 (h w ⟨k, ·⟩) t⟩) ?_)
    simp only [ev_expand, comb_apply, map_sum, ev_tmul, sum_tmul, ← smul_tmul', AlgebraTensorModule.lTensor_tmul, map_smul, slice₂_tmul]
    exact forall₄_congr fun _ _ _ _ => iff_of_eq (congrArg _ (funext fun _ => Finset.sum_comm))
  refine ⟨fun s m => ?_, fun z m => ?_⟩
  · choose z e using fun y => (range_comb (h + d)).ge (show (s ⟨y, ·⟩) ∈ _ from fun _ t => m.1 _ t)
    obtain rfl : Φ (fun w q => z (i (w, q))) = s := ext fun _ _ _ => (hΦ ..).trans (congrFun (e _) _)
    choose y k using ((cr _).1 m.2).1
    exact ⟨_, (y · |>.2), (hj y).trans (congrArg Φ (funext k))⟩
  rw [hj fun w => ⟨z w, m w⟩]
  refine ⟨fun e => funext fun w => congrArg Rep.Part.val ((injective_iff_map_eq_zero _).1 inj ⟨_, m w⟩ (funext fun q => (injective_iff_map_eq_zero _).1 (comb_injective _) _
    (funext fun k => (hΦ (J ∘ fun w => ⟨z w, m w⟩) ..).symm.trans (congrFun e _)))),
    (and_iff_right (Prod.forall.2 (i.surjective.forall.2 fun y k t => ?_))).trans ((cr _).trans ((and_iff_right fun _ => ⟨_, rfl⟩).trans ?_))⟩
  · rw [hΦ]; exact (range_comb _).le ⟨_, rfl⟩ k t
  simp only [Function.comp_apply, ← hJ _ (_, _)]
  exact ⟨fun h k t => h .., fun h k' t k r => h ((k, k'), r) t⟩

theorem exists_hom {P : Pairing Qbar R R R} {M : (S.var Qbar).Rep R} {N Z : (T.var Qbar).Rep R} [Spaced M] [Spaced N] [Spaced Z] {V' : Sub S R} {V : Submodule R (V'.ι → _)}
    {U U' : Submodule R (α → _)} {ι ι'} (r : Realises M V ι) (r' : Realises N U ι') {i g : ℕ} {d G b} [Spaced G] (x : Extends P.left V V'.val (S.degree (γ.n i) g))
    (x' : ∀ d, Extends P.right U U' d) (B : P.Boxes (M.twist ((S.embedded Qbar).degree (S.degree (γ.n i) g))) (N.twist ((T.embedded Qbar).degree d)) G b)
    {κ} (real : Realises Z (p.meet (tower (γ.n i) a g δ l V').val U') κ) {w} (K : Complexes (S.var Qbar) (T.var Qbar) γ w fun i => .of (Middle S (γ.n i) a l))
    (hK : (∀ y c, Chained S (γ.n i) a δ l (p.slice₂ c ∘ mulMat 𝔹 (K.f i) y)) ∧ ∀ y, (∀ c, Chained S (γ.n i) a δ l (p.slice₂ c ∘ y)) → mulMat 𝔹 (K.g i) y = 0) :
    ∃ u : (syz G (K.cx i) 1).push (snd _ _) ⟶ Z.twist ((T.embedded Qbar).degree d), ∀ h, linearMapRealRank (u.part h) = linearMapRealRank ((step G (K.cx i) 0).part ((snd _ _).deg h)) ∧
      Class.dim (Z.twist ((T.embedded Qbar).degree d)) h ≤ Class.dim (Rep.ker (onMat G (K.splits i).right)) ((snd _ _).deg h) := by
  obtain ⟨j, c, smul, zero, H⟩ := p.exists_meet (a := a) (δ := δ) (l := l) r r' x x' B
  let _ := Variety.Rep.instModuleCarrier ((syz G (K.cx i) 1).push (snd _ _))
  let out : (syz G (K.cx i) 1).push (snd _ _) →ₗ[R] _ → G := ⟨⟨fun m => toTerm G (K.cx i) 0 ((snd _ _).fromPush _ m), by simp⟩,
    fun r m => (congrArg _ (Map.fromPush_pushMap ..)).trans ((toTerm G (K.cx i) 0).comm r _)⟩
  have deg {h} (z : (term G (K.cx i) 0).Part ((snd _ _).deg h)) (w) : z.1 w ∈ G.deg (0, h) := (congrArg G.deg ((congrArg _ (zero_smul ℤ _)).trans (add_zero _))).le (Mod.mem_pi.1 z.2 w)
  let Ψ (h) : (term G (K.cx i) 0).Part ((snd _ _).deg h) →ₗ[R] _ := j ∘ₗ ⟨⟨(·.1), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have inj (h) : Injective (Ψ h) := (injective_iff_map_eq_zero _).2 fun z e => Rep.Part.ext (((H h).2 _ (deg z)).1 e)
  obtain ⟨u, e⟩ := exists_lift real (j ∘ₗ out) (fun f m k => .trans (congrArg (j · k) ((congrArg _ (map_smulₛₗ ..)).trans ((toTerm G (K.cx i) 0).hom.map_smul ..))) (smul ..)) d fun h m k =>
    ((H h).2 _ (deg ((toTerm G (K.cx i) 0).part _ (Rep.pushPart _ _ _ ⟨m, k⟩)))).2.2 fun k t => by
      obtain ⟨y, e⟩ := Submodule.mkQ_surjective _ ((snd _ _).fromPush (syz G (K.cx i) 1).toMod m)
      exact (congrArg (fun y => Chained S (γ.n i) a δ l (p.slice₂ t ∘ y)) ((mulMat_comp _ (c k) y).trans (congrArg (c k ∘ toTerm G (K.cx i) 0 ·) e))).mp (hK.1 _ t)
  refine ⟨u, fun h => ⟨?_, ((dim_twist ..).trans (real.dim (_ + d))).trans_le (sandwich (K.cx i) (K.splits i).right (Ψ h) (inj h) (fun s m => ?_) c zero
    (fun y => ∀ t, Chained S (γ.n i) a δ l (p.slice₂ t ∘ y)) (fun z => ((H h).2 _ (deg z)).2) hK.1 hK.2).2⟩⟩
  · have : (u.part h).ker = ((Rep.pushMap (toTerm G (K.cx i) 0) (snd _ _)).part h).ker := Submodule.ext fun m =>
      Rep.Part.ext_iff.trans <| (map_eq_zero_iff _ real.inj).symm.trans <| (e m.1).congr_left.trans <| (map_eq_zero_iff _ (inj h) (x := (toTerm G (K.cx i) 0).part _ (Rep.pushPart _ _ _ m))).trans <|
        (Rep.Part.ext (Map.fromPush_pushMap ..).symm).congr_left.trans (Rep.pushPart _ (snd _ _) h).map_eq_zero_iff
    rw [lrank_step, ← lrank_pushMap]
    linarith [this ▸ realDim_ker_add_lrank (u.part h), realDim_ker_add_lrank ((Rep.pushMap (toTerm G (K.cx i) 0) (snd _ _)).part h)]
  obtain ⟨z, k, e⟩ := (H h).1 s m
  exact ⟨⟨z, Mod.mem_pi.2 fun w => (congrArg G.deg ((congrArg _ (zero_smul ℤ _)).trans (add_zero _))).ge (k w)⟩, e⟩

end Projection
end GaussianVarieties.Product

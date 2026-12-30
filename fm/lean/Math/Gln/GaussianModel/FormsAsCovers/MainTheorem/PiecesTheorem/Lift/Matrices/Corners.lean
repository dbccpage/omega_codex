import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Matrices.NaturalKernels
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.Presentation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.Cells.Charts

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Prime.Lift

open GaussianFoundations GaussianFoundations.Laurent Matrix
open QuaternionForms (Rk Mx.img Mx.rk Mx.lin Mx.img_le_img)
open GaussianFoundations.TestsBoundedBy (even odd spare even_or_odd)
open Grand.Variety (od)
open Grand.Limit (Divisors)

local infixl:70 " ⬝ " => @HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {B : Ground} {P K L α β γ o : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} {z W h : Deg H}
  [OpField K] [OpField L] [Fintype α] [Fintype β] [Fintype γ] [Fintype o] [DecidableEq o] {n : Deg H → ℕ}

theorem Rk_img (x : Matrix α β K) : Rk (Mx.img x) ⊥ = .ofReal (Mx.rk x) :=
  (ENNReal.ofReal_toReal (ne_top_of_le_ne_top (tuples_fin (K := K) (ι := α)) (QuaternionForms.Rk.mono le_top le_rfl))).symm

theorem Rk_map {U V : Type} [AddCommGroup U] [AddCommGroup V] [Module Kᵐᵒᵖ U] [Module Kᵐᵒᵖ V] (f : U →ₗ[Kᵐᵒᵖ] V) (i : Function.Injective f) (Z : Submodule Kᵐᵒᵖ U) : Rk Z ⊥ = Rk (Z.map f) ⊥ := by
  rw [← gauge_eq, ← gauge_eq]; simpa using RamanujanBound.moduleLength_congr (Z.equivMapOfInjective f i)

theorem rk_rest [DecidableEq α] {Z G : Matrix α α K} (e : Z * G * Z = Z) (x : Matrix α β K) : Mx.rk (fromCols x Z) = Mx.rk Z + Mx.rk ((1 - Z * G) * x) := by
  have k := Yoneda.rk_cols (G := 1 - Z * G) x (z := Z) (by rw [sub_mul, e, one_mul, sub_self])
  have := QuaternionForms.Mx.rk_add_le (1 - Z * G) (Z * G)
  rw [sub_add_cancel, QuaternionForms.Mx.rk_one] at this
  linarith [k.1, k.2, QuaternionForms.Mx.rk_mul_le_left Z G]

theorem rank_cone (Γ : Weak.Cone K Y n) {a : α → Deg H} {b : β → Deg H} (p : ∀ i, Grand.Limit.IsConvex (a i).1) (q : ∀ j, Grand.Limit.IsConvex (b j).1) {s : α → β → Y.Ring}
    (m : ∀ i j, s i j ∈ Y.all.sec ↑(b j - a i)) :
    Rk (Generic.matrix Γ.module a b fun i j => Y.all.of (b j - a i) (s i j)).range ⊥ = .ofReal (Mx.rk (tiles fun i j => Γ.act (a i) (b j) (s i j))) := by
  let pack : (∀ j, Γ.Row (b j)) →ₗ[Kᵐᵒᵖ] (Σ j, Fin (n (b j))) → K := .pi fun r => .proj r.2 ∘ₗ Γ.val (q r.1) ∘ₗ .proj r.1
  have one (v) : pack (Generic.matrix Γ.module a b (fun i j => Y.all.of (b j - a i) (s i j)) v) = fun r => (∑ i, Γ.act _ _ (s i r.1) *ᵥ Γ.val (p i) (v i)) r.2 := funext fun r => by
    simp only [pack, Generic.matrix, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.sum_apply, map_sum, Γ.mul_eq (m _ _), ModuleCat.hom_ofHom, Γ.val_step (p _),
      Finset.sum_apply]
  have two (w) : (tiles fun i j => Γ.act (a i) (b j) (s i j)) *ᵥ w = fun r => (∑ i, Γ.act _ _ (s i r.1) *ᵥ (w ⟨i, ·⟩)) r.2 := funext fun r => by rw [Finset.sum_apply]; exact Fintype.sum_sigma _
  rw [← Rk_img, Rk_map pack fun v w e => funext fun j => Γ.val_injective (q j) (funext fun r => congrFun e ⟨j, r⟩)]
  refine congrArg (Rk · ⊥) (le_antisymm ?_ ?_)
  · rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩; exact ⟨fun r => Γ.val (p r.1) (v r.1) r.2, (two _).trans (one v).symm⟩
  rintro _ ⟨w, rfl⟩
  choose v e using fun i => (Γ.range_val (p i)).ge ⟨(w ⟨i, ·⟩), rfl⟩
  refine ⟨_, ⟨v, rfl⟩, (one v).trans (.trans (funext fun r => congrFun (Finset.sum_congr rfl fun i _ => ?_) _) (two w).symm)⟩
  rw [e]; exact (mulVec_mulVec ..).trans (by rw [Γ.mul (p i) (p i) (q r.1) (Y.all.one_mem_sub _) (m i r.1), mul_one])

theorem map_mul₂ {f g : L → K} (k : L →+ K) (e : ∀ x y, f x * g y = k (x * y)) (x : Matrix α β L) (y : Matrix β γ L) : x.map f * y.map g = (x * y).map k := by ext; simp [mul_apply, e]

section

variable (Ψ : Matrix o o L →+* K) (l : o)

def cornerAddHom (l' : o) : L →+ K := Ψ.toAddMonoidHom.comp (singleAddMonoidHom l l')

theorem corner_mul_corner (i j j' k : o) (x y) : cornerAddHom Ψ i j x * cornerAddHom Ψ j' k y = if j = j' then cornerAddHom Ψ i k (x * y) else 0 := by
  refine (Ψ.map_mul ..).symm.trans ?_; split <;> simp [cornerAddHom, *]

theorem sum_corner_diag (x) : ∑ i, cornerAddHom Ψ i i x = Ψ (.diagonal fun _ => x) := (map_sum Ψ ..).symm.trans (congrArg Ψ (sum_single_eq_diagonal _))

theorem rank_corner₂ (x : Matrix α β L) : Fintype.card o * Mx.rk (x.map (cornerAddHom Ψ l l)) = Mx.rk x := by
  let π : (α → K) →ₗ[Kᵐᵒᵖ] o → α → K := ⟨⟨fun v i a => cornerAddHom Ψ l i 1 * v a, fun _ _ => by ext; simp [mul_add]⟩, fun _ _ => by ext; simp [mul_assoc]⟩
  have inv : Function.LeftInverse (fun w a => ∑ i, cornerAddHom Ψ i l 1 * w i a) π := fun v => funext fun a => by simp [π, ← mul_assoc, corner_mul_corner, ← Finset.sum_mul, sum_corner_diag]
  have act (v i) : π (x.map (Ψ.comp (Matrix.scalar o)) *ᵥ v) i = x.map (cornerAddHom Ψ l l) *ᵥ (cornerAddHom Ψ l i 1 * v ·) := funext fun a => by
    simp [π, mulVec, dotProduct, Finset.mul_sum, ← mul_assoc, ← sum_corner_diag, corner_mul_corner]
  have key : (Mx.img (x.map (Ψ.comp (Matrix.scalar o)))).map π = .pi .univ fun _ => Mx.img (x.map (cornerAddHom Ψ l l)) := by
    refine le_antisymm (by rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩ i -; exact ⟨_, (act v i).symm⟩) fun w m => ?_
    choose v e using fun i => m i trivial
    exact ⟨_, ⟨fun b => ∑ i, cornerAddHom Ψ i l 1 * v i b, rfl⟩, funext fun i => (act _ i).trans (.trans (funext fun a => by
      simp [Mx.lin, mulVec, dotProduct, Finset.mul_sum, ← mul_assoc, corner_mul_corner]) (e i))⟩
  rw [← Weak.Action.rk_map (Ψ.comp (Matrix.scalar o)) x]
  change _ * (Rk _ _).toReal = (Rk _ _).toReal
  rw [Rk_map π inv.injective (Mx.img (x.map (Ψ.comp _))), key, ← Submodule.pi_univ_bot (ι := o), QuaternionForms.Rk.pi]; simp

theorem rk_nooks (x : o → Matrix α β L) : Fintype.card o * Mx.rk (∑ i, (x i).map (cornerAddHom Ψ l i)) = Mx.rk (.of fun a (b : o × β) => x b.1 a b.2) := by
  classical
  refine .trans (congrArg (_ * QuaternionForms.Rk.real · ⊥) (le_antisymm (Mx.img_le_img.2 ⟨.of fun a b => if a.2 = b then cornerAddHom Ψ l a.1 1 else 0, ?_⟩)
    (Mx.img_le_img.2 ⟨.of fun b a => if b = a.2 then cornerAddHom Ψ a.1 l 1 else 0, ?_⟩))) (rank_corner₂ Ψ l _) <;>
  · ext; simp [mul_apply, Matrix.sum_apply, Fintype.sum_prod_type, Finset.sum_mul, corner_mul_corner]

abbrev cornerCone (Γ : Weak.Cone L Y n) : Weak.Cone K Y n where
  act a b s := (Γ.act a b s).map (cornerAddHom Ψ l l)
  add p q u v := by rw [Γ.add p q u v, Matrix.map_add _ (map_add _)]
  mul p q r u v := by rw [map_mul₂ (cornerAddHom Ψ l l) (by simp [corner_mul_corner]), Γ.mul p q r u v]

theorem map_corner_mul_map_diagonal (i) (x : Matrix α β L) (y : Matrix β γ L) : x.map (cornerAddHom Ψ l i) ⬝ y.map (fun x => Ψ (.diagonal fun _ => x)) = (x ⬝ y).map (cornerAddHom Ψ l i) :=
  map_mul₂ _ (by simp [← sum_corner_diag, Finset.mul_sum, corner_mul_corner]) ..

theorem dvd_iff_rows {p : Matrix o o L} {Q : Matrix α o L} (ker : Mx.img p = (Mx.lin Q).ker) (w) : Ψ p ∣ w ↔ ∀ r, (∑ j, cornerAddHom Ψ l j (Q r j)) * w = 0 := by
  have sum (x : Matrix o o L) : Ψ x = ∑ i, ∑ j, cornerAddHom Ψ i j (x i j) := (congrArg Ψ (matrix_eq_sum_single x)).trans (by simp only [map_sum]; rfl)
  refine ⟨?_, fun z => ?_⟩
  · rintro ⟨w, rfl⟩ r
    have z (j) : ∑ u, Q r u * p u j = 0 := by simpa [Mx.lin, mulVec, dotProduct, Pi.single_apply] using congrFun (ker.le ⟨Pi.single j 1, rfl⟩) r
    rw [← mul_assoc, sum p, Finset.sum_comm]
    simp [Finset.mul_sum, Finset.sum_mul, corner_mul_corner, ← map_sum, z]
  obtain ⟨G, e, -⟩ := QuaternionForms.Mx.regular Q
  have div : p ∣ 1 - G * Q := Mx.img_le_img.1 (ker ▸ by rintro _ ⟨v, rfl⟩; exact (mulVec_mulVec ..).trans (by simp [Matrix.mul_sub, ← Matrix.mul_assoc, e]))
  have eq : Ψ (G * Q) = ∑ i, ∑ r, cornerAddHom Ψ i l (G i r) * ∑ j, cornerAddHom Ψ l j (Q r j) := (sum _).trans (Finset.sum_congr rfl fun i _ => by
    simp only [Finset.mul_sum, corner_mul_corner, ite_true, mul_apply, map_sum]; exact Finset.sum_comm)
  refine (map_dvd Ψ div).trans ⟨w, ?_⟩
  rw [map_sub, map_one, sub_mul, eq, Finset.sum_mul, Finset.sum_eq_zero fun i _ => (Finset.sum_mul ..).trans (Finset.sum_eq_zero fun r _ => by rw [mul_assoc, z, mul_zero]), one_mul, sub_zero]

theorem exists_maps {P' : Type} [Divisors P'] {d' : ℕ} {X' : Summit.Model P' d'} {Y' : X'.Over} {H' : (convex P').Convex} {n' : Deg H' → ℕ} (Γ' : Weak.Cone K Y' n') (Γ : Weak.Cone L Y n)
    {row : Deg H' → Deg H} {ring : Y'.Ring →+* Y.Ring} (cv : ∀ {a : Deg H'}, Grand.Limit.IsConvex a.1 → Grand.Limit.IsConvex (row a).1) (S : ∀ a, o → Matrix (Fin (n (row a))) (Fin (n' a)) L)
    (comm : ∀ {a b : Deg H'} {s}, Joins a b (fun _ => s) → ∃ N : Matrix _ _ L, Γ'.act a b s = N.map (fun x => Ψ (.diagonal fun _ => x)) ∧ ∀ i, S b i ⬝ N = Γ.act _ _ (ring s) ⬝ S a i) :
    ∃ φ : ∀ a : Deg H', Grand.Limit.IsConvex a.1 → Γ'.Row a →ₗ[Kᵐᵒᵖ] (cornerCone Ψ l Γ).Row (row a),
      (∀ {a b : Deg H'} {s} u w (m : s ∈ Y'.all.sec ↑(b - a)) (k : ring s ∈ _) v, φ b w (Γ'.step m v) = (cornerCone Ψ l Γ).step k (φ a u v)) ∧
      (∀ {a u v w} (C : Matrix _ Unit L), Γ'.val u v = (C.map (fun x => Ψ (.diagonal fun _ => x)) *ᵥ fun _ => w) → (φ a u v = 0 ↔ ∀ r, (∑ j, cornerAddHom Ψ l j ((S a j ⬝ C) r ())) * w = 0)) ∧
      (∀ a u v, (cornerCone Ψ l Γ).val (cv u) (φ a u v) = (∑ i, (S a i).map (cornerAddHom Ψ l i)) *ᵥ Γ'.val u v) ∧
      ∀ a u, Fintype.card o * QuaternionForms.Rk.real (φ a u).range ⊥ = Mx.rk (Γ.act _ (row a) 1 ⬝ .of fun r (b : o × _) => S a b.1 r b.2) := by
  let Δ := cornerCone Ψ l Γ
  let M (a) := ∑ i, (S a i).map (cornerAddHom Ψ l i)
  have left (a b s) : Δ.act (row a) b s ⬝ M a = ∑ i, (Γ.act _ b s ⬝ S a i).map (cornerAddHom Ψ l i) :=
    (Matrix.mul_sum ..).trans (Finset.sum_congr rfl fun i _ => map_mul₂ (cornerAddHom Ψ l i) (by simp [corner_mul_corner]) ..)
  have both {a b : Deg H'} {s} (j : Joins a b fun _ => s) : M b ⬝ Γ'.act a b s = Δ.act (row a) (row b) (ring s) ⬝ M a := by
    obtain ⟨N, e, k⟩ := comm j
    rw [left, e]; exact (Matrix.sum_mul ..).trans (Finset.sum_congr rfl fun i _ => by rw [map_corner_mul_map_diagonal, k])
  have move {a b : Deg H'} {s} (j : Joins a b fun _ => s) (v) : M b *ᵥ Γ'.val j.2 (Γ'.step (j.3 0) v) = Δ.act (row a) (row b) (ring s) *ᵥ M a *ᵥ Γ'.val j.1 v := by
    rw [Γ'.val_step j.1, mulVec_mulVec, mulVec_mulVec, both j]
  have one {a : Deg H'} (u : Grand.Limit.IsConvex a.1) : Joins (Y := Y') a a fun _ => 1 := ⟨u, u, fun _ => Y'.all.one_mem_sub a⟩
  have each (a : Deg H') (u) : ∃ φ : Γ'.Row a →ₗ[Kᵐᵒᵖ] Δ.Row (row a), ∀ v, Δ.val (cv u) (φ v) = M a *ᵥ Γ'.val u v :=
    ⟨(LinearEquiv.ofInjective _ (Δ.val_injective (cv u))).symm ∘ₗ (Mx.lin (M a) ∘ₗ Γ'.val u).codRestrict _ fun v => (Δ.range_val _).ge
      ⟨_, (ring.map_one ▸ move (one u) v).symm.trans (congrArg _ (Weak.Cone.val_eq ..))⟩, fun _ => LinearEquiv.ofInjective_symm_apply (h := Δ.val_injective _) ..⟩
  choose φ val using each
  refine ⟨φ, fun u w m _ v => Δ.val_injective (cv w) (by rw [val, Δ.val_step (cv u), val]; exact move ⟨u, w, fun _ => m⟩ v), fun {a u v w} C e => ?_, val, fun a u => ?_⟩
  · rw [← map_eq_zero_iff _ (Δ.val_injective (cv u)), val, e, mulVec_mulVec, funext_iff]
    simp only [M, Matrix.sum_mul, map_corner_mul_map_diagonal]
    exact forall_congr' fun r => by rw [mulVec, dotProduct, Fintype.sum_unique, Matrix.sum_apply]; rfl
  refine .trans (congrArg (_ * ·.toReal) ((Rk_map _ (Δ.val_injective (cv u)) _).trans (congrArg (Rk · ⊥) ?_))) (rk_nooks Ψ l (Γ.act _ (row a) 1 ⬝ S a ·))
  rw [← LinearMap.range_comp, show Δ.val _ ∘ₗ φ a u = Mx.lin (M a) ∘ₗ Γ'.val u from LinearMap.ext (val a u), LinearMap.range_comp, Γ'.range_val, ← QuaternionForms.Mx.img_mul, both (one u), left, map_one]

end

end FormsAsCovers.Summit.Prime.Lift

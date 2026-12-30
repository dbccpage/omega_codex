import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Constants.WildTensor
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.WeakModule.HallGenerators

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Prime.Lift

open CategoryTheory Limits GaussianFoundations.Laurent QuaternionForms RamanujanBound Matrix
open GaussianFoundations.TestsBoundedBy (odd)
open Grand.Lift (Carrier)
open Grand.Variety (od)
open FormsAsCovers.Summit.Near.Copy (img_fromCols)
open FormsAsCovers.Summit.Far.Lift (IsSylvester Lifts)

attribute [local instance] Abelian.hasFiniteBiproducts

variable {σ K L L' ι γ δ α β : Type} [OpField K] [OpField L] [OpField L'] [Fintype ι] [Fintype γ] [Fintype δ] [Fintype α] [Fintype β]

theorem tuples_fin : moduleLength Kᵐᵒᵖ (ι → K) ≠ ⊤ := by
  change Rk (⊤ : Submodule Kᵐᵒᵖ (ι → K)) ⊥ ≠ ⊤
  simp

abbrev matrices (ω : σ → Matrix ι ι K) : Mod σ Kᵐᵒᵖ := .of (Mx.lin <| ω ·) tuples_fin

theorem rk_cols {x : Matrix ι α L} {x' : Matrix ι β L} {y : Matrix ι γ L} {y' : Matrix ι δ L} (a : Mx.img x = Mx.img x') (b : Mx.img y = Mx.img y') :
    Mx.rk (fromCols x y) = Mx.rk (fromCols x' y') := by rw [Mx.rk, Mx.rk, img_fromCols, img_fromCols, a, b]

theorem img_map_le (T : K →+* L) {x : Matrix ι α K} {y : Matrix ι β K} (l : Mx.img x ≤ Mx.img y) : Mx.img (x.map T) ≤ Mx.img (y.map T) :=
  let ⟨_, e⟩ := Mx.img_le_img.1 l; Mx.img_le_img.2 ⟨_, e ▸ Matrix.map_mul⟩

structure Kernels (c : Mod σ Kᵐᵒᵖ → ℝ) (T : K →+* L) where
  Z {ι : Type} [Fintype ι] : (σ → Matrix ι ι K) → Matrix ι ι L
  natural {ι κ : Type} [Fintype ι] [Fintype κ] {ω : σ → Matrix ι ι K} {ω' : σ → Matrix κ κ K} (x : Matrix κ ι K) :
    (∀ s, x * (ω s).map od = (ω' s).map od * x) → Mx.img (x.map T * Z ω) ≤ Mx.img (Z ω')
  rank {ι γ : Type} [Fintype ι] [Fintype γ] {ω : σ → Matrix ι ι K} (y : Matrix ι γ K) :
    (matrices ω).Keeps (Mx.img y) → Mx.rk (fromCols (y.map (T.comp od)) (Z ω)) = Mx.rk (Z ω) + corank c (matrices ω) ⊥ - corank c (matrices ω) (Mx.img y)

variable (K) in
set_option maxHeartbeats 800000 in
theorem Measure.exists_kernels [Algebra ℚ K] (μ : Measure σ) : ∃ (C : Summit.Near.Copy K) (R : Type) (_ : Ring R) (_ : Algebra ℚ R) (_ : BigLength R) (V : Carrier K R)
    (k : Kernels (μ.via V) C.T), 0 < (moduleLength R V.V).toReal ∧ ∀ (ι : Type) [Fintype ι] ω (a b : ι), Lies (.range odd) (k.Z ω a b) := by
  classical
  have o (x : K) : Lies (.range odd) (od x) := Grand.Lift.lies_range ..
  obtain ⟨C, Z, lies, nat, R, _, _, _, V, pos, size⟩ := μ.exists_copy (ι := fun j : Σ n : ℕ+, σ → Matrix (Fin n) (Fin n) K => Fin j.1) (fun j s => (j.2 s).map od) fun _ _ _ _ => o _
  let e (ι : Type) [Fintype ι] := Fintype.equivFin ι
  let j {ι : Type} [Fintype ι] [Nonempty ι] (ω : σ → Matrix ι ι K) : Σ n : ℕ+, σ → Matrix (Fin n) (Fin n) K := ⟨⟨Fintype.card ι, Fintype.card_pos⟩, fun s => (ω s).submatrix (e ι).symm (e ι).symm⟩
  let z {ι : Type} [Fintype ι] (ω : σ → Matrix ι ι K) : Matrix ι ι C.L := .of fun a b => have : Nonempty ι := ⟨a⟩; Z (j ω) (e ι a) (e ι b)
  have eq {ι : Type} [Fintype ι] [Nonempty ι] (ω : σ → Matrix ι ι K) : z ω = (Z (j ω)).submatrix (e ι) (e ι) := rfl
  have key {ι γ : Type} [Fintype ι] [Fintype γ] [Nonempty ι] {ω : σ → Matrix ι ι K} (y : Matrix ι γ K) (k : (matrices ω).Keeps (Mx.img y)) :
      Mx.rk (fromCols (y.map (C.T.comp od)) (z ω)) = Fintype.card ι - corank (μ.via (⟨V.V, V.φ.comp od, V.fin⟩ : Carrier K R)) (matrices ω) (Mx.img y) := by
    obtain ⟨g, reg, -⟩ := Mx.regular y
    have same : Mx.img y = Mx.img (y * g) := (Mx.img_le_img.2 ⟨y, reg.symm⟩).antisymm (Mx.img_mul_le ..)
    rw [rk_cols ((img_map_le _ same.le).antisymm (img_map_le _ same.ge)) rfl]
    rw [same] at k ⊢
    generalize y * g = y at k
    let y' := y.submatrix (e ι).symm (e ι).symm
    have main := size (j ω) (y'.map od) (fun _ _ => o _) fun s => by
      obtain ⟨c, q⟩ := Mx.img_le_img.1 ((Mx.img_mul (ω s) y).trans_le (Submodule.map_le_iff_le_comap.2 (k s)))
      exact ⟨(c.submatrix (e ι).symm (e ι).symm).map od, Matrix.map_mul.symm.trans (.trans (congrArg (Matrix.map · od) (by simp [j, y', q])) Matrix.map_mul)⟩
    have act (x : Matrix ι ι K) (v) : (x.submatrix (e ι).symm (e ι).symm *ᵥ v) ∘ e ι = x *ᵥ (v ∘ e ι) := by rw [submatrix_mulVec_equiv]; ext; simp
    rw [k.corank, ← μ.value_eq (⟨V.V, V.φ.comp od, V.fin⟩ : Carrier K R) (ω := fun s => (ω s).submatrix (e ι).symm (e ι).symm) (y := y') (X := k.quot)
      ((Mx.img y).mkQ ∘ₗ .funLeft _ _ (e ι)) ((Submodule.mkQ_surjective _).comp (e ι).injective.surjective_comp_right) (fun s v => congrArg (Submodule.mkQ _) (act ..)) fun v =>
        (Submodule.Quotient.mk_eq_zero _).trans ((e ι).injective.surjective_comp_right.exists.trans (exists_congr fun w =>
          .trans (by simp only [y', act]; rfl) ((e ι).surjective.injective_comp_right.eq_iff (a := y' *ᵥ w))))]
    refine .trans (.trans (congrArg Mx.rk ?_) (Mx.rk_submatrix (fromCols ((y'.map od).map C.T) (Z (j ω))) (e ι) ((e ι).sumCongr (e ι))))
      (main.trans (congrArg (fun n : ℕ => (n : ℝ) - _) (Fintype.card_fin _)))
    ext _ (_ | _); exacts [by simp [y'], rfl]
  refine ⟨C, R, ‹_›, ‹_›, ‹_›, ⟨V.V, V.φ.comp od, V.fin⟩, ⟨z, fun {ι κ} _ _ ω ω' x h => ?_, fun {ι γ} _ _ ω y k => ?_⟩, pos, fun _ _ _ _ _ => lies ..⟩
  · obtain _ | _ := isEmpty_or_nonempty ι; exact Mx.img_le_img.2 ⟨0, Subsingleton.elim ..⟩
    obtain _ | _ := isEmpty_or_nonempty κ; exact Mx.img_le_img.2 ⟨0, Subsingleton.elim ..⟩
    obtain ⟨c, q⟩ := Mx.img_le_img.1 (nat (j ω) (j ω') (x.submatrix (e κ).symm (e ι).symm) fun s =>
      (submatrix_mul_equiv x ((ω s).map od) _ (e ι).symm _).trans (.trans (by rw [h]) (submatrix_mul_equiv ((ω' s).map od) x _ (e κ).symm _).symm))
    refine Mx.img_le_img.2 ⟨c.submatrix (e κ) (e ι), ?_⟩
    rw [eq, eq]
    refine .trans ?_ (submatrix_mul_equiv (Z (j ω')) c _ (e κ) _).symm
    rw [← q]
    refine .trans ?_ (submatrix_mul_equiv ((x.submatrix (e κ).symm (e ι).symm).map C.T) (Z (j ω)) (e κ) (e ι) (e ι))
    rw [show ((x.submatrix (e κ).symm (e ι).symm).map C.T).submatrix (e κ) (e ι) = x.map C.T by ext; simp]
  have zero {K : Type} [OpField K] : Mx.img (0 : Matrix ι ι K) = ⊥ := LinearMap.range_eq_bot.2 (LinearMap.ext zero_mulVec)
  obtain _ | _ := isEmpty_or_nonempty ι
  · rw [Subsingleton.elim (Mx.img y) ⊥, add_sub_cancel_right]; exact congrArg (Rk.real · ⊥) (Subsingleton.elim ..)
  have base := key (ω := ω) (0 : Matrix ι ι K) (zero (K := K) ▸ fun _ => bot_le)
  rw [Mx.rk, img_fromCols, Matrix.map_zero _ (map_zero _), zero, zero, bot_sup_eq] at base
  rw [key y k, Mx.rk, base, sub_add_cancel]

namespace Kernels

variable {c : Mod σ Kᵐᵒᵖ → ℝ} {T : K →+* L} (k : Kernels c T)

@[simps] def map (j : L →+* L') : Kernels c (j.comp T) where
  Z ω := (k.Z ω).map j
  natural x h := by simpa only [Matrix.map_mul] using! img_map_le j (k.natural x h)
  rank y h := by rw [Weak.Action.rk_map, ← k.rank y h, ← Weak.Action.rk_map j (fromCols _ (k.Z _)), fromCols_map]; rfl

theorem mem {ω : σ → Matrix ι ι K} {ω' : σ → Matrix γ γ K} (x : Matrix γ ι K) (h : ∀ s, x * (ω s).map od = (ω' s).map od * x) {v} (m : v ∈ Mx.img (k.Z ω)) :
    x.map T *ᵥ v ∈ Mx.img (k.Z ω') := k.natural x h ((Mx.img_mul ..).ge ⟨v, m, rfl⟩)

variable [DecidableEq β] {I : α → Type} {J : β → Type} [∀ i, Fintype (I i)] [∀ j, Fintype (J j)] (ω : ∀ j, σ → Matrix (J j) (J j) K)

theorem img_sum : Mx.img (k.Z fun s => blockDiagonal' (ω · s)) = Mx.img (blockDiagonal' fun j => k.Z (ω j)) := by
  classical
  have act {K : Type} [Ring K] (x : ∀ j, Matrix (J j) (J j) K) (v j a) : (blockDiagonal' x *ᵥ v) ⟨j, a⟩ = (x j *ᵥ (v ⟨j, ·⟩)) a := by
    simp only [mulVec, dotProduct, Fintype.sum_sigma]
    rw [Fintype.sum_eq_single j fun i n => by simp [blockDiagonal'_apply_ne _ _ _ n.symm]]; simp
  refine le_antisymm (fun v m => ?_) ?_
  · choose w e using fun j => k.mem (ω' := ω j) ((1 : Matrix (Σ j, J j) _ K).submatrix (Sigma.mk j) id) (fun s => by
      ext a ⟨i, b⟩; by_cases e : j = i
      · subst e; simp [mul_apply, one_apply]
      simp [mul_apply, one_apply, e, blockDiagonal'_apply_ne _ _ _ e]) m
    exact ⟨fun p => w p.1 p.2, funext fun p => (act ..).trans ((congrFun (e p.1) p.2).trans (by simp [mulVec, dotProduct, one_apply, apply_ite T]))⟩
  rintro _ ⟨v, rfl⟩
  refine Set.mem_of_eq_of_mem (funext fun ⟨i, a⟩ => ?_) (sum_mem (t := .univ) fun j _ => k.mem (ω := ω j) ((1 : Matrix (Σ j, J j) _ K).submatrix id (Sigma.mk j)) (fun s => ?_) ⟨(v ⟨j, ·⟩), rfl⟩)
  · rw [Finset.sum_apply, Fintype.sum_eq_single i fun j n => by simp [mulVec, dotProduct, one_apply, n.symm]]
    exact (act ..).trans (by simp [mulVec, dotProduct, one_apply, apply_ite T, Mx.lin])
  ext ⟨i, a⟩ b; by_cases e : i = j
  · subst e; simp [mul_apply, one_apply]
  simp [mul_apply, one_apply, e, blockDiagonal'_apply_ne _ _ _ e]

abbrev _root_.FormsAsCovers.Summit.Prime.Lift.tiles (x : ∀ i j, Matrix (J j) (I i) K) : Matrix (Σ j, J j) (Σ i, I i) K := .of fun p q => x q.1 p.1 p.2 q.2

theorem rank_matrix {V : Type*} [Category V] [Abelian V] [SemiLength V] {H : _ ⥤ V} (h : IsSylvester c) (l : Lifts H c) {ω' : ∀ i, σ → Matrix (I i) (I i) K}
    (f : ∀ i j, matrices (ω' i) ⟶ matrices (ω j)) (x : ∀ i j, Matrix (J j) (I i) K) (e : ∀ i j, Mod.lin (f i j) = Mx.lin (x i j)) :
    letI Z := k.Z fun s => blockDiagonal' (ω · s)
    Mx.rk (fromCols ((tiles x).map (T.comp od)) Z) = Mx.rk Z + RamanujanBound.rank (biproduct.matrix fun i j => H.map (f i j)) := by
  have := l.additive
  let q (j) := Mod.hom (matrices fun s => blockDiagonal' (ω · s)) (matrices (ω j)) (.funLeft _ K (Sigma.mk j)) fun s (v : _ → K) => funext fun a => by
    change (blockDiagonal' (ω · s) *ᵥ v) ⟨j, a⟩ = (ω j s *ᵥ (v ⟨j, ·⟩)) a
    simp only [mulVec, dotProduct, Fintype.sum_sigma]
    rw [Fintype.sum_eq_single j fun i n => by simp [blockDiagonal'_apply_ne _ _ _ n.symm]]; simp
  have onto (w : ∀ j, J j → K) : ∃ v, ∀ j, Mod.lin (q j) v = w j := ⟨fun p => w p.1 p.2, fun _ => rfl⟩
  have act (w : (Σ i, I i) → K) (j) : ∑ i, Mod.lin (f i j) (fun a => w ⟨i, a⟩) = Mod.lin (q j) (tiles x *ᵥ w) := by
    simp only [e]; exact funext fun a => (Finset.sum_apply ..).trans (Fintype.sum_sigma fun p => tiles x ⟨j, a⟩ p * w p).symm
  have mem (v) : v ∈ Mx.img (tiles x) ↔ ∃ w : ∀ i, I i → K, ∀ j, ∑ i, Mod.lin (f i j) (w i) = Mod.lin (q j) v :=
    ⟨fun ⟨w, e⟩ => ⟨_, fun j => (act w j).trans (congrArg _ e)⟩, fun ⟨w, e⟩ => ⟨fun p => w p.1 p.2, funext fun p => congrFun ((act (fun p => w p.1 p.2) p.1).symm.trans (e p.1)) p.2⟩⟩
  rw [k.rank _ fun s v m => (mem _).2 (((mem v).1 m).elim fun w p => ⟨fun i => Mod.op (matrices (ω' i)) s (w i), fun j => by
    rw [Mod.comm (q j), ← p, map_sum]; exact Finset.sum_congr rfl fun i _ => Mod.comm (f i j) ..⟩),
    corank_matrix h q onto f mem, corank_sum h q onto (U := ⊥) fun v => ⟨fun e _ => by rw [(Submodule.mem_bot _).1 e, map_zero], fun e => funext fun p => congrFun (e p.1) p.2⟩,
    add_sub_assoc, ← l.rank, ← rank_comp_mono _ (H.mapBiproduct _).hom, ← rank_epi_comp (H.mapBiproduct fun i => matrices (ω' i)).inv]
  refine congrArg (_ + RamanujanBound.rank ·) (biproduct.hom_ext' _ _ fun i => biproduct.hom_ext _ _ fun j => ?_)
  simp [Functor.mapBiproduct_hom, Functor.mapBiproduct_inv, ← H.map_comp]
  exact (biproduct.lift_π (fun k => H.map (f i k)) j).symm

end Kernels

end FormsAsCovers.Summit.Prime.Lift

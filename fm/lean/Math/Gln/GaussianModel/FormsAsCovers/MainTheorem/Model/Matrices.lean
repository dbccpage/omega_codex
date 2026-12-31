import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Algebra
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Hull

noncomputable section
namespace FormsAsCovers.Summit.Model
open CategoryTheory GaussianFoundations.Laurent QuaternionForms RamanujanBound Matrix Tests Tests.Filtration Finset
open scoped ENNReal

variable {P A K K' α β : Type} [Ring A] [OpField K] [OpField K'] {S : Tests.Space P} {d : ℕ} {F : Tests.Filtration S d A} {H : S.Convex} {n : S.under H → ℕ}
  {a b c g : S.under H} {s t : A} [Fintype α] [Fintype β] {M N : GrMod (F.deg H) (ModuleCat.{0} Kᵐᵒᵖ)}

structure Matrices (F : Tests.Filtration S d A) (K : Type) [OpField K] (n : S.under H → ℕ) where
  act (a b : S.under H) : A → Matrix (Fin (n b)) (Fin (n a)) K
  add {a b : S.under H} {s t : A} : s ∈ F.sec ↑(b - a) → t ∈ F.sec ↑(b - a) → act a b (s + t) = act a b s + act a b t
  mul {a b c : S.under H} {s t : A} : s ∈ F.sec ↑(b - a) → t ∈ F.sec ↑(c - b) → act b c t * act a b s = act a c (t * s)

theorem exists_part (a b : S.under H) (x : F.Alg H) : ∃ s ∈ F.sec ↑(b - a), ∀ {R : Type} [Ring R] (M : GrMod (F.deg H) (ModuleCat.{0} R)),
    M.act a b x = M.act a b (F.of (b - a) s) := by
  induction x using DirectSum.Decomposition.inductionOn (F.deg H) with
  | zero => obtain ⟨s, m, e⟩ := exists_of (zero_mem (F.deg H (b - a))); exact ⟨s, m, fun _ => by rw [e]⟩
  | @homogeneous g x =>
    obtain rfl | ne := eq_or_ne g (b - a)
    · obtain ⟨s, m, e⟩ := exists_of x.2; exact ⟨s, m, fun _ => by rw [e]⟩
    · obtain ⟨s, m, e⟩ := exists_of (zero_mem (F.deg H (b - a))); exact ⟨s, m, fun M => by rw [e, map_zero, M.act_of_ne x.2 (mt eq_sub_of_add_eq ne)]⟩
  | add x y p q => obtain ⟨⟨s, m, e⟩, t, k, f⟩ := And.intro p q; exact ⟨_, add_mem m k, fun M => by rw [of_add m k, map_add, map_add, e, f]⟩

variable (M) in
def blockRank (a : α → S.under H) (b : β → S.under H) (x : β → α → F.Alg H) : ℝ := (Rk (block M a b x).range ⊥).toReal

namespace Matrices
variable (R : Matrices F K n)

theorem mul_one (m : s ∈ F.sec ↑(b - a)) : R.act a b s * R.act a a 1 = R.act a b s := by rw [R.mul (F.one_mem_sub a) m, _root_.mul_one]

theorem one_mul (m : s ∈ F.sec ↑(b - a)) : R.act b b 1 * R.act a b s = R.act a b s := by rw [R.mul m (F.one_mem_sub b), _root_.one_mul]

def blocks (a : α → S.under H) (b : β → S.under H) (x : β → α → F.Alg H) : Matrix (Σ j, Fin (n (b j))) (Σ i, Fin (n (a i))) K :=
  .of fun p q => R.act (a q.1) (b p.1) (exists_part (a q.1) (b p.1) (x p.1 q.1)).choose p.2 q.2

structure IsMatrixModel (M : GrMod (F.deg H) (ModuleCat.{0} Kᵐᵒᵖ)) (ι : ∀ a, M.obj a →ₗ[Kᵐᵒᵖ] Fin (n a) → K) : Prop where
  shows (a : S.under H) : Shows (ι a) (R.act a a 1)
  comm {a b : S.under H} {s : A} : s ∈ F.sec ↑(b - a) → ∀ v, R.act a b s *ᵥ ι a v = ι b (M.act a b (F.of (b - a) s) v)

theorem _root_.FormsAsCovers.Summit.Model.exists_matrices {ι : ∀ a, M.obj a →ₗ[Kᵐᵒᵖ] Fin (n a) → K} (z : ∀ a, Rk (ι a).ker ⊥ = 0) : ∃ R : Matrices F K n, R.IsMatrixModel M ι := by
  choose E h using fun a => exists_shows (z a)
  choose T r e using fun a b s => (h a).exists_matrix (ι b ∘ₗ (M.act a b (F.of (b - a) s)).hom)
  have eq {a b s} {B : Matrix _ _ K} (l : B * E a = B) (k : ∀ v, B *ᵥ ι a v = ι b (M.act a b (F.of (b - a) s) v)) : B = T a b s :=
    l.symm.trans (((h a).ext fun v => (k v).trans (e a b s v).symm).trans (r ..))
  refine ⟨⟨T, fun m k => (eq (by rw [Matrix.add_mul, r, r]) (by simp [add_mulVec, e, of_add m k])).symm,
    fun m k => eq (by rw [Matrix.mul_assoc, r]) (by simp [← mulVec_mulVec, e, ← act_of M m k])⟩, fun a => ?_, fun _ => e _ _ _⟩
  convert h a using 1
  exact (eq (h a).idem (by simp [(h a).fix, of_one, M.act_one])).symm

variable {R} in
theorem IsMatrixModel.rank {ι} (h : R.IsMatrixModel M ι) (a : α → S.under H) (b : β → S.under H) (x) : blockRank M a b x = Mx.rk (R.blocks a b x) := by
  classical
  let J {α : Type} (a : α → S.under H) : (∀ i, M.obj (a i)) →ₗ[Kᵐᵒᵖ] (Σ i, Fin (n (a i))) → K := .pi fun q => .proj q.2 ∘ₗ ι _ ∘ₗ .proj q.1
  have ker {α : Type} [Fintype α] (a : α → S.under H) : Rk (J a).ker ⊥ = 0 := by
    have := Rk.pi (fun i => (ι (a i)).ker) fun _ => ⊥
    simp only [(h.shows _).ker, sum_const_zero, Submodule.pi_univ_bot] at this
    exact le_zero_iff.1 (this.le.trans' (Rk.mono_left fun v z i _ => funext fun k => congrFun z ⟨i, k⟩))
  have mul {β : Type} (b : β → S.under H) (T : ∀ j i, Matrix (Fin (n (b j))) (Fin (n (a i))) K) (v : (Σ i, Fin (n (a i))) → K) (p : Σ j, Fin (n (b j))) :
      ((Matrix.of fun p q => T p.1 q.1 p.2 q.2) *ᵥ v) p = ∑ i, (T p.1 i *ᵥ fun k => v ⟨i, k⟩) p.2 := Fintype.sum_sigma _
  have diag v p : ((blockDiagonal' fun i => R.act (a i) (a i) 1) *ᵥ v) p = (R.act _ (a p.1) 1 *ᵥ fun k => v ⟨p.1, k⟩) p.2 :=
    (Fintype.sum_sigma _).trans ((Fintype.sum_eq_single p.1 fun i e => by simp [blockDiagonal'_apply, e.symm]).trans (by simp [blockDiagonal'_apply]; rfl))
  have s : Shows (J a) (blockDiagonal' fun i => R.act (a i) (a i) 1) := ⟨ker a, fun v => funext fun p => (diag _ p).trans (congrFun ((h.shows _).fix (v p.1)) p.2), by
    have := Rk.pi (fun i => Mx.img (R.act (a i) (a i) 1)) fun i => (ι (a i)).range
    simp only [(h.shows _).dense, sum_const_zero] at this
    refine le_zero_iff.1 (le_trans (Rk.mono ?_ ?_) ((Rk.comap_le (LinearEquiv.piCurry Kᵐᵒᵖ fun i (_ : Fin (n (a i))) => K).toLinearMap ..).trans this.le))
    · rintro _ ⟨v, rfl⟩ i -; exact ⟨fun k => v ⟨i, k⟩, funext fun k => (diag v ⟨i, k⟩).symm⟩
    · intro v m; choose w e using fun i => m i trivial; exact ⟨w, funext fun p => congrFun (e p.1) p.2⟩⟩
  rw [blockRank, s.rank (ker b) (A := R.blocks a b x) (mulVec_ext fun v => funext fun p => ?_) fun v => funext fun p => ?_, ENNReal.toReal_ofReal (Mx.rk_nonneg _)]
  · rw [← mulVec_mulVec]
    refine (mul b (fun j i => R.act _ _ (exists_part (a i) (b j) (x j i)).choose) ..).trans (.trans (sum_congr rfl fun i _ => ?_)
      (mul b (fun j i => R.act _ _ (exists_part (a i) (b j) (x j i)).choose) ..).symm)
    simp only [diag]; exact congrFun ((mulVec_mulVec ..).trans (congrArg (· *ᵥ _) (R.mul_one (exists_part ..).choose_spec.1))) _
  · refine (mul b (fun j i => R.act _ _ (exists_part (a i) (b j) (x j i)).choose) ..).trans (show _ = ι _ (block M a b x v p.1) p.2 from ?_)
    rw [block_apply, map_sum, Finset.sum_apply]
    exact sum_congr rfl fun i _ => have k := (exists_part (a i) (b p.1) (x p.1 i)).choose_spec; congrFun ((h.comm k.1 (v i)).trans (by rw [← k.2])) _

abbrev module [F.IsWhole] : GrMod (F.deg H) (ModuleCat.{0} Kᵐᵒᵖ) := .mk' (fun a => .of _ (Mx.img (R.act a a 1)))
  (fun a b x m => ModuleCat.ofHom ((Mx.lin (R.act a b (F.value x))).restrict fun v _ => ⟨R.act a b (F.value x) *ᵥ v, by simp [R.one_mul (value_mem m)]⟩))
  (fun _ _ _ _ p q => by ext : 3; simp [R.add (value_mem p) (value_mem q), add_mulVec]; rfl)
  (fun a _ => by ext ⟨_, v, rfl⟩ : 3; simp [R.mul_one (F.one_mem_sub a)])
  fun _ _ _ _ _ p q _ => by
    ext v : 3; exact (congrArg (· *ᵥ v.1) ((congrArg _ (map_mul ..)).trans (R.mul (value_mem p) (value_mem q)).symm)).trans (mulVec_mulVec ..).symm

theorem of_module [F.IsWhole] : R.IsMatrixModel R.module fun _ => Submodule.subtype _ where
  shows a := ⟨by simp, by rintro ⟨_, v, rfl⟩; simp [R.mul_one (F.one_mem_sub a)], by simp⟩
  comm m v := by rw [GrMod.mk'_act (of_mem ..)]; exact congrArg (R.act _ _ · *ᵥ v.1) (value_of m).symm

instance [F.IsWhole] (a) : IsLat K (R.module.obj a) := IsLat.of_fg (Mx.fg_img _)

@[simps] def map (φ : K →ₙ+* K') : Matrices F K' n where
  act a b s := (R.act a b s).map φ
  add m k := by rw [R.add m k, Matrix.map_add _ (map_add φ)]
  mul m k := by rw [← R.mul m k, Matrix.map_mul]

end Matrices

theorem blockRank_unit (x) : blockRank M (fun _ : Unit => a) (fun _ : Unit => b) (fun _ _ => x) = (Rk (M.act a b x).hom.range ⊥).toReal := by
  rw [blockRank, ← Rk.map_eq (LinearEquiv.funUnique Unit Kᵐᵒᵖ (M.obj b)).injective, Submodule.map_bot, ← LinearMap.range_comp,
    ← (LinearEquiv.funUnique Unit Kᵐᵒᵖ (M.obj a)).range_comp (M.act a b x).hom]
  congr 3; exact LinearMap.ext fun _ => by simp

theorem blockRank_one : blockRank M (fun _ : Unit => a) (fun _ : Unit => a) (fun _ _ => 1) = (elen (M.obj a)).toReal := by
  rw [blockRank_unit, M.act_one, ModuleCat.hom_id, LinearMap.range_id]; rfl

variable (M) in
def fault (g : S.under H) : ℝ := letI a (T : Finset (Fin (d + 1))) := g + #T • (F.axes H).h
  ∑ T, (elen (M.obj (a T))).toReal - 2 * blockRank M a a fun U T => (Koszul.coef (F.axes H).cen U T).1

theorem fault_eq (fin : ∀ T : Finset (Fin (d + 1)), elen (M.obj (g + #T • (F.axes H).h)) ≠ ∞) : letI D := koszul (F.axes H) M (g + #· • (F.axes H).h)
    Rk D.ker D.range ≠ ∞ ∧ fault M g = (Rk D.ker D.range).toReal := by
  have e := (Rk.pi (fun T : Finset (Fin (d + 1)) => (⊤ : Submodule Kᵐᵒᵖ (M.obj (g + #T • (F.axes H).h)))) fun _ => ⊥).symm
  rw [Submodule.pi_top, Submodule.pi_univ_bot, ← Rk.range_add_ker (koszul (F.axes H) M _),
    ← Rk.add_of_le (X := LinearMap.ker _) (LinearMap.range_le_ker_iff.2 (LinearMap.ext koszul_koszul)) bot_le] at e
  have k := e ▸ ENNReal.sum_ne_top.2 fun T _ => fin T
  have l := ENNReal.add_ne_top.1 k; have m := ENNReal.add_ne_top.1 l.2
  rw [fault, ← ENNReal.toReal_sum fun T _ => fin T]
  refine ⟨m.1, (congrArg (·.toReal - _) e).trans ?_⟩
  simp only [ENNReal.toReal_add l.1 l.2, ENNReal.toReal_add m.1 m.2, blockRank]; ring

theorem IsExactAt.fault (h : IsExactAt (F.axes H) M g) (fin : ∀ a, elen (M.obj a) ≠ ∞) : fault M g = 0 := by
  simp [(fault_eq fun _ => fin _).2, Function.Exact.linearMap_ker_eq h]

theorem saturated_range {V W : Type} [AddCommGroup V] [Module Kᵐᵒᵖ V] [IsLat K V] [AddCommGroup W] [Module Kᵐᵒᵖ W] [IsLat K W] (f : V →ₗ[Kᵐᵒᵖ] W) : Saturated f.range :=
  sup_bot_eq f.range ▸ Saturated.sup_of_field saturated_bot (Submodule.fg_range f)

theorem isExactAt_of_fault [∀ a, IsLat K (M.obj a)] (h : fault M g = 0) : IsExactAt (F.axes H) M g := by
  obtain ⟨f, e⟩ := fault_eq (M := M) (g := g) fun _ => Rk_ne_top Module.Finite.fg_top _
  exact LinearMap.exact_iff.2 (le_antisymm (saturated_range _ (by simpa [h, ENNReal.toReal_eq_zero_iff, f] using e.symm))
    (LinearMap.range_le_ker_iff.2 (LinearMap.ext koszul_koszul)))

theorem good_of_fault [∀ a, IsLat K (M.obj a)] (h : ∀ g : S.under H, g.1 ∈ S.Convex → fault M g = 0) (c : g.1 ∈ S.Convex) : (F.axes H).Good M g := by
  simpa using good_iff_exact.2 (fun n => isExactAt_of_fault (h (g + n • (F.axes H).h) (S.Convex.add_mem c (nsmul_mem H.2 n)))) 0

theorem isExactAt_of_good {R : Type} [Ring R] {M : GrMod (F.deg H) (ModuleCat.{0} R)} {𝔸 : Axes (F.deg H) d} (p : 𝔸.h.1 ∈ S.Convex)
    (h : ∀ g : S.under H, g.1 ∈ S.Convex → 𝔸.Good M g) (c : g.1 ∈ S.Convex) : IsExactAt 𝔸 M g := by
  simpa using good_iff_exact.1 (fun n => h (g + n • 𝔸.h) (S.Convex.add_mem c (nsmul_mem p n))) 0

end FormsAsCovers.Summit.Model

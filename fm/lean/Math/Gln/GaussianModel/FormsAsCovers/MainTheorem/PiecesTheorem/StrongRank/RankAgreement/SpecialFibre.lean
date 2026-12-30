import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.Cells.Charts
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.WeakModuleSubquotients

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Strong
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand RamanujanBound Matrix Generic Tests.Filtration
open Grand.Limit (Divisors)
open scoped ENNReal
local notation "Cvx" => Grand.Limit.IsConvex
variable {K₀ K α β : Type} [OpField K₀] [OpField K] [Fintype α] [Fintype β] {𝓡 : Subring K₀} {k : α → ℕ} {l : β → ℕ}

abbrev power (N : Submodule Kᵐᵒᵖ K) (α : Type) : Submodule Kᵐᵒᵖ (α → K) := .pi .univ fun _ => N

variable (𝓡) in
def Splits : Prop := ∀ {n : ℕ} (W : Submodule K₀ᵐᵒᵖ (Fin n → K₀)), ∃ E : Matrix (Fin n) (Fin n) 𝓡, E * E = E ∧ Mx.img (E.map 𝓡.subtype) = Rk.closure W

variable (𝓡 K) in
structure Rep where
  ψ : 𝓡 →+* K
  (bot top : Submodule Kᵐᵒᵖ K)
  le : bot ≤ top
  keeps (x : 𝓡) {v : K} : (v ∈ bot → ψ x * v ∈ bot) ∧ (v ∈ top → ψ x * v ∈ top)

def big (S : ∀ j i, Matrix (Fin (l j)) (Fin (k i)) K) : (∀ i, Fin (k i) → K) →ₗ[Kᵐᵒᵖ] ∀ j, Fin (l j) → K := .pi fun j => ∑ i, Mx.lin (S j i) ∘ₗ .proj i

theorem big_apply (S : ∀ j i, Matrix (Fin (l j)) (Fin (k i)) K) (v j) : big S v j = ∑ i, S j i *ᵥ v i := by simp [big]

namespace Rep
variable (ρ : Rep K 𝓡) {n : ℕ}

variable (𝓡) in
abbrev generic : Rep K₀ 𝓡 := ⟨𝓡.subtype, ⊥, ⊤, bot_le, by simp +contextual⟩

def rank (M : Matrix β α 𝓡) : ℝ≥0∞ := Rk ((power ρ.top α).map (Mx.lin (M.map ρ.ψ))) (power ρ.bot β)

omit [Fintype β] in
theorem mem_bot (M : Matrix β α 𝓡) {v} (m : v ∈ power ρ.bot α) : M.map ρ.ψ *ᵥ v ∈ power ρ.bot β := fun _ _ => ρ.bot.sum_mem fun i _ => (ρ.keeps _).1 (m i trivial)

omit [Fintype β] in
theorem mem_top (M : Matrix β α 𝓡) {v} (m : v ∈ power ρ.top α) : M.map ρ.ψ *ᵥ v ∈ power ρ.top β := fun _ _ => ρ.top.sum_mem fun i _ => (ρ.keeps _).2 (m i trivial)

def fixed (E : Matrix (Fin n) (Fin n) 𝓡) : Submodule Kᵐᵒᵖ (Fin n → K) := power ρ.top _ ⊓ (power ρ.bot _).comap (Mx.lin ((1 - E).map ρ.ψ))

theorem mem_fixed {E : Matrix (Fin n) (Fin n) 𝓡} {v} : v ∈ ρ.fixed E ↔ v ∈ power ρ.top _ ∧ (1 - E).map ρ.ψ *ᵥ v ∈ power ρ.bot _ := .rfl

theorem map_fixed {m} {S : Matrix (Fin m) (Fin n) 𝓡} {E F v} (e : (1 - F : Matrix (Fin m) (Fin m) 𝓡) * S * E = 0) (h : v ∈ ρ.fixed E) : S.map ρ.ψ *ᵥ v ∈ ρ.fixed F :=
  ρ.mem_fixed.2 ⟨ρ.mem_top S h.1, by
    have := ρ.mem_bot ((1 - F) * S) (ρ.mem_fixed.1 h).2
    rw [mulVec_mulVec, ← Matrix.map_mul] at this ⊢; rwa [Matrix.mul_sub, e, sub_zero, Matrix.mul_one] at this⟩

theorem self_fixed {E : Matrix (Fin n) (Fin n) 𝓡} {v} (e : E * E = E) (h : v ∈ power ρ.top _) : E.map ρ.ψ *ᵥ v ∈ ρ.fixed E :=
  ρ.mem_fixed.2 ⟨ρ.mem_top E h, by rw [mulVec_mulVec, ← Matrix.map_mul, one_sub_mul, e]; simp⟩

theorem Rk_big (S : ∀ j i, Matrix (Fin (l j)) (Fin (k i)) 𝓡) {E : ∀ i, Matrix (Fin (k i)) (Fin (k i)) 𝓡} (F : ∀ j, Matrix (Fin (l j)) (Fin (l j)) 𝓡)
    {U : ∀ i, Submodule Kᵐᵒᵖ (Fin (k i) → K)} (x : ∀ i, U i ≤ ρ.fixed (E i)) (y : ∀ i, ∀ v ∈ power ρ.top _, (E i).map ρ.ψ *ᵥ v ∈ U i) :
    Rk (.pi .univ U) ((Submodule.pi .univ (ρ.fixed <| F ·)).comap (big fun j i => (S j i).map ρ.ψ)) =
      ρ.rank (.of fun (p : Σ j, Fin (l j)) (q : Σ i, Fin (k i)) => ((1 - F p.1) * S p.1 q.1 * E q.1 : Matrix (Fin (l p.1)) (Fin (k q.1)) 𝓡) p.2 q.2) := by
  let f : ((Σ i, Fin (k i)) → K) →ₗ[Kᵐᵒᵖ] ∀ i, Fin (k i) → K := .pi fun i => Mx.lin ((E i).map ρ.ψ) ∘ₗ .funLeft _ _ fun j => ⟨i, j⟩
  generalize e : (Submodule.pi .univ (ρ.fixed <| F ·)).comap (big fun j i => (S j i).map ρ.ψ) = W
  have mem {v : ∀ i, Fin (k i) → K} (m : ∀ i, v i ∈ power ρ.top _) : v ∈ W ↔ ∀ j, ∑ i, ((1 - F j) * S j i).map ρ.ψ *ᵥ v i ∈ power ρ.bot _ := by
    simp only [Matrix.map_mul, ← mulVec_mulVec, ← mulVec_sum]
    rw [← e, Submodule.mem_comap, Submodule.mem_pi]
    exact forall_congr' fun j => by rw [big_apply, mem_fixed, and_iff_right (sum_mem fun i _ => ρ.mem_top _ (m i)), imp_iff_right (Set.mem_univ j)]
  trans Rk ((power ρ.top _).map f) W
  · refine le_antisymm ((Rk.mono_left fun v m => ?_).trans (Rk.sup_self ..).le) (Rk.mono_left (Submodule.map_le_iff_le_comap.2 fun v m i _ => y i _ fun _ _ => m _ trivial))
    replace m (i) := ρ.mem_fixed.1 (x i (m i trivial))
    exact Submodule.mem_sup.2 ⟨_, ⟨fun q => v q.1 q.2, fun q _ => (m q.1).1 q.2 trivial, rfl⟩, _, (mem fun i => ρ.mem_top (1 - E i) (m i).1).2 fun j =>
      sum_mem fun i _ => ρ.mem_bot _ (m i).2, funext fun i => show (E i).map ρ.ψ *ᵥ v i + (1 - E i).map ρ.ψ *ᵥ v i = _ by rw [← add_mulVec, ← Matrix.map_add _ ρ.ψ.map_add]; simp⟩
  rw [rank, Rk.map_left, Rk.map_left]
  refine (Rk.self_inf ..).symm.trans (.trans ?_ (Rk.self_inf ..))
  refine congrArg _ (Submodule.ext fun v => and_congr_right fun m => (mem (v := f v) fun i => ρ.mem_top (E i) (v := (v ⟨i, ·⟩)) fun j _ => m ⟨i, j⟩ trivial).trans ?_)
  have this (j) : ∑ i, ((1 - F j) * S j i).map ρ.ψ *ᵥ f v i = ∑ i, ((1 - F j) * S j i * E i).map ρ.ψ *ᵥ (v ⟨i, ·⟩) :=
    Finset.sum_congr rfl fun i _ => by rw [Matrix.map_mul (M := E i), ← mulVec_mulVec]; rfl
  simp only [this]; simp [-Matrix.map_mul, mulVec, dotProduct, Fintype.sum_sigma, Sigma.forall]

end Rep

variable {P : Type} [Divisors P] {d : ℕ} {𝕏 : Model P d} {𝕐 : 𝕏.Over} {H : (convex P).Convex} {n : Deg H → ℕ} {a b : Deg H}

variable (𝕐 𝓡 n) in
abbrev Acts := ∀ a b : Deg H, 𝕐.Ring → Matrix (Fin (n b)) (Fin (n a)) 𝓡

variable (S : Acts 𝓡 𝕐 n)

structure Chart (ψ : 𝓡 →+* K) (M : GrMod (𝕐.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)) where
  ι {a : Deg H} : Cvx a.1 → M.obj a →ₗ[Kᵐᵒᵖ] Fin (n a) → K
  inj {a : Deg H} (p : Cvx a.1) : Function.Injective (ι p)
  comm {a b : Deg H} (p : Cvx a.1) (q : Cvx b.1) {x} : x ∈ 𝕐.all.deg H (b - a) → ∀ v, ι q ((M.act a b x).hom v) = (S a b (𝕐.all.value x)).map ψ *ᵥ ι p v

variable {S}

theorem Chart.Rk_eq {ψ : 𝓡 →+* K} {M} (J : Chart S ψ M) {a : α → Deg H} {b : β → Deg H} (p : ∀ i, Cvx (a i).1) (q : ∀ j, Cvx (b j).1) {s : α → β → _}
    (m : ∀ i j, s i j ∈ 𝕐.all.deg H (b j - a i)) (U : ∀ i, Submodule Kᵐᵒᵖ (M.obj (a i))) (W : ∀ j, Submodule Kᵐᵒᵖ (Fin (n (b j)) → K)) :
    Rk ((Submodule.pi .univ U).map (Generic.matrix M a b s)) (.pi .univ fun j => (W j).comap (J.ι (q j))) =
      Rk (.pi .univ fun i => (U i).map (J.ι (p i))) ((Submodule.pi .univ W).comap (big fun j i => (S (a i) (b j) (𝕐.all.value (s i j))).map ψ)) := by
  rw [show Submodule.pi .univ (fun i => (U i).map (J.ι (p i))) = (Submodule.pi .univ U).map (.piMap fun i => J.ι (p i)) from
    SetLike.coe_injective (Set.piMap_image_univ_pi ..).symm, Rk.map_left, Rk.map_left]
  exact congrArg _ (Submodule.ext fun v => by simp [Generic.matrix, big_apply, fun i j => J.comm (p i) (q j) (m i j)])

variable {M : GrMod (𝕐.all.deg H) (ModuleCat.{0} K₀ᵐᵒᵖ)} (splits : Splits 𝓡) (J : Chart S 𝓡.subtype M) {X Y : Generic.Part M}

def Chart.proj (X : Generic.Part M) (p : Cvx a.1) := (splits ((X.row a).map (J.ι p))).choose

theorem Chart.proj_spec (X : Generic.Part M) (p : Cvx a.1) :
    J.proj splits X p * J.proj splits X p = J.proj splits X p ∧ Mx.img ((J.proj splits X p).map 𝓡.subtype) = Rk.closure ((X.row a).map (J.ι p)) := (splits _).choose_spec

theorem Chart.mul_proj {m} {T : Matrix (Fin m) (Fin (n a)) 𝓡} (p : Cvx a.1) : T * J.proj splits X p = 0 ↔ ∀ v ∈ X.row a, T.map 𝓡.subtype *ᵥ J.ι p v = 0 := by
  refine .trans (b := Mx.img ((J.proj splits X p).map 𝓡.subtype) ≤ (Mx.lin (T.map 𝓡.subtype)).ker) ?_ ?_
  · rw [← (Matrix.map_injective 𝓡.subtype_injective).eq_iff, Matrix.map_mul, ext_iff_mulVec]
    exact Iff.trans (forall_congr' fun v => by simp [-Subring.coe_subtype]) Set.range_subset_iff.symm
  rw [(J.proj_spec splits X p).2]
  exact ⟨fun l v m => l (Rk.le_closure _ ⟨v, m, rfl⟩), fun l => 
    (saturated_bot.comap (Mx.lin (T.map 𝓡.subtype))) (le_zero_iff.1 ((Rk.anti_right (Submodule.map_le_iff_le_comap.2 l)).trans (Rk.closure_self _).le))⟩

theorem Chart.keeps {T : Matrix (Fin (n b)) (Fin (n a)) 𝓡} (p : Cvx a.1) (q : Cvx b.1) (h : ∀ v ∈ X.row a, ∃ w ∈ Y.row b, J.ι q w = T.map 𝓡.subtype *ᵥ J.ι p v) :
    (1 - J.proj splits Y q) * T * J.proj splits X p = 0 := (J.mul_proj splits p).2 fun v m => by
  obtain ⟨w, i, e⟩ := h v m
  rw [Matrix.map_mul, ← mulVec_mulVec, ← e]; exact (J.mul_proj splits q).1 (by rw [one_sub_mul, (J.proj_spec splits Y q).1, sub_self]) w i

variable (ρ : Rep K 𝓡) {V : GrMod (𝕐.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} (I : Chart S ρ.ψ V)

def Chart.special (X : Generic.Part M) : Generic.Part V where
  row a := ⨅ (b : Deg H) (q : Cvx b.1) (x ∈ 𝕐.all.deg H (b - a)), (ρ.fixed (J.proj splits X q)).comap (I.ι q ∘ₗ (V.act a b x).hom)
  keeps a b x m v l := by
    simp only [Submodule.mem_comap, Submodule.mem_iInf] at l ⊢
    exact fun c q y k => by have := l c q _ (mul_mem_sub m k); rwa [act_comp V m] at this

local notation "𝐬" => Chart.special splits J ρ I

theorem Chart.row_special (p : Cvx a.1) : (𝐬 X).row a = (ρ.fixed (J.proj splits X p)).comap (I.ι p) := Submodule.ext fun v => by
  simp only [special, Submodule.mem_comap, Submodule.mem_iInf, LinearMap.comp_apply]
  exact ⟨fun h => by simpa using h a p 1 (by rw [sub_self]; exact SetLike.one_mem_graded _), fun h b q x m =>
    I.comm p q m v ▸ ρ.map_fixed (J.keeps splits p q fun v i => ⟨_, X.keeps m i, J.comm p q m v⟩) h⟩

theorem Chart.special_mono (l : X ≤ Y) : 𝐬 X ≤ 𝐬 Y := fun _ => iInf₂_mono fun b q => iInf₂_mono fun _ _ => Submodule.comap_mono fun v m => by
  simpa using ρ.map_fixed (J.keeps splits (T := 1) q q fun v i => ⟨v, l b i, by simp [-Subring.coe_subtype]⟩) m

theorem Chart.mem_special {x} {W : Matrix (Fin (n a)) (Fin (n b)) 𝓡} (p : Cvx a.1) (q : Cvx b.1) (m : x ∈ 𝕐.all.deg H (b - a)) (inv : W * S a b (𝕐.all.value x) = S a a 1)
    (onto : X.row b ≤ (X.row a).map (M.act a b x).hom) {v} (h : (V.act a b x).hom v ∈ (𝐬 X).row b) : v ∈ (𝐬 X).row a := by
  have back {K : Type} [OpField K] {ψ : 𝓡 →+* K} {M} (J : Chart S ψ M) (v) : J.ι p v = W.map ψ *ᵥ J.ι q ((M.act a b x).hom v) := by
    rw [J.comm p q m, mulVec_mulVec, ← Matrix.map_mul, inv]; simpa using J.comm p p (x := 1) (by rw [sub_self]; exact SetLike.one_mem_graded _) v
  rw [J.row_special splits ρ I q] at h; rw [J.row_special splits ρ I p, Submodule.mem_comap, back I]
  exact ρ.map_fixed (J.keeps splits q p (X := X) (Y := X) fun _ i => let ⟨w, m, e⟩ := onto i; ⟨w, m, e ▸ back J w⟩) h

def Chart.IsFull {ψ : 𝓡 →+* K} (I : Chart S ψ V) : Prop := ∀ {a : Deg H} (p : Cvx a.1) v, (S a a 1).map ψ *ᵥ v ∈ (I.ι p).range

theorem Chart.fixed_eq (X : Generic.Part M) (p : Cvx a.1) : (Rep.generic 𝓡).fixed (J.proj splits X p) = Rk.closure ((X.row a).map (J.ι p)) := by
  obtain ⟨idem, img⟩ := J.proj_spec splits X p
  rw [← img]; generalize J.proj splits X p = E at idem
  exact le_antisymm (fun v h => ⟨v, funext fun i => (sub_eq_zero.1 (by simpa [Matrix.map_sub, sub_mulVec] using ((Rep.mem_fixed _).1 h).2 i trivial)).symm⟩)
    (by rintro _ ⟨v, rfl⟩; exact (Rep.generic 𝓡).self_fixed (v := v) idem fun _ _ => trivial)

theorem Chart.one_proj (X : Generic.Part M) (p : Cvx a.1) : J.proj splits X p = S a a 1 * J.proj splits X p := by
  rw [← sub_eq_zero, ← one_sub_mul, J.mul_proj]
  exact fun v _ => by simpa [Matrix.map_sub, sub_mulVec, sub_eq_zero] using J.comm p p (x := 1) (by rw [sub_self]; exact SetLike.one_mem_graded _) v

theorem pi_null {A : α → Type} [∀ i, AddCommGroup (A i)] [∀ i, Module Kᵐᵒᵖ (A i)] (U W : ∀ i, Submodule Kᵐᵒᵖ (A i)) (le : ∀ i, W i ≤ U i) (h : ∀ i, Rk (U i) (W i) = 0) (Z) :
    Rk (.pi .univ W) Z = Rk (.pi .univ U) Z ∧ Rk Z (.pi .univ W) = Rk Z (.pi .univ U) := by
  have null : Rk (.pi .univ U) (.pi .univ W) = 0 := by classical rw [Rk.pi]; simp [h]
  replace le := Submodule.pi_mono (s := .univ) fun i _ => le i
  exact ⟨(Rk.mono_left le).antisymm (by simpa only [null, zero_add] using Rk.triangle (.pi .univ U) (.pi .univ W) Z),
    (Rk.anti_right le).antisymm' (by simpa only [null, add_zero] using Rk.triangle Z (.pi .univ U) (.pi .univ W))⟩

theorem Chart.rank_eq (Y X : Generic.Part M) {a : α → Deg H} {b : β → Deg H} (p : ∀ i, Cvx (a i).1) (q : ∀ j, Cvx (b j).1) {s : α → β → _}
    (m : ∀ i j, s i j ∈ 𝕐.all.deg H (b j - a i)) {E : ∀ i, Matrix (Fin (n (a i))) (Fin (n (a i))) 𝓡} {F : ∀ j, Matrix (Fin (n (b j))) (Fin (n (b j))) 𝓡} (idem : ∀ i, E i * E i = E i)
    (y : ∀ i, (Rep.generic 𝓡).fixed (E i) = Rk.closure ((Y.row (a i)).map (J.ι (p i)))) (x : ∀ j, (Rep.generic 𝓡).fixed (F j) = Rk.closure ((X.row (b j)).map (J.ι (q j)))) :
    Rk (Generic.matrix (Y.mod X) a b s).range ⊥ = (Rep.generic 𝓡).rank (.of fun (u : Σ j, Fin (n (b j))) (v : Σ i, Fin (n (a i))) =>
      ((1 - F u.1) * S (a v.1) (b u.1) (𝕐.all.value (s v.1 u.1)) * E v.1 : Matrix (Fin (n (b u.1))) (Fin (n (a v.1))) 𝓡) u.2 v.2) := by
  refine .trans ?_ ((Rep.generic 𝓡).Rk_big (fun j i => S (a i) (b j) (𝕐.all.value (s i j))) (E := E) F (fun _ => le_rfl) fun i _ => Rep.self_fixed _ (idem i))
  simp only [x, y]
  rw [rank_mod Y X a b m, (pi_null (fun j => (Rk.closure ((X.row (b j)).map (J.ι (q j)))).comap (J.ι (q j))) (X.row <| b ·)
    (fun j => Submodule.map_le_iff_le_comap.1 (Rk.le_closure _)) (fun j => ?_) _).2, J.Rk_eq p q m]
  · exact (pi_null (fun i => Rk.closure ((Y.row (a i)).map (J.ι (p i)))) _ (fun _ => Rk.le_closure _) (fun _ => Rk.closure_self _) _).1
  rw [← Rk.map_eq (J.inj (q j))]; exact le_zero_iff.1 ((Rk.mono_left (Submodule.map_comap_le ..)).trans (Rk.closure_self _).le)

def Sim {k : ℕ} (E F : Matrix (Fin k) (Fin k) K₀) : Prop := E * F = F ∧ F * E = E

def IsTame (𝓣 : Subring K₀) (T : Matrix β α K₀) : Prop := ∃ (U : Matrix β β 𝓣) (V : Matrix α α 𝓣) (W : Matrix β α 𝓣),
  U.map 𝓣.subtype * T * V.map 𝓣.subtype = W.map 𝓣.subtype ∧ Mx.rk T ≤ Mx.rk (W.map 𝓣.subtype)

def Chart.IsTame (𝓣 : Subring K₀) (X : Generic.Part M) : Prop := ∀ ⦃a : Deg H⦄ (p : Cvx a.1),
  ∃ E : Matrix (Fin (n a)) (Fin (n a)) 𝓣, Sim (E.map 𝓣.subtype) ((J.proj splits X p).map 𝓡.subtype)

variable (S) in
def Acts.IsTame (𝓣 : Subring K₀) : Prop := ∀ ⦃a b : Deg H⦄ ⦃s⦄, Cvx a.1 → Cvx b.1 → s ∈ 𝕐.all.sec ↑(b - a) → ∀ i j, (S a b s i j).1 ∈ 𝓣

abbrev joined {R : Type} (T : ∀ j i, Matrix (Fin (l j)) (Fin (k i)) R) : Matrix (Σ j, Fin (l j)) (Σ i, Fin (k i)) R := .of fun p q => T p.1 q.1 p.2 q.2

omit [Fintype α] [Fintype β] in
theorem map_joined (T : ∀ j i, Matrix (Fin (l j)) (Fin (k i)) 𝓡) (E : ∀ i, Matrix (Fin (k i)) (Fin (k i)) 𝓡) (F : ∀ j, Matrix (Fin (l j)) (Fin (l j)) 𝓡) :
    (joined fun j i => (1 - F j) * T j i * E i).map 𝓡.subtype = joined fun j i => (1 - (F j).map 𝓡.subtype) * (T j i).map 𝓡.subtype * (E i).map 𝓡.subtype := by
  change joined (fun j i => ((1 - F j) * T j i * E i).map 𝓡.subtype) = _; simp [-Subring.coe_subtype, Matrix.map_sub]

theorem isTame_blocks {𝓣 : Subring K₀} (T : ∀ j i, Matrix (Fin (l j)) (Fin (k i)) 𝓣) {E : ∀ i, Matrix (Fin (k i)) (Fin (k i)) K₀} {F : ∀ j, Matrix (Fin (l j)) (Fin (l j)) K₀}
    {E' : ∀ i, Matrix (Fin (k i)) (Fin (k i)) 𝓣} {F' : ∀ j, Matrix (Fin (l j)) (Fin (l j)) 𝓣}
    (x : ∀ i, Sim ((E' i).map 𝓣.subtype) (E i)) (y : ∀ j, Sim ((F' j).map 𝓣.subtype) (F j)) :
    IsTame 𝓣 (joined fun j i => (1 - F j) * (T j i).map 𝓣.subtype * E i) := by
  classical
  have mul (U : ∀ j, Matrix (Fin (l j)) (Fin (l j)) K₀) (T : ∀ j i, Matrix (Fin (l j)) (Fin (k i)) K₀) (V : ∀ i, Matrix (Fin (k i)) (Fin (k i)) K₀) :
      blockDiagonal' U * joined (k := k) (l := l) T * blockDiagonal' V = joined fun j i => U j * T j i * V i := Matrix.ext fun ⟨j, r⟩ ⟨i, c⟩ => by
    rw [mul_apply, Fintype.sum_sigma, Fintype.sum_eq_single i fun _ n => by simp [blockDiagonal'_apply_ne _ _ _ n]]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [mul_apply, Fintype.sum_sigma, Fintype.sum_eq_single j fun _ n => by simp [blockDiagonal'_apply_ne _ _ _ n.symm]]; simp [mul_apply]
  have e : (joined fun j i => (1 - F' j) * T j i * E' i).map 𝓣.subtype = joined fun j i => (1 - (F' j).map 𝓣.subtype) * (T j i).map 𝓣.subtype * (E' i).map 𝓣.subtype := map_joined ..
  have cut {j i} {F G : Matrix (Fin (l j)) (Fin (l j)) K₀} {E D : Matrix (Fin (k i)) (Fin (k i)) K₀} (T : Matrix (Fin (l j)) (Fin (k i)) K₀) (x : G * F = F) (y : E * D = D) :
      (1 - G) * ((1 - F) * T * E) * D = (1 - G) * T * D := by simp only [Matrix.mul_assoc, y]; rw [← Matrix.mul_assoc, mul_one_sub, one_sub_mul G, x, sub_self, sub_zero]
  refine ⟨blockDiagonal' (1 - F' ·), blockDiagonal' E', _, .trans ?_ e.symm,
    le_of_eq_of_le (congrArg _ ?_) ((Mx.rk_mul_le_left _ (blockDiagonal' E)).trans (Mx.rk_mul_le_right (blockDiagonal' (1 - F ·)) _))⟩
  · simp only [blockDiagonal'_map _ _ 𝓣.subtype.map_zero, mul, Matrix.map_sub _ 𝓣.subtype.map_sub, Matrix.map_one _ 𝓣.subtype.map_zero 𝓣.subtype.map_one]
    exact congrArg joined (funext₂ fun j i => cut ((T j i).map 𝓣.subtype) (y j).1 (x i).2)
  simp only [e, mul]; exact congrArg joined (funext₂ fun j i => (cut ((T j i).map 𝓣.subtype) (y j).2 (x i).1).symm)

theorem Chart.exists_matrix (Y X : Generic.Part M) {a : α → Deg H} {b : β → Deg H} (p : ∀ i, Cvx (a i).1) (q : ∀ j, Cvx (b j).1) {s : α → β → _}
    (m : ∀ i j, s i j ∈ 𝕐.all.deg H (b j - a i)) : ∃ T : Matrix (Σ j, Fin (n (b j))) (Σ i, Fin (n (a i))) 𝓡,
      (Rk (Generic.matrix (Y.mod X) a b s).range ⊥ = (Rep.generic 𝓡).rank T ∧ ∀ {𝓣}, S.IsTame 𝓣 → J.IsTame splits 𝓣 Y → J.IsTame splits 𝓣 X → Strong.IsTame 𝓣 (T.map 𝓡.subtype)) ∧
      ∀ {K : Type} [OpField K] (ρ : Rep K 𝓡) {V} (I : Chart S ρ.ψ V), I.IsFull →
        Rk (Generic.matrix ((J.special splits ρ I Y).mod (J.special splits ρ I X)) a b s).range ⊥ = ρ.rank T := by
  have key {K : Type} [OpField K] (ρ : Rep K 𝓡) (U) :=
    ρ.Rk_big (fun j i => S (a i) (b j) (𝕐.all.value (s i j))) (E := fun i => J.proj splits Y (p i)) (fun j => J.proj splits X (q j)) (U := U)
  refine ⟨_, ⟨J.rank_eq Y X p q m (fun i => (J.proj_spec splits Y (p i)).1) (fun i => J.fixed_eq splits Y (p i)) fun j => J.fixed_eq splits X (q j), fun {𝓣} t y x => ?_⟩,
    fun ρ V I full => ?_⟩
  · exact (congrArg (Strong.IsTame 𝓣) (map_joined (fun j i => S (a i) (b j) (𝕐.all.value (s i j))) (fun i => J.proj splits Y (p i)) fun j => J.proj splits X (q j))).mpr
      (isTame_blocks (fun j i => .of fun r c => ⟨_, t (p i) (q j) (value_mem (m i j)) r c⟩) (fun i => (y (p i)).choose_spec) fun j => (x (q j)).choose_spec)
  rw [rank_mod _ _ a b m]
  simp only [fun i => J.row_special splits ρ I (X := Y) (p i), fun j => J.row_special splits ρ I (X := X) (q j)]
  rw [I.Rk_eq p q m]
  refine key ρ _ (fun _ => Submodule.map_comap_le ..) fun i v h => ?_
  rw [Submodule.map_comap_eq]
  exact Submodule.mem_inf.2 ⟨by rw [J.one_proj, Matrix.map_mul, ← mulVec_mulVec]; exact full (p i) _, ρ.self_fixed (J.proj_spec splits Y (p i)).1 h⟩

end FormsAsCovers.Summit.Prime.Strong

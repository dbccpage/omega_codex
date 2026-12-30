import Gln.GaussianModel.SteinbergForms.Cycles.Splitting.SplittingFormula

noncomputable section
namespace SteinbergForms.Cycle.Split
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Finset
seal Finset.inf Finset.sup

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {m n n' n'' : Type} [Fintype m] [Finite n] [Finite n'] [Finite n''] {U : Set Site} {D T B C : Ω.Sub Unit}
  {X R : Ω.Sub n} {X' R' : Ω.Sub n'} {f : Ω.Map n n'} {k : ℕ}
set_option linter.unusedSectionVars false

variable (n) in
@[simps] def Cx.left (X : Cx m) : Cx (m × n) :=
  ⟨X.d.left n, (X.deg ·.1), fun v => by ext; simp, fun H v p h => by rw [Mat.left_app]; exact X.along H _ _ fun x e => h (x, p.2) e⟩

def kernel (f : Ω.Map n n') (X R : Ω.Sub n) (R' : Ω.Sub n') (T B : Ω.Sub Unit) : ℝ := exc (X ⊓ T.pow n ⊓ f.preimage (R' ⊔ B.pow n')) (R ⊔ B.pow n)

theorem kernel_eq (t : Indep f.graph T) (x : Indep X T) (b : Indep f.graph B) (l : f.image X ≤ X') (r : f.image R ≤ R') :
    kernel f X R R' T B = exc (X ⊓ T.pow n) (R ⊔ B.pow n) + exc (X' ⊓ T.pow n') (R' ⊔ B.pow n' ⊔ f.image X ⊓ T.pow n') - exc (X' ⊓ T.pow n') (R' ⊔ B.pow n') := by
  rw [kernel, excess_inf_eq_sub₃ (Lin.Map.image_le_iff.1 ((f.image_sup ..).trans_le (sup_le_sup r (by simpa using (image_pow_le b ⊤).trans inf_le_right)))),
    excess_eq_rank_sub_rank_inf₂ _ (f.preimage _), ← excess_image_eq_rank_sub, image_inf_pow t x]
  simp only [exc, sup_comm _ (f.image X ⊓ _), ← sup_assoc, sup_eq_right.2 (inf_le_inf_right (T.pow n') l)]; ring

variable (Ω) in
structure Stage where
  m : Type
  [fintype : Fintype m]
  cx : Cx m
  (top bot : m → Ω.Sub Unit)

attribute [instance] Stage.fintype

namespace Stage
variable (σ : Stage Ω)

def termTop (X : Ω.Sub n) : Ω.Sub (σ.m × n) := .pi fun x => X ⊓ (σ.top x).pow n
def termBot (D : Ω.Sub Unit) (R : Ω.Sub n) : Ω.Sub (σ.m × n) := .pi fun x => R ⊔ (D ⊔ σ.bot x).pow n
def coh (D : Ω.Sub Unit) (X R : Ω.Sub n) (k : ℕ) : ℝ := (σ.cx.left n).coh (σ.termTop X) (σ.termBot D R) (· < k)

variable (D X R X' R' f) in
def Acts : Prop := ∀ x, (∀ y ∈ X ⊓ (σ.top x).pow n, f y ∈ X' ⊓ (σ.top x).pow n') ∧ ∀ y ∈ R ⊔ (D ⊔ σ.bot x).pow n, f y ∈ R' ⊔ (D ⊔ σ.bot x).pow n'

variable {σ}

theorem Acts.of (o : ∀ x, On Uᶜ (σ.top x) ∧ On Uᶜ (σ.bot x)) (u : On U f.graph) (d : Indep f.graph D) (x : ∀ y ∈ X, f y ∈ X') (r : ∀ y ∈ R, f y ∈ R') :
    σ.Acts D X R X' R' f := fun i => ⟨fun y h => ⟨x y h.1, apply_mem_pow (On.indep_compl u (o i).1) h.2⟩,
  fun _ => Cx.map_mem_sup (f := AddMonoidHomClass.toAddMonoidHom f) (r _) (apply_mem_pow (d.sup_right (On.indep_compl u (o i).2)))⟩

theorem Acts.right_mem_termTop (h : σ.Acts D X R X' R' f) (v) (m : v ∈ σ.termTop X) : f.right _ v ∈ σ.termTop X' := Lin.Sub.mem_pi.2 fun x => by simpa using (h x).1 _ (Lin.Sub.mem_pi.1 m x)
theorem Acts.right_mem_termBot (h : σ.Acts D X R X' R' f) (v) (m : v ∈ σ.termBot D R) : f.right _ v ∈ σ.termBot D R' := Lin.Sub.mem_pi.2 fun x => by simpa using (h x).2 _ (Lin.Sub.mem_pi.1 m x)

variable (σ f) in
theorem isMap : (σ.cx.left n).IsMap (σ.cx.left n') (f.right _) := by
  classical
  refine ⟨fun v => funext fun p => by
    simpa [σ.cx.d.app_pi] using congrFun (σ.cx.d.app_natural (AddMonoidHomClass.toAddMonoidHom f) (fun x a => v (x, a)) p.1) p.2, fun P v => funext fun p => ?_⟩
  by_cases h : P (σ.cx.deg p.1) <;> simp [Cx.degreeProjection_app, h]

theorem Acts.through {g} (h : σ.Acts D X R X' R' f) (l : σ.Acts D X' R' X R g) (k) : Nearly (σ.coh D X' R' k) fun v =>
    v ∈ σ.termTop X ⊓ (σ.cx.left n).only (· < k) ⊓ (σ.termBot D R).comap (σ.cx.left n).d → g.right _ (f.right _ v) ∈ σ.termBot D R ⊔ (σ.termTop X).map (σ.cx.left n).d :=
  (Cx.nearly_through _ _ _ (σ.isMap f) (σ.isMap g).d h.right_mem_termTop h.right_mem_termBot l.right_mem_termTop l.right_mem_termBot _).mono fun _ p m => p m.1.1 ((Cx.mem_only _).1 m.1.2) m.2

theorem coh_le {I : Type} [Fintype I] {f : I → Ω.Map n n'} {g : I → Ω.Map n' n} (h : ∀ i, σ.Acts D X R X' R' (f i)) (l : ∀ i, σ.Acts D X' R' X R (g i))
    (e : ∀ y ∈ X, y - ∑ i, g i (f i y) ∈ R) : σ.coh D X R k ≤ Fintype.card I * σ.coh D X' R' k := (Nearly.all fun i => (h i).through (l i) k).excess_le_of_nearly fun v m p =>
  mem_of_eq (add_mem (inl (x := v - ∑ i, (g i).right _ ((f i).right _ v)) <| Lin.Sub.mem_pi.2 fun x => inl (mem_of_eq (e _ (Lin.Sub.mem_pi.1 m.1.1 x).1) (by ext; simp)))
    (sum_mem (t := univ) fun i _ => p i m)) (sub_add_cancel ..).symm

theorem coh_prod : σ.coh D (X.prod X') (R.prod R') k ≤ σ.coh D X R k + σ.coh D X' R' k := by
  have acts {a b : Type} [Finite a] [Finite b] (f : Mat a b) {X R X' R'} (x : ∀ y ∈ X, f.app y ∈ X') (r : ∀ y ∈ R, f.app y ∈ R') : σ.Acts D X R X' R' (.ofMat f) :=
    have k {T : Ω.Sub Unit} {y} := apply_mem_pow (x := y) (Class.HasMap.ofMat (P := Apart T) f)
    fun _ => ⟨fun y h => ⟨x y h.1, k h.2⟩, fun _ => Cx.map_mem_sup (r _) k⟩
  exact (((acts .fst (by simp +contextual) (by simp +contextual)).through (acts .inl (by simp) (by simp)) k).and
    ((acts .snd (by simp) (by simp)).through (acts .inr (by simp) (by simp)) k)).excess_le_of_nearly fun v m p =>
      mem_of_eq (add_mem (p.1 m) (p.2 m)) (by ext ⟨_, _ | _⟩ <;> simp)

theorem coh_unit {X R : Ω.Sub Unit} : σ.coh D X R k = σ.cx.coh (Cube.sum (X ⊓ σ.top ·)) (Cube.sum fun x => R ⊔ (D ⊔ σ.bot x)) (· < k) := by
  classical
  have a : (σ.cx.left Unit).IsMap σ.cx (.ofMat (L := Ω) (.pull (·, ()))) := ⟨by simp, fun _ _ => by ext; simp [Cx.degreeProjection_app]⟩
  have b : σ.cx.IsMap (σ.cx.left Unit) (.ofMat (L := Ω) (.pull Prod.fst)) := ⟨by simp, fun _ _ => by ext; simp [Cx.degreeProjection_app]⟩
  refine le_antisymm ((Cx.nearly_through _ _ (A := σ.termTop X) (B := σ.termBot D R) _ a b.d ?_ ?_ ?_ ?_ _).excess_le_of_nearly fun v m p => by
    simpa using p m.1.1 ((Cx.mem_only _).1 m.1.2) m.2) ((Cx.nearly_through _ _ (A := Cube.sum (X ⊓ σ.top ·)) (B := Cube.sum fun x => R ⊔ (D ⊔ σ.bot x)) _ b a.d
      ?_ ?_ ?_ ?_ _).excess_le_of_nearly fun v m p => by simpa using p m.1.1 ((Cx.mem_only _).1 m.1.2) m.2) <;> simp [termTop, termBot]

variable (mono : Along σ.cx.d fun x y => σ.top x ≤ σ.top y ∧ σ.bot x ≤ σ.bot y)
include mono

theorem isSub {A : σ.m → Ω.Sub n} (h : ∀ x y, σ.top x ≤ σ.top y ∧ σ.bot x ≤ σ.bot y → A x ≤ A y) : (σ.cx.left n).IsSub (.pi A) := by
  classical
  refine ⟨fun {v} m => Lin.Sub.mem_pi.2 fun y => ?_, fun P v m => Lin.Sub.mem_pi.2 fun x => by by_cases e : P (σ.cx.deg x) <;> simp [Cx.degreeProjection_app, e, Lin.Sub.mem_pi.1 m]⟩
  simpa [σ.cx.d.app_pi] using mono (A y).group (fun x a => v (x, a)) y fun x l => h x y l (Lin.Sub.mem_pi.1 m x)

theorem coh_succ_le (h : σ.Acts D X R X' R' f) : σ.coh D X R (k + 1) ≤ σ.coh D X' R' (k + 1) +
    (σ.cx.left n').coh (σ.termTop X') (σ.termBot D R' ⊔ (f.right _).image (σ.termTop X)) (· < k) + ∑ x, kernel f X R R' (σ.top x) (D ⊔ σ.bot x) := by
  refine (Cx.coh_kernel _ _ (σ.isMap f) h.right_mem_termTop h.right_mem_termBot (isSub mono fun _ _ l => inf_le_inf_left _ (pow_mono' l.1)) (isSub mono fun _ _ l => inf_le_inf_left _ (pow_mono' l.1))
    (isSub mono fun _ _ l => sup_le_sup_left (pow_mono' (sup_le_sup_left l.2 _)) _)).trans (add_le_add (by simp [coh]) ?_)
  exact (Nearly.sum univ fun x _ => (nearly_subset_quotRank _ _).comp (.ofMat (.pull (x, ·)))).excess_le_of_nearly (by simp +contextual [termTop, termBot])

theorem coh_succ_le' (h : σ.Acts D X R X' R' f)
    (plain : ∀ x, (σ.top x).pow n' ⊓ (R' ⊔ f.image X ⊔ (D ⊔ σ.bot x).pow n') ≤ R' ⊔ (D ⊔ σ.bot x).pow n' ⊔ f.image (X ⊓ (σ.top x).pow n)) :
    σ.coh D X R (k + 1) ≤ σ.coh D X' R' (k + 1) + σ.coh D X' (R' ⊔ f.image X) k + ∑ x, kernel f X R R' (σ.top x) (D ⊔ σ.bot x) := by
  have := Fintype.ofFinite n'
  refine (coh_succ_le mono h).trans (add_le_add (add_le_add le_rfl (Cx.coh_congr _ (isSub mono fun _ _ l => inf_le_inf_left _ (pow_mono' l.1)) ?_)) le_rfl)
  simp only [termTop, termBot, Lin.Map.right, Lin.Map.image_pi, ← Lin.Sub.pi_sup, ← Lin.Sub.pi_inf]
  exact congrArg _ (funext fun x => le_antisymm (inf_le_inf_left _ ((sup_right_comm ..).trans_le (by gcongr; simp)))
    (le_inf inf_le_left ((inf_le_inf_right _ inf_le_right).trans (plain x))))

end Stage
end SteinbergForms.Cycle.Split

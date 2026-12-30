import Gln.GaussianModel.Varieties.Heart.Translation.LocalOperatorAction
import Gln.GaussianModel.Varieties.Heart.Translation.ThickPoint

noncomputable section
namespace GaussianVarieties.Heart
open RamanujanBound RamanujanBound.Variety GaussianCohomology Jets Submodule MulOpposite GaussianFoundations.Laurent Marked
open Fintype (card)
open scoped TensorProduct
variable {X : Variety Qbar} {S : Blocks} [e : Embedded X S] {R V W J α N : Type} [OpField R] [Algebra Qbar R] [Fintype α] [Fintype N]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] {δ : ℝ}

structure Close (δ : ℝ) (A B : Submodule R V) : Prop where
  le : exc A B ≤ δ
  ge : exc B A ≤ δ

theorem Close.mono {A B : Submodule R V} (h : Close δ A B) {δ'} (l : δ ≤ δ') : Close δ' A B := ⟨h.1.trans l, h.2.trans l⟩

theorem Close.inf {A B : Submodule R V} [FinDim R A] [FinDim R B] (h : Close δ A B) (C) : Close δ (A ⊓ C) (B ⊓ C) :=
  have le (A B : Submodule R V) [FinDim R A] : exc (A ⊓ C) (B ⊓ C) ≤ exc A B := 
    (excess_anti_of_mem (A := A ⊓ C) (B := B) (B' := B ⊓ C) fun _ m k => ⟨k, m.2⟩).trans (excess_mono₄ inf_le_left le_rfl)
  ⟨(le ..).trans h.1, (le ..).trans h.2⟩

theorem close_val {x : Marked R R J V} {y : Marked R R J W} [FinDim R x.top] [FinDim R y.top] {g} (lin : x.Linear y g) (inj : Function.Injective g) {s : Finset J}
    (h : ∀ j ∈ s.insertNone, Close δ ((x.part j).map g) (y.part j)) {T : Marked.Formula J R α} (u : T.conds.Uses s) :
    Close ((card T.β + T.conds.ncard) * ((s.card + 1) * δ)) ((x.val T).map (g.compLeft α)) (y.val T) := by
  let z : Marked R R J W := ⟨y.act, x.top.map g, (x.mark · |>.map g), by rintro c _ ⟨v, m, rfl⟩; exact ⟨_, x.act_top c m, lin c v⟩,
    by rintro c _ _ ⟨v, m, rfl⟩; exact ⟨_, x.act_mark c m, lin c v⟩⟩
  have : FinDim R z.top := inferInstanceAs (FinDim R (x.top.map g))
  have part : ∀ j, (x.part j).map g = z.part j := Option.rec rfl fun _ => Submodule.map_inf g inj
  have cond (j v) : g v ∈ z.cond j ↔ v ∈ x.cond j := by cases j <;> simp [z, inj.eq_iff, map_eq_zero_iff g inj]
  have sol : (x.sol T.conds).map (g.compLeft _) = z.sol T.conds := by
    rw [← map_comap_eq_self (f := g.compLeft _) (q := z.sol _) (inf_le_left.trans ((map_rows g _).ge.trans LinearMap.map_le_range))]
    refine congrArg _ (Submodule.ext fun v => ?_)
    simp only [mem_comap, mem_sol, ← cond, ← lin.form]
    exact and_congr_left' (by simp [z, inj.eq_iff])
  rw [val, ← map_comp, show g.compLeft α ∘ₗ x.mat T.out = y.mat T.out ∘ₗ g.compLeft _ from LinearMap.ext fun _ => funext fun _ => (lin.form _).symm, map_comp, sol]
  have le (z y : Marked R R J W) [FinDim R z.top] [FinDim R y.top] (l : z.Linear y .id) (h : ∀ j ∈ s.insertNone, exc (z.part j) (y.part j) ≤ δ) :
      exc (z.sol T.conds) (y.sol T.conds) ≤ (card T.β + T.conds.ncard) * ((s.card + 1) * δ) := by
    refine (congrArg (exc · _) (map_id _)).ge.trans ((l.exc_sol_le_card_mul_loss u).trans ?_)
    gcongr; simpa [Marked.loss] using Finset.sum_le_card_nsmul _ _ _ h
  simp only [part] at h
  exact ⟨excess_map_le₄.trans (le z y (fun _ _ => rfl) (h · · |>.1)), excess_map_le₄.trans (le y z (fun _ _ => rfl) (h · · |>.2))⟩

theorem val_pi (x : Marked R R J V) (T : Marked.Formula J R α) : (x.pi N).val T = (rows N (x.val T)).map (flipRows R V N α).toLinearMap := by
  have cond (j) : (x.pi N).cond j = rows N (x.cond j) := by cases j <;> simp
  have : (x.pi N).sol T.conds = (rows N (x.sol T.conds)).map (flipRows R V N _).toLinearMap := by
    ext v
    have this (f i) : (x.pi N).form f v i = x.form f (v · i) := by simp [form_apply]
    simp only [mem_map_equiv, mem_pi, mem_sol, cond, this]
    exact ⟨fun h i t => ⟨(h.1 · i t), (h.2 · · i t)⟩, fun h => ⟨fun a i t => (h i t).1 a, fun c m i t => (h i t).2 c m⟩⟩
  simp only [val, this, ← map_rows, ← map_comp]
  congr 1; refine LinearMap.ext fun _ => ?_; ext; simp [form_apply, Marked.mat]

variable {ε : R →ₐ[Qbar] R} (K : Kernel X ε) (L : Layers X) (u : S.ι → ℕ) {k : ℕ} {j : S.ι → ℕ} {g : X.G}

def Kernel.markedOn (g : X.G) : Marked R R S.Spot (K.ι → L.N → Forms X R) := ⟨(K.probe L).act.comp Algebra.TensorProduct.includeLeftRingHom.op, (K.probe L).deg g,
  fun p => rows _ (rows _ ((markIdeal X u p).baseChange R)), fun _ _ => (K.probe L).mem (forms_tmul _ (by simpa using X.one_mem)), fun _ _ _ m i t l _ => widen_mul (m i t l t) _⟩

instance : FinDim R (K.markedOn L u g).top := inferInstanceAs (FinDim R ((K.probe L).deg g))

def orders (p : S.Spot) (i : S.ι) : ℕ := ⌈((p.2 i).1 : ℝ) * u i⌉₊

variable (X R) in
def vanishing (p : Option S.Spot) (j : S.ι → ℕ) (g : X.G) : Submodule R (Forms X R) :=
  forms X R g ⊓ ⨅ q ∈ p, ⨅ _ : ∀ i, 0 < orders u q i, widen R (ball X (q.1 · |>.1) (orders u q + j))

instance (p) : FinDim R (vanishing X R u p j g) := finDim_of_le inf_le_left

variable (X R) in
structure Steady (s : Finset S.Spot) (j : S.ι → ℕ) (g : X.G) (d : ℕ) (δ : ℝ) : Prop where
  sat (p : S.Spot) (k : ℕ) : forms X R (g + k • e.step) ⊓ (markIdeal X u p).baseChange R = vanishing X R u p 0 (g + k • e.step)
  dim : ∀ p ∈ s.insertNone, ∀ k ≤ d, rdim R (vanishing X R u p 0 (g + k • e.step)) ≤ rdim R (vanishing X R u p j g) + δ

variable {K L u} (σ : Spread R L k j)

variable (α) in
def Spread.all (ι : Type) : (L.N → α → ι → Forms X R) →ₗ[R] α → ι → L.N → Forms X R := (σ.on ι).compLeft α ∘ₗ (flipRows R _ L.N α).toLinearMap

theorem Spread.on_inj (ι) : Function.Injective (σ.on ι) := σ.inj.comp_left.comp (flipRows ..).injective

theorem Spread.all_inj (ι) : Function.Injective (σ.all α ι) := (σ.on_inj ι).comp_left.comp (flipRows ..).injective

theorem Spread.close {s d} (h : Steady X R u s j (K.b + g) d δ) (le : ∀ i, k + L.ht i ≤ d) {T : Marked.Formula S.Spot R α} (uses : T.conds.Uses s) :
    Close ((card T.β + T.conds.ncard) * ((s.card + 1) * (card K.ι * (card L.N * δ))))
      ((rows L.N ((K.marked u g).val T)).map (σ.all α _)) ((K.markedOn L u (g + k • e.step)).val T) := by
  rw [all, map_comp, ← val_pi]
  refine close_val (fun c v => funext₂ fun p i => (congrFun (σ.inner (odd ε c.unop ⊗ₜ 1) (v · p)) i).trans ?_) (σ.on_inj _) (fun p m => ?_) uses
  · simp [Probe.move_act, Probe.mat_apply, Matrix.one_apply, TensorProduct.tmul_ite]; rfl
  let A (j) := rows L.N (vanishing X R u p j (K.b + g))
  let B := Submodule.pi .univ fun i => vanishing X R u p 0 (K.b + g + (k + L.ht i) • e.step)
  have a : (A j).map σ.J ≤ (A 0).map σ.J := map_mono <| pi_mono fun _ _ => inf_le_inf_left _ <| iInf₂_mono fun _ _ => iInf_mono fun _ =>
    baseChange_mono _ (iSup_mono (α := Ideal _) fun _ => Ideal.pow_le_pow_right (by simp))
  have b : (A j).map σ.J ≤ B := map_le_iff_le_comap.2 fun v m i t => ⟨(congrArg (forms X R) (by dsimp only; module)).le (σ.mem (m · · |>.1) i t), by
    have z := fun i => (m i trivial).2
    simp only [SetLike.mem_coe, mem_iInf, add_zero] at z ⊢
    exact fun q k l => σ.ball (fun i _ => z i q k l) i t⟩
  have dim (j) : rdim R ((A j).map σ.J) = card L.N * rdim R (vanishing X R u p j (K.b + g)) := by
    rw [realDim_map_eq₂ fun _ _ => (map_eq_zero_iff _ σ.inj).1, rdim_submodule_pi_eq_sum]; simp
  have close : Close (card K.ι * (card L.N * δ)) (rows K.ι ((A 0).map σ.J)) (rows K.ι B) := by
    constructor <;> rw [excess_pi₂] <;> gcongr
    · have := h.dim p m 0 (by simp)
      rw [zero_smul, add_zero] at this
      grw [← b, excess_of_ge₃ a, dim, dim, this]; linarith
    · grw [← a, excess_of_ge₃ b, dim, rdim_submodule_pi_eq_sum, Finset.sum_le_sum fun i _ => h.dim p m _ (le i)]; simp [mul_add]
  have part (k : ℕ) (f) : f ∈ vanishing X R u p 0 (K.b + g + k • e.step) ↔ f ∈ forms X R (K.b + g + k • e.step) ∧ ∀ q ∈ p, f ∈ (markIdeal X u q).baseChange R := by
    cases p; simp [vanishing]; simp [← h.sat]
  have zero (v) : (L.inner R).mat K.d (σ.on _ v) = 0 ↔ ∀ i, (Probe.self X R).mat K.d (v i) = 0 := by
    rw [show (L.inner R).mat K.d (σ.on _ v) = σ.on _ fun i => (Probe.self X R).mat K.d (v i) from funext fun q => by
      simp [on, Probe.mat_apply, ← σ.inner, ← map_sum σ.J, Finset.sum_fn, flipRows], map_eq_zero_iff _ (σ.on_inj _)]; exact funext_iff
  convert close.inf ((L.inner R).mat K.d).ker
  · rw [← map_rows, show rows K.ι (A 0) = (rows L.N (rows K.ι (vanishing X R u p 0 (K.b + g)))).map (flipRows R _ _ _).toLinearMap by ext; simpa [A] using forall_comm,
      ← map_comp, map_inf_eq_map_inf_comap]
    refine congrArg _ (Submodule.ext fun v => .trans ?_ (and_congr_right' (zero v).symm))
    replace part := part 0
    rw [zero_smul, add_zero] at part
    cases p <;> simp [part, Kernel.marked, Kernel.plain, forall_and, and_right_comm]
  ext v
  simp only [mem_inf, B, mem_pi, part]
  cases p <;> simp [Kernel.markedOn, Kernel.probe, Probe.move_deg, forall_and, add_smul, add_assoc, and_right_comm]

end GaussianVarieties.Heart

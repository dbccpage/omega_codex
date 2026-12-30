import Gln.Reciprocity.FontaineMazur.LinearSystem.Constants.Module
import Gln.Reciprocity.FontaineMazur.LinearSystem.Basic

noncomputable section

open Discrete Filter MetricLattice ValuedModule Matrix
open Fintype (card)

namespace FontaineMazurTheory.System.Constants

variable {α β ι κ : Type} [Fintype α] [AddCommGroup α] [Fintype β] [AddCommGroup β] [Fintype ι] [Fintype κ]

namespace Amplification

variable {M N : RankModule ℚ} (A : Amplification M N) (p : Slot α) (S T : M.Sub (α × ι))

theorem up_inf : A.up p (S ⊓ T) = A.up p S ⊓ A.up p T := by
  classical
  simpa only [blocks_one, Sub.infComap_one] using A.up_infComap p S 1 T

theorem up_sup : A.up p (S ⊔ T) = A.up p S ⊔ A.up p T := by
  classical
  simpa only [blocks_one, Sub.mapSup_one] using A.up_mapSup p S 1 T

theorem up_bot : A.up p (⊥ : M.Sub (α × ι)) = ⊥ :=
  (eq_of_le_of_val_le bot_le (by simp [A.val_up])).symm

theorem up_top : A.up p (⊤ : M.Sub (α × ι)) = ⊤ := eq_of_le_of_val_le le_top (by simp [A.val_up])

def latticeHom : BoundedLatticeHom (M.Sub (α × ι)) (N.Sub ι) where
  toFun := A.up p
  map_sup' := A.up_sup p
  map_inf' := A.up_inf p
  map_top' := A.up_top p
  map_bot' := A.up_bot p

theorem dist_up : dist (A.up p S) (A.up p T) = dist S T / card α := by
  simp only [MetricLattice.dist_eq, ← up_inf, ← up_sup, val_up, sub_div]

variable {p S T} in
theorem up_inj : A.up p S = A.up p T ↔ S = T := by
  rw [← dist_eq_zero, dist_up]; simp

variable {p S T} in
theorem up_le_up : A.up p S ≤ A.up p T ↔ S ≤ T := by rw [← inf_eq_left, ← up_inf, up_inj, inf_eq_left]

theorem mem_up_iff {J : Type} [Fintype J] (u : J → ι → κ) {V : M.Sub (α × κ)}
    (h : ∀ x, x ∈ V ↔ ∀ j, (fun q => x (q.1, u j q.2)) ∈ S) (y) : y ∈ A.up p V ↔ ∀ j, y ∘ u j ∈ A.up p S := by
  have eq : V = Finset.univ.inf fun j => Sub.infComap ⊤ (blocks α (selectionMatrix ℚ (u j))) S := by
    ext x
    simp [h, Sub.mem_finset_inf, onTuples_blocks, onTuples_selectionMatrix]
  have : A.up p V = Finset.univ.inf fun j => A.up p (Sub.infComap ⊤ (blocks α (selectionMatrix ℚ (u j))) S) :=
    eq ▸ map_finset_inf (A.latticeHom p) ..
  simp [this, Sub.mem_finset_inf, up_infComap, up_top, onTuples_selectionMatrix]

@[elab_as_elim] theorem induction {P : N.Sub ι → Prop} (X) (closed : IsClosed {X | P X})
    (h : ∀ K S, P (A.up (.std K) S)) : P X :=
  (A.dense ι).induction (by rintro _ ⟨K, S, rfl⟩; exact h K S) closed X

theorem exists_extension (f : ℕ ↪ ℕ) (φ : M.toValuedModule.Hom M.toValuedModule) (ι : Type) [Fintype ι] :
    ∃ g : N.Sub ι → N.Sub ι, Continuous g ∧ ∀ {α : Type} [Fintype α] [AddCommGroup α] (p : Slot α) S,
      g (A.up p S) = A.up (p.map f) (φ.app S) := by
  have key {α β : Type} [Fintype α] [AddCommGroup α] [Fintype β] [AddCommGroup β] (p : Slot α) (q : Slot β)
      (S : M.Sub (α × ι)) (T) :
      dist (A.up (p.map f) (φ.app S)) (A.up (q.map f) (φ.app T)) = dist (A.up p S) (A.up q T) := by
    obtain ⟨K, r, s, rfl, rfl⟩ := p.exists_parts q
    simp only [Slot.map_part, A.up_part, A.dist_up, ← Summand.app_lift, φ.isometry_app.dist_eq]
  obtain ⟨g, lip, eq⟩ := DenseRange.exists_lipschitzWith_extension
    (a := fun x : Σ K, M.Sub (Pattern K × ι) => A.up (.std x.1) x.2)
    (b := fun x => A.up ((Slot.std x.1).map f) (φ.app x.2)) (C := 1)
    (Dense.mono (by rintro _ ⟨K, S, h⟩; exact ⟨⟨K, S⟩, h⟩) (A.dense ι)) fun x y => by simp [key]
  refine ⟨g, lip.continuous, fun p S => ?_⟩
  obtain ⟨K, r, rfl⟩ := p.eventually_part.exists
  simp only [Slot.map_part, A.up_part, ← Summand.app_lift]
  exact eq ⟨K, _⟩

theorem exists_hom (f : ℕ ↪ ℕ) (φ : M.toValuedModule.Hom M.toValuedModule) :
    ∃ ψ : N.toValuedModule.Hom N.toValuedModule, ∀ {α ι : Type} [Fintype α] [AddCommGroup α] [Fintype ι]
      (p : Slot α) (S : M.Sub (α × ι)), ψ.app (A.up p S) = A.up (p.map f) (φ.app S) := by
  choose g cont eq using A.exists_extension f φ
  have val_eq {ι : Type} [Fintype ι] (X : N.Sub ι) : val (g ι X) = val X :=
    A.induction X (isClosed_eq (continuous_val.comp (cont ι)) continuous_val) fun K S => by
      simp only [eq, val_up, val_hom_app]
  have infComap {ι κ : Type} [Fintype ι] [Fintype κ] (X : N.Sub ι) (t : Matrix κ ι ℚ) Y :
      g ι (X.infComap t Y) = (g ι X).infComap t (g κ Y) := by
    refine congrFun (Continuous.ext_on ((A.dense ι).prod (A.dense κ)) ((cont ι).comp (continuous_infComap t))
      ((continuous_infComap t).comp ((cont ι).prodMap (cont κ))) ?_) (X, Y)
    rintro ⟨X, Y⟩ ⟨⟨J, S, rfl : _ = X⟩, J', T, rfl : _ = Y⟩
    obtain ⟨K, r, s, hr, hs⟩ := (Slot.std J).exists_parts (.std J')
    rw [← hr, ← hs, up_part, up_part]
    simp only [Function.comp_apply, Prod.map_apply, ← up_infComap, eq, φ.app_infComap]
  exact ⟨{ app := g _, app_infComap := infComap, val_sub X Y := by rw [val_eq, val_eq] }, fun p S => eq _ p S⟩

end Amplification

variable {Λ : DepthSpace} {M : System Λ}

@[simp] def names : Move → ℕ ↪ ℕ
  | .rename f => f
  | .perm _ => .refl ℕ

theorem deg_lift (r : Summand α β) (δ : ι → Λ) {S : M.Sub (α × ι)} (h : M.FinDeg S) :
    M.deg (δ ∘ Prod.snd) (r.lift S) / card β = M.deg (δ ∘ Prod.snd) S / card α := by
  rw [← r.sum_div, Summand.lift, deg_pi _ _ fun _ => h]; rfl

theorem respectsTwists_blocks {t : Matrix κ ι ℚ} {δ : ι → Λ} {γ} (h : RespectsTwists t δ γ) :
    RespectsTwists (blocks α t) (δ ∘ Prod.snd) (γ ∘ Prod.snd) := fun k i ne => h k.2 i.2 (right_ne_zero_of_mul ne)

structure Amplifies (M N : System Λ) extends Amplification M.toRankModule N.toRankModule where
  act_up : ∀ {α ι : Type} [Fintype α] [AddCommGroup α] [Fintype ι] (m) (p : Slot α) (S : M.Sub (α × ι)),
    (N.act m).app (up p S) = up (p.map (names m)) ((M.act m).app S)
  finDeg_up : ∀ {α ι : Type} [Fintype α] [AddCommGroup α] [Fintype ι] (p : Slot α) {S : M.Sub (α × ι)},
    M.FinDeg S → N.FinDeg (up p S)
  deg_up : ∀ {α ι : Type} [Fintype α] [AddCommGroup α] [Fintype ι] (δ : ι → Λ) (p : Slot α) {S : M.Sub (α × ι)},
    M.FinDeg S → N.deg δ (up p S) = M.deg (δ ∘ Prod.snd) S / card α
  eventually_up : ∀ {ι : Type} [Fintype ι] {X : N.Sub ι}, N.FinDeg X →
    ∀ᶠ K in atTop, ∃ S, M.FinDeg S ∧ up (.std K) S = X

namespace Amplification

variable {N : RankModule ℚ} (A : Amplification M.toRankModule N)

def FinDeg (X : N.Sub ι) : Prop := ∀ᶠ K in atTop, ∃ S, M.FinDeg S ∧ A.up (.std K) S = X

theorem finDeg_up (p : Slot α) {S : M.Sub (α × ι)} (h : M.FinDeg S) : A.FinDeg (A.up p S) :=
  p.eventually_part.mono fun K ⟨r, hr⟩ => ⟨r.lift S, .pi fun _ => h, by rw [← up_part, hr]⟩

theorem exists_deg (δ : ι → Λ) (X : N.Sub ι) : ∃ d : ℝ, ∀ {α : Type} [Fintype α] [AddCommGroup α] (p : Slot α) {S},
    M.FinDeg S → A.up p S = X → d = M.deg (δ ∘ Prod.snd) S / card α := by
  by_cases h : A.FinDeg X
  · obtain ⟨J, T, hT, rfl⟩ := h.exists
    refine ⟨M.deg (δ ∘ Prod.snd) T / card (Pattern J), fun p S hS eq => ?_⟩
    obtain ⟨K, r, s, rfl, hs⟩ := p.exists_parts (.std J)
    rw [← hs, up_part, up_part, up_inj] at eq
    rw [← deg_lift r δ hS, eq, deg_lift s δ hT]
  · exact ⟨0, fun p S hS eq => (h (eq ▸ A.finDeg_up p hS)).elim⟩

def deg (δ : ι → Λ) (X : N.Sub ι) : ℝ := (A.exists_deg δ X).choose

theorem deg_up (δ : ι → Λ) (p : Slot α) {S : M.Sub (α × ι)} (h : M.FinDeg S) :
    A.deg δ (A.up p S) = M.deg (δ ∘ Prod.snd) S / card α := (A.exists_deg δ _).choose_spec p h rfl

def act (m : Move) : N.toValuedModule.Hom N.toValuedModule := (A.exists_hom (names m) (M.act m)).choose

theorem act_up (m) (p : Slot α) (S : M.Sub (α × ι)) :
    (A.act m).app (A.up p S) = A.up (p.map (names m)) ((M.act m).app S) :=
  (A.exists_hom (names m) (M.act m)).choose_spec p S

theorem laws : Move.Laws fun m (X : N.Sub ι) => (A.act m).app X := by
  refine ⟨fun X => ?_, fun f g X => ?_, fun X => ?_, fun g k X => ?_, fun f g X => ?_, fun g X => ?_⟩
  all_goals
    refine A.induction X (isClosed_eq (by fun_prop) (by fun_prop)) fun K S => ?_
    simp only [act_up, names, Slot.map_refl]
    try rw [Slot.map_map]
    rw [up_inj]
    have h := M.laws (Pattern K × ι)
  exacts [h.rename_refl _, h.rename_rename .., h.perm_one _, h.perm_perm .., h.rename_perm .., h.perm_odd ..]

def system : System Λ where
  toRankModule := N
  FinDeg := A.FinDeg
  deg := A.deg
  act := A.act
  laws _ _ := A.laws
  finDeg_closed := by
    refine ⟨fun ι _ => .of_forall fun K => ⟨⊥, .bot, A.up_bot _⟩, fun hX t _ hY => ?_, fun hX t _ hY => ?_⟩
    all_goals obtain ⟨K, ⟨S, hS, rfl⟩, T, hT, rfl⟩ := (Eventually.and hX hY).exists
    · rw [← up_mapSup]; exact A.finDeg_up _ (hS.mapSup _ hT)
    · rw [← up_infComap]; exact A.finDeg_up _ (hS.infComap _ hT)
  finDeg_top := .of_forall fun _ => ⟨⊤, .top, A.up_top _⟩
  finDeg_act m X h := by
    obtain ⟨K, S, hS, rfl⟩ := h.exists
    rw [act_up]; exact A.finDeg_up _ (hS.act m)
  deg_act m δ X h := by
    obtain ⟨K, S, hS, rfl⟩ := h.exists
    rw [act_up, deg_up _ _ _ (hS.act m), deg_up _ _ _ hS, M.deg_act _ _ hS]
  deg_bot δ := by rw [← A.up_bot (default : Slot Unit), deg_up _ _ _ .bot]; simp
  deg_add_const δ c X h := by
    obtain ⟨K, S, hS, rfl⟩ := h.exists
    rw [deg_up _ _ _ hS, deg_up _ _ _ hS, val_up, ← mul_div_assoc, ← add_div, ← M.deg_add_const _ _ hS]; rfl
  deg_add_le h X Y hX hY := by
    obtain ⟨K, ⟨S, hS, rfl⟩, T, hT, rfl⟩ := (hX.and hY).exists
    rw [← up_mapSup, ← up_infComap, deg_up _ _ _ hS, deg_up _ _ _ hT, deg_up _ _ _ (hS.mapSup _ hT),
      deg_up _ _ _ (hS.infComap _ hT), ← add_div, ← add_div]
    exact div_le_div_of_nonneg_right (M.deg_add_le (respectsTwists_blocks h) hS hT) (by positivity)
  deg_unit_nonpos h := by
    obtain ⟨K, S, hS, rfl⟩ := h.exists
    rw [deg_up _ _ _ hS]
    exact div_nonpos_of_nonpos_of_nonneg (deg_nonpos hS) (by positivity)

end Amplification

variable (M) in
theorem exists_amplifies : ∃ N, Nonempty (Amplifies M N) :=
  let ⟨_, ⟨A⟩⟩ := exists_amplification M.toRankModule
  ⟨A.system, ⟨A, A.act_up, A.finDeg_up, A.deg_up, id⟩⟩

end FontaineMazurTheory.System.Constants

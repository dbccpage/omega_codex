import Gln.Reciprocity.FontaineMazur.LinearSystem.Constants.IndexSummands
import Gln.Reciprocity.FontaineMazur.LinearSystem.Powers
import Gln.GaussianModel.AbcAndZeta.Foundations.RankModule.Completion

noncomputable section

open Discrete Filter MetricLattice ValuedModule Matrix
open Fintype (card)
open scoped Kronecker

namespace FontaineMazurTheory.System.Constants

variable {α β γ ι κ μ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype ι] [Fintype κ] [Fintype μ]
  {M N : RankModule ℚ}

open Classical in
def blocks (α : Type) : Matrix κ ι ℚ →ₗ[ℚ] Matrix (α × κ) (α × ι) ℚ where
  toFun t := (1 : Matrix α α ℚ) ⊗ₖ t
  map_add' _ _ := kronecker_add ..
  map_smul' _ _ := kronecker_smul ..

theorem blocks_eq [DecidableEq α] (t : Matrix κ ι ℚ) : blocks α t = (1 : Matrix α α ℚ) ⊗ₖ t := by
  change kroneckerMap _ _ _ = _
  congr!

theorem blocks_one [DecidableEq α] [DecidableEq ι] : blocks α (1 : Matrix ι ι ℚ) = 1 := by
  rw [blocks_eq, one_kronecker_one]

theorem blocks_mul (s : Matrix μ κ ℚ) (t : Matrix κ ι ℚ) : blocks α (s * t) = blocks α s * blocks α t := by
  classical
  simp only [blocks_eq, ← mul_kronecker_mul, Matrix.one_mul]

theorem onTuples_blocks {W : Type*} [AddCommGroup W] [Module ℚ W] (t : Matrix κ ι ℚ) (x : α × ι → W) :
    (blocks α t).onTuples W x = fun p => t.onTuples W (fun i => x (p.1, i)) p.2 := by
  classical
  exact funext fun p => by rw [blocks_eq, onTuples_one_kronecker]

variable [AddCommGroup α] [AddCommGroup β] [AddCommGroup γ]

namespace Summand

variable (r : Summand α β)

def Rest : Type := {c : β // r.get c = 0}

instance : Fintype r.Rest := Fintype.ofFinite {c : β // r.get c = 0}

def tiling (ι : Type) : (Σ _ : r.Rest, α × ι) ≃ β × ι where
  toFun p := (p.1.1 + r.put p.2.1, p.2.2)
  invFun p := ⟨⟨p.1 - r.put (r.get p.1), by simp⟩, r.get p.1, p.2⟩
  left_inv := fun ⟨⟨c, h⟩, a, i⟩ => Sigma.ext (Subtype.ext (by simp [h])) (by simp [h])
  right_inv p := by simp

theorem sum_div (x : ℝ) : (∑ _ : r.Rest, x) / card β = x / card α := by
  have : card r.Rest * card α = card β := by simpa using Fintype.card_congr (r.tiling Unit)
  rw [div_eq_div_iff (by positivity) (by positivity), ← this]
  simp; ring

def lift (S : M.Sub (α × ι)) : M.Sub (β × ι) := Sub.pi (r.tiling ι) fun _ => S

variable (S : M.Sub (α × ι))

theorem mem_lift {x} : x ∈ r.lift S ↔ ∀ c, r.get c = 0 → (fun p => x (c + r.put p.1, p.2)) ∈ S :=
  Sub.mem_pi.trans ⟨fun h c hc => h ⟨c, hc⟩, fun h c => h c.1 c.2⟩

theorem lift_lift (s : Summand β γ) : s.lift (r.lift S) = (r.trans s).lift S := by
  ext x
  simp only [mem_lift, trans_get, trans_put, map_add, ← add_assoc]
  refine ⟨fun h c hc => ?_, fun h c hc b hb => h _ (by simp [hc, hb])⟩
  simpa using h (c - s.put (s.get c)) (by simp) _ hc

theorem app_lift (φ : M.toValuedModule.Hom N.toValuedModule) : φ.app (r.lift S) = r.lift (φ.app S) :=
  φ.isLax.map_pi ..

theorem val_lift : val (r.lift S) / card β = val S / card α := by
  rw [← r.sum_div (val S)]
  exact congrArg (· / _) (RankModule.dim_pi ..)

theorem lift_infComap (t : Matrix κ ι ℚ) (T) :
    r.lift (S.infComap (blocks α t) T) = (r.lift S).infComap (blocks β t) (r.lift T) := by
  ext x
  simp only [mem_lift, Sub.mem_infComap, onTuples_blocks, imp_and, forall_and]

theorem lift_mapSup (t : Matrix κ ι ℚ) (T) :
    r.lift (S.mapSup (blocks α t) T) = (r.lift S).mapSup (blocks β t) (r.lift T) := by
  refine (eq_of_le_of_val_le (Sub.mapSup_le_iff.2 ⟨Sub.mem_hom.2 fun x hx => ?_, ?_⟩) ?_).symm
  · rw [mem_lift] at hx ⊢
    intro c hc
    simpa only [onTuples_blocks] using Sub.mem_hom.1 (Sub.mem_hom_mapSup S (blocks α t) T) _ (hx c hc)
  · exact Sub.pi_mono fun _ => Sub.right_le_mapSup ..
  · have h := congr($(val_mapSup_add_val_infComap (r.lift S) (blocks β t) (r.lift T)) / card β)
    have h' := congr($(val_mapSup_add_val_infComap S (blocks α t) T) / card α)
    simp only [add_div, ← lift_infComap, val_lift] at h h'
    rw [← div_le_div_iff_of_pos_right (c := (card β : ℝ)) (by positivity), val_lift]
    linarith

end Summand

variable (M N) in
structure Amplification where
  up : ∀ {α ι : Type} [Fintype α] [AddCommGroup α] [Fintype ι], Slot α → M.Sub (α × ι) → N.Sub ι
  up_part : ∀ {α β ι : Type} [Fintype α] [AddCommGroup α] [Fintype β] [AddCommGroup β] [Fintype ι] (p : Slot β)
    (r : Summand α β) (S : M.Sub (α × ι)), up (p.part r) S = up p (r.lift S)
  up_mapSup : ∀ {α ι κ : Type} [Fintype α] [AddCommGroup α] [Fintype ι] [Fintype κ] (p : Slot α)
    (S : M.Sub (α × ι)) (t : Matrix κ ι ℚ) (T), up p (S.mapSup (blocks α t) T) = (up p S).mapSup t (up p T)
  up_infComap : ∀ {α ι κ : Type} [Fintype α] [AddCommGroup α] [Fintype ι] [Fintype κ] (p : Slot α)
    (S : M.Sub (α × ι)) (t : Matrix κ ι ℚ) (T), up p (S.infComap (blocks α t) T) = (up p S).infComap t (up p T)
  val_up : ∀ {α ι : Type} [Fintype α] [AddCommGroup α] [Fintype ι] (p : Slot α) (S : M.Sub (α × ι)),
    val (up p S) = val S / card α
  dense : ∀ (ι : Type) [Fintype ι], Dense {X : N.Sub ι | ∃ K S, up (.std K) S = X}

structure Stable (M : RankModule ℚ) (ι : Type) [Fintype ι] where
  sub : ∀ K : Finset Site, M.Sub (Pattern K × ι)
  eq : ∀ᶠ J in atTop, ∀ᶠ K in atTop, ∀ r, (Slot.std K).part r = .std J → sub K = r.lift (sub J)

theorem exists_stable (p : Slot α) (S : M.Sub (α × ι)) :
    ∃ F : Stable M ι, ∀ K r, (Slot.std K).part r = p → F.sub K = r.lift S := by
  let F K : M.Sub (Pattern K × ι) := Function.extend (Slot.std K).part (fun r => r.lift S) (fun _ => ⊥) p
  have key K r (h : (Slot.std K).part r = p) : F K = r.lift S := by
    subst h
    exact (Slot.std K).part_injective.extend_apply _ _ r
  refine ⟨⟨F, p.eventually_part.mono fun J ⟨r, hr⟩ => .of_forall fun K s hs => ?_⟩, key⟩
  rw [key J r hr, Summand.lift_lift]
  exact key _ _ (by rw [← Slot.part_part, hs, hr])

theorem Stable.exists_dim (F : Stable M ι) : ∃ v : ℝ, ∀ᶠ K in atTop, v = val (F.sub K) / card (Pattern K) := by
  obtain ⟨J, h⟩ := F.eq.exists
  refine ⟨val (F.sub J) / card (Pattern J), ?_⟩
  filter_upwards [h, (Slot.std J).eventually_part] with K h ⟨r, hr⟩
  rw [h r hr, r.val_lift]

def Stable.dim (F : Stable M ι) : ℝ := F.exists_dim.choose

theorem Stable.dim_eq (F : Stable M ι) : ∀ᶠ K in atTop, F.dim = val (F.sub K) / card (Pattern K) :=
  F.exists_dim.choose_spec

def Stable.mapSup (F : Stable M ι) (t : Matrix κ ι ℚ) (G : Stable M κ) : Stable M κ where
  sub K := (F.sub K).mapSup (blocks _ t) (G.sub K)
  eq := (F.eq.and G.eq).mono fun J h => (h.1.and h.2).mono fun K h r hr => by
    rw [r.lift_mapSup, h.1 r hr, h.2 r hr]

def Stable.infComap (F : Stable M ι) (t : Matrix κ ι ℚ) (G : Stable M κ) : Stable M ι where
  sub K := (F.sub K).infComap (blocks _ t) (G.sub K)
  eq := (F.eq.and G.eq).mono fun J h => (h.1.and h.2).mono fun K h r hr => by
    rw [r.lift_infComap, h.1 r hr, h.2 r hr]

def Stable.hom (F : Stable M ι) (G : Stable M κ) : Submodule ℚ (Matrix κ ι ℚ) where
  carrier := {t | ∀ᶠ K in atTop, blocks _ t ∈ (F.sub K).hom (G.sub K)}
  zero_mem' := .of_forall fun _ => by simp
  add_mem' h h' := (h.and h').mono fun _ h => by rw [map_add]; exact add_mem h.1 h.2
  smul_mem' c _ h := h.mono fun _ h => by rw [map_smul]; exact Submodule.smul_mem _ c h

theorem Stable.mem_hom {F : Stable M ι} {G : Stable M κ} {t} :
    t ∈ F.hom G ↔ ∀ᶠ K in atTop, blocks _ t ∈ (F.sub K).hom (G.sub K) := .rfl

theorem Stable.one_mem_hom [DecidableEq ι] {F G : Stable M ι} : 1 ∈ F.hom G ↔ ∀ᶠ K in atTop, F.sub K ≤ G.sub K := by
  simp only [mem_hom, blocks_one, Sub.one_mem_hom_iff_le]

variable (M) in
def stableModule : Premodule ℚ where
  Obj ι _ := Stable M ι
  hom := Stable.hom
  mapSup := Stable.mapSup
  infComap := Stable.infComap
  val := Stable.dim
  nonempty _ _ := (exists_stable (default : Slot Unit) ⊥).nonempty
  one_mem _ := Stable.one_mem_hom.2 (.of_forall fun _ => le_rfl)
  mul_mem hs ht := Stable.mem_hom.2 <| ((Stable.mem_hom.1 hs).and (Stable.mem_hom.1 ht)).mono fun _ h => by
    rw [blocks_mul]; exact Sub.mul_mem_hom h.1 h.2
  mem_mapSup := by
    intros
    simp only [Stable.mem_hom, blocks_mul, ← eventually_and, ← Sub.mem_mapSup_hom]; rfl
  mem_infComap := by
    intros
    simp only [Stable.mem_hom, blocks_mul, ← eventually_and, ← Sub.mem_hom_infComap_iff]; rfl
  val_mono {_ _ _ F G} h := by
    obtain ⟨K, le, hF, hG⟩ := ((Stable.one_mem_hom.1 h).and (F.dim_eq.and G.dim_eq)).exists
    rw [hF, hG]
    exact div_le_div_of_nonneg_right (val_mono le) (by positivity)
  modular F t G := by
    obtain ⟨K, ⟨h, h'⟩, hF, hG⟩ :=
      (((F.mapSup t G).dim_eq.and (F.infComap t G).dim_eq).and (F.dim_eq.and G.dim_eq)).exists
    rw [h, h', hF, hG, ← add_div, ← add_div]
    exact congrArg (· / _) (val_mapSup_add_val_infComap ..)

def Stable.toSub (F : Stable M ι) : (stableModule M).completion.Sub ι := (stableModule M).toSub F

theorem Stable.toSub_mono {F G : Stable M ι} (h : ∀ᶠ K in atTop, F.sub K ≤ G.sub K) : F.toSub ≤ G.toSub := by
  classical
  exact Sub.one_mem_hom_iff_le.1 (Premodule.mem_toSub_hom (C := stableModule M) (one_mem_hom.2 h))

theorem Stable.toSub_congr {F G : Stable M ι} (h : ∀ᶠ K in atTop, F.sub K = G.sub K) : F.toSub = G.toSub :=
  (toSub_mono (h.mono fun _ h => h.le)).antisymm (toSub_mono (h.mono fun _ h => h.ge))

def stable (p : Slot α) (S : M.Sub (α × ι)) : Stable M ι := (exists_stable p S).choose

theorem stable_sub {p : Slot α} {K r} (h : (Slot.std K).part r = p) (S : M.Sub (α × ι)) :
    (stable p S).sub K = r.lift S := (exists_stable p S).choose_spec K r h

theorem val_stable (p : Slot α) (S : M.Sub (α × ι)) : val (stable p S).toSub = val S / card α := by
  obtain ⟨K, h, r, hr⟩ := ((stable p S).dim_eq.and p.eventually_part).exists
  rw [stable_sub hr, r.val_lift] at h
  exact (Premodule.val_toSub (C := stableModule M) _).trans h

variable (M) in
theorem exists_amplification : ∃ N, Nonempty (Amplification M N) := by
  have dense (ι : Type) [Fintype ι] : DenseRange (Stable.toSub (M := M) (ι := ι)) :=
    Premodule.denseRange_toSub (C := stableModule M) (ι := ι)
  let u : Slot Unit := default
  let N : RankModule ℚ :=
    { toValuedModule := (stableModule M).completion
      boundedOrder ι _ :=
        { bot := (stable u ⊥).toSub
          top := (stable u ⊤).toSub
          bot_le X := (dense ι).induction_on X isClosed_Ici fun F => Stable.toSub_mono <|
            u.eventually_part.mono fun K ⟨r, hr⟩ => by simp [stable_sub hr, Summand.lift]
          le_top X := (dense ι).induction_on X isClosed_Iic fun F => Stable.toSub_mono <|
            u.eventually_part.mono fun K ⟨r, hr⟩ => by simp [stable_sub hr, Summand.lift] }
      completeSpace _ _ := inferInstance
      valuation_bot ι _ := (val_stable u (⊥ : M.Sub (Unit × ι))).trans (by simp)
      val_top ι _ := (val_stable u (⊤ : M.Sub (Unit × ι))).trans (by simp) }
  refine ⟨N, ⟨fun p S => (stable p S).toSub, fun p r S => ?_, fun p S t T => ?_, fun p S t T => ?_,
    fun p S => val_stable p S, fun ι _ => Dense.mono ?_ (dense ι)⟩⟩
  · refine Stable.toSub_congr (p.eventually_part.mono fun K ⟨s, hs⟩ => ?_)
    rw [stable_sub hs, Summand.lift_lift]
    exact stable_sub (by rw [← Slot.part_part, hs]) S
  · refine Eq.trans (Stable.toSub_congr (G := (stable p S).mapSup t (stable p T)) ?_)
      (Premodule.toSub_mapSup (C := stableModule M) ..)
    exact p.eventually_part.mono fun K ⟨r, hr⟩ => by simp only [Stable.mapSup, stable_sub hr, r.lift_mapSup]
  · refine Eq.trans (Stable.toSub_congr (G := (stable p S).infComap t (stable p T)) ?_)
      (Premodule.toSub_infComap (C := stableModule M) ..)
    exact p.eventually_part.mono fun K ⟨r, hr⟩ => by simp only [Stable.infComap, stable_sub hr, r.lift_infComap]
  · rintro _ ⟨F, rfl⟩
    obtain ⟨J, h⟩ := F.eq.exists
    refine ⟨J, F.sub J, Stable.toSub_congr ?_⟩
    filter_upwards [h, (Slot.std J).eventually_part] with K h ⟨r, hr⟩
    rw [stable_sub hr, h r hr]

end FontaineMazurTheory.System.Constants

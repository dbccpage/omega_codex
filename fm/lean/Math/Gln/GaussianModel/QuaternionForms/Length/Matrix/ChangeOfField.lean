import Gln.GaussianModel.QuaternionForms.Length.Matrix.Module

noncomputable section
namespace QuaternionForms.Mx
open GaussianFoundations.Laurent Function Matrix Filter Topology MulOpposite
open Fintype (card)
open scoped ENNReal

open MatrixLaw

variable {E E' K R ι κ μ ι' κ' : Type} [VField E] [VField E'] [OpField K] [NRing R] [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ι'] [Fintype κ']
  {β α : Type*} [MulAction 𝔖 β] {z : β} {s r t : ℝ}

namespace MatrixLaw
section
variable {Λ M : Type} [Ring Λ] [AddCommGroup M] [Module Λ M] (X : Submodule Λ M)

abbrev Parts := {Z : Submodule Λ M // Z.FG ∧ Z ≤ X}

instance : Nonempty (Parts X) := ⟨⊥, Submodule.fg_bot, bot_le⟩
theorem directed_parts : Directed (· ≤ ·) fun Z : Parts X => Z.1 := fun a b => ⟨⟨_, a.2.1.sup b.2.1, sup_le a.2.2 b.2.2⟩, le_sup_left, le_sup_right⟩

theorem iSup_parts : ⨆ Z : Parts X, Z.1 = X := le_antisymm (iSup_le (·.2.2)) fun x m =>
  Submodule.mem_iSup_of_mem ⟨_, Submodule.fg_span_singleton x, by simpa⟩ (Submodule.mem_span_singleton_self x)

theorem gauge_parts (G : Gauge Λ) (Y) : G X Y = ⨆ Z : Parts X, G Z.1 Y := by rw [← G.iSup_left (directed_parts X), iSup_parts]

def scaled (G : Gauge Λ) (c : ℝ≥0∞) : Gauge Λ where
  of X Y := c * G X Y
  map_left _ _ _ := by rw [G.map_left]
  sup_left _ _ _ := by rw [G.sup_left, mul_add]
  eq_zero h := by rw [G.eq_zero h, mul_zero]
  le_of_fg h := by rw [gauge_parts, ENNReal.mul_iSup]; exact iSup_le fun Z => h _ Z.2.2 Z.2.1

end

theorem share_fg {M : Type} [AddCommGroup M] [Module (𝒪 E)ᵐᵒᵖ M] {X : Submodule (𝒪 E)ᵐᵒᵖ M} (g : X.FG) (Y) :
    share X Y = ⨆ (s : ℝ) (_ : 0 < s), Len X (mulϖ s X ⊔ Y) / .ofReal s :=
  le_antisymm (iSup₂_le fun _ l => iSup₂_mono fun s _ => by grw [Len_level_mono g (le_sup_of_le_left l)]) (le_iSup₂_of_le X le_rfl le_rfl)

section
variable {A B H : Type} [Ring A] [Ring B] [FunLike H A B] [RingHomClass H A B] (φ : H) {X : Submodule Aᵐᵒᵖ (ι → A)}
omit [Fintype ι]

def semi : (ι → A) →ₛₗ[RingHom.op (φ : A →+* B)] (ι → B) := ⟨⟨fun x i => φ (x i), fun _ _ => by ext; simp⟩, fun _ _ => funext fun _ => map_mul φ _ _⟩

theorem push_gc : GaloisConnection (push (ι := ι) φ) (.comap (semi φ)) := fun _ _ => Submodule.span_le.trans Set.image_subset_iff

theorem push_span (S : Set (ι → A)) : push φ (.span Aᵐᵒᵖ S) = .span _ (semi φ '' S) :=
  eq_of_forall_ge_iff fun _ => by rw [push_gc φ, Submodule.span_le, Submodule.span_le, Set.image_subset_iff]; rfl

theorem push_fg (g : X.FG) : (push φ X).FG := by obtain ⟨S, rfl⟩ := g; rw [MatrixLaw.push_span]; exact Submodule.fg_span (S.finite_toSet.image _)
theorem semi_mem {x} (m : x ∈ X) : semi φ x ∈ push φ X := Submodule.subset_span ⟨x, m, rfl⟩
theorem push_parts (X : Submodule Aᵐᵒᵖ (ι → A)) : push φ X = ⨆ Z : Parts X, push φ Z.1 := by rw [← (push_gc φ).l_iSup, iSup_parts]

theorem directed_push (X : Submodule Aᵐᵒᵖ (ι → A)) : Directed (· ≤ ·) fun Z : Parts X => push φ Z.1 :=
  fun a b => (directed_parts X a b).imp fun _ h => ⟨(push_gc φ).monotone_l h.1, (push_gc φ).monotone_l h.2⟩

end

theorem Len_of_fg {A H : Type} [Ring A] [FunLike H A (𝒪 E)] [RingHomClass H A (𝒪 E)] {φ : H} {G : Gauge Aᵐᵒᵖ} {W}
    (h : ∀ X Y : Submodule Aᵐᵒᵖ (ι → A), X.FG → G X Y = ⨅ Z : Parts Y, G X Z.1)
    (k : ∀ X Y : Submodule Aᵐᵒᵖ (ι → A), X.FG → Y.FG → Len (push φ X) (W ⊔ push φ Y) = .ofReal t * G X Y) (X Y : Submodule Aᵐᵒᵖ (ι → A)) :
    Len (push φ X) (W ⊔ push φ Y) = .ofReal t * G X Y := by
  rw [push_parts φ X, Len.iSup_left (directed_push φ X), gauge_parts X, ENNReal.mul_iSup]
  refine iSup_congr fun ⟨X, g, _⟩ => ?_
  rw [push_parts φ Y, sup_iSup, Len_iSup_right (push_fg φ g) (by exact (directed_push φ Y).mono_comp _ fun _ _ l => sup_le_sup_left l W), h X Y g,
    ENNReal.mul_iInf (by simp)]
  exact iInf_congr fun Z => k _ _ g Z.2.1

variable {H : Type} [FunLike H (𝒪 E) (𝒪 E')] [RingHomClass H (𝒪 E) (𝒪 E')]

structure Scales (x : H) (t : ℝ) : Prop where
  pos : 0 < t
  rank (a : 𝒪 E) : ‖(x a : E')‖ = ‖(a : E)‖
  len (a : 𝒪 E) : len (x a : E') = .ofReal t * len (a : E)
  le_v {s : ℝ} {a : 𝒪 E} : s ≤ v (a : E) → (t * s : ℝ) ≤ v (x a : E')

theorem scales_depth {x : 𝒪 E →ᵣ 𝒪 E'} (h : x.depth = .ofReal t) (p : 0 < t) : Scales x t :=
  ⟨p, x.rank_depth (by simp [h]), fun _ => h ▸ x.len_depth (by simp [h, p]), x.le_v_depth h.ge p.le⟩

theorem scales_copy (g : 𝔖) : Scales (MulSemiringAction.toRingHom 𝔖 (𝒪 E) g) 1 := by constructor <;> simp

theorem regular {a : 𝒪 E} (h : ‖(a : E)‖ = 1) : IsLeftRegular a := fun _ _ e => 𝒪.ext ((isUnit_iff_rank.2 h).mul_left_cancel (congrArg 𝒪.val e))

namespace Scales
variable {x : H} (h : Scales x t) {X Y : Submodule (𝒪 E)ᵐᵒᵖ (ι → 𝒪 E)}
include h

theorem Len_push : Len (push x X) (push x Y) = .ofReal t * Len X Y := by
  rw [← bot_sup_eq (push x Y)]
  refine Len_of_fg (fun X Y g => by rw [← Len_iSup_right g (directed_parts Y), iSup_parts]) (fun X Y f g => ?_) X Y
  rw [bot_sup_eq]
  exact Mx.gauge_push (G := scaled Len (.ofReal t)) (fun a r => MatrixLaw.regular ((h.rank a).trans r)) (by simp [scaled, h.len]) f g

omit [Fintype ι] in
theorem mulϖ_le : push x (mulϖ s X) ≤ mulϖ (t * s) (push x X) := (push_gc x).l_le <| Submodule.span_le.2 fun _ ⟨c, l, y, m, e⟩ => by
  rw [← e, SetLike.mem_coe, Submodule.mem_comap, map_smulₛₗ]; exact smul_mem_mulϖ (h.le_v l) (semi_mem x m)

omit [Fintype ι] in
theorem Len_mulϖ : Len (mulϖ (t * s) (push x X)) (push x (mulϖ s X)) = 0 := by
  obtain p | p := le_total s 0
  · simp [mulϖ_of_nonpos, p, mul_nonpos_of_nonneg_of_nonpos h.pos.le p]
  rw [push, Submodule.span_eq_iSup_of_singleton_spans]
  simp only [mulϖ_iSup, Gauge.iSup_eq_zero]
  rintro _ ⟨y, m, rfl⟩
  have l : Tendsto (fun r => ENNReal.ofReal (t * r - t * s)) (𝓝[>] s) (𝓝 0) :=
    ((ENNReal.continuous_ofReal.comp (by fun_prop)).tendsto' _ _ (by simp)).mono_left nhdsWithin_le_nhds
  refine le_zero_iff.1 (ge_of_tendsto l (eventually_nhdsWithin_of_forall fun r l => ?_))
  obtain ⟨c, w⟩ := exists_within E l
  lift c to 𝒪 E using le_v_of_le w.le p
  refine le_trans (Len.mono ?_ ?_) ((Len.map_le (LinearMap.toSpanSingleton _ _ (semi x y) ∘ₗ (opLinearEquiv (𝒪 E')ᵐᵒᵖ).toLinearMap)
    (mulϖ (t * s) ⊤) (img (x c))).trans ?_)
  · rw [map_mulϖ]; exact mulϖ_mono le_rfl ((Submodule.span_singleton_le_iff_mem ..).2 ⟨1, trivial, one_smul (𝒪 E')ᵐᵒᵖ _⟩)
  · rw [Submodule.map_le_iff_le_comap, img_le]
    have := semi_mem x (smul_mem_mulϖ w.le m)
    rwa [map_smulₛₗ] at this
  have := Len.add_of_le le_top (img_le.2 (mem_mulϖ_top.2 (h.le_v w.le)))
  rw [Len_top_mulϖ, Rk_top, mul_one, QuaternionForms.Len_top_img, h.len] at this
  rw [ENNReal.ofReal_sub _ (mul_nonneg h.pos.le p)]
  exact ENNReal.le_sub_of_add_le_left (by simp) (by grw [this, w.len_le, ENNReal.ofReal_mul h.pos.le])

theorem share_push : share (push x X) (push x Y) = share X Y := by
  conv_rhs => rw [← iSup_parts X]
  rw [push_parts x X, share_iSup (directed_push x X), share_iSup (directed_parts X)]
  refine iSup_congr fun ⟨X, g, _⟩ => ?_
  rw [share_fg g, share_fg (push_fg x g), ← (mul_left_surjective₀ h.pos.ne').iSup_comp]
  refine iSup_congr fun s => iSup_congr_Prop (by simp [h.pos]) fun _ => ?_
  have : Len (push x X) (mulϖ (t * s) (push x X) ⊔ push x Y) = Len (push x X) (push x (mulϖ s X) ⊔ push x Y) :=
    le_antisymm (by grw [h.mulϖ_le]) ((Len.triangle _ _ _).trans (add_le_of_nonpos_right ((Len.sup_sup ..).trans (by simp [h.Len_mulϖ]))))
  rw [this, ← push_sup, h.Len_push, ENNReal.ofReal_mul h.pos.le, ENNReal.mul_div_mul_left _ _ (by simp [h.pos]) (by simp)]

end Scales
end MatrixLaw

variable (x : 𝒪 E →ᵣ 𝒪 E') (φ : E →ᵥ E') (j : K →ᵣ 𝒪 E) {X Y : Submodule (𝒪 E)ᵐᵒᵖ (ι → 𝒪 E)}

theorem val_map_int (a : Matrix ι κ (𝒪 E)) : val (a.map φ.int) = (val a).map φ := rfl

theorem exists_like_map (a : Matrix ι κ (𝒪 E)) : ∃ c : 𝒪 E, Like (val a) c ∧ Like (val (a.map x)) (x c) :=
  let ⟨c, _, h⟩ := exists_like_ring (VField.serves E) (a := a) (z := (1 : E)) Apart.one.symm
  ⟨c, h E (.id _), h _ x⟩

theorem rks_depth (h : x.depth = .ofReal t) (p : 0 < t) (s : ℝ) (a : Matrix ι κ (𝒪 E)) : Mx.rks s (val (a.map x)) = Mx.rks (s / t) (val a) := by
  obtain ⟨c, k, l⟩ := exists_like_map x a
  rw [k.rks, l.rks, x.rks_depth h p]

theorem rks_depth_top (h : x.depth = ∞) (p : 0 ≤ s) (a : Matrix ι κ (𝒪 E)) : Mx.rks s (val (a.map x)) = Mx.rks 0 (val a) := by
  obtain ⟨c, k, l⟩ := exists_like_map x a
  rw [k.rks, l.rks, x.rks_depth_top h p]

theorem rks_depth_zero (h : x.depth = 0) (p : 0 ≤ s) (a : Matrix ι κ (𝒪 E)) : Mx.rks s (val (a.map x)) = rk a := by
  obtain ⟨c, k, l⟩ := exists_like_map x a
  rw [← rk_val, k.rk, l.rks, x.rks_depth_zero h p]

theorem len_depth (h : x.depth ≠ 0) (a : Matrix ι κ (𝒪 E)) : Mx.len (val (a.map x)) = x.depth * Mx.len (val a) := by
  obtain ⟨c, k, l⟩ := exists_like_map x a
  rw [k.len, l.len, x.len_depth (.inl h), mul_left_comm]

theorem lenTo_depth (h : x.depth = .ofReal t) (p : 0 < t) (s : ℝ) (a : Matrix ι κ (𝒪 E)) : Mx.lenTo s (val (a.map x)) = t * Mx.lenTo (s / t) (val a) := by
  obtain ⟨c, k, l⟩ := exists_like_map x a
  rw [k.lenTo, l.lenTo, x.lenTo_depth h p, mul_left_comm]

theorem Len_push (h : x.depth = .ofReal t) (p : 0 < t) : Len (push x X) (push x Y) = .ofReal t * Len X Y := (scales_depth h p).Len_push
theorem share_push (h : x.depth = .ofReal t) (p : 0 < t) : share (push x X) (push x Y) = share X Y := (scales_depth h p).share_push
theorem push_mulϖ_le (h : x.depth = .ofReal t) (p : 0 < t) : push x (mulϖ s X) ≤ mulϖ (t * s) (push x X) := (scales_depth h p).mulϖ_le
theorem Len_mulϖ_push (h : x.depth = .ofReal t) (p : 0 < t) : Len (mulϖ (t * s) (push x X)) (push x (mulϖ s X)) = 0 := (scales_depth h p).Len_mulϖ

theorem push_mulϖ [HasPure E] (h : x.depth = .ofReal t) (p : 0 < t) : push x (mulϖ s X) = mulϖ (t * s) (push x X) := by
  refine (push_mulϖ_le x h p).antisymm ?_
  rw [push_parts x X, mulϖ_iSup]
  exact iSup_le fun Z => (closed_of_fg (push_fg x (fg_mulϖ Z.2.1 s)) (Len_mulϖ_push x h p)).trans (by grw [Z.2.2])

theorem push_le_push (h : x.depth = .ofReal t) (p : 0 < t) (c : Len.Closed Y) : push x X ≤ push x Y ↔ X ≤ Y :=
  ⟨fun l => c (by simpa [Len_push x h p, p.not_ge] using Len.eq_zero l), push_mono x⟩

@[simp] theorem Len_push_int : Len (push φ.int X) (push φ.int Y) = Len X Y := by simpa using Len_push φ.int (by simp) one_pos
@[simp] theorem share_push_int : share (push φ.int X) (push φ.int Y) = share X Y := share_push φ.int (by simp) one_pos

theorem lat_map_le {a : Matrix ι κ E} {b : Matrix ι μ E} : lat (b.map φ) ≤ lat (a.map φ) ↔ lat b ≤ lat a := by
  simp only [lat_le_lat]
  refine ⟨fun ⟨c, p, e⟩ => ?_, fun ⟨c, p, e⟩ => ⟨c.map φ, by rwa [v_map], by rw [e, hom_mul]⟩⟩
  obtain ⟨q, i, -, -, l⟩ := exists_quasi_int a
  refine ⟨q * b, ?_, Matrix.map_injective (f := φ) φ.toOpHom.injective ?_⟩
  · rw [← v_map φ, hom_mul, e, ← Matrix.mul_assoc, ← hom_mul]; exact v_mul_nonneg (by rwa [v_map]) p
  · simp only [hom_mul, e, ← Matrix.mul_assoc]; simp only [← hom_mul, i]

theorem Len_push_copy (g : 𝔖) : Len (push (MulSemiringAction.toRingHom 𝔖 (𝒪 E) g) X) (push (MulSemiringAction.toRingHom 𝔖 (𝒪 E) g) Y) = Len X Y := by
  simp [(scales_copy g).Len_push]

theorem share_push_copy (g : 𝔖) :
    share (push (MulSemiringAction.toRingHom 𝔖 (𝒪 E) g) X) (push (MulSemiringAction.toRingHom 𝔖 (𝒪 E) g) Y) = share X Y := (scales_copy g).share_push

theorem push_mulϖ_copy (g : 𝔖) :
    push (MulSemiringAction.toRingHom 𝔖 (𝒪 E) g) (mulϖ s X) = mulϖ s (push (MulSemiringAction.toRingHom 𝔖 (𝒪 E) g) X) := by
  refine le_antisymm (by simpa using (scales_copy g).mulϖ_le) (Submodule.span_le.2 ?_)
  rintro _ ⟨c, l, y, m, rfl⟩
  have : push (MulSemiringAction.toRingHom 𝔖 (𝒪 E) g) X ≤ X.comap (semi (MulSemiringAction.toRingHom 𝔖 (𝒪 E) g⁻¹)) :=
    (MatrixLaw.push_gc _).l_le fun x m => by simpa [semi]
  exact Submodule.subset_span ⟨_, smul_mem_mulϖ (c := g⁻¹ • c) (by simpa) (Submodule.mem_comap.1 (this m)), by ext; simp [semi]⟩

theorem rks_field (a : Matrix ι κ K) (p : 0 ≤ s) : Mx.rks s (val (a.map j)) = rk a := by
  obtain ⟨q, i, -⟩ := Mx.regular a
  rw [rks_of_regular (q := val (q.map j)) (le_trans (by simpa) (v_val _)) (by simp only [← val_mul, ← hom_mul, i]), rk_val, rk_map (by simp)]

theorem MatrixLaw.Rk_parts (X Y : Submodule Kᵐᵒᵖ (ι → K)) : Rk X Y = ⨅ Z : Parts Y, Rk X Z.1 := by
  rw [← Rk.iSup_right (directed_parts Y) (i := Classical.arbitrary _) (by simp), iSup_parts]

theorem Len_push_field (X Y : Submodule Kᵐᵒᵖ (ι → K)) (s : ℝ) : Len (push j X) (mulϖ s ⊤ ⊔ push j Y) = .ofReal s * Rk X Y := by
  refine Len_of_fg (fun X Y _ => Rk_parts X Y) (fun X Y f g => ?_) X Y
  have h {Y : Submodule Kᵐᵒᵖ (ι → K)} (g : Y.FG) : Len ⊤ (mulϖ s ⊤ ⊔ push j Y) = .ofReal s * Rk ⊤ Y := by
    rw [(saturated_push j (saturated_iff_fg.2 g)).1.Len_level Module.Finite.fg_top, ← push_top j, Mx.Rk_push (by simp)]
  have := Len.sup_left (push j X) ⊤ (mulϖ s ⊤ ⊔ push j Y)
  rw [sup_top_eq, sup_left_comm, ← push_sup, h g, h (f.sup g), ← sup_top_eq X, Rk.sup_left, sup_top_eq, mul_add] at this
  exact (ENNReal.add_left_inj (by finiteness)).1 this.symm

theorem share_push_field (X Y : Submodule Kᵐᵒᵖ (ι → K)) : share (push j X) (push j Y) = Rk X Y := by
  refine le_antisymm ?_ ((Mx.Rk_push (by simp) ..).ge.trans Rk_le_share)
  rw [Rk_parts]
  exact le_iInf fun Z => (share_mono le_rfl (push_mono j Z.2.2)).trans (by rw [(saturated_push j (saturated_iff_fg.2 Z.2.1)).1.share_eq, Mx.Rk_push (by simp)])

end QuaternionForms.Mx

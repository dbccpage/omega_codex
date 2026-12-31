import Gln.GaussianModel.Foundations.Moduli.Tripod.Defs
import Gln.GaussianModel.Foundations.Nullstellensatz.Shadow.Defs

noncomputable section
namespace GaussianFoundations.Moduli
open Lin.Sub Filter Topology Galois Set
open Nullstellensatz (Supermodular)
variable {Ω Ω' : Lin} {α β β' ι κ : Type} [Finite α] [Finite β] [Finite β'] [Finite ι] [Finite κ] {R : Set Site} {q t : ℝ}

@[ext] structure Pattern (α : Type) where
  t : ℝ
  pos : 0 < t
  step : α → ℝ × ℝ × ℝ

@[simps] def Pattern.rescale (p : Pattern α) (h : 0 < q) : Pattern α := ⟨p.t / q, div_pos p.pos h, fun a => q⁻¹ • p.step a⟩

@[simps] def Pattern.right (ι : Type) (p : Pattern α) : Pattern (ι × α) := ⟨p.t, p.pos, fun a => p.step a.2⟩

abbrev TripodRankType (Ω : Lin) := ∀ ⦃α : Type⦄ [Finite α], Pattern α → Ω.Sub α → ℝ

def TripodRankType.rescale (τ : TripodRankType Ω) (h : 0 < q) : TripodRankType Ω := fun _ _ p => τ (p.rescale h)

namespace Rough
variable (V : Rough Ω β) (p : Pattern α)

def steps : Ω.Sub (α × β) := Lin.Sub.pi fun a => V.step (p.step a) ⊓ V.A p.t

def value (K : Ω.Sub (α ⊕ κ)) : Ω.Sub (κ × β) :=
  ((V.steps p).comap (Mat.fst.left β) ⊓ (V.A p.t).right _ ⊓ (K.tens (V.A p.t) ⊔ V.zero.right _)).map (Mat.snd.left β) ⊔ V.zero.right κ

structure HasLeg (t : ℝ) : Prop extends V.Valid where
  lt : V.zero < V.A t

variable {V} {P : Class Ω}

abbrev HasLeg.leg (h : V.HasLeg t) : Subquot Ω β := ⟨V.zero, V.A t, h.lt⟩

theorem In.mem_step (h : V.In P) (a) : P (V.step a) := P.inf (P.inf (h.2 _).1 (h.2 _).2.1) (h.2 _).2.2
theorem In.steps (h : V.In P) : P (V.steps p) := P.pi fun _ => P.inf (h.mem_step _) (h.2 _).1

theorem In.value (h : V.In P) {K : Ω.Sub (α ⊕ κ)} (k : P K) : P (V.value p K) := by
  have := h.steps p; have := h.1; have := (h.2 p.t).1
  unfold Rough.value; in_class

theorem In.map_steps (h : V.In P) (σ : PHom P Ω') : σ (V.steps p) = (V.map (σ ·)).steps p := by
  have := fun t => (h.2 t).1; have := fun t => (h.2 t).2.1; have := fun t => (h.2 t).2.2
  simp (disch := (intros; in_class)) [Rough.steps, step, Rough.map]

theorem In.map_value (h : V.In P) (σ : PHom P Ω') {K : Ω.Sub (α ⊕ κ)} (k : P K) : σ (V.value p K) = (V.map (σ ·)).value p (σ K) := by
  have := h.steps p; have := h.1; have := (h.2 p.t).1
  simp (disch := in_class) only [Rough.value, σ.map_sup, σ.map_inf, σ.map_map, σ.map_comap, σ.map_right, σ.map_tens, h.map_steps]; rfl

theorem Valid.zero_le_steps (h : V.Valid) : V.zero.right α ≤ V.steps p := fun _ m => mem_pi.2 fun a =>
  have k t := h.zero_le t (mem_right.1 m a)
  ⟨⟨⟨(k _).1.1, (k _).1.2⟩, (k _).2⟩, (k _).1.1⟩

theorem steps_le : V.steps p ≤ (V.A p.t).right α := fun _ m => mem_right.2 fun a => (mem_pi.1 m a).2

end Rough

variable [Tensor Ω] [Tensor Ω']

namespace Invariants
variable {X : Ω.Sub (α × β)} {K : Ω.Sub α} {g : Equiv.Perm Site}

def meet (X : Ω.Sub (α × β)) (K : Ω.Sub α) : ℝ := rk (X ⊓ (perm (exists_indep X K).choose K).left β)

theorem rk_inf_perm (i : Indep X K) (i' : Indep X (perm g K)) : rk (X ⊓ (perm g K).left β) = rk (X ⊓ K.left β) := by
  obtain ⟨S, T, s, t, d, x, k⟩ := i.exists_countable
  obtain ⟨U, x', k'⟩ := i'
  obtain ⟨f, a, b⟩ := Site.exists_glue₂ (S := S ∩ U) (T := T ∩ g ⁻¹' Uᶜ) (s.mono inter_subset_left) (t.mono inter_subset_left) 1 g
    (d.mono inter_subset_left inter_subset_left) (by simp +contextual [disjoint_left])
  rw [← (perm f).rk_eq (X ⊓ K.left β), Hom.map_inf, Lax.map_left, On.fixed (On.inter x x') a, On.congr (On.inter k (on_perm.1 k')) b]

theorem meet_eq_perm (i : Indep X (perm g K)) : meet X K = rk (X ⊓ (perm g K).left β) := by
  simpa [perm_mul, meet] using rk_inf_perm (g := (exists_indep X K).choose * g⁻¹) i (by simpa [perm_mul] using (exists_indep X K).choose_spec)

theorem meet_eq (i : Indep X K) : meet X K = rk (X ⊓ K.left β) := by simpa [perm_one] using meet_eq_perm (X := X) (K := K) (g := 1) (by rwa [perm_one])

theorem meet_perm (g) : meet X (perm g K) = meet X K := by
  obtain ⟨f, i⟩ := exists_indep X (perm g K)
  rw [meet_eq_perm i]; rw [← perm_mul] at *; rw [meet_eq_perm i]

theorem meet_map {F : SubField Ω} (σ : PartialFieldEmb F Ω') (x : F X) (k : F K) : meet (σ X) (σ K) = meet X K := by
  obtain ⟨g, i⟩ := exists_indep X K
  have k' := F.perm_mem g k
  have i' : Indep (σ X) (σ (perm g K)) := (PPoint.ofPEmb σ.toPartialRankEmbedding le_rfl σ.map_perm).indep x k' i
  rw [meet_eq_perm i, meet_eq_perm (σ.map_perm g k ▸ i'), ← σ.map_perm g k, ← σ.map_left k', ← σ.map_inf x (F.left k'), σ.rk_eq (F.inf x (F.left k'))]

theorem meet_perm_left (g) : meet (perm g X) K = meet X K := by
  obtain ⟨f, i⟩ := exists_indep X K
  rw [meet_eq_perm i, meet_eq_perm (perm_mul g f K ▸ i.perm g), ← (perm g).rk_eq (X ⊓ _), Hom.map_inf, Lax.map_left, perm_mul]

variable (S : Subquot Ω β)

omit [Finite ι] [Finite κ] in
theorem mat_eq (f : Mat ι κ) : Subquot.mat β f = f.left β := by ext; simp

omit [Tensor Ω] in
theorem lift_lax (K : Ω.Sub α) : S.lift (S.lax K) = K.tens S.top ⊔ S.bot.right α := S.lift_induce _

def times (b : On R S.bot) (t : On R S.top) : PartialRankEmbedding (On Rᶜ : Class Ω) S.lin :=
  have i {ι : Type} [Finite ι] {K : Ω.Sub ι} (k : On Rᶜ K) : Indep K S.top := (On.indep_compl t k).symm
  have i' {ι : Type} [Finite ι] {K : Ω.Sub ι} (k : On Rᶜ K) : Indep K S.bot := (On.indep_compl b k).symm
  have rank {ι : Type} [Finite ι] {K : Ω.Sub ι} (k : On Rᶜ K) : rk (S.lax K) = rk K := by
    rw [S.rk_eq, lift_lax, sup_comm, rk_layer_tens (i k) (i' k) S.lt.le, add_sub_cancel_left]; exact mul_div_cancel_right₀ _ S.size_pos.ne'
  have inf {ι : Type} [Finite ι] {K K' : Ω.Sub ι} (k : On Rᶜ K) (k' : On Rᶜ K') : S.lax (K ⊓ K') = S.lax K ⊓ S.lax K' := by
    simpa only [← S.lift_inj, S.lift_inf, lift_lax, sup_comm] using layer_tens_inf (i k) (i' k) (i k') (i' k') S.lt.le
  have map {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {K : Ω.Sub ι} (k : On Rᶜ K) : S.lax (K.map f) = (S.lax K).map f := by
    have := S.lift_map ⊥ f
    rw [Lin.Sub.map_bot, S.lift_bot, S.lift_bot] at this
    rw [← S.lift_inj, S.lift_map, lift_lax, lift_lax, Lin.Sub.map_sup, sup_assoc, ← this, map_tens (i k), mat_eq]
  { toFun K := S.lax K, map_inf := inf, map_map := map, rk_eq := rank
    map_comap f K k := eq_of_le_of_rk_le (S.lax.comap_le K f) <| by
      have m : On Rᶜ (Lin.Sub.map f (⊤ : Ω.Sub _)) := by in_class
      rw [rank (Class.comap _ k), rk_comap, rk_comap, ← S.lax.map_top, ← map f (Class.top _), excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, ← inf m k, rank m, rank (Class.inf _ m k)] }

@[simp] theorem times_apply (b : On R S.bot) (t : On R S.top) (K : Ω.Sub α) : times S b t K = S.lax K := rfl

end Invariants
open Invariants

def TripodRankType.rank (τ : TripodRankType Ω) (p : Pattern α) (K : Ω.Sub (α ⊕ κ)) : ℝ := τ p (K.map .fst) - τ p (K.comap .inl) + rk (K.comap .inr)

namespace Rough
variable (V : Rough Ω β) (p : Pattern α) {K : Ω.Sub α}

def type : TripodRankType Ω := fun _ _ p K => (meet (V.steps p) K - rk K * rk V.zero) / exc (V.A p.t) V.zero

theorem type_perm (g) (K) : V.type p (perm g K) = V.type p K := by simp [type, meet_perm]

theorem type_map_perm (g) : (V.map (perm g ·)).type = V.type := by
  ext α _ p K
  have : perm g (V.steps p) = (V.map (perm g ·)).steps p := In.map_steps p (P := ⊤) (by simp [In]) ((perm g).toPHom ⊤)
  rw [type, ← this, meet_perm_left]; simp [type, map]

theorem type_rescale (h : 0 < q) : (V.rescale q).type = V.type.rescale h := by
  ext α _ p K; simp [type, TripodRankType.rescale, steps, step, rescale, inv_mul_eq_div]

variable {V}

theorem In.type_map {F : SubField Ω} (h : V.In F.toClass) (σ : PartialFieldEmb F Ω') (k : F K) : (V.map (σ ·)).type p (σ K) = V.type p K := by
  rw [type, ← h.map_steps p σ.toPHom, meet_map σ (h.steps p) k]; simp [type, Rough.map, σ.rk_eq, k, h.1, h.2]

theorem In.type_eq (o : V.In (On R)) (k : On Rᶜ K) : V.type p K = (rk (V.steps p ⊓ K.left β) - rk K * rk V.zero) / exc (V.A p.t) V.zero := by
  rw [type, meet_eq (On.indep_compl (o.steps p) k)]

namespace HasLeg
section
variable (h : V.HasLeg t) (o : V.In (On R))
include h

theorem size_eq : h.leg.size = exc (V.A t) V.zero := (excess_of_ge₂ h.lt.le).symm
theorem pos : 0 < exc (V.A t) V.zero := h.size_eq ▸ h.leg.size_pos

abbrev times : PartialRankEmbedding (On Rᶜ : Class Ω) h.leg.lin := Invariants.times h.leg o.1 (o.2 t).1

theorem excess_tripod_lift (Y : h.leg.lin.Sub α) : exc (h.leg.lift Y) (V.zero.right α) = exc (V.A t) V.zero * rk Y := by
  simpa [h.size_eq] using h.leg.excess_subquotient_lift Y ⊥

include o in
theorem rk_inf_lax (Y : h.leg.lin.Sub α) (k : On Rᶜ K) :
    rk (Y ⊓ h.leg.lax K) = (rk (h.leg.lift Y ⊓ K.left β) - rk K * rk V.zero) / exc (V.A t) V.zero := by
  have := h.leg.rk_induce (h.leg.lift Y ⊓ K.left β)
  rw [h.leg.induce_inf (h.leg.le_lift Y), h.leg.induce_lift, inf_eq_left.2 (inf_le_of_left_le (h.leg.lift_le Y)), inf_right_comm,
    inf_eq_right.2 (h.leg.le_lift Y), h.size_eq, inf_comm (h.leg.bot.right α)] at this
  rw [eq_div_iff h.pos.ne', mul_comm, ← rk_tens (On.indep_compl o.1 k).symm]; exact this

end

variable {p} (h : V.HasLeg p.t) (o : V.In (On R))
include h

omit [Tensor Ω] in
theorem lift_steps : h.leg.lift (h.leg.induce (V.steps p)) = V.steps p := h.leg.lift_induce_of_le (h.zero_le_steps p) (steps_le p)

omit [Tensor Ω] in
theorem lift_value (K : Ω.Sub (α ⊕ κ)) : h.leg.lift ((h.leg.lax K).relImage (h.leg.induce (V.steps p))) = V.value p K := by
  simp only [relImage, h.leg.lift_map, h.leg.lift_inf, h.leg.lift_comap, h.lift_steps, lift_lax, mat_eq, value]

include o in
theorem type_eq (k : On Rᶜ K) : V.type p K = rk (h.leg.induce (V.steps p) ⊓ h.leg.lax K) := by
  rw [h.rk_inf_lax o _ k, h.lift_steps, o.type_eq p k]

include o in
theorem rank_eq {K : Ω.Sub (α ⊕ κ)} (k : On Rᶜ K) : V.type.rank p K = rk ((h.leg.lax K).relImage (h.leg.induce (V.steps p))) := by
  rw [TripodRankType.rank, h.type_eq o (Class.map _ k), h.type_eq o (Class.comap _ k), ← (h.times o).rk_eq (Class.comap _ k), rk_relImage]
  simp only [← times_apply h.leg o.1 (o.2 p.t).1, PHom.map_map _ _ k, PHom.map_comap _ _ k]

theorem supermodular : Supermodular (V.type p) 0 1 := by
  obtain ⟨R, r, o⟩ := h.exists_on
  have s := Nullstellensatz.supermodular_meanOn (Nullstellensatz.Shadow.lawSupportedIn_ind (h.leg.induce (V.steps p)))
  have (X Y : Ω.Sub α) : ∃ P : Class Ω, P X ∧ P Y ∧ ∃ φ : PartialRankEmbedding P h.leg.lin, ∀ Z, P Z → V.type p Z = rk (h.leg.induce (V.steps p) ⊓ φ Z) := by
    obtain ⟨S, s, x, y⟩ := Site.exists_large ((eventually_on X).and (eventually_on Y))
    obtain ⟨g, d⟩ := Site.exists_disjoint s r
    exact ⟨On S, x, y, (h.times o).comp ((perm g).toPartialRankEmbedding _) fun _ _ _ z => On.compl (On.image z g) d,
      fun Z z => (V.type_perm p g Z).symm.trans (h.type_eq o (On.compl (On.image z g) d))⟩
  refine ⟨by simp [h.type_eq o (Class.bot _)], fun X Y => ?_, fun {X Y} l => ?_, fun {X Y} l => ?_⟩ <;> obtain ⟨P, x, y, φ, e⟩ := this X Y
  · simpa [e, x, y, P.sup x y, P.inf x y, φ.map_inf] using s.add_le (φ X) (φ Y)
  · simpa [e, x, y] using s.ge (φ.mono x y l)
  · simpa [e, x, y, φ.rk_eq] using s.le (φ.mono x y l)

theorem type_layer {X X' : Ω.Sub ι} (l : X ≤ X') (i : Indep X K) (i' : Indep X' K) :
    V.type (p.right ι) (X.left α ⊔ X'.tens K) = rk X * V.type p ⊤ + (rk X' - rk X) * V.type p K := by
  obtain ⟨S, s, x, x', k⟩ := Site.exists_large ((eventually_on X).and ((eventually_on X').and (eventually_on K)))
  obtain ⟨g, o⟩ := exists_on_compl s (V.steps p)
  let e := Equiv.prodAssoc ι α β
  have a : perm g (V.steps (p.right ι)) = ((perm g (V.steps p)).right ι).reindex e.symm := by
    rw [← Lax.map_right, ← Lax.map_reindex]; congr 1; ext; simp [steps, e]
  simp only [type, ← meet_perm_left (X := V.steps _) g, a, Pattern.right_t]
  generalize perm g (V.steps p) = C at o
  rw [meet_eq (by indep), meet_eq (by indep), meet_eq (by indep)]
  have r {μ : Type} [Finite μ] {Y Y' : Ω.Sub μ} (h : Indep X' Y) (h' : Indep X Y) (h'' : Indep X Y') (m : Y ≤ Y') := isProduct_tens.flip.rk_sup h h' h'' m l
  have b : (C.right ι).reindex e.symm ⊓ (X.left α ⊔ X'.tens K).left β = (X.tens C ⊔ X'.tens (C ⊓ K.left β)).reindex e.symm := by
    have u := isProduct_tens.flip.layer_inf (a := C) (a' := K.left β) (b := X') (b' := X) (by indep) (by indep) (by indep) (by indep) l
    have v : (X.left α ⊔ X'.tens K).left β = (X.tens ⊤ ⊔ X'.tens (K.left β)).reindex e.symm := by
      rw [left_sup, reindex_sup]; congr 1 <;> ext <;> simp [e, forall_and, forall_comm (α := β)]
    rw [v, ← reindex_inf]; congr 1
    have w : X'.tens (C ⊓ K.left β) ≤ C.right ι := inf_le_of_right_le (by gcongr; exact inf_le_left)
    have : (X.tens ⊤ ⊔ X'.tens (C ⊓ K.left β)) ⊓ C.right ι = X.tens C ⊔ X'.tens (C ⊓ K.left β) := by
      rw [sup_comm, sup_inf_assoc_of_le _ w, sup_comm]; simp [tens]
    rw [← this, u, inf_comm, inf_assoc, right_eq_inf]
    exact le_sup_of_le_right (inf_le_inf_right _ (sup_le (inf_le_of_left_le (by gcongr)) inf_le_left))
  have c := r i' i Indep.top_right le_top
  rw [show X.tens ⊤ = X.left α by simp [tens]] at c
  rw [b, rk_reindex, r (by indep) (by indep) (by indep) inf_le_left, c]; simp; ring

end HasLeg
end Rough
end GaussianFoundations.Moduli

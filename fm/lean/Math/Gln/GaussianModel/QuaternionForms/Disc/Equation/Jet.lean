import Gln.GaussianModel.QuaternionForms.Disc.Equation.Basic

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory
open PowerSeries (X C)
open Series (inVar)
open scoped ENNReal PowerSeries Pointwise

variable {F D R ι κ : Type} [VField F] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] [NRing R]
  [Fintype ι] [Fintype κ] {c : Const F →ᵣ R} {S : Scaling F D} {A A' B P Q : Profile D} {K K' : RIdeal (𝒪 F)⟦X⟧} {p : κ → Const F}
  {b : κ → (Const F)⟦X⟧} {φ : (Const F)⟦X⟧} {ψ : ι → (Const F)⟦X⟧} {d : ι → 𝒪 F} {u w : (𝒪 F)⟦X⟧} {r : κ → Pair F} {g : 𝔖} {i j : Fin 2}

namespace Equations

def IsJet (K : RIdeal (𝒪 F)⟦X⟧) (b : κ → (Const F)⟦X⟧) (u : (𝒪 F)⟦X⟧) (r : κ → Pair F) : Prop :=
  (ConfigurationRing.var F 1).hom.series u - ∑ m, (ConfigurationRing.base F _).series (b m) * C (r m) ∈ RIdeal.push (ConfigurationRing.var F (0 : Fin 2)).hom.series K

theorem map_mem_of_push {A B Z H H' : Type} [Ring A] [Ring B] [Ring Z] [FunLike H A B] [NonUnitalRingHomClass H A B] [FunLike H' B Z]
    [NonUnitalRingHomClass H' B Z] {φ : H} (ψ : H') {I : RIdeal A} {J : RIdeal Z} {b : B} (m : b ∈ I.push φ) (h : ∀ a ∈ I, ψ (φ a) ∈ J) : ψ b ∈ J :=
  (RIdeal.push_le φ (K := J.pull ψ)).2 h m

theorem IsJet.pair (h : IsJet K b u r) (x y : Point c) : y.hom.series u - ∑ m, c.series (b m) * C (x.pair y (r m)) ∈ RIdeal.push x.hom.series K := by
  have e (i) : (x.pair y).comp (ConfigurationRing.var F i).hom = (![x, y] i).hom := by ext; simp
  simpa [e, show (x.pair y).comp (ConfigurationRing.base F _) = c by ext; simp] using
    map_mem_of_push (J := RIdeal.push x.hom.series K) (x.pair y).series h fun a m => by simpa [e] using RIdeal.mem_push _ m

theorem IsJet.smul (h : IsJet K b u r) (e : g • K = K) : IsJet K (g • b) (g • u) (g • r) := by
  simpa [IsJet, smul_sub, Finset.smul_sum] using map_mem_of_push (J := RIdeal.push (ConfigurationRing.var F (0 : Fin 2)).hom.series K)
    (MulSemiringAction.toRingHom 𝔖 _ g) h fun a m => by simpa using RIdeal.mem_push (ConfigurationRing.var F (0 : Fin 2)).hom.series (e ▸ RIdeal.smul_mem_copy.2 m : g • a ∈ K)

theorem basis_smul (h : IsConstBasis K p b) (g : 𝔖) : IsConstBasis (g • K) (g • p) (g • b) := by
  simpa [IsConstBasis, Pi.smul_def] using IsBasisMod.smul h (by simp) g

theorem isJet_jetOp (h : IsConstBasis K p b) : IsJet K b (jetVector φ ψ d) (jetOp h φ ψ d) := by
  have m (φ) := RIdeal.mem_push (ConfigurationRing.var F (0 : Fin 2)).hom.series (h.sub_rem ((𝒪.ofConst F).series φ))
  unfold IsJet
  convert sub_mem (m φ) (sum_mem (t := .univ) fun l _ => RIdeal.mul_mem (m (ψ l)) (C (ConfigurationRing.var F 1 (d l)))) using 1
  simp only [jetVector, jetOp, map_sub, map_sum, map_mul, NHom.series_series, Point.hom_comp, NHom.series_C₁, mul_sub, sub_mul, Finset.sum_sub_distrib,
    Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]; abel

variable (T : SeriesSpace F)

def vec (i : Fin 2) (φ : (Const F)⟦X⟧) : MvPowerSeries (Fin 2) (𝒪 F) := (𝒪.ofConst F).series (inVar i (T.perm i • φ))

def tower (K K' : RIdeal (𝒪 F)⟦X⟧) (i j : Fin 2) : RIdeal (MvPowerSeries (Fin 2) (𝒪 F)) :=
  T.ideal K i (.var j : Arg 2 (𝒪.ofConst F)) ⊔ T.ideal K' j (.pt (.id F))

variable {T}

theorem perm_apart_perm {α β : Type} [MulAction 𝔖 α] [MulAction 𝔖 β] {x : α} {y : β} (n : i ≠ j) (l : Lies (range (T.frames 0)) x)
    (k : Lies (range (T.frames 0)) y) : T.perm i • x ⫫ T.perm j • y :=
  (T.lies_perm k j).of_frame (T.perm_apart (T.apart_others_of_lies l) (Fin.val_injective.ne n))

theorem subst_vec (n : i ≠ j) (l : Lies (range (T.frames 0)) φ) : T.subst i (.var j : Arg 2 (𝒪.ofConst F)) ((𝒪.ofConst F).series φ) = vec T i φ := by
  rw [T.subst_const (by simpa using n.symm) (T.apart_others_of_lies l), vec, NHom.series_inVar]

theorem subst_congr {A B Z : Type} [NRing A] [NRing B] [NRing Z] (ρ : Act A (MvPowerSeries (Fin 2) Z)) (τ : Act B (MvPowerSeries (Fin 2) Z))
    (e : Unit ↪ Fin 2) (f g) (h : ∀ d, ρ (MvPowerSeries.coeff d f) = τ (MvPowerSeries.coeff d g)) : ρ.subst e f = τ.subst e g := by
  ext1 m; simp only [Act.subst_apply, Series.coeff_subst, Act.coe_toNonUnitalRingHom, h]

variable [VComplete F]

theorem IsJet.two (h : IsJet K b u r) (k : T.IsKernel K) (n : i ≠ j) (l : Lies (range (T.frames 0)) b) (a : u ⫫ T.others) :
    inVar i (T.perm i • u) - ∑ m, vec T i (b m) * inVar j ((T.perm j • T.pair) (T.perm i • r m)) ∈ T.ideal K i (.var j : Arg 2 (𝒪.ofConst F)) := by
  obtain ⟨f, rfl, lf⟩ := k.exists_img
  let Ψ := ((Series.inVarHom j).toAct.comp (T.perm j • T.pair)).subst (.punit i : Unit ↪ _)
  have e (t : Fin 2) {u : (𝒪 F)⟦X⟧} (a : u ⫫ T.others) : Ψ (T.perm i • (ConfigurationRing.var F t).hom.series u) = T.subst i ((![.var j, .pt (.id F)] : Fin 2 → Arg 2 (𝒪.ofConst F)) t) u := by
    have d (y : Arg 2 (𝒪.ofConst F)) : T.subst i y u = (T.arg y).subst (.punit i) (T.perm i • u) := rfl
    rw [d]; simp only [Ψ]
    with_reducible refine subst_congr _ _ _ _ _ fun d => ?_
    have : T.perm j • T.perm i • MvPowerSeries.coeff d u ⫫ T.frames 0 := by
      rw [← smul_apart_smul (g := T.perm j), T.perm_perm, T.perm_frames]
      exact T.perm_apart (Series.coeff_apart a) (Fin.val_injective.ne n)
    rw [Act.comp_apply, Act.smul_apply, Series.coeff_copy, NHom.coeff_series, T.perm_inv, ← map_smul (ConfigurationRing.var F t).hom, ← map_smul (ConfigurationRing.var F t).hom]
    revert t; rw [Fin.forall_fin_two, T.pair_fst this, T.pair_snd this]
    simp [T.arg_var, T.actOver_apply]
  obtain ⟨z, q⟩ := mem_img.1 ((RIdeal.push_img _).le h)
  have v (m) : Ψ (T.perm i • (ConfigurationRing.base F _).series (b m)) = vec T i (b m) := by
    simpa [subst_vec n (l.apply m)] using e 0 ((𝒪.ofConst F).series.apart (T.apart_others_of_lies (l.apply m)))
  replace q := congrArg (Ψ <| T.perm i • ·) q
  simp only [smul_sub, Finset.smul_sum, smul_mul', map_sub, map_sum, map_mul, v, e _ a, e _ (T.apart_others_of_lies lf)] at q
  convert RIdeal.mul_mem (k.subst_mem (i := i) (self_mem_img f) (.var j : Arg 2 (𝒪.ofConst F))) (Ψ (T.perm i • z)) using 1
  simpa [Ψ, T.subst_pt] using q

theorem inVar_mem (k : T.IsKernel K) (m : u ∈ T.perm j • K) : inVar j u ∈ T.ideal K j (.pt (.id F)) := by
  simpa [T.subst_pt] using k.subst_mem (i := j) (RIdeal.mem_copy.1 m) (.pt (.id F))

theorem mul_inVar_mem (k : T.IsKernel K) (n : i ≠ j) (l : Lies (range (T.frames 0)) w) (m : u ∈ T.perm j • K) :
    inVar i (T.perm i • w) * inVar j u ∈ T.ideal K j (.pt (.id F)) := by
  obtain ⟨f, rfl, lf⟩ := k.exists_img
  obtain ⟨z, rfl⟩ := mem_img.1 (RIdeal.copy_img (a := f) ▸ m)
  have := perm_apart_perm n l lf
  rw [map_mul, (show inVar i (T.perm i • w) ⫫ inVar j (T.perm j • f) by apart).comm.left_comm]
  exact RIdeal.mul_mem (inVar_mem k (by simp)) _

theorem mem_tower (k : T.IsKernel K) (k' : T.IsKernel K') (n : i ≠ j) (l : Lies (range (T.frames 0)) (p, b)) (H : IsConstBasis K p b) (h : κ → (𝒪 F)⟦X⟧) :
    ∑ m, vec T i (b m) * inVar j (h m) ∈ tower T K K' i j ↔ ∀ m, C (𝒪.ofConst F (T.perm i • p m)) * h m ∈ T.perm j • K' := by
  obtain ⟨lp, lb⟩ := lies_prod.1 l
  have mem (m) {u} (h : u ∈ T.perm j • K') : vec T i (b m) * inVar j u ∈ tower T K K' i j :=
    Submodule.mem_sup_right (by simpa [vec] using mul_inVar_mem k' n ((𝒪.ofConst F).series.lies (lb.apply m)) h)
  refine ⟨fun t m => ?_, fun t => sum_mem fun m _ => ?_⟩
  swap
  · have := mem m (t m)
    rwa [map_mul, ← mul_assoc, vec, (k.basis_ideal n l H).mul] at this
  obtain ⟨f, N, p', b', l', rfl, -, d⟩ := k'.exists_division
  simp only [lies_prod] at l'
  have H' : IsConstBasis (img f) p' b' := (d F _ (.id F) (by simp [Point.depth])).toIsBasisMod
  have G := basis_smul H' (T.perm j)
  have z (m') : 𝒪.ofConst F (T.perm i • p m) * G.rem (h m) m' = 0 := by
    rw [← G.idem_rem, ← mul_assoc, ← map_mul]
    refine (k.tower k' n (y := .var j) (x := .id F) n.symm (by simp [Point.depth]) (by simp [*]) H H').free (fun m => G.rem (h m.1) m.2) ?_ (m, m')
    convert sub_mem t (sum_mem (t := .univ) fun m _ => mem m (G.sub_rem (h m))) using 1
    · rfl
    · simp [Fintype.sum_prod_type, mul_sub, Finset.mul_sum, vec, mul_assoc]
  have a := perm_apart_perm n (lp.apply m) l'.1
  have := (show C (𝒪.ofConst F (T.perm i • p m)) ⫫ T.perm j • f by apart).comm.mem_stab _ (RIdeal.copy_img.le (G.sub_rem (h m)))
  rwa [mul_sub, Finset.mul_sum, Finset.sum_eq_zero fun m' _ => ?_, sub_zero, ← RIdeal.copy_img] at this
  have a := perm_apart_perm n (lp.apply m) (l'.2.2.apply m')
  rw [Pi.smul_apply, (show C (𝒪.ofConst F (T.perm i • p m)) ⫫ (𝒪.ofConst F).series (T.perm j • b' m') by apart).comm.left_comm, ← map_mul, z]; simp

variable {Δ : PreDisc S}

theorem IsJet.mul_mem (h : IsJet (Δ.K B) b u r) (H : IsConstBasis (Δ.K B) p b) (l : Lies (range (Δ.frames 0)) (p, b)) (lu : Lies (range (Δ.frames 0)) u)
    (f : B.Fits A P) (k : u ∈ Δ.K P) (t : w ∈ Δ.K A') (m) : C (𝒪.ofConst F (Δ.perm 1 • p m)) * (Δ.pair (Δ.perm 1 • r m) * w) ∈ Δ.K (A' + A) := by
  have a := RIdeal.mul_mem (h.two (Δ.isKernel B) one_ne_zero (lies_prod.1 l).2 (Δ.apart_others_of_lies lu)) (inVar 0 w)
  have b := Δ.binomial_inf (A := A') (y := .pt (.id F)) f (one_ne_zero (α := Fin 2)) (by simp [Point.depth]) (by simp [Point.depth])
    ⟨RIdeal.mul_mem (inVar_mem (Δ.isKernel P) (RIdeal.smul_mem_copy.2 k)) (inVar 0 w), mul_inVar_mem (Δ.isKernel A') one_ne_zero lu (by simpa)⟩
  simpa using (mem_tower (Δ.isKernel B) (Δ.isKernel (A' + A)) one_ne_zero l H fun m => Δ.pair (Δ.perm 1 • r m) * w).1
    (by simpa [sub_mul, Finset.sum_mul, mul_assoc, tower, PreDisc.𝒦] using sub_mem b (Submodule.mem_sup_left a)) m

theorem exists_lies_zero {α : Type} [MulAction 𝔖 α] [Nominal α] (Δ : PreDisc S) (x : α) : ∃ g : 𝔖, (∀ P, g • Δ.K P = Δ.K P) ∧ Lies (range (Δ.frames 0)) (g • x) :=
  (Δ.exists_lies_frames_zero x).imp fun _ h => ⟨fun P => (Δ.isKernel P).lies.fixed h.1, h.2⟩

end Equations

open Equations

theorem pair_jetOp [VComplete F] (h : IsConstBasis K p b) (x y : Point c) (i) : x.pair y (jetOp h φ ψ d i) =
    x (h.rem ((𝒪.ofConst F).series φ) i) - ∑ l, x (h.rem ((𝒪.ofConst F).series (ψ l)) i) * y (d l) := by simp [jetOp]

theorem jetVector_sub_mem [VComplete F] (h : IsConstBasis K p b) (x y : Point c) :
    y.hom.series (jetVector φ ψ d) - ∑ i, c.series (b i) * C (x.pair y (jetOp h φ ψ d i)) ∈ RIdeal.push x.hom.series K := (isJet_jetOp h).pair x y

theorem Equations.base_mul_jetOp (h : IsConstBasis K p b) (i) : ConfigurationRing.base F _ (p i) * jetOp h φ ψ d i = jetOp h φ ψ d i := by
  simp only [jetOp, ← (ConfigurationRing.var F (0 : Fin 2)).const, mul_sub, Finset.mul_sum, ← mul_assoc, ← map_mul, h.idem_rem]

theorem PreDisc.vanishes_jetOp [VComplete F] {Δ : PreDisc S} (h : IsConstBasis (Δ.K B) p b) (f : B.Fits A P) (m : jetVector φ ψ d ∈ Δ.K P) (i) :
    Δ.Vanishes A (jetOp h φ ψ d i) := by
  obtain ⟨g, e, l⟩ := exists_lies_zero Δ ((p, b), jetVector φ ψ d, jetOp h φ ψ d i)
  simp only [Prod.smul_mk, lies_prod] at l
  have := ((isJet_jetOp h).smul (e B)).mul_mem (A' := 0) (w := 1) (e B ▸ basis_smul h g) (lies_prod.2 l.1) l.2.1 f
    (e P ▸ RIdeal.smul_mem_copy.2 m) (by simp) i
  rw [← vanishes_smul (g := g), ← vanishes_smul (g := Δ.perm 1), vanishes_iff₀ (Δ.perm_apart (Δ.apart_others_of_lies l.2.2) one_ne_zero), ← base_mul_jetOp]
  rw [← pair_base _ (Δ.perm_apart (Δ.apart_others_of_lies (l.1.1.apply i)) one_ne_zero)] at this
  simpa using this

end QuaternionForms

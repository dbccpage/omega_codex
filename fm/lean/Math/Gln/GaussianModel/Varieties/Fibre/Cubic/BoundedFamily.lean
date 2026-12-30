import Gln.GaussianModel.Varieties.Fibre.Cubic.Defect

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianVarieties.Fibre
open RamanujanBound RamanujanBound.Variety Function Finset CategoryTheory Filter Topology TensorProduct
open Jets (rlen)

variable {k σ : Type} [Field k] {X : Variety k} (x : X.System σ) (Λ : ℕ → Type) [∀ t, Ring (Λ t)] [∀ t, Algebra k (Λ t)] [∀ t, BigLength (Λ t)] (𝒰 : Ultrafilter ℕ)

def Converges (f : ℕ → ℝ) : Prop := ∃ c, Tendsto f 𝒰 (𝓝 c)

variable {𝒰} in
theorem Converges.of_le {f g : ℕ → ℝ} {c} (h : Tendsto g 𝒰 (𝓝 c)) (a : ∀ t, 0 ≤ f t) (b : ∀ t, f t ≤ g t) : Converges 𝒰 f :=
  ((isCompact_Icc (a := 0) (b := c + 1)).ultrafilter_le_nhds' (𝒰.map f)
    ((h.eventually_le_const (lt_add_one c)).mono fun t l => ⟨a t, (b t).trans l⟩)).imp fun _ => And.right

variable (k) in
structure Vals where
  obj : ℕ → Type
  [group : ∀ t, AddCommGroup (obj t)] [base : ∀ t, Module k (obj t)] [module : ∀ t, Module (Λ t) (obj t)] [tower : ∀ t, IsScalarTower k (Λ t) (obj t)]
  fin (t) : FinLen (Λ t) (obj t)
  bdd : Converges 𝒰 fun t => rlen (Λ t) (obj t)

@[ext] structure Fam where
  obj (t) : X.Rep (Λ t)
  fin (t b) : FinLen (Λ t) (piece x (obj t) b)
  bdd (b) : Converges 𝒰 fun t => len x (obj t) b

attribute [instance] Vals.group Vals.base Vals.module Vals.tower Vals.fin Fam.fin

variable {x Λ 𝒰}

theorem nonempty_free [X.Projective] (Λ Q : Type) [Ring Λ] [Algebra k Λ] [AddCommGroup Q] [Module k Q] [Module Λ Q] [IsScalarTower k Λ Q] (g : X.G) :
    Nonempty ((X.O.times Λ Q).Part g ≃ₗ[Λ] Fin (Module.finrank k (X.deg g)) → Q) := by
  have := X.O.finite_deg g
  let e := (Module.finBasis k (X.O.deg g)).equivFun.lTensor Q ≪≫ₗ piScalarRight k k Q _
  exact ⟨(X.O.timesPart Λ Q g).symm ≪≫ₗ e.toAddEquiv.toLinearEquiv fun r v =>
    v.inductionOn (fun q f => by ext; simp [e, smul_tmul', smul_comm r]) fun _ _ a b => by simp_all⟩

theorem mlen_piece_times_eq_finrank_mul [X.Projective] (Q : Vals k Λ 𝒰) (t b) :
    moduleLength (Λ t) (piece x (X.O.times (Λ t) (Q.obj t)) b) = Module.finrank k (X.deg (b • x.deg)) * moduleLength (Λ t) (Q.obj t) := by
  simp [moduleLength_congr (pieceEquiv x _ b ≪≫ₗ (nonempty_free (Λ t) (Q.obj t) _).some), moduleLength_pi₂]

variable (x) in
def Fam.ofLE (E : ∀ t, X.Rep (Λ t)) (h : ∀ b, ∃ (n : ℕ) (Q : Vals k Λ 𝒰), ∀ t, moduleLength (Λ t) (piece x (E t) b) ≤ n * moduleLength (Λ t) (Q.obj t)) : Fam x Λ 𝒰 where
  obj := E
  fin t b := have ⟨n, Q, l⟩ := h b; ⟨ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) (Q.fin t).1) (l t)⟩
  bdd b := have ⟨n, Q, l⟩ := h b; .of_le (Q.bdd.choose_spec.const_mul (n : ℝ)) (fun _ => realLength_nonneg) fun t =>
    (ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (Q.fin t).1) (l t)).trans (by simp [rlen])

variable (x) in
abbrev Vals.free [X.Projective] (Q : Vals k Λ 𝒰) : Fam x Λ 𝒰 := .ofLE x (fun t => X.O.times (Λ t) (Q.obj t)) fun b => ⟨_, Q, fun t => (mlen_piece_times_eq_finrank_mul Q t b).le⟩

namespace Fam
variable (E F G : Fam x Λ 𝒰) (j : σ) (b c : ℤ)

abbrev val : Vals k Λ 𝒰 where
  obj t := (E.obj t).Part (b • x.deg)
  fin t := .of_le (moduleLength_congr (pieceEquiv x (E.obj t) b)).ge
  bdd := by simpa only [len, rlen, moduleLength_congr (pieceEquiv ..)] using E.bdd b

abbrev below (M : ∀ t, X.Rep (Λ t)) (h : ∀ b, ∃ c, ∀ t, moduleLength (Λ t) (piece x (M t) b) ≤ moduleLength (Λ t) (piece x (E.obj t) c)) : Fam x Λ 𝒰 :=
  .ofLE x M fun b => have ⟨c, l⟩ := h b; ⟨1, E.val c, fun t => (l t).trans (by simpa using (moduleLength_congr (pieceEquiv ..)).le)⟩

abbrev tw := E.below (fun t => Fibre.tw x (E.obj t) c) fun b => ⟨b + c, fun t => moduleLength_mono (M := E.obj t) (piece_tw x _ b c).le⟩

@[simp] theorem tw_tw : (E.tw c).tw b = E.tw (b + c) := Fam.ext (funext fun _ => Fibre.tw_tw ..)

def Short : Prop := ∀ t, Fibre.Short (E.obj t) (F.obj t) (G.obj t)

def dim : ℝ := limUnder 𝒰 fun t => len x (E.obj t) b
def null : ℝ := limUnder 𝒰 fun t => Fibre.null x (E.obj t) j b

theorem lim_dim : Tendsto (fun t => len x (E.obj t) b) 𝒰 (𝓝 (E.dim b)) := tendsto_nhds_limUnder (E.bdd b)

theorem lim_null : Tendsto (fun t => Fibre.null x (E.obj t) j b) 𝒰 (𝓝 (E.null j b)) :=
  tendsto_nhds_limUnder (Converges.of_le (E.lim_dim b) (fun _ => realLength_nonneg) fun _ => null_le_len ..)

@[simp] theorem dim_tw : (E.tw c).dim b = E.dim (b + c) := congrArg (limUnder _) (funext fun _ => len_tw ..)
@[simp] theorem null_tw : (E.tw c).null j b = E.null j (b + c) := congrArg (limUnder _) (funext fun _ => Fibre.null_tw ..)

theorem dim_val : E.dim b = limUnder 𝒰 fun t => rlen (Λ t) ((E.val b).obj t) :=
  congrArg (limUnder _) (funext fun _ => congrArg ENNReal.toReal (moduleLength_congr (pieceEquiv ..)))

theorem dim_nonneg : 0 ≤ E.dim b := ge_of_tendsto' (E.lim_dim b) fun _ => realLength_nonneg
theorem null_nonneg : 0 ≤ E.null j b := ge_of_tendsto' (E.lim_null j b) fun _ => realLength_nonneg

theorem dim_eq_zero (h : ∀ t, ∀ m ∈ piece x (E.obj t) b, m = 0) : E.dim b = 0 :=
  (le_of_tendsto' (E.lim_dim b) fun t => (realLength_bot (h t)).le).antisymm (E.dim_nonneg b)

theorem dim_le_null : E.dim b ≤ E.null j b + E.dim (b + 1) :=
  le_of_tendsto_of_tendsto' (E.lim_dim b) ((E.lim_null j b).add (E.lim_dim _)) fun _ => len_le_null ..

theorem dim_eq_null (h : ∀ t, piece x (E.obj t) (b + 1) ≤ (piece x (E.obj t) b).map (mulBy x _ j)) : E.dim b = E.null j b + E.dim (b + 1) :=
  tendsto_nhds_unique ((E.lim_dim b).congr fun t => len_eq_null _ _ _ _ (h t)) ((E.lim_null j b).add (E.lim_dim _))

variable {E F G} (u : ∀ t, E.obj t ⟶ F.obj t)

abbrev ker := E.below (fun t => Rep.ker (u t)) fun b => ⟨b, fun t => len_le_of_injective x b (u := Rep.fromKer (u t)) Subtype.val_injective⟩
abbrev image := F.below (fun t => Rep.image (u t)) fun b => ⟨b, fun t => len_le_of_injective x b (u := Rep.fromImage (u t)) Subtype.val_injective⟩
abbrev coker := F.below (fun t => Rep.coker (u t)) fun b => ⟨b, fun t => len_le_of_surjective x b (u := Rep.toCoker (u t)) (Submodule.mkQ_surjective _)⟩

theorem short_ker : Short (ker u) E (image u) := fun _ => Fibre.short_ker _
theorem short_coker : Short (image u) F (coker u) := fun _ => Fibre.short_coker _

variable (E) in
abbrev mul (t) : (E.tw (-1)).obj t ⟶ E.obj t := mulTo x (E.obj t) j

theorem Short.dim (h : Short E F G) (b) : F.dim b = E.dim b + G.dim b :=
  tendsto_nhds_unique ((F.lim_dim b).congr fun t => (h t).len x b) ((E.lim_dim b).add (G.lim_dim b))

theorem Short.null_le (h : Short E F G) (j b) : E.null j b ≤ F.null j b :=
  le_of_tendsto_of_tendsto' (E.lim_null j b) (F.lim_null j b) fun t => (h t).null_le x j b

theorem Short.conull_le (h : Short E F G) (j b) : G.null j b + G.dim (b + 1) - G.dim b ≤ F.null j b + F.dim (b + 1) - F.dim b :=
  le_of_tendsto_of_tendsto' (((G.lim_null j b).add (G.lim_dim _)).sub (G.lim_dim _)) (((F.lim_null j b).add (F.lim_dim _)).sub (F.lim_dim _))
    fun t => (h t).conull_le x j b

variable (E) in
def Tame (n : ℕ) (ε : ℝ) : Prop := ∀ i, b - n ≤ i ∧ i ≤ b + n → E.null j i ≤ ε ∧ E.null j i + E.dim (i + 1) - E.dim i ≤ ε

variable {j b} {n : ℕ} {ε : ℝ}

theorem Tame.nonneg (h : E.Tame j b n ε) : 0 ≤ ε := (E.null_nonneg j b).trans (h b (by omega)).1

theorem Tame.tw (h : E.Tame j b n ε) : (E.tw b).Tame j 0 n ε := fun i l => by simpa [add_right_comm i] using h (i + b) (by omega)

variable (E b)
variable [Fintype σ] [LinearOrder σ]

def defect (b : ℤ) : ℝ := limUnder 𝒰 fun t => Fibre.defect x (E.obj t) b

theorem lim_defect : Tendsto (fun t => Fibre.defect x (E.obj t) b) 𝒰 (𝓝 (E.defect b)) :=
  tendsto_nhds_limUnder (Converges.of_le (tendsto_finsetSum _ fun _ _ => E.lim_dim _) (fun _ => defect_nonneg ..) fun _ => defect_le_len ..)

@[simp] theorem defect_tw : (E.tw c).defect b = E.defect (b + c) := congrArg (limUnder _) (funext fun _ => Fibre.defect_tw ..)

theorem defect_nonneg (b : ℤ) : 0 ≤ E.defect b := ge_of_tendsto' (E.lim_defect b) fun _ => Fibre.defect_nonneg ..

variable {E b}

theorem defect_le (h : ∀ i, b ≤ i ∧ i ≤ b + Fintype.card σ → E.dim i ≤ ε) : E.defect b ≤ 2 ^ Fintype.card σ * ε :=
  (le_of_tendsto_of_tendsto' (E.lim_defect b) (tendsto_finsetSum _ fun _ _ => E.lim_dim _) fun _ => defect_le_len ..).trans <|
    (sum_le_card_nsmul _ _ ε fun T _ => h _ (by have := card_le_univ T; omega)).trans (by simp)

theorem Tame.defect_le (h : E.Tame j b n ε) (i : ℤ) (l : b - n ≤ i ∧ i + Fintype.card σ ≤ b + n) : E.defect i ≤ 2 ^ Fintype.card σ * (2 * ε) := by
  refine (le_of_tendsto_of_tendsto' (E.lim_defect i) (tendsto_finsetSum _ fun _ _ => (((E.lim_null j _).const_mul 2).add (E.lim_dim _)).sub (E.lim_dim _))
    fun _ => defect_le_null x _ j i).trans <| (sum_le_card_nsmul _ _ (2 * ε) fun T _ => ?_).trans (by simp)
  have := h (i + #T) (by have := card_le_univ T; omega)
  rw [add_right_comm i 1]
  linarith [this.1, this.2]

theorem Short.defect (h : Short E F G) (b) : |E.defect b - G.defect b| ≤ F.defect b ∧ F.defect b ≤ E.defect b + G.defect b :=
  ⟨le_of_tendsto_of_tendsto' ((E.lim_defect b).sub (G.lim_defect b)).abs (F.lim_defect b) fun t => ((h t).defect x b).1,
    le_of_tendsto_of_tendsto' (F.lim_defect b) ((E.lim_defect b).add (G.lim_defect b)) fun t => ((h t).defect x b).2⟩

theorem Short.defect_le (h : Short E F G) (b) : E.defect b ≤ F.defect b + G.defect b := sub_le_iff_le_add.1 (le_of_abs_le (h.defect b).1)

theorem defect_le_quot (i : ∀ t, Injective (E.mul j t).hom) (b) : E.defect b ≤ (coker (E.mul j)).defect b :=
  le_of_tendsto_of_tendsto' (E.lim_defect b) (lim_defect ..) fun t => Fibre.defect_le_quot (G := (coker (E.mul j)).obj t) x j b (i t)
    (v := Rep.toCoker _) (LinearMap.exact_map_mkQ_range _) (Submodule.mkQ_surjective _)

end Fam

variable [Fintype σ] [LinearOrder σ]

structure IsTest (ν : Fam x Λ 𝒰 → ℝ) (L : ℕ) : Prop where
  bounded {E : Fam x Λ 𝒰} {ε} : (∀ i : ℤ, -L ≤ i ∧ i ≤ L → E.dim i ≤ ε) → |ν E| ≤ ε
  additive {E F G : Fam x Λ 𝒰} {ε} : E.Short F G → (∀ i : ℤ, -L ≤ i ∧ i ≤ L → E.defect i ≤ ε ∧ G.defect i ≤ ε) → |ν F - ν E - ν G| ≤ ε

namespace IsTest
variable {ν : Fam x Λ 𝒰 → ℝ} {L : ℕ} (T : IsTest ν L) {E F G : Fam x Λ 𝒰} {ε : ℝ}
include T

theorem bounded_tw (b : ℤ) (h : ∀ i, b - L ≤ i ∧ i ≤ b + L → E.dim i ≤ ε) : |ν (E.tw b)| ≤ ε := T.bounded fun i l => by simpa using h (i + b) (by omega)

theorem additive_tw (s : E.Short F G) (b : ℤ) (h : ∀ i, b - L ≤ i ∧ i ≤ b + L → E.defect i ≤ ε ∧ G.defect i ≤ ε) : |ν (F.tw b) - ν (E.tw b) - ν (G.tw b)| ≤ ε :=
  T.additive (fun t => (s t).twist x b) fun i l => by simpa using h (i + b) (by omega)

end IsTest

theorem eventually_window {P : ℤ → Prop} (h : ∀ᶠ i in atTop, P i) (n : ℕ) : ∀ᶠ b : ℤ in atTop, ∀ i, b - n ≤ i ∧ i ≤ b + n → P i :=
  have ⟨a, h⟩ := eventually_atTop.1 h
  eventually_atTop.2 ⟨a + n, fun _ _ i _ => h i (by omega)⟩

theorem tendsto_of_le_mul {ι : Type} {l : Filter ι} {f : ι → ℝ} (C : ℝ) (h : ∀ ε > 0, ∀ᶠ b in l, |f b| ≤ C * ε) : Tendsto f l (𝓝 0) :=
  NormedAddGroup.tendsto_nhds_zero.2 fun _ p => have ⟨δ, p, l⟩ := exists_pos_mul_lt p C; (h δ p).mono fun _ h => h.trans_lt l

theorem IsTest.tendsto {ν : Fam x Λ 𝒰 → ℝ} {L : ℕ} (T : IsTest ν L) {E F G : Fam x Λ 𝒰} (s : E.Short F G) (a : Tendsto E.defect atTop (𝓝 0))
    (c : Tendsto G.defect atTop (𝓝 0)) : Tendsto (fun b => ν (F.tw b) - ν (E.tw b) - ν (G.tw b)) atTop (𝓝 0) :=
  tendsto_of_le_mul 1 fun ε p => (eventually_window ((a.eventually_le_const p).and (c.eventually_le_const p)) L).mono fun b h => by
    simpa using T.additive_tw s b h

end GaussianVarieties.Fibre

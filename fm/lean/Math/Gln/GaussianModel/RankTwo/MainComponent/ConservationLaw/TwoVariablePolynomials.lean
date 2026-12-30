import Gln.GaussianModel.RankTwo.MainComponent.ConservationLaw.Basic
import Gln.GaussianModel.RankTwo.Points.Grid.OneVariableJets
import Gln.GaussianModel.RankTwo.Points.Grid.Frames
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.OrdinaryPolynomials

noncomputable section
namespace RankTwoForms.Component.JetRanks
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub ValuedField Filter Topology Finset Polynomial Points.Grid
open Integers.Orbits (Ordinary)
open GaussianFoundations.Motives (Qbar)
open Module (End)

section
variable {Z V : Type} [CommRing Z] [AddCommGroup V] [Module Z V] {L L' : ℕ}

def ofMatrix (b : Matrix (Fin L') (Fin L) Z) : (Fin L → V) →ₗ[Z] Fin L' → V := .pi fun u => ∑ v, b u v • .proj v

@[simp] theorem ofMatrix_apply (b : Matrix (Fin L') (Fin L) Z) (F : Fin L → V) (u) : ofMatrix b F u = ∑ v, b u v • F v := by simp [ofMatrix]

def ofOper (T : Z[X] → Z[X]) : (Fin L → V) →ₗ[Z] Fin L' → V := ofMatrix (.of fun u v => (T (X ^ v.1)).coeff u)

end

structure Primes (τ : Scale) where
  p : τ → RayPrime
  N : τ → ℕ
  tendsto_N : Tendsto N τ.𝒰 atTop

variable {τ : Scale} {Q : Width τ} {R : (τ → Qbar) → Prop} {K : Lin} [Tensor K] [ValuedField K]

abbrev Primes.base (B : Primes τ) : Base := ⟨τ, τ.𝒰, B.p, B.N, B.tendsto_N⟩

structure Plane (B : Primes τ) (𝒜 : Ordinary Q R K) (M : ℕ) where
  unit : ℝ
  unit_pos : 0 < unit
  ratio : B.base.Ratio Q unit
  var : Var B.base M
  level (j) : var.ℓ j = B.p j
  sites : Set Site
  disjoint : Disjoint 𝒜.sites sites
  fst : Rep K B.base var.Block sites
  both : Rep K B.base (fun j => Fin (Q j) → var.Block j) (𝒜.sites ∪ sites)
  both_fst (a : ∀ j, End (LocalRingAtPrime (B.p j)) (var.Block j)) : (both.hom fun j => (a j).compLeft _) = fst.hom a
  on_both (b : ∀ j, Matrix _ _ (LocalRingAtPrime (B.p j))) : On 𝒜.sites (both.hom fun j => ofMatrix (b j)).graph
  act_eq {b : ∀ j, Matrix _ _ (LocalRingAtPrime (B.p j))} : (Entries R fun j => (b j).map (LocalRingAtPrime.toQbar _)) →
    (𝒜.act fun j => (b j).map (LocalRingAtPrime.toQbar _)) = toMap (both.hom fun j => ofMatrix (b j))

namespace Plane
variable {B : Primes τ} {𝒜 : Ordinary Q R K} {M : ℕ} (E : Plane B 𝒜 M) {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ]

def all : Set Site := 𝒜.sites ∪ E.sites

instance (priority := low) {Y : K.Mod Unit} [h : Avoids E.all Y] : Avoids E.sites Y := ⟨Lies.mono h.1 (by simp [all])⟩

variable (κ) in
abbrev Pol (j : τ) : Type := Fin (Nat.card κ * Q j) → Fin (E.var.Q j) → LocalRingAtPrime (B.p j)

variable (ι κ) in
abbrev Maps : Type := ∀ j, E.Pol ι j →ₗ[LocalRingAtPrime (B.p j)] E.Pol κ j

variable (κ) in
abbrev PolynomialSubmodules : Type := ∀ j, Submodule (LocalRingAtPrime (B.p j)) (E.Pol κ j)

variable (κ Q) in
def index (j : τ) : Fin (Nat.card κ * Q j) ≃ κ × Fin (Q j) := finProdFinEquiv.symm.trans ((Finite.equivFin κ).symm.prodCongr (.refl _))

open scoped Classical

def proj (k : κ) (j) : E.Pol κ j →ₗ[LocalRingAtPrime (B.p j)] Fin (Q j) → E.var.Block j := .pi fun u => .proj ((index Q κ j).symm (k, u))

def inj (k : κ) (j) : (Fin (Q j) → E.var.Block j) →ₗ[LocalRingAtPrime (B.p j)] E.Pol κ j := .pi fun l => if (index Q κ j l).1 = k then .proj (index Q κ j l).2 else 0

@[irreducible] def op (a : E.Maps ι κ) : K.Map ι κ := ofOps fun k i => E.both.hom fun j => E.proj k j ∘ₗ a j ∘ₗ E.inj i j

theorem on_op (a : E.Maps ι κ) : (On E.all).HasMap (E.op a) := by rw [op]; exact hasMap_ofOps fun _ _ => E.both.on _

theorem op_congr {a b : E.Maps ι κ} (h : ∀ᶠ j in τ.𝒰, ∀ F, a j F = b j F) : E.op a = E.op b := by
  rw [op, op]; congr 1; ext k i : 2; exact E.both.congr (h.mono fun j h => by rw [LinearMap.ext h])

theorem op_add (a b : E.Maps ι κ) : (E.op fun j => a j + b j) = E.op a + E.op b := by
  have := Fintype.ofFinite ι
  ext x k; simp only [op, ofOps_apply, Lin.Map.add_apply, Pi.add_apply, ← sum_add_distrib, LinearMap.add_comp, LinearMap.comp_add]
  exact sum_congr rfl fun i _ => DFunLike.congr_fun (map_add E.both.hom _ _) (x i)

theorem op_comp (a : E.Maps κ μ) (b : E.Maps ι κ) : (E.op a).comp (E.op b) = E.op fun j => a j ∘ₗ b j := by
  have := Fintype.ofFinite ι; have := Fintype.ofFinite κ
  have e (j F) : ∑ k : κ, E.inj k j (E.proj k j F) = F := by ext l : 1; simp [inj, proj, DFunLike.ite_apply]
  have (m) (i) : (fun j => E.proj m j ∘ₗ (a j ∘ₗ b j) ∘ₗ E.inj i j) =
      ∑ k, (fun j => (E.proj m j ∘ₗ a j ∘ₗ E.inj k j : End _ _)) * fun j => E.proj k j ∘ₗ b j ∘ₗ E.inj i j :=
    funext fun j => LinearMap.ext fun F => by simp [← map_sum, e]
  have s (f : κ → Laurent.Op K) (x) : (∑ k, f k) x = ∑ k, f k x := map_sum (AddMonoidHom.mk' (fun f : Laurent.Op K => f x) fun _ _ => rfl) ..
  ext x m; simp only [op, Lin.Map.comp_apply, ofOps_apply, this, map_sum, map_mul, s]; exact sum_comm

theorem op_compLeft (a : ∀ j, End (LocalRingAtPrime (B.p j)) (E.var.Block j)) : (E.op fun j => (a j).compLeft _) = diag κ (E.fst.hom a) := by
  rw [op, diag, ← E.both_fst, ← map_zero E.both.hom]; congr 1; ext k i : 2; rw [← apply_ite]; congr 1
  refine funext fun j => LinearMap.ext fun F => funext fun u => ?_
  split_ifs with h <;> simp [inj, proj, h]

@[simp] theorem op_id : (E.op fun _ => .id) = (1 : K.Map κ κ) := (E.op_compLeft 1).trans (by ext; simp)

omit [Tensor K] [ValuedField K] in
theorem part_eq (b : ∀ j, Matrix _ _ Qbar) (k : κ) (i : ι) : (Space.monomials Q ι).part (.monomials Q κ) b k i =
    fun j => (b j).submatrix (fun u => (index Q κ j).symm (k, u)) fun u => (index Q ι j).symm (i, u) := by
  ext j u v
  have (κ) [Finite κ] (x l) : x = (Space.monomials Q κ).emb j l ↔ (index Q κ j).symm x = l := (index Q κ j).symm_apply_eq.symm
  simp [Space.part, this, ite_and]

theorem part_ofMatrix {j} (b) (k : κ) (i : ι) :
    E.proj k j ∘ₗ ofMatrix b ∘ₗ E.inj i j = ofMatrix (b.submatrix (fun u => (index Q κ j).symm (k, u)) fun u => (index Q ι j).symm (i, u)) := by
  have := Fintype.ofFinite ι
  refine LinearMap.ext fun F => funext fun u => ?_
  simp [proj, inj, ← (index Q ι j).symm.sum_comp, Fintype.sum_prod_type_right, DFunLike.ite_apply]

theorem on_oper (T : ∀ j, (LocalRingAtPrime (B.p j))[X] → _) : (On 𝒜.sites).HasMap (E.op (ι := ι) (κ := κ) fun j => ofOper (T j)) := by
  simp only [op, ofOper, part_ofMatrix]; exact hasMap_ofOps fun _ _ => E.on_both _

theorem oper_eq [PolyClosed R] [Q.Linear] {T} (h : IsOper R T) (T' : ∀ j, (LocalRingAtPrime (B.p j))[X] → (LocalRingAtPrime (B.p j))[X])
    (e : ∀ᶠ j in τ.𝒰, ∀ n, T j (X ^ n) = (T' j (X ^ n)).map (LocalRingAtPrime.toQbar _)) : 𝒜.oper ι κ T = E.op fun j => ofOper (T' j) := by
  have := Fintype.ofFinite ι
  ext x k; simp only [Acts.oper, Acts.op_apply, op, ofOps_apply, ofOper, part_ofMatrix]; congr 1 with i
  have r := h.block.part (.monomials Q ι) (.monomials Q κ) k i
  have key (b : ∀ j, Matrix _ _ (LocalRingAtPrime (B.p j))) e := (𝒜.act_congr r e).trans (E.act_eq (b := b) (r.congr e))
  exact congrFun (DFunLike.congr_fun (key _ (e.mono fun j e => by ext; simp [part_eq, operMatrix, e])) fun _ => x i) ()

variable (Y : K.Mod Unit) [o : Avoids E.all Y] {U U' : E.PolynomialSubmodules κ} {k : τ → ℕ} {w : ℝ}

theorem act_le (a : E.Maps ι κ) : (E.op a).act (Y.pow ι) ≤ Y.pow κ := act_le_iff.2 fun x m => by
  have := Fintype.ofFinite ι
  rw [mem_preact, op, onMap_ofOps, ofOps_apply]; rw [Lin.Sub.mem_pow] at m ⊢; intro k
  convert sum_mem (t := univ) fun i _ => opImage_le_iff.1 (E.both.stable (fun j => E.proj k j ∘ₗ a j ∘ₗ E.inj i j) o.1) _ (m i)
  rw [Finset.sum_apply]; rfl

theorem act_ball (a : E.Maps ι κ) (t) : (E.op a).act (ball t) ≤ ball t := by simpa using E.act_le (ball t) a

instance (a : E.Maps ι κ) (X) [h : Bounded X] : Bounded ((E.op a).act X) := ⟨(h.1.act _).trans_le (E.act_ball a 0)⟩

instance (a : E.Maps ι κ) (X) [h : Full X] : Full ((E.op a).submodulePreimage X) := ⟨(h.1.submodulePreimage_mono (E.op a)).mono (act_le_iff.1 (E.act_ball a 0)) le_rfl⟩

def res (a : E.Maps ι κ) : K.Res.Map ι κ := (exists_hasValue (E.act_ball a 0)).choose

theorem red_op (a : E.Maps ι κ) : red (E.op a).graph = (E.res a).graph := (exists_hasValue (E.act_ball a 0)).choose_spec

theorem act_compLeft (a : ∀ j, End (LocalRingAtPrime (B.p j)) (E.var.Block j)) (Z : K.Mod κ) [Avoids E.sites Z] : (E.op fun j => (a j).compLeft _).act Z ≤ Z := by
  rw [op_compLeft]; exact act_diag_le (E.fst.on a) (E.fst.integral a) Z

def mod (U : E.PolynomialSubmodules κ) (Y : K.Mod Unit) : K.Mod κ := (E.op fun j => onto (E.Pol κ j) (U j)).act (Y.pow κ)

instance [Bounded Y] : Bounded (E.mod U Y) := by unfold mod; infer_instance

theorem mod_le : E.mod U Y ≤ Y.pow κ := E.act_le Y _

theorem act_le_act {a : E.Maps ι κ} {b : E.Maps μ κ} (h : ∀ᶠ j in τ.𝒰, (a j).range ≤ (b j).range) : (E.op a).act (Y.pow ι) ≤ (E.op b).act (Y.pow μ) := by
  obtain ⟨c, e⟩ := skolem.1 (h.mono fun _ => exists_factor)
  rw [← E.op_congr (a := fun j => b j ∘ₗ c j) e, ← op_comp, act_comp]; exact act_mono _ (E.act_le Y c)

theorem mod_mono (h : ∀ᶠ j in τ.𝒰, U j ≤ U' j) : E.mod U Y ≤ E.mod U' Y := E.act_le_act Y (by simpa)

theorem mod_range (a : E.Maps ι κ) : E.mod (fun j => (a j).range) Y = (E.op a).act (Y.pow ι) := le_antisymm (E.act_le_act Y (by simp)) (E.act_le_act Y (by simp))

theorem act_mod (a : E.Maps κ ι) : (E.op a).act (E.mod U Y) = E.mod (fun j => (U j).map (a j)) Y := by
  rw [mod, ← act_comp, op_comp, ← mod_range]; simp [LinearMap.range_comp]

@[simp] theorem mod_top : E.mod (fun _ => ⊤) Y = Y.pow κ := by simpa using E.mod_range (κ := κ) Y fun _ => .id

@[simp] theorem mod_bot : E.mod (fun _ => ⊥) Y = (⊥ : K.Mod κ) := by
  simpa [show (E.op fun _ => 0) = (0 : K.Map κ κ) by simpa using E.op_add (ι := κ) (κ := κ) (fun _ => 0) fun _ => 0] using E.mod_range (ι := κ) (κ := κ) Y fun _ => 0

theorem act_mod_le {a : E.Maps κ ι} {V : E.PolynomialSubmodules ι} (h : ∀ᶠ j in τ.𝒰, ∀ F ∈ U j, a j F ∈ V j) : (E.op a).act (E.mod U Y) ≤ E.mod V Y := by
  rw [act_mod]; exact E.mod_mono Y (h.mono fun _ => Submodule.map_le_iff_le_comap.2)

theorem mod_le_ker {a : E.Maps κ ι} (h : ∀ᶠ j in τ.𝒰, ∀ F ∈ U j, a j F = 0) (Z) : E.mod U Y ≤ (E.op a).submodulePreimage Z :=
  act_le_iff.1 ((E.act_mod_le (V := fun _ => ⊥) Y h).trans (by simp))

theorem mod_le_sup {V : E.PolynomialSubmodules κ} (h : ∀ᶠ j in τ.𝒰, V j ≤ U j ⊔ U' j) : E.mod V Y ≤ E.mod U Y ⊔ E.mod U' Y := by
  obtain ⟨c, e⟩ := skolem.1 <| h.mono fun j h => exists_factor (a := onto (E.Pol κ j) (V j)) (b := (onto (E.Pol κ j) (U j)).coprod (onto (E.Pol κ j) (U' j)))
    (by simpa [LinearMap.range_coprod])
  rw [mod, ← E.op_congr (a := fun j => onto (E.Pol κ j) (U j) ∘ₗ (.fst .. ∘ₗ c j) + onto (E.Pol κ j) (U' j) ∘ₗ (.snd .. ∘ₗ c j)) e, op_add]
  refine (act_add_le ..).trans (sup_le_sup ?_ ?_) <;> exact E.act_le_act Y (.of_forall fun _ => LinearMap.range_comp_le_range ..)

def times (k : τ → ℕ) (U : E.PolynomialSubmodules κ) : E.PolynomialSubmodules κ := fun j => (U j).map (((B.p j : ℕ) : LocalRingAtPrime (B.p j)) ^ k j • .id)

theorem mod_times (h : B.base.Ratio k w) : E.mod (E.times k U) Y = twist w (E.mod U Y) := by
  have := act_diag_pow (κ := κ) (E.fst.on fun j => ((B.p j : ℕ) : LocalRingAtPrime (B.p j)) ^ k j • 1) Y
  rw [E.fst.scalar h, ball_mul_eq, ← Lax.map_pow, ← op_compLeft] at this
  rw [mod.eq_1 _ U, ← act_twist, ← this, ← act_comp, op_comp, ← mod_range]; congr 1 with j : 1
  rw [times]; conv_lhs => rw [← range_onto (U j), ← LinearMap.range_comp]
  exact congrArg _ (LinearMap.ext fun F => (map_smul (onto _ (U j)) _ F).symm)

theorem ratio_len {t} (h : 0 ≤ t) : B.base.Ratio (Q.len t) (t * E.unit) := (Tendsto.mul (Q.ratio_len h) E.ratio).congr fun j => by
  have := Q.pos j; field_simp

end Plane
end RankTwoForms.Component.JetRanks

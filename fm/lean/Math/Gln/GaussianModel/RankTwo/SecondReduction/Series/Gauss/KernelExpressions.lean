import Gln.GaussianModel.RankTwo.SecondReduction.Series.Gauss.Dilation
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Gauss.Staircase
import Gln.GaussianModel.Foundations.Ultralimits.Product

noncomputable section
namespace RankTwoForms.Integers.Gauss
open GaussianFoundations GaussianFoundations.Galois Maass Planes Filter ValuedField Orbits Lin.Sub
open GaussianFoundations.Motives (Qbar)
open Maass.Reduction.ValuationRanks.Valuations (HasValue exists_value pol_eq)

variable {K : Lin} [Tensor K] [ValuedField K] {U κ : Type} [Finite κ] {θ d : ℝ}

structure IsBallClosedClass (E : ∀ {ι : Type} [Finite ι], (U → K.Mod ι) → Prop) : Prop where
  top {ι : Type} [Finite ι] : E fun _ => (ball 0 : K.Mod ι)
  inf {ι : Type} [Finite ι] {t : ℝ} {M N : U → K.Mod ι} : 0 < t → (∀ u, ball t ≤ M u ∧ ball t ≤ N u) → E M → E N → E fun u => M u ⊓ N u
  map {ι μ : Type} [Finite ι] [Finite μ] {t : ℝ} (f : Mat ι μ) {M : U → K.Mod ι} : 0 < t → E M → E fun u => (M u).map f ⊔ ball t
  comap {ι μ : Type} [Finite ι] [Finite μ] {t : ℝ} (f : Mat μ ι) {M : U → K.Mod ι} : 0 < t → (∀ u, ball t ≤ M u) → E M → E fun u => (M u).comap f ⊓ ball 0

variable (E : ∀ {ι : Type} [Finite ι], (U → K.Mod ι) → Prop)

def ReductionsMemClass (X : U → K.Sub κ) : Prop := ∀ θ > 0, E fun u => lat (X u) ⊔ ball θ

theorem raiseMod_preimage_redMod_sup_ball {G : K.Map κ κ} {G'} (v : HasValue (redMod (θ + d)).toSpec G G') (p : 0 < θ) (z : 0 ≤ d) (h : ball d ≤ G.act (ball 0)) (Z : K.Sub κ) :
    raiseMod (G'.preimage (redMod (θ + d) Z)) ⊔ ball θ = lat (G.preimage Z) ⊔ ball θ := by
  have l : (ball (θ + d) : K.Mod κ) ≤ ball θ := ball_le_ball (by linarith)
  refine le_antisymm (sup_le ?_ le_sup_right) (sup_le_sup_right (le_sup_left.trans ((raiseMod_redMod (θ := θ + d) _).ge.trans
    (raiseMod_mono fun _ m => Lin.Map.mem_preimage.2 (v.mem m (by simp))))) _)
  rw [Lin.Map.preimage, ← show redMod (θ + d) G.graph = _ from v, relPreimage, raiseMod_map .., raiseMod_inf, raiseMod_comap, raiseMod_redMod .., raiseMod_redMod ..]
  refine sup_le (map_le_iff.2 fun x m => ?_) (le_sup_of_le_right l)
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_sup.1 m.2
  obtain ⟨y, hy, c, hc, e⟩ := mem_sup.1 (mem_comap.1 m.1.1)
  obtain ⟨w, hw, r⟩ := (mem_act G).1 ((by simpa [act_ball G θ] using (twist θ).mono h : ball (θ + d) ≤ G.act (ball θ)) (sub_mem hc (mem_comap.1 (ball_le_comap .snd _ hb))))
  refine mem_sup.2 ⟨Mat.fst.app a - w, mem_inf.2 ⟨?_, sub_mem (ball_le_comap .fst _ ha.2) (ball_le_ball p.le hw)⟩,
    w + Mat.fst.app b, add_mem hw (l (ball_le_comap .fst _ hb)), by rw [map_add]; abel⟩
  have g : sub.onMap G (Mat.fst.app a) = Mat.snd.app a := by simpa using Lin.Map.mem_graph.1 ((Hom.map_graph sub (f := G)).le ha.1)
  rw [← preact_sub, mem_preact, map_sub, r, g, ← sub_add, sub_add_eq_add_sub, ← map_add, ← e, add_sub_cancel_right]; exact hy.1

namespace IsBallClosedClass
variable {E} (h : IsBallClosedClass @E) (p : 0 < θ)

def families : Families fun _ : U => K.Red θ where
  Mem V := E fun u => raiseMod (V u)
  top := by simpa using @h.top
  inf a b := by simpa using h.inf p (fun _ => ⟨ball_le_raiseMod _, ball_le_raiseMod _⟩) a b
  map a := by simpa only [raiseMod_map _ _ p] using h.map _ p a
  comap a := by simpa only [raiseMod_comap] using h.comap _ p (fun _ => ball_le_raiseMod _) a

variable (κ) in
def ring : Subring (U → K.Map κ κ) where
  carrier := {f | ∃ g, (h.families p).toClass.HasMap g ∧ ∀ u, HasValue (redMod θ).toSpec (f u) ((term u).onMap g)}
  one_mem' := ⟨1, .one, fun _ => HasValue.one.congr⟩
  zero_mem' := ⟨0, .zero, fun _ => HasValue.zero.congr⟩
  mul_mem' := fun ⟨_, a, v⟩ ⟨_, b, w⟩ => ⟨_, a.comp b, fun u => ((v u).comp (w u)).congr⟩
  add_mem' := fun ⟨_, a, v⟩ ⟨_, b, w⟩ => ⟨_, a.add b, fun u => ((v u).add (w u)).congr⟩
  neg_mem' := fun ⟨_, a, v⟩ => ⟨_, a.neg, fun u => (HasValue.zero.sub (v u)).congr⟩

theorem mem_ring {f : U → K.Map κ κ} (i : ∀ u, f u ∈ integral K κ) (r : ReductionsMemClass @E fun u => (f u).graph) : f ∈ h.ring κ p := by
  choose g v using fun u => exists_value (x := (redMod θ).toSpec) (a := f u) <| le_trans (by
    rw [pol_eq, pol_eq]; exact sub_le_sub_left ((rk_map_red_le_test _ _ p).trans (test_eq_rk _ _ p).le) _) (pol_le_iff.2 (i u))
  have e (u) : redMod θ (f u).graph = _ := v u
  exact ⟨.ofGraph (family fun u => (g u).graph) (by rw [← family_term ⊤]; simp [map_family]) (by rw [← family_term ⊥]; simp [comap_family]),
    by simpa [Class.HasMap, families, ← e, raiseMod_redMod _ p] using r θ p, fun u => (v u).trans (by rw [← Hom.map_graph]; simp)⟩

theorem each_mem {f : U → K.Map Unit Unit} : f ∈ h.ring Unit p → (fun u => each κ (f u)) ∈ h.ring κ p :=
  fun ⟨_, a, v⟩ => ⟨_, hasMap_each a, fun u => (hasValue_each (v u)).congr⟩

theorem preimage {G : U → K.Map κ κ} (g : ∀ θ (p : 0 < θ), G ∈ h.ring κ p) (z : 0 ≤ d) (l : ∀ u, ball d ≤ (G u).act (ball 0)) {Z} (r : ReductionsMemClass @E Z) :
    ReductionsMemClass @E fun u => (G u).preimage (Z u) := fun θ p => by
  have q : 0 < θ + d := by positivity
  obtain ⟨G', a, v⟩ := g _ q
  have := h.map (1 : Mat κ κ) p (a.preimage (Y := family fun u => redMod (θ + d) (Z u)) (by simpa [families, raiseMod_redMod _ q] using r _ q))
  convert this using 2 with u; dsimp only; rw [Lin.Sub.map_one, Hom.map_preimage, term_family, raiseMod_preimage_redMod_sup_ball (v u) p z (l u)]

end IsBallClosedClass

variable {τ : Scale} {Q Q' : Width τ} {R : (τ → Qbar) → Prop} [RingClosed R] (𝒥 : Ordinary (Q.mul Q') R K)

theorem dilation_integral {ϖ} (h : ϖ ∈ integral K Unit) : dilation κ 𝒥.toActs ϖ ∈ integral K κ ∧ codilation κ 𝒥.toActs ϖ ∈ integral K κ :=
  have o {a} (e : Entries R a) : 𝒥.op (plane Q Q' κ) (plane Q Q' κ) a ∈ integral K κ := act_le_ball (𝒥.red_op _ _ e) le_rfl
  have s (n : ℕ → ℕ) := (integral K κ).sum_mem (t := .range (Nat.card κ + 1)) (f := fun j => carry κ 𝒥.toActs j * each κ ϖ ^ n j) fun _ _ =>
    mul_mem (o (entries_indicator _)) (pow_mem (act_le_ball (hasValue_each (exists_hasValue h).choose_spec) le_rfl) _)
  ⟨mul_mem (o (entries_ite _)) (s _), mul_mem (s _) (o (entries_ite _))⟩

theorem ball_le_dilation (r : Q'.Ratio Q 0) {β ϖ : K.Map Unit Unit} (o : (On 𝒥.sitesᶜ).HasMap ϖ) (h : ϖ.act (ball 0) = ball 1) (b : ball 1 ≤ β.act (ball 0)) :
    ball (Nat.card κ + 1) ≤ (dilation κ 𝒥.toActs ϖ * each κ β).act (ball 0) := by
  have c {f : K.Map κ κ} (h : (On 𝒥.sites).HasMap f) := commute_each o ((compl_compl 𝒥.sites).symm ▸ h)
  have e (n : ℕ) : (each κ ϖ ^ n).act (ball 1) = ball (n + 1) := by
    induction n with
    | zero => simp
    | succ n e => rw [pow_succ', act_mul, e, act_ball, act_each_ball h]; simp
  rw [← e, ← dilation_mul_codilation r (fun j => c (hasMap_carry 𝒥.on_act j)) (c (hasMap_shear 𝒥.on_act)), act_mul, act_mul]
  refine act_mono _ ((act_le_of_integral (dilation_integral 𝒥 (h.trans_le (ball_le_ball zero_le_one))).2 1).trans ?_)
  rw [← ball_pow (ι := κ) 0, act_each, ← ball_pow (ι := κ) 1]; exact fun _ m => mem_pow.2 fun k => b (mem_pow.1 m k)

theorem IsBallClosedClass.kernel {E : ∀ {ι : Type} [Finite ι], (U → K.Mod ι) → Prop} (h : IsBallClosedClass @E) (r : Q'.Ratio Q 0) {β ϖ : U → K.Map Unit Unit}
    (o : ∀ u, (On 𝒥.sitesᶜ).HasMap (ϖ u)) (a : ∀ u, (ϖ u).act (ball 0) = ball 1) (b : ∀ u, (β u).act (ball 0) ∈ Set.Icc (ball 1) (ball 0))
    (old : ∀ {a}, Entries R a → ReductionsMemClass @E fun _ => (𝒥.op (plane Q Q' κ) (plane Q Q' κ) a).graph)
    (x : ReductionsMemClass @E fun u => (β u).graph) (y : ReductionsMemClass @E fun u => (ϖ u).graph) {Z} (z : ReductionsMemClass @E Z) :
    ReductionsMemClass @E fun u => (dilation κ 𝒥.toActs (ϖ u) * each κ (β u)).preimage (Z u) := by
  refine h.preimage (fun θ p => ?_) (by positivity) (fun u => ball_le_dilation 𝒥 r (o u) (a u) (b u).1) z
  have k {a} (e : Entries R a) := h.mem_ring p (fun _ => act_le_ball (𝒥.red_op _ _ e) le_rfl) (old e)
  convert mul_mem (mul_mem (show (fun _ => shear κ 𝒥.toActs) ∈ _ from k (entries_ite _)) ((h.ring κ p).sum_mem (t := .range (Nat.card κ + 1)) fun j _ =>
    mul_mem (show (fun _ => carry κ 𝒥.toActs j) ∈ _ from k (entries_indicator _))
      (pow_mem (h.each_mem p (h.mem_ring p (fun u => (a u).trans_le (ball_le_ball zero_le_one)) y)) j))) (h.each_mem p (h.mem_ring p (fun u => (b u).2) x)) using 1
  funext u; simp [dilation]

end RankTwoForms.Integers.Gauss

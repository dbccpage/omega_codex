import Gln.GaussianModel.RankTwo.SecondReduction.Frames.SemistableLattices.Defs
import Gln.GaussianModel.RankTwo.Foundations.TensorProducts.Length
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.Operators

noncomputable section
namespace RankTwoForms.Integers.Frames
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField

variable {K : Lin} [Tensor K] [ValuedField K] {ι κ μ ν : Type} [Finite ι] [Finite κ] [Finite μ] [Finite ν] {S T Q : Set Site} {M X Y Z : K.Mod ι}
  {B : K.Mod Unit} {J : K.Sub ι} {G : K.Sub Unit} {r δ δ' θ k : ℝ}

theorem act_product_right (a : K.Map κ μ) (Y : K.Mod ι) (Z : K.Mod κ) (h : Apart Y Z := by sites) (r : Apart Y (sub a.graph) := by sites) :
    (a.right ι).act (Y ⊡ Z) = Y ⊡ a.act Z := by
  have e (u w) : sub.onMap (a.right ι) u = w ↔ ∀ i, (sub a.graph).Rel (fun k => u (i, k)) fun m => w (i, m) := by
    simp [funext_iff]
  have flip (x y) : (sub (a.graph.reindex (.sumComm ..))).Rel y x ↔ (sub a.graph).Rel x y := by
    rw [Lax.map_reindex, Lin.Sub.Rel, Lin.Sub.Rel, mem_reindex]; exact iff_of_eq (congrArg _ (by ext (_ | _) <;> rfl))
  ext w
  rw [act_eq_relImage a, mem_product_relImage, mem_act]
  simp only [e, iff_and_self]
  rintro ⟨u, m, q⟩
  have t : (sub (a.graph.reindex (.sumComm ..))).relImage ⊤ = ⊤ := by ext; simp only [mem_relImage, flip]; simp
  have n := product_le_left_span Y Z m
  rw [← product_top, ← t] at n
  obtain ⟨-, v, n, s⟩ := (mem_product_relImage (Y := Y) (Z := ⊤) (R := a.graph.reindex (.sumComm ..))).1 n
  rwa [← (e u w).2 q, (e u v).2 fun i => (flip ..).1 (s i), ← product_top]

def along {K : Lin} (π : K.Map ν Unit) (ι : Type) [Finite ι] : K.Map (ι × ν) ι := .comp (.ofMat (.pull (·, ()))) (π.right ι)

def each {K : Lin} (b : K.Map Unit Unit) (ι : Type) [Finite ι] : K.Map ι ι := (along b ι).comp (.ofMat (.pull Prod.fst))

theorem hasMap_along {K : Lin} {P : Class K} {π : K.Map ν Unit} (h : P.HasMap π) : P.HasMap (along π ι) := .comp (.ofMat _) h.right

theorem hasMap_each {K : Lin} {P : Class K} {b : K.Map Unit Unit} (h : P.HasMap b) : P.HasMap (each b ι) := (hasMap_along h).comp (.ofMat _)

theorem act_along (π : K.Map ν Unit) (Y : K.Mod ι) (Z : K.Mod ν) (h : Apart Y Z := by sites) (r : Apart Y (sub π.graph) := by sites) :
    (along π ι).act (Y ⊡ Z) = π.act Z • Y := by
  rw [along, act_comp, act_product_right π Y Z, act_ofMat, smul_eq_product', reindex_eq_map]; rfl

theorem act_each (b : K.Map Unit Unit) (B : K.Mod Unit) (Y : K.Mod ι) (h : Apart Y B := by sites) (r : Apart Y (sub b.graph) := by sites) :
    (each b ι).act (B • Y) = b.act B • Y := by
  rw [← act_along b Y B, each, act_comp, act_ofMat, smul_eq_product']
  exact congrArg _ ((reindex_eq_map (Equiv.prodPUnit ι).symm _).symm.trans (by ext; simp [Function.comp_def]))

theorem act_smul (a : K.Map ι κ) (B : K.Mod Unit) (Y : K.Mod ι) (h : Apart B Y := by sites) (r : Apart B (sub a.graph) := by sites) :
    a.act (B • Y) = B • a.act Y := by
  rw [smul_eq_product, smul_eq_product, ← act_product_right a B Y]
  ext w
  simp only [mem_act, mem_reindex]
  exact ⟨fun ⟨u, m, e⟩ => ⟨_, m, by ext; simp [← e]⟩, fun ⟨u, m, e⟩ => ⟨fun i => u ((), i), m, funext fun k => by simpa using congrFun e ((), k)⟩⟩

theorem len_act_sup (a : K.Map ι κ) (X Y : K.Mod ι) (J : K.Sub κ) (w : X ≲ Y := by within) :
    len (a.act X) (a.act Y ⊔ sub J) = len X (Y ⊔ sub (a.preimage J)) := by
  have e : a.act (sub (a.preimage J)) = a.act ⊤ ⊓ sub J := by rw [← act_inf_preact]; simp
  rw [← len_inf_of_le (act_mono a (le_top (a := X))), sup_inf_assoc_of_le _ (act_mono a le_top), inf_comm, ← e, ← act_sup, len_act_act a _ _, sup_of_le_left]
  exact le_sup_of_le_right (sub_le_sub_iff_le.2 fun x m => by simp_all)

def Stable (T : Set Site) (B : K.Mod Unit) (J : K.Sub ι) (r δ θ : ℝ) (M : K.Mod ι) : Prop :=
  ∀ Y ≤ M, Lies Tᶜ Y → twist θ M ≤ Y → len (B • M) (B • Y ⊔ sub J) ≤ r * len M Y + δ * θ

theorem Stable.mono (h : Stable T B J r δ θ M) (l : δ ≤ δ') (p : 0 ≤ θ) : Stable T B J r δ' θ M := fun Y a b c => (h Y a b c).trans (by gcongr)

theorem stable_each {b : K.Map Unit Unit} (o : On T b.graph) (s : Lies T B) (m : Lies Tᶜ M) :
    Stable T (b.act B) J r δ θ M ↔ Stable T B ((each b ι).preimage J) r δ θ M :=
  forall₄_congr fun Y _ y l => by rw [← act_each b B M, ← act_each b B Y, len_act_sup _ _ _ _ (.smul .rfl ⟨_, l⟩)]

theorem stable_act {a : K.Map ι κ} {J : K.Sub κ} (o : On Tᶜ a.graph) (s : Lies T B) (m : Lies Tᶜ M) (p : 0 ≤ r) (q : 0 ≤ θ) :
    Stable T B J r δ θ (a.act M) ↔ Stable T B (a.preimage J) r δ θ M := by
  have e {Y} (y : Lies Tᶜ Y) (l : twist θ M ≤ Y) : len (B • a.act M) (B • a.act Y ⊔ sub J) = len (B • M) (B • Y ⊔ sub (a.preimage J)) := by
    rw [← act_smul a B M, ← act_smul a B Y, len_act_sup _ _ _ _ (.smul .rfl ⟨_, l⟩)]
  refine ⟨fun h Y i y l => ?_, fun h Y i y l => ?_⟩
  · rw [← e y l]
    refine (h _ (act_mono a i) (Lies.act y o) (act_twist a .. ▸ act_mono a l)).trans ?_
    linear_combination r * len_act_le a M Y
  · have y' : Lies Tᶜ (M ⊓ a.submodulePreimage Y) := Class.inf _ m (Lies.lies_submodulePreimage y o)
    have l' : twist θ M ≤ M ⊓ a.submodulePreimage Y := le_inf (ValuedField.twist_le _ q) (act_le_iff.1 (by simpa))
    have k := h _ inf_le_left y' l'
    rwa [← e y' l', act_inf_preact, inf_of_le_right i, len_inf, show len M (a.submodulePreimage Y) = len (a.act M) Y from ?_] at k
    have w : M ≲ a.submodulePreimage Y := ⟨_, l'.trans inf_le_right⟩
    rw [← len_inf_of_le (act_mono a (le_top (a := M))), inf_comm, ← act_inf_preact, top_inf_eq, len_act_act a _ _, sup_of_le_left]
    exact (preact_sub a ⊥).ge.trans (preact_mono a (by simp))

theorem exists_move_avoiding (c : T.Countable) (q : Q.Countable) (Z : K.Mod κ) (z : Lies Qᶜ Z) (y : Lies Tᶜ Y) :
    ∃ g, (∀ s ∈ T, g s = s) ∧ move g Z = Z ∧ Lies (T ∪ Q)ᶜ (move g Y) := by
  obtain ⟨S, l, s, z⟩ := Lies.exists_countable z
  obtain ⟨R, rfl⟩ := ValuedField.exists_image Y
  obtain ⟨g, U, f, -, _, _, o⟩ := exists_perm_fresh (c.union s) q R
  have a : Lies Tᶜ (move g ((sub R).relImage (ball 0))) :=
    lies_move.2 (Lies.mono y fun a m => by have := f (g a); have := g.injective (a₁ := g a) (a₂ := a); grind)
  have b : Lies (T ∪ S ∪ U) (move g ((sub R).relImage (ball 0))) := by simpa [ValuedField.move_sub] using Class.relImage _ (lies_sub.2 o) (lies_ball _ 0)
  refine ⟨g, fun s m => f s (.inl m), Lies.fixed (Lies.inr z) f, ?_⟩
  generalize move g ((sub R).relImage (ball 0)) = V at *
  sites

theorem stable_of_len (c : T.Countable) (g : On (T ∪ Q) G) (m : Lies (T ∪ Q)ᶜ M) (j : On Qᶜ J)
    (h : len M (M ⊓ (sub G).pow ι ⊔ sub J ⊔ twist θ M) ≤ δ * θ) : Stable T (ball 0) J (rk G) δ θ M := fun Y i y l => by
  obtain ⟨S, _, s, o⟩ := On.exists_countable g
  obtain ⟨σ, -, e, off⟩ := exists_move_avoiding c (s.mono (Set.inter_subset_left (t := Q))) (M.prod (sub J)) (by sites) y
  rw [Lax.map_prod, prod_inj] at e
  rw [ball_smul, ball_smul, twist_zero, twist_zero, ← len_move σ, ← len_move σ M Y, Hom.map_sup, e.1, e.2]
  rw [← move_le_move_iff (g := σ), move_twist, e.1] at l
  generalize move σ Y = Y at *
  have a := len_smul_right (lat G) M Y
  rw [lat_smul, lat_smul, fibreRank_lat, len_inf_of_le inf_le_right] at a
  have b := len_triangle M (M ⊓ (sub G).pow ι ⊔ sub J ⊔ twist θ M) (Y ⊔ sub J)
  rw [len_sup_of_le (le_sup_of_le_left l)] at b
  linarith [len_sup_right (M ⊓ (sub G).pow ι) Y (sub J)]

theorem gens_sup_ball_le {N : K.Mod ι} (p : 0 < k) (m : M ≤ ball 0) (z : Z ≤ ball 0) (j : sub J ≤ N) (l : M ≤ N ⊔ Z ⊔ ball (k + k)) :
    k * gens (M ⊔ ball k) N ≤ len (ball 0) (M ⊔ Z ⊔ ball (k + k)) + 2 * len Z (sub J ⊔ ball (k + k)) := by
  have le : (ball (k + k) : K.Mod ι) ≤ ball k := ball_le_ball (by linarith)
  have a : gens M (ball k ⊔ N) ≤ gens (twist k Z) (sub J ⊔ ball (k + k)) := calc
    _ ≤ gens (Z ⊔ (ball k ⊔ N)) (ball k ⊔ N) := gens_mono (by order) le_rfl
    _ ≤ gens Z (sub J ⊔ ball k) := by rw [gens_sup]; exact gens_anti _ (by order)
    _ = _ := by rw [← gens_twist k]; simp
  have b : gens (ball k) N = gens (twist k (ball 0)) (N ⊔ ball (k + k)) := by simp [p]
  have c := len_triangle (ball 0) (M ⊔ Z ⊔ ball (k + k)) (N ⊔ ball (k + k))
  have d : len (M ⊔ Z ⊔ ball (k + k)) (N ⊔ ball (k + k)) ≤ len Z (sub J ⊔ ball (k + k)) :=
    (len_mono_left (Y := Z ⊔ (N ⊔ ball (k + k))) (by order) _).trans (by rw [len_sup]; gcongr)
  linear_combination k * (gens_sup_le M (ball k) N + a + b) + c + d + mul_gens_le_len Z (sub J ⊔ ball (k + k)) p.le +
    mul_gens_le_len (ball 0) (N ⊔ ball (k + k)) p.le

end RankTwoForms.Integers.Frames

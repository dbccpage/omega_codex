import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Subquotient.KoszulComparison

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
open CategoryTheory GaussianFoundations.Laurent QuaternionForms RamanujanBound Finset Submodule Products Products.Rough Filter Topology
open Function (Injective)

variable {G B S K : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [OpField K]
  (M : GrMod 𝒜 (ModuleCat.{0} Kᵐᵒᵖ)) (C : AddSubmonoid G) {a b c e g h : G} {s t : B} {k : ℕ} {u v : ℝ × ℝ × ℝ}

structure Injects (g : G) (s : B) : Prop where
  convex : g ∈ C
  mem : s ∈ 𝒜 g
  inj ⦃a b : G⦄ : a ∈ C → a + g = b → Injective (M.act a b s)

structure Pencil (e : G) where
  z : Fin 2 → Subring.center B
  mem (j : Fin 2) : (z j).1 ∈ 𝒜 e
  first : Injects M C e (z 0)
  onto ⦃a b c : G⦄ : a ∈ C → a + e = b → b + e = c → ∀ u, ∃ v w, M.act b c (z 0) v + M.act b c (z 1) w = u

structure Broad (e : G) where
  g : G
  y : Subring.center B
  s : B
  den : Injects M C g y
  num : Injects M C (e + g) s
  range ⦃a b c : G⦄ : a ∈ C → b ∈ C → a + e = b → b + g = c → ∀ v, ∃ w, M.act b c y w = M.act a c s v
  mul ⦃h : G⦄ : e + h ∈ C → ∀ x ∈ 𝒜 h, ∃ r ∈ 𝒜 (e + h), x * s = y * r

def Rate (f : ℝ × ℝ × ℝ → ℝ) (r : ℝ) : Prop := Tendsto (fun v : ℕ × ℕ => f (0, v.1, v.2) / (v.1 * v.2)) atTop (𝓝 r)

structure Surface (deg : ℝ × ℝ × ℝ →+ G) : Prop where
  unit ⦃u : ℝ × ℝ × ℝ⦄ : 0 ≤ u → ∃ y : Subring.center B, Injects M C (deg u) y
  pencil (n : ℕ) : ∀ u ∈ [(0, 1, 0), (0, 0, 1)], Nonempty (Pencil M C (deg (n • u)))
  rate : ∀ a ∈ C, ∃ r, Rate (fun u => dm (⊤ : Submodule Kᵐᵒᵖ (M.obj (a + deg u)))) r

variable {M C} {deg : ℝ × ℝ × ℝ →+ G}

theorem act_comm (y : Subring.center B) (m : y.1 ∈ 𝒜 g) (n : s ∈ 𝒜 h) {b'} (p : a + g = b) (q : a + h = b') (v) :
    M.act b c s (M.act a b y v) = M.act b' c y (M.act a b' s v) := by rw [act_act m p, act_act n q, Subring.mem_center_iff.1 y.2]

theorem Injects.mul (x : Injects M C g s) (y : Injects M C h t) : Injects M C (g + h) (s * t) := ⟨add_mem x.1 y.1, SetLike.mul_mem_graded x.2 y.2, fun a b m e v w k =>
  y.inj m rfl (x.inj (b := b) (add_mem m y.1) (by rw [← e]; abel) (by rwa [act_act y.2 rfl, act_act y.2 rfl]))⟩

namespace Broad
variable (τ : Broad M C e)

theorem exists_app (a b) : ∃ f : M.obj a →ₗ[Kᵐᵒᵖ] M.obj b, a ∈ C → b ∈ C → a + e = b → ∀ v, M.act b (b + τ.g) τ.y (f v) = M.act a _ τ.s v := by
  obtain ⟨p, q, r⟩ | n := em (a ∈ C ∧ b ∈ C ∧ a + e = b); swap; exact ⟨0, fun p q r => (n ⟨p, q, r⟩).elim⟩
  choose f k using τ.range p q r rfl
  exact ⟨⟨⟨f, fun _ _ => τ.den.inj q rfl (by simp [k])⟩, fun _ _ => τ.den.inj q rfl (by simp [k])⟩, fun _ _ _ => k⟩

def app (a b : G) := (τ.exists_app a b).choose

variable (p : a ∈ C) (q : b ∈ C) (r : a + e = b)
include p q r

theorem den_app (v) : M.act b (b + τ.g) τ.y (τ.app a b v) = M.act a _ τ.s v := (τ.exists_app a b).choose_spec p q r v

theorem injective : Injective (τ.app a b) := fun v w k => τ.num.inj (b := b + τ.g) p (by rw [← r, add_assoc]) (by rw [← τ.den_app p q r, k, τ.den_app p q r])

theorem act_app {o x} (z : Subring.center B) (i : z.1 ∈ 𝒜 g) (j : x ∈ 𝒜 h) (m : t ∈ 𝒜 (e + (h + g))) (eq : x * z * τ.s = τ.y * t) (convex : c ∈ C) (k : o + g = a) (l : b + h = c)
    (v) : M.act b c x (τ.app a b (M.act o a z v)) = M.act o c t v := τ.den.inj convex rfl <| by
  rw [← act_comm τ.y τ.den.2 j rfl l, τ.den_app p q r, act_act τ.num.2 (by rw [← r, add_assoc]), act_act i k, act_act m (by rw [← l, ← r, ← k]; abel), ← eq, mul_assoc,
    mul_assoc, Subring.mem_center_iff.1 z.2]

end Broad

section
variable (m : h ∈ C)
include m

theorem Injects.total (x : Injects M C g s) : Injects (Rough.total k M h) C g s :=
  ⟨x.1, x.2, fun _ _ p e _ _ k => funext fun T => x.inj (add_mem p (nsmul_mem m #T)) (by rw [← e]; abel) (congrFun k T)⟩

def Pencil.total (x : Pencil M C e) : Pencil (Rough.total k M h) C e := by
  refine ⟨x.z, x.mem, x.first.total m, ?_⟩
  rintro a _ _ p rfl rfl
  intro u
  choose v w k using fun T => x.onto (add_mem p (nsmul_mem m #T)) (add_right_comm ..) (add_right_comm ..) (u T)
  exact ⟨v, w, funext k⟩

def Broad.total (τ : Broad M C e) : Broad (Rough.total k M h) C e := ⟨τ.g, τ.y, τ.s, τ.den.total m, τ.num.total m, by
  rintro a _ _ p q rfl rfl v
  choose w k using fun T => τ.range (add_mem p (nsmul_mem m #T)) (add_mem q (nsmul_mem m #T)) (add_right_comm ..) (add_right_comm ..) (v T)
  exact ⟨w, funext k⟩, τ.mul⟩

theorem Surface.total [HasLengths M] (F : Surface M C deg) : Surface (Rough.total k M h) C deg :=
  ⟨fun _ p => (F.unit p).imp fun _ => .total m, fun n u i => (F.pencil n u i).map (.total m), fun a p => by
    choose r l using fun T : Finset (Fin k) => F.rate _ (add_mem p (nsmul_mem m #T))
    refine ⟨_, (tendsto_finsetSum univ fun T _ => l T).congr fun v => (sum_div ..).symm.trans (congrArg (· / _) (.trans ?_ (congrArg₂ ex (pi_top .univ) pi_univ_bot)))⟩
    rw [ex_pi]; exact sum_congr rfl fun _ _ => congrArg (fun a => dm (⊤ : Submodule Kᵐᵒᵖ (M.obj a))) (add_right_comm ..)⟩

end

variable [HasLengths M]

def secondDifference₂ (N : GradedSubmodules M) (a e : G) : ℝ := dm (N.1 (a + e + e)) + dm (N.1 a) - 2 * dm (N.1 (a + e))

theorem Pencil.ex_le (x : Pencil M C e) (p : a ∈ C) (q : a + e = b) (r : b + e = c) :
    ex ((M.act b c (x.z 0)).hom.range.comap (M.act b c (x.z 1)).hom) (M.act a b (x.z 0)).hom.range = -secondDifference₂ (⊤ : GradedSubmodules M) a e := by
  have dim {a b} (p : a ∈ C) (q : a + e = b) : dm (M.act a b (x.z 0)).hom.range = dm (⊤ : Submodule Kᵐᵒᵖ (M.obj a)) := by
    rw [← Submodule.map_top, length_map_of_injective (x.first.inj p q)]
  have := ex_map (M.act b c (x.z 1)).hom ⊤ (M.act b c (x.z 0)).hom.range
  rw [ex_eq', ex_of_le le_top, Submodule.map_top, sup_comm, show _ ⊔ (M.act b c (x.z 1)).hom.range = ⊤ from eq_top_iff.2 fun u _ =>
    let ⟨v, w, k⟩ := x.onto p q r u; mem_sup.2 ⟨_, LinearMap.mem_range_self (M.act b c (x.z 0)).hom v, _, ⟨w, rfl⟩, k⟩, dim (q ▸ add_mem p x.first.1) r] at this
  rw [ex_of_le (by rintro _ ⟨v, rfl⟩; exact ⟨_, act_comm _ (x.mem 1) (x.mem 0) q q v⟩), dim p q]
  subst q r
  simp only [secondDifference₂, GradedSubmodules.top_apply]; linarith

theorem Pencil.koszulDefect_le_secondDifference (x : Pencil M C e) (N : GradedSubmodules M) (p : a ∈ C) : submoduleKoszulLength x.z e N a ≤
    2 * dm ((N.1 (a + e)).comap (M.act a _ (x.z 0)).hom) - 2 * dm (N.1 a) + secondDifference₂ N a e - 2 * secondDifference₂ (⊤ : GradedSubmodules M) a e := by
  let π (T : Finset (Fin 2)) := LinearMap.proj (R := Kᵐᵒᵖ) (φ := fun T : Finset (Fin 2) => M.obj (a + #T • e)) T
  let Z := chains e N 0 a ⊓ (Whole.diff M x.z e a).ker
  have last {v} (m : v ∈ Z) : M.act (a + 1 • e) (a + 2 • e) (x.z 0) (v {1}) = M.act (a + 1 • e) (a + 2 • e) (x.z 1) (v {0}) := by
    have := congrFun (show Whole.diff M x.z e a v = 0 from m.2) univ
    rw [Whole.diff_apply, Fin.sum_univ_two, show Koszul.sign (0 : Fin 2) univ = 1 by decide, show Koszul.sign (1 : Fin 2) univ = -1 by decide, one_zsmul,
      neg_one_zsmul] at this
    exact add_neg_eq_zero.1 this
  have one : dm (Z.map (π {0})) ≤ dm ((N.1 (a + 1 • e)).comap (M.act a _ (x.z 0)).hom) - secondDifference₂ (⊤ : GradedSubmodules M) a e := by
    let V : Submodule Kᵐᵒᵖ (M.obj (a + 1 • e)) := Z.map (π {0})
    have near := (ex_mono (U := V) (by rintro _ ⟨v, m, rfl⟩; exact ⟨_, last m⟩) le_rfl).trans_eq (x.ex_le (b := a + 1 • e) (c := a + 2 • e) p (by simp) (by module))
    have le : V ≤ N.1 _ := by rintro _ ⟨v, m, rfl⟩; exact (mem_chains.1 m.1 {0}).1
    rw [← length_map_of_injective (f := (M.act a (a + 1 • e) (x.z 0)).hom) (x.first.inj p (by simp)), Submodule.map_comap_eq, inf_comm]
    rw [ex_eq] at near
    change dm V ≤ _; linarith [dim_submodule_mono (inf_le_inf_right (M.act a (a + 1 • e) (x.z 0)).hom.range le)]
  have two : dm ((Z ⊓ (π {0}).ker).map (π univ)) ≤ dm (N.1 (a + 2 • e)) := dim_submodule_mono (map_le_iff_le_comap.2 fun _ m => (mem_chains.1 m.1.1 univ).1)
  have zero : dm (Z ⊓ (π {0}).ker ⊓ (π univ).ker) = 0 := Rk.real_eq_zero fun v ⟨⟨m, (i : v {0} = 0)⟩, j⟩ => funext fun T => by
    obtain rfl | rfl | rfl | rfl := (by decide : ∀ T : Finset (Fin 2), T = {0} ∨ T = univ ∨ T = {1} ∨ T = ∅) T
    exacts [i, j, x.first.inj (a := a + 1 • e) (b := a + 2 • e) (add_mem p (nsmul_mem x.first.1 1)) (by module) ((last m).trans (by simp [i])),
      x.first.inj (a := a + 0 • e) (b := a + 1 • e) (by simpa) (by simp) ((diff_singleton v 0).symm.trans ((congrFun m.2 _).trans (map_zero _).symm))]
  have all : dm (chains (k := 2) e N 0 a) = dm (N.1 (a + 0 • e)) + 2 * dm (N.1 (a + 1 • e)) + dm (N.1 (a + 2 • e)) := by
    rw [chains_zero, dm, ← pi_univ_bot, ex_pi]
    exact (sum_powerset_apply_card (fun j => dm (N.1 (a + j • e))) (x := (univ : Finset (Fin 2)))).trans (by simp [sum_range_succ])
  rw [one_nsmul] at one all
  rw [two_nsmul, ← add_assoc] at two all
  rw [zero_nsmul, add_zero] at all
  rw [dim_map_eq_sub_dim_inf_ker] at one two
  rw [submoduleKoszulLength, homol, dim_map_eq_sub_dim_inf_ker, secondDifference₂]; linarith

variable (M) in
def IsKept (V : ∀ a, Submodule Kᵐᵒᵖ (M.obj a)) : Prop := ∀ ⦃a b⦄ ⦃y : Subring.center B⦄, y.1 ∈ 𝒜 (b - a) → (V a).map (M.act a b y).hom ≤ V b

theorem Surface.double (F : Surface M C deg) {V} (kept : IsKept M V) (m : u ∈ [(0, 1, 0), (0, 0, 1)]) (p : a ∈ C) (n j : ℕ) :
    ex ⊤ (V (a + deg ((2 ^ j * n) • u))) ≤ 2 ^ j * ex ⊤ (V (a + deg (n • u))) := by
  induction j with
  | zero => rw [pow_zero, one_mul]; simp
  | succ j ih =>
    obtain ⟨x⟩ := F.pencil (2 ^ j * n) u m
    rw [show a + deg ((2 ^ (j + 1) * n) • u) = a + deg ((2 ^ j * n) • u) + deg ((2 ^ j * n) • u) by simp only [map_nsmul]; module]
    generalize deg ((2 ^ j * n) • u) = e at x ih
    refine (ex_mono (U' := ⨆ i, map (M.act (a + e) _ (x.z i)).hom ⊤) (fun u _ => ?_) le_rfl).trans ((ex_iSup_le ..).trans ((sum_le_card_nsmul _ _ _ fun i _ =>
      ((ex_mono le_rfl (kept (by simpa using x.mem i))).trans (ex_map_le ..)).trans ih).trans_eq (by simp; ring)))
    obtain ⟨v, w, rfl⟩ := x.onto p rfl rfl u
    exact add_mem (mem_iSup_of_mem 0 ⟨v, trivial, rfl⟩) (mem_iSup_of_mem 1 ⟨w, trivial, rfl⟩)

end FormsAsCovers.Summit.Fibres.Finer.FibreRefinement

import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.NearlyRegular.KoszulHomology

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace FormsAsCovers.Summit.Products.Rough
open CategoryTheory GaussianFoundations.Laurent QuaternionForms RamanujanBound Finset

variable {G B S K : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [OpField K] {k p : ℕ}
  {M N : GrMod 𝒜 (ModuleCat.{0} Kᵐᵒᵖ)} {x y y' z : Fin k → Subring.center B} {a e e' h s E : G} {Z Z' : GradedSubmodules M} {δ : ℝ}

theorem ex_chase {V V' U U' : Type} [AddCommGroup V] [Module Kᵐᵒᵖ V] [AddCommGroup V'] [Module Kᵐᵒᵖ V'] [AddCommGroup U] [Module Kᵐᵒᵖ U] [AddCommGroup U'] [Module Kᵐᵒᵖ U']
    [Finite' K V'] [Finite' K U'] (D : V' →ₗ[Kᵐᵒᵖ] V') (f : V' →ₗ[Kᵐᵒᵖ] U') (A : Submodule Kᵐᵒᵖ V') {L Q C} (l : L ≤ A.map f) (q : D.range.map f ≤ Q) (c : A.map D ≤ C) :
    ex L Q ≤ ex C (f.ker.map D) + ex D.ker D.range := by
  refine (ex_mono l q).trans ?_
  rw [ex_map, Submodule.comap_map_eq]
  refine (ex_triangle _ (f.ker ⊔ D.ker) _).trans (add_le_add ?_ ?_)
  · rw [← Submodule.comap_map_eq, ← ex_map]; exact ex_mono c le_rfl
  · rw [← Submodule.comap_map_eq f, sup_comm, ← Submodule.comap_map_eq f]; exact (ex_comap_le ..).trans (ex_map_le ..)

theorem prod_deg (deg : ∀ i, (y i).1 ∈ 𝒜 h) (T : Finset (Fin k)) : (∏ i ∈ T, y i).1 ∈ 𝒜 (#T • h) := by
  induction T using Finset.cons_induction with
  | empty => simpa using SetLike.one_mem_graded 𝒜
  | cons i T _ m => rw [prod_cons, card_cons, succ_nsmul']; exact SetLike.mul_mem_graded (deg i) m

variable (M y) in
def rise (e e' a : G) : (∀ T : Finset (Fin k), M.obj (a + #T • e)) →ₗ[Kᵐᵒᵖ] ∀ T : Finset (Fin k), M.obj (a + #T • e') := .piMap fun T => (M.act _ _ (∏ i ∈ T, y i).1).hom

theorem rise_apply (v T) : rise M y e e' a v T = M.act _ _ (∏ i ∈ T, y i).1 (v T) := rfl

theorem rise_rise (deg : ∀ i, (y i).1 ∈ 𝒜 h) (eq : e + h = e') (v) : rise M y' e' E a (rise M y e e' a v) = rise M (y' * y) e E a v := funext fun T => by
  simp only [rise_apply, Pi.mul_apply, prod_mul_distrib]; exact act_act (prod_deg deg T) (by rw [← eq]; module) ..

theorem rise_diff (dy : ∀ i, (y i).1 ∈ 𝒜 h) (dz : ∀ i, (z i).1 ∈ 𝒜 e) (eq : e + h = E) (v) :
    rise M y e E a (Whole.diff M z e a v) = Whole.diff M (y * z) E a (rise M y e E a v) := funext fun T => by
  rw [rise_apply, Whole.diff_apply, Whole.diff_apply, map_sum]
  refine sum_congr rfl fun i m => ?_
  rw [map_zsmul]
  refine congrArg _ ((act_act (dz i) (by rw [← card_erase_add_one m]; module) ..).trans (.trans ?_ (act_act (prod_deg dy _) (by rw [← eq]; module) ..).symm))
  have : (∏ i ∈ T, y i) * z i = y i * z i * ∏ i ∈ T.erase i, y i := by rw [← mul_prod_erase T y m]; ring
  exact congr(M.act _ _ ($this).1 _)

variable (z y x) in
def homologyMapRank (e E : G) (Z : GradedSubmodules M) (p : ℕ) (a : G) : ℝ :=
  ex ((chains e Z p a ⊓ (Whole.diff M z e a).ker).map (rise M y e E a)) ((chains E Z 0 a).map (Whole.diff M x E a))

theorem cycleDefect_twist : homologyMapRank x y z e E (twist Z s) p a = homologyMapRank x y z e E Z p (a + s) := by
  let f (b c : Finset (Fin k) → G) := ex ((Submodule.pi .univ (fun T => if p ≤ #T then Z.1 (b T) else ⊥) ⊓ (Model.block M b b fun U T => (Koszul.coef z U T).1).ker).map
    (.piMap fun T => (M.act (b T) (c T) (∏ i ∈ T, y i).1).hom)) ((Submodule.pi .univ fun T => if 0 ≤ #T then Z.1 (c T) else ⊥).map (Model.block M c c fun U T => (Koszul.coef x U T).1))
  exact congrArg₂ f (funext fun T => add_right_comm a (#T • e) s) (funext fun T => add_right_comm a (#T • E) s)

theorem tail_twist : tail z e (twist Z s) p a = tail z e Z p (a + s) := by
  let f (b : Finset (Fin k) → G) := letI D := Model.block M b b fun U T => (Koszul.coef z U T).1
    ex (Submodule.pi .univ (fun T => if p ≤ #T then Z.1 (b T) else ⊥) ⊓ D.ker) ((Submodule.pi .univ fun T => if 0 ≤ #T then Z.1 (b T) else ⊥).map D)
  exact congrArg f (funext fun T => add_right_comm a (#T • e) s)

variable [HasLengths M] [HasLengths N]

theorem cycleDefect_map_le (dy : ∀ i, (y i).1 ∈ 𝒜 h) (dz : ∀ i, (z i).1 ∈ 𝒜 e) (eq : e + h = E) (mul : y * z = x) (f : M ⟶ N) (p a) :
    homologyMapRank x y z e E (GradedSubmodules.map f ⊤) p a ≤ homologyMapRank x y z e E (pre f ⊥) (p + 1) a + submoduleKoszulLength x E (⊤ : GradedSubmodules M) a := by
  subst mul
  have dx i : ((y * z) i).1 ∈ 𝒜 E := by rw [← eq, add_comm]; exact SetLike.mul_mem_graded (dy i) (dz i)
  have top : chains (k := k) E (⊤ : GradedSubmodules M) 0 a = ⊤ := chains_zero.trans (Submodule.pi_top _)
  rw [← tail_zero dx, tail, homologyMapRank, homologyMapRank, ← top_inf_eq (pre f ⊥), chains_ker, chains_ker, chains_map, chains_map, top, top_inf_eq, top_inf_eq, Submodule.map_top, Submodule.map_top]
  refine ex_chase (V := M.obj a) (U := M.obj a) _ (onChains f E a) ((chains e ⊤ p a ⊓ (onChains f e a).ker.comap (Whole.diff M z e a)).map (rise M y e E a)) ?_ ?_ ?_
  · rintro _ ⟨_, ⟨⟨v, m, rfl⟩, c⟩, rfl⟩
    exact ⟨_, ⟨v, ⟨m, (onChains_diff f v).trans c⟩, rfl⟩, funext fun T => hom_act f _ _⟩
  · rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩; exact ⟨_, ⟨v, rfl⟩, (onChains_diff f v).symm⟩
  · rintro _ ⟨_, ⟨v, m, rfl⟩, rfl⟩; exact ⟨_, ⟨⟨diff_mem m.1, m.2⟩, diff_diff dz v⟩, rise_diff dy dz eq v⟩

theorem cycleDefect_mul_le (dy : ∀ i, (y i).1 ∈ 𝒜 h) (dz : ∀ i, (z i).1 ∈ 𝒜 e) (eq : e + h = e') (l : Z ≤ Z') (kill : ∀ i a, ∀ v ∈ Z'.1 a, M.act a (a + h) (y i) v ∈ Z.1 _) (p a) :
    homologyMapRank x (y' * y) z e E Z' (p + 1) a ≤ homologyMapRank x y' (y * z) e' E Z (p + 1) a := by
  refine ex_mono ?_ (Submodule.map_mono (chains_mono l))
  rintro _ ⟨v, ⟨m, c⟩, rfl⟩
  refine ⟨_, ⟨mem_chains.2 fun T => ?_, (rise_diff dy dz eq v).symm.trans ((congrArg _ c).trans (map_zero _))⟩, rise_rise dy eq v⟩
  have zero (l : #T < p + 1) : rise M y e e' a v T = 0 := by rw [rise_apply, (mem_chains.1 m T).2 l, map_zero]
  refine ⟨?_, zero⟩
  obtain rfl | ⟨i, n⟩ := T.eq_empty_or_nonempty
  · rw [zero (by simp)]; exact zero_mem _
  · rw [rise_apply, ← prod_erase_mul T y n]
    exact Set.mem_of_eq_of_mem (act_act (dy i) rfl _ _).symm (GradedSubmodules.act_mem Z (kill i _ _ (mem_chains.1 m T).1) _ _)

variable (z) in
def socle (e : G) (Z : GradedSubmodules M) (a : G) : ℝ := ex (⨅ i, (Z.1 (a + e)).comap (M.act a _ (z i)).hom) (Z.1 a)

theorem socle_le_cycleDefect_add (dy : ∀ i, (y i).1 ∈ 𝒜 h) (dz : ∀ i, (z i).1 ∈ 𝒜 e) (eq : e + h = E) (mul : y * z = x) (Z : GradedSubmodules M) (a) :
    socle z e Z a ≤ homologyMapRank x y z e E Z 1 a + submoduleKoszulLength x E (⊤ : GradedSubmodules M) a := by
  subst mul
  have dx i : ((y * z) i).1 ∈ 𝒜 E := by rw [← eq, add_comm]; exact SetLike.mul_mem_graded (dy i) (dz i)
  have one := SetLike.one_mem_graded 𝒜
  let j : M.obj a →ₗ[Kᵐᵒᵖ] ∀ T : Finset (Fin k), M.obj (a + #T • e) := .pi fun T => if T = ∅ then (M.act _ _ 1).hom else 0
  let q : (∀ T : Finset (Fin k), M.obj (a + #T • E)) →ₗ[Kᵐᵒᵖ] M.obj a := (M.act _ a 1).hom ∘ₗ .proj (φ := fun T : Finset (Fin k) => M.obj (a + #T • E)) ∅
  have back v : q (rise M y e E a (j v)) = v := by
    change M.act _ a 1 (M.act _ _ 1 (M.act _ _ 1 v)) = v
    rw [act_act one (by simp), act_act one (by simp)]; simp
  rw [← tail_zero dx, tail, show chains (k := k) E (⊤ : GradedSubmodules M) 0 a = ⊤ from chains_zero.trans (Submodule.pi_top _), top_inf_eq, Submodule.map_top, socle]
  conv_lhs => rw [← (Z.1 a).ker_mkQ, LinearMap.ker, ← ex_map]
  refine (ex_chase (V := M.obj a) (U := M.obj a) (Whole.diff M (y * z) E a) ((Z.1 a).mkQ ∘ₗ q)
    ((⨅ i, (Z.1 (a + e)).comap (M.act a _ (z i)).hom).map (rise M y e E a ∘ₗ j)) ?_ ?_ le_rfl).trans (add_le_add (ex_mono ?_ (Submodule.map_mono fun v m => ?_)) le_rfl)
  · rintro _ ⟨v, m, rfl⟩; exact ⟨_, ⟨v, m, rfl⟩, congrArg (Z.1 a).mkQ (back v)⟩
  · rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
    change (Z.1 a).mkQ (M.act _ a 1 (Whole.diff M (y * z) E a v ∅)) = 0
    rw [Whole.diff_apply, sum_empty, map_zero, map_zero]
  · rintro _ ⟨_, ⟨v, m, rfl⟩, rfl⟩
    refine ⟨_, ⟨mem_chains.2 fun T => ?_, diff_diff dz _⟩, rise_diff dy dz eq (j v)⟩
    rw [Whole.diff_apply]
    refine ⟨sum_mem fun i n => zsmul_mem ?_ _, fun l => sum_eq_zero fun i n => absurd (card_pos.2 ⟨i, n⟩) (by omega)⟩
    simp only [j, LinearMap.pi_apply]
    split_ifs with c
    · rw [act_act one (by simp [c]), mul_one, ← one_mul (z i).1, ← act_act (dz i) rfl]; exact GradedSubmodules.act_mem Z ((Submodule.mem_iInf _).1 m i) _ _
    · rw [LinearMap.zero_apply, map_zero]; exact zero_mem _
  · exact (Submodule.Quotient.mk_eq_zero _).2 (GradedSubmodules.act_mem Z (mem_chains.1 m ∅).1 _ _)

variable (z) in
structure Torsion (e h : G) (M : ℕ → GrMod 𝒜 (ModuleCat.{0} Kᵐᵒᵖ)) where
  f (m : ℕ) : M (m + 1) ⟶ (M m).twist e
  deg (i) : (z i).1 ∈ 𝒜 h
  zero (m : ℕ) : GradedSubmodules.map (f (m + 1)) ⊤ ≤ twist (pre (f m) ⊥) e
  kills (m : ℕ) (i a) : ∀ v ∈ (twist (pre (f m) ⊥) e).1 a, ((M (m + 1)).twist e).act a (a + h) (z i) v ∈ (GradedSubmodules.map (f (m + 1)) ⊤).1 _

namespace Torsion
variable {M : ℕ → GrMod 𝒜 (ModuleCat.{0} Kᵐᵒᵖ)} [∀ m, HasLengths (M m)] (C : Torsion z e h M)
include C

theorem pow_deg (s : ℕ) (i) : ((z ^ s) i).1 ∈ 𝒜 (s • h) := SetLike.pow_mem_graded s (C.deg i)

theorem homologyMapRank_le (t : ℕ) : ∀ {m p a}, p + t = k + 1 → (∀ i < t, submoduleKoszulLength (z ^ (k + 1)) ((k + 1) • h) (⊤ : GradedSubmodules (M (m + i + 1))) (a - i • e) ≤ δ) →
    homologyMapRank (z ^ (k + 1)) (z ^ t) (z ^ p) (p • h) ((k + 1) • h) (GradedSubmodules.map (C.f m) ⊤) p a ≤ t * δ := by
  induction t with intro m p a eq reg
  | zero => cases eq; rw [homologyMapRank, chains_last, bot_inf_eq, Submodule.map_bot]; exact (Rk.real_eq_zero bot_le).trans_le (by simp)
  | succ t ih =>
    have x := cycleDefect_map_le (C.pow_deg (t + 1)) (C.pow_deg p) (by rw [← add_nsmul, eq]) (by rw [← pow_add, add_comm, eq]) (C.f m) p a
    have y := cycleDefect_mul_le (x := z ^ (k + 1)) (y' := z ^ t) (E := (k + 1) • h) C.deg (C.pow_deg p) (succ_nsmul h p).symm (C.zero m) (C.kills m) p (a - e)
    rw [cycleDefect_twist, sub_add_cancel, ← pow_succ, ← pow_succ'] at y
    have w := ih (m := m + 1) (p := p + 1) (a := a - e) (by omega) fun i l => by
      rw [sub_sub, ← succ_nsmul', add_right_comm m]; exact reg (i + 1) (by omega)
    have r : submoduleKoszulLength (z ^ (k + 1)) ((k + 1) • h) (⊤ : GradedSubmodules (M (m + 1))) (a - 0 • e) ≤ δ := reg 0 t.succ_pos
    rw [zero_nsmul, sub_zero] at r
    push_cast; linarith

theorem socle_le {m} (reg : ∀ i ≤ k, submoduleKoszulLength (z ^ (k + 1)) ((k + 1) • h) (⊤ : GradedSubmodules (M (m + i))) (a + e - i • e) ≤ δ) : socle z h (GradedSubmodules.map (C.f m) ⊤) a ≤ (k + 1) * δ := by
  have x := socle_le_cycleDefect_add (C.pow_deg k) C.deg (succ_nsmul' h k).symm (pow_succ z k).symm (GradedSubmodules.map (C.f m) ⊤) a
  have y := C.homologyMapRank_le (δ := δ) k (m := m) (a := a) (add_comm 1 k) fun i l => by rw [← add_sub_add_right_eq_sub _ _ e, ← succ_nsmul]; exact reg (i + 1) l
  have r : submoduleKoszulLength (z ^ (k + 1)) ((k + 1) • h) (⊤ : GradedSubmodules (M m)) (a + e - 0 • e) ≤ δ := reg 0 k.zero_le
  rw [zero_nsmul, sub_zero, ← submoduleKoszulLength_twist] at r
  rw [pow_one, one_nsmul] at y
  exact x.trans ((add_le_add y r).trans_eq (add_one_mul ..).symm)

theorem homology_le {m} (reg : ∀ i ≤ k, submoduleKoszulLength (z ^ (k + 1)) ((k + 1) • h) (⊤ : GradedSubmodules (M (m + 1 + i))) (a + e - i • e) ≤ δ) :
    ex ((twist (pre (C.f m) ⊥) e).1 a) ((GradedSubmodules.map (C.f (m + 1)) ⊤).1 a) ≤ (k + 1) * δ :=
  (ex_mono (le_iInf fun i => C.kills m i a) le_rfl).trans (C.socle_le reg)

theorem irregularity_first_image_le (reg : ∀ m ≤ 2 * k + 1, ∀ j ≤ k, submoduleKoszulLength (z ^ (k + 1)) ((k + 1) • h) (⊤ : GradedSubmodules (M m)) (a + e - m • e + j • (k + 1) • h) ≤ δ) :
    submoduleKoszulLength (z ^ (k + 1)) ((k + 1) • h) (GradedSubmodules.map (C.f 0) ⊤) a ≤ (k + 1 : ℕ) * (δ + 2 ^ k * ((k + 1) * δ)) := by
  have main (t : ℕ) : ∀ m, m + t = k + 1 → tail (z ^ (k + 1)) ((k + 1) • h) (GradedSubmodules.map (C.f m) ⊤) m (a - m • e) ≤ t * (δ + 2 ^ k * ((k + 1) * δ)) := by
    induction t with intro m eq
    | zero => cases eq; simp [tail_last]
    | succ t ih =>
      have x := tail_map (C.pow_deg (k + 1)) (C.f m) ⊤ m (a - m • e)
      have y := tail_near (z := z ^ (k + 1)) (e := (k + 1) • h) (C.zero m) (m + 1) (a - (m + 1) • e)
      have s := sum_le_card_nsmul univ _ _ fun (T : Finset (Fin k)) _ => C.homology_le (m := m) (δ := δ) (a := a - (m + 1) • e + #T • (k + 1) • h) fun i l =>
        (congrArg _ (by module)).trans_le (reg (m + 1 + i) (by omega) #T (card_finset_fin_le T))
      rw [top_inf_eq] at x
      rw [tail_twist, show a - (m + 1) • e + e = a - m • e by module] at y
      have r' := reg (m + 1) (by omega) 0 k.zero_le
      rw [show a + e - (m + 1) • e + 0 • (k + 1) • h = a - m • e by module] at r'
      rw [card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul] at s
      push_cast at s ⊢; linarith [ih (m + 1) (by omega)]
  simpa only [zero_nsmul, sub_zero, tail_zero (C.pow_deg (k + 1))] using main (k + 1) 0 (zero_add _)

end Torsion
end FormsAsCovers.Summit.Products.Rough

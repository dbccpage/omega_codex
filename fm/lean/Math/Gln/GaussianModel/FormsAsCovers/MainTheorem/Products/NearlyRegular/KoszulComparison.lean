import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.NearlyRegular.KoszulHomology

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Products.Rough

open CategoryTheory GaussianFoundations.Laurent QuaternionForms RamanujanBound Finset Submodule

variable {G B S K : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [OpField K] {k p m n : ℕ}
  {M N : GrMod 𝒜 (ModuleCat.{0} Kᵐᵒᵖ)} {x : Fin k → Subring.center B} {a e h : G} {β : Budget G}

variable (M k) in
abbrev total (h : G) : GrMod 𝒜 (ModuleCat.{0} Kᵐᵒᵖ) where
  obj a := .of _ (∀ T : Finset (Fin k), M.obj (a + #T • h))
  act a b := .mk' (fun x => ModuleCat.ofHom (.piMap fun _ => (M.act _ _ x).hom)) fun _ _ => ModuleCat.hom_ext (LinearMap.ext fun _ => funext fun _ => by simp)
  act_of_ne m n := ModuleCat.hom_ext (LinearMap.ext fun v => funext fun T =>
    congr($(M.act_of_ne (a := _ + #T • h) (b := _ + #T • h) m (by simpa [← add_assoc] using n)) (v T)))
  act_one _ := ModuleCat.hom_ext (LinearMap.ext fun _ => funext fun _ => by simp)
  act_mul c y m e := ModuleCat.hom_ext (LinearMap.ext fun v => funext fun T => (act_act m (by rw [← e]; abel) y (v T)).symm)

variable (M x) in
def diff (h : G) : total k M h ⟶ total k M h := ⟨fun a => ModuleCat.ofHom (Whole.diff M x h a), fun a b y => ModuleCat.hom_ext <| LinearMap.ext fun v => funext fun T => by
  change Whole.diff M x h b (fun T => M.act _ _ y (v T)) T = M.act _ _ y (Whole.diff M x h a v T)
  rw [Whole.diff_apply, Whole.diff_apply, map_sum]
  refine sum_congr rfl fun i n => ?_
  have e (a : G) : a + #(T.erase i) • h + h = a + #T • h := by rw [← card_erase_add_one n]; module
  rw [map_zsmul]; exact congrArg _ ((Shifted.central M h (x i)).comm (e a) (e b) y _)⟩

variable (M) in
def supported (h : G) (s : Finset (Finset (Fin k))) : GradedSubmodules (total k M h) :=
  ⟨fun _ => .pi {T | T ∉ s} fun _ => ⊥, fun _ _ y _ m T n => (congrArg (M.act _ _ y) (m T n)).trans (map_zero _)⟩

theorem mem_supported {s v} : v ∈ (supported (k := k) M h s).1 a ↔ ∀ T ∉ s, v T = 0 := .rfl

theorem supported_eq : (supported (k := k) M h {T | p ≤ #T}).1 a = chains h ⊤ p a := by ext v; rw [mem_chains, mem_supported]; simp

variable (𝒜) in
structure Family where
  {k : ℕ}
  z : Fin k → Subring.center B
  e : G
  deg (j) : (z j).1 ∈ 𝒜 e

variable [HasLengths M]

theorem koszulDefect_supported_le_sum (f : Family 𝒜) (s : Finset (Finset (Fin k))) (a) : submoduleKoszulLength f.z f.e (supported M h s) a ≤ ∑ T ∈ s, submoduleKoszulLength f.z f.e (⊤ : GradedSubmodules M) (a + #T • h) := by
  induction s using Finset.induction with
  | empty => rw [show supported (k := k) M h ∅ = ⊥ from eq_bot_iff.2 fun _ _ m => funext fun T => m T (notMem_empty _)]; simp
  | insert T s n ih =>
    let π : total k M h ⟶ M.twist (#T • h) := ⟨fun a => ModuleCat.ofHom (.proj (φ := fun T : Finset (Fin k) => M.obj (a + #T • h)) T), fun _ _ _ => rfl⟩
    have := (submoduleKoszulLength_map_two_of_three f.deg π (supported M h (insert T s)) a).1
    rw [show supported M h (insert T s) ⊓ pre π ⊥ = supported M h s from GradedSubmodules.ext fun a => Submodule.ext fun v =>
        show (∀ U ∉ insert T s, v U = 0) ∧ v T = 0 ↔ ∀ U ∉ s, v U = 0 from
        ⟨fun h U m => if e : U = T then e ▸ h.2 else h.1 U (by simp [e, m]), fun h => ⟨fun U m => h U (mt mem_insert_of_mem m), h T n⟩⟩,
      show GradedSubmodules.map π (supported M h (insert T s)) = twist ⊤ _ from le_antisymm (fun _ _ _ => trivial) fun a v _ =>
        ⟨Pi.single (M := fun T : Finset (Fin k) => M.obj (a + #T • h)) T v, fun U m => Pi.single_eq_of_ne (ne_of_mem_of_not_mem (mem_insert_self T s) m).symm _,
          Pi.single_eq_same (M := fun T : Finset (Fin k) => M.obj (a + #T • h)) ..⟩, submoduleKoszulLength_twist] at this
    rw [sum_insert n]; linarith

theorem generate {Z W : GradedSubmodules M} (l : List (Family 𝒜)) (reg : ∀ f ∈ l, f.k ≤ m ∧ β.Allows f.e ∧ β.BoundedOnLevel n (submoduleKoszulLength f.z f.e Z))
    (kill : ∀ y ∈ 𝒜 (l.map (·.e)).sum, ∀ a b, ∀ v ∈ Z.1 a, M.act a b y v ∈ W.1 b) : β.BoundedOnLevel (n + l.length * (3 * m + 1)) fun a => ex (Z.1 a) (W.1 a) := by
  induction l generalizing W with
  | nil => exact .zero fun a _ => (Rk.real_eq_zero fun v m => by simpa using kill 1 (SetLike.one_mem_graded 𝒜) a a v m).le
  | cons f l ih =>
    obtain ⟨⟨le, ok, near⟩, reg⟩ := List.forall_mem_cons.1 reg
    have next (j) := (ih (W := (Shifted.central M f.e (f.z j)).comap W) reg fun y d a b v m =>
      show M.act b (b + f.e) (f.z j) (M.act a b y v) ∈ W.1 _ by
        by_cases e : a + (l.map (·.e)).sum = b
        · rw [act_act d e]; exact kill _ (SetLike.mul_mem_graded (f.deg j) d) _ _ _ m
        · simp [M.act_of_ne d (by rwa [add_comm] : _ + a ≠ b)]).boundedOnLevel_shift ok (f.k - 1) le_rfl
    rw [List.length_cons, add_one_mul]
    refine Budget.BoundedOnLevel.earlier (j := f.k) (m := n + l.length * (3 * m + 1) + 2 * m + 1)
      (near.add (.sum (s := univ) (k := f.k) (fun j _ => next j) (by simpa using Nat.lt_two_pow_self.le)) fun a => ?_) ok
    refine (top_le f.deg Z a _).trans (add_le_add le_rfl (sum_le_sum fun j _ => ?_))
    rw [Shifted.comap_apply _ (b := a + f.k • f.e) (by rw [add_assoc, ← succ_nsmul, Nat.sub_add_cancel j.pos])]; rfl

theorem act_cycle (deg : ∀ i, (x i).1 ∈ 𝒜 h) {y} (m : y ∈ Ideal.span (.range (x · |>.1))) (a b) :
    ∀ v ∈ (supported M h {T | p ≤ #T} ⊓ pre (diff M x h) ⊥).1 a, (total k M h).act a b y v ∈ (GradedSubmodules.map (diff M x h) (supported M h {T | p - 1 ≤ #T})).1 b := by
  intro v c
  obtain ⟨u, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 m
  change ((total k M h).act a b _).hom v ∈ _
  rw [map_sum, ModuleCat.hom_sum, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun i _ => Set.mem_of_eq_of_mem (act_act (deg i) rfl (u i) v).symm (GradedSubmodules.act_mem _ ?_ ..)
  obtain ⟨w, n, e⟩ := exists_contract deg (v := v) ⟨supported_eq.le c.1, c.2⟩ i
  exact ⟨w, supported_eq.ge n, e⟩

def koszulPassCostBound (k m l : ℕ) : ℕ := (k + 2) * (l * (3 * m + 1) + 2 * m + 2) + 2 * k

theorem pass (deg : ∀ i, (x i).1 ∈ 𝒜 h) (ok : β.Allows h) (l : List (Family 𝒜)) (reg : ∀ f ∈ l, f.k ≤ m ∧ β.Allows f.e ∧ β.BoundedOnLevel n (submoduleKoszulLength f.z f.e (⊤ : GradedSubmodules M)))
    (nil : ∀ y ∈ 𝒜 (l.map (·.e)).sum, y ∈ Ideal.span (.range (x · |>.1))) : β.BoundedOnLevel (n + koszulPassCostBound k m l.length) (submoduleKoszulLength x h (⊤ : GradedSubmodules M)) := by
  let F (p : ℕ) := supported (k := k) M h {T | p ≤ #T}
  let C (p : ℕ) := F p ⊓ pre (diff M x h) ⊥
  have small {p t} (c : ∀ f ∈ l, β.BoundedOnLevel t (submoduleKoszulLength f.z f.e (C p))) :
      β.BoundedOnLevel (t + l.length * (3 * m + 1)) fun a => ex ((C p).1 a) ((GradedSubmodules.map (diff M x h) (F (p - 1))).1 a) :=
    generate (m := m) l (fun f n => ⟨(reg f n).1, (reg f n).2.1, c f n⟩) fun y d => act_cycle deg (nil y d)
  rw [koszulPassCostBound]
  generalize l.length * (3 * m + 1) = c at small
  have main (q) : ∀ p, p + q = k + 1 → ∀ f ∈ l, β.BoundedOnLevel (n + 2 * k + q * (c + 2 * m + 2)) (submoduleKoszulLength f.z f.e (C p)) := by
    induction q with intro p e f mem
    | zero =>
      rw [show C p = ⊥ from eq_bot_iff.2 (inf_le_left.trans fun a => (supported_eq.trans (by rw [show p = k + 1 from e, chains_last]; rfl)).le)]
      exact .zero (by simp)
    | succ q ih =>
      obtain ⟨le, go, near⟩ := reg f mem
      replace ih := ih (p + 1) (by omega)
      have terms := (Budget.BoundedOnLevel.sum (s := univ) (k := k) (fun (T : Finset (Fin k)) _ => near.boundedOnLevel_shift (n := n + k) ok #T (by simp [card_finset_fin_le])) (by simp)).of_le
        (g := submoduleKoszulLength f.z f.e (F p)) fun a => (koszulDefect_supported_le_sum ..).trans (sum_le_univ_sum_of_nonneg fun _ => submoduleKoszulLength_nonneg f.deg ..)
      have gap := Budget.BoundedOnLevel.sum (s := univ) (k := f.k) (fun (T : Finset (Fin f.k)) _ => (small ih).boundedOnLevel_shift go #T (add_le_add le_rfl (card_finset_fin_le T))) (by simp)
      have sub : GradedSubmodules.map (diff M x h) (F p) ≤ C (p + 1) := by
        rintro a _ ⟨v, m, rfl⟩; exact ⟨supported_eq.ge (diff_mem (supported_eq.le m)), diff_diff deg v⟩
      have image := (ih f mem).add (n := n + 2 * k + q * (c + 2 * m + 2) + c + 2 * m + 1) (u := submoduleKoszulLength f.z f.e (GradedSubmodules.map (diff M x h) (F p))) gap
        fun a => sub_le_iff_le_add'.1 (abs_sub_le_iff.1 (abs_submoduleKoszulLength_sub_le_sum sub a)).2
      rw [add_one_mul]
      exact terms.add image fun a => (submoduleKoszulLength_map_two_of_three f.deg _ _ a).2.1
  refine ((small (main _ 0 (zero_add _))).of_le fun a => ?_).mono (by linarith [Nat.zero_le m])
  rw [← tail_zero deg, tail, ← supported_eq]; rfl

end FormsAsCovers.Summit.Products.Rough

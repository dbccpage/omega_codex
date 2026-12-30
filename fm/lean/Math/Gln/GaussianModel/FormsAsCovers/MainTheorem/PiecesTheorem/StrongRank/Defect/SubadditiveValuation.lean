import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Defect.SmallValuation

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Strong.Defect

open Products (GradedSubmodules power Shifted)
open Products.Rough hiding Valuation Valued exists_carry exists_tiny
open CategoryTheory GaussianFoundations.Laurent QuaternionForms RamanujanBound Finset Filter
open Products.Spans (Slide)

variable {G B S K V : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [OpField K] {r c n : ℕ} {𝔸 : Axes 𝒜 r}
  {M N N' W : GrMod 𝒜 (ModuleCat.{0} Kᵐᵒᵖ)} {ι κ κ' : Type} [Fintype ι] [Fintype κ] [Fintype κ'] {L ε η y : ℝ} {J k : ℕ}

variable (M) in
abbrev twists (x : ι → G) : GrMod 𝒜 (ModuleCat.{0} Kᵐᵒᵖ) where
  obj a := .of _ (∀ i, M.obj (a + x i))
  act a b := .mk' (fun s => ModuleCat.ofHom (.piMap fun i => (M.act (a + x i) (b + x i) s).hom)) fun _ _ => by simp only [map_add]; rfl
  act_of_ne m h := ModuleCat.hom_ext <| LinearMap.ext fun v => funext fun i => congr($((M.twist (x i)).act_of_ne m h) (v i))
  act_one a := ModuleCat.hom_ext <| LinearMap.ext fun v => funext fun i => congr($((M.twist (x i)).act_one a) (v i))
  act_mul c y m h := ModuleCat.hom_ext <| LinearMap.ext fun v => funext fun i => congr($((M.twist (x i)).act_mul c y m h) (v i))

abbrev slots (h : G) (J k : ℕ) (i : Fin (J + 1) × Bool × Fin (k + 1)) : G := i.1.1 • h

variable (𝔸 n L ε) in
structure IsSubadditivePair (Δ : Bool → GradedSubmodules W → GradedSubmodules W → ℝ) : Prop where
  add (s : Bool) {X Y Z : GradedSubmodules W} : X ≤ Y → Y ≤ Z → Δ s Z X ≤ Δ s Y X + Δ s Z Y
  zero (s : Bool) (X : GradedSubmodules W) : Δ s X X = 0
  near (s : Bool) {X Y X' Y' : GradedSubmodules W} {η : ℝ} : X ≤ Y → X' ≤ Y' → X ≤ X' → Y ≤ Y' →
    (∀ t ∈ Icc 1 n, letI a := t • 𝔸.h; ex (Y.1 a) (X.1 a) + ex (Y'.1 a) (X'.1 a) - 2 * ex (Y.1 a) (X'.1 a) ≤ η) → |Δ s Y X - Δ s Y' X'| ≤ η
  close {X Y : GradedSubmodules W} {η m : ℝ} : X ≤ Y → (∀ t ∈ Icc 1 n, letI a := t • 𝔸.h; (submoduleKoszulLength 𝔸.cen 𝔸.h Y a ≤ η ∧ submoduleKoszulLength 𝔸.cen 𝔸.h X a ≤ η) ∧ ε * ex (Y.1 a) (X.1 a) ≤ m) →
    |Δ true Y X + Δ false Y X| ≤ 2 * η + m ∧ ∀ s, Δ s Y X ≤ L * (2 * η) + m

variable [HasLengths M] [HasLengths N] [HasLengths N'] [HasLengths W]

theorem IsSubadditivePair.across {Δ} (h : IsSubadditivePair (W := W) n 𝔸 L ε Δ) (s) {i : N ⟶ W} (q : W ⟶ N') {f} (e : i ≫ q = f) {A Z A' Z'} (le : A ≤ Z ∧ A' ≤ Z')
    (maps : A ≤ pre f A' ∧ Z ≤ pre f Z') (small : ∀ t ∈ Icc 1 n, letI a := t • 𝔸.h; ex (Z.1 a) (A.1 a) + ex (Z'.1 a) (A'.1 a) - 2 * ex (Z.1 a) ((pre f A').1 a) ≤ η) :
    |Δ s (GradedSubmodules.map i Z) (GradedSubmodules.map i A) - Δ s (pre q Z') (pre q A')| ≤ η := by
  subst e
  refine h.near s ((gc i).monotone_l le.1) ((gc q).monotone_u le.2) ((gc i).l_le maps.1) ((gc i).l_le maps.2) fun t m => le_trans ?_ (small t m)
  generalize t • 𝔸.h = a
  simp only [Products.Rough.map_apply, pre_apply]
  grw [ex_map_le, ex_comap_le, ex_map]; exact le_rfl

theorem IsSubadditivePair.move {Δ} (h : IsSubadditivePair (W := W) n 𝔸 L ε Δ) (s) {i : N ⟶ W} {i' : N' ⟶ W} (q : W ⟶ N') {f} (e : i ≫ q = f) (e' : i' ≫ q = 𝟙 _) {A Z A' Z'} (le : A ≤ Z ∧ A' ≤ Z')
    (maps : A ≤ pre f A' ∧ Z ≤ pre f Z') (small : ∀ t ∈ Icc 1 n, letI a := t • 𝔸.h; ex (Z.1 a) (A.1 a) + ex (Z'.1 a) (A'.1 a) - 2 * ex (Z.1 a) ((pre f A').1 a) ≤ η) :
    |Δ s (GradedSubmodules.map i Z) (GradedSubmodules.map i A) - Δ s (GradedSubmodules.map i' Z') (GradedSubmodules.map i' A')| ≤ η := by
  rw [sub_eq_zero.1 (abs_nonpos_iff.1 (h.across s q e' ⟨le.2, le.2⟩ ⟨le_rfl, le_rfl⟩ fun _ _ => (sub_eq_zero.2 (two_mul _).symm).le))]
  exact h.across s q e le maps small

def finIndex (k : ℕ) (i : κ) : Fin (k + 1) := .ofNat _ (Fintype.equivFin κ i)

theorem summandIndex_inj (l : Fintype.card κ ≤ k) {i j : κ} : finIndex k i = finIndex k j ↔ i = j := by
  have e i : (Fintype.equivFin κ i).1 % (k + 1) = Fintype.equivFin κ i := Nat.mod_eq_of_lt (by omega)
  simp only [finIndex, Fin.ext_iff (n := k + 1), Fin.val_ofNat, e, Fin.val_inj, EmbeddingLike.apply_eq_iff_eq]

variable (M) in
def single [DecidableEq ι] (x : ι → G) (i) : M.twist (x i) ⟶ twists M x := ⟨fun a => ModuleCat.ofHom (.single _ (fun i => M.obj (a + x i)) i),
  fun a b s => ModuleCat.hom_ext (LinearMap.ext fun v => Pi.single_op (fun i => M.act (a + x i) (b + x i) s) (by simp) i v)⟩

variable (M k κ) in
def enter (j : Fin (J + 1)) (b : Bool) : (power M κ).twist (j.1 • 𝔸.h) ⟶ twists M (slots 𝔸.h J k) := ∑ i, (GrMod.twistF _ _ _).map (entry i) ≫ single M (slots 𝔸.h J k) (j, b, finIndex k i)

variable (M k κ) in
def leave (j : Fin (J + 1)) (b : Bool) : twists M (slots 𝔸.h J k) ⟶ (power M κ).twist (j.1 • 𝔸.h) :=
  ⟨fun a => ModuleCat.ofHom (.pi fun i => .proj (φ := fun i => M.obj (a + slots 𝔸.h J k i)) (j, b, finIndex k i)), fun _ _ _ => rfl⟩

variable {j j' : Fin (J + 1)} {b s : Bool}

theorem enter_app (a v) : (enter M κ k (𝔸 := 𝔸) j b).app a v = ∑ i, Pi.single (M := fun i => M.obj (a + slots 𝔸.h J k i)) (j, b, finIndex k i) (v i) := by
  rw [show (enter M κ k (𝔸 := 𝔸) j b).app a = _ from (GrMod.eval 𝒜 _ a).map_sum ..]
  exact congr($(ModuleCat.hom_sum ..) v).trans (LinearMap.sum_apply ..)

theorem enter_leave (l : Fintype.card κ ≤ k) : enter M κ k (𝔸 := 𝔸) j b ≫ leave M κ k j b = 𝟙 _ := GrMod.hom_ext fun a => ModuleCat.hom_ext <| LinearMap.ext fun v => funext fun i =>
  (congrFun (enter_app a v) _).trans <| (Finset.sum_apply ..).trans <| (Fintype.sum_eq_single i fun _ n => Pi.single_eq_of_ne' (by simpa [summandIndex_inj l]) _).trans (Pi.single_eq_same ..)

theorem enter_other {b'} (n : b ≠ b') : enter M κ k (𝔸 := 𝔸) j b ≫ leave M κ' k j' b' = 0 := GrMod.hom_ext fun a => ModuleCat.hom_ext <| LinearMap.ext fun v => funext fun _ =>
  (congrFun (enter_app a v) _).trans <| (Finset.sum_apply ..).trans <| sum_eq_zero fun _ _ => Pi.single_eq_of_ne' (by simp [n]) _

variable {Δ : Bool → GradedSubmodules (twists M (slots 𝔸.h J k)) → GradedSubmodules (twists M (slots 𝔸.h J k)) → ℝ} {A Y Z : GradedSubmodules (power M κ)} {A' Z' : GradedSubmodules (power M κ')}

variable (Δ) in
def score (j : Fin (J + 1)) (s : Bool) (Z A : GradedSubmodules (power M κ)) : ℝ := Δ s (GradedSubmodules.map (enter M κ k j true) (twist Z _)) (GradedSubmodules.map (enter M κ k j true) (twist A _))

theorem mem_copies {m a v} : v ∈ (copies m Z).1 a ↔ ∀ i, (fun k => v (i, k)) ∈ Z.1 a := ⟨by rintro ⟨v, h, rfl⟩ i; exact h i trivial, fun h => ⟨_, fun i _ => h i, rfl⟩⟩

namespace IsSubadditivePair
variable (h : IsSubadditivePair n 𝔸 L ε Δ)
include h

theorem sub (j s) (p : A ≤ Y) (q : Y ≤ Z) : score Δ j s Z A ≤ score Δ j s Y A + score Δ j s Z Y := h.add s ((gc _).monotone_l fun _ => p _) ((gc _).monotone_l fun _ => q _)

theorem compare (s) (l : Fintype.card κ' ≤ k) (l' : Fintype.card κ ≤ k) (f : (power M κ).twist (j.1 • 𝔸.h) ⟶ (power M κ').twist (j'.1 • 𝔸.h)) (le : A ≤ Z ∧ A' ≤ Z')
    (maps : twist A _ ≤ pre f (twist A' _) ∧ twist Z _ ≤ pre f (twist Z' _)) (small : ∀ t ∈ Icc 1 n, letI a := t • 𝔸.h
      ex (Z.1 (a + j.1 • 𝔸.h)) (A.1 _) + ex (Z'.1 (a + j'.1 • 𝔸.h)) (A'.1 _) - 2 * ex (Z.1 _) ((A'.1 _).comap (f.app a).hom) ≤ η) : |score Δ j s Z A - score Δ j' s Z' A'| ≤ η := by
  have e := h.move (i := enter M κ' k j' true) (i' := enter M κ' k j' false) (f := 𝟙 _) (η := 0) (A := twist A' _) (Z := twist Z' _) (A' := twist A' _) (Z' := twist Z' _) s
    (leave M κ' k j' true + leave M κ' k j' false) (by simp [enter_leave l, enter_other]) (by simp [enter_leave l, enter_other]) ⟨fun _ => le.2 _, fun _ => le.2 _⟩ ⟨le_rfl, le_rfl⟩
    fun _ _ => (sub_eq_zero.2 (two_mul _).symm).le
  rw [score.eq_1 Δ j', sub_eq_zero.1 (abs_nonpos_iff.1 e)]
  exact h.move s (leave M κ k j true ≫ f + leave M κ' k j' false) (by simp [reassoc_of% enter_leave l', enter_other])
    (by simp [enter_leave l, reassoc_of% enter_other Bool.false_ne_true]) ⟨fun _ => le.1 _, fun _ => le.2 _⟩ maps small

theorem close' {m} (le : A ≤ Z) (small : ∀ t ∈ Icc 1 n, letI a := t • 𝔸.h + j.1 • 𝔸.h; (submoduleKoszulLength 𝔸.cen 𝔸.h Z a ≤ η ∧ submoduleKoszulLength 𝔸.cen 𝔸.h A a ≤ η) ∧ ε * ex (Z.1 a) (A.1 a) ≤ m)
    (l : Fintype.card κ ≤ k) : |score Δ j true Z A + score Δ j false Z A| ≤ 2 * η + m ∧ ∀ s, score Δ j s Z A ≤ L * (2 * η) + m :=
  h.close ((gc _).monotone_l fun _ => le _) fun t m => by
    have i a : Function.Injective ((enter M κ k (𝔸 := 𝔸) j true).app a) := Function.LeftInverse.injective (g := (leave M κ k j true).app a) fun v => congr($(enter_leave l).app a v)
    rw [koszulDefect_map_of_injective (z := 𝔸.cen) 𝔸.mem _ i, koszulDefect_map_of_injective (z := 𝔸.cen) 𝔸.mem _ i, submoduleKoszulLength_twist, submoduleKoszulLength_twist, Products.Rough.map_apply, Products.Rough.map_apply, ex_map,
      Submodule.comap_map_eq_of_injective (i _)]
    exact small t m

theorem copies_le (j s) {m} (le : A ≤ Z) (l : Fintype.card κ ≤ k) (l' : Fintype.card (Fin m × κ) ≤ k) : score Δ j s (copies m Z) (copies m A) ≤ m * score Δ j s Z A := by
  let p (i : Fin m) : power M (Fin m × κ) ⟶ power M κ := tuple fun k => entry (i, k)
  let P (T : Finset (Fin m)) : GradedSubmodules (power M (Fin m × κ)) := ⟨fun a => ⨅ i, (pre (p i) (if i ∈ T then Z else A)).1 a,
    fun a b x _ h => (Submodule.mem_iInf _).2 fun i => (pre (p i) _).2 a b x ((Submodule.mem_iInf _).1 h i)⟩
  have mem {T a v} : v ∈ (P T).1 a ↔ ∀ i, (fun k => v (i, k)) ∈ (if i ∈ T then Z else A).1 a := Submodule.mem_iInf _
  have mono : Monotone P := fun T T' l a v h => mem.2 fun i => (show ite (i ∈ T) Z A ≤ ite (i ∈ T') Z A by have := @l i; split_ifs <;> tauto) a (mem.1 h i)
  have main T : score Δ j s (P T) (P ∅) ≤ #T * score Δ j s Z A := by
    induction T using Finset.induction with
    | empty => exact (h.zero ..).trans_le (by simp)
    | insert i T out ih =>
    have onto a : ((P (insert i T)).1 a).map ((p i).app a).hom = Z.1 a := le_antisymm (Submodule.map_le_iff_le_comap.2 fun v h => by simpa using! mem.1 h i)
      fun v h => ⟨fun x => if x.1 = i then v x.2 else 0, mem.2 fun l => by by_cases e : l = i <;> simp [e]; exacts [h, zero_mem _], funext fun _ => ite_eq_left rfl⟩
    have ker a : (P (insert i T)).1 a ⊓ (A.1 a).comap ((p i).app a).hom ≤ (P T).1 a := fun v h => mem.2 fun l => by
      obtain rfl | e := eq_or_ne l i; exacts [by simpa [out] using! h.2, by simpa [e] using mem.1 h.1 l]
    have step := h.compare (j := j) (j' := j) (η := 0) s l l' ((GrMod.twistF _ _ _).map (p i)) ⟨mono (subset_insert i T), le⟩
      ⟨fun a v h => by simpa [out] using! mem.1 h i, fun a => Submodule.map_le_iff_le_comap.1 (onto _).le⟩ fun t _ => by
        have key a : ex ((P (insert i T)).1 a) ((P T).1 a) + ex (Z.1 a) (A.1 a) - 2 * ex ((P (insert i T)).1 a) ((A.1 a).comap ((p i).app a).hom) ≤ 0 := by
          rw [← onto, ex_map, ex_eq _ (.comap ..)]; linarith only [(ex_mono le_rfl (ker a)).trans_eq (ex_of_le inf_le_left)]
        exact key _
    rw [card_insert_of_notMem out]; push_cast
    linarith only [ih, le_of_abs_le step, h.sub j s (mono (empty_subset T)) (mono (subset_insert i T))]
  rw [show copies m Z = P univ from GradedSubmodules.ext fun _ => Submodule.ext fun _ => mem_copies.trans (by simp [mem]),
    show copies m A = P ∅ from GradedSubmodules.ext fun _ => Submodule.ext fun _ => mem_copies.trans (by simp [mem])]
  simpa using main univ
end IsSubadditivePair

set_option maxHeartbeats 800000 in
theorem exists_valuation {𝓕 : Filter ℕ} (late : 𝓕 ≤ atTop) {Δ : ∀ k, Bool → GradedSubmodules (twists M (slots 𝔸.h J k)) → _} (h : ∀ᶠ k in 𝓕, IsSubadditivePair n 𝔸 L ε (Δ k)) (mem : ε ∈ Set.Icc 0 1)
    (zero : ∀ k X, Δ k true X X = 0) (le : n ≤ c) {δ : ℝ} (δ0 : 0 ≤ δ) : ∃ v : Valuation 𝔸 M {o | ∃ j ≤ J, (j + (c + 1)) • 𝔸.h = o} δ c (ℕ → ℝ), v.ε = ε ∧ (∀ η > 0, L * η ≤ δ → v.Ignores η) ∧
      ∀ {x} {Z A : GradedSubmodules (power M Unit)}, v.Has x (v.u Z A ((c + 1) • 𝔸.h)) → ∀ᶠ k in 𝓕, |score (Δ k) 0 true Z A| ≤ 9 * (x * δ) := by
  have key o : ∃ j : Fin (J + 1), (o = (c + 1) • 𝔸.h → j = 0) ∧ ((∃ j ≤ J, (j + (c + 1)) • 𝔸.h = o) → (j.1 + (c + 1)) • 𝔸.h = o) := by
    by_cases e : o = (c + 1) • 𝔸.h; exact ⟨0, by simp [e]⟩
    obtain ⟨j, l, k⟩ | n := em (∃ j ≤ J, (j + (c + 1)) • 𝔸.h = o)
    exacts [⟨⟨j, by omega⟩, (e · |>.elim), fun _ => k⟩, ⟨0, fun _ => rfl, (n · |>.elim)⟩]
  choose j first eq using key
  have row {o} m t (i : t ∈ Icc 1 n) : t • 𝔸.h + (j o).1 • 𝔸.h ∈ around 𝔸.h o c := ⟨t - (c + 1), by rw [mem_Icc] at i; rw [abs_le]; omega, by linear_combination (norm := module) -eq o m⟩
  have room (κ : Type) [Fintype κ] : ∀ᶠ k in 𝓕, Fintype.card κ ≤ k := late (eventually_ge_atTop _)
  let b : Balls (ℕ → ℝ) := ⟨fun x v => ∀ᶠ k in 𝓕, |v k| ≤ 9 * (x * δ), fun h l => h.mono fun _ h => h.trans (by gcongr), by simp,
    fun h k => (h.and k).mono fun _ h => (abs_add_le ..).trans (by linarith only [h.1, h.2]), fun t h => h.mono fun _ h => by grw [Pi.smul_apply, smul_eq_mul, abs_mul, h]; linarith only⟩
  refine ⟨⟨b, ε, mem, fun Z A o k => score (Δ k) (j o) true Z A, ?_, ?_, ?_, ?_⟩, rfl, ?_, fun h => by simpa only [first _ rfl] using h⟩
  · exact fun _ => funext₂ fun _ k => zero k _
  · intro κ κ' _ _ e o f A Z A' Z' x p q le maps small
    have step a : a + (j o).1 • 𝔸.h + e = a + (j (o + e)).1 • 𝔸.h := by linear_combination (norm := module) eq _ p - eq _ q
    filter_upwards [h, room κ, room κ'] with k h l l'
    refine h.compare true l' l ⟨fun _ => ModuleCat.ofHom (f.app _ _), fun a b x => ModuleCat.hom_ext (LinearMap.ext (f.comm (step a) (step b) x))⟩ le ?_ fun t m => ?_
    · have k a := maps (a + (j o).1 • 𝔸.h)
      constructor <;> intro a <;> specialize k a <;> rw [step] at k
      exacts [Submodule.map_le_iff_le_comap.1 k.1, Submodule.map_le_iff_le_comap.1 k.2]
    have key a (m : a ∈ around 𝔸.h o c) b (e : a + e = b) : ex (Z.1 a) (A.1 a) + ex (Z'.1 b) (A'.1 b) - 2 * ex (Z.1 a) ((A'.1 b).comap (f.app a b)) ≤ 9 * (x * δ) := by
      subst e
      rw [← ex_map]
      have := (ex_triangle (Z'.1 (a + e)) (A'.1 _ ⊔ (Z.1 a).map (f.app a _)) (A'.1 _)).trans_eq (congrArg _ (Rk.real_self_sup ..))
      linarith only [this, (small a m).1, (small a m).2, (ex_nonneg ..).trans (small a m).1]
    exact key _ (row p t m) _ (step _)
  · intro κ _ A Y Z o x m p q a b
    filter_upwards [h, room κ] with k h l
    have c₁ := abs_le.1 (h.close' (p.trans q) (fun t i => a _ (row m t i)) l).1; have c₂ := abs_le.1 (h.close' q (fun t i => b _ (row m t i)) l).1
    have c₃ := abs_le.1 (h.close' p (fun t i => ⟨⟨(b _ (row m t i)).1.2, (a _ (row m t i)).1.2⟩, (mul_le_mul_of_nonneg_left (ex_mono (q _) le_rfl) mem.1).trans (a _ (row m t i)).2⟩) l).1
    rw [abs_le]; constructor <;> dsimp only [Pi.sub_apply] <;> linarith only [c₁.1, c₁.2, c₂.2, c₃.2, h.sub (j o) true p q, h.sub (j o) false p q]
  · intro κ _ n A Z o x m p a
    filter_upwards [h, room κ, room (Fin n × κ)] with k h l l'
    have flat (Z : GradedSubmodules (power M κ)) a : submoduleKoszulLength 𝔸.cen 𝔸.h (copies n Z) a = n * submoduleKoszulLength 𝔸.cen 𝔸.h Z a := by
      rw [koszulDefect_map_of_injective (z := 𝔸.cen) 𝔸.mem (uncurry M _ _) fun _ => Function.uncurry_injective, koszulDefect_pow, Fintype.card_fin]
    have c₁ := mul_le_mul_of_nonneg_left (le_of_abs_le (h.close' p (fun t i => a _ (row m t i)) l).1) n.cast_nonneg
    have c₂ := abs_le.1 (h.close' (j := j o) (Z := copies n Z) (A := copies n A) (η := n * (x * δ)) (m := n * (x * δ)) (fun a _ h => mem_copies.2 fun i => p a (mem_copies.1 h i)) (fun t i => by
      obtain ⟨⟨u, v⟩, w⟩ := a _ (row m t i)
      refine ⟨⟨by grw [flat, u], by grw [flat, v]⟩, (mul_le_mul_of_nonneg_left ((ex_map_le ..).trans_eq (ex_power ..)) mem.1).trans ?_⟩
      grw [Fintype.card_fin, mul_left_comm, w]) l').1
    rw [abs_le]; constructor <;> dsimp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] <;> linarith only [c₁, c₂.1, c₂.2, h.copies_le (j o) true p l l', h.copies_le (j o) false p l l']
  intro η pos tiny κ _ A Z o x m p a b
  filter_upwards [h, room κ] with k h l
  have x0 : 0 ≤ x := nonneg_of_mul_nonneg_left ((submoduleKoszulLength_nonneg (z := 𝔸.cen) 𝔸.mem ..).trans (b o ⟨0, by simp⟩).1.1) pos
  have c₁ := abs_le.1 (h.close' p (fun t i => a _ (row m t i)) l).1
  have c₂ := (h.close' p (fun t i => ⟨(b _ (row m t i)).1, (a _ (row m t i)).2⟩) l).2
  rw [abs_le]; constructor <;> linarith only [c₁.1, c₁.2, c₂ true, c₂ false, mul_le_mul_of_nonneg_left tiny x0]

end FormsAsCovers.Summit.Strong.Defect

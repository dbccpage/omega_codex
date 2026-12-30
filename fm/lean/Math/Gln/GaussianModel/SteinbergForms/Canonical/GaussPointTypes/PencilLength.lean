import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.ReducedTests
import Gln.GaussianModel.SteinbergForms.Canonical.GaussPointTypes.ApproximateSolutions
import Mathlib.Order.Filter.Cocardinal

noncomputable section
namespace SteinbergForms.Canonical.Types
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology
open Maass.Adic (Scalars)

variable {K : Lin} [Tensor K] [ValuedField K] {ι κ J : Type} [Finite ι] [Finite κ] {s t D : ℝ} {z w : Scalars K}

scoped instance instModuleScalarsMLin : Module (Scalars K) (Data.lin K).M := letI : SMul (Scalars K) (Data.lin K).M := ⟨fun z x => sub.onMap z.val (fun _ => x) ()⟩
  have e (z : Scalars K) (x : (Data.lin K).M) : z • x = sub.onMap z.val (fun _ => x) () := rfl
  .ofMinimalAxioms (fun z _ _ => congrFun (map_add (sub.onMap z.val) _ _) ()) (by simp [e]) (fun z w _ => congrFun (Prevaluation.OfValued.mul_apply z w _) ()) (by simp [e])

scoped instance instCountableInterFilterCocountable_gaussianModel_4 : CountableInterFilter (cocountable : Filter J) := CardinalInterFilter.toCountableInterFilter _ Cardinal.aleph0_lt_aleph_one

theorem val_apply (z : Scalars K) (x) : sub.onMap z.val x = z • x := rfl

theorem smul_apply (z : Scalars K) (f : K.Map ι κ) (x) : sub.onMap (z • f) x = z • sub.onMap f x := by
  rw [Reduction.ValuationRanks.Valuations.smul_def, Hom.onMap_comp, Reduction.ValuationRanks.Valuations.onMap_diag, Lin.Map.comp_apply, Reduction.ValuationRanks.Valuations.diag_apply]; rfl

theorem map_scalar (z : Scalars K) (f : K.Map ι κ) (x) : sub.onMap f (z • x) = z • sub.onMap f x := by
  have : f.comp (z • (1 : K.Map ι ι)) = z • f := by simp
  rw [← smul_apply, ← this, Hom.onMap_comp, Lin.Map.comp_apply, smul_apply]; simp

theorem app_scalar (z : Scalars K) (f : Mat ι κ) (x : ι → (Data.lin K).M) : f.app (z • x) = z • f.app x := by simpa using map_scalar z (.ofMat f) x

theorem smul_mem_sub (z : Scalars K) {X : K.Sub ι} {x} (m : x ∈ sub X) : z • x ∈ sub X := by
  obtain ⟨e, a, b, -⟩ := exists_proj_act ⊤ X
  have : X = (1 - e).preimage ⊥ := by ext x; simpa [sub_eq_zero] using ⟨fun h => (b x h).symm, fun h => h ▸ a x⟩
  rw [this, ← preact_sub, mem_preact, Lax.map_bot, Lin.Sub.mem_bot] at m ⊢
  rw [map_scalar, m, smul_zero]

structure Order (z : Scalars K) (s : ℝ) : Prop where
  ne : z ≠ 0
  mem {ι : Type} [Finite ι] {Y : K.Mod ι} {x} : z • x ∈ twist s Y ↔ x ∈ Y

namespace Order

theorem of_ball (n : z ≠ 0) (h : z.val.act (ball 0) = ball 0) : Order z 0 := by
  have k {z : Scalars K} (h : ∀ x ∈ (ball 0 : K.Mod Unit), z • x ∈ (ball 0 : K.Mod Unit)) {ι : Type} [Finite ι] (Y : K.Mod ι) (x) (m : x ∈ Y) : z • x ∈ Y := by
    obtain ⟨R, rfl⟩ := exists_image Y
    obtain ⟨y, a, b⟩ := Lin.Sub.mem_relImage.1 m
    exact Lin.Sub.mem_relImage.2 ⟨z • y, mem_ball_iff.2 fun i => h _ (mem_ball_iff.1 a i), by
      rw [Lin.Sub.Rel]; convert smul_mem_sub z b using 1; ext (_ | _) <;> rfl⟩
  refine ⟨n, fun {_ _ Y x} => ?_⟩
  rw [twist_zero]
  refine ⟨fun m => inv_smul_smul₀ n x ▸ k (fun x m => ?_) Y _ m, k (fun x m => h.le ((mem_act ..).2 ⟨x, m, rfl⟩)) Y x⟩
  obtain ⟨y, a, rfl⟩ := (mem_act ..).1 (h.ge m)
  rwa [val_apply, inv_smul_smul₀ n]

theorem power (s) : Order (Prevaluation.OfValued.power s : Scalars K) s := ⟨Prevaluation.OfValued.power_ne_zero s, fun {_ _ Y x} => by
  rw [← mem_twist (t := s) (x := x)]; congr! 1; exact funext fun i => congrFun (Prevaluation.OfValued.power_apply s fun _ => x i) ()⟩

theorem mul (h : Order z s) (k : Order w t) : Order (z * w) (s + t) := ⟨mul_ne_zero h.1 k.1, by intros; rw [mul_smul, ← twist_twist, h.2, k.2]⟩

theorem div (h : Order z s) (k : Order w t) : Order (z / w) (s - t) :=
  h.mul ⟨inv_ne_zero k.1, by intros; rw [← k.2, smul_inv_smul₀ k.1, twist_twist, add_neg_cancel, twist_zero]⟩

theorem unit (h : Order z s) (k : Order w s) {Y : K.Mod ι} {x} : (z / w) • x ∈ Y ↔ x ∈ Y := by simpa using (h.div k).2 (Y := Y)

end Order

variable (M : K.Mod ι) (u v : Mat ι κ) (s D)

def wongSequence : ℕ → K.Mod κ
  | 0 => ball D
  | j + 1 => twist s ((M ⊓ (wongSequence j).comap u).map v) ⊔ ball D

theorem wongSequence_monotone : Monotone (wongSequence s D M u v) := monotone_nat_of_le_succ fun j => by
  induction j with
  | zero => exact le_sup_right
  | succ j h => rw [wongSequence, wongSequence.eq_2 _ _ _ _ _ (j + 1)]; gcongr

def pencil (z : Scalars K) : K.Map ι κ := .ofMat u - z • .ofMat v

theorem pencil_apply (z : Scalars K) (x) : sub.onMap (pencil u v z) x = u.app x - z • v.app x := by simp [pencil, smul_apply]

variable {M s D}

theorem pencil_act_sup_ball_eq_wongSequence_succ (h : Order z s) (j) : (pencil u v z).act (M ⊓ (wongSequence s D M u v j).comap u) ⊔ ball D = wongSequence s D M u v (j + 1) := by
  suffices k : ∀ j, wongSequence s D M u v j ≤ (pencil u v z).act (M ⊓ (wongSequence s D M u v j).comap u) ⊔ ball D →
      (pencil u v z).act (M ⊓ (wongSequence s D M u v j).comap u) ⊔ ball D = wongSequence s D M u v (j + 1) by
    induction j with
    | zero => exact k 0 le_sup_right
    | succ j e => exact k _ (e.ge.trans (by have := wongSequence_monotone s D M u v j.le_succ; gcongr))
  refine fun j l => le_antisymm (sup_le (act_le_iff.2 fun x m => ?_) le_sup_right) (sup_le (fun y m => ?_) le_sup_right)
  · rw [mem_preact, pencil_apply]
    exact sub_mem (wongSequence_monotone s D M u v j.le_succ m.2) (le_sup_left (α := K.Mod κ) (h.2.2 (Lin.Sub.mem_map.2 ⟨x, m, rfl⟩)))
  obtain ⟨x, m, e⟩ := Lin.Sub.mem_map.1 (h.2.1 ((smul_inv_smul₀ h.1 y).symm ▸ m))
  simpa [pencil_apply, e, smul_inv_smul₀ h.1] using sub_mem (l m.2) (le_sup_left (α := K.Mod κ) ((mem_act (pencil u v z)).2 ⟨x, m, rfl⟩))

variable {z : J → Scalars K} (ord : ∀ r, Order (z r) s) (far : Pairwise fun a b => Order (z a - z b) s)
include ord far

theorem independent (S : Finset J) {k} (n : k ∉ S) {j} {x : J → _} (h : ∀ r, x r ∈ M ⊓ (pencil u v (z r)).submodulePreimage (ball D))
    (m : x k + ∑ r ∈ S, x r ∈ M ⊓ (wongSequence s D M u v j).comap u) : x k ∈ M ⊓ (wongSequence s D M u v (j + S.card)).comap u := by
  classical
  induction S using Finset.induction generalizing j x with
  | empty => simpa using m
  | insert a S na ih =>
    obtain ⟨ka, n⟩ := not_or.1 (Finset.mem_insert.not.1 n)
    have next : (z a / z k) • x k + ∑ r ∈ insert a S, (z a / z r) • x r ∈ M ⊓ (wongSequence s D M u v (j + 1)).comap u := by
      have one (r) : u.app ((z a / z r) • x r) - z a • v.app (x r) ∈ wongSequence s D M u v (j + 1) := le_sup_right (α := K.Mod κ) <| by
        simpa only [pencil_apply, smul_sub, smul_smul, div_mul_cancel₀ _ (ord r).1, app_scalar] using ((ord a).unit (ord r)).2 ((mem_preact _).1 (h r).2)
      have top : z a • v.app _ ∈ wongSequence s D M u v (j + 1) := le_sup_left (α := K.Mod κ) ((ord a).2.2 (Lin.Sub.mem_map.2 ⟨_, m, rfl⟩))
      have mem (r) := ((ord a).unit (ord r)).2 (show x r ∈ M from (h r).1)
      refine Lin.Sub.mem_inf.2 ⟨add_mem (mem k) (sum_mem fun r _ => mem r), Lin.Sub.mem_comap.2 ?_⟩
      convert add_mem (add_mem (one k) (sum_mem (t := insert a S) fun r _ => one r)) top using 1
      simp only [map_add, map_sum, smul_add, Finset.smul_sum, Finset.sum_sub_distrib]; abel
    rw [Finset.card_insert_of_notMem na, ← add_assoc, add_right_comm, ← (far (Ne.symm ka)).unit (ord k)]
    refine ih n (x := fun r => ((z a - z r) / z r) • x r) (fun r => ?_) ?_
    · obtain rfl | e := eq_or_ne a r
      exacts [by simp, ((far e).unit (ord r)).2 (h r)]
    convert sub_mem next (inf_le_inf_left M (Lin.Sub.comap_mono u (wongSequence_monotone s D M u v j.le_succ)) m) using 1
    simp only [sub_div, div_self (ord _).1, sub_smul, one_smul, Finset.sum_insert na, Finset.sum_sub_distrib]; abel

theorem tendsto_len_wongSequence (b : M ≤ ball 0) : ∀ᶠ r in cocountable, Tendsto (fun j => len (wongSequence s D M u v (j + 1)) (ball D) + len M (ball D) -
    len (M ⊓ (wongSequence s D M u v j).comap u) (ball D)) atTop (𝓝 (len M ((pencil u v (z r)).submodulePreimage (ball D)))) := by
  classical
  have := Fintype.ofFinite ι; have := Fintype.ofFinite κ
  let W (j) := M ⊓ (wongSequence s D M u v j).comap u
  let E (r) := M ⊓ (pencil u v (z r)).submodulePreimage (ball D)
  have low (j) : ball D ≤ (wongSequence s D M u v j).comap u := (ball_le_comap u D).trans (Lin.Sub.comap_mono u (wongSequence_monotone s D M u v j.zero_le))
  have wM : M ≲ ball D := by within
  have fin {X} (l : X ≤ M) (j) : X ≲ W j := (Within.of_le l).trans (Within.rfl.inf (wM.trans_le (low j)))
  have few {ε} (p : 0 < ε) : {r | ∀ j, ε ≤ len (E r) (W j)}.Finite := by
    obtain ⟨n, big⟩ := exists_lt_nsmul p (len M (W 0))
    by_contra! h
    obtain ⟨S, sub, rfl⟩ := h.exists_subset_card_eq n
    have le (S : Finset J) : S.sup E ≤ M := Finset.sup_le fun _ _ => inf_le_left
    refine big.not_ge (le_trans ?_ (len_mono_left (le S) _ (fin le_rfl 0)))
    clear big
    induction S using Finset.induction with
    | empty => simp
    | insert a S na ih =>
      rw [Finset.coe_insert, Set.insert_subset_iff] at sub
      rw [Finset.card_insert_of_notMem na, succ_nsmul, Finset.sup_insert, len_eq_of_le_left le_sup_right _ (fin (sup_le inf_le_left (le S)) 0),
        len_sup_of_le le_sup_left, ← len_inf (E a), add_comm (len (E a) _)]
      refine add_le_add (ih sub.2) ((sub.1 (0 + S.card)).trans (len_mono_right _ (fun x m => ?_) (Within.rfl.inf ((fin inf_le_left 0).trans_le le_sup_right))))
      obtain ⟨y, my, w, mw, e⟩ := Lin.Sub.mem_sup.1 m.2
      obtain ⟨f, mf, rfl⟩ : ∃ f : J → _, (∀ r, f r ∈ E r) ∧ ∑ r ∈ S, f r = y := Finset.sup_induction (p := fun X => ∀ y ∈ X, ∃ f : J → _, (∀ r, f r ∈ E r) ∧ ∑ r ∈ S, f r = y)
        (fun _ m => ⟨0, by simp, by simp [Lin.Sub.mem_bot.1 m]⟩) (fun _ h _ k _ m => by
          obtain ⟨_, a, _, b, rfl⟩ := Lin.Sub.mem_sup.1 m
          obtain ⟨⟨f, a', rfl⟩, g, b', rfl⟩ := And.intro (h _ a) (k _ b)
          exact ⟨_, fun r => add_mem (a' r) (b' r), Finset.sum_add_distrib⟩)
        (fun r i y m => ⟨Pi.single r y, fun a => by by_cases e : a = r <;> simp [e, m], by simp [i]⟩) y my
      simpa [W] using independent u v ord far (M := M) (D := D) S na (j := 0) (x := Function.update (-f) a x) (fun r => by
        obtain rfl | n := eq_or_ne r a
        exacts [by rw [Function.update_self]; exact m.1, by rw [Function.update_of_ne n]; exact neg_mem (mf r)])
        (by rw [Finset.sum_update_of_notMem na]; convert mw using 1; simp [← e])
  filter_upwards [eventually_countable_forall.2 fun n : ℕ => (mem_cocountable.2 (by simpa using (few (Nat.one_div_pos_of_nat (n := n))).countable) :
    {r | ∀ j, (n + 1 : ℝ)⁻¹ ≤ len (E r) (W j)}ᶜ ∈ cocountable)] with r h
  have lim : Tendsto (fun j => len (E r) (W j)) atTop (𝓝 0) := tendsto_order.2 ⟨fun _ l => .of_forall fun _ => l.trans_le (len_nonneg ..), fun ε p => by
    obtain ⟨n, l⟩ := exists_nat_one_div_lt p
    obtain ⟨j, k⟩ := not_forall.1 (h n)
    exact (eventually_ge_atTop j).mono fun i le => (len_mono_right _ (inf_le_inf_left M (Lin.Sub.comap_mono u (wongSequence_monotone s D M u v le))) (fin inf_le_left j)).trans_lt
      ((not_le.1 k).trans (by simpa using l))⟩
  have wH : M ≲ (pencil u v (z r)).submodulePreimage (ball D) := ⟨max D (D - s), fun x m => by
    have k (t) (l : t ≤ max D (D - s)) (f : Mat ι κ) : f.app x ∈ (ball t : K.Mod κ) := ball_le_comap f t ((twist_le_twist l b).trans (by simp) m)
    rw [mem_preact, pencil_apply]
    exact sub_mem (k _ (le_max_left ..) u) (by simpa using (ord r).2.2 (k _ (le_max_right ..) v))⟩
  rw [← add_zero (len M ((pencil u v (z r)).submodulePreimage _))]
  refine (lim.const_add _).congr fun j => ?_
  have wW := (Within.of_le (inf_le_left : W j ≤ M)).trans wH
  have e : len (wongSequence s D M u v (j + 1)) (ball D) = len (W j) ((pencil u v (z r)).submodulePreimage (ball D)) := by rw [← pencil_act_sup_ball_eq_wongSequence_succ u v (ord r), len_sup, len_preact _ wW]
  have a := len_split ((pencil u v (z r)).submodulePreimage (ball D)) (inf_le_left : W j ≤ M) (fin le_rfl j)
  rw [len_inf M] at a
  linarith [len_eq_of_le_left (inf_le_left : W j ≤ M) _ wH, len_eq_of_le_right M (low j) wM]

end SteinbergForms.Canonical.Types

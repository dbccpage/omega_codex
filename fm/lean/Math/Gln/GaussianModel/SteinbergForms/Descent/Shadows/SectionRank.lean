import Gln.GaussianModel.SteinbergForms.Descent.Shadows.KernelFunctor
import Gln.GaussianModel.SteinbergForms.Descent.Shadows.Hall.Main
import Gln.GaussianModel.SteinbergForms.Descent.Kernels.GenericRank

noncomputable section
namespace SteinbergForms.Descent.Shadow
open GaussianFoundations Lin.Sub Maass

variable {Ω : Lin} [Tensor Ω] {I Λ : Type} [DecidableEq I] [DecidableEq Λ] (F : Family Ω (Finset I) Λ) {F' : Family Ω (Finset I) Λ} (s : Form Ω Λ)
  (j : Λ → ℤ) (k : I) (n : ℤ) (S : Finset I)

def mult : Mat (F.ι × s.α) F.ι := (F.hom s 0).mat

def arrowRank : ℝ := exc ((((F.twist (j - s.width)).cycles n S).tens s.sub).map (mult F s)) ((F.twist j).bounds n (insert k S))

def cost (U : Ω.Sub F.ι) : ℝ :=
  rk s.sub * (rk ((F.twist (j - s.width)).cycles n S) - rk U) + exc ((U.left s.α).map (mult F s)) ((F.twist j).bounds n (insert k S))

omit [Tensor Ω] [DecidableEq I] [DecidableEq Λ] in
theorem mult_app (x : F.ι × s.α → Ω.M) : (mult F s).app x = ∑ c, fun i => x (F.move (s.exp c) i, c) := by ext; simp [mult]

omit [Tensor Ω] [DecidableEq I] [DecidableEq Λ] in
theorem map_mult_le {X Y : Ω.Sub F.ι} : (X.left s.α).map (mult F s) ≤ Y ↔ ∀ c, X.map (F.t (s.exp c)) ≤ Y := by
  classical
  simp only [map_le_iff]
  exact ⟨fun h c x m => by
    simpa [mult_app, Finset.sum_fn] using @h (fun p => if p.2 = c then x p.1 else 0) (mem_left.2 fun a => by by_cases e : a = c <;> simp [e, m]),
    fun h x m => mem_comap.2 (mult_app F s x ▸ sum_mem fun c _ => by simpa using h c (mem_left.1 m c))⟩

omit [Tensor Ω] [DecidableEq Λ] in
theorem mult_bounds : (((F.twist (j - s.width)).bounds n S).left s.α).map (mult F s) ≤ (F.twist j).bounds n (insert k S) := (map_mult_le F s).2 fun c =>
  ((F.monomial (s.exp_nonneg c) (by grw [s.exp_le c]; simp)).map_bounds n S).trans ((F.twist j).bounds_mono n (S.subset_insert k))

omit [Tensor Ω] [DecidableEq Λ] in
theorem mult_cycles : (((F.twist (j - s.width)).cycles n S).tens s.sub).map (mult F s) ≤ (F.twist j).cycles n (insert k S) :=
  (map_mono _ inf_le_left).trans <| (map_mult_le F s).2 fun c =>
    ((F.monomial (s.exp_nonneg c) (by grw [s.exp_le c]; simp)).map_cycles n S).trans ((F.twist j).cycles_mono n (S.subset_insert k))

variable {F s k S} (m : k ∉ S) (i : ∀ n, Indep (F.sub (j - s.width) n S) s.sub)

include m in
theorem arrowRank_eq : arrowRank F s j k n S = (F.arrow s j k).rank n S := by
  rw [arrowRank, ← Family.cycles_tens]; conv_lhs => arg 1; rw [← S.erase_eq_of_notMem m]
  rfl

include m i in
theorem h_arrow : (F.arrow s j k).cone.h n S = (F.twist j).h n (insert k S) - arrowRank F s j k n S +
    (rk s.sub * (F.twist (j - s.width)).h (n + 1) S - arrowRank F s j k (n + 1) S) := by
  rw [Cx.Hom.h_cone, arrowRank_eq j n m, arrowRank_eq j _ m, Cx.h_comap, Cx.h_comap, S.erase_eq_of_notMem m, Family.h_tens i, mul_comm]
  exacts [fun _ _ => Finset.erase_subset_erase k, fun _ _ => Finset.insert_subset_insert k]

include m i in
theorem arrowRank_le : arrowRank F s j k n S ≤ rk s.sub * (F.twist (j - s.width)).h n S ∧ arrowRank F s j k n S ≤ (F.twist j).h n (insert k S) := by
  rw [arrowRank_eq j n m]
  exact ⟨(Cx.Hom.rank_le_source ..).trans_eq (by rw [Cx.h_comap, S.erase_eq_of_notMem m, Family.h_tens i, mul_comm]; exact fun _ _ => Finset.erase_subset_erase k),
    Cx.Hom.rank_le_target ..⟩

omit [DecidableEq Λ] in
include i in
theorem cost_arrowRank_le_add_quotRank {U : Ω.Sub F.ι} (l : U ≤ (F.twist (j - s.width)).cycles n S) (u : Indep U s.sub) : arrowRank F s j k n S ≤
    rk s.sub * (rk ((F.twist (j - s.width)).cycles n S) - rk U) + exc ((U.tens s.sub).map (mult F s)) ((F.twist j).bounds n (insert k S)) := by
  grw [arrowRank, excess_triangle₄ _ ((U.tens s.sub).map (mult F s)), excess_map_le₃, exc_tens_left_eq_mul_rk (X := (F.twist (j - s.width)).cycles n S) ((i n).inf_left (by indep)) u, excess_of_ge₂ l, mul_comm]

omit [DecidableEq Λ] in
include i in
theorem arrowRank_natural (i' : ∀ n, Indep (F'.sub (j - s.width) n S) s.sub) (f : Map F F') :
    arrowRank F' s j k n S ≤ rk s.sub * ((F'.twist (j - s.width)).h n S - (f.twist (j - s.width)).rank n S) + (f.twist j).rank n (insert k S) ∧
    arrowRank F' s j k n S ≤ rk s.sub * ((F'.twist (j - s.width)).h n S - (f.twist (j - s.width)).rank n S) + arrowRank F s j k n S ∧
    arrowRank F s j k n S ≤ arrowRank F' s j k n S + ((F.twist j).h n (insert k S) - (f.twist j).rank n (insert k S)) := by
  have z : Indep ((F.twist (j - s.width)).cycles n S) s.sub := (i n).inf_left (by indep)
  have b : Indep ((F'.twist (j - s.width)).bounds n S) s.sub := (Apart _).map (i' _)
  have e : ((((F.twist (j - s.width)).cycles n S).map f.mat).tens s.sub).map (mult F' s) =
      ((((F.twist (j - s.width)).cycles n S).tens s.sub).map (mult F s)).map f.mat := by
    rw [map_tens z]; ext; simp [mult_app, fun a (x : F.ι × s.α → Ω.M) c => f.move a fun i => x (i, c)]
  have a := cost_arrowRank_le_add_quotRank (k := k) j n i' (sup_le ((f.twist (j - s.width)).map_cycles n S) ((F'.twist (j - s.width)).bounds_le n S)) (by indep)
  grw [sup_tens (by indep) b, Lin.Sub.map_sup, excess_sup_le₂, e, excess_eq_zero₂.2 ((map_mono (X := Lin.Sub.tens _ s.sub) _ inf_le_left).trans (mult_bounds F' s j k n S))] at a
  have u : exc (((((F.twist (j - s.width)).cycles n S).tens s.sub).map (mult F s)).map f.mat) _ ≤ arrowRank F' s j k n S :=
    excess_mono₃ (e.ge.trans (map_mono _ (isProduct_tens.mono ((f.twist (j - s.width)).map_cycles n S) le_rfl))) le_rfl
  have c := mult_cycles F s j k n S
  rw [arrowRank.eq_1 F, (f.twist (j - s.width)).rank_eq_sup, Cx.h_eq, Cx.h_eq]
  generalize (((F.twist (j - s.width)).cycles n S).tens s.sub).map (mult F s) = V at *
  have x : exc (V.map f.mat) _ ≤ (f.twist j).rank n (insert k S) := excess_mono₃ (map_mono _ c) le_rfl
  have y := (excess_mono₃ le_rfl ((f.twist j).map_bounds n (insert k S))).trans (excess_map_le₃ f.mat V _)
  refine ⟨by linarith, by linarith, ?_⟩
  have p := excess_triangle₄ V (kernel (f.twist j) n (insert k S)) ((F.twist j).bounds n (insert k S))
  rw [kernel, excess_of_ge₂ ((f.twist j).bounds_le_inf n _), excess_eq_rank_sub_rank_inf₂ V (_ ⊓ _), ← inf_assoc, inf_eq_left.2 c] at p
  rw [exc] at u; rw [Cx.Hom.rank_eq_inf]
  linarith [rk_push f.mat V ((F'.twist j).bounds n (insert k S))]

omit [DecidableEq Λ] in
theorem cost_exists_le_arrowRank_add [Complete Ω] [IsRich Ω] {C : CoinSiteAssignment Ω I} {Q V : Set Site} {ε : ℝ} (g : Generic (C.sites k) (C.spare k) Q (C.swap k) s.sub ε)
    (q : Q.Countable) (v : V.Countable) (d : Disjoint Q (C.sites k ∪ C.spare k)) (a : ∀ j n S, C.fits k (F.sub j n S) ∧ On (Q ∪ V)ᶜ (F.sub j n S))
    (b : ∀ j n, On (C.sites k ∪ C.spare k)ᶜ (F.sub j n S)) : ∃ U, (F.twist (j - s.width)).bounds n S ≤ U ∧ U ≤ (F.twist (j - s.width)).cycles n S ∧
      On (C.sites k)ᶜ U ∧ On Vᶜ U ∧ cost F s j k n S U ≤ arrowRank F s j k n S + ε * (F.twist (j - s.width)).h n S := by
  have oQ j n S : On Qᶜ (F.sub j n S) := On.mono (a j n S).2 (by simp)
  have oV j n S : On Vᶜ (F.sub j n S) := On.mono (a j n S).2 (by simp)
  have o j n : On (C.sites k ∪ C.spare k ∪ Q)ᶜ (F.sub j n S) := Set.compl_union .. ▸ On.inter (b j n) (oQ j n S)
  have e (X : Ω.Sub (F.ι × s.α)) Y : exc X (comap (mult F s) Y) = exc (X.map (mult F s)) Y := by rw [excess_eq_rank_sub_rank_inf₂, exc]; linarith [rk_push (mult F s) X Y]
  simpa only [e, cost, arrowRank, Cx.h_eq] using g.subquot ((C.countable k).union q) v d (C.packing k) (C.on_swap k) ((F.twist (j - s.width)).bounds_le n S)
    (map_le_iff.1 (mult_bounds F s j k n S)) (Class.map _ (o ..)) (Class.inf _ (o ..) (by in_class)) (Class.comap _ (Class.map _ (a ..).1.2))
    (Class.comap _ (Class.map _ (oQ ..))) ⟨Class.map _ (oV ..), Class.inf _ (oV ..) (by in_class), Class.comap _ (Class.map _ (oV ..))⟩

theorem grow_le_mult {l : Λ} {v : ℕ} (g) (X : Ω.Sub F.ι) : (F.grow l)^[v] X ≤ (X.left _).map (mult F (.line l v g)) :=
  Family.grow_le (j := 0) (a := 0) (b := v) (by omega) fun e z h => by
    convert (map_mult_le F (.line l v g)).1 le_rfl ⟨(e l).toNat, by have := h l; simp at this; omega⟩
    ext i; have := h i; have := z i; by_cases c : i = l <;> simp_all; omega

end SteinbergForms.Descent.Shadow

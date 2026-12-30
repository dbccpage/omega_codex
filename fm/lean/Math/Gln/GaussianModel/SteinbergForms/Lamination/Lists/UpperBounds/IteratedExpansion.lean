import Gln.GaussianModel.SteinbergForms.Lamination.Lists.UpperBounds.StarSpanningSets
import Gln.GaussianModel.SteinbergForms.Lamination.LocalIdeals.TaylorOneVariable

noncomputable section
namespace SteinbergForms.Lam.Lists
open SteinbergRankThree SteinbergRankThree.Half SteinbergRankThree.Lam GaussianFoundations Maass RankTwoForms Filter Finset Function MeasureTheory
open scoped NNReal

variable [SteinbergRankThree.Datum] {σ : Scale} {𝔪 : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {𝕜 : Coef} {f : (ι → Pair 𝔪) → Cl} {a : ι → Fin 2 → ℕ} {γ : ι → Mats 𝔪}
  {o : ι} {F : List (ι × Fin 2)}

def slot (k : ι × Fin 2) : Slot (ι → Pair 𝔪) (Hs 𝔪) := (Slot.pi k.1).comp (.pi k.2)

theorem slot_set (k j : ι × Fin 2) (z : ι → Pair 𝔪) (y) : (slot k).set z y j.1 j.2 = if j = k then y else z j.1 j.2 := by
  by_cases a : j.1 = k.1 <;> by_cases b : j.2 = k.2 <;> simp [slot, Prod.ext_iff, a, b]

def along (a : ι → Fin 2 → ℕ) (o : ι) (γ : ι → Mats 𝔪) (F : List (ι × Fin 2)) (f : (ι → Pair 𝔪) → Cl) : (ι → Pair 𝔪) → Cl :=
  F.foldr (fun k => (slot k).poly (a k.1 k.2) fun z => γ k.1 k.2 • z o k.2) f

theorem isLinear_along (a o) (γ : ι → Mats 𝔪) : ∀ F, IsLinear 𝕜 (along a o γ F)
  | [] => .id
  | k :: F => ((slot k).isLinear (φ := fun z => γ k.1 k.2 • z o k.2) (by is_fn) _).comp (isLinear_along a o γ F)

theorem isOper_along {a : σ → ι → Fin 2 → ℕ} (c : ∀ b e, IsCount (a · b e)) (o) (γ : ι → Mats 𝔪) : ∀ F, IsOper fun i => along (a i) o γ F
  | [] => .id
  | k :: F => ((slot k).isOper (𝕜 := ⊥) (φ := fun z => γ k.1 k.2 • z o k.2) (c k.1 k.2) (by is_fn)).comp (isOper_along c o γ F)

theorem along_outer {f : ι × Fin 2 → Hs 𝔪 → Cl} (h : ∀ k, IsFn 𝕜 (f k)) (n : F.Nodup) (i : ∀ k ∈ F, o ≠ k.1) (z) :
    along a o γ F (fun z => ∏ k, f k (z k.1 k.2)) z = ∏ k, if k ∈ F then taylorPoly (a k.1 k.2) (γ k.1 k.2 • z o k.2) (f k) (z k.1 k.2) else f k (z k.1 k.2) := by
  induction F generalizing z with
  | nil => simp [along]
  | cons b F k =>
    simp only [List.nodup_cons, List.forall_mem_cons] at n i
    have : (fun y => along a o γ F (fun z => ∏ k, f k (z k.1 k.2)) ((slot b).set z y)) = (∏ k ∈ univ.erase b,
        if k ∈ b :: F then taylorPoly (a k.1 k.2) (γ k.1 k.2 • z o k.2) (f k) (z k.1 k.2) else f k (z k.1 k.2)) • f b := by
      ext y; rw [k n.2 i.2, ← prod_erase_mul _ _ (mem_univ b), show (slot b).set z y o = z o from update_of_ne i.1 ..]
      exact congrArg₂ _ (prod_congr rfl fun c h => by simp [ne_of_mem_erase h, slot_set]) (by simp [n.1, slot_set])
    refine (congrArg (taylorPoly _ _ · _) this).trans ?_
    rw [← prod_erase_mul univ _ (mem_univ b), ite_eq_left List.mem_cons_self]
    generalize ∏ c ∈ univ.erase b, (_ : Cl) = t
    simp [taylorPoly, jetOf, (h b).taylor_smul, mul_sum, mul_assoc, slot]

theorem along_eq (n : F.Nodup) (i : ∀ k, k ∈ F ↔ k.1 ≠ o) (e : a o = 1) (r : γ o = 1) (h : IsFn 𝕜 f) :
    along a o γ F f = fun z => expand (piJets fun b => piJets fun e => lowJets _ (a b e)) (γ · • z o) f z := by
  have l := isLinear_along (𝕜 := 𝕜) a o γ F
  have k := isLinear_expand (𝕜 := 𝕜) (isFn_pi fun b => (isFn_pair_smul (γ b)).comp (isFn_apply o)) (piJets fun b => piJets fun e => lowJets _ (a b e))
  have u {f : (ι × Fin 2 → Hs 𝔪) → Cl} (h : IsFn 𝕜 f) : IsFn 𝕜 fun z : ι → Pair 𝔪 => f fun k => z k.1 k.2 := h.comp (by is_fn)
  refine @outer_induction _ (ι × Fin 2) _ (fun _ => Hs 𝔪) _ 𝕜 (fun f => along a o γ F (fun z => f fun k => z k.1 k.2) =
    fun z => expand (piJets fun b => piJets fun e => lowJets _ (a b e)) (γ · • z o) (fun z => f fun k => z k.1 k.2) z) (fun z => f fun b e => z (b, e))
    (h.comp (by is_fn)) (fun c p f h => ?_) fun f g p q a b => (l.add (u p) (u q)).trans (congr($a + $b).trans (k.add (u p) (u q)).symm)
  have v := u ((isFn_outer h).mono bot_le)
  refine (l.smul p v).trans (.trans (congrArg _ (funext fun z => ?_)) (k.smul p v).symm)
  refine (along_outer h n (fun k m => ((i k).1 m).symm) z).trans ?_
  simp only [outer, Fintype.prod_prod_type]
  rw [expand_outer (f := fun b (z : Pair 𝔪) => ∏ e, f (b, e) (z e)) fun b => isFn_outer fun e => h (b, e)]
  refine prod_congr rfl fun b _ => .trans (prod_congr rfl fun j _ => ?_) (expand_outer (fun e => h (b, e)) ..).symm
  rw [expand_low]
  obtain rfl | n := eq_or_ne b o
  · have (d : Jet (Hs 𝔪) 1) : d = ⟨0, by simp⟩ := Subtype.ext ((Finsupp.degree_eq_zero_iff _).1 (Nat.lt_one_iff.1 d.2))
    simp only [i, ne_eq, not_true, ite_false, r, one_smul, e, Pi.one_apply]
    rw [taylorPoly, Fintype.sum_eq_single _ fun d n => (n (this d)).elim]; simp [jetOf, monomialAt, (h _).constantCoeff_taylor]
  · simp [i, n]

variable {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {H : Type} [TopologicalSpace H] [MeasureSpace H] [OpensMeasurableSpace H]
  {L : Cuts K (ι → Pair 𝔪) H}

theorem app_mem_of_flat {A : σ → _} (op : IsOper A) {D : σ → _} (flat : ∀ i 𝕜 f, IsFn 𝕜 f → Flat (D i) γ (A i f) ∧ IsFn 𝕜 (A i f)) (r : γ o = 1) {t : ι → Width}
    (l : ∀ i d, d.split o = 0 → (∀ b ≠ o, ∀ e, orders (d.split b) e < expo (t b e) i) → d ∈ D i) {M : L.Sub}
    (h : ∀ b ≠ o, ∀ e, ∃ θ, (slot (b, e)).IsAxis (fun z => γ b e • z o e) θ ∧ L.vanishTo θ (t b e) ≤ M) {s} (e : L.only .univ s = s) : L.app A s ∈ M := by
  obtain ⟨F, n, f⟩ : ∃ F : List (ι × Fin 2), F.Nodup ∧ ∀ k, k ∈ F ↔ k.1 ≠ o := ⟨_, nodup_toList {k | k.1 ≠ o}, by simp⟩
  have a := isOper_along (a := fun i : σ => update (widthExponents t i) o 1) (fun b e => by
    obtain rfl | n := eq_or_ne b o; exacts [by simpa using .const 1, by simpa [n, widthExponents] using .expo _]) o γ
  have k (F : List _) (f : ∀ k ∈ F, k.1 ≠ o) {s} (e : L.only .univ s = s) : s - L.app (fun i => along (update (widthExponents t i) o 1) o γ F) s ∈ M := by
    induction F with
    | nil => rw [show L.app (fun i => along (update (widthExponents t i) o 1) o γ []) = 1 from Jets.app_id]; simp
    | cons k F i =>
      rw [List.forall_mem_cons] at f
      obtain ⟨θ, x, l⟩ := h k.1 f.1 k.2
      convert add_mem (i f.2) (l (x.sub_along_mem ((Cuts.only_app _ (a F) s).trans (congrArg _ e)) _)) using 1
      rw [sub_add_sub_cancel, Slot.along, ← Module.End.mul_apply, ← Jets.app_comp (x.isOper _) (a F)]
      congr 3; ext i g : 2; simp [along, f.1, widthExponents]
  have := (L.app_congr ((a F).comp op) .zero (.of_forall fun i g h => by
    obtain ⟨p, q⟩ := flat i _ g h
    refine (along_eq n f (update_self ..) r q).trans (funext fun z => sum_eq_zero fun d m => mul_eq_zero_of_left (p _ d ?_) _)
    have m (b e) : orders (d.split b) e < _ := mem_lowJets.1 (mem_piJets.1 (mem_piJets.1 m b) e)
    refine l i d (Finsupp.ext fun v => ?_) fun b n e => by simpa [n, widthExponents] using m b e
    have : orders (d.split o) v.1 = 0 := by simpa using m o v.1
    exact (Finsupp.split_apply ..).symm.trans congr($((Finsupp.degree_eq_zero_iff _).1 this) v.2))).trans Jets.app_zero
  rw [Jets.app_comp (a F) op] at this
  simpa only [← Module.End.mul_apply, this, LinearMap.zero_apply, sub_zero] using k F (fun k => (f k).1) ((Cuts.only_app _ op s).trans (congrArg _ e))

end SteinbergForms.Lam.Lists

import Gln.GaussianModel.SteinbergRankThree.Lamination.Products.ProductJets
import Gln.GaussianModel.SteinbergRankThree.Lamination.Ordinary.TaylorAlongGraph

noncomputable section

namespace SteinbergRankThree.Lam.Upper

open Half Function Finset
open scoped NNReal

variable [Datum] {ι : Type} [Fintype ι] {𝕜 : Coef} {f g : (ι → Hs) → Cl} {a a' : ι → ℕ} {o : ι} {m : ι → GL (Fin 3) ℚ_[ℓ]}

@[elab_as_elim] theorem pure_induction {p : ((ι → Hs) → Cl) → Prop} (f : (ι → Hs) → Cl) (h : IsFn 𝕜 f)
    (pure : ∀ c ∈ 𝕜, ∀ f : ι → Hs → Cl, (∀ a, IsFn ⊥ (f a)) → p (c • outer f)) (add : ∀ f g, IsFn 𝕜 f → IsFn 𝕜 g → p f → p g → p (f + g)) : p f :=
  outer_induction (p := p) h pure add

def coef (d : ∀ b, Jet Hs (a b)) (f : (ι → Hs) → Cl) (y : ι → Hs) : Cl :=
  (taylor y f).coeff (Finsupp.equivFunOnFinite.symm fun v => (d v.1).1 v.2)

@[fun_prop] theorem isFn_coef (h : IsFn 𝕜 f) (d : ∀ b, Jet Hs (a b)) : IsFn 𝕜 (coef d f) := h.coeff_taylor _

theorem coef_outer {f : ι → Hs → Cl} (h : ∀ b, IsFn 𝕜 (f b)) (d : ∀ b, Jet Hs (a b)) (y) : coef d (outer f) y = ∏ b, jetOf _ (y b) (f b) (d b) := by
  classical exact coeff_taylor_outer h y fun _ _ => rfl

theorem coef_add (h : IsFn 𝕜 f) (k : IsFn 𝕜 g) (d : ∀ b, Jet Hs (a b)) (y) : coef d (f + g) y = coef d f y + coef d g y := by
  simp [coef, h.taylor_add k]

theorem coef_sub (h : IsFn 𝕜 f) (k : IsFn 𝕜 g) (d : ∀ b, Jet Hs (a b)) (y) : coef d (f - g) y = coef d f y - coef d g y :=
  eq_sub_of_add_eq ((coef_add (f := f - g) (h.sub k) k d y).symm.trans (by simp))

theorem coef_smul (h : IsFn 𝕜 f) (c : Cl) (d : ∀ b, Jet Hs (a b)) (y) : coef d (c • f) y = c * coef d f y := by simp [coef, h.taylor_smul]

def term (d : ∀ b, Jet Hs (a b)) (y z : ι → Hs) : Cl := ∏ b, monomialAt (y b) (d b).1 (z b)

@[fun_prop] theorem isFn_term {y : (ι → Hs) → ι → Hs} (h : IsFn 𝕜 y) (d : ∀ b, Jet Hs (a b)) : IsFn 𝕜 fun z => term d (y z) z :=
  .prod fun b _ => .prod fun v _ => (((isFn_coord v).comp (isFn_apply b)).sub ((isFn_coord v).comp ((isFn_apply b).comp h))).pow _

variable [DecidableEq ι]

def box (a : ι → ℕ) (y : ι → Hs) (f : (ι → Hs) → Cl) (z : ι → Hs) : Cl := ∑ d : ∀ b, Jet Hs (a b), coef d f y * term d y z

theorem isFn_box {y : (ι → Hs) → ι → Hs} (h : IsFn 𝕜 f) (k : IsFn 𝕜 y) (a) : IsFn 𝕜 fun z => box a (y z) f z :=
  .sum fun d _ => ((isFn_coef h d).comp k).mul (isFn_term k d)

theorem box_add (h : IsFn 𝕜 f) (k : IsFn 𝕜 g) (a y) : box a y (f + g) = box a y f + box a y g := by
  ext; simp [box, coef_add h k, add_mul, sum_add_distrib]

theorem box_smul (h : IsFn 𝕜 f) (c : Cl) (a y) : box a y (c • f) = c • box a y f := by ext; simp [box, coef_smul h, mul_sum, mul_assoc]

theorem box_outer {f : ι → Hs → Cl} (h : ∀ b, IsFn 𝕜 (f b)) (a y) : box a y (outer f) = outer fun b => taylorPoly (a b) (y b) (f b) := by
  ext; simp only [box, coef_outer h, term, outer, taylorPoly, Fintype.prod_sum, prod_mul_distrib]

omit [DecidableEq ι] in
theorem isFn_pi_smul (m : ι → GL (Fin 3) ℚ_[ℓ]) : IsFn 𝕜 fun z : ι → Hs => m • z := isFn_pi fun b => Hs.isFn_smul (isFn_apply b) (m b)

theorem coef_subst (h : IsFn 𝕜 f) (k : IsFn 𝕜 g) (m : ι → GL (Fin 3) ℚ_[ℓ]) (d : ∀ b, Jet Hs (a b)) (y) :
    coef d (g * fun z => box a (m • y) f (m • z)) y = coef d (g * fun z => f (m • z)) y := by
  obtain ⟨𝕜', l, p⟩ := ((Filter.eventually_ge_atTop 𝕜).and (Coef.eventually_has (m • y))).exists
  replace h := h.mono l; replace k := k.mono l
  have u {f} (h : IsFn 𝕜' f) : IsFn 𝕜' fun z : ι → Hs => (f (m • z) : Cl) := h.comp (isFn_pi_smul m)
  have v {f} (h : IsFn 𝕜' f) := u (isFn_box h (isFn_point p) a)
  refine pure_induction g k (fun c _ g k => ?_) fun g g' k k' e e' => ?_
  swap
  · rw [add_mul, add_mul, coef_add (f := _ * _) (g := _ * _) (k.mul (v h)) (k'.mul (v h)), coef_add (f := _ * _) (g := _ * _) (k.mul (u h)) (k'.mul (u h)), e, e']
  replace k (b) : IsFn 𝕜' (g b) := (k b).mono bot_le
  have w {f} (h : IsFn 𝕜' f) : IsFn 𝕜' (outer g * f) := (isFn_outer k).mul h
  rw [smul_mul_assoc, smul_mul_assoc, coef_smul (w (v h)), coef_smul (w (u h))]; congr 1
  refine pure_induction f h (fun c _ f h => ?_) fun f f' h h' e e' => ?_
  swap
  · convert congr($e + $e') using 1
    · rw [← coef_add (w (v h)) (w (v h')), ← mul_add, box_add h h']; rfl
    · rw [← coef_add (w (u h)) (w (u h')), ← mul_add]; rfl
  replace h (b) : IsFn 𝕜' (f b) := (h b).mono bot_le
  have s (b) : IsFn 𝕜' fun z : Hs => m b • z := by is_fn
  have e {f : ι → Hs → Cl} (h : ∀ b, IsFn 𝕜' (f b)) :
      coef d (outer g * fun z => (c • outer f) (m • z)) y = c * ∏ b, jetOf _ (y b) (g b * f b ∘ (m b • ·)) (d b) := by
    have (b : ι) : IsFn 𝕜' (g b * f b ∘ (m b • ·)) := (k b).mul ((h b).comp (s b))
    rw [← coef_outer this, ← coef_smul (isFn_outer this)]; congr 1; ext; simp [outer, prod_mul_distrib, mul_left_comm]
  have t (b) : IsFn 𝕜' (taylorPoly (a b) ((m • y) b) (f b)) := (isLinear_taylorPoly (fun v => p ⟨b, v⟩) _).isFn (h b)
  rw [box_smul (isFn_outer h), box_outer h, e h, e t]
  refine congrArg _ (prod_congr rfl fun b _ => congrFun (taylorPoly_eq_iff.1 ?_) _)
  rw [← taylorPoly_mul (f' := taylorPoly _ _ _ ∘ (m b • ·)) (k b) ((t b).comp (s b)), Pi.smul_apply', taylorPoly_comp (h b) (s b), taylorPoly_mul (f' := f b ∘ (m b • ·)) (k b) ((h b).comp (s b))]

theorem coef_box (h : IsFn 𝕜 f) (d : ∀ b, Jet Hs (a b)) (y) : coef d (box a y f) y = coef d f y := by
  simpa using coef_subst (g := 1) h isFn_one 1 d y

def Flat (a : ι → ℕ) (m : ι → GL (Fin 3) ℚ_[ℓ]) (f : (ι → Hs) → Cl) : Prop := ∀ (d : ∀ b, Jet Hs (a b)) (x : Hs), coef d f (m · • x) = 0

theorem Flat.box (h : Flat a m f) (x : Hs) (z) : box a (m · • x) f z = 0 := by simp [Upper.box, h _ x]

omit [DecidableEq ι] in
theorem Flat.mono (h : Flat a m f) (l : a' ≤ a) (k : GL (Fin 3) ℚ_[ℓ]) : Flat a' (m * fun _ => k) f := fun d x => by
  simpa [mul_smul, coef] using h (fun b => ⟨(d b).1, (d b).2.trans_le (l b)⟩) (k • x)

theorem Flat.subst {k : ι → GL (Fin 3) ℚ_[ℓ]} (e : Flat a (k * m) f) (h : IsFn 𝕜 f) (i : IsFn 𝕜 g) : Flat a m fun z => g z * f (k • z) := fun d x => by
  have : k • (m · • x) = ((k * m) · • x) := funext fun b => (mul_smul (k b) (m b) x).symm
  refine (coef_subst h i k d _).symm.trans ?_
  simp only [this, e.box, ← Pi.zero_def, mul_zero]; simp [coef]

def star (a : ι → ℕ) (o : ι) (f : (ι → Hs) → Cl) (z : ι → Hs) : Cl := box a (fun _ => z o) f z

theorem isFn_star (h : IsFn 𝕜 f) (a o) : IsFn 𝕜 (star a o f) := isFn_box h (by is_fn) a

theorem Flat.star (h : Flat a 1 f) (o) : star a o f = 0 := funext fun z => by simpa [Upper.star] using h.box (z o) z

theorem coef_update (e : a o = 1) (h : IsFn 𝕜 f) (d : ∀ b, Jet Hs (a b)) (y) : coef d (fun z => f (update z o (y o))) y = coef d f y := by
  obtain ⟨𝕜', l, p⟩ := ((Filter.eventually_ge_atTop 𝕜).and (Coef.eventually_has (y o))).exists
  have u {f} (h : IsFn 𝕜' f) : IsFn 𝕜' fun z : ι → Hs => (f (update z o (y o)) : Cl) :=
    h.comp (isFn_pi fun b => by simp only [update_apply]; split_ifs; exacts [isFn_point p, isFn_apply b])
  refine pure_induction f (h.mono l) (fun c _ f h => ?_) fun f g h k a b => (coef_add (u h) (u k) d y).trans (by rw [coef_add h k, a, b])
  replace h (b) : IsFn 𝕜' (f b) := (h b).mono bot_le
  have k (b) : IsFn 𝕜' fun z => f b (if b = o then y o else z) := by split_ifs; exacts [(h b).comp (isFn_point p), h b]
  refine (coef_smul (u (isFn_outer h)) c d y).trans ?_
  rw [coef_smul (isFn_outer h), coef_outer h]; congr 1
  refine Eq.trans (by simp only [outer, update_apply]; rfl) ((coef_outer k d y).trans (prod_congr rfl fun b _ => ?_))
  split_ifs with n
  · subst n
    have : (d b).1 = 0 := (Finsupp.degree_eq_zero_iff _).1 (Nat.lt_one_iff.1 ((d b).2.trans_eq e))
    simp [jetOf, this, (h b).constantCoeff_taylor]
  · rfl

theorem flat_sub_star (e : a o = 1) (h : IsFn 𝕜 f) : Flat a 1 (f - star a o f) := fun d x => by
  obtain ⟨𝕜', l, p⟩ := ((Filter.eventually_ge_atTop 𝕜).and (Coef.eventually_has fun _ : ι => x)).exists
  simp only [Pi.one_apply, one_smul]
  rw [coef_sub h (isFn_star h a o), sub_eq_zero, ← coef_update e (isFn_star h a o), ← coef_box h, ← coef_update e (isFn_box (h.mono l) (isFn_point p) a)]
  simp [star]

def along (a : ι → ℕ) (o : ι) (m : ι → GL (Fin 3) ℚ_[ℓ]) (F : List ι) (f : (ι → Hs) → Cl) : (ι → Hs) → Cl :=
  F.foldr (fun b => taylorAlong (a b) b fun z => m b • z o) f

theorem isLinear_along (a o m) : ∀ F : List ι, IsLinear 𝕜 (along a o m F)
  | [] => ⟨id, fun _ _ => rfl, fun _ _ => rfl⟩
  | b :: F =>
    have h := isLinear_along a o m F
    have k : IsLinear 𝕜 (taylorAlong (a b) b fun z : ι → Hs => m b • z o) := isLinear_taylorAlong (by is_fn) _
    ⟨fun u => k.isFn (h.isFn u), fun u v => (congrArg _ (h.add u v)).trans (k.add (h.isFn u) (h.isFn v)),
      fun c u => (congrArg _ (h.smul c u)).trans (k.smul c (h.isFn u))⟩

theorem along_eq {F : List ι} (n : F.Nodup) (i : ∀ b, b ∈ F ↔ b ≠ o) (e : a o = 1) (r : m o = 1) (h : IsFn 𝕜 f) :
    along a o m F f = fun z => box a (m · • z o) f z := by
  have l := isLinear_along (𝕜 := 𝕜) a o m F
  refine pure_induction f h (fun c p f h => ?_) fun f g h k u v => by simp only [l.add h k, box_add h k, u, v]; rfl
  have k (F : List ι) (n : F.Nodup) (i : o ∉ F) (z) :
      along a o m F (outer f) z = ∏ b, if b ∈ F then taylorPoly (a b) (m b • z o) (f b) (z b) else f b (z b) := by
    induction F generalizing z with
    | nil => simp [along, outer]
    | cons b F k =>
      simp only [List.nodup_cons, List.mem_cons, not_or] at n i
      have : (fun y => along a o m F (outer f) (update z b y)) =
          (∏ c ∈ univ.erase b, if c ∈ b :: F then taylorPoly (a c) (m c • z o) (f c) (z c) else f c (z c)) • f b := by
        ext y; rw [k n.2 i.2, ← prod_erase_mul _ _ (mem_univ b)]
        exact congrArg₂ _ (prod_congr rfl fun c h => by simp [ne_of_mem_erase h, i.1]) (by simp [n.1])
      refine (congrArg (taylorPoly _ _ · _) this).trans ?_
      rw [← prod_erase_mul univ _ (mem_univ b), ite_eq_left List.mem_cons_self]
      generalize ∏ c ∈ univ.erase b, (_ : Cl) = t
      simp [taylorPoly, jetOf, (h b).taylor_smul, mul_sum, mul_assoc]
  ext z
  rw [l.smul p ((isFn_outer h).mono bot_le), box_smul (isFn_outer h), box_outer h, Pi.smul_apply, k F n (by simp [i])]
  refine congrArg _ (prod_congr rfl fun b _ => ?_)
  obtain rfl | n := eq_or_ne b o
  · have (d : Jet Hs 1) : d = ⟨0, by simp⟩ := Subtype.ext ((Finsupp.degree_eq_zero_iff _).1 (Nat.lt_one_iff.1 d.2))
    simp only [i, ne_eq, not_true, ite_false, r, one_smul, e]
    rw [taylorPoly, Fintype.sum_eq_single _ fun d n => (n (this d)).elim]; simp [jetOf, monomialAt, (h b).constantCoeff_taylor]
  · simp [i, n]

theorem isOper_along {σ : Maass.Scale} {a : σ → ι → ℕ} (c : ∀ b, IsCount (a · b)) (o m) : ∀ F : List ι, IsOper fun i => along (a i) o m F
  | [] => by unfold along; simp only [List.foldr_nil]; ordinary
  | b :: F => (isOper_taylorAlong (𝕜 := ⊥) (c b) (by is_fn)).comp (isOper_along c o m F)

end SteinbergRankThree.Lam.Upper

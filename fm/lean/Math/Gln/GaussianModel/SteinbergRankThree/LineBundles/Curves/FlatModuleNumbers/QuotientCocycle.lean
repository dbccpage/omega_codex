import Gln.GaussianModel.SteinbergRankThree.LineBundles.Curves.FlatModuleNumbers.DirectSum
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Curves.FlatModuleNumbers.KoszulEulerCharacteristic
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Curves.FlatModuleNumbers.CentralDifferences
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Curves.Gluing.Main

noncomputable section
namespace SteinbergRankThree.Bundles.Curves.Numbers
open CategoryTheory Function NefGradedModule
open Submodule.Quotient (mk mk_surjective)
universe u
variable {M : Weights} {R : Type u} [Ring R] {P T : NefGradedModule M R} {δ ε : M.Vert} {a b c a' b' : M.nef} {C : Coefficients}

theorem mk_eq_zero (m : 1 ∈ M.sec (b - a)) {x} : (mk x : (T.quot a b).obj c) = 0 ↔ ∃ y, T.act (a + c) (b + c) 1 y = x :=
  (Submodule.Quotient.mk_eq_zero _).trans (by simp [lower, m])

theorem act_act_one (m : 1 ∈ M.sec (b - a)) (n : 1 ∈ M.sec (b' - b)) (x) : T.act _ (b' + c) 1 (T.act (a + c) (b + c) 1 x) = T.act _ _ 1 x := by
  rw [T.act_act (by simpa) (by simpa), mul_one]

variable (T) in
theorem exists_quotMap (m : 1 ∈ M.sec (b - a)) (m' : 1 ∈ M.sec (b' - a')) (k : 1 ∈ M.sec (a' - a)) (l : 1 ∈ M.sec (b' - b)) :
    ∃ u : T.quot a b ⟶ T.quot a' b', ∀ c x, u.app c (mk x) = mk (T.act _ _ 1 x) := by
  refine ⟨⟨fun c => Submodule.mapQ _ _ (T.act (b + c) (b' + c) 1) fun x h => ?_, fun {c d s} h => (mk_surjective _).forall.2 fun x => ?_⟩, fun _ _ => rfl⟩
  · obtain ⟨y, rfl⟩ := (mk_eq_zero m).1 ((Submodule.Quotient.mk_eq_zero _).2 h)
    exact (Submodule.Quotient.mk_eq_zero ((T.lower a' b').obj c)).1 ((mk_eq_zero m').2 ⟨_, (act_act_one k m' y).trans (act_act_one m l y).symm⟩)
  · simp only [h, dite_true, Submodule.mapQ_apply]
    exact congrArg _ (T.act_comm (by simpa) (by simpa using h) (by abel) x)

theorem quot_ann (p : 0 ≤ δ) (e : b - a = M.wt δ) (c x) : x ∈ ann (T.quot a b) δ c := mem_ann.2 fun d s m => by
  obtain ⟨x, rfl⟩ := mk_surjective _ x
  rw [Sub.quot_act _ (sec_of_sub p m), mk_eq_zero (one_mem_sub p e)]
  exact ⟨T.act (b + c) _ s x, by rw [T.act_act (by simpa using one_mem_sub p e) (by convert m using 2; push_cast [← e]; abel), one_mul]⟩

theorem sub_eq_add (e : b - a = M.wt δ) (f : c - b = M.wt ε) : c - a = M.wt (δ + ε) := by simp [← e, ← f]

variable [Length R]

variable (T P) in
def Stands (a : M.nef) (δ : M.Vert) : Prop := P.Good ∧ ∀ c b : M.nef, b - (a + c).1 = M.wt δ → Nonempty (T.quot (a + c) b ≅ P.shift c)

variable (σ : Size M R)

theorem Size.exists_poly (p : P.Good) : ∃ g ∈ poly M, ∀ a : M.nef, g a = σ.size (P.shift a) :=
  Numbers.exists_poly fun _ _ _ h => funext fun a => by simpa only [diff_pow, shift_shift, Pi.zero_apply] using σ.euler (p.shift a) h

theorem Size.exists_lengths (T δ) : ∃ g ∈ poly M, ∀ {P} {a : M.nef}, Stands P T a δ → ∀ c : M.nef, g (a + c) = σ.size (P.shift c) := by
  by_cases! h : ∀ P a, ¬Stands P T a δ
  · exact ⟨0, zero_mem _, by simp [h]⟩
  obtain ⟨Q, b, q⟩ := h
  obtain ⟨g, m, e⟩ := σ.exists_poly q.1
  refine ⟨_, poly_move m (-b), fun {P a} p c => ?_⟩
  obtain ⟨f, n, k⟩ := σ.exists_poly p.1
  suffices move (-b.1) g = move (-a.1) f by rw [this]; simpa using k c
  refine poly_ext (poly_move m _) (poly_move n _) ?_
  filter_upwards [large_add (-a.1), large_add (-b.1), large_add (M.wt δ)] with x u v w
  obtain ⟨i⟩ := p.2 ⟨_, u⟩ ⟨_, w⟩ (by simp)
  obtain ⟨j⟩ := q.2 ⟨_, v⟩ ⟨_, w⟩ (by simp)
  rw [show a + ⟨_, u⟩ = b + ⟨_, v⟩ by ext; simp] at i
  exact (e ⟨_, v⟩).trans ((σ.size_congr (q.1.shift _) (p.1.shift _) (j.symm ≪≫ i)).trans (k ⟨_, u⟩).symm)

def Size.lengths (T : NefGradedModule M R) (δ : M.Vert) : M.Λ → ℝ := (σ.exists_lengths T δ).choose

theorem Stands.shift (h : Stands P T a δ) (c : M.nef) : σ.lengths T δ (a + c) = σ.size (P.shift c) := (σ.exists_lengths T δ).choose_spec.2 h c

theorem Stands.eq (h : Stands P T a δ) : σ.lengths T δ a = σ.size P := by simpa [shift_zero] using h.shift σ 0

theorem central_eq (F : Factor M C) (j f t) : central f F.base (F.curve t) = ∑ I, sg I * f ⟨_, pt_mem F j (t, I)⟩ := by
  rw [central, Finset.sum_div]
  exact Finset.sum_congr rfl fun I _ => by rw [mul_div_right_comm]; exact congrArg _ (dite_eq_left (pt_mem F j (t, I)))

variable (t : T.Flat)
include t

theorem exists_sequence (p : 0 ≤ δ) (q : 0 ≤ ε) (e : b - a = M.wt δ) (f : c - b = M.wt ε) :
    ∃ (u : T.quot a b ⟶ T.quot a c) (v : T.quot a c ⟶ T.quot b c),
      (∀ d, Injective (u.app d)) ∧ (∀ d, Function.Exact (u.app d) (v.app d)) ∧ ∀ d, Surjective (v.app d) := by
  have ab := one_mem_sub p e
  have bc := one_mem_sub q f
  have ac := one_mem_sub (add_nonneg p q) (sub_eq_add e f)
  obtain ⟨u, h⟩ := exists_quotMap T ab ac (by simp [M.one_mem]) bc
  obtain ⟨v, k⟩ := exists_quotMap T ac bc ab (by simp [M.one_mem])
  simp only [act_one] at k
  refine ⟨u, v, fun d => (injective_iff_map_eq_zero _).2 <| (mk_surjective _).forall.2 fun x z => ?_, fun d => (mk_surjective _).forall.2 fun x => ?_,
    fun d => (mk_surjective _).forall.2 fun x => ⟨_, k d x⟩⟩
  · rw [h, mk_eq_zero ac] at z
    exact (mk_eq_zero ab).2 (z.imp fun y z => t.injective q (by simpa) ((act_act_one ab bc y).trans z))
  refine ⟨fun z => ?_, fun ⟨y, z⟩ => ?_⟩
  · obtain ⟨y, rfl⟩ := (mk_eq_zero bc).1 (k d x ▸ z); exact ⟨_, h d y⟩
  · obtain ⟨y, rfl⟩ := mk_surjective _ y
    rw [← z, h, k, mk_eq_zero bc]; exact ⟨y, rfl⟩

theorem stands_quot (p : 0 ≤ δ) (e : b - a = M.wt δ) : Stands (T.quot a b) T a δ := ⟨t.good p e, fun c d f => by
  obtain rfl : d = b + c := by ext; push_cast at *; grind
  exact quot_shift T (one_mem_sub p e) c⟩

theorem exact_quot (p : 0 ≤ δ) (e : b - a = M.wt δ) : Exact (T.quot a b) := by rintro n w s ⟨c, μ, k, rfl⟩; exact t.exact_quot p e c μ s k

theorem stands_ann (d : δ ⊓ ε = 0) (e : b - a = M.wt (δ + ε)) : Stands (sub (annSub (T.quot a b) (nonneg_left d))) T a δ := by
  obtain ⟨p, q⟩ := le_inf_iff.1 d.ge
  have r := add_nonneg p q
  refine ⟨Exact.good (exact_quot t r e) d (quot_ann r e) (t.good r e) p, fun c o f => ?_⟩
  have g : (b + c).1 - o = M.wt ε := by push_cast [map_add] at *; grind
  obtain ⟨u, v, h, k, -⟩ := exists_sequence t p q f g
  obtain ⟨i⟩ := quot_shift T (one_mem_sub r e) c
  refine Exact.iso (exact_quot t r e) d (quot_ann r e) p (exact_quot t q g) (quot_ann p f) (quot_ann q g) (u ≫ i.hom) (i.inv ≫ v)
    (fun a => (isoApp i a).injective.comp (h a)) fun a x z => ((k a _).1 z).imp fun _ => (isoApp i a).eq_symm_apply.1

theorem Size.cocycle : Cocycle (σ.lengths T) := by
  have m (δ) : σ.lengths T δ ∈ poly M := (σ.exists_lengths T δ).choose_spec.1
  have l (δ) : ∀ᶠ a in large M, ∃ b : M.nef, b - a = M.wt δ := (large_add (M.wt δ)).mono fun _ m => ⟨⟨_, m⟩, by simp⟩
  refine ⟨fun _ => m _, fun {δ ε} p q => poly_ext (m _) (add_mem (m _) (poly_move (m _) _)) ?_, fun δ ε d => poly_ext (m _) (add_mem (m _) (m _)) ?_⟩
  · filter_upwards [large_nef, l δ, l (δ + ε)] with a n ⟨b, e⟩ ⟨c, g⟩
    lift a to M.nef using n
    have f : c - b = M.wt ε := by rw [map_add] at g; grind
    obtain ⟨u, v, h, k, s⟩ := exists_sequence t p q e f
    rw [Pi.add_apply, move_apply, ← e, add_sub_cancel, (stands_quot t p e).eq, (stands_quot t q f).eq, (stands_quot t (add_nonneg p q) g).eq]
    exact σ.add (t.good p e) (t.good (add_nonneg p q) g) (t.good q f) h k s
  filter_upwards [large_nef, l (δ + ε)] with a n ⟨b, e⟩
  lift a to M.nef using n
  have r := add_nonneg (nonneg_left d) (nonneg_right d)
  have u := stands_ann t d e
  have v := stands_ann t (inf_comm δ ε ▸ d) (add_comm δ ε ▸ e)
  rw [Pi.add_apply, u.eq, v.eq, (stands_quot t r e).eq, ← σ.size_sum u.1 v.1 (isSum ..) (u.1.prod v.1)]
  exact σ.size_congr (t.good r e) (u.1.prod v.1) (Exact.split (exact_quot t r e) d (quot_ann r e) ..).some.symm

theorem Size.step (σ' : Size M R) {F : Factor M C} (h : ∀ {P : NefGradedModule M R}, P.Good → ∀ {U j}, MeasurableSet U → U ⊆ C.colour ⁻¹' {j} →
    P.Supported (F.bump U) → F.Pairs U (fun a => σ.size (P.shift a)) (σ'.size P)) : Step F (σ.lengths T) (σ'.lengths T) := by
  refine ⟨σ.cocycle t, σ'.cocycle t, fun {θ a δ v} p ⟨m, ε, d, k⟩ ⟨U, j, n, u, c, l, z⟩ => ?_⟩
  lift a to M.nef using m
  have s := stands_ann t (a := a) (b := ⟨_, k⟩) d (by simp)
  have := h s.1 u c ⟨n, fun a b e => ?_⟩ v θ p z
  · simpa only [central_eq F j, ← s.shift, ← s.eq, op_apply, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc, Pi.one_apply, one_mul] using this
  have o : 1 ∈ M.sec (b - a - M.wt δ) := by rw [e, ← map_sub]; exact M.one_mem_wt (sub_nonneg.2 l)
  exact LinearMap.ext fun x => Subtype.ext ((sub_act _ (sec_of_sub (nonneg_left d) o) x).trans (mem_ann.1 x.2 b 1 o))

end SteinbergRankThree.Bundles.Curves.Numbers

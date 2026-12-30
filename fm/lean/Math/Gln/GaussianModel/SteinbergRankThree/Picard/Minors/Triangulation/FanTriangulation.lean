import Gln.GaussianModel.SteinbergRankThree.Picard.Minors.Triangulation.TypeFolding

noncomputable section

namespace SteinbergRankThree.Picard.Minors.Fan

open Half Vertex Function Set Mesh Classical

variable [Datum] {ι : Type} {f : Pt ι → ℝ} {x y z : Pt ι} {K : Set (Option (ι × ZMod 3) → ℚ)} (T : Fan K)

def Tiles : Prop := ∀ ⦃z a⦄, T.hat (types z) a ≠ 0 → Folded z a

theorem exists_tiles [Finite ι] {F : Set ((Option (ι × ZMod 3) → ℚ) → ℚ)} (n : F.Finite) :
    ∃ (K : _) (T : Fan K), T.Tiles ∧ ∀ g ∈ F, Conical g → T.Linear g := by
  have := Fintype.ofFinite ι
  have p : (0 : ℚ) < Fintype.card ι + 1 := by positivity
  obtain ⟨T⟩ := nonempty (K := {p : Option (ι × ZMod 3) → ℚ | ∑ s, p s = Fintype.card ι + 1}) p (by simp [-Fintype.sum_option])
  have c (i : ι) := (Conical.sum .univ fun t : ZMod 3 => .coord (some (i, t))).add (.neg (.coord none))
  obtain ⟨T, l⟩ := T.exists_forall_linear (F := {g ∈ F | Conical g} ∪ range fun i p => |∑ t, p (some (i, t)) - p none|)
    (convex_hyperplane ⟨fun _ _ => Finset.sum_add_distrib, fun _ _ => (Finset.mul_sum ..).symm⟩ _) ((n.sep _).union (finite_range _))
    (by rintro _ (h | ⟨i, rfl⟩); exacts [h.2, by simpa only [abs, sub_eq_add_neg] using (c i).sup (c i).neg])
  refine ⟨_, T, fun z a n => ?_, fun g m c => l g (.inl ⟨m, c⟩)⟩
  have e i := sub_eq_zero.1 (abs_eq_zero.1 ((l _ (.inr ⟨i, rfl⟩)).eq_zero (by simp) (types_nonneg z) n (by simp [sum_types])))
  have o : a none = 1 := by
    have := (T.mem n).1.out
    simp only [Fintype.sum_option, Fintype.sum_prod_type, e, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    exact mul_left_cancel₀ p.ne' (by linarith)
  exact ⟨(T.mem n).2, o, o ▸ e, fun s => (T.linear_coord s).eq_zero (fun _ h => h s) (types_nonneg z) n⟩

def lift (x z : Pt ι) : ℝ := if Face x z then T.hat (types z) (types x) else 0

theorem lift_ne_zero : T.lift x z ≠ 0 ↔ Face x z ∧ T.hat (types z) (types x) ≠ 0 := by simp [lift]

theorem lift_nonneg (x z) : 0 ≤ T.lift x z := ite_nonneg (mod_cast T.nonneg (types_nonneg z) _) le_rfl

theorem lift_mul_le (x z : Pt ι) (i u) : T.lift x z * x i u ≤ z i u := by
  by_cases n : T.lift x z * x i u = 0
  · exact n ▸ Pos.nonneg ..
  obtain ⟨f, h⟩ := T.lift_ne_zero.1 (left_ne_zero_of_mul n)
  have n := f i u (right_ne_zero_of_mul n)
  simpa [lift, f, f.types_eq n, (Face.refl z).types_eq n] using
    Rat.cast_mono (K := ℝ) ((T.linear_coord (i, type u)).mul_le (fun _ h => h _) (types_nonneg z) h)

theorem isPiecewiseLinear_lift [Finite ι] (x) : IsPiecewiseLinear (T.lift x) := by
  have := Fintype.ofFinite ι
  obtain ⟨f, h, e⟩ := exists_isPiecewiseLinear_of_conical (T.conical (types x)) (lead x)
  let F (o : Option (Σ i, (x i).finite.toFinset)) : Pt ι → ℝ := o.elim (f · ⊔ 0) fun s z => (x s.1 s.2)⁻¹ * z s.1 s.2
  have e z (h : Face x z) : F none z = T.lift x z := by
    simpa [F, lift, h, e z fun i => Pos.pos_iff.2 (h _ _ (Minors.sees_lead x i).ne')] using T.lift_nonneg x z
  refine (IsPiecewiseLinear.inf' (F := F) Finset.univ_nonempty fun o _ => ?_).congr fun z => le_antisymm ?_ (Finset.le_inf' _ _ fun o _ => ?_)
  · exact o.rec (h.sup .zero) fun s => .mul (.coord ..) ⟨(weight (x s.1) s.2)⁻¹, by simp⟩
  · by_cases h : Face x z
    · exact e z h ▸ Finset.inf'_le (F · z) (by simp)
    obtain ⟨i, u, a, b⟩ : ∃ i u, x i u ≠ 0 ∧ z i u = 0 := by simpa [Face] using h
    exact Finset.inf'_le_of_le _ (Finset.mem_univ (some ⟨i, u, by simpa⟩)) (by simp [F, b, lift_nonneg])
  obtain _ | ⟨i, u, m⟩ := o
  · by_cases h : Face x z
    exacts [(e z h).ge, by simp [F, lift, h]]
  · exact (le_inv_mul_iff₀' (Pos.pos_iff.2 (by simpa using m))).2 (T.lift_mul_le ..)

theorem finite_lift [Finite ι] (v : Corner ι) : {x | ∃ z, v.Sees z ∧ T.lift x z ≠ 0}.Finite := by
  refine .of_injOn (f := fun x : Pt ι => (types x, fun i => support (x i))) ?_ (fun x _ y _ e => ?_) (T.finite.prod (Finite.pi fun i => (finite_star (v i)).powerset))
  · rintro x ⟨z, s, n⟩
    obtain ⟨f, n⟩ := T.lift_ne_zero.1 n
    exact ⟨⟨_, n⟩, fun i _ u m => (z i).near (s i).ne' (f i u m)⟩
  · exact injOn_types y (fun i => (congrFun (Prod.ext_iff.1 e).2 i).subset) (Face.refl y) (Prod.ext_iff.1 e).1

namespace Tiles

variable {T} (h : T.Tiles)

include h

theorem finsum_lift {g} (l : T.Linear g) (e : ∀ x, Face x z → f x = g (types x)) : ∑ᶠ x, T.lift x z * f x = f z := by
  rw [e z (.refl z), T.linear_iff.1 l _ (types_nonneg z), Rat.cast_sum, ← finsum_face (fun a m => h (Finsupp.mem_support_iff.1 m)) _ (by simp +contextual)]
  exact finsum_congr fun x => by simp +contextual [lift, e]

theorem fills (z) (c : Pt ι → ℚ) (p : 0 ≤ c) (s : support c ⊆ support (T.lift · z)) (e : ∑ᶠ x, c x = 1) : ∃ y, ∀ x, T.lift x y = c x := by
  have : Nonempty (Pt ι) := ⟨z⟩
  have s x (n : c x ≠ 0) := T.lift_ne_zero.1 (s n)
  obtain ⟨d, l, k⟩ : ∃ d : _ →₀ ℚ, (∀ a, 0 ≤ d a ∧ (T.hat (types z) a = 0 → d a = 0)) ∧ ∀ x, Face x z → d (types x) = c x := by
    refine ⟨.onFinset (T.hat (types z)).support (fun a => if T.hat (types z) a = 0 then 0 else c (invFunOn types {x | Face x z} a)) (by simp +contextual),
      fun a => ⟨ite_nonneg le_rfl (p _), by simp +contextual⟩, fun x f => ?_⟩
    rw [Finsupp.onFinset_apply, (injOn_types z).leftInvOn_invFunOn f]; grind
  have S a (m : a ∈ d.support) : Folded z a := h (mt (l a).2 (Finsupp.mem_support_iff.1 m))
  obtain ⟨y, f, t⟩ := Folded.exists_face <| (convex_folded z).sum_mem (fun a _ => (l a).1)
    (by rw [← finsum_face S d (by simp), ← e]; exact finsum_congr (by grind)) S
  have t : T.hat (types y) = d := t ▸ T.fills (types_nonneg z) l
  refine ⟨y, fun x => ?_⟩
  rw [lift, t]
  split_ifs with b
  · rw [k x (b.trans f)]
  contrapose! b
  have n : c x ≠ 0 := mod_cast b.symm
  obtain ⟨w, a, b⟩ := (h (z := y) (a := types x) (by rwa [t, k x (s x n).1])).exists_face
  rwa [← injOn_types z (a.trans f) (s x n).1 b]

def mesh [Finite ι] : Mesh ι where
  hat := T.lift
  nonneg := T.lift_nonneg
  isPiecewiseLinear₂ := T.isPiecewiseLinear_lift
  smul := by simp [lift]
  finite := T.finite_lift
  sum z := by simpa using h.finsum_lift (f := 1) (z := z) (T.linear_coord none) (by simp)
  coord _ i u := h.finsum_lift ((T.linear_coord _).mul _) fun _ f => f.val_eq i u
  fills := h.fills

end Tiles

end SteinbergRankThree.Picard.Minors.Fan

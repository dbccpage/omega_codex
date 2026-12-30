import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Twist.GradedFamilies
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Realisation.OperatorMatrixRank
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.Length.Interiors
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.ThetaKoszul.KoszulComplexes
import Gln.GaussianModel.SteinbergRankThree.Lamination.Dimension.Module.Main

noncomputable section
namespace SteinbergRankThree.Isogeny.Leading
open GaussianFoundations Maass RankTwoForms Lam Bundles World MulOpposite Submodule
open scoped ENNReal

variable [Datum] {K : Lin} [Tensor K] [ValuedField K] {V W G α β : Type} [AddCommGroup V] [Module (Bop K)ᵐᵒᵖ V] [AddCommGroup W] [Module (Bop K)ᵐᵒᵖ W]
  [AddCommMonoid G] [Fintype β] {A B : Submodule (UnitBallSubring₆ K) V}

def latticeDim (A : Submodule (UnitBallSubring₆ K) V) : ℝ≥0∞ := dim (span (Bop K)ᵐᵒᵖ (A : Set V))

@[gcongr] theorem latticeDim_mono (l : A ≤ B) : latticeDim A ≤ latticeDim B := dim_mono (span_mono l)

@[simp] theorem latticeDim_bot : latticeDim (⊥ : Submodule (UnitBallSubring₆ K) V) = 0 := by simp [latticeDim]

theorem latticeDim_map (f : V →ₗ[UnitBallSubring₆ K] W) : latticeDim (A.map f) = dim ((span (Bop K)ᵐᵒᵖ (A : Set V)).map (toBoundedOperatorLinear f)) := by rw [map_span]; rfl

theorem span_inf_ker (f : V →ₗ[UnitBallSubring₆ K] W) : span (Bop K)ᵐᵒᵖ (A ⊓ f.ker : Submodule _ V) = span (Bop K)ᵐᵒᵖ (A : Set V) ⊓ (toBoundedOperatorLinear f).ker := by
  refine le_antisymm (span_le.2 fun _ m => ⟨subset_span m.1, m.2⟩) fun x ⟨k, z⟩ => ?_
  obtain ⟨t, y, m, rfl⟩ := mem_span_iff_deep.1 k
  exact mem_span_iff_deep.2 ⟨t, y, ⟨m, mulPower_injective (K := K) t (((integral_linear_map_smul_operator ..).symm.trans z).trans (map_zero _).symm)⟩, rfl⟩

theorem latticeDim_map_add (f : V →ₗ[UnitBallSubring₆ K] W) (A) : latticeDim (map f A) + latticeDim (A ⊓ f.ker) = latticeDim A := by rw [latticeDim_map, latticeDim, span_inf_ker, dim_map_add, latticeDim]

theorem latticeDim_map_le {W' : Type} [AddCommGroup W'] [Module (Bop K)ᵐᵒᵖ W'] {f : V →ₗ[UnitBallSubring₆ K] W} {g : V →ₗ[UnitBallSubring₆ K] W'} (h : ∀ x ∈ A, g x = 0 → f x = 0) :
    latticeDim (A.map f) ≤ latticeDim (A.map g) := by
  simp only [latticeDim_map]
  exact dim_map_le_dim_map fun x m z => (span_le (p := (toBoundedOperatorLinear f).ker)).2 (fun y k => h y k.1 k.2) ((span_inf_ker g).ge ⟨m, z⟩)

theorem latticeDim_prod (A : Submodule (UnitBallSubring₆ K) V) (B : Submodule (UnitBallSubring₆ K) W) : latticeDim (A.prod B) = latticeDim A + latticeDim B := by
  rw [latticeDim, prod_coe, span_prod_eq _ A.zero_mem B.zero_mem, dim_prod]; rfl

theorem latticeDim_two (A : Submodule (UnitBallSubring₆ K) V) : latticeDim (pi .univ fun _ : Fin 2 => A) = 2 * latticeDim A := by
  rw [← latticeDim_map_add (LinearEquiv.finTwoArrow (UnitBallSubring₆ K) V).toLinearMap, LinearEquiv.ker, inf_bot_eq, latticeDim_bot, add_zero, two_mul, ← latticeDim_prod]
  congr 1; ext; simp [-mem_map, mem_map_equiv]

def act (M : Matrix α β (Module.End (Bop K)ᵐᵒᵖ V)) : (β → V) →ₗ[UnitBallSubring₆ K] α → V := .pi fun r => ∑ c, (M r c).restrictScalars _ ∘ₗ .proj c

@[simp] theorem act_apply (M : Matrix α β (Module.End (Bop K)ᵐᵒᵖ V)) (s r) : act M s r = ∑ c, M r c (s c) := by simp [act]

variable {q : Fin 2 → Module.End (Bop K)ᵐᵒᵖ V}

theorem latticeDim_pencil {N : ℕ → Submodule (UnitBallSubring₆ K) V} (h : KosExact q fun S => N S.card) (c : Commute (q 0) (q 1)) (d : ∀ n k, ∀ s ∈ N n, q k s ∈ N (n + 1)) :
    latticeDim (N 2) + latticeDim (N 0) = 2 * latticeDim (N 1) := by
  let r (k) := (q k).restrictScalars (UnitBallSubring₆ K)
  have c (s) : q 0 (q 1 s) = q 1 (q 0 s) := LinearMap.congr_fun c s
  rw [two_mul, ← latticeDim_prod (N 1), ← latticeDim_map_add ((r 1).coprod (-r 0)), ← latticeDim_map_add ((r 0).prod (r 1)) (N 0),
    show N 0 ⊓ _ = ⊥ from eq_bot_iff.2 fun s m => h.eq_zero m.1 (by simpa [r] using m.2), latticeDim_bot, add_zero]
  congr 2 <;> refine le_antisymm ?_ ?_
  · intro s k
    obtain ⟨y, m, rfl⟩ := h.top k
    exact ⟨(y 1, -y 0), ⟨m 1, neg_mem (m 0)⟩, by simp [r, add_comm]⟩
  · rintro _ ⟨y, m, rfl⟩; exact add_mem (d _ _ _ m.1) (neg_mem (d _ _ _ m.2))
  · rintro _ ⟨y, m, rfl⟩; exact ⟨⟨d _ _ _ m, d _ _ _ m⟩, by simp [r, c]⟩
  · intro y ⟨m, z⟩
    have z : q 1 y.1 = q 0 y.2 := add_neg_eq_zero.1 z
    obtain ⟨s, m, e⟩ := h.one (x := ![y.1, y.2]) (Fin.forall_fin_two.2 m) (by simp [z])
    exact ⟨s, m, Prod.ext (e 0) (e 1)⟩

theorem latticeDim_le_kron {G' : Type} [AddCommMonoid G'] {T : G → Submodule (UnitBallSubring₆ K) V} {U : G' → Submodule (UnitBallSubring₆ K) V} (l : ∀ a, ∃ b, T a ≤ U b) {n}
    {m : Fin n → Matrix (Fin 2) (Fin 2) (Module.End (Bop K)ᵐᵒᵖ V)} {q : Fin n → Fin 2 → Module.End (Bop K)ᵐᵒᵖ V} {e : Fin n → G}
    (deg : ∀ j, ∃ μ, ∀ r c, HasDeg U (m j r c) μ) (comm : ∀ i j k r c, Commute (q i k) (m j r c))
    (ker : ∀ j b (s : Fin 2 → V), (∀ c, s c ∈ U b) → act (m j) s = 0 → ∑ c, q j c (s c) = 0)
    (onto : ∀ j a, ∀ s ∈ T (a + e j), ∃ y : Fin 2 → V, (∀ c, y c ∈ T a) ∧ ∑ c, q j c (y c) = s) (a) :
    latticeDim (T (a + ∑ j, e j)) ≤ latticeDim ((pi .univ fun _ => T a).map (act (kron m))) := by
  have up {n} {m : Fin n → Matrix (Fin 2) (Fin 2) (Module.End (Bop K)ᵐᵒᵖ V)} (deg : ∀ j, ∃ μ, ∀ r c, HasDeg U (m j r c) μ) (a) :
      ∃ b, ∀ r c, ∀ s ∈ U a, kron m r c s ∈ U b := by
    induction n with
    | zero => exact ⟨a, by simp [kron]⟩
    | succ n i =>
      obtain ⟨b, h⟩ := i (deg ·.succ)
      obtain ⟨μ, k⟩ := deg 0
      exact ⟨b + μ, fun r c s x => by rw [kron_succ]; exact k _ _ (h _ _ s x)⟩
  induction n generalizing a with
  | zero =>
    refine .trans ?_ (latticeDim_map_le (f := .proj (φ := fun _ => V) default) fun s _ z => by simpa [kron, eq_iff_true_of_subsingleton, Subsingleton.elim _ ![]] using congrFun z default)
    exact latticeDim_mono fun s m => ⟨fun _ => s, by simpa using m, rfl⟩
  | succ n i =>
    let Q : ((Fin (n + 1) → Fin 2) → V) →ₗ[UnitBallSubring₆ K] (Fin n → Fin 2) → V := .pi fun c => ∑ k, (q 0 k).restrictScalars _ ∘ₗ .proj (Fin.cons k c)
    rw [Fin.sum_univ_succ, ← add_assoc]
    refine (i (deg ·.succ) (comm ·.succ ·.succ) (ker ·.succ) (onto ·.succ) _).trans (.trans ?_ (latticeDim_map_le (f := act (kron (m ·.succ)) ∘ₗ Q) ?_))
    · rw [map_comp]; refine latticeDim_mono (map_mono fun s m => ?_)
      choose y m e using fun c => onto 0 a _ (m c trivial)
      exact ⟨fun c => y (Fin.tail c) (c 0), fun _ _ => m .., funext fun c => by simpa [Q] using e c⟩
    refine fun s x z => funext fun r => ?_
    obtain ⟨a', l⟩ := l a
    obtain ⟨b, u⟩ := up (fun j : Fin n => deg j.succ) a'
    have c (k c s) : q 0 k (kron (m ·.succ) r c s) = kron (m ·.succ) r c (q 0 k s) :=
      LinearMap.congr_fun (Commute.list_prod_right _ _ (List.forall_mem_ofFn_iff.2 fun _ => comm ..)) s
    refine .trans ?_ (ker 0 b (fun k => ∑ c, kron (m ·.succ) r c (s (Fin.cons k c))) (fun k => sum_mem fun _ _ => u _ _ _ (l (x _ trivial)))
      (funext fun j => .trans ?_ (congrFun z (Fin.cons j r))))
    · simp [Q, c, Finset.sum_add_distrib]
    · rw [act_apply, act_apply, ← (Fin.consEquiv fun _ => Fin 2).sum_comp, Fintype.sum_prod_type]; simp [kron_succ, Fin.consEquiv]

end SteinbergRankThree.Isogeny.Leading

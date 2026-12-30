import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.Kunneth.ComplementaryParts
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.Kunneth.OperatorLifts
import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Rotations.PassiveFactor.Defs

noncomputable section

namespace SteinbergRankThree
open GaussianFoundations Maass RankTwoForms Half Lam Filter Function

variable [Datum] {σ : Scale} {𝕜 𝕜₀ : Coef}

namespace Lam.LeafHalves
variable {P P₁ P₂ : Type} [Leaf P] [Leaf P₁] [Leaf P₂] (e : LeafHalves P P₁ P₂) {f : P → Cl}

def onFirst (A : (P₁ → Cl) → P₁ → Cl) (f : P → Cl) (z : P) : Cl := A (fun y => f (e.pair y (e.snd z))) (e.fst z)

theorem eventually_isFn_first (h : IsFn 𝕜 f) (w) : ∀ᶠ 𝕜 in atTop, IsFn 𝕜 fun y => f (e.pair y w) :=
  let ⟨F, k⟩ := e.symm.exists_isFn_right h w; (eventually_ge_atTop F).mono fun _ l => k.mono l

section
variable {A : (P₁ → Cl) → P₁ → Cl} (h : ∀ 𝕜 ≥ 𝕜₀, IsLinear 𝕜 A)
include h

theorem onFirst_outer {f₁} (k : IsFn 𝕜 f₁) (f₂) : e.onFirst A (e.outer f₁ f₂) = e.outer (A f₁) f₂ := by
  ext; simp [onFirst, outer, mul_comm _ (f₂ _), apply_const_mul (P := fun _ => P₁) (a := ()) h k]

theorem isLinear_onFirst (l : 𝕜₀ ≤ 𝕜) : IsLinear 𝕜 (e.onFirst A) := by
  have add {f g : P → Cl} (u : IsFn 𝕜 f) (v : IsFn 𝕜 g) : e.onFirst A (f + g) = e.onFirst A f + e.onFirst A g := funext fun z =>
    let ⟨F, l, u, v⟩ := ((eventually_ge_atTop 𝕜₀).and ((e.eventually_isFn_first u (e.snd z)).and (e.eventually_isFn_first v (e.snd z)))).exists
    congrFun ((h F l).add u v) _
  have smul (c : Cl) {𝕜} {f : P → Cl} (k : IsFn 𝕜 f) : e.onFirst A (c • f) = c • e.onFirst A f := funext fun z =>
    let ⟨_, k⟩ := (e.eventually_isFn_first k (e.snd z)).exists; apply_const_mul (P := fun _ => P₁) (a := ()) h k c _
  refine ⟨fun {f} k => e.induction (f := f) k (fun c m f₁ f₂ a b => ?_) fun f g u v x y => add u v ▸ x.add y, add, fun _ => smul _⟩
  rw [smul c (e.isFn_outer a b), e.onFirst_outer h a]
  exact (isFn_const m).mul (e.isFn_outer ((h 𝕜 l).isFn (a.mono bot_le)) (b.mono bot_le))

end

theorem isOper_onFirst {A : σ → (P₁ → Cl) → P₁ → Cl} (h : IsOper A) : IsOper fun i => e.onFirst (A i) := by
  refine ⟨h.linear.imp fun _ h => h.mono fun _ h _ => e.isLinear_onFirst h, fun R => ?_⟩
  obtain ⟨S, t, h⟩ := h.le R
  refine ⟨R ⊔ S, t, h.mono fun i h 𝕜 f k z m => ?_⟩
  obtain ⟨F, u⟩ := (e.eventually_isFn_first k.1 (e.snd z)).exists
  rw [e.mem_region] at m
  exact h F _ ⟨u, fun y l => k.2 _ (e.pair_mem (region_mono le_sup_right l) (region_mono le_sup_left m.2))⟩ _ m.1

end Lam.LeafHalves

namespace Rotations
variable {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] (T : DisjointFramings K (Fin 4)) {A : σ → ((Fin 3 → Hs) → Cl) → (Fin 3 → Hs) → Cl}

def factors : Factors (Fin 4 → Hs) (Fin 4 → Γ) (Fin 4 → G) (Fin 3 → Hs) (Fin 3 → Γ) (Fin 3 → G) (Fin 1 → Hs) (Fin 1 → Γ) (Fin 1 → G) :=
  .power Hs Γ G finSumFinEquiv

theorem factors_pair (y w) : factors.leaf.pair y w = ![y 0, y 1, y 2, w 0] := by funext a; fin_cases a <;> rfl

def lift := factors.leaf.onFirst

theorem lift_apply (A f z) : lift A f z = A (fun y => f ![y 0, y 1, y 2, z 3]) (Fin.init z) := by
  simp only [lift, LeafHalves.onFirst, factors_pair]; rfl

theorem lift_comp (A B : ((Fin 3 → Hs) → Cl) → _) (f) : lift (fun f => A (B f)) f = lift A (lift B f) := by
  ext; simp [lift, LeafHalves.onFirst]

theorem lift_onFactor (a : Fin 3) (A) : lift (onFactor (P := fun _ => Hs) a A) = onFactor (P := fun _ => Hs) a.castSucc A := by
  ext f z
  refine (lift_apply ..).trans (congrArg (A · _) (funext fun y => congrArg f (funext fun b => ?_)))
  fin_cases a <;> fin_cases b <;> rfl

theorem isOper_lift (h : IsOper A) : IsOper fun i => lift (A i) := factors.leaf.isOper_onFirst h

def front : Label K (Fin 3 → Hs) (Fin 3 → Γ) (Fin 3 → G) := .pi (fun a => (T a.castSucc).label) (T.apart.comp_of_injective (Fin.castSucc_injective 3))

theorem isProduct : IsProduct factors T.label (front T) (.pi (fun _ : Fin 1 => (T 3).label) Subsingleton.pairwise) :=
  isProduct_power _ _ _ _ (fun _ => rfl) (Fin.forall_fin_one.2 rfl)

theorem slice_lift (h : IsOper A) (w s) : (isProduct T).slice w (T.label.app (fun i => lift (A i)) s) = (front T).app A ((isProduct T).slice w s) :=
  let ⟨_, l⟩ := h.linear; (isProduct T).slice_app (isOper_lift h) h (l.mono fun _ l _ _ k _ => factors.leaf.onFirst_outer l k _) w s

theorem tendsto_app_lift {A : ℕ → σ → _} (o : ∀ n, IsOper (A n)) {R}
    (h : ∀ n : ℕ, ∀ᶠ i in σ.𝒰, ∀ 𝕜, ∀ f ∈ Sec 𝕜 (region (Fin 3 → Hs) R) 1, ∀ z ∈ region (Fin 3 → Hs) n, ‖A n i f z‖₊ ≤ size (-n) i)
    {J : Jets K (Fin 4 → Hs)} (s : J.Fun) : Tendsto (fun n => J.app (fun i => lift (A n i)) s) atTop (nhds 0) := by
  refine Jets.tendsto_zero.2 fun S u => ?_
  obtain ⟨_, p, like, b⟩ := s.exists_pairing
  obtain ⟨t, k⟩ := s.exists_bdd (S ⊔ R + 1)
  filter_upwards [eventually_ge_atTop S, tendsto_natCast_atTop_atTop.eventually_gt_atTop (t - u)] with n l l'
  obtain ⟨𝕜₀, lin⟩ := (o n).linear
  refine (like.app (isOper_lift (o n))).bdd ?_
  filter_upwards [b _ t k, p.pull (h n), p.pull lin, p.pull (mul_size_le ℓ (by linarith : -n + t < u))] with x k h lin c z m
  obtain ⟨F, e, f⟩ := ((eventually_ge_atTop 𝕜₀).and (factors.leaf.eventually_isFn_first k.1 (factors.leaf.snd z))).exists
  rw [factors.leaf.mem_region] at m
  rw [size_add, ← mul_assoc] at c
  exact ((lin F e).le_mul (fun f k => h F f k _ (region_mono l m.1))
    ⟨f, fun y l => k.2 _ (factors.leaf.pair_mem (region_mono le_sup_right l) (region_mono le_sup_left m.2))⟩).trans c

end SteinbergRankThree.Rotations

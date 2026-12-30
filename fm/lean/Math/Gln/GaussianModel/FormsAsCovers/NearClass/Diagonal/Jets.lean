import Gln.GaussianModel.FormsAsCovers.NearClass.Diagonal.NearlyPolynomialMatrices
import Gln.GaussianModel.AllRanks.Volume.FiniteOperatorSets

noncomputable section
namespace FormsAsCovers.Near.Diagonal
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent QuaternionForms Filter Topology Grand Grand.Variety Set

theorem exists_into {A S U : Set Site} (a : A.Countable) (u : U.Countable) (l : A ⊆ S) (i : (S \ A).Infinite) : ∃ g : 𝔖, (∀ s ∈ A, g s = s) ∧ g '' U ⊆ S := by
  classical
  obtain ⟨n, inj⟩ := countable_iff_exists_injOn.1 u
  obtain ⟨e, m, j⟩ : ∃ e : ℕ → Site, (∀ k, e k ∈ S \ A) ∧ Function.Injective e := ⟨_, fun k => (i.natEmbedding _ k).2, Subtype.val_injective.comp (i.natEmbedding _).2⟩
  obtain ⟨g, h⟩ := Site.exists_extend (a.union u) (f := fun s => if s ∈ A then s else e (n s)) fun s p t q e => by
    dsimp only at e; split_ifs at e with x y y
    exacts [e, ((m _).2 (e ▸ x)).elim, ((m _).2 (e ▸ y)).elim, inj (p.resolve_left x) (q.resolve_left y) (j e)]
  refine ⟨g, fun s k => by simp [h s (.inl k), k], image_subset_iff.2 fun s k => ?_⟩
  rw [mem_preimage, h s (.inr k)]; split_ifs with x
  exacts [l x, (m _).1]

structure SiteDoubling where
  (A S : Set Site)
  g : 𝔖
  countable : S.Countable
  subset : A ⊆ S
  infinite : A.Infinite
  spare : (S \ A).Infinite
  mul_self : g * g = 1
  disjoint : Disjoint S (g '' S)
  fix : ∀ t ∉ S ∪ g '' S, g t = t

theorem exists_siteDoubling_disjoint {T : Set Site} (c : T.Countable) : ∃ σ : SiteDoubling, Disjoint T (σ.S ∪ σ.g '' σ.S) := by
  classical
  obtain ⟨a, -⟩ := Frame.exists_fresh (α := Empty → Frame) nofun
  obtain ⟨h, d⟩ := Site.exists_disjoint (countable_range a) c
  rw [← range_comp] at d; change Disjoint T (range (h • a)) at d
  generalize h • a = a at d
  obtain ⟨h, e⟩ := Site.exists_disjoint (countable_range a) (c.union (countable_range a))
  rw [disjoint_union_left] at e
  have f : Function.Involutive fun s => if s ∈ range a then h s else if s ∈ h '' range a then h⁻¹ s else s := fun s => by
    generalize range a = S at e
    by_cases m : s ∈ S
    · simp [m, disjoint_right.1 e.2 (mem_image_of_mem h m)]
    by_cases n : s ∈ h '' S
    · obtain ⟨s, n, rfl⟩ := n; simp [m, n]
    · simp only [m, n, ite_false]
  have im : f.toPerm '' range a = h '' range a := image_congr fun s m => by simp only [f.coe_toPerm, m, ite_true]
  exact ⟨⟨range a.fst, range a, f.toPerm, countable_range _, range_subset_iff.2 fun _ => ⟨_, rfl⟩, infinite_range_of_injective a.fst.injective,
    (infinite_range_of_injective a.snd.injective).mono (range_subset_iff.2 fun n => ⟨⟨_, rfl⟩, fun ⟨m, e⟩ => Frame.apart_frame.1 Frame.fst_apart_snd m n e⟩),
    Equiv.ext f, im.symm.subst (motive := Disjoint _) e.2, fun t n => by rw [im, mem_union, not_or] at n; simp only [f.coe_toPerm, n, ite_false]⟩, d.union_right (im ▸ e.1)⟩

structure Jets (Ω : Lin) (I : Type) where
  V : ℝ → Ω.Sub Unit
  K : ℕ → ℕ → Ω.Sub Unit
  D : ℕ → Ω.Sub Unit
  (R N : I → Ω.Sub (Unit ⊕ Unit))

namespace Jets
variable {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] {I : Type} (J : Jets Ω I) (σ : SiteDoubling) (ε c : I → ℝ)

abbrev μ (i : ℕ) : ℝ := 1 - rk (J.K i 0)

structure In (P Q : Class Ω) : Prop where
  V (v) : P (J.V v)
  K (i j) : Q (J.K i j)
  D (i) : P (J.D i)
  R (r) : Q (J.R r)
  N (r) : P (J.N r)

structure Valid : Prop where
  on_V (v) : On σ.A (J.V v)
  on_K (i) : On σ.A (J.K i 0)
  on_D (i) : On (σ.A ∪ σ.g '' σ.A) (J.D i)
  mono : Monotone J.V
  rk_V (v) : rk (J.V v) = max (min v 1) 0
  pos (i) : 0 < J.μ i
  thin : Tendsto J.μ atTop (𝓝 0)
  fills (i) {t} {n : ℕ} : rk (J.V t) ≤ n * J.μ i → J.V t ⊓ (Finset.range n).inf (J.K i) = ⊥
  symm (i) : perm σ.g (J.D i) = J.D i
  null (i) {δ} : 0 < δ → ∀ᶠ k in atTop, exc (J.D i) (J.K k 0 ⊔ perm σ.g (J.K i 0)) ≤ δ * J.μ k
  count {v w η} : 0 < v → v ≤ 1 → 0 < w → w ≤ 1 → 0 < η → ∀ᶠ i in atTop, exc (perm σ.g (J.V v) ⊓ J.V w) (J.D i) ≤ (v + w + η) * J.μ i
  values (r) : ∀ᶠ k in atTop, exc (J.N r) ((J.K k 0).pow _ ⊔ J.R r) ≤ ε r * J.μ k
  big (r) {v} : v ≤ 1 → v - c r - ε r ≤ rk (J.N r ⊓ (J.V v).pow _)
  layer (r) {v} : v ≤ 1 → exc (J.N r ⊓ (J.V v).pow _) ((J.V (v - c r)).comap .snd) ≤ ε r

abbrev map {A : SubField Ω} (f : PartialFieldEmb A Ω') : Jets Ω' I := ⟨fun v => f (J.V v), fun i j => f (J.K i j), fun i => f (J.D i), fun r => f (J.R r), fun r => f (J.N r)⟩

variable {J σ ε c}

theorem Valid.map {A : SubField Ω} (h : J.Valid σ ε c) (m : J.In A.toClass A.toClass) (f : PartialFieldEmb A Ω') : (J.map f).Valid σ ε c := by
  obtain ⟨V, K, D, R, N⟩ := m
  have V' (v) := A.perm_mem σ.g (V v); have K' (i) := A.perm_mem σ.g (K i 0)
  have μ : (J.map f).μ = J.μ := funext fun i => congrArg (1 - ·) (f.rk_eq (K i 0))
  refine ⟨fun _ => f.on (V _) (h.on_V _), fun _ => f.on (K ..) (h.on_K _), fun _ => f.on (D _) (h.on_D _), fun _ _ l => f.mono (V _) (V _) (h.mono l),
    fun _ => (f.rk_eq (V _)).trans (h.rk_V _), μ ▸ h.pos, μ ▸ h.thin, fun i t n l => ?_, fun i => by rw [← f.map_perm _ (D i), h.symm],
    fun i δ p => (h.null i p).mono fun k l => ?_, fun a b c d p => (h.count a b c d p).mono fun i l => ?_, fun r => (h.values r).mono fun k l => ?_,
    fun r v l => ?_, fun r v l => ?_⟩
  · have inf (s : Finset ℕ) : f (s.inf (J.K i)) = s.inf fun j => f (J.K i j) := by
      induction s using Finset.induction with
      | empty => simp
      | insert j s _ ih => rw [Finset.inf_insert, Finset.inf_insert, ← ih, f.map_inf (K ..) (Class.finsetInf _ fun _ _ => K ..)]
    rw [μ, f.rk_eq (V _)] at l
    rw [← inf, ← f.map_inf (V _) (Class.finsetInf _ fun _ _ => K ..), h.fills i l]; simp
  · rwa [μ, ← f.map_perm _ (K ..), ← f.map_sup (K ..) (K' i), f.exc_apply_apply (D _) (Class.sup _ (K ..) (K' i))]
  · rwa [μ, ← f.map_perm _ (V _), ← f.map_inf (V' _) (V _), f.exc_apply_apply (Class.inf _ (V' _) (V _)) (D _)]
  · rwa [μ, ← f.map_pow (K ..), ← f.map_sup (Class.pow _ (K ..)) (R r), f.exc_apply_apply (N _) (Class.sup _ (Class.pow _ (K ..)) (R r))]
  · rw [← f.map_pow (V _), ← f.map_inf (N r) (Class.pow _ (V _)), f.rk_eq (Class.inf _ (N r) (Class.pow _ (V _)))]; exact h.big r l
  · rw [← f.map_pow (V _), ← f.map_inf (N r) (Class.pow _ (V _)), ← f.map_comap _ (V _), f.exc_apply_apply (Class.inf _ (N r) (Class.pow _ (V _))) (Class.comap _ (V _))]
    exact h.layer r l

end Jets
end FormsAsCovers.Near.Diagonal

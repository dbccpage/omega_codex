import Gln.Reciprocity.RegularWeight.EtaleCohomology.Modifications.DirectSystems
import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycles.SupportFactorisation
import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycles.TraitValuationRing
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace StalkwiseColimitAmplitudeInduction
open AbelianDirectSystem DirectSystemTruncation DirectSystemPullback
variable {Λ : Type} [CommRing Λ] {X : SmallScheme₂}
theorem isCartesian_cartesianArrow_comp_of_pullback {T : SmallScheme₂} {f : T ⟶ X} {K L : D Λ X} (φ : DerivedArrowOver (𝟙 X) 0 K L) (hφ : (auxTermNine Λ φ f).IsCartesianOfDegree) (fg : T ⟶ X)
    (h : f ≫ 𝟙 X = fg) : ((DerivedArrowOver.cartesianArrow f K).comp φ fg 0 h).IsCartesianOfDegree := by
  have e : fg = f := h.symm.trans (Category.comp_id f)
  subst e
  rw [← apb_comp_cart₂]
  exact DerivedArrowOver.IsCartesianOfDegree.comp hφ (DerivedArrowOver.cart_isCartesianOfDegree _ _) (by simp) (add_zero 0)
theorem id_bij {Y : SmallScheme₂} (K : D Λ Y) (n : ℤ) : Function.Bijective (cL (DerivedArrowOver.id K) n n (zero_add n)) :=
  cL_bijective_of_isCartesian _ (DerivedArrowOver.id_isCartesianOfDegree K) n n (zero_add n)
section
variable [IsQuasiCompactSeparated X] (S : DerivedDirectSystem Λ X) (c : ℤ) (hge : ∀ m, (S.W m).IsGE c) (hle : ∀ m, (S.W m).IsLE c)
  (hge₀ : S.W₀.IsGE c) (hle₀ : S.W₀.IsLE c) (hpt : ∀ x : GPt X, ∀ k, (pull S x.x).IsColimitInDegree k)
include hge hle hge₀ hle₀ hpt
theorem base (k : ℤ) : S.IsColimitInDegree k := by
  let gm : ∀ m, SingleDegreeSheaf (S.W m) c := fun m => Classical.choice (nonempty_singleDegree_of_isGE_isLE _ c (hge m) (hle m))
  let g₀ : SingleDegreeSheaf S.W₀ c := Classical.choice (nonempty_singleDegree_of_isGE_isLE _ c hge₀ hle₀)
  let s : ∀ m m', m ≤ m' → ((gm m).F ⟶ (gm m').F) := fun m m' h => sm (gm m') (gm m) (S.ρ m m' h)
  let t : ∀ m, (gm m).F ⟶ g₀.F := fun m => sm g₀ (gm m) (S.β m)
  have hβs : ∀ m m' h, s m m' h ≫ t m' = t m := by
    intro m m' h; simp only [s, t]; rw [sheafMap_comp, S.hβ]
  have hρs : ∀ m m' m'' h h', s m m' h ≫ s m' m'' h' = s m m'' (Nat.le_trans h h') := by
    intro m m' m'' h h'; simp only [s]; rw [sheafMap_comp, S.hρ]
  let S' : DerivedDirectSystem Λ X := dF (fun m => (gm m).F) g₀.F s t hβs hρs
  let E : DerivedSystemHom S S' c :=
    { φ := fun m => (gm m).e
      φ₀ := g₀.e
      hr := fun m m' h => (sheafMap_spec (gm m') (gm m) (S.ρ m m' h)).symm
      hb := fun m => (sheafMap_spec g₀ (gm m) (S.β m)).symm }
  have hE : ∀ j, S'.IsColimitInDegree j ↔ S.IsColimitInDegree (c + j) := fun j =>
    E.ci_iff (fun m => (gm m).ce) g₀.ce j (c + j) rfl
  have hEx : ∀ (x : GPt X) j, (pull S' x.x).IsColimitInDegree j ↔ (pull S x.x).IsColimitInDegree (c + j) := fun x j =>
    (pullbackSystemMap E x.x).ci_iff (fun m => pullbackHomOfDegree_isCartesian (gm m).ce _) (pullbackHomOfDegree_isCartesian g₀.ce _) j (c + j) rfl
  let Fu : ℕ ⥤ Sh Λ X := Functor.ofSequence (fun m => s m (m + 1) (Nat.le_succ m))
  have hFu : ∀ m m' (h : m < m'), s m m' h.le = Fu.map (homOfLE h.le) := by
    intro m m' h
    induction m', h using Nat.le_induction with
    | base => exact (Functor.ofSequence_map_homOfLE_succ (fun m => s m (m + 1) (Nat.le_succ m)) m).symm
    | succ m' hm ih =>
      have e₂ : s m' (m' + 1) (Nat.le_succ m') = Fu.map (homOfLE (Nat.le_succ m')) :=
        (Functor.ofSequence_map_homOfLE_succ (fun m => s m (m + 1) (Nat.le_succ m)) m').symm
      have e₃ : s m m' (Nat.le_of_lt hm) ≫ s m' (m' + 1) (Nat.le_succ m') =
          Fu.map (homOfLE (Nat.le_of_lt hm)) ≫ Fu.map (homOfLE (Nat.le_succ m')) := by rw [ih, e₂]; rfl
      exact (hρs m m' (m' + 1) _ _).symm.trans (e₃.trans (Fu.map_comp _ _).symm)
  have hβc : ∀ m m' h, s m m' h ≫ colimit.ι Fu m' = colimit.ι Fu m := by
    intro m m' h
    have e₁ : s m' (m' + 1) (Nat.le_succ m') ≫ colimit.ι Fu (m' + 1) = colimit.ι Fu m' := by
      rw [hFu m' (m' + 1) (Nat.lt_succ_self m')]; exact colimit.w Fu _
    have e₂ : s m (m' + 1) (Nat.le_succ_of_le h) ≫ colimit.ι Fu (m' + 1) = colimit.ι Fu m := by
      rw [hFu m (m' + 1) (Nat.lt_succ_of_le h)]; exact colimit.w Fu _
    exact (congrArg (s m m' h ≫ ·) e₁).symm.trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ colimit.ι Fu (m' + 1)) (hρs m m' (m' + 1) h (Nat.le_succ m'))).trans e₂))
  let coc : Cocone Fu := Cocone.mk g₀.F
    { app := fun m => t m
      naturality := fun m m' f => by
        rcases Nat.lt_or_eq_of_le (leOfHom f) with h | h
        · have : f = homOfLE h.le := Subsingleton.elim _ _
          subst this
          rw [← hFu m m' h]
          simp only [Functor.const_obj_obj, Functor.const_obj_map]
          exact (hβs m m' h.le).trans (Category.comp_id _).symm
        · subst h
          have : f = 𝟙 m := Subsingleton.elim _ _
          subst this
          simp only [Functor.const_obj_obj, Functor.const_obj_map]
          rw [Fu.map_id]
          exact (Category.id_comp _).trans (Category.comp_id _).symm }
  let desc : colimit Fu ⟶ g₀.F := colimit.desc Fu coc
  let C : DerivedDirectSystem Λ X := dF Fu.obj (colimit Fu) s (colimit.ι Fu) hβc hρs
  have hC : ∀ j, C.IsColimitInDegree j := ci_dF Fu (colimit.cocone Fu) (colimit.isColimit Fu) s hβc hρs hFu
  let M : DerivedSystemHom S' C 0 :=
    { φ := fun m => DerivedArrowOver.id _
      φ₀ := DerivedArrowOver.ofD₀ ((singleTerm₂ Λ X).map desc)
      hr := fun m m' h => (DerivedArrowOver.comp_id (S'.ρ m m' h)).trans (DerivedArrowOver.id_comp (C.ρ m m' h)).symm
      hb := fun m => by
        refine (DerivedArrowOver.comp_id (S'.β m)).trans ?_
        change DerivedArrowOver.ofD₀ ((singleTerm₂ Λ X).map (t m)) =
          (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ X).map desc)).comp (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ X).map (colimit.ι Fu m))) (𝟙 X) 0
        rw [DerivedArrowOver.ofD₀_comp, ← Functor.map_comp, colimit.ι_desc]
        rfl }
  have hφ₀ : (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ X).map desc)).IsCartesianOfDegree := by
    apply DerivedArrowOver.isCartesianOfDegree_of_small
    intro x _
    apply isCartesian_cartesianArrow_comp_of_pullback
    rw [DerivedArrowOver.isCartesianOfDegree_iff_acyc]
    intro n k hk
    have hk' : n = k := by omega
    subst hk'
    have hS' : (pull S' x.x).IsColimitInDegree n := (hEx x n).2 (hpt x (c + n))
    have hPC : (pull C x.x).IsColimitInDegree n := by
      refine (ci_pt x.x Fu.obj (colimit Fu) s (colimit.ι Fu) hβc hρs n).2 ?_
      have : PreservesColimitsOfSize.{0, 0} (pb Λ x.x) := (etalePullbackPushAdj Λ x.x).leftAdjoint_preservesColimits
      exact ci_dF (Fu ⋙ pb Λ x.x) ((pb Λ x.x).mapCocone (colimit.cocone Fu))
        (isColimitOfPreserves (pb Λ x.x) (colimit.isColimit Fu)) (fun m m' h => (pb Λ x.x).map (s m m' h))
        (hβp x.x Fu.obj (colimit Fu) s (colimit.ι Fu) hβc) (hρp x.x Fu.obj s hρs)
        (fun m m' h => by rw [hFu m m' h]; rfl) n
    have := ci_tgt ((pullbackSystemMap M x.x).mo n n (zero_add n))
      (fun m => cL_bijective_of_isCartesian _ (pullbackHomOfDegree_isCartesian (DerivedArrowOver.id_isCartesianOfDegree _) _) n n (zero_add n)) hPC hS'
    simp only [DerivedArrowOver.act_id_map]
    exact this
  have hS'all : ∀ j, S'.IsColimitInDegree j := fun j =>
    AbelianDirectSystem.ci_fwd (M.mo j j (zero_add j)) (fun m => id_bij _ j) (cL_bijective_of_isCartesian _ hφ₀ j j (zero_add j)) (hC j)
  have := (hE (k - c)).1 (hS'all (k - c))
  rwa [show c + (k - c) = k by omega] at this
end
end StalkwiseColimitAmplitudeInduction
end NearbyCycles
namespace NearbyCycles
namespace StalkwiseColimitAmplitudeInduction
open AbelianDirectSystem DirectSystemTruncation StalkwiseColimitAmplitudeInduction
variable {Λ : Type} [CommRing Λ] {X : SmallScheme₂} [IsQuasiCompactSeparated X]
theorem bdd (N : ℕ) : ∀ (S : DerivedDirectSystem Λ X) (c : ℤ), (∀ m, (S.W m).IsGE c) → (∀ m, (S.W m).IsLE (c + N)) →
    S.W₀.IsGE c → S.W₀.IsLE (c + N) → (∀ x : GPt X, ∀ k, (pull S x.x).IsColimitInDegree k) → ∀ k, S.IsColimitInDegree k := by
  induction N with
  | zero =>
    intro S c h1 h2 h3 h4 hp
    simp only [Nat.cast_zero, add_zero] at h2 h4
    exact base S c h1 h2 h3 h4 hp
  | succ N ih =>
    intro S c h1 h2 h3 h4 hp k
    have e : c + ((N + 1 : ℕ) : ℤ) = c + 1 + (N : ℤ) := by push_cast; ring
    have hlo : ∀ k, (lo S c).IsColimitInDegree k :=
      base (lo S c) c (fun m => (tr (S.W m) c).ge₁ c (h1 m)) (fun m => (tr (S.W m) c).le)
        ((tr S.W₀ c).ge₁ c h3) (tr S.W₀ c).le (lo_all S c hp)
    have hhi : ∀ k, (hi S c).IsColimitInDegree k :=
      ih (hi S c) (c + 1) (fun m => (tr (S.W m) c).ge) (fun m => e ▸ (tr (S.W m) c).le₃ _ (h2 m))
        (tr S.W₀ c).ge (e ▸ (tr S.W₀ c).le₃ _ h4) (hi_all S c hp)
    exact DirectSystemTruncation.ci_five S c k (hhi _) (hlo _) (hhi _) (hlo _)
theorem core (S : DerivedDirectSystem Λ X) (a : ℤ) (hge : ∀ m, (S.W m).IsGE a) (hge₀ : S.W₀.IsGE a)
    (hp : ∀ x : GPt X, ∀ k, (pull S x.x).IsColimitInDegree k) (n : ℤ) : S.IsColimitInDegree n := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, max n a = a + N := ⟨(max n a - a).toNat, by omega⟩
  have hlo : ∀ k, (lo S (max n a)).IsColimitInDegree k :=
    bdd N (lo S (max n a)) a (fun m => (tr (S.W m) _).ge₁ a (hge m))
      (fun m => hN ▸ (tr (S.W m) (max n a)).le) ((tr S.W₀ _).ge₁ a hge₀) (hN ▸ (tr S.W₀ (max n a)).le)
      (lo_all S _ hp)
  exact AbelianDirectSystem.ci_fwd ((ma S (max n a)).mo n n (zero_add n))
    (fun m => a_bij (tr (S.W m) _).T n (ge_mono (by omega) (tr (S.W m) (max n a)).ge))
    (a_bij (tr S.W₀ _).T n (ge_mono (by omega) (tr S.W₀ (max n a)).ge)) (hlo n)
end StalkwiseColimitAmplitudeInduction
open AbelianDirectSystem StalkwiseColimitAmplitudeInduction
theorem stkGl (Λ : Type) [CommRing Λ] : StalkwiseColimitIsGlobal Λ := by
  intro X _ W W₀ ρ β a hW hW₀ hβ hρ hx
  let S : DerivedDirectSystem Λ X := ⟨W, W₀, ρ, β, hβ, hρ⟩
  exact (isCohomologyColimitAt_iff S (𝟙 X)).2 fun n => ci_id S n (core S a hW hW₀ (fun x => (isCohomologyColimitAt_iff S x.x).1 (hx x)) n)
end NearbyCycles
end
end
section
open EtaleCohomologyTheory
namespace NearbyCycles
theorem arrowToNearbyCyclesLocalVanishing_of_chartFamily (Λ : Type) [Field Λ] (l : ℕ) [Coef Λ l 1] (hK : NaiveChartFamilyLocalProperty Λ l) (hH : HomConstructibleDirectSystem Λ) (hν : TraitHasRealValuation l) : ArrowToNearbyCyclesLocalVanishing l Λ :=
  arrowToNearbyCyclesLocalVanishing_of_stalkColimit Λ l (chartPushforwardStalkColimit_of_localProperty Λ l hK) (lvLift Λ l) (homConstructibleStalkwiseColimit_of_isGlobal Λ (stkGl Λ)) hν
end NearbyCycles
end

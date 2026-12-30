import Gln.GaussianModel.Foundations.Nullstellensatz.Shadow.Defs
import Gln.GaussianModel.Foundations.Nullstellensatz.Ultraproducts

namespace GaussianFoundations.Nullstellensatz.SitedUltraproduct
open _root_.GaussianFoundations.Flag Galois Shadow Filter Topology Set

variable {I ι : Type} [Finite ι] {𝒰 : Ultrafilter I} {K : I → Lin} [∀ i, Sited (K i)] [∀ i, Complete (K i)] {Ω : Lin} [Sited Ω]
  (Λ : SitedUltraproduct 𝒰 K Ω) [Λ.Termwise] {T U : Set Site} {a b a' b' : ℝ}

theorem exists_lim_on_sites {X : Ω.Sub ι} (o : On T X) : ∃ Y, Families.supported K Y ∧ (∀ i, On T (Y i)) ∧ Λ.lim Y = X := by
  obtain ⟨X, p, rfl⟩ := Λ.surjective X
  obtain ⟨S, l, c, o⟩ := On.exists_countable o
  obtain ⟨U, u, x⟩ := id p
  obtain ⟨g, f, d⟩ := Site.exists_move_off c u (u.mono sdiff_le) (disjoint_sdiff_right (s := S) (t := U))
  have q := supported_of_on c fun i => nearestOn_on S (X i)
  refine ⟨_, q, fun i => On.mono (nearestOn_on ..) l, .symm ((Λ.lim_eq_iff p q).2 (squeeze_zero (fun _ => dist_nonneg)
    (fun i => dist_nearestOn (x i) (On.image (x i) g) fun s m => ?_) ((Λ.lim_eq_iff p (Families.perm_mem _ g p)).1 ?_)))⟩
  · exact by_contra fun n => disjoint_left.1 d ⟨m.2, n⟩ m.1
  · rw [Λ.lim_perm g p, On.fixed o f]

variable [Complete Ω]

theorem near_shadow {C : ∀ i, Flag ((K i).Sub ι)} {D : Flag (Ω.Sub ι)} (c : U.Countable) (o : ∀ i t, On U (C i t))
    (h : ∀ i, (C i).LawSupportedIn (Icc a b)) (k : D.LawSupportedIn (Icc a' b'))
    (l : ∀ Z, Families.supported K Z → Tendsto (fun i => (C i).meanOn (Z i)) 𝒰 (𝓝 (D.meanOn (Λ.lim Z)))) (T : Set Site) :
    Near (shadow T D) fun t => Λ.lim fun i => shadow T (C i) t := by
  have p t := supported_of_on (c.mono inter_subset_right) fun i => shadow_on_inter (h i) (o i) T t
  have q t := Λ.on_lim (p t) (.of_forall fun i => shadow_on (h i) T t)
  have m t {Z} (z : On T Z) :
      D.meanOn Z - t * rk Z ≤ D.meanOn (Λ.lim fun i => shadow T (C i) t) - t * rk (Λ.lim fun i => shadow T (C i) t) := by
    obtain ⟨Z, s, y, rfl⟩ := Λ.exists_lim_on_sites z
    exact le_of_tendsto_of_tendsto' ((l _ s).sub ((Λ.tendsto_rk s).const_mul t)) ((l _ (p t)).sub ((Λ.tendsto_rk (p t)).const_mul t))
      fun i => (isShadow_shadow (h i) T).max t (y i)
  have e := isShadow_shadow k T
  exact fun s t n => ⟨(supermodular_meanOn k).le_of_max (fun _ _ _ => le_rfl) n (e.max t ((On T).inf (e.mem t) (q s))) (m s ((On T).sup (e.mem t) (q s))),
    (supermodular_meanOn k).le_of_max (fun _ _ _ => le_rfl) n (m t ((On T).inf (q t) (e.mem s))) (e.max s ((On T).sup (q t) (e.mem s)))⟩

theorem near_shadow_ind {X : ∀ i, (K i).Sub ι} (p : Families.supported K X) (T : Set Site) :
    Near (shadow T (ind (Λ.lim X))) fun t => Λ.lim fun i => shadow T (ind (X i)) t :=
  let ⟨U, c, o⟩ := id p
  Λ.near_shadow c (fun i => (isLat_class (On U)).ind (o i)) (fun _ => lawSupportedIn_ind _) (lawSupportedIn_ind _)
    (fun Z q => by simpa [p, q] using Λ.tendsto_rk ((Families.supported K).inf p q)) T

end GaussianFoundations.Nullstellensatz.SitedUltraproduct

import Gln.GaussianModel.RankTwo.Leaf.JetValueComparison.SectionOrders
import Gln.GaussianModel.RankTwo.Leaf.Heights.DirectImageRank
import Gln.GaussianModel.RankTwo.Leaf.Tube.Product

noncomputable section
namespace RankTwoForms.Leaf.JetValueComparison
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub Filter Topology Finset

variable {τ : Scale} {F : Lin} [Tensor F] {α ι κ : Type} [Finite ι] [Finite κ] {𝒜 : Line τ F} {𝓛 : Leaf 𝒜} {a b b' c : ℝ} {m v : ℕ} {S : Set Site}

def up : F.Sub ι ≃o F.Sub (ι × Unit) where
  toFun X := X.reindex (Equiv.prodPUnit ι).symm
  invFun X := X.reindex (.prodPUnit ι)
  left_inv _ := by ext; simp
  right_inv _ := by ext; simp
  map_rel_iff' := ⟨fun h x m => by simpa using @h (x ·.1) (by simpa), fun h x => by simpa using @h _⟩

omit [Tensor F] in
@[simp] theorem mem_up {X : F.Sub ι} {x} : x ∈ up X ↔ (fun i => x (i, ())) ∈ X := mem_reindex

omit [Tensor F] in
theorem up_sup (X Y : F.Sub ι) : up (X ⊔ Y) = up X ⊔ up Y := map_sup ..

@[simp] theorem excess_up (X Y : F.Sub ι) : exc (up X) (up Y) = exc X Y := by rw [exc, ← up_sup]; exact congr($(rk_reindex ..) - $(rk_reindex ..))

theorem isometry_up : Isometry (up : F.Sub ι → _) := .of_dist_eq (by simp [dist_eq_excess_add_excess])

omit [Tensor F] in
theorem left_eq_up (X : F.Sub ι) : X.left Unit = up X := by ext; simp [Unique.forall_iff]

omit [Tensor F] in
theorem right_eq_up (X : F.Sub Unit) : X.right ι = up (X.pow ι) := by ext; simp

theorem jetRank_up (Γ : F.Sub (Fin m)) : 𝒜.jetRank (up Γ) a = exc ⊤ (Γ ⊔ 𝒜.zeros m 0 a) := by
  rw [Line.jetRank, left_eq_up, ← up_sup, ← excess_up ⊤ (Γ ⊔ _), OrderIso.map_top]

theorem exists_on_of_continuous {Y : Angle → F.Sub ι} (c : Continuous Y) : ∃ S : Set Site, S.Countable ∧ ∀ θ, On S (Y θ) := by
  obtain ⟨u, d⟩ := TopologicalSpace.exists_dense_seq Angle
  choose S s k using fun n => Site.exists_large (eventually_on (Y (u n)))
  exact ⟨_, Set.countable_iUnion s, fun θ => d.induction_on θ
    (IsSeqClosed.isClosed fun _ _ h t => On.of_tendsto ((c.tendsto _).comp t) (.of_forall h)) fun n => On.mono (k n) (Set.subset_iUnion S n)⟩

variable (𝓛) in
structure Sys where
  fn : Pt → F.Sub Unit
  jet (m : ℕ) : Angle → F.Sub (Fin m)
  size : ℝ
  jets : 𝓛.Jets size fn fun m θ => up (jet m θ)

namespace Sys
variable (X Y : Sys 𝓛)

@[simps] def of {A} {J : Jet F Unit} (h : 𝓛.Jets b A J) : Sys 𝓛 := ⟨A, fun m θ => up.symm (J m θ), b, by simpa⟩

@[simps] def inf : Sys 𝓛 := ⟨fun z => X.fn z ⊓ Y.fn z, fun m θ => X.jet m θ ⊓ Y.jet m θ, X.size + Y.size, by simpa using 𝓛.jets_inf X.jets Y.jets⟩

@[simps] def sup : Sys 𝓛 := ⟨fun z => X.fn z ⊔ Y.fn z, fun m θ => X.jet m θ ⊔ Y.jet m θ, X.size + Y.size, by simpa using Tube.jets_sup X.jets Y.jets⟩

@[simps] def rot (φ : Angle) : Sys 𝓛 := ⟨fun z => X.fn (z + (φ, 0)), fun m θ => X.jet m (θ + φ), X.size, 𝓛.jets_rotate φ X.jets⟩

@[simps] def all (I : Finset α) (X : α → Sys 𝓛) : Sys 𝓛 where
  fn z := I.inf fun j => (X j).fn z
  jet m θ := I.inf fun j => (X j).jet m θ
  size := ∑ j ∈ I, (X j).size
  jets := by
    induction I using Finset.cons_induction with
    | empty => simpa [right_eq_up] using 𝓛.jets_const (Class.top _ (ι := Unit))
    | cons i I _ h => simpa using 𝓛.jets_inf (X i).jets h

@[fun_prop] theorem isFn : 𝓛.Fn X.fn := (𝓛.jets_size X.jets).fn

theorem size_nonneg : 0 ≤ X.size := 𝓛.nonneg (𝓛.jets_size X.jets)

theorem off : Off 𝒜 X.fn := 𝓛.jets_off X.jets

@[fun_prop] theorem continuous (m) : Continuous (X.jet m) := isometry_up.comp_continuous_iff.1 (𝓛.jets_continuous X.jets m)

theorem mulBy_le (l : m ≤ v) (x ε θ) : (𝒜.mulBy v m x ε).image (X.jet v θ) ≤ X.jet m θ :=
  Lin.Map.image_le_iff.2 fun f h => by simpa using 𝓛.jets_stable X.jets l x ε θ (f ·.1) (by simpa)

theorem isIdeal (m θ) : IsIdeal 𝒜 (X.jet m θ) := fun _ _ => X.mulBy_le le_rfl ..

theorem exists_on : ∃ S : Set Site, S.Countable ∧ 𝒜.sites ⊆ S ∧ (∀ z, On S (X.fn z)) ∧ ∀ m θ, On S (X.jet m θ) := by
  obtain ⟨S, s, h⟩ := X.isFn.exists_on
  choose T t k using fun m => exists_on_of_continuous (X.continuous m)
  exact ⟨𝒜.sites ∪ (S ∪ ⋃ m, T m), by simp [𝒜.countable, s, t], by simp, fun z => On.inr (On.inl (h z)), fun m θ =>
    On.inr (On.inr (On.mono (k m θ) (Set.subset_iUnion T m)))⟩

theorem abs_mean_le (p : 0 ≤ a) (l : a ≤ m) : |(mean fun θ => exc ⊤ (X.jet m θ ⊔ 𝒜.zeros m 0 a)) - a * corank X.fn| ≤ X.size := by
  have := 𝓛.jets_rank X.jets m a ⟨p, l⟩
  simp only [jetRank_up] at this
  rw [← mean_eq] at this
  simpa [corank] using mean.abs_le.trans this

theorem mean_excess_jet_le (p : 0 ≤ a) (l : a ≤ m) (h : ∀ᶠ z in generic, exc (X.fn z) (Y.fn z) ≤ c) :
    (mean fun θ => exc (X.jet m θ) (Y.jet m θ ⊔ 𝒜.zeros m 0 a)) ≤ a * c + (X.size + 2 * Y.size) := by
  have h := mul_le_mul_of_nonneg_left (le_of_tendsto (X.isFn.tendsto_excess₂ Y.isFn) h) p
  have h₁ := (abs_le.1 ((X.sup Y).abs_mean_le p l)).1
  have h₂ := (abs_le.1 (Y.abs_mean_le p l)).2
  simp only [exc, sup, sup_assoc, top_sup_eq, Weight.map_sub, corank] at h₁ h₂ ⊢; linarith

end Sys

def Movable (𝓛 : Leaf 𝒜) (b : ℝ) (A : Pt → F.Sub ι) : Prop :=
  ∃ S : Set Site, S.Countable ∧ ∀ g : Equiv.Perm Site, Disjoint 𝒜.sites (g '' S) → ∃ J, 𝓛.Jets b (fun z => perm g (A z)) J

theorem movable_of_jets {A} {J : Jet F ι} (h : 𝓛.Jets b A J) : Movable 𝓛 b A := by
  obtain ⟨S, s, o⟩ := (𝓛.jets_size h).fn.exists_on
  refine ⟨S ∩ 𝒜.sitesᶜ, s.mono (by simp), fun g d => ?_⟩
  obtain ⟨u, p, q⟩ := Site.exists_glue₂ 𝒜.countable (s.mono (Set.inter_subset_left (t := 𝒜.sitesᶜ))) 1 g (by sites) (by simpa using d)
  exact ⟨_, by simpa only [fun z => On.congr (On.inter (o z) (𝓛.jets_off h z)) q] using 𝓛.jets_perm p h⟩

variable (𝓛) in
def movableSizeData : Stock 𝓛.toFunctions where
  Size := Movable 𝓛
  const X := (Site.exists_large (eventually_on X)).imp fun _ h => ⟨h.1, fun g d => ⟨_, 𝓛.jets_const (On.compl (On.image h.2 g) d)⟩⟩
  inf := fun ⟨S, s, h⟩ ⟨T, t, k⟩ => ⟨_, s.union t, fun g d => ⟨_, by simpa using 𝓛.jets_inf (h g (by sites)).choose_spec (k g (by sites)).choose_spec⟩⟩
  map f := fun ⟨S, s, h⟩ => ⟨S, s, fun g d => ⟨_, by simpa using 𝓛.jets_map f (h g d).choose_spec⟩⟩
  comap f := fun ⟨S, s, h⟩ => ⟨S, s, fun g d => ⟨_, by simpa using 𝓛.jets_comap f (h g d).choose_spec⟩⟩
  size := fun ⟨S, s, h⟩ => have ⟨g, d⟩ := Site.exists_disjoint s 𝒜.countable; by simpa using 𝓛.perm g⁻¹ (𝓛.jets_size (h g d).choose_spec)
  mono := fun ⟨S, s, h⟩ l => ⟨S, s, fun g d => (h g d).imp fun _ h => 𝓛.jets_mono h l⟩
  perm u := fun ⟨S, s, h⟩ => ⟨_, s.image u, fun g d => by simpa [perm_mul] using h (g * u) (by simpa [Set.image_image] using d)⟩
  rotate φ := fun ⟨S, s, h⟩ => ⟨S, s, fun g d => ⟨_, 𝓛.jets_rotate φ (h g d).choose_spec⟩⟩
  tiny n := (𝓛.jets_tiny n).imp fun _ h => ⟨fun k => movable_of_jets (h.1 k).choose_spec, h.2⟩

variable (𝓛) in
theorem exists_label [LabelClaim] [Complete F] [IsRich F] {d δ} (p : 0 < d) (q : 0 < δ) (c : S.Countable) :
    ∃ T : Sys 𝓛, T.size = δ ∧ IsLabel 𝓛.toFunctions d δ T.fn ∧ (∀ z, On Sᶜ (T.fn z)) ∧ ∀ m θ, On (𝒜.sites ∪ Sᶜ) (T.jet m θ) := by
  obtain ⟨T, ⟨R, r, h⟩, l⟩ := LabelClaim.out (movableSizeData 𝓛) p q
  obtain ⟨g, e⟩ := Site.exists_disjoint r 𝒜.countable
  obtain ⟨X, rfl, l⟩ : ∃ X : Sys 𝓛, X.size = δ ∧ IsLabel 𝓛.toFunctions d δ X.fn := ⟨.of (h g e).choose_spec, rfl, l.perm g⟩
  obtain ⟨U, u, -, f, j⟩ := X.exists_on
  obtain ⟨k, e⟩ := Site.exists_disjoint u (𝒜.countable.union c)
  obtain ⟨w, p, q⟩ := Site.exists_glue₂ 𝒜.countable (u.mono (Set.inter_subset_left (t := 𝒜.sitesᶜ))) 1 k (by sites) (by simp only [Equiv.Perm.coe_one, Set.image_id]; sites)
  have o : w '' (U ∩ 𝒜.sitesᶜ) ⊆ Sᶜ := by rw [Set.image_congr q]; sites
  exact ⟨⟨fun z => perm w (X.fn z), fun m θ => perm w (X.jet m θ), X.size, by simpa [up] using 𝓛.jets_perm p X.jets⟩, rfl, l.perm w,
    fun z => On.mono (On.image (On.inter (f z) (X.off z)) w) o, fun m θ => On.mono (On.copy (by sites [j m θ]) p) (Set.union_subset_union_right _ o)⟩

end RankTwoForms.Leaf.JetValueComparison

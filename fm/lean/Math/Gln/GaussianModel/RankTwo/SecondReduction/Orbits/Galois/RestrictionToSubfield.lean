import Gln.GaussianModel.RankTwo.Leaf.Heights.Basic
import Gln.GaussianModel.MaassForms.RichFields.Subfield

noncomputable section
namespace RankTwoForms.Leaf
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub Filter Topology

variable {τ : Scale} {Ω F : Lin} [Tensor Ω] [Tensor F] {ι : Type} [Finite ι] {𝒜 : Line τ Ω} {N : SubField Ω}

theorem rank_emb (e : SitedFieldEmbedding F Ω) (A : Pt → F.Sub ι) : (rank fun z => e (A z)) = rank A := by simp only [rank, Emb.rk_eq]

theorem corank_emb (e : SitedFieldEmbedding F Ω) (A : Pt → F.Sub Unit) : (corank fun z => e (A z)) = corank A := by simp only [corank, rank_emb]

variable (𝒜 N) in
structure Line.Within : Prop where
  zeros (v α ε) : N (𝒜.zeros v α ε)
  polys (v c) : N (𝒜.polys v c)
  mulBy (v v' α ε) : N (𝒜.mulBy v v' α ε).graph

namespace Line.Within
variable (h : 𝒜.Within N)

def line : Line τ N.lin where
  sites := 𝒜.sites
  zeros v α ε := N.toLin (𝒜.zeros v α ε)
  polys v c := N.toLin (𝒜.polys v c)
  mulBy v v' α ε := N.toLin.onMap (𝒜.mulBy v v' α ε)
  model := have ⟨_, _, c, r, e, P, m⟩ := 𝒜.model
    ⟨_, _, c, r, e.comp N.incl, P, m.sites, by simp [h.zeros, m.zeros], by simp [h.polys, m.polys],
      fun _ _ _ _ => by rw [PHom.graph_onMap _ (h.mulBy ..), SitedFieldEmbedding.comp_apply, N.incl_toLin (h.mulBy ..), m.mulBy]⟩

@[simp] theorem sites_line : h.line.sites = 𝒜.sites := rfl
@[simp] theorem incl_zeros (v α ε) : N.incl (h.line.zeros v α ε) = 𝒜.zeros v α ε := N.incl_toLin (h.zeros ..)
@[simp] theorem incl_polys (v c) : N.incl (h.line.polys v c) = 𝒜.polys v c := N.incl_toLin (h.polys ..)

theorem incl_mulBy (v v' α ε) : N.incl (h.line.mulBy v v' α ε).graph = (𝒜.mulBy v v' α ε).graph :=
  (congrArg _ (PHom.graph_onMap _ (h.mulBy ..))).trans (N.incl_toLin (h.mulBy ..))

theorem jetRank_line {m} (J : N.lin.Sub (Fin m × ι)) (a) : h.line.jetRank J a = 𝒜.jetRank (N.incl J) a :=
  (N.incl.excess_hom_eq ..).symm.trans (by simp [jetRank])

theorem factors {A B : Pt → N.lin.Sub Unit} : h.line.Factors A B → 𝒜.Factors (fun z => N.incl (A z)) fun z => N.incl (B z) := by
  simp only [Factors, SitedFieldEmbedding.on_iff, sites_line, imp_self]

theorem bounded {A B : Pt → N.lin.Sub Unit} {v M c} : 𝒜.Bounded (fun z => N.incl (A z) ⊔ N.incl (B z)) v M c → h.line.Bounded (fun z => A z ⊔ B z) v M c :=
  fun k η p => (k η p).mono fun _ e => e.mono fun _ e => e.imp fun _ e n α Γ l i o a => by
    simpa only [← N.incl.excess_hom_eq, Hom.map_sup, Lax.map_pow, incl_zeros] using e n α (fun j => N.incl (Γ j)) l i o fun _ _ l => N.incl.mono (a l)

end Line.Within

structure Within (𝓛 : Leaf 𝒜) (N : SubField Ω) : Prop where
  steps : 𝒜.Within N
  tiny {θ : Angle} : θ ≠ 0 → ∃ S : ℕ → Pt → Ω.Sub Unit, (∀ k : ℕ, ∃ J, 𝓛.Jets (k + 1 : ℝ)⁻¹ (S k) J ∧ (∀ z, N (S k z)) ∧ ∀ m θ, N (J m θ)) ∧
    (∀ η > 0, ∃ δ > 0, ∀ k, ∀ᶠ z in generic, ∀ θ, ‖θ‖ ≤ δ → dist (S k (z + (θ, 0))) (S k z) ≤ η) ∧
    ∃ δ > 0, ∀ k, ∀ᶠ z in generic, δ ≤ dist (S k (z + (θ, 0))) (S k z)
  apart {ρ} : 0 < ρ → ∃ δ > 0, ∃ n : ℕ, ∀ η > 0, ∃ a > (0 : ℚ), ∃ (A : Fin n → Pt → Ω.Sub Unit) (Y : Fin n → Angle → Ω.Sub Unit),
    (∀ k, Continuous (Y k) ∧ (∀ s, On 𝒜.sitesᶜ (Y k s)) ∧ (∀ s, N (Y k s)) ∧ ∃ b J, 𝓛.Jets b (A k) J ∧ (∀ z, N (A k z)) ∧ (∀ m θ, N (J m θ)) ∧
      ∀ᶠ m : ℕ in atTop, ∫ s, exc ((Y k s).right (Fin m)) (J m s ⊔ (𝒜.zeros m 0 a).left Unit) ≤ η * a) ∧
    ∀ φ, ρ ≤ ‖φ‖ → δ ≤ ∑ k, ((∫ s, rk (Y k s ⊔ Y k (s + φ))) - rank (A k))

theorem exists_lift {α : Type} {A : α → Ω.Sub ι} (h : ∀ z, N (A z)) : ∃ B : α → _, (fun z => N.incl (B z)) = A :=
  ⟨fun z => N.toLin (A z), funext fun z => N.incl_toLin (h z)⟩

namespace Within
variable {𝓛 : Leaf 𝒜} (h : 𝓛.Within N)

include h in
theorem exists_tiny {θ : Angle} (n : θ ≠ 0) : ∃ S : ℕ → Pt → N.lin.Sub Unit,
    (∀ k : ℕ, ∃ J : Jet N.lin Unit, 𝓛.Jets (k + 1 : ℝ)⁻¹ (fun z => N.incl (S k z)) fun m θ => N.incl (J m θ)) ∧
    (∀ η > 0, ∃ δ > 0, ∀ k, ∀ᶠ z in generic, ∀ θ, ‖θ‖ ≤ δ → dist (S k (z + (θ, 0))) (S k z) ≤ η) ∧
    ∃ δ > 0, ∀ k, ∀ᶠ z in generic, δ ≤ dist (S k (z + (θ, 0))) (S k z) := by
  obtain ⟨S, j, r⟩ := h.tiny n
  choose J j s m using j
  exact ⟨fun k z => N.toLin (S k z), fun k => ⟨fun m θ => N.toLin (J k m θ), by simpa only [N.incl_toLin (s ..), N.incl_toLin (m ..)] using j k⟩,
    by simpa only [N.toLin.dist_eq (s ..) (s ..)] using r⟩

def functions : Functions h.steps.line where
  Size b A := 𝓛.Size b fun z => N.incl (A z)
  nonneg := 𝓛.nonneg
  mono := 𝓛.mono
  const _ := 𝓛.const _
  inf a b := by simpa using 𝓛.inf a b
  map f a := by simpa using 𝓛.map f a
  comap f a := by simpa using 𝓛.comap f a
  perm g a := by simpa using 𝓛.perm g a
  affine := 𝓛.affine
  poly v _ p := by simpa using 𝓛.poly v p
  hasLim a := have ⟨_, c, o⟩ := (𝓛.hasLim a).out; .of_on c fun z => N.incl.on_iff.1 (o z)
  tendsto_rank a := by simpa only [rank_emb, Emb.rk_eq] using 𝓛.tendsto_rank a
  continuous a := by simpa only [Emb.dist_eq] using 𝓛.continuous a
  bounded a b f v M := h.steps.bounded (by simpa only [corank_emb] using 𝓛.bounded a b (h.steps.factors f) v M)
  tiny n := (h.exists_tiny n).imp fun _ h => ⟨fun k => (h.1 k).elim fun _ => 𝓛.jets_size, h.2⟩

def leaf : Leaf h.steps.line where
  toFunctions := h.functions
  Jets b A J := 𝓛.Jets b (fun z => N.incl (A z)) fun m θ => N.incl (J m θ)
  jets_size := 𝓛.jets_size
  jets_mono := 𝓛.jets_mono
  jets_off a z := N.incl.on_iff.1 (𝓛.jets_off a z)
  jets_const o := by simpa using 𝓛.jets_const (N.incl.on o)
  jets_inf a b := by simpa using 𝓛.jets_inf a b
  jets_map f a := by simpa using 𝓛.jets_map f a
  jets_comap f a := by simpa using 𝓛.jets_comap f a
  jets_perm f a := by simpa using 𝓛.jets_perm f a
  jets_rotate := 𝓛.jets_rotate
  jets_continuous a m := N.incl.isometry.comp_continuous_iff.1 (𝓛.jets_continuous a m)
  jets_stable {ι _ _ _ m m' J} a l α ε θ x i := by
    suffices J m' θ ≤ ((h.steps.line.mulBy m' m α ε).left ι).preimage (J m θ) by simpa using this i
    rw [← N.incl.le_iff, Hom.map_preimage, Hom.onMap_left, Lin.Map.graph_injective ((Hom.map_graph ..).symm.trans (h.steps.incl_mulBy ..))]
    exact fun x i => by simpa using 𝓛.jets_stable a l α ε θ x i
  jets_rank a := by simpa only [h.steps.jetRank_line, rank_emb] using 𝓛.jets_rank a
  jets_share p := (𝓛.jets_share p).imp fun _ e => e.imp_right (.imp fun _ e _ _ _ a m => (e a m).mono fun _ e Γ => by
    simpa only [← N.incl.excess_hom_eq, Hom.map_sup, Lax.map_left, Lax.map_right, h.steps.incl_zeros] using e (N.incl Γ))
  jets_mul a b := by simpa only [h.steps.jetRank_line, ← corank_emb N.incl, Hom.map_sup] using 𝓛.jets_mul a b
  jets_tiny := h.exists_tiny
  apart p := (h.apart p).imp fun _ e => e.imp_right (.imp fun _ e η p => (e η p).imp fun _ e => e.imp_right fun ⟨A, Y, k, l⟩ => by
    choose c o y b J j a m e using k
    choose A' eA using fun k => exists_lift (a k)
    choose Y' eY using fun k => exists_lift (y k)
    choose J' eJ using fun k n => exists_lift (m k n)
    obtain rfl := funext eA; obtain rfl := funext eY; obtain rfl := funext₂ eJ
    exact ⟨A', Y', fun k => ⟨N.incl.isometry.comp_continuous_iff.1 (c k), fun s => N.incl.on_iff.1 (o k s), _, J' k, j k,
      by simpa only [← N.incl.excess_hom_eq, Hom.map_sup, Lax.map_left, Lax.map_right, h.steps.incl_zeros] using e k⟩,
      by simpa only [← Hom.map_sup, Emb.rk_eq, rank_emb] using l⟩)

theorem nearly {A n v M} (k : 𝓛.Nearly (fun z => N.incl (A z)) n v M) : h.leaf.Nearly A n v M :=
  fun b _ s f => h.steps.bounded (by simpa only [corank_emb] using k b _ s (h.steps.factors f))

variable (X : Marked 𝓛) (f : ∀ g z, N (X.fn g z)) (j : ∀ g m θ, N (X.jets g m θ))

@[simps] def marked : Marked h.leaf where
  fn g z := N.toLin (X.fn g z)
  jets g m θ := N.toLin (X.jets g m θ)
  r := X.r
  size := X.size
  sites := X.sites
  countable := X.countable
  disjoint := X.disjoint
  on_fn g z := N.incl.on_iff.1 ((N.incl_toLin (f g z)).symm ▸ X.on_fn g z)
  on_jets g m θ := N.incl.on_iff.1 ((N.incl_toLin (j g m θ)).symm ▸ X.on_jets g m θ)
  isJets g := show 𝓛.Jets .. by simpa only [N.incl_toLin (f ..), N.incl_toLin (j ..)] using X.isJets g
  fn_lower _ _ _ := by rw [X.fn_lower]
  jets_lower _ _ _ _ := by rw [X.jets_lower]
  corank_fn g := by simpa only [← corank_emb N.incl, N.incl_toLin (f ..)] using X.corank_fn g
  free := by simpa only [h.steps.jetRank_line, N.incl_toLin (j ..)] using X.free
  exc_sup g m θ _ o := by simpa only [← N.incl.excess_hom_eq, Hom.map_sup, Lax.map_top, N.incl_toLin (j ..)] using X.exc_sup g m θ (N.incl.on o)
  continuous_fn := by simpa only [N.toLin.dist_eq (f ..) (f ..)] using X.continuous_fn
  continuous_jets m := N.toLin.continuous (fun _ => j ..) (X.continuous_jets m)

theorem incl_jet (g m) : N.incl ((h.marked X f j).jet g m) = X.jet g m := by simp [Marked.jet, j]

theorem hasDegrees {n} (k : X.HasDegrees n) : (h.marked X f j).HasDegrees n :=
  fun η p v M => (k η p v M).mono fun _ k => h.nearly (by simpa [f] using k)

theorem shortOf (Y o g) : (h.marked X f j).shortOf Y o g = X.shortOf (N.incl Y) o g :=
  (N.incl.excess_hom_eq ..).symm.trans (by simp only [Marked.shortOf, Lax.map_pow, Hom.map_sup, incl_jet, h.steps.incl_zeros])

end Within
end RankTwoForms.Leaf

import Gln.GaussianModel.AllRanks.Variety.GenericPoints.Main

noncomputable section

namespace FormsAsCovers.Sheaf.Zero
open GaussianFoundations.Laurent QuaternionForms Grand.Variety Filter Topology

variable {K F Ω ι : Type} [OpField K] [OpField F] [OpField Ω] [Consts K F]

def Steady (n : ℕ) (ε : ℝ) (f : ι → ℝ) : Prop :=
  ∀ (r : ℝ) (A B : Finset ι), n ≤ A.card → n ≤ B.card → (∀ u ∈ A, r + ε ≤ f u) → ¬∀ v ∈ B, f v ≤ r

variable (K F) in
structure Points where
  I : Type
  W : Ultrafilter I
  [unbounded : GaussianFoundations.Unbounded (W : Filter I)]
  p : ℕ → F →ₒ Power K W
  generic : Grand.Variety.IsGeneric (Power.diag W) p
  val : ℕ → I → F → K
  points (v) : IsPoints W (val v)
  rep (v t) : Rep (val v · t) (p v t)
  q : ℕ ⊕ ℕ → F →ₒ Power K (W.bind fun ω => W.map (ω, ·))
  generic_q : Grand.Variety.IsGeneric (Power.diag _) q
  rep_inl (v t) : Rep (fun ω : I × I => val v ω.1 t) (q (.inl v) t)
  rep_inr (v t) : Rep (fun ω : I × I => val v ω.2 t) (q (.inr v) t)

attribute [instance] Points.unbounded

namespace Points
variable (P : Points K F)

def span (T : Set F) : AddSubgroup ((P.I → F) × (ℕ → Power K P.W)) :=
  .closure {x | ∃ t ∈ T, ∃ b a, Rep b a ∧ x = (fun ω => t * emb K F (b ω), fun v => P.p v t * a)}

theorem mem_span {T : Set F} {t b a} (m : t ∈ T) (h : Rep b a) : (fun ω => t * emb K F (b ω), fun v => P.p v t * a) ∈ P.span T :=
  AddSubgroup.subset_closure ⟨t, m, b, a, h, rfl⟩

@[gcongr] theorem span_mono {T T' : Set F} (h : T ⊆ T') : P.span T ≤ P.span T' :=
  AddSubgroup.closure_mono fun _ ⟨t, m, e⟩ => ⟨t, h m, e⟩

def Sees (T : Set F) (s : ℕ) (n ε : ℝ) : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (f : ι → κ → P.I → F) (g : ι → κ → ℕ → Power K P.W) (B : Finset ℕ),
    Fintype.card ι + Fintype.card κ ≤ s → (∀ i j, (f i j, g i j) ∈ P.span T) → n ≤ B.card →
      ∀ᶠ ω in P.W, |Mx.rk (.of (f · · ω)) - (∑ v ∈ B, Mx.rk (.of (g · · v))) / B.card| ≤ ε

end Points
end FormsAsCovers.Sheaf.Zero

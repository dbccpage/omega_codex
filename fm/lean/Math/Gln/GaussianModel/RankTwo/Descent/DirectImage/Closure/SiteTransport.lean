import Gln.GaussianModel.RankTwo.Descent.DirectImageModel

noncomputable section
namespace RankTwoForms.Descent
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Equiv
set_option linter.unusedSectionVars false

section
variable {L L' : Lin} [Sited L] [Sited L'] {R T U : Set Site} {g h : Perm Site}

theorem exists_extend_off (r : R.Countable) (t : T.Countable) (u : U.Countable) (d : Disjoint R T) (g : Perm Site) :
    ∃ h : Perm Site, (∀ s ∈ R, h s = g s) ∧ Disjoint U (h '' T) := by
  obtain ⟨v, e⟩ := Site.exists_disjoint t ((r.image g).union u)
  obtain ⟨h, p, q⟩ := Site.exists_glue₂ r t g v d (e.mono_left Set.subset_union_left)
  exact ⟨h, p, Set.image_congr q ▸ e.mono_left Set.subset_union_right⟩

theorem exists_extend_pair {X : L.Sub Unit} {Y : L'.Sub Unit} (r : R.Countable) (e : ∀ s ∈ U, g s = h s) (l : U ⊆ R) (x : On (U ∪ Rᶜ) X) (y : On (U ∪ Rᶜ) Y)
    (x' : On (h '' U ∪ (g '' R)ᶜ) (perm h X)) (y' : On (h '' U ∪ (g '' R)ᶜ) (perm h Y)) :
    ∃ u : Perm Site, (∀ s ∈ R, u s = g s) ∧ perm u X = perm h X ∧ perm u Y = perm h Y := by
  obtain ⟨T, t, a, b⟩ := Site.exists_large ((eventually_on X).and (eventually_on Y))
  rw [on_perm, Set.preimage_union, h.preimage_image] at x' y'
  obtain ⟨u, p, q⟩ := Site.exists_glue₂ (T := T ∩ (Rᶜ ∩ h ⁻¹' (g '' R)ᶜ)) r (t.mono Set.inter_subset_left) g h
    (Set.disjoint_right.2 fun _ m => m.2.1) (Set.disjoint_right.2 <| Set.forall_mem_image.2 fun _ m => m.2.2)
  have (s) (m : s ∈ T ∩ ((U ∪ Rᶜ) ∩ (U ∪ h ⁻¹' (g '' R)ᶜ))) : u s = h s := by
    by_cases c : s ∈ U
    exacts [(p s (l c)).trans (e s c), q s ⟨m.1, m.2.1.resolve_left c, m.2.2.resolve_left c⟩]
  exact ⟨u, p, On.congr (On.inter a (On.inter x x')) this, On.congr (On.inter b (On.inter y y')) this⟩

end

variable {Ω k : Lin} [Tensor Ω] [Complete Ω] [Tensor k] [Complete k] [IsRich k] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin k} {T₀ T₁ : Set Site}
  {t : Finset (Sys Ω)} {a e : ℝ} {g : Perm Site}

@[simps] def Base.move (O : Base S T₀ t a e) (g : Perm Site) (d : Disjoint T₁ (g '' O.T)) : Base S T₁ t a e where
  T := g '' O.T
  countable := O.countable.image g
  off := d
  N := perm g O.N
  A := perm g O.A
  on_N := On.image O.on_N g
  on_A := On.image O.on_A g
  κ := O.κ
  pos := O.pos
  box := by simpa only [sys_perm] using O.box
  tilt := by simpa only [sys_perm] using O.tilt
  hull := by simpa only [sys_perm] using O.hull

namespace Presented
variable {Y : Presented k S} {P : k.Sub Unit → Ω.Sub Unit → ℝ → Prop} {X : Sys (Fun k)} {𝒱 : Finset (Sys Ω × ℝ × ℝ)}

@[simps] def Copy.move (C : Y.Copy X T₀) (g : Perm Site) (x : ∀ s ∈ Y.sites, g s = s) (d : Disjoint T₁ (g '' C.T)) : Y.Copy X T₁ where
  T := g '' C.T
  countable := C.countable.image g
  off := d
  G := perm g C.G
  on_G := On.image C.on_G g
  𝒜 := perm g C.𝒜
  on_𝒜 := On.copy C.on_𝒜 x
  sys := by simpa [← SitedFieldEmbedding.map_perm, On.fixed Y.on_source x] using (sys_perm g ..).trans C.sys

variable {C : Y.Copy X T₀} {C' : Y.Copy X T₁}

def Copy.Side.move (O : C.Side f t a e) (s : g '' C.T = C'.T) (c : perm g C.G = C'.G) (d : Disjoint (T₁ ∪ C'.T) (g '' O.T)) : C'.Side f t a e where
  toBase := O.toBase.move g d
  B := perm g O.B
  on_B := by simpa [Set.image_union, s] using On.image O.on_B g
  ρ := O.ρ
  rank := by simpa only [← c, Base.move_N, fn, SitedFieldEmbedding.map_perm, ← Hom.map_inf, Emb.excess_hom_eq] using O.rank
  unit := by simpa using O.unit
  firm f' x h := by
    have := O.firm f' _ (Lowers.move (g := g) (x := x) (by rwa [Set.image_union, s]))
    rw [← (perm g).excess_hom_eq (_ ⊓ _)] at this
    simpa only [← c, Base.move_N, Base.move_A, Base.move_κ, fn, SitedFieldEmbedding.map_perm, Hom.map_inf, perm_perm_inv, Emb.excess_hom_eq] using this

theorem Copy.exists_shares (C : Y.Copy X Y.sites) (i : ∀ J A δ (g : Perm Site), P J A δ → (∀ s ∈ Y.sites, g s = s) → P (perm g J) (perm g A) δ)
    (h : ∀ t, ∃ O : C.Side f t a e, ∀ p ∈ 𝒱, ∃ N A J, On (Y.sites ∪ C.T ∪ O.T)ᶜ N ∧ On (Y.sites ∪ C.T ∪ O.T)ᶜ A ∧ Maass.sys N A = p.1 ∧
      O.Common P N A p.2.1 p.2.2 J) (c : T₀.Countable) (l : Y.sites ⊆ T₀) :
    ∃ C' : Y.Copy X T₀, (∃ g : Perm Site, (∀ s ∈ Y.sites, g s = s) ∧ perm g C.G = C'.G ∧ perm g C.𝒜 = C'.𝒜) ∧ ∀ t, ∃ O : C'.Side f t a e, ∀ p ∈ 𝒱,
      ∀ N A, On (T₀ \ Y.sites) N → On (T₀ \ Y.sites) A → Maass.sys N A = p.1 → ∃ J, O.Common P N A p.2.1 p.2.2 J := by
  obtain ⟨g, x, d⟩ := exists_copy Y.countable C.countable c C.off
  refine ⟨C.move g x d, ⟨g, x, rfl, rfl⟩, fun t => ?_⟩
  obtain ⟨O, h⟩ := h t
  obtain ⟨v, y, d'⟩ := exists_extend_off (Y.countable.union C.countable) O.countable (c.union (C.countable.image g)) O.off g
  have s : v '' C.T = g '' C.T := Set.image_congr fun s m => y s (.inr m)
  refine ⟨O.move (C' := C.move g x d) s (On.congr (On.inr C.on_G) y) d', fun p m N' A' n' a' e' => ?_⟩
  obtain ⟨N, A, J, n, a, e, h⟩ := h p m
  obtain ⟨w, rfl, rfl⟩ := sys_eq_iff.1 (e.trans e'.symm)
  have o : T₀ \ Y.sites ⊆ w '' ∅ ∪ (v '' (Y.sites ∪ C.T ∪ O.T))ᶜ := by
    rw [Set.image_union, Set.image_union, s, Site.image_of_fix fun s m => (y s (.inl m)).trans (x s m)]
    exact fun s m => .inr fun n => n.elim (·.elim m.2 (d.notMem_of_mem_left m.1)) (d'.notMem_of_mem_left (.inl m.1))
  obtain ⟨u, z, en, ea⟩ := exists_extend_pair ((Y.countable.union C.countable).union O.countable) (by simp) (Set.empty_subset _) (On.inr n) (On.inr a)
    (On.mono n' o) (On.mono a' o)
  have y' (s) (m : s ∈ Y.sites ∪ C.T) : u s = g s := (z s (.inl m)).trans (y s m)
  have x' (s) (m : s ∈ Y.sites) : u s = s := (y' s (.inl m)).trans (x s m)
  have e₁ : Fun.const k (Y.source ⊓ perm g C.G) ⊓ fn S f (perm v O.N ⊓ perm w N) = perm u (Fun.const k (Y.source ⊓ C.G) ⊓ fn S f (O.N ⊓ N)) := by
    rw [← On.congr (On.inr C.on_G) y', ← On.congr (On.inr O.on_N) z, ← en]
    nth_rw 1 [← On.fixed Y.on_source x']
    simp [fn]
  have e₂ : perm g C.𝒜 ⊔ fn S f (perm v O.A ⊔ perm w A) = perm u (C.𝒜 ⊔ fn S f (O.A ⊔ A)) := by
    simp [fn, ← On.congr C.on_𝒜 y', ← On.congr (On.inr O.on_A) z, ← ea]
  refine ⟨perm u J, le_of_le_of_eq ?_ e₁.symm, ?_, (congrArg (exc _) e₂).trans_le ?_, (congrArg (exc · _) e₁).trans_le ?_⟩
  · rw [SitedFieldEmbedding.map_perm]; exact (perm u).mono h.le
  · simpa [Side.move, ea, On.congr O.on_B fun s m => z s (m.imp_left .inr)] using i _ _ _ u h.right x'
  · rw [SitedFieldEmbedding.map_perm, Emb.excess_hom_eq]; exact h.left.trans_eq (by rw [← (perm v).excess_hom_eq O.N, ← (perm w).excess_hom_eq N]; rfl)
  · rw [SitedFieldEmbedding.map_perm, Emb.excess_hom_eq]; exact h.corank.trans_eq (by rw [← (perm v).excess_hom_eq O.N, ← (perm w).excess_hom_eq N]; rfl)

theorem Copy.Shares.of_meaning (M : Y.Meaning f) (C : Y.Copy X Y.sites)
    (h : ∀ t, ∃ O : C.Side f t a e, ∀ p ∈ 𝒱, ∃ N A J, On (Y.sites ∪ C.T ∪ O.T)ᶜ N ∧ On (Y.sites ∪ C.T ∪ O.T)ᶜ A ∧ Maass.sys N A = p.1 ∧
      O.Common M.Takes N A p.2.1 p.2.2 J) : C.Shares f M.Takes a e 𝒱 := fun _ =>
  C.exists_shares (fun _ _ _ _ h x δ l => M.perm (h δ l) x) fun t => (h t).imp fun _ h p m =>
    let ⟨N, A, J, n, a, e, h⟩ := h p m
    ⟨N, A, J, n, a, e, h.le, fun _ l => M.mono h.right le_rfl (M.off h.right) (by simpa using l), h.left, h.corank⟩

end Presented
end RankTwoForms.Descent

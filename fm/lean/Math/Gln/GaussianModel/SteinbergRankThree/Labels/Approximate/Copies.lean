import Gln.GaussianModel.SteinbergRankThree.Labels.Approximate.Defs
import Gln.GaussianModel.SteinbergRankThree.Adic.OrdinaryMapLaws

namespace SteinbergRankThree.Near
open GaussianFoundations Maass RankTwoForms Half Filter Set MeasureTheory

theorem exists_perm_into {S T U : Set Site} (s : S.Countable) (u : U.Countable) (t : (T \ S).Infinite) :
    ∃ g : Equiv.Perm Site, (∀ x ∈ S, g x = x) ∧ g '' U ⊆ S ∪ T := by
  classical
  obtain ⟨n, i⟩ := countable_iff_exists_injOn.1 u
  obtain ⟨e, j, m⟩ : ∃ e : ℕ → Site, e.Injective ∧ ∀ k, e k ∈ T \ S := ⟨_, Subtype.val_injective.comp t.natEmbedding.injective, fun _ => Subtype.prop _⟩
  obtain ⟨g, h⟩ := Site.exists_extend (s.union u) (f := fun x => if x ∈ S then x else e (n x)) fun x a y b => by
    have := @i x; grind
  exact ⟨g, by grind, by grind⟩

variable {σ : Scale} {ι κ : σ → Type}

theorem move_inv_move (R : Chart ι) (g : Equiv.Perm Site) : (R.move g⁻¹).move g = R := by
  cases R; simp [Chart.move, Finset.image_image, Equiv.Perm.inv_def]

theorem move_tens (R : Chart ι) (R' : Chart κ) (g : Equiv.Perm Site) (d d') : (R.tens R' d).move g = (R.move g).tens (R'.move g) d' := by
  simp only [Chart.move, Chart.tens, Chart.mk.injEq, Finset.image_union, heq_eq_eq, true_and]
  funext i u c s; simp [Finset.piecewise, ← Equiv.eq_symm_apply]

variable [Datum] {P : Type} [Leaf P] {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {n t : ℕ} {R : Chart fun i => Jet P (t * σ.N i)}
  {S T : Set Site} {g : Equiv.Perm Site}

omit [Datum] [ValuedField K] in
theorem rk_perm (g) (a : K.Map Unit Unit) : rk ((perm g).onMap a).range = rk a.range := by
  rw [← (perm g).rk_eq a.range, Hom.map_image, Lax.map_top]

theorem nearTame_move {ε} {c : P → K.Map Unit Unit} (h : NearTame n ε R S c) (l : g '' S ⊆ T) :
    NearTame n ε (R.move g) T fun z => (perm g).onMap (c z) := by
  intro U _ _ R' d m z q s le off r p b
  obtain ⟨R', rfl⟩ : ∃ Q : Chart U, Q.move g = R' := ⟨_, move_inv_move R' g⟩
  have d' : Disjoint R.sites R'.sites := (Finset.disjoint_image g.injective).1 d
  obtain ⟨a, v, k⟩ := h R' d' z q s le (.of_image (f := g) (by simpa using off.mono_left l)) r p b
  exact ⟨_, v.perm g, by simpa [move_tens R R' g d' d] using (rk_perm g _).trans_le k⟩

variable {Γ H : Type} [Group Γ] [MulAction Γ P] [MulAction Γ H] [MeasureSpace H] {Z₀ : Set H} {s : Finset Γ} {𝒵 : Finset (Set H)}

noncomputable def _root_.SteinbergRankThree.NearLabel.move (L : NearLabel K Z₀ s 𝒵 n R S) (l : g '' S ⊆ T) : NearLabel K Z₀ s 𝒵 n (R.move g) T where
  cut Z := g • L.cut Z
  isCut := ⟨by simp [L.isCut.univ], fun a b => by rw [L.isCut.inter a b, smul_mul'], fun a b d => by rw [L.isCut.union a b d, smul_add],
    fun a => (rk_perm g _).trans (L.isCut.rank_eq a)⟩
  on_cut Z := by simpa [Bop.On] using On.mono (On.image (L.on_cut Z) g) l
  norm_cut := by simpa using L.norm_cut
  c γ z := (perm g).onMap (L.c γ z)
  «on» γ z := by rw [← Hom.map_graph]; exact On.mono (On.image (L.on γ z) g) (by rw [image_union]; gcongr; simp)
  one z m := by simpa using (rk_perm g _).trans_le (L.one z m)
  comm γ a Z b c z m := by simpa using (rk_perm g _).trans_le (L.comm γ a Z b c z m)
  mul γ a δ b z m := by simpa using (rk_perm g _).trans_le (L.mul γ a δ b z m)
  tame γ a := nearTame_move (L.tame γ a) l

end SteinbergRankThree.Near

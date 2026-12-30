import Gln.GaussianModel.Foundations.Nullstellensatz.Constants.BaseConstants
import Gln.GaussianModel.SteinbergForms.Canonical.Descent.OptimalRationalLattice
import Gln.GaussianModel.SteinbergForms.Canonical.Descent.Congruences

noncomputable section
namespace SteinbergForms.Canonical
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filter Filling Cover.Lengths

variable {U R : Set Site} {θ ε v : ℝ}

section
variable {K F : Lin} [Tensor K] [ValuedField K] [Tensor F] [ValuedField F] {σ : SitedFieldEmbedding F K} (s : IsScalingEmbedding σ 1) {ι κ m : Type} [Finite ι] [Finite κ] [Finite m]

theorem mod_act (φ : F.Map ι κ) (M) : s.mod (φ.act M) = (σ.onMap φ).act (s.mod M) := by
  simp only [Lin.Map.act, Lin.Map.image, ← Hom.map_graph, Hom.map_relImage, IsScalingEmbedding.mod_sub]

omit [ValuedField K] [ValuedField F] in
theorem on_onMap (σ : SitedFieldEmbedding F K) {φ : F.Map ι κ} (o : On U φ.graph) : On U (σ.onMap φ).graph := by simpa using σ.on o

theorem len_act_product (f : K.Map ι κ) {S : K.Mod ι} {X : K.Mod m} {J} (i : f.act S ≤ ball 0) (x : X ≤ ball 0) (j : ball θ ≤ J) (oX : Lies U X)
    (o : On Uᶜ f.graph := by sites) (oS : Lies Uᶜ S := by sites) : len (f.act S ⊡ X) (J.left m) = len (S ⊡ X) ((f.submodulePreimage J).left m) := by
  have w := within_left (product_le_ball i x) j
  rw [← act_product f S X oX] at w ⊢; rw [len_image _ _ _ w, preact_left]

include s

theorem onMap_integral {φ : F.Map ι κ} (i : φ.act (ball 0) ≤ ball 0) : (σ.onMap φ).act (ball 0) ≤ ball 0 := by simpa [mod_act] using s.mod.mono i

omit s in
theorem len_left_le {M : K.Mod (κ × m)} (i : M ≤ ball 0) (p : 0 < θ) (A B : K.Sub κ) :
    len M ((ball θ ⊔ sub A).left m) ≤ len M ((ball θ ⊔ sub B).left m) + θ * (Nat.card m * dist A B) := by
  simp only [left_sup, ball_left, ← Lax.map_left]
  grw [len_sub_le M (ball θ) (A.left m) (B.left m) p.le (by simpa using (twist θ).mono i), excess_le_dist₂, dist_comm]; simp [mul_comm]

theorem exists_general_split {k k₀ : SubField F} (h : Cover.Rational.Split k k₀) {Ψ : F.Sub (m × κ ⊕ m × ι)} (r : k Ψ) {T} (cT : T.Countable) (cR : R.Countable) (lo : 0 ≤ v)
    (hi : v ≤ Nat.card ι) (p : 0 < ε) :
    ∃ (G : F.Sub ι) (Q : Set Site), Q.Countable ∧ Disjoint (T ∪ R) Q ∧ k G ∧ On (T ∪ Q) G ∧ rk G = v ∧ GeneralFor T Q (ball 0) (σ G) ε (σ Ψ) := by
  obtain ⟨Ψ, -, rfl⟩ := k.range_incl.ge r
  let j := k₀.incl.codRestrict k fun _ _ X => h.le (k₀.range_incl.le ⟨X, trivial, rfl⟩)
  have e : k.incl.comp j = k₀.incl := SitedFieldEmbedding.ext fun _ _ _ => by simp [j]
  have rich : (⊤ : SubField k₀.lin).Rich := .of_image k₀.incl (k₀.range_incl.symm ▸ h.rich : k₀.incl.range.Rich)
  have mem {a : Type} [Finite a] {X : k.lin.Sub a} : j.range X → k₀ (k.incl X) := by rintro ⟨X, -, rfl⟩; exact k₀.range_incl.le ⟨X, trivial, congr($e.symm X)⟩
  obtain ⟨G, Q, cQ, dQ, -, oG, -, rfl, g⟩ := exists_hall_relative (K := K) (k := j.range) (N := (⊤ : k.lin.Sub ι)) (rich.image j)
    (fun _ _ X _ => (Nullstellensatz.HasNoNewConstants.hasNoNewConstants_of_range_le (j := j) (σ := k.incl) rich (by simpa [e] using h.le_old)).range_le_of_hasNoNewConstants (.id _) ⟨X, trivial, rfl⟩) (Class.top _) (Class.top _) cT cR lo
    (by simpa) p fun _ : Unit => Ψ
  refine ⟨k.incl G, Q, cQ, dQ, k.range_incl.le ⟨G, trivial, rfl⟩, k.incl.on oG, by simp, ?_⟩
  simpa using g (σ.comp k.incl) () fun _ _ X Y a b => by
    have := h.red_sup (mem a) (mem b)
    simp only [SitedFieldEmbedding.comp_apply]; generalize k.incl X = X, k.incl Y = Y at *
    rw [← Hom.map_sup]; simp only [← fib_lat, ← s.mod_lat, s.fib_mod]; simp [this]

theorem exists_hall_rational {k k₀ : SubField F} (split : Cover.Rational.Split k k₀) (φ : F.Map ι κ) (kφ : k φ.graph)
    (i : φ.act (ball 0) ≤ ball 0) {X : K.Mod m} {B : K.Sub κ} {T} (cT : T.Countable) (cR : R.Countable) (d : Disjoint T R)
    (u : U ⊆ R) (oφ : On T φ.graph) (oX : Lies U X) (oB : On (U ∪ T) B) (x : X ≤ ball 0) (pθ : 0 < θ) (lo : 0 ≤ v) (hi : v ≤ Nat.card ι) (p : 0 < ε)
    (flip : ∀ (g : Equiv.Perm Site) (S : Set Site), S.Countable → Disjoint S U → (∀ s ∉ S, g s = s) → ∀ δ > 0,
      ∃ Θ : F.Map κ κ, k Θ.graph ∧ Θ.act (ball 0) = ball 0 ∧ dist ((σ.onMap Θ).image B) (perm g B) ≤ δ) :
    ∃ (G : F.Sub ι) (Y : _), k G ∧ On Rᶜ G ∧ rk G = v ∧ Y ≤ X ∧ X ≲ Y ∧ Lies U Y ∧
      v * len X Y + len (s.mod (φ.act (ball 0)) ⊡ Y) ((ball θ ⊔ sub B).left m) ≤ len (s.mod (φ.act (lat G)) ⊡ X) ((ball θ ⊔ sub B).left m) + ε := by
  obtain ⟨δ, pδ, small⟩ := exists_pos_mul_lt p (θ * (2 * Nat.card m + 1))
  obtain ⟨g, dg, fix⟩ := Maass.Hall.exists_exchange cT cR
  have cT' := cT.preimage g.injective
  replace fix x (h : x ∉ T ∪ g ⁻¹' T) : g⁻¹ x = x := Equiv.Perm.inv_eq_iff_eq.2 (fix x h).symm
  obtain ⟨Θ, kΘ, unit, near⟩ := flip g⁻¹ _ (cT.union cT') (by sites) fix δ pδ
  have oB' : On (U ∪ g ⁻¹' T) (perm g⁻¹ B) := on_perm.2 <| On.mono oB fun x => Or.imp
    (fun h => by rwa [fix x (Set.disjoint_left.1 (show Disjoint U (T ∪ g ⁻¹' T) by sites) h)]) fun h => by simpa
  clear fix flip
  generalize g ⁻¹' T = T' at *
  generalize perm g⁻¹ B = B' at *
  set f := σ.onMap φ with ef
  have fi : f.act (ball 0) ≤ ball 0 := onMap_integral s i
  have of : On T f.graph := on_onMap σ oφ
  replace unit : (σ.onMap Θ).act (ball 0) = ball 0 := by simpa [mod_act] using congr(s.mod $unit)
  have onto : (σ.onMap Θ).range = ⊤ := by simpa using congr(span $unit)
  have inj : (σ.onMap Θ).ker = ⊥ := by simpa [show (σ.onMap Θ).image ⊤ = ⊤ from onto] using (σ.onMap Θ).rk_exact ⊤
  set D := (σ.onMap Θ).preimage B' with eD
  replace near : dist B D ≤ δ := near.trans' (by simpa [Lin.Map.preimage_image, inj] using (σ.onMap Θ).dist_preimage_le ((σ.onMap Θ).image B) B')
  have e : (σ.onMap (Θ.comp φ)).submodulePreimage (ball θ ⊔ sub B') = f.submodulePreimage (ball θ ⊔ sub D) := by
    rw [Hom.onMap_comp, preact_comp, show ball θ ⊔ sub B' = (σ.onMap Θ).act (ball θ ⊔ sub D) by
      rw [act_sup, act_ball, unit, act_sub, eD, Lin.Map.image_preimage, onto]; simp, preact_act, inj]; simp [f]
  obtain ⟨G, Q, cQ, dQ, kG, oG, rfl, h⟩ := exists_general_split s split (Ψ := ((Θ.comp φ).right m).graph.relSymm) (Class.comap _ (Class.HasMap.right (.comp kΘ kφ)))
    cT (cR.union cT') lo hi pδ
  have oG' := σ.on oG
  have j B : ball θ ≤ f.submodulePreimage (ball θ ⊔ sub B) := act_le_iff.1 (le_sup_of_le_left (act_ball_le fi θ))
  have w {Y : K.Mod m} {S : K.Mod ι} (y : Y ≤ ball 0) (s : S ≤ ball 0) (a : Apart Y S) (B) : Y ⊡ S ≲ (f.submodulePreimage (ball θ ⊔ sub B)).right m :=
    torsion (product_le_ball y s a) ((ball_right θ).ge.trans (right_mono (j B)))
  have b := h X ((ball θ ⊔ sub B').right m)
    ((f.submodulePreimage (ball θ ⊔ sub D)).right m) θ ⊤ (by sites) (by sites) (by
      rw [← e]; generalize Θ.comp φ = ψ; generalize ball θ ⊔ sub B' = J
      ext; simp [mem_preact, -Hom.map_relImage]) pθ.le
    (by grw [← j, product_le_ball x le_rfl]; simp) (Class.top _) (by simp) (by simp) (by simp)
  simp only [σ.rk_eq, inf_comm (ball 0)] at b
  obtain ⟨Y, l, v, y, r⟩ := exists_hallLen'_eq (rk G) (w x le_rfl (by sites) B) cT
  obtain ⟨Y', l', v', y', r'⟩ := exists_hallLen'_eq (rk G) (w x le_rfl (by sites) D) cT
  replace y : Lies U Y := y U oX (Class.right _ lies_preact)
  replace y' : Lies Tᶜ Y' := y' _ (by sites) (by simp)
  refine ⟨G, Y, kG, by sites, rfl, l, v, y, ?_⟩
  have a := hallLen'_le (ball 0) (rk G) ((f.submodulePreimage (ball θ ⊔ sub B)).right m) l' v' y'
  have c {Y : K.Mod m} {S : K.Mod ι} (y : Y ≤ ball 0) (s : S ≤ ball 0) {W} (a : Lies W Y) (o : Lies Wᶜ S) (dW : Disjoint T W) (B) :
      len (Y ⊡ S) ((f.submodulePreimage (ball θ ⊔ sub B)).right m) = len (f.act S ⊡ Y) ((ball θ ⊔ sub B).left m) := by
    rw [len_act_product f ((act_mono f s).trans fi) y le_sup_left a]
    simpa using (len_product_comm (G := Y) (Y := S) (H := ball 0) (Z := f.submodulePreimage (ball θ ⊔ sub B)) (by simpa using w y s (by sites) B)).symm
  rw [c (l.trans x) le_rfl y (by sites) (by sites)] at r
  rw [c (l'.trans x) le_rfl y' (by sites) (by sites)] at r' a
  rw [← lat, c x (lat_le_ball _) oX (by sites) (by sites)] at b
  have d₁ := len_left_le (product_le_ball (X := Y') fi (l'.trans x)) pθ B D
  have d₂ := len_left_le (product_le_ball ((act_mono f (lat_le_ball (σ G))).trans fi) x) pθ D B
  rw [dist_comm] at d₂; grw [near] at d₁ d₂
  simp only [mod_act, IsScalingEmbedding.mod_ball, IsScalingEmbedding.mod_lat, zero_div, ← ef]; simp only [rk_top, Nat.card_unique, Nat.cast_one] at b; linarith

end
end SteinbergForms.Canonical

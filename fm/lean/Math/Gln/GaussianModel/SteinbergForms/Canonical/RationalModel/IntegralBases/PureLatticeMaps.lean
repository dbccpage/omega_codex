import Gln.GaussianModel.SteinbergForms.Canonical.RationalModel.IntegralBases.JetDivision
import Gln.GaussianModel.SteinbergForms.Canonical.RationalModel.IntegralBases.RelationCount
import Gln.GaussianModel.SteinbergForms.Canonical.Descent.Minimiser

noncomputable section
namespace SteinbergForms.Canonical.PairedFactors
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filling Filter Topology
open Cover.Lengths (value)
open Maass.Reduction.ValuationRanks.Valuations (diag diag_apply)

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {X : Target Y} {σ : Scales} {α : Type} [Fintype α]
  {U V R : Set Site} {θ η γ μ ρ t c : ℝ} {v w : Width} {A : Y.Pt → K.Sub Unit} {r : Y.Pt → K.Map α Unit} {H : Y.Pt → K.Mod α} {N : K.Mod α} {W : K.Mod Unit}
  {p : X.Pack v (σ.div v)}

structure Absorbs (p : X.Pack v (σ.div v)) (R : Set Site) (A : Y.Pt → K.Sub Unit) (θ γ μ ρ t : ℝ) (W : K.Mod Unit) where
  Γ : K.Sub Unit
  (S G Z : K.Mod Unit)
  null (E) : Γ ≤ (divisorCoordinateFunction p E).null A
  le : S ≤ ball 0 ∧ G ≤ ball 0 ∧ Z ≤ ball 0
  lies : Lies p.R.sites S ∧ Lies (p.R.sites ∪ R)ᶜ G ∧ Lies (p.R.sites ∪ R)ᶜ Z
  rank : frk G ≤ ρ * μ ∧ frk Z ≤ μ
  full : dep θ (ball 0) S ≤ t * rk p.Q
  mass : (Y.gauss.mean fun y => dep θ (ball 0) (Z ⊔ sub (A y))) ≤ (γ * θ + t) * μ
  left : dep θ S (G • S ⊔ sub Γ) ≤ t * (μ * rk p.Q)
  right : dep θ (Z • S) (W ⊔ sub Γ) ≤ t * (μ * rk p.Q)

theorem Absorbs.dep_le (b : Absorbs p R A θ γ μ ρ t W) (h : Kernel σ U θ η v w r H N) (a : Fam Y V A) (cV : V.Countable) (l : U ⊆ R) (d : Disjoint (p.R.sites ∪ U) V)
    (d' : Disjoint p.R.sites U) (rA : ∀ y, exc ⊤ (A y) = μ) (θ₀ : 0 < θ) (μ₀ : 0 < μ) (ρ₀ : 0 ≤ ρ) (E) :
    letI D := ((divisorCoordinateFunction p E).ρ.act b.S).right α
    dep θ D (((divisorCoordinateFunction p E).ρ.act W).right α ⊔ (N ⊔ (sub (value Y A)).pow α).left _) + μ * dep θ D (N.left _) ≤ rk p.Q *
      (dep θ ((σ.jets Y (v + w) E).right Unit) ((sub (value Y A)).left _) + μ * (2 * Nat.card α * t + ρ * η + rk (Y.frame E) * (γ * θ + t + η))) := by
  obtain ⟨Γ, S, G, Z, null, ⟨iS, iG, iZ⟩, ⟨oS, oG, oZ⟩, ⟨rG, rZ⟩, -, mass, left, right⟩ := b
  let q := divisorCoordinateFunction p E
  have oρ : On p.R.sites q.ρ.graph := q.on_ρ
  have oQ : On (p.R.sites \ Y.sites) p.Q := q.on_Q
  have sY : Y.sites ⊆ p.R.sites := q.subset
  have iρ := q.ρ_le.trans (lat_le_ball _)
  have oD := Lies.act oS oρ
  have x := q.le_dep_smul θ₀ h a cV d d' rA iZ (show Lies (p.R.sites ∪ U)ᶜ Z by sites) rZ mass (P := (q.ρ.act S).right α) (by grw [iS, q.ρ_le])
    (Lies.inl (Class.right _ oD))
  have push {M M'} (i : M ≤ ball 0) : dep θ ((q.ρ.act M).right α) ((q.ρ.act M').right α ⊔ (N ⊔ (sub (value Y A)).pow α).left _) ≤ Nat.card α * dep θ M (M' ⊔ sub Γ) := by
    grw [← dep_act_le iρ i le_rfl, ← dep_right, act_sup, right_sup, act_sub, ← Lax.map_right, ← le_sup_right (a := N), ← Lax.map_pow, ← Lax.map_left]
    refine dep_mono le_rfl (sup_le_sup_left (sub.mono fun x m => mem_left.2 fun j => mem_pow.2 fun i => ?_) _)
    obtain ⟨z, m, e⟩ := Lin.Map.mem_image.1 (mem_right.1 m i)
    simpa [wide_apply, show (divisorCoordinateFunction p E).ρ (fun _ => z ()) = _ from e] using mem_left.1 (Lin.Map.mem_preimage.1 (null E m)) j
  have smul {G} (o : Lies (p.R.sites ∪ R)ᶜ G) : (q.ρ.act ((G : K.Mod Unit) • S)).right α = G • (q.ρ.act S).right α := by
    rw [SteinbergRankThree.act_smul o (by sites) (by sites), smul_right_eq]
  have y := push (M' := W) ((smul_le_self iZ).trans iS); have z := push (M' := G • S) iS
  rw [smul oZ] at y; rw [smul oG] at z
  obtain ⟨P, le, oP, near, few⟩ := h.few E
  replace few := few a (d.mono_left le_sup_right)
  have oK : Lies (p.R.sites \ Y.sites)ᶜ ((N ⊔ (sub (value Y A)).pow α).left (Fin (Y.dim E))) := by sites [h.lies', a.reads.on cV a.on]
  have lD : (q.ρ.act S).right α ≤ (σ.jets Y v E).right α ⊓ (sub p.Q).pow _ := by grw [← wide_eq, wide_ball, iS]
  have iD := lD.trans (inf_le_of_left_le (jets_le_ball v E))
  replace oD : Lies p.R.sites ((q.ρ.act S).right α) := Class.right _ oD
  change dep θ ((q.ρ.act S).right α) ((q.ρ.act W).right α ⊔ _) + μ * dep θ ((q.ρ.act S).right α) _ ≤ _
  generalize (N ⊔ (sub (value Y A)).pow α).left (Fin (Y.dim E)) = 𝒦, (q.ρ.act S).right α = D at x y z few oK lD iD oD ⊢
  have oJ := lies_jets (σ := σ) (Y := Y) v E
  have u₁ := dep_triangle θ₀.le D (Z • D ⊔ 𝒦) ((q.ρ.act W).right α ⊔ 𝒦)
  have u₂ := dep_le_of_le (θ := θ) (M := Z • D ⊔ 𝒦) (N := (q.ρ.act W).right α ⊔ 𝒦) (by gcongr; order) ((smul_le_self iZ).trans iD)
  have u₃ := dep_split (θ := θ) (smul_le_self (Y := D) iZ) ((smul_le_self iZ).trans iD) 𝒦
  have u₄ := dep_via θ₀.le ((smul_le_self iG).trans iD) D 𝒦
  have u₅ := (dep_triangle θ₀.le (G • D) _ 𝒦).trans (add_le_add (dep_smul_le (N := P ⊓ (sub p.Q).pow _) iG iD rG) (dep_mono (smul_le_self iG) le_rfl))
  have u₆ := dep_smul_le (θ := θ) (N := P) (lat_le_ball p.Q) (jets_le_ball (σ := σ) (Y := Y) v E) (fibreRank_lat _).le
  rw [lat_smul, lat_smul] at u₆
  rw [dep_inf_pow oQ (by sites) oK] at u₅
  have := rk_nonneg p.Q
  simp only [Reader.size, q] at x
  linear_combination x + y + z + (Nat.card α : ℝ) * (left + right) + u₁ + u₂ - u₃ + u₄ + u₅ + rk p.Q * few +
    ρ * μ * ((dep_mono lD le_rfl).trans u₆ + rk p.Q * near)

variable (σ) in
def Divides (R L : Set Site) (A : Y.Pt → K.Sub Unit) (v : Width) (E) (θ η : ℝ) (m : ℕ) (Q S : K.Sub Unit) (s c a e : ℝ) {k} (j : Fin k → K.Map Unit (Fin (Y.dim E))) : Prop :=
  ∀ {α : Type} [Fintype α] {U w r H} {N : K.Mod α}, Kernel σ U θ η v w r H N → U ⊆ R → Nat.card α ≤ m →
    (∀ Z, On Lᶜ Z → dep θ (Finset.univ.sup fun i => (wide α (j i)).act (lat Z)) (N.left _) ≤
      c * rk (Y.frame E) * (Y.gauss.mean fun y => dep θ (lat Z) (H y ⊔ (sub (A y)).pow α)) + a) ∧
    dep θ ((σ.jets Y v E).right α ⊓ (sub S).pow _) ((Finset.univ.sup fun i => ((j i).act (lat Q)).right α) ⊔ N.left _) + s * dep θ ((σ.jets Y v E).right α) (N.left _) ≤
      c * dep θ ((σ.jets Y (v + w) E).right Unit) ((sub (value Y A)).left _) + e

theorem Absorbs.divides (b : Absorbs p R A θ γ μ ρ t W) (a : Fam Y V A) (cV : V.Countable) (d : Disjoint (p.R.sites ∪ R) V) (d' : Disjoint p.R.sites R)
    (rA : ∀ y, exc ⊤ (A y) = μ) (θ₀ : 0 < θ) (μ₀ : 0 < μ) (ρ₀ : 0 ≤ ρ) (t₀ : 0 < t) (small : η ≤ t ∧ ρ * η ≤ t) {E B Q L j m} {f : K.Map Unit Unit}
    (oB : On (p.R.sites ∪ R)ᶜ B) (rB : rk B = μ) (gen : (Y.gauss.mean fun y => dep θ (ball 0) (lat B ⊔ sub (A y))) ≤ t * μ) (of : On L f.graph) (sL : p.R.sites ⊆ L)
    (i : f.act (ball 0) ≤ ball 0) (eq : f.act (lat Q) = W) (le : Lin.Map.act j (ball 0) ≤ lat B • lat (divisorCoordinateFunction p E).J)
    (near : dep θ ((((divisorCoordinateFunction p E).ρ.comp f).comp (scalarMap (t * (μ * rk p.Q))) - j).act (ball 0)) ((sub (value Y A)).pow _) ≤ t * (μ * rk p.Q)) :
    Divides σ R L A v E θ η m Q (B ⊓ p.Q) (μ * rk p.Q) (rk p.Q) (μ * rk p.Q * (t * (2 * rk (Y.frame E) + m)))
      (μ * rk p.Q * (rk (Y.frame E) * γ * θ + t * (4 * rk (Y.frame E) + 6 * m + 1))) ![j] := fun {α _ U w r H N} h l card => by
  let q := divisorCoordinateFunction p E
  have oJ : On p.R.sites q.J := q.on_J
  have oQ : On (p.R.sites \ Y.sites) p.Q := q.on_Q
  have sY : Y.sites ⊆ p.R.sites := q.subset
  have dU : Disjoint (p.R.sites ∪ U) V := by sites
  have := rk_nonneg p.Q; have := rk_nonneg (Y.frame E); replace card := (Nat.cast_le (α := ℝ)).2 card
  have basis {P P'} := q.dep_le_basis (P := P) (P' := P') θ₀ h a cV dU (d'.mono_right l) rA (lat_le_ball B) (show Lies (p.R.sites ∪ U)ᶜ _ by sites) (by simp [rB]) gen
  have iρ := q.ρ_le.trans (lat_le_ball _)
  have if' : (q.ρ.comp f).act (ball 0) ≤ ball 0 := by grw [act_comp, i, iρ]
  have ij := le.trans ((smul_le_self (lat_le_ball B)).trans (lat_le_ball q.J))
  have close {M : K.Mod α} (m : M ≤ ball 0) := near_wide θ₀.le (by positivity) if' ij m near
  replace le : (j.act (ball 0)).right α ≤ lat B • (lat q.J).right α := by rw [smul_right_eq]; exact right_mono le
  have lK : ((sub (value Y A)).pow _).right α ≤ (N ⊔ (sub (value Y A)).pow α).left (Fin (Y.dim E)) := by grw [← le_sup_right]; intro x; simp +contextual
  simp only [Finset.univ_unique, Finset.sup_singleton, Matrix.cons_val_fin_one]
  constructor
  · intro Z oZ
    have x := basis (P := (wide α j).act (lat Z)) (by grw [lat_le_ball Z, wide_ball, le]) bot_le
    have y := dep_via θ₀.le (M' := (wide α (q.ρ.comp f)).act (lat Z)) (by grw [lat_le_ball, wide_ball, if', ball_right]) ((wide α j).act (lat Z))
      ((N ⊔ (sub (value Y A)).pow α).left _)
    have z := (dep_mono le_rfl (sup_le_sup_left lK _)).trans (close (lat_le_ball Z)).1
    have := a.on; have := h.lies
    have k : (wide α (q.ρ.comp f)).act (lat Z) ≤ lat Z ⊡ lat q.J := by
      grw [show wide α (q.ρ.comp f) = (wide α q.ρ).comp (diag α f) by ext; simp [wide, diag_apply], act_comp, diag_le_self (U := Lᶜ) i (by simpa),
        act_wide (U := p.R.sites) q.on_ρ]
      exact product_mono_right q.ρ_le (by sites [Lies.act (lies_ball p.R.sites 0) q.on_ρ]) (by sites)
    replace k := (dep_mono k le_rfl).trans_eq (q.dep_product θ₀ (h.weighs.sup (a.reads.pow (ι := α)).weighs) (lat_le_ball Z)
      (show ∀ y, Lies p.R.sitesᶜ _ by sites) (show Lies p.R.sitesᶜ _ by sites))
    simp only [Lax.map_pow, bot_sup_eq, Reader.size, q] at k x y z
    linear_combination x + y + z + k + μ * rk p.Q * (t * card + rk (Y.frame E) * small.1)
  have x := b.dep_le h a cV l dU (d'.mono_right l) rA θ₀ μ₀ ρ₀ E
  have oD := lies_jets (σ := σ) (Y := Y) v E; have oS := Lies.act b.lies.1 (show On p.R.sites _ from q.on_ρ)
  have lD : (q.ρ.act b.S).right α ≤ (σ.jets Y v E).right α ⊓ (sub p.Q).pow _ := by grw [← wide_eq, wide_ball, b.le.1]
  have iD := inf_le_of_left_le (b := (sub p.Q).pow _) (jets_le_ball (σ := σ) (Y := Y) (ι := α) v E)
  have y : dep θ ((σ.jets Y v E).right α ⊓ (sub p.Q).pow _) ((q.ρ.act b.S).right α) ≤ Nat.card α * (t * rk p.Q) := by
    grw [← wide_eq, wide_ball, dep_right, dep_act_le iρ le_rfl le_rfl, b.full]
  have u₁ := basis (P := lat B • ((σ.jets Y v E).right α ⊓ (sub p.Q).pow _)) (P' := (j.act (lat Q)).right α)
    (smul_le_right (by rw [← wide_eq]; exact q.jet_le le_rfl)) (by grw [lat_le_ball Q, le])
  have u₂ := dep_smul_le (θ := θ) (N := (q.ρ.act b.S).right α) (lat_le_ball B) iD ((fibreRank_lat B).trans rB).le
  have u₃ := (dep_mono le_rfl (sup_le_sup_left lK _)).trans (close (M := (lat Q).pow α) (by grw [lat_le_ball, ball_pow])).2
  have u₄ := dep_triangle θ₀.le ((σ.jets Y v E).right α ⊓ (sub p.Q).pow _) ((q.ρ.act b.S).right α) (N.left _)
  rw [wide_pow, wide_pow, act_comp, eq] at u₃
  rw [dep_inf_pow (N := N.left _) oQ (by sites) (by sites [h.lies'])] at u₄
  replace u₂ := (dep_mono le_rfl (smul_le_self (lat_le_ball B))).trans u₂
  rw [lat_smul, inf_assoc, ← pow_inf, ← Hom.map_inf, inf_comm p.Q] at u₁ u₂
  generalize (N ⊔ (sub (value Y A)).pow α).left (Fin (Y.dim E)) = 𝒦 at x u₁ u₃
  have u₅ := (dep_triangle θ₀.le _ _ ((j.act (lat Q)).right α ⊔ 𝒦)).trans <| add_le_add u₂ <| (dep_triangle θ₀.le _ ((q.ρ.act W).right α ⊔ 𝒦) _).trans <|
    add_le_add le_rfl <| (dep_le_of_le (sup_le_sup_left (by order) _) (by grw [← eq, lat_le_ball, i, iρ, ball_right])).trans u₃
  simp only [Reader.size, q] at u₁ u₄ u₅ y
  linear_combination x + u₁ + u₅ + μ * (u₄ + 2 * y) + μ * rk p.Q * (6 * t * card + small.2 + 2 * rk (Y.frame E) * small.1)

end SteinbergForms.Canonical.PairedFactors

import Gln.GaussianModel.Foundations.Moduli.Germ.Convergence.Basic
import Gln.GaussianModel.Foundations.Moduli.Germ.Convergence.Packing
import Gln.GaussianModel.Foundations.Moduli.Regular.Defs

noncomputable section
namespace GaussianFoundations.Moduli.Germ
open Lin.Sub Set Rules
open Sheaf (sheaf)
variable {L : Lin} [World L] [Sheaves L] [Places L] (c : SmoothCurve L) {k k' : ℕ} {S : Set Site}

theorem pack_Γ {ι : Type} [Finite ι] {Φ : L.Sub (ι ⊕ Unit)} {B : L.Sub ι} (h : IsPacking Φ) (m : c.C Φ) (o : On c.σ.sitesᶜ Φ) (a : c.Alg B)
    (b : Bdl B) (o' : On c.σ.sitesᶜ B) : pack (packAlong _ Φ) (c.σ.Γ k (sheaf B)) = (c.σ.Γ k (sheaf (pack Φ B))).reindex (.prodPUnit _) := by
  have Γ {κ : Type} [Finite κ] (f : Mat _ κ) {B : L.Sub κ} (a : c.Alg B) (b : Bdl B) (o' : On c.σ.sitesᶜ B) :
      c.σ.Γ k (sheaf (B.comap f ⊓ Φ)) = (c.σ.Γ k (sheaf B)).comap (f.right _) ⊓ Φ.right _ := by
    have d := c.σ.dom_sheaf (c.reg_of_alg a) o'
    rw [Sheaf.sheaf_inf (Class.comap _ b) (c.C.bundle_of_constant m), Sheaf.sheaf_comap _ b, c.σ.Γ_inf_const (Class.comap _ d) m o, c.σ.Γ_comap _ _ d]
  have e : B.comap .fst ⊓ Φ = (pack Φ B).comap .snd ⊓ Φ := Lin.Sub.ext fun x => and_congr_left fun (m : x ∈ Φ) => by
    simpa using (h.packs.mem_pack_iff (X := B) (x := fun i => x (.inl i)) (y := fun i => x (.inr i)) (by convert m; ext (_ | _) <;> rfl)).symm
  have e := congrArg (fun X => c.σ.Γ k (sheaf X)) e
  rw [Γ _ a b o', Γ _ (Class.pack _ (c.alg_of_const m) a) (Class.pack _ (c.C.bundle_of_constant m) b) (Class.pack _ o o')] at e
  refine (h.along _).pack_eq fun x y m => ?_
  rw [mem_packAlong] at m
  simpa [m] using SetLike.ext_iff.1 e fun p => Sum.elim (fun i => x (p.1, i)) (fun _ => y p.1) p.2

structure Placed (k : ℕ) (S : Set Site) where
  (F G : Rules.Factor c.square)
  J : L.Sub (Fin k × Fin k) → L.Sub Unit
  leg : c.IsLeg F ∧ c.IsLeg G
  width : F.width = k ∧ G.width = k
  sub : F.sites ⊆ S ∧ G.sites ⊆ S
  disjoint : Disjoint F.sites G.sites
  inf (X Y) : J (X ⊓ Y) = J X ⊓ J Y
  sup {X Y} : c.OnLegs X → c.OnLegs Y → J (X ⊔ Y) = J X ⊔ J Y
  mem {X} : c.OnLegs X → c.Alg (J X) ∧ On S (J X)
  left (φ) : J ((c.K k φ).left _) = F.K φ
  right (φ) : J ((perm c.second (c.K k φ)).right _) = G.K φ
  diagonal {φ} : Bdl (c.K k φ) → J (c.σ.Γ k (sheaf (perm c.second (c.K k φ)))) = F.Γ (G.K φ)

variable {c} in
def Placed.copy (P : Placed c k S) (g : Equiv.Perm Site) {T} (l : g '' S ⊆ T) : Placed c k T where
  F := P.F.copy g
  G := P.G.copy g
  J X := perm g (P.J X)
  leg := ⟨P.leg.1.copy g, P.leg.2.copy g⟩
  width := P.width
  sub := ⟨(image_mono P.sub.1).trans l, (image_mono P.sub.2).trans l⟩
  disjoint := disjoint_image_of_injective g.injective P.disjoint
  inf := by simp [P.inf]
  sup h h' := by simp [P.sup h h']
  mem h := ⟨c.alg_perm.2 (P.mem h).1, On.mono (On.image (P.mem h).2 g) l⟩
  left φ := congrArg (perm g ·) (P.left φ)
  right φ := congrArg (perm g ·) (P.right φ)
  diagonal b := by rw [P.diagonal b, (P.G.copy_spec g).K, (P.F.copy_spec g).Γ]

theorem exists_placed (p : 0 < k) : ∃ (S : Set Site) (P : Placed c k S) (Φ : _), S.Countable ∧ c.twoSites ⊆ S ∧ P.J = pack Φ ∧ IsPacking Φ ∧ c.C Φ ∧
    On S Φ ∧ On c.twoSitesᶜ Φ := by
  obtain ⟨f, rfl, d⟩ := exists_frame c.toCurve p c.countable_twoSites
  obtain ⟨⟨_, Φ', S', p', m', n', o', d'⟩, rfl : _ = f.k, D : Disjoint S' _⟩ := exists_frame c.toCurve p (f.factor.countable.preimage c.second.injective)
  let G := (Frame.factor ⟨_, Φ', S', p', m', n', o', d'⟩).copy c.second
  have K φ : G.K φ = pack (perm c.second Φ') (perm c.second (c.K f.k φ)) := Hom.map_pack _
  have D : Disjoint f.sites G.sites := by
    refine Disjoint.mono_right (image_union ..).le (disjoint_union_right.2 ⟨?_, (disjoint_image_left.2 D).symm⟩)
    exact disjoint_union_left.2 ⟨c.disjoint_second, d.mono_right subset_union_right⟩
  have on₂ : On G.sites (perm c.second Φ') := On.image (On.inr o') _
  have off₂ := On.mono (On.compl on₂ D) f.sub_σ
  have p₂ := p'.perm c.second
  obtain ⟨Φ, h, m, e⟩ := exists_product f.packing p₂ (On.indep (On.inr f.on) on₂ D)
  have sub : c.twoSites ⊆ f.sites ∪ G.sites := union_subset_union subset_union_left (image_mono subset_union_left)
  have const := m c.C.toClass f.const (c.const_perm.2 m')
  have o : On (f.sites ∪ G.sites) Φ := m _ (On.inl (On.inr f.on)) (On.inr on₂)
  have off : On c.twoSitesᶜ Φ := m _ (On.compl f.on d.symm) <| by
    rw [SmoothCurve.twoSites, compl_union]
    exact On.inter off₂ (On.compl (On.image o' _) (disjoint_image_of_injective c.second.injective d'.symm))
  refine ⟨_, ⟨f.factor, G, pack Φ, ⟨c.isLeg_factor _, (c.isLeg_factor _).copy _⟩, ⟨rfl, rfl⟩, ⟨subset_union_left, subset_union_right⟩, D, h.packs.pack_inf,
    fun a b => h.packs.pack_sup (Indep.base ⟨_, a.2, off⟩) (Indep.base ⟨_, b.2, off⟩),
    fun a => ⟨Class.pack _ (c.alg_of_const const) a.1, Class.pack _ o (On.mono a.2 sub)⟩, fun φ => ?_, fun φ => ?_, fun {φ} b => ?_⟩,
    Φ, f.factor.countable.union G.countable, sub, rfl, h, const, o, off⟩
  · rw [e, p₂.pack_left ⟨_, c.on_K .., off₂⟩]; rfl
  · rw [e, p₂.pack_right, ← K, f.packing.packs.pack_pow (On.indep (On.inr f.on) (G.on_K φ) D), pow_unit]
  · have b := Invariant.bdl_perm c.second b
    rw [e, pack_Γ c p₂ (c.const_perm.2 m') off₂ (c.onLegs_second ..).1 b (On.compl (On.image (c.on_K ..) _) c.disjoint_second), ← K]
    exact (f.Γ_eq ⟨⟨G.reg_K φ, On.compl (G.on_K φ) D⟩, K φ ▸ Class.pack _ (c.C.bundle_of_constant (c.const_perm.2 m')) b⟩ le_rfl rfl).symm

theorem exists_four (p : 0 < k) (p' : 0 < k') : ∃ (S : Set Site) (P : Placed c k S) (P' : Placed c k' Sᶜ),
    ∀ {Ω : Lin} [Tensor Ω] [Complete Ω] (x : c.Valued Ω) {ε} {V : Slabs (L.Sub (Fin k × Fin k))} {V' : Slabs (L.Sub (Fin k' × Fin k'))},
      V.All (c.OnLegs ·) → V'.All (c.OnLegs ·) → (V.map (x ·) 1).rough.Valid → (V'.map (x ·) 1).rough.Valid →
      (V.map (fun X => x (P.J X)) (k ^ 2 : ℝ)⁻¹).Close (V'.map (fun X => x (P'.J X)) (k' ^ 2 : ℝ)⁻¹) ε →
      (V.map (x ·) 1).rough.Close ε (V'.map (x ·) 1).rough := by
  obtain ⟨S, P, Φ, n, sub, e, h, m, o, off⟩ := exists_placed c p
  obtain ⟨S', P', Φ', n', sub', e', h', m', o', off'⟩ := exists_placed c p'
  obtain ⟨g, d⟩ := Site.exists_disjoint n' n
  refine ⟨S, P, P'.copy g d.subset_compl_left, fun x ε V V' a a' v v' C => (Rough.close_perm_right (g := g)).1 ?_⟩
  have v' := v'.map (f := (perm g ·)) fun _ _ => Lax.mono _
  rw [← Slabs.rough_perm] at v' ⊢
  refine close_of_packed₂ (V' := (V'.map (x ·) 1).map (perm g ·) 1) (x.isPacking m h) ((x.isPacking m' h').perm g) (x.on (x.le m) o)
    (On.compl (On.image (x.on (x.le m') o') g) d) (a.map fun X k => ⟨x.on k.1 (On.mono k.2 sub), x.indep k.1 (x.le m) ⟨_, k.2, off⟩⟩)
    (a'.imp (Q := fun X => On Sᶜ (perm g (x X)) ∧ Indep (perm g (x X)) (perm g (x Φ'))) fun X k =>
      ⟨On.compl (On.image (x.on k.1 (On.mono k.2 sub')) g) d, (x.indep k.1 (x.le m') ⟨_, k.2, off'⟩).perm g⟩) v v' ?_
  simp only [Slabs.map_map]
  convert C using 1
  · exact a.map_congr (fun X k => by rw [e, x.map_pack m h k.1 ⟨_, k.2, off⟩]) (by simp [sq])
  · refine a'.map_congr (fun X k => .trans ?_ (x.map_perm g (P'.mem k).1).symm) (by simp [sq])
    rw [e', x.map_pack m' h' k.1 ⟨_, k.2, off'⟩, Hom.map_pack]

end GaussianFoundations.Moduli.Germ

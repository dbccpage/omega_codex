import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Cells.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankAgreement.DisjointSites
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankAgreement.TameField
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Rank.ChartedSubmodule

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms RamanujanBound Ram Grand Grand.Variety Filter Topology Products Products.Rough Prime.Yoneda Prime.Hulls
open Grand.Limit (Divisors IsConvex)
open Free (act)
open Model.Over (Flat steady_mem)
open Prime.Strong (Shuts)
open Matrix (replicateCol blockDiagonal')
open scoped Matrix
open Prime.Strong (splits_top)

variable {P F Ω' C₀ α β γ : Type} [OpField F] [OpField Ω'] [OpField C₀] [Divisors P] [Fintype α] [Fintype β] [Fintype γ] {d : ℕ} [NeZero d] {X : Summit.Model P d} {Y : X.Over}
  {H : (convex P).Convex} {J J₀ : Site ↪ Site} {a b o : Deg H} {E : Y.Sheaf H} {L : Flat fun _ => E.M} [Consts Y.C F] [Serves Y.C F] {S : Exchange Y.C F} {T : NearSectionPair H S} {φ : F →ₒ Ω'}
  {Γ : Plane S φ T.reserved} {B : Prime.Ground} {A A' : B.Tame tripleUltrafilter} {N : Sites T A} {k : Deg H → ℕ} {R : ∀ a : Deg H, IsConvex a.1 → N.Row L (a + o) (k a)}
  {Φ : Up Γ.E →+* UltraPower B.E tripleUltrafilter} {j : C₀ →+* Up Γ.E} {e : C₀ →+* UltraPower B.E tripleUltrafilter} {Q : Prime.Inner Y H A} {Θ : Prime.Strong.Acts N.splits.ring Y Q.n}
  {W : GrMod (Y.all.deg H) (ModuleCat.{0} C₀ᵐᵒᵖ)} {M : GrMod (Y.all.deg H) (ModuleCat.{0} (UltraPower B.E tripleUltrafilter)ᵐᵒᵖ)}

theorem img_mul_closure {x : Matrix α β F} {N} (h : Mx.img x = Rk.closure N) (m : Matrix γ α F) : Mx.img (m * x) = Rk.closure (N.map (Mx.lin m)) := by
  obtain ⟨p, -, e⟩ := exists_img (N.map (Mx.lin m))
  have key (D) : D ᵥ* (m * x) = 0 ↔ D ᵥ* p = 0 := by
    rw [← Matrix.vecMul_vecMul, ← img_le_perp, ← img_le_perp, h, e, closure_le_perp, closure_le_perp, Submodule.map_le_iff_le_comap]
    exact forall₂_congr fun v _ => mem_perp.trans ((Matrix.dotProduct_mulVec D m v).symm.congr_left.trans mem_perp.symm)
  exact e ▸ le_antisymm (le_img fun D z => img_le_perp.2 ((key D).2 z)) (le_img fun D z => img_le_perp.2 ((key D).1 z))

theorem img_map_eq (f : C₀ →+* F) {x : Matrix α β C₀} {y : Matrix α γ C₀} (h : Mx.img x = Mx.img y) : Mx.img (x.map f) = Mx.img (y.map f) := (img_map_le f h.le).antisymm (img_map_le f h.ge)

omit [NeZero d] in
theorem holds_of {V : Y.Mod H} {L : Flat fun _ => V} {R : ∀ a : Deg H, IsConvex a.1 → N.Row L (a + o) (k a)}
    (bounds : Γ.Bounds j) (clears : T.Clears) (comp : ∀ z, Φ (Prime.Yoneda.up Γ.j z) = N.Φ z) (within : N.Within A') (le : ∀ x, ∃ y, Φ (j y) = A'.ι x) : Sites.Holds Γ R j :=
  ⟨bounds, clears, ⟨Φ, comp⟩, fun {a b s} m r c => by
    obtain ⟨x, e⟩ := Link.tame_mat (N := within.link) (R a m.1).1.1 (R b m.2).1.1 ((m.isFree T o).maps V) (R a m.1).generates (R b m.2).generates r.2 c.2
    exact (le x).imp fun y k => (AddMonoidHomClass.isometry_of_norm Φ (norm_hom Φ)).injective
      ((k.trans e).trans ((comp _).trans (congrArg N.Φ (congrFun₂ (NearSectionPair.sec_eq _ _ (m.isFree T o)) r.2 c.2))).symm)⟩

variable (R Φ j e Q Θ J₀) in
structure Likeness extends (Sites.inner R).Iso Q where
  comp (z) : Φ (Prime.Yoneda.up Γ.j z) = N.Φ z
  val (z) : Φ (j z) = e z
  same {a b : Deg H} {s} : IsConvex a.1 → IsConvex b.1 → s ∈ Y.all.sec ↑(b - a) → Q.acts N.splits J₀ a b s = Θ a b s
  mem {a : Deg H} : IsConvex a.1 → ∀ r c, A.ι (inv.app a r c) ∈ e.range
  mem' {a : Deg H} : IsConvex a.1 → ∀ r c, A.ι (hom.app a r c) ∈ e.range

namespace Likeness
variable (ℓ : Likeness (R := R) (Φ := Φ) (j := j) (e := e) (Q := Q) (Θ := Θ) (J₀ := J₀)) (base : Prime.Strong.Base Θ W e) {Z : Summit.Generic.Part W}

def acts : Θ.Iso ((Sites.inner R).acts N.splits J₀) := (ℓ.1.acts N.splits J₀).congr ℓ.same

def low (p : IsConvex a.1) : Matrix (Fin (k a)) (Fin (Q.n a)) C₀ := .of (ℓ.mem p · · |>.choose)

omit [NeZero d] in
theorem map_low (p : IsConvex a.1) : (ℓ.low p).map e = (ℓ.inv.app a).map A.ι := Matrix.ext (ℓ.mem p · · |>.choose_spec)

omit [NeZero d] in
theorem step {s v w} (m : Prime.Joins a b s) (h : e ∘ w = Q.farMat a b s *ᵥ e ∘ v) : j ∘ (ℓ.low m.2 *ᵥ w) = Γ.lift ((R a m.1).mat (R b m.2) s) *ᵥ j ∘ (ℓ.low m.1 *ᵥ v) := by
  have up {a : Deg H} (p : IsConvex a.1) (v) : Φ ∘ j ∘ (ℓ.low p *ᵥ v) = (ℓ.inv.app a).map A.ι *ᵥ e ∘ v := funext fun _ => (ℓ.val _).trans ((e.map_mulVec ..).trans (by rw [map_low]))
  refine funext fun r => (AddMonoidHomClass.isometry_of_norm Φ (norm_hom Φ)).injective ((congrFun (up m.2 w) r).trans (.trans (congrFun ?_ r) (Φ.map_mulVec ..).symm))
  rw [up, h, show (Γ.lift _).map Φ = (Sites.inner R).farMat a b s from (Matrix.ext fun _ _ => ℓ.comp _).trans (Sites.ι_act R m).symm, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    ← Matrix.map_mul, ← Matrix.map_mul, ℓ.inv.comm m]

include ℓ in
omit [NeZero d] in
theorem scalar {z : Subring.center Y.Ring} (p : IsConvex a.1) (q : IsConvex b.1) (m : z.1 ∈ Y.all.sec ↑(b - a)) (v) :
    e ∘ base.I.ι q ((W.act a b (Y.all.of (b - a) z)).hom v) = Q.farMat a b (fun _ => z) *ᵥ e ∘ base.I.ι p v := by
  rw [base.I.comm p q (Tests.Filtration.of_mem ..), Tests.Filtration.value_of m]
  refine funext fun r => (e.map_mulVec ..).trans (congrArg (fun x => (x *ᵥ e ∘ base.I.ι p v) r) ((base.eq p q m).trans ?_))
  rw [← ℓ.same p q m, Prime.Inner.acts_val ⟨p, q, fun _ => m⟩, Prime.Inner.move_central J₀ z.2]

def coords : Coords Γ R j W where
  ι p := Mx.lin (ℓ.low p) ∘ₗ base.I.ι p
  inj {a} p v w h := base.I.inj p <| (AddMonoidHomClass.isometry_of_norm e (norm_hom e)).injective.comp_left <| by
    have back (v) : e ∘ base.I.ι p v = (ℓ.hom.app a).map A.ι *ᵥ e ∘ (ℓ.low p *ᵥ base.I.ι p v) := by
      rw [show e ∘ (ℓ.low p *ᵥ _) = _ from funext (e.map_mulVec _ _), map_low, Matrix.mulVec_mulVec, ← Matrix.map_mul, ℓ.hom_inv p]
      simpa [Tests.Filtration.of_one, W.act_one] using! ℓ.scalar base (z := 1) p p (Y.all.one (by simp)) v
    exact (back v).trans ((congrArg (_ *ᵥ e ∘ ·) h).trans (back w).symm)
  comm p q _ m v := ℓ.step ⟨p, q, fun _ => m⟩ (ℓ.scalar base p q m v)

theorem keeps (h : ∀ ⦃a b s⦄ (m : Prime.Joins a b s), ∀ v ∈ Z.row a, ∃ w ∈ Z.row b, e ∘ base.I.ι m.2 w = Q.farMat a b (QuaternionForms.move J s) *ᵥ e ∘ base.I.ι m.1 v) : (ℓ.coords base).Keeps J Z :=
  fun _ _ s m _ v k => (h m v k).imp fun _ => .imp_right (ℓ.step ((exists_move_eq J s).elim fun g e => e ▸ Prime.Inner.joins_smul m g))

set_option maxHeartbeats 1600000 in
theorem odd (holds : Sites.Holds Γ R j) (kept : (ℓ.coords base).Keeps J Z) {C : Prime.Strong.Chart Θ N.splits.ring.subtype M} (full : C.IsFull) (f : Prime.Strong.Fresh Θ) {D : Site ↪ Site}
    (move : f.e = moveHom D) (rows : ∀ t ∈ B.rows, D t = t) (off : .range D ⊆ (N.site '' .range J₀)ᶜ) (s : Finset (Deg H)) :
    IsOdd (C.along ℓ.acts) Φ (f.part N.splits.matrices C (base.up C Z)) (kept.sub holds) s := by
  let z {c : Deg H} (p : IsConvex c.1) := (exists_gen ((Z.row c).map ((ℓ.coords base).frame holds p))).choose
  choose V few on using fun c : {c : s // IsConvex c.1.1} => exists_lies (Sum.elim (fun r : _ × _ => charted R Φ c.2 ((z c.2).map j) r.1 r.2)
    fun r : _ × _ => (C.proj N.splits.matrices (base.up C Z) c.2 r.1 r.2).1)
  obtain ⟨g, ext⟩ := Site.exists_extend ((B.countable.mono Set.subset_union_left).union (Set.countable_iUnion few)) D.injective.injOn
  have fix (t) (m : t ∈ B.rows) : g t = t := (ext t (.inl m)).trans (rows t m)
  obtain ⟨γ, eq⟩ := (Sites.inner R).exists_perm fix
  obtain rfl : γ.viaEmbedding N.site = g := Equiv.ext fun t => (em (t ∈ Set.range N.site)).elim (by rintro ⟨t, rfl⟩; exact (γ.viaEmbedding_apply ..).trans (eq t).symm)
    fun no => (γ.viaEmbedding_apply_of_notMem _ t no).trans (fix t (not_not.1 (mt (N.range_site.ge ·) no))).symm
  refine ⟨γ, fun c m p => ⟨(z p).map j, rfl, ?_⟩⟩
  have agree {x} (l : Lies (V ⟨⟨c, m⟩, p⟩) x) : f.e x = (Sites.inner R).turn γ x := move ▸ move_eq D l fun t k => ext t (.inr (Set.mem_iUnion_of_mem _ k))
  refine ⟨?_, fun r l => by
    rw [← agree (x := charted R Φ p _ r l) ((on ⟨⟨c, m⟩, p⟩).apply (.inl (r, l))), move]; exact (lies_move D (Nominal.lies _)).mono ((Set.image_subset_range ..).trans off)⟩
  obtain ⟨⟨idem, low⟩, -, high⟩ := And.intro (base.I.proj_spec splits_top Z p) (C.proj_spec N.splits.matrices (base.up C Z) p)
  have first : Mx.img (charted R Φ p ((z p).map j)) = Mx.img ((ℓ.inv.app c).map A.ι * (base.I.proj splits_top Z p).map (e.comp (Subring.subtype ⊤))) := by
    choose u val using fun r l => holds.bounds.const ((R c p).U r l)
    let U : Matrix (Fin (k c)) (Σ _ : Unit, Fin (k c)) C₀ := .of fun r l => u r l.2
    refine .trans (congrArg _ (Matrix.ext fun r l => ?_)) ((img_map_eq e ((img_mul_closure (exists_gen _).choose_spec U).trans (.trans (congrArg _ ?_)
      (img_mul_closure low (ℓ.low p)).symm)) (x := U * z p)).trans (by rw [Matrix.map_mul, map_low]; rfl))
    · simp only [charted, Matrix.map_apply, Matrix.mul_apply, Fintype.sum_sigma, Fintype.sum_unique, map_sum, map_mul, ← ℓ.val, U, Matrix.of_apply, val, ℓ.comp]; rfl
    simp only [← Submodule.map_comp]
    refine congrArg (Submodule.map · _) (LinearMap.ext fun v => funext fun r => (AddMonoidHomClass.isometry_of_norm j (norm_hom j)).injective ?_)
    have one := (ℓ.coords base).comm p p (z := 1) (Y.all.one (by simp)) v
    rw [sub_self, show Y.all.of (0 : Deg H) (1 : Subring.center Y.Ring).1 = 1 from Tests.Filtration.of_one, W.act_one, show (R c p).mat (R c p) (fun _ => (1 : Subring.center Y.Ring).1) = _ from Sites.Row.mat_one _] at one
    replace one : j ∘ (ℓ.coords base).ι p v = Γ.lift ((R c p).U.map (emb _ _)) *ᵥ Γ.lift ((R c p).V.map (emb _ _)) *ᵥ j ∘ (ℓ.coords base).ι p v := by
      rw [show j ∘ (ℓ.coords base).ι p v = _ from one, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      simp only [Plane.lift, ← Matrix.map_mul]
      rw [show (R c p).U * (R c p).V * ((R c p).U * (R c p).P * (R c p).V) = (R c p).U * ((R c p).V * (R c p).U * (R c p).P) * (R c p).V by simp only [mul_assoc], (R c p).inv,
        (R c p).1.1.idem]
    replace one := congrFun one r
    refine (j.map_mulVec U ((ℓ.coords base).frame holds p v) r).trans (.trans ?_ one.symm)
    rw [Matrix.mulVec, dotProduct, Fintype.sum_sigma, Fintype.sum_unique, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun l _ => congrArg₂ _ (val r l) ((ℓ.coords base).frame_apply holds p v ⟨(), l⟩)
  have second : Mx.img ((base.I.proj splits_top Z p).map (e.comp (Subring.subtype ⊤))) = Mx.img ((C.proj N.splits.matrices (base.up C Z) p).map N.splits.ring.subtype) := by
    have sq := (Matrix.map_mul (f := e.comp (Subring.subtype ⊤))).symm.trans (congrArg (Matrix.map · _) idem)
    rw [high, show (base.up C Z).row c = (Mx.img _).comap (C.ι p) from SetLike.ext fun v => (base.mem_up C p v).trans (mem_proj sq).symm, Submodule.map_comap_eq_self]
    · exact le_antisymm (Rk.le_closure _) (le_img fun _ z => closure_le_perp.2 (img_le_perp.2 z))
    rintro _ ⟨v, rfl⟩
    change _ *ᵥ v ∈ _
    rw [base.I.one_proj, Matrix.map_mul, ← Matrix.mulVec_mulVec]; exact base.isFull full p _
  have third : Mx.img (((C.proj N.splits.matrices (base.up C Z) p).map f.hom).map N.splits.ring.subtype) = Rk.closure (((f.part N.splits.matrices C (base.up C Z)).row c).map (C.ι p)) :=
    .trans (SetLike.ext fun v => (mem_proj (by rw [← Matrix.map_mul, f.idem])).trans (by
      rw [Prime.Strong.Rep.mem_fixed]; simp [Prime.Strong.power, Matrix.map_sub, Matrix.sub_mulVec, sub_eq_zero, eq_comm, funext_iff])) (f.fixed_eq N.splits.matrices full p)
  rw [Mx.img_mul, second, ← Mx.img_mul] at first
  refine (img_map_eq _ first).trans (.trans (congrArg _ (Matrix.map_mul.trans (congrArg₂ _ (Matrix.ext fun r l => (A.ι.lies_iff.2 (ℓ.inv.isLocal r l p).2).fixed fix)
    (Matrix.ext fun r l => (agree ((on ⟨⟨c, m⟩, p⟩).apply (.inr (r, l)))).symm)))) ((img_mul_closure third ((ℓ.inv.app c).map A.ι)).trans (congrArg _ (Submodule.map_comp ..).symm)))

end Likeness

theorem room_of {D : Site ↪ Site} (off : .range D ⊆ (N.site '' .range J₀)ᶜ) : ¬(Set.range J₀)ᶜ.Countable := fun few =>
  Prime.Inner.range_many D (((B.countable.mono Set.subset_union_left).union (few.image N.site)).mono fun _ m => or_iff_not_imp_left.2 fun no =>
    (N.range_site.ge no).imp fun t e => ⟨fun k => off m ⟨t, k, e⟩, e⟩)

end FormsAsCovers.Summit.Fibres.Finer.FibreRefinement

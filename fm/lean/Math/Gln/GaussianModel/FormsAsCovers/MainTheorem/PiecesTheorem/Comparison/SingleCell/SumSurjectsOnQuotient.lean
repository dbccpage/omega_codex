import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.SingleCell.DensityOnQuotient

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
open Summit.Generic (Scale)
variable {P F Ω' ι : Type} [OpField F] [OpField Ω'] [Divisors P] [Fintype ι] [DecidableEq ι] {d n : ℕ} [NeZero d] [NeZero n] {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex}
  {a b o : Deg H} [Consts Y.C F] [Serves Y.C F] {S : Exchange Y.C F} {T : NearSectionPair H S} {φ : F →ₒ Ω'} (Γ : Plane S φ T.reserved) {B : Prime.Ground} {A : B.Tame tripleUltrafilter} (N : Sites T A)
  {𝓢 : Subring (Up Γ.E)} (loc : 𝓢 →+* N.splits.ring) (A' : B.Tame tripleUltrafilter) (cell : Bool → B.Cell tripleUltrafilter)
variable {Γ N loc} {E : Y.Sheaf H} {L : Flat fun _ => E.M} {k : Deg H → ℕ} {R : ∀ a : Deg H, IsConvex a.1 → N.Row L (a + o) (k a)} {C₀ : Type} [OpField C₀] {j : C₀ →+* Up Γ.E}
  {W : GrMod (Y.all.deg H) (ModuleCat.{0} C₀ᵐᵒᵖ)} {J : Site ↪ Site}
open scoped Matrix
open Model.Over (IsTaut IsRegular)
open Prime.Yoneda (Shifted across)

local notation "𝐞" => Variety.emb (Up (Model.Over.C Y)) (Up F)

variable {M : Y.Mod H} {L' : Flat fun _ => M} {l : ℕ} {A' : B.Tame tripleUltrafilter} {σ : Type} [Fintype σ]

def slotHom (M : Y.Mod H) {u : ι → Deg H} {j₀} (zero : u j₀ = 0) : (Summit.Strong.Defect.twists M u : Y.Mod H) ⟶ M :=
  ⟨fun a => ModuleCat.ofHom ((Shifted.proj M u j₀).app a a), by
    have key {a b a' b' x} (p : a' = a) (q : b' = b) (v : M.obj a') : Model.Over.mul M b' b 1 ((M.act a' b' x).hom v) = (M.act a b x).hom (Model.Over.mul M a' a 1 v) := by
      subst p q; rw [FormsAsCovers.Summit.Prime.Yoneda.Shifted.mul_self, FormsAsCovers.Summit.Prime.Yoneda.Shifted.mul_self]
    have e (a : Deg H) : a + u j₀ = a := by rw [zero, add_zero]
    intros; refine ModuleCat.hom_ext (LinearMap.ext fun v => ?_)
    first | exact key (e _) (e _) (v j₀) | exact (key (e _) (e _) (v j₀)).symm⟩

omit [Fintype ι] in
theorem slotHom_onto {u : ι → Deg H} {j₀} (zero : u j₀ = 0) (a) : Function.Surjective ((slotHom M zero).app a) :=
  have key {a'} (p : a' = a) : Function.Surjective (Model.Over.mul M a' a 1) := by subst p; exact fun v => ⟨v, FormsAsCovers.Summit.Prime.Yoneda.Shifted.mul_self _⟩
  (key (a' := a + u j₀) (by rw [zero, add_zero])).comp (Function.surjective_eval (β := fun j => M.obj (a + u j)) j₀)

variable (Γ N loc A') in
structure IsEmbeddedBoundedField (Φ : Up Γ.E →+* UltraPower B.E tripleUltrafilter) (j : Op A'.L →+* Up Γ.E) : Prop where
  within : N.Within A'
  comp (z) : Φ (Prime.Yoneda.up Γ.j z) = N.Φ z
  val (z) : Φ (j z) = A'.ι z
  bounds : Γ.Bounds j
  ring : IsLocalRing (N := N) loc Φ
  pencils : Γ.HasPencils
  clears : T.Clears

variable (Γ L') in
def Solves (j : Op A'.L →+* Up Γ.E) {V : Y.Mod H} {L₀ : Flat fun _ => V} (R₀ : N.Row L₀ (a + o) l) (g : V ⟶ M) (zeros : (Fin l → Op A.L) → Prop)
    (U : ∀ a, Submodule Y.flat.Cᵐᵒᵖ (L'.mod.obj a)) (ε : ℝ) : Prop := ∃ (k : ℕ) (Q : N.Row L' (a + o) k) (Z : _) (σ : Type) (_ : Fintype σ) (m : Matrix σ (Fin k) (Op A'.L)),
  NearSectionPair.IsMatrix g R₀.1.1 Q.1.1 Z ∧
  (∀ v, zeros v ↔ m.map A'.ι *ᵥ Z.map N.Φ *ᵥ (R₀.V.map 𝐞).map N.Φ *ᵥ (A.ι ∘ v) = 0) ∧ Γ.Nears (fun _ : Unit => Q.1.1) (Sites.family T L' a o U) (cutRow Γ Q (m.map j)) ε

namespace IsEmbeddedBoundedField

variable {Φ} {j : Op A'.L →+* Up Γ.E} (field : IsEmbeddedBoundedField Γ N loc A' Φ j)
include field

theorem holds (R : ∀ a : Deg H, IsConvex a.1 → N.Row L' (a + o) (k a)) : Sites.Holds Γ R j := holds_of field.bounds field.clears field.comp field.within fun z => ⟨z, field.val z⟩

theorem mul_mem {V : Y.Mod H} {L₀ : Flat fun _ => V} {c k} {Q₀ : N.Row L₀ c k} {Q : N.Row L' c l} {f : V ⟶ M} {Z} (mat : NearSectionPair.IsMatrix f Q₀.1.1 Q.1.1 Z) (t : IsTaut V) (t' : IsTaut M)
    {m : Matrix σ (Fin l) (Up Γ.E)} (mem : ∀ r c, m r c ∈ j.range) (r c) : (m * Γ.lift Z : Matrix σ (Fin k) _) r c ∈ j.range := by
  rw [Matrix.mul_apply]
  exact Subring.sum_mem _ fun i _ => Subring.mul_mem _ (mem r i) <| (Prime.Inner.Folding.matrix_within field.within mat t t' Q₀.generates Q.generates i c).imp fun _ e =>
    (AddMonoidHomClass.isometry_of_norm Φ (norm_hom Φ)).injective ((field.val _).trans (e.trans (field.comp _).symm))

theorem nears_slot {w} (g : Shifted E.M M w) {f : E.M ⟶ M} (same : ∀ a, (f.app a).hom = g.app a a) (t : IsTaut E.M) (t' : IsTaut M) (onto : ∀ b, Function.Surjective (f.app b))
    (p : IsConvex a.1) {c} (e : a + o = c) (Q : N.Row L' c l) {m : Matrix σ (Fin l) (Up Γ.E)} (mem : ∀ r c, m r c ∈ j.range) : letI Z := (g.exists_isMatrix (R a p).1.1 Q.1.1).choose
    Q.one * Z = Z ∧ (∀ r c, (m * Γ.lift Z : Matrix σ (Fin (k a)) _) r c ∈ j.range) ∧ ∀ (U : ∀ a, Submodule Y.flat.Cᵐᵒᵖ (L'.mod.obj a)) {ε}, 0 < ε →
      Γ.Nears (fun _ : Unit => Q.1.1) (fun _ => (U _).comap (.proj ())) (cutRow Γ Q m) ε →
        Γ.Nears (fun _ => (R a p).1.1) (Sites.family T L a o fun b => (U b).comap (across L L' f b)) (cutRow Γ (R a p) (m * Γ.lift Z)) (12 * ε) := by
  subst e
  have eq (a) : across L L' f a = g.lim L L' a a := congrArg (fun x : E.M.obj a →ₗ[Y.Cᵐᵒᵖ] M.obj a => (Prime.Yoneda.exists_across L L' fun _ => x).choose) (same a)
  have spec := (g.exists_isMatrix (R a p).1.1 Q.1.1).choose_spec
  have mat : NearSectionPair.IsMatrix f (R a p).1.1 Q.1.1 _ := ⟨spec.one, fun k => spec.out fun v x m => eq _ ▸ k v x m⟩
  exact ⟨NearSectionPair.IsMatrix.one_mul (N := N) (U := (R a p).1) (V := Q.1) mat t t',
    field.mul_mem mat t t' mem, fun U _ pos => nears_cut t t' onto p mat (field.holds R) pos (U := U) (field.mul_mem mat t t' mem)⟩

set_option maxHeartbeats 2400000 in
theorem exists_summed (fits : AllFit (b + o) T) (big : X.IsBig H) (start : IsConvex o.1) {V : Y.Mod H} (taut : IsTaut V) (reg : IsRegular V) {L₀ : Flat fun _ => V} {k₀ : Deg H → ℕ}
    (R₀ : ∀ a : Deg H, IsConvex a.1 → N.Row L₀ (a + o) (k₀ a)) (cb : IsConvex b.1) {u : ι → Deg H} (cv : ∀ j, IsConvex (u j).1) {j₀} (zero : u j₀ = 0) {i : Op A'.L →+* Op A.L}
    (same : ∀ z, A.ι (i z) = A'.ι z) (J) : letI Q := (Sites.inner R₀).twist cb
    ∃ (E : Y.Sheaf H) (L : Flat fun _ => E.M) (k : Deg H → ℕ) (R : ∀ a : Deg H, IsConvex a.1 → N.Row L (a + (b + o)) (k a))
      (ℓ : Likeness (R := R) (Φ := Φ) (j := j) (e := A.ι.toRingHom.comp i) (Q := Q.sum N.splits cv) (Θ := (Q.acts N.splits J).sum u) (J₀ := J)),
      E.IsTidy (CategoryTheory.CategoryStruct.id E.M) ∧ IsTaut E.M ∧ ∀ {M : Y.Mod H} (L' : Flat fun _ => M) (g : V ⟶ M), IsTaut M → (∀ b, Function.Surjective (g.app b)) →
      ∃ f : ∀ a, L.mod.obj a →ₗ[Y.flat.Cᵐᵒᵖ] L'.mod.obj a, (∀ a, Function.Surjective (f a)) ∧
        (∀ {a b : Deg H} {s}, s ∈ Y.wideSec ↑(b - a) → ∀ v, f b (Free.act L a b s v) = Free.act L' a b s (f a v)) ∧
        ∀ {W} (base : Prime.Strong.Base (Q.acts N.splits J) W (A.ι.toRingHom.comp i)), base.I.IsFull → ∀ {Z : Summit.Generic.Part W} {zeros : ∀ a, (Fin (k₀ a) → Op A.L) → Prop},
        (∀ {a : Deg H} (q : IsConvex a.1) v, v ∈ Z.row a ↔ zeros (a + b) (i ∘ base.I.ι q v)) → ∀ {a : Deg H} (p : IsConvex a.1) {U ε}, 0 < ε →
        (∀ c q, c = a + b → Solves Γ L' j (R₀ c q) g (zeros c) U ε) → Γ.Nears (fun _ => (R a p).1.1) (Sites.family T L a (b + o) fun c => (U c).comap (f c))
          ((ℓ.coords (base.sum cv)).row (field.holds R) p (slotPart u j₀ Z)) (144 * ε) := by
  have tight := Prime.isTaut_twists taut u
  have tidy := tight.tidy (Prime.isRegular_twists reg cv)
  obtain ⟨k, ⟨R⟩⟩ := exists_rows (E := tight.sheaf (Prime.isRegular_twists reg cv)) (L := tight.flat big) (o := b + o) N (cb.add start) fun a c => ((fits _ (tight.flat big) tidy).2 a c).2.2
  obtain ⟨ℓ, natural⟩ := exists_likeness (J₀ := J) (e := A.ι.toRingHom.comp i) (D := (· + b)) taut reg R₀ cv (fun _ => rfl) cb R field.within
    (Set.range_subset_iff.2 fun z => ⟨z, same z⟩) field.comp fun z => (field.val z).trans (same z).symm
  refine ⟨_, _, k, R, ℓ, tidy, tight, fun {M} L' g t onto => ⟨fun a => across L₀ L' g a ∘ₗ across (tight.flat big) L₀ (slotHom V zero) a,
    fun a => (mass_across (E := taut.sheaf reg) (L := L₀) (L' := L') taut t (onto a)).1.comp
      (mass_across (E := tight.sheaf (Prime.isRegular_twists reg cv)) (L := tight.flat big) (L' := L₀) tight taut (slotHom_onto zero a)).1,
    fun m v => (congrArg _ (Prime.Yoneda.across_act _ L₀ (slotHom V zero) big tight m v)).trans (Prime.Yoneda.across_act L₀ L' g big taut m _), ?_⟩⟩
  intro W base full Z zeros rows a p U ε pos solves
  have q : IsConvex (a + u j₀ + b).1 := (p.add (cv j₀)).add cb
  obtain ⟨l, Q, Z', _, _, m, mat, iff, near⟩ := solves _ q (by rw [zero, add_zero])
  have mem := field.mul_mem mat taut t (m := m.map j) fun _ _ => ⟨_, rfl⟩
  obtain ⟨fix, bounded, slot⟩ := field.nears_slot (E := tight.sheaf (Prime.isRegular_twists reg cv)) (M := V) (L := tight.flat big) (L' := L₀) (R := R)
    (Shifted.proj V u j₀) (f := slotHom V zero) (fun _ => rfl) tight taut (slotHom_onto zero) p
    (show a + (b + o) = a + u j₀ + b + o by rw [zero, add_zero, add_assoc]) (R₀ _ q) mem
  have row := Likeness.row_slot (Q := (Sites.inner R₀).twist cb) (cv := cv) ℓ base p (field.holds R) full (j₀ := j₀) (R₀ _ q) fix (natural a p j₀ q) (V := Z) bounded fun v =>
    ((rows _ v).trans (iff _)).trans (Eq.congr_left ((Matrix.mulVec_mulVec ..).trans (congrArg (Matrix.mulVec · _) (.trans
      (congrArg₂ _ (Matrix.ext fun _ _ => (field.val _).symm) (Matrix.ext fun _ _ => (field.comp _).symm)) (Matrix.map_mul (L := m.map j) (M := Γ.lift Z') (f := Φ)).symm))))
  exact (congrArg (Γ.Nears _ _ · _) row).mpr ((slot (fun c => (U c).comap (across L₀ L' g c)) (by positivity)
    (nears_cut (E := taut.sheaf reg) (R := R₀) taut t onto q mat (field.holds R₀) pos mem near)).mono (by linarith only))

end IsEmbeddedBoundedField

end FormsAsCovers.Summit.Fibres.Finer.FibreRefinement

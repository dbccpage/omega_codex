import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Boxes.Ranks
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Boxes.Reduction
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Subquotient.GermModule

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
open GaussianFoundations.Laurent QuaternionForms RamanujanBound Ram Grand.Variety Grand.GradedComplexes Filter Topology Products Products.Rough Prime.Yoneda Finset
open Grand.Limit (Divisors IsConvex)
open Free (act)
open Model.Over (steady_mem)
open Model.Over (Flat)
open Transport (Dom IsAmple)
open FormsAsCovers.Summit.Products (xs)

variable {P F Ω α β : Type} [OpField F] [OpField Ω] [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {J : Site ↪ Site} {a b o : Deg H} {E : Y.Sheaf H}
  {L : Flat fun _ => E.M} [Consts Y.C F] [Serves Y.C F] {S : Exchange Y.C F} {T : NearSectionPair H S} {near} {φ : F →ₒ Ω} (Γ : Plane S φ T.reserved) {B : Prime.Ground} {A : B.Tame tripleUltrafilter}
  {R : Subring (Up Γ.E)} {W : Set (Deg H)} [Fintype α] [Fintype β]

namespace Subquotient
variable (Q : Subquotient L J near)

def IsPure : Prop := ∀ ⦃θ z⦄, (∀ V, Γ.Commutes V θ z) → IsUnit z → ∀ c ∈ Q.good, (Q.N (c + T.deg θ)).comap (act L c _ (Prime.Yoneda.up T.ι z)) ≤ Q.N c

def Boxes (N : Link A S.toTwin) (o : Deg H) (q : Query (Y.all.deg H) W) (x : Matrix α β R) : Prop := ∀ ⦃Λ : Type⦄ [OpField Λ] ⦃ρ : R →+* Λ⦄ ⦃proj⦄, N.Reduces Γ (@Reduction.mk _ _ R Λ _ ρ proj) →
  ∀ μ > 0, ∀ ε > 0, ∀ᶠ t : ℝ × ℝ in 𝓝 (μ, 0), ∀ ⦃θ y z⦄, θ.2 = t.1 → Γ.Scalar θ y z → (∀ V, Γ.Commutes V θ z) → Γ.MatchesCellLattice (@Reduction.mk _ _ R Λ _ ρ proj) y θ μ t.2 →
    Q.HasMean o T (Prime.Yoneda.up T.ι z) θ q (μ * Mx.rk (x.map ρ)) ε

end Subquotient

variable {Γ} {N : Sites T A} {k : Deg H → ℕ} {rows : ∀ a : Deg H, IsConvex a.1 → N.Row L (a + o) (k a)} {x : Fin (k a) → Op A.L} (g : Sites.Germ Γ rows x) {U : Set Site}

theorem fresh_entry (count : U.Countable) (off : .range J ⊆ Uᶜ) (b o) (q : Query (Y.all.deg H) W) (j i) :
    (T.room count).Fresh (q.a i + b + o) (q.b j + b + o) (QuaternionForms.move T.free fun _ => mover Y J (entry q i j)) :=
  have m : entry q i j ∈ Y.all.sec ↑(q.b j + b + o - (q.a i + b + o)) := by simp only [add_sub_add_right_eq_sub]; exact (exists_entry q i j).choose_spec.1
  ⟨(exists_move_eq T.free fun _ => mover Y J (entry q i j)).elim fun g e => e ▸ fun _ => Y.hasSwaps.copy g (mover_mem J m),
    (compl_compl (T.free '' Uᶜ)).symm ▸ lies_move T.free (((lies_mover J (entry q i j)).mono off).of fun _ e => funext fun _ => e), left_trans (Y := Y) (entry q i j) ▸ steady_mem (mover_mem _ m)⟩

set_option maxHeartbeats 1600000 in
theorem exists_boxes (pencils : Γ.HasPencils) (clears : T.Clears) (full : ∀ b : Deg H, IsConvex b.1 → T.Full L (b + o)) : ∃ U₀ : Set Site, U₀.Countable ∧
    ∀ U ⊇ U₀, ∀ (count : U.Countable) {J : Site ↪ Site} (off : .range J ⊆ Uᶜ) {near} (Q : Subquotient L (J.trans T.free) near), Q.N = g.span count → Q.K = T.generic ⊥ →
    ((∀ c ∈ Q.good, IsInside (c - o - a)) → Q.IsPure Γ) ∧ ∀ {W : Set (Deg H)} (q : Query (Y.all.deg H) W) {b : Deg H} (cv : ∀ c : W, IsConvex (c.1 + b).1), (∀ c : W, IsInside (c.1 + b - a)) →
      ∀ {β : Type} [Fintype β] {y : Matrix (Σ i, Fin (k (q.a i + b))) β R} {σ : Matrix (Σ j, Fin (k (q.b j + b))) _ R},
        σ.map R.subtype = Γ.lift (NearSectionPair.pushMat (fun i => (rows _ (cv (q.a i))).1.1) (fun j => (rows _ (cv (q.b j))).1.1) (fresh_entry count off b o q · · |>.free.maps E.M)) →
        (∀ ⦃Λ : Type⦄ [OpField Λ] ⦃ρ : R →+* Λ⦄ ⦃proj⦄, N.Reduces Γ (@Reduction.mk _ _ R Λ _ ρ proj) → Mx.rk (y.map ρ) = Mx.rk (y.map R.subtype)) →
        Prime.Yoneda.Close 0 (Mx.img (y.map R.subtype)) (NearSectionPair.Room.hull (rows a g.row).1.1 (fun i => (rows _ (cv (q.a i))).1.1) (Mx.img (.replicateCol Unit (g.z ·.2))) ((T.room count).fresh_id _)) →
        Q.Boxes Γ N.toLink (b + o) q (σ * y) := by
  obtain ⟨V, few, on⟩ := exists_lies g.z
  refine ⟨_, few.preimage T.free.injective, fun U le count J off near Q same torsion => ?_⟩
  have keeps (z : Up Γ.E) (off : Lies (T.free '' Uᶜ) z) : ∀ x ∈ Mx.img (.replicateCol Unit fun r : Σ _ : Unit, _ => g.z r.2), z • x ∈ Mx.img (.replicateCol Unit fun r : Σ _ : Unit, _ => g.z r.2) := by
    rintro _ ⟨y, rfl⟩
    exact ⟨z • y, funext fun r => by
      simpa [Matrix.mulVec, dotProduct] using ((on.apply r.2).apart off (Set.disjoint_image_right.2 (disjoint_compl_right.mono_left le))).commute.left_comm _⟩
  have above {c} (m : IsInside (c - a)) : T.Above (a + o) (c + o) := IsInside.above (by rwa [add_sub_add_right_eq_sub])
  refine ⟨fun good θ z comm unit c m => ?_, fun q b cv inside β _ y σ val rank spans Λ _ ρ proj red μ μ0 ε ε0 => ?_⟩
  · obtain ⟨c, rfl⟩ : ∃ e, e + o = c := ⟨_, sub_add_cancel ..⟩
    replace m := add_sub_cancel_right c o ▸ good _ m
    have := (pencils.hasGenericLength_span clears count N.toLink g.same g.stable keeps (above m) (full c (sub_add_cancel c a ▸ m.isConvex.add g.row)).1).pure pencils clears N.order (comm ∅).nonneg
      (comm ∅).poly (comm ∅).lies unit (g.stable.keeps (comm _)).preserves le_rfl (zero_add θ)
    rw [map_zero, add_zero] at this; exact same ▸ this.le
  cases isEmpty_or_nonempty (Fin q.n)
  · refine .of_forall fun _ θ _ z _ _ _ _ b lt => .of_forall fun n => (eventually_ge_atTop 0).mono fun p pos => ?_
    have : Mx.rk ((σ * y).map ρ) = 0 := (Mx.rk_nonneg _).antisymm' ((Mx.rk_le_rows _).trans (by simp))
    simpa [-Matrix.map_mul, this, Subquotient.boxRank, Products.relLength_eq_zero_of_le (Subsingleton.le ..)] using mul_nonneg (ε0.trans lt).le (mul_nonneg n.cast_nonneg pos)
  refine (pencils.mean clears count N.toLink g.same g.stable keeps (fun i => (rows _ (cv (q.a i))).1) (fun j => (rows _ (cv (q.b j))).1) (fun _ => ⟨above (inside _), full _ (cv _)⟩)
    (fun _ => full _ (cv _)) (fresh_entry count off b o q) red val (rank red) spans μ0 ε0).mono fun t all θ _ z e scalar comm ties => ?_
  refine (congrArg (fun f : ℝ × ℝ → ℝ => Mean θ (fun v => |f v - μ * Mx.rk ((σ * y).map ρ) * v.1|) ε) (funext fun v => ?_)).mp (all e scalar (comm _) ties)
  simp only [← add_assoc]
  refine congrArg₂ xs (congrArg₂ Submodule.map (LinearMap.ext fun w => funext fun j => ?_) (by rw [same]; rfl)) ((pi_sup_range ..).trans (congrArg _ (funext fun j => ?_)))
  · rw [NearSectionPair.push_apply, applied_apply]; exact Finset.sum_congr rfl fun i _ => by rw [(fresh_entry count off b o q j i).lim, left_trans]
  rw [torsion, map_sub, add_sub_assoc]

end FormsAsCovers.Summit.Fibres.Finer.FibreRefinement

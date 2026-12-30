import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankAgreement.KernelRows
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankAgreement.GenericKernel

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Inner.Folding
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Finset Maass Matrix Summit.Prime.Strong Summit.Weak.Cone
open FormsAsCovers.Summit.Prime.Inner.Folding.Term
open GaussianFoundations.TestsBoundedBy (even odd spare)
open Generic (gap koszul)
open scoped ENNReal
local notation "Cvx" => Grand.Limit.IsConvex

variable {P K₁ : Type} [OpField K₁] [Limit.Divisors P] {d N K m : ℕ} [NeZero d] [NeZero N] {𝕏 : Model P d} {𝕐 : 𝕏.Over} {H : (convex P).Convex} {B : Ground} {A : B.Tame tripleUltrafilter}
  {R : Inner 𝕐 H A} {h : B.SplitsAt tripleUltrafilter} {f : 𝕐.C →ₒ B.E} {Θ : Ray 𝕐 H N} [Algebra ℚ (Op A.L)] [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] {c : B.Cell tripleUltrafilter} {T U : Set Site}

variable (R h f Θ) in
structure AdaptedToRay where
  ready : R.IsReady h f Θ
  o : Deg H
  cv : Cvx o.1

namespace AdaptedToRay
variable (S : AdaptedToRay R h f Θ) (O : CellChoice f c)

abbrev weak := O.weak ((S.ready.twist S.cv).weak c) rfl

section
variable (Λ : SheafLayout (B.rows ∪ T) U (R.twist S.cv)) {Z Z' : c.Sub} (u : c.IsSub U Z) (u' : c.IsSub U Z') (le : Z ≤ Z')

theorem gives (m) : ((R.twist S.cv).acts h Λ.J).Gives (Λ.rep (m := m) h u u' le (O.φ m)).ψ (((R.twist S.cv).cone h c m).map (O.φ m)) := fun p q k =>
  Matrix.ext fun i j => congrArg (O.φ m) (Λ.ψ_act h p q k c m i j (congrFun₂ ((R.twist S.cv).gives h Λ.J p q k) i j))

theorem invariant (m) {n} (D E : Matrix (Fin n) (Fin n) h.ring) : letI ρ := Λ.rep (m := m) h u u' le (O.φ m)
    Weak.Invariant (Mx.img ((D.map (freshOf h Λ).hom).map ρ.ψ) ⊓ ρ.fixed (E.map (freshOf h Λ).hom)) := fun t v ⟨x, y⟩ => by
  have odd x : Lies (.range odd) (O.φ m (Λ.ψ h c m (moved h Λ.fresh x))) := odd_into O (Λ.ψ_fresh h c m x ▸ lies_range_odd_oddEmbedding _)
  have keeps {e} {v : Fin n → _} (k : v ∈ power (QuaternionForms.img (O.φ m (od e))) _) : spare t • v ∈ power (QuaternionForms.img (O.φ m (od e))) _ := fun i o =>
    let ⟨w, l⟩ := QuaternionForms.mem_img.1 (k i o); QuaternionForms.mem_img.2 ⟨spare t • w, by rw [Pi.smul_apply, l, smul_mul', (odd_into O (lies_range_odd_oddEmbedding e)).fixed (by simp)]⟩
  refine ⟨Weak.Invariant.img (fun _ _ => odd _) t v x, Strong.Rep.mem_fixed _ |>.2 ⟨keeps y.1, ?_⟩⟩
  rw [spare_mulVec (M := (1 - E.map (freshOf h Λ).hom).map (Λ.rep (m := m) h u u' le (O.φ m)).ψ) fun i j => (congrArg (fun x => Lies _ (O.φ m (Λ.ψ h c m x))) (congrFun₂ ((map_sub (freshOf h Λ).hom.mapMatrix 1 E).trans (congrArg (· - _) (_root_.map_one _))) i j)).mp (odd _)]
  exact keeps y.2

theorem exists_lift {α β : Type} {M : Matrix α β (Op A.L)} (k : ∀ i j, B.IsLocal (A.ι (M i j)) ∧ Lies B.rows (M i j)) :
    ∃ M' : Matrix α β h.ring, M'.map h.ring.subtype = M.map A.ι ∧ M'.map (moved h Λ.first) = M' ∧ M'.map ((O.φ m).comp (Λ.ψ h c m)) = look m R O M :=
  have e i j : moved h Λ.first ⟨_, (k i j).1⟩ = ⟨_, (k i j).1⟩ := Subtype.ext (Λ.first_self (A.ι.lies_iff.2 ((k i j).2.mono fun _ n => .inl (.inl n))))
  ⟨.of fun i j => ⟨_, (k i j).1⟩, rfl, Matrix.ext e, Matrix.ext fun i j => congrArg (O.φ m) <|
    have l := Weak.lies_of_spare (B.countable.mono Set.subset_union_left) fun g f => ((k i j).1.loc_smul (c := c) (m := m) g).symm.trans (congrArg (c.loc m) ((A.ι.lies_iff.2 (k i j).2).fixed f))
    (congrArg (QuaternionForms.move Λ.back <| h.loc c m ·) (e i j)).trans ((Λ.back_eq (l.mono (Set.union_subset_union_right _ (Set.image_mono fun _ n ⟨_, e⟩ => (Λ.off _).1 (.inl (e ▸ n)))))).trans (R.hide_eq l).symm)⟩

end

theorem eq_of_matches {σ} (rank : Robustness.Ranks.IsRank Θ.D.𝒰 K σ) (ρ : (S.weak O).FiniteModuleReading K) {X Y X' Y'} (x : (S.weak O).Steady X) (y : (S.weak O).Steady Y) (x' : (S.weak O).Steady X')
    (y' : (S.weak O).Steady Y') (k : ∀ᶠ m in Θ.D.𝒰, ∀ n ∈ Icc 1 K, Matches (𝕐 := 𝕐) (Y m) (X m) (Y' m) (X' m) (n • Θ.𝔹.h)) : σ (ρ.mod Y X) = σ (ρ.mod Y' X') := by
  have inf {X X'} (x : (S.weak O).Steady X) (x' : (S.weak O).Steady X') : ∃ Z, (S.weak O).Steady Z ∧ Z ≤ X ∧ Z ≤ X' ∧ ∀ m a, (X m).row a ≤ (X' m).row a → (Z m).row a = (X m).row a :=
    ⟨fun m => ⟨fun a => (X m).row a ⊓ (X' m).row a, fun _ _ _ k => inf_le_inf ((X m).keeps k) ((X' m).keeps k)⟩, fun m _ n _ p =>
      (Submodule.map_inf _ (((S.weak O).weak m).unit p _ n rfl).1).trans (congrArg₂ _ (x m n p) (x' m n p)), fun _ _ => inf_le_left, fun _ _ => inf_le_right, fun _ _ => inf_eq_left.2⟩
  obtain ⟨⟨U, u, u₁, u₂, e⟩, V, v, v₁, v₂, f⟩ := And.intro (inf x x') (inf y y')
  have p := ρ.near (η := 0) rank u v x y u₁ v₁ (k.mono fun m k n i => by simp only [gap, e m _ (k n i).1, f m _ (k n i).2.1]; linarith)
  have q := ρ.near (η := 0) rank u v x' y' u₂ v₂ <| k.mono fun m k n i => by
    have fin := (((R.twist S.cv).cone h c m).map (O.φ m)).ne_top (nef Θ n)
    simp only [gap, e m _ (k n i).1, f m _ (k n i).2.1, gauge_eq]; linarith [ENNReal.toReal_mono (fin _ _) (k n i).2.2.1, ENNReal.toReal_mono (fin _ _) (k n i).2.2.2]
  rw [mul_zero, abs_nonpos_iff] at p q; linarith

variable {Λ : SheafLayout (B.rows ∪ T) ∅ (R.twist S.cv)} {φ : K₁ →+* Op A.L} {M : RamanujanBound.GrMod (𝕐.all.deg H) (ModuleCat.{0} K₁ᵐᵒᵖ)}
  (base : Strong.Base ((R.twist S.cv).acts h Λ.J) M (A.ι.toRingHom.comp φ))

set_option maxHeartbeats 800000 in
def whole : Fibre (K := fun m => (O.𝕋 m).base.C) (A.ι.toRingHom.comp φ).range ((R.twist S.cv).acts h Λ.J) Θ.D.𝒰 (S.weak O).V 1 :=
  ⟨fun m => Λ.rep (m := m) h .bot (isSub_all h c) bot_le (O.φ m), (Acts.Gives.chart <| S.gives O Λ .bot (isSub_all h c) bot_le ·),
    (Acts.Gives.full <| S.gives O Λ .bot (isSub_all h c) bot_le ·), base.acts, fun M ⟨U, V, X, e⟩ => by
    let i := Subring.inclusion (show (A.ι.toRingHom.comp φ).range ≤ A.ι.toRingHom.range from fun _ ⟨x, e⟩ => ⟨φ x, e⟩)
    rw [ENNReal.coe_one, one_mul, Λ.rank_generic, show Mx.rk (M.map (moved h Λ.first · |>.1)) = _ from
      Weak.Action.rk_map (moveHom Λ.first : UltraPower B.E tripleUltrafilter →+* _) (M.map h.ring.subtype)]
    exact ((ENNReal.tendsto_ofReal (tendsto_tame (A := A) Λ.toLayout c ⟨U.map i, V.map i, X.map i, e⟩)).mono_left (congrArg Ultrafilter.toFilter Θ.on.filter).le).congr
      fun m => ((Λ.rank_rep (m := m) (a := 1) (c' := c) h .bot (isSub_all h c) bot_le (O.φ m) (by simp) M).trans (congrArg _ (one_mul _))).symm⟩

abbrev plain (X : Generic.Part M) : (S.weak O).Parts := (S.whole O base).parts h.matrices ((R.twist S.cv).farChart h Λ.J) (base.up ((R.twist S.cv).farChart h Λ.J) X)

end AdaptedToRay
end FormsAsCovers.Summit.Prime.Inner.Folding

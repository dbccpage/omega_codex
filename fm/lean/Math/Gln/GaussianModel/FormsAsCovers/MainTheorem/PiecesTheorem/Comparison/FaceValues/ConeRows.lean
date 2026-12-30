import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankAgreement.GenericKernel

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Inner.Folding
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Finset Maass Matrix Summit.Prime.Strong Summit.Weak.Cone
open Generic (gap koszul)
local notation "Cvx" => Grand.Limit.IsConvex
variable {P K₀ K₁ : Type} [OpField K₀] [OpField K₁] [Limit.Divisors P] {d N W : ℕ} [NeZero d] {𝕏 : Model P d} {𝕐 : 𝕏.Over} {H : (convex P).Convex} {a : Deg H}
section
variable {𝓡 : Subring K₀} {n : Deg H → ℕ} {S : Strong.Acts 𝓡 𝕐 n} {V : RamanujanBound.GrMod (𝕐.all.deg H) (ModuleCat.{0} K₀ᵐᵒᵖ)} (J : Strong.Chart S 𝓡.subtype V) {e : K₁ →+* K₀}

theorem mem_coneRows {k} {C : Weak.Cone K₁ 𝕐 n} (eq) (q : Cvx a.1) {X : Generic.Part C.module} {T : Matrix (Fin k) (Fin (n a)) K₁} (row : ∀ v, v ∈ X.row a ↔ T *ᵥ C.val q v = 0) (v) :
    v ∈ ((coneBase (S := S) C e @eq).up J X).row a ↔ T.map e *ᵥ J.ι q v = 0 := by
  have one : C.act a a 1 * C.act a a 1 = C.act a a 1 := by rw [C.mul q q q (𝕐.all.one_mem_sub a) (𝕐.all.one_mem_sub a), _root_.mul_one]
  have fix : (C.act a a 1).map e *ᵥ J.ι q v = J.ι q v := by
    rw [eq q q (𝕐.all.one_mem_sub a)]; simpa using (J.comm q q (x := 1) (by rw [sub_self]; exact SetLike.one_mem_graded _) v).symm
  refine (Strong.Base.mem_up _ _ q v).trans ((fixed_map (E := ((coneBase (S := S) C e @eq).I.proj splits_top X q).map (Subring.subtype ⊤)) (T := T * C.act a a 1) e
    ⟨by rw [← Matrix.map_mul, (Strong.Chart.proj_spec ..).1], one, by rw [Matrix.mul_assoc, one]⟩
    (proj_iff (fun _ _ _ => rfl) splits_top q fun v => by rw [row, ← mulVec_mulVec, (exists_val C q).1 ⟨v, rfl⟩]) fix).trans ?_)
  rw [Matrix.map_mul, ← mulVec_mulVec, fix]

end
end FormsAsCovers.Summit.Prime.Inner.Folding

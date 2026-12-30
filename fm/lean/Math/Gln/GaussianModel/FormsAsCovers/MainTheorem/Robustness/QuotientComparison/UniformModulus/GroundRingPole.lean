import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.BaseTransport.ExactSubmodules.PolesAndEquations
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.GeometricRank.BaseDivisorRoot

set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Yoneda Matrix
variable {B : Ground} {P F : Type} [Limit.Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} {Z : Deg H} {𝓑 : ∀ n, Submodule ℚ (X.E n)}

theorem Inner.IsLean.isInert {R : Inner Y H A} (lean : R.IsLean 𝓑) {h} {p : R.Poles h} {y} (k : p.Mem Z y) : Strong.Cancel.IsInert R h Z := by
  have cZ := p.isConvex k
  refine ⟨fun c m a ca => (lean.size c m (a := a + Z) (ca.add cZ)).trans ((Poles.length_add k c ca).trans (lean.size c m ca).symm), ?_⟩
  rintro c m z a div ca v ⟨u, fixed⟩ zero
  have pow (n : ℕ) : p.Mem (n • Z) (y ^ n) := by induction n with | zero => simpa using p.one | succ n x => rw [succ_nsmul, pow_succ']; exact p.mul x k
  have top := Poles.joins (pow (d + 1)) ca
  obtain ⟨V, loc, inv, -⟩ := p.inv (pow (d + 1)) ca
  replace inv : c.mat m V * (R.bare h c m).act a (a + (d + 1) • Z) (y ^ (d + 1)).1 = (R.bare h c m).act a a 1 := (h.mat_mul c m (loc · · |>.1) (R.isLocal top)).symm.trans (congrArg _ inv)
  generalize R.bare h c m = C at inv zero fixed
  obtain ⟨b, mem, e⟩ := div.out (D := 0) .zero (y ^ (d + 1)).1 (by rw [zero_add, ← succ_nsmul]; exact p.sec (pow _))
  have := (Finset.sum_induction (s := .univ) (fun j => (z j).1 * b j) (fun s => s ∈ Y.all.sec ↑(a + (d + 1) • Z - a) ∧ C.act a (a + (d + 1) • Z) s *ᵥ v = 0)
    (fun _ _ x y => ⟨add_mem x.1 y.1, by rw [C.add ca top.2 x.1 y.1, add_mulVec, x.2, y.2, add_zero]⟩)
    ⟨zero_mem _, by rw [left_eq_add.1 ((congrArg _ (add_zero 0).symm).trans (C.add ca top.2 (zero_mem _) (zero_mem _))), zero_mulVec]⟩ fun j _ => by
      have x : (z j).1 ∈ Y.all.sec ↑(a + Z - a) := by rw [add_sub_cancel_left]; exact div.mem j
      have y : b j ∈ Y.all.sec ↑(a + (d + 1) • Z - (a + Z)) := by rw [show a + (d + 1) • Z - (a + Z) = d • Z by module]; exact Y.sec_le (zero_add _).le (mem j)
      rw [← Subring.mem_center_iff.1 (z j).2, ← C.mul (b := a + Z) ca (ca.add cZ) top.2 x y, ← mulVec_mulVec, zero j, mulVec_zero]; exact ⟨Y.all.mul_mem_sub x y, rfl⟩).2
  have last := congrArg (c.mat m V *ᵥ ·) this
  rw [e, mulVec_mulVec, inv, mulVec_zero, ← fixed, Mx.lin_apply, mulVec_mulVec, C.mul ca ca ca (Y.all.one (by simp)) (Y.all.one (by simp)), _root_.mul_one] at last
  exact fixed.symm.trans last

theorem Term.RegularPieceModule.mem_under [OpField F] [NeZero d] [Consts Y.C F] [Serves Y.C F] {Ξ : Exchange Y.C F} {T : NearSectionPair H Ξ} {N : Sites T A} {M : Y.Mod H} {K : Products.GradedSubmodules M} {ω o h s}
    {V : Piece N K ω o h s} {j} (Λ : RegularPieceModule V j) (c : B.Cell tripleUltrafilter) (lean : Λ.inner.IsLean 𝓑) (poles : ∀ {u y}, (Λ.inner.allPoles N.splits).Mem u y → (V.inner.allPoles N.splits).Mem u y)
    (k : Z ∈ (Λ.inner.allPoles N.splits).degrees) (low : Strong.Below X (T.deg 1) Z) : Z ∈ (V.poles.under (.root Y)).degrees := by
  obtain ⟨_, k⟩ := k
  obtain ⟨y, ⟨unit, mem⟩, pole⟩ := (lean.isInert k).exists_root c lean (Inner.Poles.isConvex _ k) .zero
  rw [zero_add] at mem pole
  exact ⟨y, mem, _, ⟨poles pole, (unit.map (rooted Y)).map (Subring.subtype _), low.imp fun r e => by
    rw [show ((r, r) : ℝ × ℝ) = r • 1 by simp [Prod.ext_iff], map_nsmul]; exact e⟩, rfl⟩

end FormsAsCovers.Summit.Prime

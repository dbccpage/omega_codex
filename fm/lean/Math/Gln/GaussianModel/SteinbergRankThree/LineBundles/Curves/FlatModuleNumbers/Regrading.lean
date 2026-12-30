import Gln.GaussianModel.SteinbergRankThree.LineBundles.Curves.FlatModuleNumbers.Defs

noncomputable section
namespace SteinbergRankThree.Bundles.Curves.Numbers
open CategoryTheory Function NefGradedModule
universe u
variable {M M' : Weights} {R : Type u} [Ring R] (P : NefGradedModule M R) {Q : NefGradedModule M R}

variable {P} in
def isoOf (u : P ⟶ Q) (h : ∀ a, Bijective (u.app a)) : P ≅ Q where
  hom := u
  inv := ⟨fun a => (LinearEquiv.ofBijective _ (h a)).symm, fun m x => (h _).1 (by simp [u.comm m])⟩

variable {P} in
def isoApp (i : P ≅ Q) (a) : P.obj a ≃ₗ[R] Q.obj a :=
  .ofLinear (i.hom.app a) (i.inv.app a) congr(Hom.app $(i.inv_hom_id) a) congr(Hom.app $(i.hom_inv_id) a)

@[reducible] def along (r : M'.S →+* M.S) (g : M'.nef → M.nef) (h : ∀ {a b : M'.nef} {s}, s ∈ M'.sec (b - a) → r s ∈ M.sec (g b - g a)) : NefGradedModule M' R where
  obj a := P.obj (g a)
  act a b s := P.act (g a) (g b) (r s)
  act_one := by simp
  act_add m k x := by simpa using P.act_add (h m) (h k) x
  act_act m k x := by simpa using P.act_act (h m) (h k) x

theorem along_congr (r : M'.S →+* M.S) (g g' : M'.nef → M.nef) (e : ∀ a, g a = g' a) (h) :
    along P r g @h = along P r g' fun m => by simpa only [e] using h m := by
  obtain rfl := funext e; rfl

theorem shift_zero : P.shift 0 = P := along_congr P (.id _) (0 + ·) id zero_add (by simp)

theorem shift_shift (a b) : (P.shift a).shift b = P.shift (a + b) :=
  along_congr P (.id _) (fun c => a + (b + c)) (a + b + ·) (by simp [add_assoc]) (by simp)

theorem shift_comap (f : M'.Hom M) (a) : (P.comap f).shift a = (P.shift (f.up a)).comap f :=
  along_congr P f.ring (fun c => f.up (a + c)) (f.up a + f.up ·) (map_add _ a) fun m => by simpa using f.sec m

theorem quot_along (r : M'.S →+* M.S) (g g' : M'.nef → M.nef) (h h') {a b : M.nef} {a' b' : M'.nef} (m : 1 ∈ M.sec (b - a))
    (m' : 1 ∈ M'.sec (b' - a')) (u : ∀ c, g' (a' + c) = a + g c) (v : ∀ c, g' (b' + c) = b + g c) :
    Nonempty ((along P r g' @h').quot a' b' ≅ along (P.quot a b) r g @h) := by
  have (x y x' y') (u : x = x') (v : y = y') : ∃ e : (P.obj y ⧸ ⨆ _ : 1 ∈ M'.sec (b' - a'), LinearMap.range (P.act x y (r 1))) ≃ₗ[R]
      P.obj y' ⧸ ⨆ _ : 1 ∈ M.sec (b - a), LinearMap.range (P.act x' y' 1), ∀ z, e (Submodule.Quotient.mk z) = Submodule.Quotient.mk (P.act y y' 1 z) := by
    subst u v; exact ⟨Submodule.quotEquivOfEq _ _ (by simp [m, m']), by simp⟩
  choose e k using fun c => this _ _ _ _ (u c) (v c)
  refine ⟨isoOf ⟨fun c => (e c).toLinearMap, fun {c d s} n x => ?_⟩ fun c => (e c).bijective⟩
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have (x y x' y') (u : x = x') (v : y = y') (z) : P.act y y' 1 (P.act x y (r s) z) = P.act x' y' (r s) (P.act x x' 1 z) := by subst u v; simp
  rw [Sub.quot_act _ n]
  exact (k ..).trans <| (congrArg _ (this _ _ _ _ (v c) (v d) x)).trans <| ((P.lower a b).quot_act (h n) _).symm.trans (congrArg _ (k c x).symm)

theorem one_mem_sub {a b : M.nef} {δ} (p : 0 ≤ δ) (e : b - a = M.wt δ) : 1 ∈ M.sec (b - a) := e ▸ M.one_mem_wt p

theorem quot_shift {a b : M.nef} (m : 1 ∈ M.sec (b - a)) (c) : Nonempty (P.quot (a + c) (b + c) ≅ (P.quot a b).shift c) :=
  quot_along P (.id _) (c + ·) id (by simp) (by simp) m (by simpa) (add_assoc _ _) (add_assoc _ _)

theorem quot_comap (f : M'.Hom M) {a b : M'.nef} (m : 1 ∈ M'.sec (b - a)) (o) :
    Nonempty (((P.shift o).comap f).quot a b ≅ (P.quot (o + f.up a) (o + f.up b)).comap f) :=
  quot_along P f.ring f.up (o + f.up ·) f.sec_sub (fun m => by simpa using f.sec m) (by simpa using f.sec m) m (by simp [add_assoc]) (by simp [add_assoc])

end SteinbergRankThree.Bundles.Curves.Numbers

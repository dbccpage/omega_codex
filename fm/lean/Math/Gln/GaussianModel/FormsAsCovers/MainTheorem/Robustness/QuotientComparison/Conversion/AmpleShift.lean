import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Conversion.CellData

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Compare

open CategoryTheory GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Values Set
open Grand.Limit (Divisors)
open Transport (fixed ground IsAmple)
open RamanujanBound (GrMod)
open Products.Rough (ex dm HasLengths submoduleKoszulLength)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex}

open Pointwise in
open Classical in
noncomputable abbrev Order.shift (O : Order X H) (o h : Deg H) : Order X H := { O with first := O.first.image (· + o), p := O.p + h }

theorem Order.mem_shift {O : Order X H} {a : Deg H} (o h) : a ∈ O.rows → a + o ∈ (O.shift o h).rows
  | ⟨_, m, x, i, e⟩ => by classical exact ⟨_, Finset.mem_coe.2 (Finset.mem_image.2 ⟨_, m, rfl⟩), x, i, e ▸ add_right_comm ..⟩

structure Store (O : Order X H) (o : Deg H) (𝕋 : Summit.Near.EvenSiteBaseChange X.self) (W : Bool → GrMod (X.self.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)) (C η θ : ℝ) where
  Γ : Bed H 𝕋
  M : GrMod (X.self.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)
  ι (a : Deg H) : M.obj a →ₗ[𝕋.base.Cᵐᵒᵖ] Fin (Γ.n a) → 𝕋.base.C
  of : Γ.R.IsRowMatrixModel M ι
  g (j : Bool) : M ⟶ W j
  U (a : Deg H) : Submodule 𝕋.base.Cᵐᵒᵖ (M.obj a)
  w : Fin (d + 1) → Subring.center X.self.Ring
  lies (a : Deg H) : LiesOn (.range TestsBoundedBy.odd ∪ TestsBoundedBy.even '' O.taken) ((U a).map (ι a))
  sides (j : Bool) : ∀ a ∈ O.rows, LiesOn (.range TestsBoundedBy.odd) (((g j).app a).hom.ker.map (ι a)) ∧ Link.kos Rk (W j) (axesOf O.ample w).cen O.k a ≤ .ofReal η ∧
    ex ⊤ (((Products.GradedSubmodules.gen (M := M) (a := O.k + o) ⊤).1 a).map ((g j).app a).hom) ≤ η ∧ C * dm (⊤ : Submodule 𝕋.base.Cᵐᵒᵖ ((W j).obj a)) ≤ 1
  ties : ∀ a ∈ O.rows, IsNearIsoToQuotients ⊤ (U a) (fun j => ((g j).app a).hom.ker) (.ofReal η) ∧
    ∀ j, Rk ⊤ (U a ⊓ (Products.GradedSubmodules.gen (M := M) (a := O.k + o) ⊤).1 a ⊔ ((g j).app a).hom.ker) ≤ .ofReal η + .ofReal η
  kills (j : Bool) : ∀ a ∈ O.rows, ∀ z ∈ O.𝒵, (W j).act a (a + z) (X.self.all.of z 1) = 0
  units (j : Bool) {f : X.F} : ∀ a ∈ O.rows, ∀ b ∈ O.rows, (b - a, f) ∈ O.units → ex ⊤ ((W j).act a b (X.self.all.of (b - a) (fixed _ f))).hom.range ≤ η ∧
    dm (⊤ : Submodule 𝕋.base.Cᵐᵒᵖ ((W j).obj a)) ≤ dm (⊤ : Submodule 𝕋.base.Cᵐᵒᵖ ((W j).obj b)) + η
  letters {f : X.F} : ∀ a ∈ O.rows, ∀ b ∈ O.rows, (b - a, f) ∈ O.letters → RespectsRatios O.p θ (.ofReal η) (ground X.self f) (U a) (U b)
  base : ∀ a ∈ O.rows, ∀ x ≥ (0 : ℝ), a + x • O.Z ∈ O.rows → ∀ δ > 0, ∀ᶠ θ in 𝓝[>] 0, ∀ᶠ f in comap (ground X.self) (X.self.nearby ↑(x • O.Z)),
    f ∈ O.base → Lies O.takenᶜ f → RespectsRatios O.p θ (.ofReal δ) (ground X.self f) (U a) (U (a + x • O.Z))

variable {O : Order X H} {𝕋 : Summit.Near.EvenSiteBaseChange X.self} {W : Bool → GrMod (X.self.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)} {c h : Deg H} {C η δ θ : ℝ}

theorem kos_shift {M : GrMod (X.self.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)} {k} {x : Fin k → _} {a} : Link.kos Rk (M.twist c) x h a = Link.kos Rk M x h (a + c) :=
  congrArg (fun b : Finset (Fin k) → Deg H => letI D := Summit.Model.block M b b fun U T => (RamanujanBound.Koszul.coef x U T).1; Rk D.ker D.range) (funext fun U => add_right_comm a (U.card • h) c)

theorem exists_shifted {Y : X.Over} {𝕋 : Summit.Near.EvenSiteBaseChange Y} (Γ : Bed H 𝕋) (cv : Covers.Cvx c) {M ι} (of : Γ.R.IsRowMatrixModel M ι) :
    ∃ (Δ : Bed H 𝕋) (f : ∀ a, M.obj (a + c) →ₗ[𝕋.base.Cᵐᵒᵖ] Fin (Δ.n a) → 𝕋.base.C), Δ.R.IsRowMatrixModel (M.twist c) f ∧ (∀ ⦃a S U⦄, LiesOn S (.map (ι (a + c)) U) → LiesOn S (.map (f a) U)) ∧
    ∀ a, Δ.R.dim a = Γ.R.dim (a + c) ∧ ∀ ⦃v ω⦄, Hall Γ.R (a + c) v ω → Hall Δ.R a v ω := by
  let G : Weak.Degrees H := ⟨fun a => Γ.G (a + c), fun {a v} g p => add_right_comm a c v ▸ Γ.G.add g p,
    fun g => (Γ.G.down g).mono fun _ => (congrArg Γ.G.Mem (add_sub_right_comm ..)).mp⟩
  have mem {a b : Deg H} {s} (m : s ∈ Y.all.sec ↑(b - a)) : s ∈ Y.all.sec ↑(b + c - (a + c)) := by rwa [add_sub_add_right_eq_sub]
  let R : Weak.Rows 𝕋.base.C G (fun a => Γ.n (a + c)) Y.all.sec :=
    ⟨fun a b => Γ.R.act (a + c) (b + c), fun m n => Γ.R.add (mem m) (mem n), fun g m n => Γ.R.mul g (mem m) (mem n), fun _ => Γ.R.off _, Y.all.one_mem_sub⟩
  have hall a ⦃v ω⦄ (h : Hall Γ.R (a + c) v ω) : Hall R a v ω := by
    have x := h.unit; have y := h.large
    unfold Weak.Rows.Kernels at x
    rw [add_right_comm a c v] at x y; exact ⟨x, y⟩
  refine ⟨⟨R, fun g m => Γ.smul g (mem m), fun _ => Γ.const _, fun a g ω p => (Γ.hall (g.add cv) ω p).imp fun _ => .imp_right fun k x i θ j => hall _ (add_right_comm a c _ ▸ k x i θ j),
    fun g => Γ.good ((Weak.ample H).add g cv)⟩, fun a => ι (a + c), ⟨fun g => of.shows g, fun p q m v => ?_⟩, fun _ _ _ => id, fun a => ⟨rfl, hall a⟩⟩
  have := of.comm p q (mem m) v
  rwa [add_sub_add_right_eq_sub] at this

set_option maxHeartbeats 800000 in
theorem Store.exists_twist (S : Store (O.shift c h) c 𝕋 W C η θ) (cv : Covers.Cvx c) (ch : Covers.Cvx h) (θ0 : 0 ≤ θ) (le : η ≤ δ) :
    ∃ E : LatticeWithQuotients O 𝕋 (W · |>.twist c) C δ θ, ((∀ j a, Function.Surjective ((S.g j).app a).hom) → ∀ j a, Function.Surjective ((E.g j).app a).hom) ∧
      ∀ a, E.Γ.R.dim a = S.Γ.R.dim (a + c) ∧ ∀ ⦃v ω⦄, Hall S.Γ.R (a + c) v ω → Hall E.Γ.R a v ω := by
  obtain ⟨Δ, ι, of, lies, same⟩ := exists_shifted S.Γ cv S.of
  have gen a : (Products.GradedSubmodules.gen (M := S.M.twist c) (a := O.k) ⊤).1 a = (Products.GradedSubmodules.gen (M := S.M) (a := O.k + c) ⊤).1 (a + c) :=
    congrArg (fun e => ⨆ x ∈ X.self.all.deg H e, Submodule.map (S.M.act (O.k + c) (a + c) x).hom ⊤) (add_sub_add_right_eq_sub a O.k c).symm
  have respects_ratio {θ x y a b f} (z : 0 ≤ θ) (l : x ≤ y) (k : RespectsRatios (O.p + h) θ x f (S.U (a + c)) (S.U (b + c))) : RespectsRatios (M := S.M.twist c) (a := a) (b := b) O.p θ y f (S.U (a + c)) (S.U (b + c)) :=
    respects_ratio_twist.2 fun _ _ _ r => (k { r with narrow := show Covers.Cvx _ from ((Covers.Cvx.of r.narrow).add (ch.smul z)).congr }).trans l
  have up := ENNReal.ofReal_le_ofReal le
  have row {a} := O.mem_shift (a := a) c h
  refine ⟨⟨Δ, S.M.twist c, ι, of, fun j => (GrMod.twistF _ _ c).map (S.g j), fun a => S.U (a + c), S.w, fun a => lies (S.lies _), fun j a m => ?_, fun a m => ?_, fun j a m z i => ?_,
    fun j f a m b l k => ?_, fun {f} a m b l k => respects_ratio θ0 up (S.letters _ (row m) _ (row l) (by rwa [add_sub_add_right_eq_sub])), fun a m x z l δ δ0 => ?_⟩,
    fun k j a => k j (a + c), same⟩
  · obtain ⟨odd, reg, onto, size⟩ := S.sides j _ (row m)
    rw [gen]; exact ⟨lies odd, kos_shift.trans_le (reg.trans up), onto.trans le, size⟩
  · rw [gen]; exact ⟨(S.ties _ (row m)).1.mono up, fun j => ((S.ties _ (row m)).2 j).trans (add_le_add up up)⟩
  · have := S.kills j _ (row m) z i; rwa [add_right_comm] at this
  · have := S.units (f := f) j _ (row m) _ (row l)
    rw [add_sub_add_right_eq_sub] at this
    exact (this k).imp (·.trans le) (·.trans (add_le_add le_rfl le))
  have := S.base _ (row m) x z
  dsimp only at this; rw [add_right_comm] at this
  filter_upwards [this (row l) δ δ0, self_mem_nhdsWithin] with θ k (p : 0 < θ) using k.mono fun f k i j => respects_ratio p.le le_rfl (k i j)

end FormsAsCovers.Summit.Robustness.Compare

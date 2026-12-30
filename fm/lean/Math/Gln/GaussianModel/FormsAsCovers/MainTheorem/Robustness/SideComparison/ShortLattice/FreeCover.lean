import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SideComparison.ShortLattice.RowLengths
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SideComparison.ShortLattice.SpannedLattice
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SideComparison.ShortLattice.FreeLatticeSum
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Assembly.CoveredApproximation

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Robustness.Join.Short
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit Robustness.Bridge Set Filter Tests.Filtration Robustness.Whole CategoryTheory
open Far.Halves hiding mat mat_apply
open Grand.Variety (ev od emb)
open GaussianFoundations.TestsBoundedBy (even odd)
open QuaternionForms (Rk)
open scoped ENNReal NNReal Grand.Volume
variable {P ι R Φ : Type} [Divisors P] [Ring R] [OpField Φ] {d N ν : ℕ} {X X₁ : Summit.Model P d} {H : (convex P).Convex}

inductive Made (v : Parts R Φ ι) : ∀ J : Type, Submodule R (J → v.V) → Prop
  | pi (J : Type) [Fintype J] (i) : Made v J (.pi univ fun _ => v.W i)
  | sup {J U W} : Made v J U → Made v J W → Made v J (U ⊔ W)
  | inf {J U W} : Made v J U → Made v J W → Made v J (U ⊓ W)
  | map {J J' : Type} [Fintype J] {U} (z : J' → J → Φ) : Made v J U → Made v J' (U.map (mat fun i j => Module.toModuleEnd R v.V (ev (ev (ev (z i j))))))
  | inf_comap {J J' : Type} [Fintype J] {U W} (z : J' → J → Φ) : Made v J U → Made v J' W → Made v J (U ⊓ W.comap (mat fun i j => Module.toModuleEnd R v.V (ev (ev (ev (z i j))))))

structure IsOddForSlower (𝕋 : Summit.Near.EvenSiteBaseChange X₁.self) (f : Slower X X₁) (S : Loom X) (v : Parts 𝕋.base.Cᵐᵒᵖ (UltraPower X.F tripleUltrafilter) ι) where
  j : UltraPower X.F tripleUltrafilter →ₒ 𝕋.base.Fn
  ρ : 𝕋.base.Fn →+* Module.End 𝕋.base.Cᵐᵒᵖ v.V
  eq (φ ξ) : ρ (j φ) ξ = φ • ξ
  same (s) : j (S.pairing.ι (f.hom s)) = 𝕋.change.hom s
  const (c) : ∃ k, f.hom (emb X₁.self.C _ c) = emb X.self.C _ k
  closed : QuaternionForms.Saturated (⊥ : Submodule 𝕋.base.Cᵐᵒᵖ v.V)
  injects ⦃N A : Type⦄ [AddCommGroup N] [AddCommGroup A] [Module 𝕋.base.Cᵐᵒᵖ N] [Module 𝕋.base.Cᵐᵒᵖ A] ⦃ρ : 𝕋.base.Fn →+* Module.End 𝕋.base.Cᵐᵒᵖ N⦄
    ⦃mul : S.U →+ N →ₗ[𝕋.base.Cᵐᵒᵖ] A⦄ ⦃act⦄ : S.IsProduct (ρ <| j ·) mul act → S.Injects 𝕋.base.C mul j ρ
  spans (b) : Spans (fun c : 𝕋.base.C => ρ (emb _ _ (ev (ev (od (ev c)))))) (v.W b)

theorem Made.spans {𝕋 : Summit.Near.EvenSiteBaseChange X₁.self} {f} {S : Loom X} {v : Parts _ _ ι} (o : IsOddForSlower 𝕋 f S v) {J U} (h : Made v J U) :
    Spans (fun c : 𝕋.base.C => (o.ρ (emb _ _ (ev (ev (od (ev c)))))).compLeft J) U := by
  have comm {J J' : Type} [Fintype J] (z : J' → J → UltraPower X.F tripleUltrafilter) (c : 𝕋.base.C) (ξ) : letI f := o.ρ (emb _ _ (ev (ev (od (ev c)))))
      letI g := mat fun i j => Module.toModuleEnd 𝕋.base.Cᵐᵒᵖ v.V (ev (ev (ev (z i j)))); f.compLeft J' (g ξ) = g (f.compLeft J ξ) := funext fun i => by
    simp only [LinearMap.compLeft_apply, Function.comp, mat_apply, map_sum, Module.toModuleEnd_apply, DistribSMul.toLinearMap_apply, ← o.eq, Variety.map_ev, Variety.map_oddEmbedding]
    exact Finset.sum_congr rfl fun j _ => DFunLike.congr_fun ((((Variety.commute_evenEmbedding_oddEmbedding ..).map ev).map ev).map o.ρ).eq.symm (ξ j)
  induction h with
  | pi J i => exact Spans.pi J (o.spans i)
  | sup _ _ a b => exact a.sup b
  | inf _ _ a b => exact a.inf_comap (g := .id) b (closed_pi o.closed) fun _ _ => rfl
  | map z _ a => exact a.map (comm z)
  | inf_comap z _ _ a b => exact a.inf_comap b (closed_pi o.closed) (comm z)

structure ProductCoverDatum [RamanujanBound.BigLength R] [Gauged R] (K : Type) [OpField K] (S : Diagonal.Pairing X) (const : K → S.Φ) (O : Set S.U) (v : Parts R S.Φ ι) (f : Slower X X₁) (A : Side X₁ H R)
    (ℓ : Deg H → ℝ≥0∞) where
  {k ν : ℕ}
  {β : Type}
  act : X.self.Fn → Module.End R (S.product R v.V).A
  left (s u ξ) : (S.product R v.V).mul (S.x s • u) ξ = act s ((S.product R v.V).mul u ξ)
  mul : S.U →+ (Fin k → v.V) →ₗ[R] Fin k → (S.product R v.V).A
  mul_eq (u ξ i) : mul u ξ i = (S.product R v.V).mul u (ξ i)
  T : Set Site
  U : β → Submodule R (Fin k → v.V)
  made (b) : Made v _ (U b)
  full (b c) : Lies (even '' T)ᶜ c → ∀ ξ ∈ U b, const (ev (ev c)) • ξ ∈ U b
  deg : Deg H → β → P → ℝ
  {y : X.self.Fn →+* Module.End R (Fin k → (S.product R v.V).A)}
  {F : Deg H → Submodule R (Fin k → (S.product R v.V).A)}
  stable : Stable y F
  comm (s) : y s = (act (od (ev s))).compLeft _
  rows (a) : F a = ⨆ b, .span R {w | ∃ s ∈ X.self.secs (deg a b), Lies (even '' T)ᶜ s ∧ ∃ u ∈ O, ∃ ξ ∈ U b, mul (S.x s • u) ξ = w}
  len (a) : Gauged.gauge (F a) ⊥ ≠ ∞ ∧ ν * Gauged.gauge (F a) ⊥ = ℓ a
  {u : (Fin ν → Fin k → (S.product R v.V).A) →ₗ[R] A.V}
  map (s ξ) : u (onColumns _ y (f.hom s) ξ) = A.y s (u ξ)
  onto (a) : ((f.copies ν stable).row a).map u = A.G.row a

theorem _root_.FormsAsCovers.Summit.Robustness.Sub.exists_onto {G B S V V' : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
    [AddCommGroup V] [Module R V] [AddCommGroup V'] [Module R V'] {φ : B →+* Module.End R V} {φ' : B →+* Module.End R V'} {u} {A : Sub 𝒜 φ} {A' : Sub 𝒜 φ'} (C) (m : IsMap φ φ' u)
    (top : ∀ a, (A.row a).map u = A'.row a) : ∃ f : A.mod (.sum ∅ fun _ : Unit => A) ⟶ A'.mod C, ∀ a, Function.Surjective (f.app a) :=
  ⟨Sub.hom m (fun a => Submodule.map_le_iff_le_comap.1 (top a).le) fun _ => by simp, fun a => (Sub.cls_surjective a).forall.2 fun w =>
    let ⟨v, i, e⟩ := (top a).ge w.2; ⟨Sub.cls a ⟨v, i⟩, congrArg (Sub.cls (A := A') (C := C) a) (Subtype.ext e)⟩⟩

set_option maxHeartbeats 1600000 in
theorem ProductCoverDatum.hasBed {𝕋 : Summit.Near.EvenSiteBaseChange X₁.self} {f} {S : Loom X} {v : Parts _ _ ι} (o : IsOddForSlower 𝕋 f S v) (big : 0 ≤ H.1) {A : Side X₁ H 𝕋.base.Cᵐᵒᵖ} {ℓ p} {B : ℝ≥0}
    (h : ProductCoverDatum (UltraPower X.k tripleUltrafilter) S.pairing (emb _ (UltraPower X.F tripleUltrafilter)) S.gens v f A ℓ) {t : ℝ} (le : ∀ x ≤ t, ℓ (x • p) ≤ B) : A.HasFreeCover 𝕋 p B t := by
  obtain @⟨k, ν, β, act, left, m, e, T, U, made, full, D, y, F, stable, comm, rows, len, u, map, onto⟩ := h
  let L := f.copies ν stable
  let m' : S.U →+ _ := .mk' (m · |>.compLeft (Fin ν)) fun a b => congrArg (LinearMap.compLeft · _) (map_add m a b)
  have one : S.IsProduct (onColumns _ o.ρ <| o.j ·) m _ := (S.isProduct o.eq left).pi e
  have product : S.IsProduct (onColumns (Fin ν) (onColumns _ o.ρ) <| o.j ·) m' _ := one.pi fun _ _ _ => rfl
  have zero (a) : ((Sub.sum ∅ fun _ : Unit => L).row a).comap (L.row a).subtype = (L.row a).subtype.ker := congrArg _ iSup_emptyset
  have range (a) := (Submodule.range_liftQ _ _ (zero a).le).trans (L.row a).range_subtype
  have inj (a) := LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot' _ _ (zero a))
  have size (a) : Rk (L.row a) ⊥ = ν * Rk (F a) ⊥ := by rw [← Submodule.pi_univ_bot, Rk.pi]; simp
  obtain ⟨Γ, j, all, of, hall⟩ := product.exists_slow 𝕋 big (closed_pi (closed_pi o.closed)) (o.injects product) f.hom o.same o.const f.mem
    (L.mod (.sum ∅ fun _ : Unit => L)) (fun a => Submodule.liftQ _ _ (zero a).le) inj (fun a => by
      have := (rows a ▸ one.isSpanned Rk (T := even '' T) (V := {ξ | ∀ c : 𝕋.base.C, onColumns _ o.ρ (emb _ _ (ev (ev (od (ev c))))) ξ = MulOpposite.op (ev c) • ξ}) (by simp)
        (fun b c l ξ i => mem_of_eq_of_mem (funext fun _ => o.eq ..) (full b c l ξ i)) (made · |>.spans o) (D := D a) (rows a ▸ (len a).1) : Loom.IsSpanned m Rk _ (F a)).pi
          Rk (m := m') (fun _ _ _ => rfl) (by simp)
      rw [range a]
      refine bot_unique ((Rk.anti_right (Submodule.span_mono ?_)).trans this.le)
      exact fun _ ⟨i, s, u, ξ, o, e⟩ => ⟨i, s, u, ξ, fun c => funext (o · c), e⟩)
    (fun a => ((congrArg (Rk · ⊥) (range a)).trans (size a)).trans_ne (ENNReal.mul_ne_top (by simp) (len a).1)) fun {a b s} k => (Sub.cls_surjective a).forall.2 fun ξ => by
      rw [Sub.act_cls (of_mem ..)]
      exact funext fun i => DFunLike.congr_fun ((congrArg (y <| f.hom <| X₁.self.fn ·) (value_of k)).trans (comm _)) (ξ.1 i)
  obtain ⟨f, surj⟩ := Sub.exists_onto (A := L) A.N (u := u) (fun _ => map _) onto
  refine ⟨Γ, _, j, f, of, fun a v _ cv => hall a v 0 (.inr cv) le_rfl, surj, fun x i => ?_⟩
  have shows := of.shows (a := x • p) (all ▸ trivial)
  refine ENNReal.toReal_le_coe_of_le_coe (le_trans ((Rk.triangle _ (j _).range _).trans ?_) (le x i.2))
  rw [shows.dense, zero_add, LinearMap.range_eq_map, ← (len _).2]
  exact ((Rk.anti_right (Submodule.map_bot _).le).trans (Rk.map_le ..)).trans (((Rk.map_eq (inj _) ..).ge.trans (Rk.mono (LinearMap.map_le_range.trans (range _).le) bot_le)).trans (size _).le)

theorem _root_.FormsAsCovers.Summit.Robustness.Join.Side.HasFreeCover.pair {𝕋 : Summit.Near.EvenSiteBaseChange X.self} {A B : Side X H 𝕋.base.Cᵐᵒᵖ} {p a b} : A.HasFreeCover 𝕋 p a → B.HasFreeCover 𝕋 p b →
    ∃ (Γ : Robustness.Values.Bed H 𝕋) (M j : _) (f : M ⟶ Robustness.Values.pair (A.G.mod A.N) (B.G.mod B.N)), Γ.R.IsRowMatrixModel M j ∧ Γ.IsFree ∧ (∀ a, Function.Surjective (f.app a)) ∧
      ∀ x ∈ Icc (1 : ℝ) (d + 2), Γ.R.dim (x • p) ≤ a + b
  | ⟨_, _, _, f, x, s, i, k⟩, ⟨_, _, _, g, y, t, j, l⟩ =>
    let ⟨Γ, _, of, free, le⟩ := exists_pair x y s t
    ⟨Γ, _, _, Robustness.Values.toPair (Robustness.Values.first ≫ f) (Robustness.Values.second ≫ g), of, free, fun a => (i a).prodMap (j a), fun x m => (le _).trans (add_le_add (k x m) (l x m))⟩

variable {Ω : Lin} [World Ω] [Arith Ω] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {c : Blur.ModuleRanks.Setup Ω n} [Variety.Consts (Middle.Legs c) X.self.Fn] {far : Bool}
  {E : Middle.Scene c X N far} {T : ℚ} {m : ℝ≥0} (D : Middle.Input E T m)

abbrev allRows (q : E.I × ℕ) : Parts (E.R q) (E.S q.1).Φ (ℚ × E.β) := ⟨D.V q, fun i => D.row i.1 i.2 q⟩

variable {D}

theorem made_of_formed {J U} (h : Formed E.S (range D.row) J U) (b q) : Made (allRows D q) J (U b q) := by
  have eq (z) : onValues E.S E.R D.V q z = Module.toModuleEnd (E.R q) (D.V q) (ev (ev (ev ((E.S q.1).ι (ev z))))) :=
    congrArg (Module.toModuleEnd (E.R q) (S := (E.S q.1).Φ) (D.V q)) ((move_trans even even _).trans (congrArg (ev <| ev ·) (Variety.map_ev (E.S q.1).ι (ev z))))
  induction h with
  | pi J m => obtain ⟨t, rfl⟩ := m; exact .pi (v := allRows D q) J (t, b)
  | sup _ _ a b => exact a.sup b
  | inf _ _ a b => exact a.inf b
  | map z _ a => simp only [eq]; exact a.map _
  | inf_comap z _ _ a b => simp only [eq]; exact a.inf_comap _ b

theorem map_compLeft {V W J : Type} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] (U : Submodule R V) (f : V →ₗ[R] W) :
    (Submodule.pi univ fun _ : J => U).map (f.compLeft J) = .pi univ fun _ => U.map f := by ext; simp [funext_iff, Classical.skolem, forall_and]

set_option maxHeartbeats 1600000 in
theorem nonempty_productCoverDatum (S : D.Sheet) (O : E.Over X₁ H) (𝓑 M ν q) {x : Row _ S.k (Formal.Ω M)} (built : S.IsBuilt) (formed : Formed E.S (range D.row) _ (S.U · x.src)) :
    Nonempty (ProductCoverDatum E.k (E.S q.1) (emb E.k _) (E.F q.1).gens (allRows D q) O.toSlower (S.side O 𝓑 M x ν q) (ν * S.size O 𝓑 x.src (M.e + x.deg) · q)) := by
  have based (b) : IsBased E.k E.S E.T E.𝓔 (placed sharedSites) (S.U b x.src) := by obtain ⟨B⟩ := built; exact B.based _ b
  refine ⟨⟨(D.times q).x, fun s u ξ => (E.F q.1).eq s u ▸ (D.times q).x_mul s u ξ, ((D.times q).pi (Fin S.k)).mul, fun _ _ _ => rfl, even '' (even '' sharedSites),
    fun b : 𝓑 => S.U b x.src q, (made_of_formed formed · q), fun b c l => (based b).full q ((QuaternionForms.lies_move even (QuaternionForms.lies_move even l)).mono ?_),
    fun a b => (E.ρ q).deg (E.ψ q (O.deg q a) - ((M.e + x.deg : ℚ) : ℝ) • E.ω q - E.base b q), S.stable O ((S.restrictedGeneratorSheaf 𝓑 x.src q).twist (((M.e + x.deg : ℚ) : ℝ) • E.ω q)),
    fun _ => rfl, fun _ => iSup_congr fun _ => ?_, fun _ => ⟨(S.finite q x.src).mono (S.sublattice_le_lattice 𝓑 q _) _, rfl⟩,
    fun s ξ => ?_, fun _ => map_compLeft _ ((S.carrier q).mat x.q)⟩⟩
  · rintro _ ⟨_, ⟨t, no, rfl⟩, rfl⟩ ⟨s, m, e⟩; exact no (even.injective (even.injective e) ▸ m)
  · simp only [← (E.F q.1).eq]; rfl
  refine funext₂ fun i o => ?_
  change (S.carrier q).mat x.q (fun j => (D.times q).x (od (ev (O.hom s))) (ξ i j)) o = (D.times q).x (od (ev (O.hom s))) ((S.carrier q).mat x.q (ξ i) o)
  simp only [Carrier.mat_apply, map_sum]
  exact Finset.sum_congr rfl fun j _ => DFunLike.congr_fun ((Variety.commute_evenEmbedding_oddEmbedding ..).map (D.times q).x).eq (ξ i j)

end FormsAsCovers.Summit.Robustness.Join.Short

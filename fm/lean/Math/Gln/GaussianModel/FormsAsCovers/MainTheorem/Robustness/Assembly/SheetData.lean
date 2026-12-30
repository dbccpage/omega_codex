import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Assembly.FreeLatticeCover
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Assembly.ApproximateAnnihilation

noncomputable section
namespace FormsAsCovers.Summit.Robustness.Whole
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit Filter Finset
open Grand.Variety (od emb)
open scoped Grand.Volume ENNReal
variable {P ι α : Type} [Divisors P] {d r N K : ℕ} {X : Summit.Model P d}

structure Parts (R Φ ι : Type) [Ring R] [Ring Φ] where
  V : Type
  [group : AddCommGroup V]
  [module : Module R V]
  [values : Module Φ V]
  [comm : SMulCommClass Φ R V]
  W : ι → Submodule R V

attribute [instance] Parts.group Parts.module Parts.values Parts.comm

structure Blocks {G B 𝒮 R : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike 𝒮 B] [AddSubgroupClass 𝒮 B] {𝒜 : G → 𝒮} [GradedRing 𝒜] [Ring R] [RamanujanBound.BigLength R] [Gauged R]
    (S : Diagonal.Pairing X) (O : Set S.U) (val : B → X.self.Fn) (v : Parts R S.Φ ι) (M : RamanujanBound.GrMod 𝒜 (ModuleCat.{0} R)) where
  {J β : Type}
  [few : Fintype J]
  act : X.self.Fn → Module.End R (S.product R v.V).A
  left (s u ξ) : (S.product R v.V).mul (S.x s • u) ξ = act s ((S.product R v.V).mul u ξ)
  mul : S.U →+ (J → v.V) →ₗ[R] J → (S.product R v.V).A
  mul_eq (u ξ i) : mul u ξ i = (S.product R v.V).mul u (ξ i)
  part : β → ι
  has : β → J → Prop
  deg : G → β → P → ℝ
  {χ : B →+* Module.End R (J → (S.product R v.V).A)}
  F : Sub 𝒜 χ
  finite : F.IsFinite
  rows (a) : F.row a = ⨆ i, .span R {w | ∃ s ∈ X.self.secs (deg a i), Lies ∅ᶜ s ∧ ∃ u ∈ O, ∃ ξ ∈ Submodule.pi .univ fun x => ⨆ _ : has i x, v.W (part i), mul (S.x s • u) ξ = w}
  comm (x) : χ x = (act (od (val x))).compLeft J
  eq : F.mod (.sum ∅ id) = M

structure Frame (𝒰 : Ultrafilter ι) {L : ι → Ranks.Stage r} [∀ i, Gauged (L i).c.R] (N K : ℕ) (units : ∀ i, Set (L i).B) (I : ∀ i, Set ((L i).G × (L i).G)) (M : ∀ i, (L i).Mod) where
  {V W : ι → Type}
  [group : ∀ i, AddCommGroup (V i)]
  [module : ∀ i, Module (L i).c.R (V i)]
  [group' : ∀ i, AddCommGroup (W i)]
  [module' : ∀ i, Module (L i).c.R (W i)]
  {φ : ∀ i, (L i).B →+* Module.End (L i).c.R (V i)}
  {χ : ∀ i, (L i).B →+* Module.End (L i).c.R (W i)}
  (A C : Subs φ)
  F : Subs χ
  {u : ∀ i, W i →ₗ[(L i).c.R] V i}
  map (i) : IsMap (χ i) (φ i) (u i)
  eq : Subs.sp A C = M
  le (i) : A i ≤ (F i).map (map i)
  finite (i) : (F i).IsFinite
  one (i) : ∀ x ∈ units i, φ i x = 1 ∧ χ i x = 1
  near : ∀ n ∈ Icc 1 N, gap 𝒰 (fun i => ((F i).map (map i)).row (n • (L i).h)) (A.nth n) = 0
  bounded : gap 𝒰 (F.nth N) ⊥ ≠ ∞
  kills : gap 𝒰 (fun i => (((F i).map (map i)).moved (I i)).row (K • (L i).h)) (C.nth K) = 0

attribute [instance] Frame.group Frame.module Frame.group' Frame.module'

abbrev Frame.lattice {𝒰 : Ultrafilter ι} {L : ι → Ranks.Stage r} [∀ i, Gauged (L i).c.R] {units I M} (F : Frame 𝒰 (L := L) N K units I M) (i) := (F.F i).mod (.sum ∅ id)

variable {Ω : Lin} [World Ω] [Arith Ω] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {c : Blur.ModuleRanks.Setup Ω n} [Variety.Consts (Middle.Legs c) X.self.Fn]
  {far : Bool} {E : Middle.Scene c X N far} {T : ℚ} {m : NNReal} (D : Middle.Input E T m)

abbrev parts (t : ℚ) (q : E.I × ℕ) : Parts (E.R q) (E.S q.1).Φ E.β := ⟨D.V q, (D.row t · q)⟩

theorem full_parts (t q b c) : ∀ ξ ∈ (parts D t q).W b, emb E.k (E.S q.1).Φ c • ξ ∈ (parts D t q).W b := (D.based t b).1.full q ((OpField.lies c).mono (by simp))

variable {D}

abbrev read (S : D.Sheet) (M : Formal (Robustness.Bridge.Terms E.f) S.k) : ∀ q, (E.L q).Mod := Subs.sp (S.reading.top M) (S.reading.bot M)

theorem isFit_read (S : D.Sheet) {M} (fin : (Formal.gen M).Finite) : Ranks.IsFit E.T.𝒰 N (read S M) := by
  have := fin.fintype
  refine Subs.Fit.isFit ⟨S.reading.steady _, S.reading.steady _, fun q _ => ((S.finite_free M q).map _).mono (S.top_le M q) _, fun n m => ?_⟩
  rw [Robustness.Bridge.gap_eq E.gauge, E.T.len_lim]
  refine ne_top_of_le_ne_top (S.bounded_free M n (E.index n)) (Robustness.Bridge.ultralimit_mono₂ fun q => ?_)
  dsimp only
  rw [← E.eq n m q]; exact ((E.T.ℓ q).mono (S.top_le M q _) ((Submodule.map_bot _).trans_le bot_le)).trans ((E.T.ℓ q).map_le ..)

set_option maxHeartbeats 800000 in
theorem exists_frame [Finite α] {S : D.Sheet} {M} (built : S.IsBuilt) (good : E.terms.Good (Formal.gen M)) (src : ∀ x ∈ M.gen, x.src = none) (lt : K < N) {k : α → ℕ} {b : α → _}
    (clears : ∀ i, D.Clears K (k i) (b i)) :
    ∃ F : Frame E.T.𝒰 N (K + 1) (fun q => {x | (E.ρ q).val x = 1}) (fun q => .range fun i => (k i • (E.L q).h, b i q)) (read S M),
      ∀ q, Nonempty (Blocks (E.S q.1) (E.F q.1).gens (E.ρ q).val (parts D S.ω q) (F.lattice q)) := by
  have := good.1.fintype
  have sound : S.IsSound := by obtain ⟨B⟩ := built; exact B.isSound
  have one (q J x) (e : (E.ρ q).val x = 1) : onColumns J (S.carrier q).fn x = 1 := (congrArg (onColumns J ((D.times q).act TestsBoundedBy.odd)) e).trans (map_one _)
  refine ⟨⟨S.reading.top M, S.reading.bot M, fun q => (S.free M q).along ((S.reading.regrades q).onColumns _), fun q => (S.carrier q).isMap_mat (S.entries M), rfl,
    fun q _ => S.top_le M q _, fun q _ => S.finite_free M q _, fun q x e => ⟨one q _ x e, one q _ x e⟩, fun n m => ?_, ?_, sound.moved good lt clears (A := S.wide M) (built.near src _ _)⟩,
    fun q => ⟨(D.times q).x, fun s u ξ => (E.F q.1).eq s u ▸ (D.times q).x_mul s u ξ, ((D.times q).pi (M.gen × Fin S.k)).mul, fun _ _ _ => rfl, Prod.snd, fun p x => x.1 = p.1,
      fun a p => (E.ρ q).deg (E.ψ q a - (S.shift M q p.1 + E.base p.2 q)), (S.free M q).along ((S.reading.regrades q).onColumns _), fun _ => S.finite_free M q _,
        fun _ => iSup_congr fun _ => ?_, fun _ => rfl, rfl⟩⟩
  · exact .trans (congrArg₂ (gap _) (funext fun q => congrArg (S.wide M q).row (E.eq n m q)) (funext fun q => congrArg ((S.carrier q).top (E.ω q) M).row (E.eq n m q))) (built.near src _ _)
  · rw [Robustness.Bridge.gap_eq E.gauge]
    exact ((E.T.len_lim ..).trans (congrArg (E.T.len · _) (funext fun q => congrArg (S.free M q).row (E.eq N (mem_Icc.2 (by omega)) q)))).trans_ne (S.bounded_free M _ _)
  simp only [← (E.F q.1).eq, Set.image_empty]; rfl

end FormsAsCovers.Summit.Robustness.Whole

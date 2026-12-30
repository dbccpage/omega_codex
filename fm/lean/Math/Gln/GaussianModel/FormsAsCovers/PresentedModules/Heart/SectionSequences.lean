import Gln.GaussianModel.FormsAsCovers.SheafTests.DivisorAlgebra.StructureSheaf
import Gln.GaussianModel.FormsAsCovers.NearClass.InverseImage.ProductValues

noncomputable section
namespace FormsAsCovers.Language
open CategoryTheory Limits Filter Topology Function Grand Grand.GradedComplexes RamanujanBound RamanujanBound.Axes RamanujanBound.Free Finset FormsAsCovers.Tests
open scoped ENNReal NNReal

section
variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} {𝔸 : Axes 𝒜 r}
  {g : G} {I R' : Type} {R : I → Type} [∀ i, Ring (R i)] [Ring R']

theorem good_of_joint {C : Type*} [Category C] [Abelian C] {M : GrMod 𝒜 C} (U : ∀ i, C ⥤ ModuleCat.{0} (R i)) [∀ i, (U i).Additive] [∀ i, PreservesFiniteLimits (U i)]
    [∀ i, PreservesFiniteColimits (U i)] (joint : ∀ {X Y} (f : X ⟶ Y), (∀ i, (U i).map f = 0) → f = 0) (h : ∀ i (n : ℕ), 𝔸.Good (M.map (U i)) (g + n • 𝔸.h))
    (U' : C ⥤ ModuleCat.{0} R') [U'.Additive] [PreservesFiniteLimits U'] [PreservesFiniteColimits U'] : ∀ n : ℕ, 𝔸.Good (M.map U') (g + n • 𝔸.h) := by
  have key {X : RamanujanBound.Variety (ZMod 0)} (E : X.Sheaf C) (s : Fin (r + 1) → X.Form) (p g) (h : ∀ i, (E.mod (U i)).KoszulExact s p g) : (E.mod U').KoszulExact s p g := by
    have m (T V : Finset _) : Koszul.coef (fun j => (s j).val) V T ∈ X.deg (g + ∑ i ∈ V, (s i).deg - (g + ∑ i ∈ T, (s i).deg)) :=
      sum_mem fun i m => by
        split_ifs with e
        · exact zsmul_mem (by simpa [← e, m] using (s i).mem) _
        · exact zero_mem _
    have move {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] {p : ι → X.G} {q : κ → X.G} {r : μ → X.G} {f g} (h : ∀ i, (E.mod (U i)).Solves q f g)
        (hf : ∀ i j, f i j ∈ X.deg (q j - p i)) (hg : ∀ j l, g j l ∈ X.deg (r l - q j)) : (E.mod U').Solves q f g := by
      simp only [GrMod.solves_iff _ hf hg, implies_iff] at h ⊢
      rw [joint _ h, U'.map_zero]
    simp only [Variety.Mod.koszulExact_iff_solves] at h ⊢
    refine move h m (r := Sum.elim (fun T => g + ∑ i ∈ T, (s i).deg) fun T => g + ∑ i ∈ T.1, (s i).deg) (fun T => Sum.rec (m T) fun V => ?_)
    by_cases e : T = V <;> simp [e, X.one_mem]
  exact (good_iff_koszul (rayElements ..)).2 fun n p => key _ _ _ _ fun i => (good_iff_koszul (rayElements ..)).1 (h i) n p

abbrev famMod (M : ∀ i, GrMod 𝒜 (ModuleCat.{0} (R i))) : GrMod 𝒜 (Tests.Limit.Fam R) where
  obj a i := (M i).obj a
  act a b := .mk' (fun x i => (M i).act a b x) fun _ _ => funext fun i => ((M i).act a b).map_add ..
  act_of_ne m n := funext fun i => (M i).act_of_ne m n
  act_one a := funext fun i => (M i).act_one a
  act_mul c y m e := funext fun i => (M i).act_mul c y m e

variable (𝔸) in
def HasSheaf (N : Set G) (f : G → ℝ) : Prop := ∃ (R : Type) (_ : Ring R) (_ : Algebra ℚ R) (_ : BigLength R) (M : GrMod 𝒜 (ModuleCat.{0} R)),
  ∀ g ∈ N, 𝔸.Good M g ∧ elen (M.obj g) = .ofReal (f g)

theorem HasSheaf.limit {N : Set G} {f : I → G → ℝ} {l : G → ℝ} (h : ∀ i, HasSheaf 𝔸 N (f i)) (up : ∀ g ∈ N, ∀ n : ℕ, g + n • 𝔸.h ∈ N) {𝒰 : Ultrafilter I}
    {w : I → ℝ} (pos : ∀ i, 0 ≤ w i) (lim : ∀ g ∈ N, Tendsto (fun i => w i * f i g) 𝒰 (𝓝 (l g))) : HasSheaf 𝔸 N l := by
  choose R _ _ _ M h using h
  obtain ⟨S, _, a, _, Φ, _, _, len⟩ := Near.Inverse.exists_values R 𝒰 fun i => (w i).toNNReal
  have := Φ.preservesFiniteLimits_of_preservesHomology; have := Φ.preservesFiniteColimits_of_preservesHomology
  refine ⟨S, _, a, ‹_›, (famMod M).map Φ, fun g m => ⟨?_, len _ _ ENNReal.ofReal_ne_top ((ENNReal.tendsto_ofReal (lim g m)).congr fun i => ?_)⟩⟩
  · simpa only [zero_smul, add_zero] using good_of_joint (M := famMod M) (Tests.Limit.ev R) (fun _ => funext) (fun i n => (h i _ (up g m n)).1) Φ 0
  · exact (ENNReal.ofReal_mul (pos i)).trans (congrArg _ (h i g m).2.symm)

end

variable {P ι : Type} {Y : Space P} {d : ℕ}

variable (Y ι) in
def _root_.FormsAsCovers.Tests.Space.family : Space (ι × P) where
  Convex := {
    carrier := {U | ∀ i, curry U i ∈ Y.Convex}
    zero_mem' _ := Y.Convex.zero_mem
    add_mem' h k i := Y.Convex.add_mem (h i) (k i)
    smul_mem' c _ h i := Y.Convex.smul_mem c.2 (h i) }
  sup_mem h k i := Y.sup_mem (h i) (k i)

def _root_.FormsAsCovers.Tests.Filtration.family {A : ι → Type} [∀ i, Ring (A i)] (F : ∀ i, Filtration Y d (A i)) : Filtration (Y.family ι) d (∀ i, A i) :=
  let cen (x : ∀ i, Subring.center (A i)) : Subring.center (∀ i, A i) :=
    ⟨(x ·), Subring.mem_center_iff.2 fun s => funext fun i => Subring.mem_center_iff.1 (x i).2 (s i)⟩
  { sec D := .pi .univ fun i => (F i).sec (curry D i)
    one h i _ := (F i).one fun _ => h _
    mul h k i m := (F i).mul (h i m) (k i m)
    X := cen fun i => (F i).X
    mem i _ := (F i).mem
    IsChart L y := ∃ x : ∀ i, Fin (d + 1) → Subring.center (A i), (∀ i, (F i).IsChart (curry L i) (x i)) ∧ y = fun j => cen (x · j)
    params h := by
      choose x ch m ex using fun i => (F i).params (h i)
      have ev i (c : _ → ∀ i, A i) S : Koszul.d (fun j => cen (x · j)) c S i = Koszul.d (x i) (c · i) S := map_koszul (Pi.evalAddMonoidHom A i) (fun _ _ => rfl) c S
      refine ⟨fun j => cen (x · j), ⟨x, ch, rfl⟩, fun j i _ => m i j, fun Q q c e mc me z => ?_⟩
      choose b f mb mf w using fun i => ex i _ (q i) (c · i) (e · i) (mc · i trivial) (me · i trivial) (funext fun S => (ev i c S).symm.trans congr($z S i))
      exact ⟨fun S => (b · S), fun S => (f · S), fun S i _ => mb i S, fun S i _ => mf i S, funext₂ fun S i => (congrArg (· + _) (ev i _ S)).trans (congrFun (w i) S)⟩
    skoda u v m := by
      choose a ma b mb f mf e using fun i => (F i).skoda (u i) (v i) (m i trivial)
      exact ⟨a, fun i _ => ma i, b, fun i _ => mb i, f, fun i _ => mf i, funext e⟩ }

variable {A Λ M : Type} [Ring A] {F : Filtration Y d A} [Ring Λ] [Algebra ℚ Λ] [AddCommGroup M] [Module Λ M] [Module A M] [SMulCommClass A Λ M]
  (W : F.Mod Λ M) (ℓ : QuaternionForms.Gauge Λ)

def length (D : P → ℝ) : ℝ≥0∞ := ℓ (W.N D) ((W.N D).map (DistribSMul.toLinearMap Λ M F.X.1))

open Transport ModuleCat.Algebra in
theorem hasSheaf (H : Y.Convex) (fin : ∀ g : Y.under H, length W ℓ g ≠ ∞) : HasSheaf (F.axes H) {g | g.1 ∈ Y.Convex} fun g => (length W ℓ g).toReal := by
  have len (a : Y.under H) : Transport.size ℓ ((W.graded H).obj a) = length W ℓ a := (ℓ.top_bot_quotient (W.multiples a)).trans (ℓ.top_comap_subtype ..)
  obtain ⟨ι, _, mem⟩ : ∃ (ι : Type) (_ : Infinite ι), ∀ a, modest ℓ ι ((W.graded H).obj a) := ⟨ℕ ⊕ Σ a : Y.under H, W.Part a, inferInstance, fun a =>
    ⟨len a ▸ fin a, Cardinal.mk_le_of_injective (f := fun x => .inr ⟨a, x⟩) fun _ _ => by simp⟩⟩
  obtain ⟨C, ⟨Φ⟩⟩ := exists_lenCat ℚ (modest ℓ ι).FullSubcategory
  let E := Transport.inside (modest ℓ ι) (W.graded H) mem
  have good {g} h := good_transfer (M := E) (U := (modest ℓ ι).ι) (W.good (g := g) h) (Φ.toFunctor ⋙ C.enlarge.F)
  refine ⟨C.enlarge.R, inferInstance, inferInstance, inferInstance, E.map (Φ.toFunctor ⋙ C.enlarge.F), fun g h =>
    ⟨by simpa only [zero_smul, add_zero] using good h 0, (C.enlarge.elen_obj _).trans (congrArg _ ?_)⟩⟩
  dsimp only; rw [← len]
  exact (len_obj Φ.toFunctor _).trans (one_mul _)

theorem hasSheaf_add (H : Y.Convex) {Q} (q : Q ∈ Y.Convex) (fin : ∀ g : Y.under H, length W ℓ (g + Q) ≠ ∞) :
    HasSheaf (F.axes H) {g | g.1 ∈ Y.Convex} fun g => (length W ℓ (g + Q)).toReal :=
  hasSheaf ⟨fun D => W.N (D + Q), fun s v => add_assoc _ _ Q ▸ W.smul s v, fun c m => by simpa only [add_right_comm] using W.exact c (add_mem m q)⟩ ℓ H fin

theorem hasSheaf_term (H : (Y.family ι).Convex) (i : ι) (fin : ∀ g : Space.under H, length W ℓ (curry g.1 i) ≠ ∞) :
    HasSheaf ((Filtration.family fun _ : ι => F).axes H) {g | g.1 ∈ (Y.family ι).Convex} fun g => (length W ℓ (curry g.1 i)).toReal :=
  let _ : Module (ι → A) M := .compHom M (Pi.evalRingHom _ i)
  have : SMulCommClass (ι → A) Λ M := ⟨fun s => smul_comm (s i)⟩
  hasSheaf (F := .family fun _ : ι => F) (M := M)
    ⟨fun D => W.N (curry D i), fun s v => W.smul (s i trivial) v, by rintro _ _ _ ⟨x, c, rfl⟩ q; exact W.exact (c i) (q i)⟩ ℓ H fin

end FormsAsCovers.Language

import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.HilbertFunctional.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.HilbertFunctional.EventualChartMaps
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.HodgeBound.FiniteTest

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Model
open CategoryTheory RamanujanBound RamanujanBound.Axes FormsAsCovers.Language Transport Filter Topology Robustness Robustness.Hodge Robustness.ExactTestTheory
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Tests.Filtration (of_mem)
open Language.Thick (coh)

variable {P I : Type} [Divisors P] {d : ℕ} {X₀ X : Summit.Model P d} {ρ : P → P}

structure Shift (Y₀ : X₀.Over) (Y : X.Over) (ρ : P → P) where
  isPull : IsPull (P := P) (· ∘ ρ)
  ring : Y₀.Ring →+* Y.Ring
  mem {u s} : s ∈ Y₀.all.sec u → ring s ∈ Y.all.sec (u ∘ ρ)
  proper {H H'} (m : H.1 ∘ ρ ∈ Deg H') : Tests.Filtration.Map.IsProper (⟨isPull.deg m, ring, mem⟩ : Y₀.all.Map Y.all H H')

def EventualHom.shift (f : X₀.EventualHom X (· ∘ ρ)) (Y : X.Over) (c : Change X₀.k X₀.F Y.K Y.F) (e : f.Extends c Y.change) : Shift (X₀ := X₀) ⟨Y.K, Y.F, c⟩ Y ρ :=
  ⟨f.isPull, e.ring, e.mem_sec, e.isProper⟩

namespace Shift

def refl (Y : X.Over) : Shift Y Y id := ⟨(Hom.refl X).isPull, Y.again.ring, Y.again.mem_sec, Y.again.isProper⟩

section
variable {Y₀ : X₀.Over} {Y : X.Over} (e : Shift Y₀ Y ρ) {H H' : (convex P).Convex} (m : SameDegrees H H' ρ) {R : Type} [Ring R] [BigLength R] (E : (Y.all.axes H').Mod R)

abbrev deg : Deg H →ₗ[ℝ] Deg H' := e.isPull.deg m.mem

abbrev map (m : H.1 ∘ ρ ∈ Deg H') : Y₀.all.Map Y.all H H' := ⟨e.isPull.deg m, e.ring, e.mem⟩

abbrev cx : (Y.all.axes H').Mod R ⥤ (Y₀.all.axes H).Mod R := direct (A := Y.all.rich H') (e.proper m.mem).axes m.ample

theorem nonempty_coh_cx_iso_res (j) : Nonempty (coh j ((e.cx m).obj E) ≅ (e.map m.mem).res (coh j E)) := coh_direct ..

theorem chi_directImage : ((e.cx m).obj E).obj.chi = fun g => E.obj.chi (e.deg m g) := funext fun _ => by simp only [Large.chi, hl_directImage]; rfl

theorem size_directImage (h) : size h ((e.cx m).obj E) = size (e.deg m h) E := size_direct ..

theorem defect_directImage (h) {g : Deg H} {s} (mem : s ∈ Y₀.all.sec g) :
    loss h g (Y₀.all.of g s) ((e.cx m).obj E) = loss (e.deg m h) (e.deg m g) (Y.all.of (e.deg m g) (e.ring s)) E := by
  rw [loss_eq_sum, loss_eq_sum]
  refine Finset.sum_congr rfl fun n _ => (hasSum_lossAt ..).unique ((hasSum_lossAt ..).congr_fun fun j => ?_)
  obtain ⟨i⟩ := e.nonempty_coh_cx_iso_res m E j
  have iso := (GrMod.isIso_iff i.hom).1 inferInstance
  rw [isoError_eq, ← rank_comp_mono _ (i.hom.app _), i.hom.comm, rank_epi_comp, len_congr (asIso (i.hom.app _)), len_congr (asIso (i.hom.app _)), ← isoError_eq,
    ← map_nsmul, ← map_add]
  exact congrArg isoError ((GrMod.restrict_act _ _ _ _ (by simpa using of_mem (F := Y₀.all) g s)).trans (congrArg _ ((e.map m.mem).alg_of mem)))

theorem thinOf_cx_le (h θ) : thinOf h θ ((e.cx m).obj E) ≤ thinOf (e.deg m h) θ E := by
  refine thin_le_of (thin_nonneg ..) ?_
  rintro _ ⟨g, s, k, unit, rfl⟩ i
  have mem := Tests.Filtration.value_mem i
  rw [← Tests.Filtration.of_value i]
  rw [Tests.Filtration.value_of k] at mem ⊢
  rw [e.defect_directImage m E h mem, thinOf, ← map_smul]
  exact loss_le_thin (U := injective Y H') ⟨e.deg m (θ • h), _, e.mem mem, unit.map _, rfl⟩ (of_mem ..)

variable {E}

theorem isAlong_cx (k : IsAlong E) : IsAlong ((e.cx m).obj E) := fun h g n pos =>
  (@k (e.deg m h) (e.deg m g) (e.isPull.convex n) fun x => pos (ρ x)).congr' (eventually_nhdsWithin_of_forall fun δ z => by
    dsimp only; rw [e.defect_directImage m E h (g := δ • g) (Y₀.all.one (smul_nonneg (le_of_lt z) pos)), map_one, map_smul])

theorem belongs_directImage {Z Z' : Set (P → ℝ)} (k : Belongs Z' E) (maps : ∀ z ∈ Z, 0 ≤ z ∧ z ∘ ρ ∈ Z') : Belongs Z ((e.cx m).obj E) := by
  have nef : e.deg m ((convex P).polar H) ∈ (Y.all.rich H').nef := e.isPull.convex H.2
  refine belongs_iff.2 ⟨squeeze_zero (fun _ => thin_nonneg ..) (e.thinOf_cx_le m E _) (tendsto_thin ample_polar nef k.1), fun g i => ?_⟩
  obtain ⟨z, i⟩ := maps _ i
  refine kills_direct _ _ rfl ?_ ((belongs_iff.1 k).2 (e.deg m g) i)
  exact (congrArg _ (ite_eq_left z)).trans (((e.map m.mem).alg_of (g := g) (Y₀.all.one z)).trans
    ((congrArg _ (map_one _)).trans (ite_eq_left (show 0 ≤ (e.deg m g).1 from fun x => z (ρ x))).symm))

end

variable (e : Shift X₀.self X.self ρ) {l : Filter I} {H : I → (convex P).Convex} {p : ∀ i, Deg (H i)} {Z Z' : I → Set (P → ℝ)} {t : ∀ i, Test (H i)} {a : ℝ}

theorem relabel_eq {H} (m : SameDegrees H H ρ) : relabel ρ = e.deg m := funext fun g => dite_eq_left (e.deg m g).2

include e

theorem full (m : ∀ i, SameDegrees (H i) (H i) ρ) (h : HasFull X₀ l p t a) : HasFull X l (relabel ρ <| p ·) (ExactTestTheory.moved ρ <| t ·) a :=
  Eventually.mono h fun i k R _ _ _ E along => by simpa only [ExactTestTheory.moved, e.relabel_eq (m i), chi_directImage, size_directImage] using! k (e.isAlong_cx (m i) along)

theorem deep (m : ∀ i, SameDegrees (H i) (H i) ρ) (maps : ∀ i, ∀ z ∈ Z i, 0 ≤ z ∧ z ∘ ρ ∈ Z' i) (h : HasDeep X₀ l p Z t a) :
    HasDeep X l (relabel ρ <| p ·) Z' (ExactTestTheory.moved ρ <| t ·) a := fun ι 𝒰 s lim R _ _ _ E deep mem ε z => by
  simp only [e.relabel_eq (m _)] at deep
  refine (h lim R (E := fun i => (e.cx (m _)).obj (E i)) (fun δ y => (deep δ y).mono fun θ k => k.mono fun i => le_trans ?_)
    (mem.mono fun i k => e.belongs_directImage _ k (maps _)) ε z).mono fun i k => ?_
  · rw [gaugeOf, size_directImage]; exact add_le_add (e.thinOf_cx_le ..) le_rfl
  · simpa only [ExactTestTheory.moved, e.relabel_eq (m _), chi_directImage, size_directImage] using! k

end FormsAsCovers.Summit.Model.Shift

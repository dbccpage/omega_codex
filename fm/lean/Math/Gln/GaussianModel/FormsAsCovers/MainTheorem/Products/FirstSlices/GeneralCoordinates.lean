import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FirstSlices.KoszulRankOnRay
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Flat.NoCommonZero

noncomputable section

namespace FormsAsCovers.Summit.Products.First

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit RamanujanBound Finset Tests.Filtration Transport
open Summit.Model (dim IsExactAt koszul koszul_apply)

theorem exact_retract {G B S R : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [Ring R] {r : ℕ}
    {𝔸 : Axes 𝒜 r} {M N : GrMod 𝒜 (ModuleCat.{0} R)} {g} (h : IsExactAt 𝔸 M g) (i : N ⟶ M) (p : M ⟶ N)
    (e : ∀ (n : ℕ) v, p.app (g + n • 𝔸.h) (i.app _ v) = v) : IsExactAt 𝔸 N g := by
  have comm {M N : GrMod 𝒜 (ModuleCat.{0} R)} (f : M ⟶ N) a v T : koszul 𝔸 N a (fun T => f.app _ (v T)) T = f.app _ (koszul 𝔸 M a v T) := by
    simp only [koszul_apply, map_sum, map_zsmul]; exact sum_congr rfl fun _ _ => congrArg _ congr($(f.comm ..) _).symm
  refine fun v => ⟨fun z => ?_, by rintro ⟨v, rfl⟩; exact Model.koszul_koszul v⟩
  obtain ⟨w, k⟩ := (h fun T => i.app _ (v T)).1 (funext fun T => by rw [comm, z]; exact map_zero _)
  exact ⟨fun T => p.app _ (w T), funext fun T => by rw [comm, k, e]⟩

variable {P κ : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} (Y : X.Over) {H : (convex P).Convex} {h : Deg H}

theorem exists_units (H) : ∃ t : ℝ → Subring.center Y.Ring, (∀ u, (t u).1 ∈ Y.all.sec 0) ∧
    Pairwise fun u v => IsUnit (Y.all.cen (0 : Deg H) (t u) - Y.all.cen (0 : Deg H) (t v)) := by
  obtain ⟨t, unit⟩ := Model.exists_constants (Y.variety 0)
  let f (c : Model.constants (Y.variety 0)) : Subring.center Y.Ring :=
    ⟨fun _ => c.1.1, Subring.mem_center_iff.2 fun s => funext fun n => Subring.mem_center_iff.1 c.1.2 (s n)⟩
  have mem c : (f c).1 ∈ Y.all.sec (0 : Deg H) := by
    obtain ⟨a, e⟩ := c.2
    exact (funext fun _ => e : Y.const (fun _ => a) = f c) ▸ Y.const_mem_sec _
  let φ : Model.constants (Y.variety 0) →+* Subring.center (Y.all.Alg H) := .mk' ⟨⟨fun c => Y.all.cen 0 (f c), Subtype.ext of_one⟩,
    fun a b => Subtype.ext (of_mul (mem a) (mem b) (add_zero _))⟩ fun a b => Subtype.ext (of_add (mem a) (mem b))
  exact ⟨f ∘ t, fun _ => mem _, fun u v n => (congrArg IsUnit (map_sub φ (t u) (t v))).mp ((unit n).map φ)⟩

variable {Y}

theorem exists_normal [Countable κ] (amp : IsAmple (Y.all.rich H) h) {M N : Y.Mod H} (reg : Model.Over.IsRegular M) (lat : ∀ a, IsLat Y.C (N.obj a))
    (i : N ⟶ M) (p : M ⟶ N) (split : ∀ a : Deg H, IsConvex a.1 → ∀ v, p.app a (i.app a v) = v) {g : κ → Deg H} (c : ∀ q, IsConvex (g q).1) (j : ℕ) :
    ∃ x : Fin j → Subring.center Y.Ring, (∀ i, (x i).1 ∈ Y.all.sec h) ∧ ∀ q b, g q + j • h = b → (Rk ⊤ (⨆ i, (multiples N h (Y.all.cen h (x i))).1 b)).toReal =
        (fwdDiff h)^[j] (fun a => (Rk (⊤ : Submodule Y.Cᵐᵒᵖ (N.obj a)) ⊥).toReal) (g q) := by
  obtain ⟨t, zero, unit⟩ := exists_units Y H
  obtain ⟨n, span⟩ := Y.all.exists_span (g := h) amp.nef
  obtain ⟨y, -, mem, e⟩ := (Y.all.exists_params (g' := h) amp.nef).choose_spec.2.1
  simp only [e] at span
  let 𝔸 := amp.axesOf (fun i => Y.all.of h (y i)) (fun _ => of_mem ..) fun i z => (Subring.mem_center_iff.1 (Y.all.cen h (y i)).2 z).symm
  have same := IsAmple.same (𝔸' := 𝔸) amp fun i => ⟨n, span _ (SetLike.pow_mem_graded n ((Y.all.axes H).mem i))⟩
  have nef q (n : ℕ) : g q + n • h ∈ (Y.all.rich H).nef := add_mem (c q) (nsmul_mem amp.nef n)
  obtain ⟨u, len⟩ := exists_sequence (𝔸 := 𝔸) (g := g) (fun _ => of_mem ..) unit j lat fun q n => exact_retract
    (Model.isExactAt_of_good (𝔸 := 𝔸) amp.nef (fun a k => Language.good_of_noZero same.1 same.2 (reg a k)) (nef q n)) i p
    fun k => split _ (add_mem (nef q n) (nsmul_mem amp.nef k))
  let x (k : ℕ) := ∑ i : Fin (d + 1), t (u k) ^ i.1 * y i
  have val k : Y.all.value (pencil 𝔸 (Y.all.cen 0 (t (u k)))).1 = x k := by
    simp only [pencil, x]; push_cast
    simp only [map_sum, map_mul, map_pow]
    exact sum_congr rfl fun i _ => congr($(value_of (g := (0 : Deg H)) (zero _)) ^ _ * $(value_of (mem i)))
  have deg k := pencil_mem 𝔸 (c := Y.all.cen 0 (t (u k))) (of_mem ..)
  have eq k : Y.all.cen h (x k) = pencil 𝔸 (Y.all.cen 0 (t (u k))) := Subtype.ext (show Y.all.of h (x k).1 = _ from val k ▸ of_value (deg k))
  refine ⟨(x ·), fun k => val k ▸ value_mem (deg k), fun q b e => .trans ?_ ((len q 0 b (by rwa [zero_add])).trans (by rw [zero_smul, add_zero]; rfl))⟩
  simp only [eq]; congr 2
  exact le_antisymm (iSup_le fun i => le_iSup₂_of_le i.1 i.2 le_rfl) (iSup₂_le fun i l => le_iSup_of_le ⟨i, l⟩ le_rfl)

end FormsAsCovers.Summit.Products.First

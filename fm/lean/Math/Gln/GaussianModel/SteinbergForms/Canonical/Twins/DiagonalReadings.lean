import Gln.GaussianModel.SteinbergForms.Canonical.Twins.Sections

noncomputable section
namespace SteinbergForms.Canonical.PairedFactors
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filling Filter Topology Finset
open Cover.Lengths (Reads value)

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {X : Target Y} {ι : Type} [Finite ι]
  {S T U : Set Site} {A B : Y.Pt → K.Sub ι} {g : Equiv.Perm Site} {w u : Width} {b τ θ d : ℝ} {ψ χ : Cell X.G} {R N : Stalk K X.G X.P} {r r' : Reader X}
set_option linter.unusedSectionVars false

variable (X) in
structure Line (U : Set Site) (B : Y.Pt → K.Sub ι) (w : Width) (b τ : ℝ) where
  {m : ℕ}
  L : Fin m → Stalk K X.G X.P
  χ : Fin m → Cell X.G
  d : ℝ
  sites : Set Site
  {κ : Type}
  [finite : Finite κ]
  E : K.Sub κ
  f : K.Map ι κ
  countable : U.Countable
  fam : Fam Y U B
  fits (j) : X.V.Fits (L j) (χ j)
  apart : Pairwise fun i j => Disjoint (L i).sites (L j).sites
  pos : 0 < d
  on (j) : (L j).sites ⊆ sites
  subset : sites ⊆ U
  on_f : On U f.graph
  on_E : On (U \ sites) E
  width_le : ∑ j, ((L j).width + X.V.bound • (χ j).peak) ≤ w
  peak_le (i) : X.V.bound * ∑ j, (χ j).peak i ≤ τ
  rk_le : rk E * ∏ j, ((L j).unit * (χ j).area) ≤ b
  range_le : f.range ≤ E ⊓ (univ.inf fun j => (L j).space).pow _
  le (y) : f.preimage ((univ.sup fun j => (L j).K (X.pt y) ((χ j).lower d)).pow _) ≤ B y

namespace Line
variable (ℓ : Line X U B w b τ)
attribute [instance] finite

def Γ (Δ : K.Sub Unit) := ℓ.f.preimage (Δ.pow _)
def ker (y : Y.Pt) := univ.sup fun j => (ℓ.L j).K (X.pt y) ((ℓ.χ j).lower ℓ.d)

theorem le_ker (j y) : (ℓ.L j).K (X.pt y) ((ℓ.χ j).lower ℓ.d) ≤ ℓ.ker y := le_sup_of_le (mem_univ j) le_rfl
theorem on_ker (y) : On ℓ.sites (ℓ.ker y) := Class.finsetSup _ fun j _ => On.mono ((ℓ.L j).on_K ..) (ℓ.on j)

theorem fam_ker (d : Disjoint Y.sites U) : Fam Y U ℓ.ker :=
  .finsetSup fun j _ => have l := (ℓ.on j).trans ℓ.subset; (X.fam (X.lower (ℓ.fits j) _) (d.mono_right l)).mono l

theorem Γ_le {Δ Z y} (l : Δ ≤ ℓ.ker y ⊔ Z) (o : On Uᶜ Z) : ℓ.Γ Δ ≤ B y ⊔ Z.pow ι := by
  have := ℓ.on_f; have := ℓ.on_ker; have := ℓ.subset
  grw [Γ, l, pow_sup, preimage_sup_pow _ _ _ o, ker, ℓ.le]

theorem excess_pow_sections_le_rank_mul {C Δ : K.Sub Unit} (c : On Uᶜ C) (o : On (Uᶜ ∪ ℓ.sites) Δ) : exc (C.pow ι) (ℓ.Γ Δ) ≤ rk ℓ.E * exc ((univ.inf fun j => (ℓ.L j).space) ⊓ C) Δ := by
  have := ℓ.on_f; have := ℓ.on_E; have a j := On.mono (ℓ.L j).on_space (ℓ.on j)
  have k := HodgeMetricFramesVote.excess_mul_pow (X := ℓ.E) (Y := ⊥) (A := (univ.inf fun j => (ℓ.L j).space) ⊓ C) (by sites) (by sites) (by sites) o
  simp only [bot_inf_eq, bot_sup_eq, excess_bot₂] at k
  grw [Γ, FilledFibreForms.excess_preimage₄, HodgeMetricFramesVote.image_pow (by sites), ℓ.range_le, ← k, pow_inf, inf_assoc]; gcongr; exact inf_le_right

include ℓ in
theorem corank (y) : exc ⊤ (B y) ≤ b := by
  have k := ℓ.excess_pow_sections_le_rank_mul (C := ⊤) (Class.top _) (On.inr (ℓ.on_ker y))
  have := rk_nonneg ℓ.E
  have e (s : Finset _) : exc (s.inf fun j => (ℓ.L j).space) (s.sup fun j => (ℓ.L j).K (X.pt y) (ℓ.χ j)) ≤ ∏ j ∈ s, ((ℓ.L j).unit * (ℓ.χ j).area) := by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons j s m h =>
      have d i (k : i ∈ s) := ℓ.apart (ne_of_mem_of_not_mem k m).symm
      have := HodgeMetricFramesVote.excess_mul_pow (X := s.inf fun j => (ℓ.L j).space) (Y := s.sup fun j => (ℓ.L j).K (X.pt y) (ℓ.χ j))
        (Class.finsetInf _ fun i k => On.compl (ℓ.L i).on_space (d i k)) (Class.finsetSup _ fun i k => On.compl ((ℓ.L i).on_K ..) (d i k)) (ℓ.L j).on_space
        ((ℓ.L j).on_K (X.pt y) (ℓ.χ j))
      rw [prod_cons, ← X.exc_K (ℓ.fits j) (X.pt y), mul_comm, inf_cons, sup_cons]
      exact le_trans (excess_mono₃ (by rw [pow_unit, inf_comm]) (by simp [le_sup_of_le_left, le_sup_of_le_right])) (this.trans (mul_le_mul_of_nonneg_right h (exc_nonneg ..)))
  replace e := (excess_mono₃ le_rfl (show _ ≤ ℓ.ker y from Finset.sup_mono_fun fun j _ => (ℓ.L j).K_anti _ ((ℓ.χ j).lower_le_self _))).trans (e univ)
  grw [pow_top, inf_top_eq, e, ℓ.rk_le] at k
  exact (excess_mono₃ le_rfl (ℓ.le y)).trans k

theorem isStar {k} (m : R ∈ X.V.frames) (N : Fin k → Stalk K X.G X.P) (β : Fin k → Cell X.G) (f : ∀ i, X.V.Fits (N i) (β i)) (off : Disjoint R.sites U)
    (root : ∀ i, Disjoint (R.sites ∪ U) (N i).sites) (apart : Pairwise fun i j => Disjoint (N i).sites (N j).sites)
    (wide : ∀ j, τ + X.V.bound * ∑ i, (β i).peak j ≤ R.width j) : X.V.IsStar R (Fin.append N ℓ.L) (Fin.append β ℓ.χ) := by
  have l j := (ℓ.on j).trans ℓ.subset
  have d j i : Disjoint (ℓ.L j).sites (N i).sites := (root i).mono_left ((l j).trans (by simp))
  refine ⟨m, fun j => by simp [Fin.sum_univ_add]; linarith [wide j, ℓ.peak_le j], Fin.addCases (by simpa) (by simpa using ℓ.fits),
    Fin.addCases (by simpa using fun i => (root i).mono_left (by simp)) (by simpa using fun j => off.mono_right (l j)), fun i j => ?_⟩
  cases i using Fin.addCases <;> cases j using Fin.addCases <;> simp only [Fin.append_left, Fin.append_right]
  exacts [fun h => apart (by simpa using h), fun _ => (d _ _).symm, fun _ => d _ _, fun h => ℓ.apart (by simpa using h)]

theorem on_star {k N Δ} {β : Fin k → Cell X.G} (h : Star X.V R (Fin.append N ℓ.L) (Fin.append β ℓ.χ) Δ) (a : R.sites ⊆ S) (c : ∀ i, (N i).sites ⊆ S) :
    On (S ∪ ℓ.sites) Δ := On.mono h.on <| Set.union_subset (a.trans (by simp)) <| Set.iUnion_subset <|
  Fin.addCases (by simpa using fun i => (c i).trans (by simp)) (by simpa using fun j => (ℓ.on j).trans (by simp))

theorem star {k N Δ} {β : Fin k → Cell X.G} (h : Star X.V R (Fin.append N ℓ.L) (Fin.append β ℓ.χ) Δ) (off : Disjoint R.sites U)
    (root : ∀ i, Disjoint (R.sites ∪ U) (N i).sites) (le : R.width + (w + ∑ i, ((N i).width + X.V.bound • (β i).peak)) ≤ u) :
    exc ((R.space ⊓ univ.inf fun i => (N i).space).pow ι) (ℓ.Γ Δ) ≤ b * (R.unit * X.G.vol u * ∏ i, ((N i).unit * (β i).area)) := by
  have s := (excess_mono₃ (show (univ.inf fun j => (ℓ.L j).space) ⊓ (R.space ⊓ univ.inf fun i => (N i).space) ≤ _ from le_inf (by order) <| Finset.le_inf <|
    Fin.addCases (fun i _ => by grw [Fin.append_left, Finset.inf_le (mem_univ i)]; order) fun j _ => by grw [Fin.append_right, Finset.inf_le (mem_univ j)]; order)
    le_rfl).trans h.le
  simp only [Fin.sum_univ_add, Fin.prod_univ_add, Fin.append_left, Fin.append_right] at s
  have := R.on_space; have o i := (N i).on_space; have := rk_nonneg ℓ.E; have := R.unit_pos
  have z : 0 ≤ R.width + (∑ i, ((N i).width + X.V.bound • (β i).peak) + ∑ j, ((ℓ.L j).width + X.V.bound • (ℓ.χ j).peak)) :=
    have k (N : Stalk K X.G X.P) (β : Cell X.G) : 0 ≤ N.width + X.V.bound • β.peak := fun i =>
      add_nonneg (N.width_pos i).le (mul_nonneg X.bound_pos.le (β.peak_nonneg i))
    add_nonneg (fun i => (R.width_pos i).le) (add_nonneg (sum_nonneg fun _ _ => k _ _) (sum_nonneg fun _ _ => k _ _))
  grw [add_comm w, ← ℓ.width_le] at le
  have := X.G.vol_nonneg (z.trans le)
  have : 0 ≤ ∏ i, ((N i).unit * (β i).area) := prod_nonneg fun i _ => mul_nonneg (N i).unit_pos.le (by simp)
  have : 0 ≤ ∏ j, ((ℓ.L j).unit * (ℓ.χ j).area) := prod_nonneg fun j _ => mul_nonneg (ℓ.L j).unit_pos.le (by simp)
  grw [ℓ.excess_pow_sections_le_rank_mul (by sites) (ℓ.on_star h (by sites) (by sites)), s, ← ℓ.rk_le, X.G.vol_mono z le]; exact le_of_eq (by ring)

theorem exists_box (m : R ∈ X.V.frames) (l : ∀ i, τ ≤ R.width i) (d : Disjoint R.sites U) (le : R.width + w ≤ u) (ℓ : Line X U B w b τ) :
    ∃ G, On (R.sites ∪ U) G ∧ exc (R.space.pow ι) G ≤ b * (R.unit * X.G.vol u) ∧ ∀ᶠ β in X.G.thin, ∀ y, G ≤ B y ⊔ (R.K (X.pt y) β).pow ι := by
  obtain ⟨Δ, s, box⟩ := X.boxes (ℓ.isStar m ![] ![] (by simp) d (by simp) Subsingleton.pairwise (by simpa using l))
  have := ℓ.on_star s le_rfl (by simp); have := ℓ.on_f; have := ℓ.subset
  refine ⟨ℓ.Γ Δ, by unfold Γ; sites, by simpa using ℓ.star (u := u) s d (by simp) (by simpa), (eventually_all.2 fun j => (ℓ.χ j).thin_inGraphs ℓ.pos).mono
    fun β i y => ℓ.Γ_le ?_ (On.compl (R.on_K ..) d.symm)⟩
  exact (box y (α := β) (β := fun j => (Fin.append ![] ℓ.χ j).lower ℓ.d) (Fin.addCases (·.elim0) fun j => by simpa only [Fin.append_right] using i j)).trans <|
    sup_le le_sup_right <| le_sup_of_le_left <| Finset.sup_le <| Fin.addCases (·.elim0) fun j _ => by simpa only [Fin.append_right] using ℓ.le_ker j y

theorem le_sections {F} (h : Sections S F) {Z Δ} (z : Fam Y T Z) (c : Δ ≤ F fun y => ℓ.ker y ⊔ Z y)
    (l : U ⊆ S := by sites) (k : T ⊆ S := by sites) (d : Disjoint U T := by sites) : ℓ.Γ Δ ≤ F fun y => B y ⊔ (Z y).pow ι := by
  have t := ((ℓ.fam_ker (h.disjoint.mono_right l)).mono l).sup (z.mono k)
  have o := On.mono ℓ.on_f l
  grw [Γ, c, h.pow t, h.preimage t.pow o]
  exact h.mono (t.pow.preimage h o) ((ℓ.fam.mono l).sup (z.mono k).pow) fun y => ℓ.Γ_le le_rfl (On.compl (z.on y) d)

end Line

theorem Reader.of_jets (r : Reader X) {Z Z' Δ} (h : HasJets r.pack.φ Δ Z) (z : Fam Y S Z) (z' : Fam Y T Z') (l : ∀ y, Z y ≤ Z' y) : Δ ≤ r.null Z' :=
  fun x k => Lin.Map.mem_preimage.2 <| mem_left.2 fun j => z.reads.mono z'.reads l <| by
    simp only [wide_apply]; exact Lin.Sub.mem_pow.1 (h r.E (Lin.Map.mem_image.2 ⟨x, k, rfl⟩)) j

structure Pair (U : Set Site) (r r' : Reader X) (g : Equiv.Perm Site) : Prop where
  fix : ∀ s ∈ U, g s = s
  off : Disjoint r.R.sites U
  off' : Disjoint r'.R.sites U
  apart : Disjoint r.R.sites (g '' r'.R.sites)

theorem exists_pair (u : U.Countable) (t : T.Countable) (d : Disjoint r.R.sites U) (d' : Disjoint r'.R.sites U) :
    ∃ g, Pair U r r' g ∧ Disjoint T (g '' r'.R.sites) :=
  have ⟨g, f, k⟩ := exists_copy u r'.R.countable (r.R.countable.union t) d'.symm
  ⟨g, ⟨f, d, d', k.mono_left (by simp)⟩, k.mono_left (by simp)⟩

abbrev Reader.pad (r : Reader X) (g : Equiv.Perm Site) (ψ : Cell X.G) (A : Y.Pt → K.Sub ι) (y : Y.Pt) := A y ⊔ (perm g (r.Z ψ y)).pow ι

def joint (r r' : Reader X) (g : Equiv.Perm Site) (ψ : Cell X.G) ⦃ι : Type⦄ [Finite ι] (A : Y.Pt → K.Sub ι) : K.Sub ι :=
  r.null (r'.pad g ψ A) ⊓ perm g (r'.null (r.pad g⁻¹ ψ.star A))

def Reader.Thin (r : Reader X) (ψ : Cell X.G) : Prop := X.V.Fits r.R ψ ∧ X.V.Fits r.R ψ.star

theorem thin_peak (X : Target Y) {a c : Width} (l : ∀ i, a i < c i) : ∀ᶠ ψ : Cell X.G in X.G.thin, ∀ i, a i + X.V.bound * ψ.peak i ≤ c i :=
  eventually_all.2 fun i => (((tendsto_pi_nhds.1 Cell.tendsto_peak_thin i).const_mul _).const_add _).eventually_le_const (by simpa using l i)

theorem _root_.SteinbergForms.Canonical.Target.thin_fits (X : Target Y) {N} (m : N ∈ X.V.frames) : ∀ᶠ ψ in X.G.thin, X.V.Fits N ψ := by
  filter_upwards [Cell.thin_support X.nhd_mem, thin_peak X (a := 0) N.width_pos] with ψ s l using ⟨m, s, fun i => by simpa using l i⟩

theorem Reader.thin (r : Reader X) : ∀ᶠ ψ in X.G.thin, r.Thin ψ := have h := X.thin_fits r.pack.mem; h.and (Cell.tendsto_star_thin.eventually h)

theorem core (r r' : Reader X) (g ψ) (A : Y.Pt → K.Sub ι) (p : 0 < θ) {M} (i : M ≤ ball 0) :
    r'.length θ (r.pad g⁻¹ ψ.star A) M + r.length θ (r'.pad g ψ A) (ball 0) ≤ r.length θ (r'.pad g ψ A) (move g M) + θ * exc ⊤ (joint r r' g ψ A) ∧
    r.length θ (r'.pad g ψ A) (move g M) + r'.length θ (r.pad g⁻¹ ψ.star A) (ball 0) ≤ r'.length θ (r.pad g⁻¹ ψ.star A) M + θ * exc ⊤ (joint r r' g ψ A) := by
  have a : sub (joint r r' g ψ A) ≤ r.kernel θ (r'.pad g ψ A) := (sub.mono inf_le_left).trans (r.null_le ..)
  have b : sub (joint r r' g ψ A) ≤ move g (r'.kernel θ (r.pad g⁻¹ ψ.star A)) := by grw [← r'.null_le, move_sub]; exact sub.mono inf_le_right
  have x := dep_core p.le a b (move g M)
  have y := dep_core p.le b a (move g M)
  rw [← move_ball g] at y
  simp only [dep_move] at x y
  simpa only [Reader.length_eq _ i, Reader.length_eq _ le_rfl, Reader.length_eq _ (move_le_ball.2 i)] using And.intro x y

namespace Pair
variable (h : Pair S r r' g)
include h

protected theorem symm : Pair S r' r g⁻¹ :=
  ⟨fun s m => Equiv.Perm.inv_eq_iff_eq.2 (h.fix s m).symm, h.off', h.off, Set.disjoint_right.2 fun _ ⟨s, m, e⟩ k => h.apart.notMem_of_mem_left m ⟨_, k, by simp [← e]⟩⟩

theorem fresh : Disjoint (r.R.sites ∪ S) (g '' r'.R.sites) :=
  h.apart.union_left (Set.disjoint_left.2 fun s m ⟨_, k, e⟩ => h.off'.notMem_of_mem_left k (g.injective (e.trans (h.fix s m).symm) ▸ m))

theorem fam (f : X.V.Fits r'.R ψ) : Fam Y (g '' r'.R.sites) fun y => perm g (r'.Z ψ y) := r'.fam_Z f (h.apart.mono_left r.subset)

theorem first : Sections (S ∪ g '' r'.R.sites) r.null := r.sections (h.off.union_right h.apart)

theorem sections (t : r.Thin ψ) (t' : r'.Thin ψ) : Sections S (joint r r' g ψ) :=
  have := h.fresh; have := h.symm.fresh
  (h.first.pad (h.fam t'.1)).both ((h.symm.first.pad (h.symm.fam t.2)).perm h.fix)

theorem half (f : X.V.Fits r'.R ψ) : r.pack.φ.ker ⊔ perm g r'.pack.φ.ker ≤ r.null (r'.pad g ψ fun _ => ⊥) := by
  have z : Fam Y _ (r'.pad g ψ fun _ => (⊥ : K.Sub Unit)) := Fam.bot.sup (h.fam f).pow
  have o := On.inr (S := S) (On.image r'.on_ker g)
  refine sup_le (fun x m => ?_) ((h.first.const o).trans (h.first.mono (.const o h.first.disjoint) z.inr fun _ => by simp [Reader.Z]))
  rw [Lin.Map.mem_preimage, Lin.Sub.mem_bot] at m
  exact Lin.Map.mem_preimage.2 (by rw [show wide Unit r.ρ x = 0 by ext; simp [wide, Reader.ρ, show (fun _ => x ()) = x from rfl, m]]; exact zero_mem _)

theorem le_joint (t : r.Thin ψ) (t' : r'.Thin ψ) : r.pack.φ.ker ⊔ perm g r'.pack.φ.ker ≤ joint r r' g ψ fun _ => ⊥ :=
  le_inf (h.half t'.1) (le_trans (by simp [sup_comm (perm g _), -Hom.map_preimage]) ((perm g).mono (h.symm.half t.2)))

theorem exists_star (t : r.Thin ψ) (t' : r'.Thin ψ) {k N Z} {χ : Fin k → _} (s : X.V.IsStar r.R N χ) (j) (d : Fin k → ℝ) (e : N j = r'.R.move g) (c : χ j = ψ)
    (z : Fam Y S Z) (l : ∀ i ≠ j, (N i).sites ⊆ S ∧ InGraphs (χ i) ψ.star ((χ i).lower (d i)) ∧ ∀ y, (N i).K (X.pt y) ((χ i).lower (d i)) ≤ Z y) :
    ∃ Δ, Star X.V r.R N χ Δ ∧ Δ ≤ joint r r' g ψ Z := by
  subst c
  obtain ⟨Δ, star, x, y⟩ := X.both r.pack.is r'.pack.is s e t.2.small fun i n => ⟨fun s m => h.fix s ((l i n).1 m), (l i n).2.1⟩
  replace l i (m : i ∈ univ.erase j) := l i (ne_of_mem_erase m)
  have a := Fam.finsetSup fun i m => (X.fam (X.lower (s.fits i) (d i)) (h.off.mono r.subset (l i m).1)).mono (l i m).1
  have le y := Finset.sup_le fun i m => (l i m).2.2 y
  exact ⟨Δ, star, le_inf (r.of_jets x (a.inl.sup (X.fam (X.move t'.1 g) (h.apart.mono_left r.subset)).inr) (z.inl.sup (h.fam t'.1).pow.inr)
    fun y => sup_le_sup (le y) (by simp [Reader.Z])) <| le_trans (by simp) <| (perm g).mono <|
      r'.of_jets y (a.inl.sup (X.fam (X.move t.2 g⁻¹) (h.symm.apart.mono_left r'.subset)).inr) (z.inl.sup (h.symm.fam t.2).pow.inr)
        fun y => sup_le_sup (le y) (by simp [Reader.Z])⟩

theorem excess_pow_joint_le (ℓ : Line X U B w b τ) (l : U ⊆ S) (t : r.Thin ψ) (t' : r'.Thin ψ) {Z Δ C} (z : Fam Y T Z) (o : On S C)
    (c : Δ ≤ joint r r' g ψ fun y => ℓ.ker y ⊔ Z y) (k : T ⊆ S) (d : Disjoint U T) :
    exc (Lin.Sub.pow ι C) (joint r r' g ψ fun y => B y ⊔ (Z y).pow ι) ≤ exc ((r.R.space ⊓ (perm g r'.R.space ⊓ C)).pow ι) (ℓ.Γ Δ) := by
  have s := h.sections t t'
  have y := h.le_joint t t'
  replace y := (pow_mono y).trans <| (s.pow .bot).trans <| s.mono Fam.bot.pow ((ℓ.fam.mono l).sup (z.mono k).pow) (by simp)
  have split {A B C : K.Sub Unit} (e : A ⊔ B = ⊤) (i : Indep A C) (j : Indep B C) : C ≤ A ⊓ C ⊔ B := by
    have := sup_inf_pow i j
    simp only [e, pow_unit, top_inf_eq] at this; exact this.le.trans (sup_le_sup_left inf_le_left _)
  have := h.fresh; have := h.off; have := r.R.on_space; have := r'.R.on_space; have := r.on_ker; have := r'.on_ker
  have e : C ≤ r.R.space ⊓ (perm g r'.R.space ⊓ C) ⊔ (r.pack.φ.ker ⊔ perm g r'.pack.φ.ker) := by
    rw [← sup_assoc]
    exact (split (by rw [← Hom.map_sup, r'.pack.compl.sup_eq_top]; simp) (by sites) (by sites)).trans
      (sup_le_sup_right (split r.pack.compl.sup_eq_top (by sites) (by sites)) _)
  refine (excess_mono₃ (pow_mono e) le_rfl).trans ?_
  grw [pow_sup, excess_sup_le₂, excess_eq_zero₂.2 y, add_zero, ← ℓ.le_sections s z c]

variable (ℓ : Line X U B w b τ) (l : U ⊆ S)
include ℓ l

theorem eventually_excess_top_joint_le (wide : ∀ i, τ < r.R.width i) (le : ∀ i, r.R.width i + w i + r'.R.width i < u i) :
    ∀ᶠ ψ in X.G.thin, exc ⊤ (joint r r' g ψ B) ≤ b * (r.R.unit * X.G.vol u * (r'.R.unit * ψ.area)) := by
  filter_upwards [r.thin, r'.thin, Cell.tendsto_star_thin.eventually (eventually_all.2 fun j => (ℓ.χ j).thin_inGraphs ℓ.pos), thin_peak X wide, thin_peak X le] with ψ t t' a wide le
  have root : ∀ i, Disjoint (r.R.sites ∪ U) (![r'.R.move g] i).sites := Fin.forall_fin_one.2 (h.fresh.mono_left (by gcongr))
  have k := ℓ.subset.trans l
  obtain ⟨Δ, s, c⟩ := h.exists_star t t' (ℓ.isStar r.pack.mem ![r'.R.move g] ![ψ] (by simpa using X.move t'.1 g) (h.off.mono_right l) root Subsingleton.pairwise
    (by simpa using wide)) (.castAdd _ 0) (fun _ => ℓ.d) (by simp) (by simp) (((ℓ.fam_ker (h.off.mono r.subset l)).mono l).sup .bot)
    (Fin.addCases (by simp) fun j _ => by simp only [Fin.append_right]; exact ⟨(ℓ.on j).trans k, a j, fun y => le_sup_of_le_left (ℓ.le_ker j y)⟩)
  have x := h.excess_pow_joint_le ℓ l t t' (.bot (U := ∅)) (Class.top _) c (by simp) (by simp)
  have y := ℓ.star (u := u) s (h.off.mono_right l) root fun i => by simp; linarith [le i]
  simp at x y; exact x.trans y

theorem excess_top_joint_sup_twig_le (f : X.V.Fits N χ) (k : N.sites ⊆ S) (off : Disjoint U N.sites) (p : 0 < d)
    (wide : ∀ i, τ + X.V.bound * χ.peak i < r.R.width i) (le : ∀ i, r.R.width i + w i + r'.R.width i + (N.width i + X.V.bound * χ.peak i) < u i) :
    ∀ᶠ ψ in X.G.thin, exc (N.space.pow ι) (joint r r' g ψ fun y => B y ⊔ (N.K (X.pt y) (χ.lower d)).pow ι) ≤
      b * (r.R.unit * X.G.vol u * (r'.R.unit * ψ.area * (N.unit * χ.area))) := by
  filter_upwards [r.thin, r'.thin, Cell.tendsto_star_thin.eventually ((eventually_all.2 fun j => (ℓ.χ j).thin_inGraphs ℓ.pos).and (χ.thin_inGraphs p)), thin_peak X wide, thin_peak X le]
    with ψ t t' a wide le
  have root : ∀ i, Disjoint (r.R.sites ∪ U) (![r'.R.move g, N] i).sites :=
    Fin.forall_fin_two.2 ⟨h.fresh.mono_left (by gcongr), (h.off.mono_right k).union_left off⟩
  have e : Disjoint N.sites (r'.R.move g).sites := h.fresh.mono_left (k.trans (by simp))
  have j := ℓ.subset.trans l
  have z := X.fam (X.lower f d) (h.off.mono r.subset k)
  obtain ⟨Δ, s, c⟩ := h.exists_star t t' (ℓ.isStar r.pack.mem ![r'.R.move g, N] ![ψ, χ] (Fin.forall_fin_two.2 ⟨X.move t'.1 g, f⟩) (h.off.mono_right l) root
    (by simp [Pairwise, e, e.symm, -Stalk.move_sites]) fun i => by simp; linarith [wide i]) (.castAdd _ 0) (Fin.append ![0, d] fun _ => ℓ.d) (by simp) (by simp)
    (((ℓ.fam_ker (h.off.mono r.subset l)).mono l).sup (z.mono k))
    (Fin.addCases (Fin.forall_fin_two.2 ⟨by simp, fun _ => by simp only [Fin.append_left]; exact ⟨k, a.2, fun _ => le_sup_right⟩⟩)
      fun i _ => by simp only [Fin.append_right]; exact ⟨(ℓ.on i).trans j, a.1 i, fun y => le_sup_of_le_left (ℓ.le_ker i y)⟩)
  have x := h.excess_pow_joint_le ℓ l t t' z (On.mono N.on_space k) c k off
  have y := ℓ.star (u := u) s (h.off.mono_right l) root fun i => by simp; linarith [le i]
  exact x.trans (by simpa [Finset.univ_fin2] using y)

theorem product (wide : ∀ i, τ < r.R.width i) (le : ∀ i, r.R.width i + w i + r'.R.width i < u i) (s : S.Countable) (p : 0 < θ) :
    ∀ᶠ ψ in X.G.thin, ∀ I ≤ ball 0, ∀ M ≤ ball 0, Lies r.R.sites I → Lies (r'.R.sites ∪ S) M →
      r'.size * b * (Y.gauss.mean fun y => dep θ I (sub (r.Z ψ.star y))) + r'.R.unit * ψ.area * r.length θ B (ball 0) ≤
        r.R.unit * ψ.area * (r'.size * b * θ - r'.length θ B M + θ * b * X.G.vol u * r'.R.unit) + r.length θ (r'.pad g ψ B) (I • move g M) := by
  filter_upwards [r.thin, r'.thin, h.eventually_excess_top_joint_le ℓ l wide le] with ψ t t' c I i M j o m
  have a := ℓ.fam.mono l
  have := h.symm.fresh
  have x := r'.le_length_smul p (r.R.countable.image _) s h.symm.fresh h.off' (h.symm.fam t.2) a (Lies.image o _) (move_le_ball.2 i) j (r.excess_top_perm_eq t.2 _ · |>.le) ℓ.corank
  have y := r.le_length_smul p (r'.R.countable.image _) s h.fresh h.off (h.fam t'.1) a (lies_ball ..) le_rfl le_rfl (r'.excess_top_perm_eq t'.1 _ · |>.le) ℓ.corank
  have z := (core r r' g ψ B p ((smul_le_self (move_le_ball (g := g⁻¹) |>.2 i)).trans j)).1
  simp only [move_smul, move_move_inv, dep_ball p.le, r'.excess_top_perm_eq t'.1, ball_smul, twist_zero, mean_const, Cell.area_star] at x y z
  simp only [← move_sub, dep_move] at x
  linear_combination x + y + z + θ * c

end Pair
end SteinbergForms.Canonical.PairedFactors

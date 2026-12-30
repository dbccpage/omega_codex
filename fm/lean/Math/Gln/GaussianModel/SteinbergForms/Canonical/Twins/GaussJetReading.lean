import Gln.GaussianModel.SteinbergForms.Canonical.Twins.LatticeFamilyValues
import Gln.GaussianModel.SteinbergForms.Canonical.Twins.Defs

noncomputable section
namespace SteinbergForms.Canonical.PairedFactors
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filling
open Cover.Lengths (Reads value)

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {X : Target Y} {ι κ : Type} [Finite ι] [Finite κ]
  {S U : Set Site} {θ b c : ℝ} {H : Y.Pt → K.Mod ι} {M N : K.Mod ι} {A : Y.Pt → K.Sub ι} {g : Equiv.Perm Site} {ψ : Cell X.G}
set_option linter.unusedSectionVars false

variable (X) in
structure Reader where
  {w : Width}
  {D : Filling.Divisor n}
  pack : X.Pack w D
  E : Filling.Divisor n
  thick : (Y.gauss.jet D E).act (lat (Y.frame D)) ≤ ball 0

theorem of_general {B : Y.Pt → K.Sub κ} {s l L : ℝ} (p : 0 < θ) (z : 0 ≤ s) (a : Fam Y S A) (cS : S.Countable) (cU : U.Countable) (d : Disjoint U S)
    (o : Lies S M) (i : M ≤ ball 0) (ra : ∀ y, exc ⊤ (A y) ≤ c) (rb : ∀ y, exc ⊤ (B y) ≤ b)
    (h : ∀ W ≤ M, Lies Uᶜ W → frk W ≤ c →
      s * (Y.gauss.mean fun y => exc ⊤ (B y) * dep θ W (sub (A y))) ≤ c * (s * (θ * Y.gauss.mean fun y => exc ⊤ (B y)) - l) + L) :
    s * b * (Y.gauss.mean fun y => dep θ M (sub (A y))) ≤ c * (s * b * θ - l) + L := le_of_forall_pos_le_add fun ε e => by
  obtain ⟨δ, e, small⟩ := exists_pos_mul_lt e (s * b)
  have := a.old
  obtain ⟨W, le, o, r, near⟩ := exists_general Y.gauss.mean A p e cS cU d a.on o i ra
  have b₀ : 0 ≤ b := (exc_nonneg ..).trans (rb Y.gauss.mean.nonempty.some)
  have k : (Y.gauss.mean fun y => b * dep θ W (sub (A y)) + θ * c * exc ⊤ (B y)) ≤ Y.gauss.mean fun y => exc ⊤ (B y) * dep θ W (sub (A y)) + θ * c * b :=
    Y.gauss.mean.mono fun y => by
      have : dep θ W (sub (A y)) ≤ θ * c := by grw [dep_le p.le, ra]
      nlinarith [rb y]
  rw [Weight.map_add, Weight.map_add, Weight.const_mul, Weight.const_mul] at k
  simp only [mean_const] at k
  simp only [dep_split le (le.trans i) (sub _)]
  rw [Weight.map_add]
  linear_combination h W le o r + s * k + s * b * near + small.le

namespace Reader
variable (r : Reader X)

abbrev R := r.pack.R
def ρ := (Y.gauss.jet r.D r.E).comp r.pack.φ
def J := Y.gauss.jets r.E ⊓ r.pack.Q.pow _
def size := rk r.pack.Q * rk (Y.frame r.E)

def Z (ψ : Cell X.G) (y : Y.Pt) := r.R.K (X.pt y) ψ ⊔ r.pack.φ.ker

def length (θ : ℝ) (A : Y.Pt → K.Sub ι) (M : K.Mod ι) : ℝ := dep θ ((wide ι r.ρ).act M) ((sub (value Y A)).left _)

def null ⦃ι : Type⦄ [Finite ι] (A : Y.Pt → K.Sub ι) : K.Sub ι := (wide ι r.ρ).preimage ((value Y A).left _)

theorem size_nonneg : 0 ≤ r.size := mul_nonneg (rk_nonneg _) (rk_nonneg _)
theorem subset : Y.sites ⊆ r.R.sites := by simp [r.pack.sites_eq]
theorem on_Q : On (r.R.sites \ Y.sites) r.pack.Q := by have := r.pack.on_Q; have := r.pack.disjoint; rw [r.pack.sites_eq]; sites
theorem on_ρ : On r.R.sites r.ρ.graph := Class.HasMap.comp (P := On _) (On.mono (Y.gauss.on_jet ..) r.subset) r.pack.on_φ
theorem on_ker : On r.R.sites r.pack.φ.ker := by have := r.pack.on_φ; sites
theorem on_Z (ψ y) : On r.R.sites (r.Z ψ y) := Class.sup _ (r.R.on_K ..) r.on_ker

theorem on_J : On r.R.sites r.J := by
  have : On Y.sites (Y.gauss.jets r.E) := (FilledFibreForms.Rep.jets Y.gauss r.E).on_space
  have := r.on_Q; have := r.subset; unfold J; sites

theorem excess_top_Z_eq_unit_mul_area (f : X.V.Fits r.R ψ) (y) : exc ⊤ (r.Z ψ y) = r.R.unit * ψ.area := by
  have e (A) (l : A ≤ r.R.space) := RankLattice.rk_sup_add_inf A r.pack.φ.ker ▸ congr(rk (A ⊔ r.pack.φ.ker) + rk $((r.pack.compl.disjoint.mono_left l).eq_bot))
  rw [← X.exc_K f (X.pt y), excess_of_ge₂ le_top, excess_of_ge₂ (by simp), ← r.pack.compl.sup_eq_top, Z]
  linarith [e _ le_rfl, e _ (r.R.K_le (X.pt y) ψ)]

theorem excess_top_perm_eq (f : X.V.Fits r.R ψ) (g y) : exc ⊤ (perm g (r.Z ψ y)) = r.R.unit * ψ.area := by simp [← r.excess_top_Z_eq_unit_mul_area f y, excess_of_ge₂]

theorem _root_.SteinbergForms.Canonical.Target.fam (X : Target Y) {N ψ} (f : X.V.Fits N ψ) (d : Disjoint Y.sites N.sites := by sites) :
    Fam Y N.sites fun y => N.K (X.pt y) ψ := ⟨X.reads f d, fun _ => N.on_K ..⟩

theorem _root_.SteinbergForms.Canonical.Target.move (X : Target Y) {N ψ} (f : X.V.Fits N ψ) (g) : X.V.Fits (N.move g) ψ := ⟨X.move_mem f.mem g, f.small, f.wide⟩

theorem _root_.SteinbergForms.Canonical.Target.lower (X : Target Y) {N ψ} (f : X.V.Fits N ψ) (d) : X.V.Fits N (ψ.lower d) :=
  ⟨f.mem, (Cell.supp_subset (ψ.lower_le_self d)).trans f.small, fun i => (mul_le_mul_of_nonneg_left (Cell.peak_mono (ψ.lower_le_self d) i) X.bound_pos.le).trans (f.wide i)⟩

theorem _root_.SteinbergForms.Canonical.Target.near (X : Target Y) {N ψ} (f : X.V.Fits N ψ) (p : 0 < c) : ∀ᶠ d in nhds 0, ∀ x, dist (N.K x (ψ.lower d)) (N.K x ψ) < c := by
  filter_upwards [((ψ.tendsto_area_lower.const_sub ψ.area).const_mul N.unit).eventually_lt_const (u := c) (by simpa)] with d l x
  have a := X.exc_K f x; have b := X.exc_K (X.lower f d) x; have k := N.K_anti x (ψ.lower_le_self d)
  rw [excess_of_ge₂ (by simp)] at a b
  rw [dist_eq_excess_add_excess, excess_of_ge₂ k, excess_eq_zero₂.2 k]; linarith

theorem _root_.SteinbergForms.Canonical.Target.near_block (X : Target Y) {T} {ψ : κ → _} (f : ∀ k, X.V.Fits (T k) (ψ k)) (p : 0 < c) :
    ∀ᶠ d in nhds 0, ∀ x, dist (Stalk.block T (fun k => (ψ k).lower d) x) (Stalk.block T ψ x) ≤ c := by
  have := Fintype.ofFinite κ
  obtain ⟨e, p, l⟩ := exists_pos_mul_lt p (Fintype.card κ)
  filter_upwards [Filter.eventually_all.2 fun k => X.near (f k) p] with d h x
  grw [Stalk.block, Stalk.block, dist_pi, Finset.sum_le_sum fun k _ => (h k x).le]; simpa using l.le

theorem fam_Z (f : X.V.Fits r.R ψ) (d : Disjoint Y.sites (g '' r.R.sites)) : Fam Y (g '' r.R.sites) fun y => perm g (r.Z ψ y) := by
  simp only [Z, Hom.map_sup]; exact (X.fam (X.move f g) d).sup (.const (On.image r.on_ker g) d)

theorem ρ_ball : r.ρ.act (ball 0) = lat r.pack.Q • (Y.gauss.jet r.D r.E).act (lat (Y.frame r.D)) := by
  have := r.on_Q; have := Y.gauss.on_jet r.D r.E; have := Y.on_frame r.D
  rw [ρ, act_comp, r.pack.onto, ← lat_smul_lat, SteinbergRankThree.act_smul (lies_lat.2 r.on_Q) (by sites) (by sites)]

theorem ρ_le : r.ρ.act (ball 0) ≤ lat r.J := by
  have := r.on_Q; have := Lies.act (lies_lat.2 (Y.on_frame r.D)) (Y.gauss.on_jet r.D r.E)
  rw [ρ_ball, lat_smul, J, ← lat_inf_sub, Lax.map_pow]; gcongr
  exact le_lat_iff.2 ⟨by rw [span_act]; exact (Lin.Map.image_mono _ le_top).trans (Y.gauss.range_le ..), r.thick⟩

theorem jet_le (i : M ≤ ball 0) : (wide ι r.ρ).act M ≤ (lat r.J).right ι := by grw [i, wide_ball, ρ_le]
theorem jet_le_ball (i : M ≤ ball 0) : (wide ι r.ρ).act M ≤ ball 0 := by grw [r.jet_le i, lat_le_ball, ball_right]

theorem jet_le_left (o : Lies r.R.sitesᶜ M := by sites) : (wide ι r.ρ).act M ≤ M.left _ := by
  have := Lies.act (lies_ball _ 0) r.on_ρ
  rw [act_wide r.on_ρ]; exact (product_mono_right (r.ρ_le.trans (lat_le_ball _))).trans (by simp)

@[gcongr] theorem length_mono (l : M ≤ N) : r.length θ A M ≤ r.length θ A N := by unfold length; gcongr

def kernel (θ : ℝ) (A : Y.Pt → K.Sub ι) := (wide ι r.ρ).submodulePreimage (ball θ ⊔ (sub (value Y A)).left _)

theorem length_eq (i : M ≤ ball 0) : r.length θ A M = dep θ M (r.kernel θ A) := dep_act (r.jet_le_ball le_rfl) i _
theorem null_le (θ) (A : Y.Pt → K.Sub ι) : sub (r.null A) ≤ r.kernel θ A := by rw [null, ← preact_sub, kernel]; gcongr; simp

variable (p : 0 < θ)
include p

theorem length_le (h : Weighs Y H N) (a : Fam Y U A) (i : M ≤ ball 0) (l : (wide ι r.ρ).act M ≤ N.left _) (d : Disjoint r.R.sites U := by sites)
    (o : ∀ y, Lies r.R.sitesᶜ (H y) := by sites) : r.length θ A M ≤ r.size * Y.gauss.mean fun y => dep θ (H y) (sub (A y)) := by
  have q := r.on_Q; have := a.on
  have j := (r.jet_le i).trans (right_mono (lat_le_sub _))
  refine ((h.inf (.const (M := (sub r.pack.Q).pow ι) (by sites))).dep_le a.reads.weighs p r.E (j.trans (by gcongr; exact inf_le_left)) ?_).trans_eq ?_
  · rw [left_inf]; exact le_inf l (j.trans fun x => by simp +contextual [J])
  · rw [Y.gauss.mean.congr fun y => dep_inf_pow q, Weight.const_mul, size]; ring

theorem full (a : Fam Y U A) (i : M ≤ ball 0) (d : Disjoint r.R.sites U := by sites) (o : Lies r.R.sitesᶜ M := by sites) :
    dep θ (M ⊡ lat r.J) ((sub (value Y A)).left _) = r.size * Y.gauss.mean fun y => dep θ M (sub (A y)) := by
  have q := r.on_Q; have := a.on; have := r.on_J; have := r.subset
  have : On Y.sites (Y.gauss.jets r.E) := (FilledFibreForms.Rep.jets Y.gauss r.E).on_space
  have e : M ⊡ lat r.J = (M ⊓ (sub r.pack.Q).pow ι) ⊡ lat (Y.gauss.jets r.E) := by rw [product_lat, product_lat]; ext; simp [J, forall_and]; tauto
  rw [e, a.reads.weighs.dep_const p _ (inf_le_of_left_le i) (by sites), Y.gauss.mean.congr fun y => dep_inf_pow q, Weight.const_mul, size]; ring

theorem gap (a : Fam Y U A) (i : M ≤ ball 0) (d : Disjoint r.R.sites U := by sites) :
    dep θ ((lat r.J).right ι) ((wide ι r.ρ).act M ⊔ (sub (value Y A)).left _) = r.size * (θ * Y.gauss.mean fun y => exc ⊤ (A y)) - r.length θ A M := by
  have := r.full p a le_rfl
  simp only [ball_product, twist_zero, dep_ball p.le, Weight.const_mul] at this
  rw [← this, dep_split (r.jet_le i) (r.jet_le_ball i) ((sub _).left _), length]; ring

variable (cS : S.Countable) (cU : U.Countable) (d : Disjoint (r.R.sites ∪ U) S) (d' : Disjoint r.R.sites U)
include cS cU d d'

theorem le_length {B : Y.Pt → K.Sub Unit} (a : Fam Y S A) (k : Fam Y U B) (o : Lies S M) (i : M ≤ ball 0) (ra : ∀ y, exc ⊤ (A y) ≤ c) (rb : ∀ y, exc ⊤ (B y) ≤ b) :
    r.size * b * (Y.gauss.mean fun y => dep θ M (sub (A y))) ≤ c * (r.size * b * θ - r.length θ B (ball 0)) + r.length θ (fun y => A y ⊔ (B y).pow ι) M := by
  refine of_general p r.size_nonneg a cS (r.R.countable.union cU) d o i ra rb fun W le o f => ?_
  have := a.on; have := r.on_J; have := r.subset; have := k.reads.on cU k.on; have := Lies.act (lies_ball _ 0) r.on_ρ
  have w := le.trans i
  grw [← le, ← r.gap p k le_rfl, ← Y.gauss.mean.congr fun y => dep_pad p.le (k.on y), ← r.full p (a.inl.sup k.pow.inr) w, length,
    (a.reads.sup k.reads.pow).value_eq, wide_ball, act_wide r.on_ρ]
  have v := r.ρ_le.trans (lat_le_ball _)
  generalize r.ρ.act (ball 0) = V at *
  generalize value Y B = C at *
  refine (dep_triangle p.le _ (W ⊡ (ball θ ⊔ (V ⊔ sub (C.pow _)))) _).trans (add_le_add ?_ (dep_le_of_le ?_ (by grw [v, product_ball, w]; simp)))
  · rw [show (sub C).left _ = (sub (C.pow (Fin (Y.dim r.E)))).right Unit by ext; simp [Unique.forall_iff], ← right_sup, dep_right, dep_eq (lat_le_ball _), Nat.card_unique,
      Nat.cast_one, one_mul]
    refine (len_mono inf_le_left le_sup_right (Within.product .rfl (by within))).trans ?_
    rw [len_product_right _ _ _]; exact mul_le_mul_of_nonneg_right f (len_nonneg ..)
  · rw [product_sup, product_sup, sup_left_comm, product_ball, product_sub]; gcongr
    · grw [w]; simp
    · rw [← Lax.map_left]; exact sub.mono fun x m => mem_left.2 fun j => (le_sup_right : C.pow ι ≤ _) (mem_pow.2 fun i => mem_pow.1 ((mem_tens.1 m).2 i) j)

theorem le_length_smul {Z : Y.Pt → K.Sub Unit} {I : K.Mod Unit} (a : Fam Y S Z) (k : Fam Y U A) (o : Lies S I) (i : I ≤ ball 0) (j : M ≤ ball 0)
    (ra : ∀ y, exc ⊤ (Z y) ≤ c) (rb : ∀ y, exc ⊤ (A y) ≤ b) (m : Lies (r.R.sites ∪ U) M := by sites) :
    r.size * b * (Y.gauss.mean fun y => dep θ I (sub (Z y))) ≤ c * (r.size * b * θ - r.length θ A M) + r.length θ (fun y => A y ⊔ (Z y).pow ι) (I • M) := by
  refine of_general p r.size_nonneg a cS (r.R.countable.union cU) d o i ra rb fun W le o f => ?_
  have := a.on; have := k.on; have := r.on_J; have := r.subset; have := k.reads.on cU k.on
  have w := le.trans i
  have e y : dep θ (W.pow ι) (sub (A y ⊔ (Z y).pow ι)) = exc ⊤ (A y) * dep θ W (sub (Z y)) := by
    have u : W.pow ι ≤ ball 0 := by grw [w, ball_pow]
    have := dep_split (θ := θ) u u ((sub (Z y)).pow ι ⊔ sub (A y))
    rw [← sup_assoc, ← pow_sup, dep_pow (U := Uᶜ) p.le (by sites), dep_pow (U := Uᶜ) p.le (by sites), dep_split w w (sub _)] at this
    rw [sup_comm, Hom.map_sup, Lax.map_pow]; linarith
  have q : W.pow ι ⊡ lat r.J = W • (lat r.J).right ι := by rw [← lat_right, smul_lat, product_lat]; ext; simp; tauto
  grw [← smul_le_left le, ← r.gap p k j, ← Y.gauss.mean.congr e, ← r.full p (k.inl.sup a.pow.inr) (by grw [w, ball_pow]), length,
    (k.reads.sup a.reads.pow).value_eq, q, SteinbergRankThree.act_smul o (On.mono (on_wide r.on_ρ) (by sites)) (by sites)]
  have v := r.jet_le_ball j
  have := Lies.act m (On.inl (on_wide r.on_ρ))
  generalize (wide ι r.ρ).act M = V at *
  generalize value Y A = C at *
  refine (dep_triangle p.le _ (W • (ball θ ⊔ (V ⊔ (sub C).left _))) _).trans (add_le_add ?_ (dep_le_of_le ?_ ((smul_le_self w).trans v)))
  · rw [dep_eq (M := right _ _) (by grw [lat_le_ball, ball_right])]
    refine (len_mono inf_le_left le_sup_right (Within.smul .rfl (by within))).trans ?_
    rw [len_smul_right _ _ _]; exact mul_le_mul_of_nonneg_right f (len_nonneg ..)
  · rw [smul_sup_eq, smul_sup_eq, sup_left_comm]
    exact sup_le_sup_left (sup_le_sup (smul_le_self w) ((smul_le_self w).trans (by gcongr; simp))) _

end Reader
end SteinbergForms.Canonical.PairedFactors

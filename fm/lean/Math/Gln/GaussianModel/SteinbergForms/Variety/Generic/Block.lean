import Gln.GaussianModel.SteinbergForms.Variety.Frames
import Gln.GaussianModel.SteinbergForms.Variety.Generic.Defs
import Gln.GaussianModel.SteinbergForms.Variety.Generic.LayerBound
namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset Cell

variable {Ω : Lin} [Tensor Ω] {G : DimGroup} {P : Type} [MulAction G P] {ι κ : Type} [Finite ι] [Finite κ]
  {T : ι → Frame Ω G P} {ψ φ : ι → Cell G} {ε : ℝ}

omit [Tensor Ω] in
theorem Generic.pi_le_sup {X Y : ι → Ω.Sub Unit} {Q R : Ω.Sub Unit} (h : ∀ i, X i ⊓ R ≤ Y i ⊔ Q) :
    Lin.Sub.pi X ⊓ R.pow _ ≤ Lin.Sub.pi Y ⊔ Q.pow _ := by
  intro v m
  choose a ha b hb e using fun i => Lin.Sub.mem_sup.1 (h i ⟨Lin.Sub.mem_pi.1 m.1 i, mem_pow.1 m.2 (i, ())⟩)
  exact Lin.Sub.mem_sup.2 ⟨fun p => a p.1 p.2, Lin.Sub.mem_pi.2 ha, fun p => b p.1 p.2, mem_pow.2 fun p => hb p.1, funext fun p => congrFun (e p.1) p.2⟩

namespace Frame

theorem on_compl_block {Z : Set Site} (d : ∀ i, Disjoint Z (T i).sites) (ψ x) : On Zᶜ (block T ψ x) :=
  (On _).pi fun i => On.compl ((T i).on_K ..) (d i)

theorem eventually_dist_block_lower (T : ι → Frame Ω G P) (ψ : ι → Cell G) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ x, dist (block T (fun i => (ψ i).lower δ) x) (block T ψ x) ≤ ε := by
  have := Fintype.ofFinite ι
  obtain ⟨η, q, l⟩ := exists_pos_mul_lt p (Fintype.card ι)
  filter_upwards [eventually_all.2 fun i => (T i).eventually_K_lower (ψ i) q] with δ h x
  have a i := (T i).K_anti x ((ψ i).lower_le_self δ)
  rw [dist_comm, dist_of_le (a := block T ψ x) (b := block T (fun i => (ψ i).lower δ) x) fun v m => Lin.Sub.mem_pi.2 fun i => a i (Lin.Sub.mem_pi.1 m i)]
  simp only [block, rk_pi, ← sum_sub_distrib]
  refine (sum_le_sum (g := fun _ => η) fun i _ => ?_).trans (by simpa using l.le)
  rw [← dist_of_le (a i), dist_comm]; exact (h i x).le

theorem exists_inGraphs_block (T : ι → Frame Ω G P) (ψ : ι → Cell G) (p : 0 < ε) : ∃ φ : ι → Cell G,
    (∀ x X, rk (block T φ x ⊓ X) ≤ rk (block T ψ x ⊓ X) + ε ∧ rk (block T φ x ⊔ X) ≤ rk (block T ψ x ⊔ X) + ε) ∧
      ∀ᶠ α in G.thin, ∀ i, InGraphs (ψ i) α (φ i) := by
  obtain ⟨δ, q, h⟩ := (eventually_dist_block_lower T ψ p).exists_gt
  refine ⟨fun i => (ψ i).lower δ, fun x X => ?_, eventually_all.2 fun i => thin_inGraphs _ q⟩
  have := (excess_le_dist₂ ..).trans (h x)
  exact ⟨(rk_le_rk_add_excess _ _).trans (add_le_add le_rfl ((excess_inf_right_le ..).trans this)),
    (rk_le_rk_add_excess _ _).trans (add_le_add le_rfl ((excess_sup_right_le ..).trans this))⟩

variable [Complete Ω] (T₀ : Frame Ω G P)

theorem diagonals_le_space (T : ι → Frame Ω G P) (ψ) : T₀.diagonals T ψ ≤ T₀.space.pow _ :=
  fun _ m => mem_pow.2 fun p => T₀.D_le_left _ _ (Lin.Sub.mem_pi.1 m p.1)

theorem diagonals_le_block {α} (h : ∀ i, InGraphs (ψ i) α (φ i)) (x) : T₀.diagonals T ψ ≤ block T φ x ⊔ (T₀.K x α).pow _ :=
  (le_inf le_rfl (T₀.diagonals_le_space T ψ)).trans <| Generic.pi_le_sup fun i =>
    inf_le_left.trans <| (T₀.D_le_box _ x (h i)).trans (sup_le (inf_le_left.trans le_sup_right) (inf_le_right.trans le_sup_left))

theorem relImage_diagonals_le (d : ∀ i, Disjoint T₀.sites (T i).sites) {α : Cell G} {φ : ι → Cell G}
    (h : ∀ i, InGraphs (ψ i) α (φ i)) {R : Ω.Sub (ι × Unit ⊕ κ)} (o : On T₀.sitesᶜ R) (x : P) :
    R.relImage (T₀.diagonals T ψ) ≤ R.relImage (block T φ x) ⊔ (T₀.K x α).pow κ := by
  have i {μ : Type} [Finite μ] {X : Ω.Sub μ} (o : On T₀.sitesᶜ X) := (On.indep_compl (T₀.on_K x α) o).symm
  have b := on_compl_block d φ x
  refine (relImage_mono (le_sup_left (b := (T₀.K x α).pow _)) (T₀.diagonals_le_block h x)).trans ?_
  rw [relImage, comap_sup_pow (i b), ← inf_sup_pow (i ((On _).comap b)) (i o), Lin.Sub.map_sup]
  exact sup_le_sup_left (map_le_iff.2 fun v m => mem_pow.2 fun k => by simpa using mem_pow.1 m (.inr k)) _

theorem thin_shareLe (T : ι → Frame Ω G P) (ψ : ι → Cell G) (p : 0 < ε) : ∀ᶠ α in G.thin, ∀ T₀ : Frame Ω G P,
    (∀ i, Disjoint T₀.sites (T i).sites) → ∀ X, On T₀.sitesᶜ X → ∀ x,
      ShareLe T₀.sites (T₀.diagonals T ψ ⊓ X) (T₀.K x α) (rk (block T ψ x ⊓ X) + ε) ∧
        ShareLe T₀.sites (T₀.diagonals T ψ ⊔ X) (T₀.K x α) (rk (block T ψ x ⊔ X) + ε) := by
  obtain ⟨φ, r, h⟩ := exists_inGraphs_block T ψ p
  filter_upwards [h] with α h T₀ d X o x
  have b := on_compl_block d φ x
  have k := T₀.on_K x α
  have l := T₀.diagonals_le_block (T := T) h x
  refine ⟨(ShareLe.of_le k ((On _).inf b o) ?_).mono (r x X).1, (ShareLe.of_le k ((On _).sup b o) ?_).mono (r x X).2⟩
  · rw [inf_sup_pow (On.indep_compl k b).symm (On.indep_compl k o).symm]; exact inf_le_inf l le_sup_left
  · rw [sup_right_comm]; exact sup_le_sup_right l _

end Frame

namespace Variety
open SteinbergForms.Frame
variable [Complete Ω] (S : Variety Ω G P)

theorem rk_block_eq (f : ∀ i, S.Fits (T i) (ψ i)) (x y) : rk (block T ψ x) = rk (block T ψ y) := by
  have := Fintype.ofFinite ι
  simp [block, S.rk_K (f _)]

theorem exists_le_rk_D {T ψ} (f : S.Fits T ψ) : ∃ C, ∀ T₀ ∈ S.frames, Disjoint T₀.sites T.sites → ∀ x,
    (rk (T.K x ψ) - C / T₀.width.least) * rk T₀.space ≤ rk (T₀.D T ψ) := by
  have u := T.unit_pos
  have a := ψ.area_nonneg
  obtain ⟨C, c, h⟩ := G.exists_vol_add_le (T.width + S.bound • ψ.peak)
  refine ⟨max 1 ‖T.width‖ + C * (T.unit * ψ.area), fun T₀ m d x => ?_⟩
  have w₀ := T₀.width_pos.least
  have v₀ := G.vol_pos T₀.width_pos
  have u₀ := T₀.unit_pos
  rcases le_total T₀.width.least (max 1 ‖T.width‖) with l | l
  · refine (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ((rk_le_one _).trans ?_)) (rk_nonneg _)).trans (rk_nonneg _)
    exact (one_le_div w₀).2 (le_add_of_le_of_nonneg l (by positivity))
  have e := S.excess_diagonal_le₃ (f.of_width_le m (Width.le_of_norm_le (le_of_max_le_right l))) f d
  rw [excess_of_ge₂ (T₀.D_le ..), (On.indep T₀.on_space T.on_space d).rk_inf, add_assoc] at e
  grw [(div_le_iff₀ v₀).1 (sub_le_iff_le_add.1 (le_of_abs_le (h _ (le_of_max_le_left l))))] at e
  rw [T₀.rk_space, T.rk_space] at e
  rw [S.rk_K f, T₀.rk_space, add_div, mul_div_right_comm]
  linarith [show 0 < max 1 ‖T.width‖ / T₀.width.least * (T₀.unit * G.vol T₀.width) by positivity]

theorem exists_le_rk_diagonals (f : ∀ i, S.Fits (T i) (ψ i)) : ∃ C, ∀ T₀ ∈ S.frames, (∀ i, Disjoint T₀.sites (T i).sites) → ∀ x,
    (rk (block T ψ x) - C / T₀.width.least) * rk T₀.space ≤ rk (T₀.diagonals T ψ) := by
  have := Fintype.ofFinite ι
  choose C h using fun i => S.exists_le_rk_D (f i)
  refine ⟨∑ i, C i, fun T₀ m d x => ?_⟩
  simp only [block, diagonals, rk_pi, sum_div, ← sum_sub_distrib, sum_mul]
  exact sum_le_sum fun i _ => h i T₀ m (d i) x

theorem exists_fitting_pieces {T ψ} (w : S.Wide T ψ) : ∃ (n : ℕ) (g : Fin (n + 1) → G) (φ : Fin (n + 1) → Cell G), (∀ j, S.Fits T (φ j)) ∧
    ∀ f : Cell G → Ω.Sub Unit, (∀ A B, f (A ⊔ B) = f A ⊓ f B) → f ψ = univ.inf fun j => f (g j • φ j) := by
  obtain ⟨n, φ, g, h, e⟩ := ψ.exists_sup_translate S.nhd_mem
  refine ⟨n, Fin.cons 1 g, Fin.cons 0 φ, Fin.cases (S.fits_zero w.mem) fun j =>
    ⟨w.mem, (h j).1, (smul_le_smul_of_nonneg_left (h j).2 S.bound_pos.le).trans w.wide⟩, fun f s => ?_⟩
  have (t : Finset (Fin n)) : f (t.sup fun i => g i • φ i) = f 0 ⊓ t.inf fun j => f (g j • φ j) := by
    induction t using Finset.induction <;> simp [*, inf_left_comm]
  rw [← e, this]; ext; simp [Fin.forall_fin_succ]

theorem exists_fitting_block (w : ∀ i, S.Wide (T i) (ψ i)) :
    ∃ (κ : Type) (_ : Finite κ) (L : κ → Frame Ω G P) (φ : κ → Cell G) (m : Mat (ι × Unit) (κ × Unit)), (∀ j, S.Fits (L j) (φ j)) ∧
      (∀ x X, rk (block T ψ x ⊓ X) = rk (block L φ x ⊓ X.map m)) ∧ ∀ T₀ : Frame Ω G P, (∀ i, Disjoint T₀.sites (T i).sites) →
        (∀ j, Disjoint T₀.sites (L j).sites) ∧ ∀ X, rk (T₀.diagonals T ψ ⊓ X) = rk (T₀.diagonals L φ ⊓ X.map m) := by
  choose n g φ f e using fun i => S.exists_fitting_pieces (w i)
  let m : Mat (ι × Unit) ((Σ i, Fin (n i + 1)) × Unit) := .pull fun p => (p.1.1, p.2)
  have key (F : ι → Cell G → Ω.Sub Unit) (s : ∀ i A B, F i (A ⊔ B) = F i A ⊓ F i B) (X) :
      rk (Lin.Sub.pi (fun i => F i (ψ i)) ⊓ X) = rk (Lin.Sub.pi (fun p : Σ i, Fin (n i + 1) => F p.1 (g p.1 p.2 • φ p.1 p.2)) ⊓ X.map m) := by
    rw [inf_comm _ (X.map m), ← Lin.Sub.map_inf_comap, rk_map_eq fun v _ z => funext fun p => by simpa [m] using congrFun z (⟨p.1, 0⟩, p.2), inf_comm]
    refine congrArg (fun Y => rk (X ⊓ Y)) ?_
    ext v; simp [fun i => e i (F i) (s i), m, Sigma.forall]
  refine ⟨Σ i, Fin (n i + 1), inferInstance, fun p => (T p.1).translate (g p.1 p.2), fun p => φ p.1 p.2, m, fun p => (f p.1 p.2).translate _,
    fun x => key (fun i => (T i).K x) fun i => (T i).K_sup x, fun T₀ d => ⟨fun p => d p.1, ?_⟩⟩
  simpa only [diagonals, D_translate_right] using key (fun i => T₀.D (T i)) fun i => D_sup (d i)

end Variety
end SteinbergForms

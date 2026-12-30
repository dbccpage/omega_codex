import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Correspondences.DiagramMatching
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Correspondences.FreeSheafCover
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Correspondences.RegularModuleRows
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.ThinSheafRoofs.NarrowPolytopes
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.ThinSheafRoofs.GenericAtlas
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.FreeAction.Main

noncomputable section

namespace FormsAsCovers.Summit.Products.Roofs

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Filter Topology Model.Over Transport.Seeds
open Transport (Ultra IsCompanion IsSpare)
open Rate.Seed (dim dim_mono dim_map dim_nonneg dim_map_le dim_le_add)

theorem sub_map_le {K V W : Type} [OpField K] [AddCommGroup V] [Module Kᵐᵒᵖ V] [AddCommGroup W] [Module Kᵐᵒᵖ W] [Module.Finite Kᵐᵒᵖ V] [Module.Finite Kᵐᵒᵖ W]
    (f : V →ₗ[Kᵐᵒᵖ] W) {U U' : Submodule Kᵐᵒᵖ V} (l : U ≤ U') : dim (U'.map f) ⊥ - dim (U.map f) ⊥ ≤ dim U' ⊥ - dim U ⊥ := by
  rw [← dim_eq_sub l, ← dim_eq_sub (Submodule.map_mono l)]; exact dim_map_le (Submodule.le_comap_map ..) _

variable {P T ι κ : Type} [Divisors P] {d n₀ R : ℕ} {X : Summit.Model P d} {Y₀ Y : X.Over} {H : (convex P).Convex} {M₀ : Y₀.Mod H} {M : Y.Mod H} {𝒱 : Ultrafilter T}
  {δ η m r : ℝ}

theorem of_loss [∀ a, IsLat Y.C (M.obj a)] {a b s} (l : loss M a b s ≤ δ) {U : Submodule Y.Cᵐᵒᵖ (Bool → M.obj a)} {V : Submodule Y.Cᵐᵒᵖ (Bool → M.obj b)}
    (h : ∀ x ∈ U, (fun c => mul M a b s (x c)) ∈ V) : dim U ⊥ - Model.dim M a ≤ dim V ⊥ - Model.dim M b + δ ∧
      ∀ c, Model.dim M b - dim (V.map (.proj c)) ⊥ ≤ Model.dim M a - dim (U.map (.proj c)) ⊥ + δ := by
  rw [loss_eq (length_obj_ne_top_of_isLat M a) (length_obj_ne_top_of_isLat M b)] at l
  refine ⟨?_, fun c => ?_⟩
  · have := dim_le_add U ((mul M a b s).hom.compLeft Bool).ker ⊥
    rw [sup_bot_eq, dim_ker_pairs, ← Submodule.comap_bot (LinearMap.compLeft ..), ← dim_map, show dim (mul M a b s).hom.ker ⊥ = _ from Model.ker_eq (length_obj_ne_top_of_isLat M a)] at this
    linarith [dim_mono (Y := ⊥) ((Submodule.map_le_iff_le_comap (f := (mul M a b s).hom.compLeft Bool) (q := V)).2 h) le_rfl]
  · have one : Model.reach M a b s - _ ≤ Model.dim M a - _ := corank_map_le (mul M a b s).hom (U.map (.proj c))
    have two : dim ((U.map (.proj c)).map (mul M a b s).hom) ⊥ ≤ dim (V.map (.proj c)) ⊥ := dim_mono (by rintro _ ⟨_, ⟨x, m, rfl⟩, rfl⟩; exact ⟨_, h x m, rfl⟩) le_rfl
    linarith [Model.reach_le_left (b := b) (s := s) (length_obj_ne_top_of_isLat M a)]

structure Narrow (C : Ultra n₀ 𝒱 M₀ M) (D : Diagram ι κ M₀) (a : ι → Deg H) (φ : X.E n₀) (R : ℕ) (v f : Deg H) (η : ℝ) extends Roof M a R where
  comm (c a b u) : (Λ c).app a ≫ C.lim a b (fun _ => u) = C.lim a b (fun _ => u) ≫ (Λ c).app b
  fills (i c) : Model.dim M (v + a i) - η ≤ dim ((toRoof.row i v).map (.proj c)) ⊥
  W (i : ι) : Submodule Y.Cᵐᵒᵖ (Bool → M.obj (v + a i + f))
  graph (i) : defect (W i) ≤ η
  mem (j) : ∀ l ≤ R, ∀ x ∈ toRoof.row (D.src j) v, toSeparatedConstantPair.move (v + a (D.tgt j)) _ (scalar Y (l • φ)) l (fun c => (shifted C (D.g j)).app _ _ (x c)) ∈ W (D.tgt j)

structure Diagram.Fits (D : Diagram ι κ M₀) (a : ι → Deg H) : Prop where
  eq (j) : a (D.src j) + D.t j = a (D.tgt j)
  loop (i) : ∃ j, D.src j = i ∧ D.tgt j = i ∧ ∀ b, (D.g j).app b b = .id

set_option maxHeartbeats 1000000 in
theorem Matched.exists_narrow {C : Ultra n₀ 𝒱 M₀ M} {D : Diagram ι κ M₀} {a b φ} {v f : Deg H} (p : Matched C D a b φ R (Y.all.sec v) δ) (fits : D.Fits a)
    {E : Y₀.Sheaf H} (k : IsNice E M) (big : X.IsBig H) (wide : X.IsBig v) (deg : ∀ l ≤ R, ∀ p, X.val n₀ p (l • φ) ≤ f.1 p) (le : ∀ i, 0 ≤ (b i - (v + a i + f)).1)
    (convex : ∀ i, IsConvex (a i).1) (size : ∀ i, Model.dim M (a i) ≤ m ∧ Model.dim M (v + a i) ≤ m) (one : ∀ i, ∀ s ∈ Y.all.sec v, IsUnit s → loss M (a i) (v + a i) s ≤ δ)
    (two : ∀ i, loss M (v + a i) (v + a i + f) 1 ≤ δ) (three : ∀ i, loss M (v + a i + f) (b i) 1 ≤ δ) (r0 : 0 < r) (δ0 : 0 < δ) (rank : m * m ≤ δ * (r * X.vol v))
    (error : 14 * δ ≤ η) : ∃ (Y' : X.Over) (E' : Y'.Sheaf H) (I : Type) (𝒰 : Ultrafilter I) (L : Ultra n₀ 𝒰 M₀ E'.M) (G : Narrow L D a φ R v f η), E'.IsLike E ∧ G.r = r := by
  have := k.plain.space
  obtain ⟨L⟩ := k.nonempty_flat big
  let E' := (k.isTidy.flat L big).spread
  have : ∀ a, IsLat Y.flat.C ((spread L.mod).obj a) := E'.plain.space
  have same a : Model.dim (spread L.mod) a = Model.dim M a := dim_spread.trans (tendsto_nhds_unique (L.tendsto_dim a) tendsto_const_nhds)
  obtain ⟨U, cover⟩ := exists_cover n₀ L big k.thick wide.1 wide.3 r0 δ0.le
  obtain ⟨p', eΛ⟩ := exists_means U fun _ => p.toMeans
  replace deg (a : Deg H) (l) (h : l ≤ R) : ∀ p, X.val n₀ p (l • φ) ≤ (a + f - a).1 p := by rw [add_sub_cancel_left]; exact deg l h
  let A i := (Rk.closure (p.A i)).comap ((mul M (v + a i + f) (b i) 1).hom.compLeft Bool)
  let B i := ⨅ (l) (_ : l ≤ R), (A i).comap (p.ports.move (v + a i) _ (scalar Y (l • φ)) l)
  let W i := ⨅ (j) (_ : D.src j = i), (B (D.tgt j)).comap (((shifted C (D.g j)).app (v + a i) _).compLeft Bool)
  have iff {i x} : x ∈ W i ↔ ∀ j, D.src j = i → ∀ l ≤ R, p.ports.move (v + a (D.tgt j)) _ (scalar Y (l • φ)) l (fun c => (shifted C (D.g j)).app _ _ (x c)) ∈ A (D.tgt j) := by
    simp only [W, B, Submodule.mem_iInf, Submodule.mem_comap]; rfl
  have into (i s) (m : s ∈ Y.all.sec v) (z) (h : z ∈ p.Z i) : (fun c => mul M _ (v + a i) s (z c)) ∈ W i := iff.2 <| by
    rintro j rfl l lR
    have m : s ∈ Y.all.sec ↑(v + a (D.tgt j) - a (D.tgt j)) := sec_congr m
    simp only [shifted_mul _ (fits.eq j) (show v + a (D.src j) + D.t j = v + a (D.tgt j) by rw [add_assoc, fits.eq])]
    rw [move_mul _ m (scalar_mem Y (deg _ l lR))]
    refine Rk.le_closure _ (Eq.subst (motive := (· ∈ p.A _)) (funext fun c => .trans ?_
      (mul_move _ (Y.all.mul_mem_sub m (scalar_mem Y (deg _ l lR))) (Y.all.one (le _)) _ c).symm) (p.mem j s (sec_congr m) l lR z h))
    rw [one_mul, commute_scalar]
  have next (i x) (h : x ∈ W i) : (fun c => mul M _ (v + a i + f) 1 (x c)) ∈ A i := by
    obtain ⟨j, e, rfl, id⟩ := fits.loop i
    have := iff.1 h j e 0 R.zero_le
    simp only [shifted, id, ModuleCat.ofHom_id, zero_smul, scalar_zero] at this
    erw [C.id] at this; exact this
  have excess i : dim (A i) ⊥ ≤ Model.dim M (v + a i + f) + 2 * δ := by
    have := dim_le_add (Rk.closure (p.A i)) (p.A i) ⊥
    rw [sup_bot_eq, show dim _ (p.A i) = 0 from congrArg ENNReal.toReal (Rk.le_closure_iff.1 le_rfl)] at this
    linarith [(of_loss (three i) (U := A i) (V := Rk.closure (p.A i)) fun _ => id).1, p.graph i]
  have full i c : Model.dim M (v + a i) - 2 * δ ≤ dim ((W i).map (.proj c)) ⊥ := by
    linarith [(of_loss (one i 1 (Y.all.one wide.2) isUnit_one) (into i 1 (Y.all.one wide.2))).2 c, p.fills i c]
  choose V u eq sub large using fun i => cover (a i) (k.steady (convex i)) (fun s m u => by rw [add_comm (a i)]; exact (le_reach (one i s m u)).1) (p.Z i) (W i)
    (saturated_iInf fun _ => saturated_iInf fun _ => saturated_comap (saturated_iInf fun _ => saturated_iInf fun _ =>
      saturated_comap (saturated_comap (Rk.closed_closure _) _) _) _) (into i)
  refine ⟨_, E', _, _, .trans (fun _ => C) U, ⟨⟨p'.ports, r, Free.sheaf Y r0 H, Free.isFree .., u⟩, p'.comm, fun i c => ?_, fun i => limit U fun _ => A i, fun i => ?_,
    fun j l lR x m => ?_⟩, k.isLike L big, rfl⟩
  · have low : Model.dim M (v + a i) - 2 * δ ≤ dim (p.Z i) ⊥ := by
      linarith [(p.fills i c).trans (dim_map_le bot_le _), (abs_le.1 (Transport.Seeds.le_reach (one i 1 (Y.all.one wide.2) isUnit_one)).2.2).1]
    have high : dim (p.Z i) ⊥ ≤ 2 * m := le_trans (by
      simpa using! (dim_mono (X := p.Z i) (fun _ _ => rfl) le_rfl).trans (dim_ker_pairs (0 : Module.End Y.Cᵐᵒᵖ (M.obj (a i)))).le)
        (mul_le_mul_of_nonneg_left (size i).1 zero_le_two)
    have : dim (p.Z i) ⊥ * (2 * Model.dim M (v + a i) / (r * X.vol v)) ≤ 4 * δ := by
      rw [← mul_div_assoc, div_le_iff₀ (mul_pos r0 wide.3)]
      linarith [mul_le_mul high (size i).2 Model.dim_nonneg ((dim_nonneg ..).trans high)]
    refine le_of_le_of_eq (le_dim_limit U ((large i (Model.dim M (v + a i) - 9 * δ) (by linarith)).mono fun q l => ?_)) (congrArg (fun V => dim (Submodule.map (.proj c) V) ⊥) (eq i).symm)
    change Model.dim (spread L.mod) _ - _ ≤ _
    linarith [same (v + a i), sub_map_le (.proj c) (sub i q), full i c, (of_loss (two i) (next i)).1, excess i]
  · refine (defect_eq (limit U fun _ => A i)).trans_le ?_
    linarith [dim_limit_le U (.of_forall fun _ => excess i), le_dim_limit U (V := fun _ => A i) (c := true) (.of_forall fun _ => le_rfl), (of_loss (two i) (next i)).2 true,
      full i true]
  refine Eq.subst (motive := (· ∈ limit U _)) (funext fun c => ?_) (mem_limit ((eq _).le m) (fun _ c => (C.lim _ (v + a (D.tgt j)) fun _ => ModuleCat.ofHom ((D.g j).app _ _)) ≫
    mul M _ (v + a (D.tgt j) + f) (scalar Y (l • φ)) ≫ ModuleCat.ofHom (((p.Λ c).app (v + a (D.tgt j) + f)).hom ^ l)) (.of_forall fun q y h => iff.1 (sub _ q h) j rfl l lR))
  have pow b : U.lim b b (fun _ => ModuleCat.ofHom (((p.Λ c).app b).hom ^ l)) = ModuleCat.ofHom (((p'.Λ c).app b).hom ^ l) :=
    ModuleCat.hom_ext ((map_pow (limEnd U _) (fun _ => ((p.Λ c).app _).hom) _).trans (by rw [eΛ]; rfl))
  erw [U.comp (b := v + a (D.tgt j)), U.comp (b := v + a (D.tgt j) + f), pow, U.scalar (deg _ l lR)]; rfl

theorem _root_.FormsAsCovers.Summit.Products.Degrees.cv {e φ} {h Q f : Deg H} (k : Degrees X n₀ e h Q f φ) : Cv f :=
  Eq.subst (motive := IsConvex) (funext k.fibre).symm (Divisors.sup_mem (Divisors.unit_mem (zero_mem _)) (Divisors.unit_mem (X.unit n₀ φ)))

theorem _root_.FormsAsCovers.Summit.Products.Degrees.le_unit {e φ} {h Q f : Deg H} (k : Degrees X n₀ e h Q f φ) (l) (le : l ≤ R) (p) : X.val n₀ p (l • φ) ≤ (R • f).1 p :=
  (map_nsmul ..).trans_le ((nsmul_le_nsmul_right ((le_max_right ..).trans (k.fibre p).ge) l).trans (nsmul_le_nsmul_left ((le_max_left ..).trans (k.fibre p).ge) le))

variable (X n₀) in
theorem exists_narrow_inv_smul (e : ℕ) : ∃ r, ∀ {H : (convex P).Convex} {h Q f : Deg H} {φ} {N : ℕ} {σ : ℝ}, Degrees X n₀ e h Q f φ → 0 < σ → 0 < N → e ≤ σ * N →
    ∃ V, IsPolytope V ∧ 0 ≤ V ∧ V ∘ X.val n₀ = ((N : ℝ)⁻¹ • Q).1 ∧ ∀ᶠ n : ℕ in atTop, letI D := V + (n : ℝ)⁻¹ • (X.chart n₀).H
      IsPolytope D ∧ FormsAsCovers.Sheaf.Growth.Edges r D ∧ ∀ A, IsCompanion X n₀ A → Rate.IsNarrowPolytope A.variety σ D φ := by
  classical
  obtain ⟨r, edges⟩ := FormsAsCovers.Sheaf.Growth.exists_edges (X.chart n₀).polytope (X.chart n₀).variety.H_nonneg
  refine ⟨e + r, fun {H h Q f φ N σ} k σ0 N0 large => ?_⟩
  obtain ⟨s, ne, few, eq⟩ := k.poly
  let U : Val (X.E n₀) → ℝ := (fun G => s.sup' ne G) ⊔ 0
  have pU : IsPolytope U := .sup ⟨s, ne, rfl⟩ .zero
  have eU : U ∘ X.val n₀ = Q := funext fun p => (congrArg (· ⊔ (0 : ℝ)) (eq p).symm).trans (sup_of_le_left (k.nonneg p))
  have ef : Toric.seg φ ∘ X.val n₀ = f := funext fun p => (max_comm ..).trans (k.fibre p).symm
  have EU : FormsAsCovers.Sheaf.Growth.Edges e U := by
    have := ne.to_subtype
    obtain ⟨ψ, onto⟩ := Function.exists_surjective_iff.2 ⟨inferInstance, Function.Embedding.nonempty_of_card_le (α := s) (β := Fin e) (by simpa)⟩
    refine ⟨(ψ ·), fun i G => max_le_max (s.le_sup' G (ψ i).2) le_rfl, le_sup_right, fun G => ?_⟩
    obtain ⟨χ, m, e⟩ := s.exists_mem_eq_sup' ne G
    obtain ⟨i, k⟩ := onto ⟨χ, m⟩
    exact le_trans (by simp [U, Toric.seg, e, k]) (Finset.single_le_sum (f := fun i => Toric.seg (ψ i).1) (fun _ _ => Toric.seg_nonneg _) (Finset.mem_univ i) G)
  have inv {V : Val (X.E n₀) → ℝ} (p : IsPolytope V) (n : ℕ) : IsPolytope ((n : ℝ)⁻¹ • V) := by simpa using p.ratCast_smul (inv_nonneg.2 (n.cast_nonneg (α := ℚ)))
  have inv' {V : Val (X.E n₀) → ℝ} {r} (p : FormsAsCovers.Sheaf.Growth.Edges r V) (n : ℕ) : FormsAsCovers.Sheaf.Growth.Edges r ((n : ℝ)⁻¹ • V) := by
    simpa using Rate.edges_smul (q := (n : ℚ)⁻¹) (by simp) p
  have z : 0 ≤ (N : ℝ)⁻¹ • U := smul_nonneg (by simp) le_sup_right
  have cf : IsConvex f.1 := ef ▸ X.isConvex (by fun_prop)
  have cv : IsConvex ((N : ℝ)⁻¹ • Q.1) := k.poly.cv.smul (N : ℝ)⁻¹
  have vol (n : ℕ) : X.vol (Q.1 + n • f.1) = X.vol Q + n * (X.vol (Q.1 + f) - X.vol Q) := by
    have := FormsAsCovers.Sheaf.Growth.vol_nsmul_seg (X.chart n₀).variety pU φ n
    rw [X.vol_eq (by fun_prop), X.vol_eq pU, X.vol_eq (by fun_prop)] at this
    rw [← eU, ← ef]; exact this
  have lt : X.vol ((N : ℝ)⁻¹ • Q.1) < σ * X.vol ((N : ℝ)⁻¹ • Q.1 + f) := by
    have wide := k.wide
    rw [show (N : ℝ)⁻¹ • Q.1 + f = (N : ℝ)⁻¹ • (Q.1 + N • f.1) by match_scalars <;> field_simp, X.vol_smul k.poly.cv (by simp),
      X.vol_smul (U := Q.1 + N • f.1) (k.poly.cv.add (Cv.nsmul cf N)) (by simp), mul_left_comm]
    rw [vol] at wide ⊢
    gcongr
    nlinarith [mul_pos σ0 k.pos, pos_of_mul_pos_right (a := (e : ℝ)) (b := X.vol (Q.1 + f) - X.vol Q) (by linarith [k.pos]) (by simp)]
  have lim : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝[>] 0) := tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop
  have c := X.isConvex (X.chart n₀).polytope
  refine ⟨_, inv pU N, z, congrArg ((N : ℝ)⁻¹ • ·) eU, ?_⟩
  filter_upwards [lim.eventually ((X.tendsto_vol c cv).eventually_lt ((X.tendsto_vol c (Divisors.add_mem cv cf)).const_mul σ) lt), eventually_gt_atTop 0] with n lt n0
  have p := (inv pU N).add (inv (X.chart n₀).polytope n)
  refine ⟨p, (inv' EU N).add (inv' edges n), fun A comp => ⟨p, absorbs_of A ⟨(n : ℝ)⁻¹, by positivity, le_add_of_nonneg_left z⟩, ?_⟩⟩
  rw [comp.vol p, comp.vol (p.add (by fun_prop)), add_comm (_ • U), add_assoc]
  rw [← eU, ← ef] at lt; exact lt.le

variable (n₀) in
set_option maxHeartbeats 2000000 in
theorem exists_narrow (spare : IsSpare X) (e I : ℕ) (pos : 0 < η) : ∃ ε > 0, 3 * ε ≤ η ∧ ∀ θ ∈ Set.Ioc (0 : ℝ) 1, ∃ τ ∈ Set.Ioc 0 (θ / 2), ∀ K : ℕ, ∃ R : ℕ, ∃ B ≥ (2 * R : ℝ),
    ∀ ⦃H : (convex P).Convex⦄ ⦃h Q f : Deg H⦄ ⦃φ⦄, Degrees X n₀ e h Q f φ → Cv (θ • h - B • f) → ∀ ⦃Y : X.Over⦄ ⦃E : Y.Sheaf H⦄ ⦃M : Y.Mod H⦄, IsNice E M → ∀ m > 0,
    IsSlim E.M h θ m (ε * m) → ∀ ⦃ι κ : Type⦄ [Fintype ι] [Fintype κ] (D : Diagram ι κ M) a, D.Fits a → Fintype.card ι ≤ I → Fintype.card κ ≤ K →
    (∀ i, Cv (a i - θ • h) ∧ Cv (h - a i)) → ∃ (Y' : X.Over) (E' : Y'.Sheaf H) (I : Type) (𝒰 : Ultrafilter I) (L : Ultra n₀ 𝒰 M E'.M)
      (G : Narrow L D a φ R (τ • Q) (R • f) (η * m)), E'.IsLike E ∧ G.r * X.vol Q ≤ B * m := by
  classical
  have := spare.hard
  obtain ⟨ζ, ζ0, lt⟩ := exists_between (show 0 < min (1 / 4) (η / (168 * (I + 1))) by positivity)
  rw [lt_min_iff, lt_div_iff₀ (b := η) (by positivity)] at lt
  obtain ⟨ε, ε0, εζ, σ, σ0, i, moves⟩ := exists_onMoves X ζ0
  obtain ⟨r, slim⟩ := exists_narrow_inv_smul n₀ X e
  obtain ⟨g, lim⟩ := (spare.spare n₀ r i 0).hasLimits
  obtain ⟨c, moves⟩ := moves g
  have large {x : ℝ} (p : 0 < x) (y : ℝ) : ∀ᶠ k : ℕ in atTop, y ≤ x * k := (tendsto_natCast_atTop_atTop.const_mul_atTop p).eventually_ge_atTop y
  have small (c : ℝ) {y : ℝ} (p : 0 < y) := (tendsto_const_div_atTop_nhds_zero_nat c).eventually_le_const p
  obtain ⟨C, hC⟩ := (large (x := ε * ζ / 2) (by positivity) 10).exists
  have εζ' : ε * ζ / 2 ≤ ζ := by nlinarith
  have Iζ := mul_nonneg I.cast_nonneg ζ0.le
  refine ⟨ε * ζ / 6, by positivity, by linarith, fun θ ⟨θ0, θ1⟩ => ?_⟩
  obtain ⟨N, N0, eN, CN⟩ := ((eventually_gt_atTop 0).and ((large σ0 e).and (small (C + 4) (y := θ / 8) (by positivity)))).exists
  have τ0 : 0 < (N : ℝ)⁻¹ := by positivity
  rw [div_eq_mul_inv] at CN
  refine ⟨(N : ℝ)⁻¹, ⟨τ0, by linarith [mul_nonneg C.cast_nonneg τ0.le]⟩, fun K => ?_⟩
  obtain ⟨ℓ, two, Kℓ, ℓζ⟩ := ((eventually_ge_atTop 2).and ((eventually_ge_atTop K).and (small K ζ0))).exists
  obtain ⟨R, eR⟩ : ∃ R, 2 ^ ℓ ^ c = R := ⟨_, rfl⟩
  have extra : 0 < (ζ * (N : ℝ)⁻¹ ^ d)⁻¹ := by positivity
  refine ⟨R, 4 * (C * R + R) + (ζ * (N : ℝ)⁻¹ ^ d)⁻¹, by nlinarith [R.cast_nonneg (α := ℝ), C.cast_nonneg (α := ℝ)], ?_⟩
  intro H h Q f φ k fast Y E M nice m m0 thin ι κ _ _ D a fits nodes links rows
  obtain ⟨V, pV, V0, eV, slim⟩ := slim k σ0 N0 eN
  obtain ⟨x, x0, (am : Cv (h - x • (convex P).polar H))⟩ := k.ample
  have cQ := k.poly.cv
  have ch : Cv h := (Cv.add k.le cQ).is
  have cf := k.cv
  let γ : Deg H := ⟨_, k.chart⟩
  have cγ : Cv γ := X.isConvex (X.chart n₀).polytope
  obtain ⟨n, ⟨pD, edges, slim⟩, n0, -, (tiny : Cv _)⟩ := (slim.and ((eventually_gt_atTop 0).and ((tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop).eventually
    (Model.eventually_slight γ (δ := θ / 8 * x / (C + 4)) (by positivity))))).exists
  obtain ⟨w, ew⟩ : ∃ w, (N : ℝ)⁻¹ • Q + (n : ℝ)⁻¹ • γ = w := ⟨_, rfl⟩
  have eD : (V + (n : ℝ)⁻¹ • (X.chart n₀).H) ∘ X.val n₀ = w := by rw [← ew, Pi.add_comp, eV]; rfl
  have gap : 0 ≤ ((n : ℝ)⁻¹ • γ).1 := fun _ => mul_nonneg (by simp) ((X.chart n₀).variety.H_nonneg _)
  have big : X.IsBig ((N : ℝ)⁻¹ • Q).1 := Model.IsBig.smul ⟨cQ, k.nonneg, k.pos⟩ τ0
  have f0 : 0 ≤ f.1 := fun p => (le_max_left ..).trans (k.fibre p).ge
  have cw : Cv w := ew ▸ (cQ.smul _ τ0.le).add (cγ.smul (n : ℝ)⁻¹)
  obtain ⟨deg, ed⟩ : ∃ deg : ℕ × ℕ →+ Deg H, ∀ q, deg q = q.1 • w + q.2 • f := ⟨(multiplesHom _ w).coprod (multiplesHom _ f), fun _ => rfl⟩
  have cd q : Cv (deg q) := ed q ▸ (cw.nsmul _).add (cf.nsmul _)
  have top : Cv ((θ / 2) • h - deg (C + 4, C * R + R)) := ((((Cv.smul k.le (θ / 8)).add (cQ.smul (θ / 8 - (C + 4) * (N : ℝ)⁻¹))).add ((am.smul (θ / 8)).add (tiny.smul (C + 4)))).add
    ((fast.smul (1 / 4)).add (cf.smul ((ζ * (N : ℝ)⁻¹ ^ d)⁻¹ / 4)))).is (by
      simp only [ed, ← ew, Function.comp]; generalize (ζ * (N : ℝ)⁻¹ ^ d)⁻¹ = y; match_scalars <;> field_simp <;> ring)
  let S (u : Deg H) := Cv u ∧ Cv (deg (C + 4, C * R + R) - u)
  have sm {q} (l : q ≤ (C + 4, C * R + R)) : S (deg q) := let ⟨u, e⟩ := exists_add_of_le l; ⟨cd q, (cd u).is (by rw [e, map_add]; abel)⟩
  have step {u} (s : S u) : Cv u ∧ Cv ((θ / 2) • h - u) := ⟨s.1, (top.add s.2).is⟩
  have row {a b u v} (p : Cv (a - θ • h) ∧ Cv (h - a)) (s : S u) (t : S v) (e : a - v + u = b) : Cv b ∧ Cv (2 • h - b) := e ▸
    ⟨(((p.1.add (ch.smul (θ / 2))).add (step t).2).add s.1).is, (((p.2.add (ch.smul (1 - θ / 2))).add (step s).2).add t.1).is⟩
  have sm' (α β : ℝ) (l : ℕ) (p : 0 ≤ α ∧ α ≤ 1 ∧ 0 ≤ β ∧ β ≤ 1 ∧ l ≤ R) {u} (e : α • (N : ℝ)⁻¹ • Q + β • (n : ℝ)⁻¹ • γ + l • f = u) : S u := e ▸
    ⟨(((cQ.smul _ τ0.le).smul α p.1).add ((cγ.smul (n : ℝ)⁻¹).smul β p.2.2.1)).add (cf.nsmul l), (((sm (q := (1, l)) (by simp; omega)).2.add
      ((cQ.smul _ τ0.le).smul (1 - α))).add ((cγ.smul (n : ℝ)⁻¹).smul (1 - β))).is (by simp only [ed (1, l), ← ew]; module)⟩
  have s₀ : S 0 := sm' 0 0 0 (by simp) (by module)
  have s₁ : S ((N : ℝ)⁻¹ • Q) := sm' 1 0 0 (by simp) (by module)
  have := E.plain.space
  replace thin {Y' : X.Over} {M' : Y'.Mod H} (nice : IsNice E M') : IsSlim M' h (θ / 2) m (ε * ζ / 2 * m) := by
    have := nice.plain.space
    convert thin.like k.ample θ0 nice.size nice.kernels using 1; ring
  obtain ⟨_, A, L, same, off, odd, away⟩ := exists_moved n₀ nice.plain
  replace nice := nice.multiple L same odd
  have half : (V + (2 * n : ℝ)⁻¹ • (X.chart n₀).H) + (2 * n : ℝ)⁻¹ • (X.chart n₀).H = V + (n : ℝ)⁻¹ • (X.chart n₀).H := by module
  obtain ⟨Y', M', _, 𝒰, L', B, inherits, good, spans⟩ := lim k.big (length_obj_ne_top_of_isLat A.module) nice.thick pV pD V0 (2 * n : ℝ)⁻¹ (by positivity) le_rfl half.le _
    fun A comp rays => moves Y comp rays edges (slim A comp) (absorbs_of A ⟨(2 * n : ℝ)⁻¹, by positivity, le_sub_iff_add_le'.2 half.le⟩) ℓ two R eR.le
  rw [eD] at good spans; rw [eR] at good; rw [eV] at spans
  let node (i : ι) := (Fintype.equivFin ι i).1
  obtain ⟨base, eb, all⟩ : ∃ base : ℕ → Deg H, (∀ i, base (node i) = a i) ∧ ∀ i, Cv (base i - θ • h) ∧ Cv (h - base i) :=
    ⟨node.extend a fun _ => h, (Fin.val_injective.comp (Equiv.injective _)).extend_apply _ _, fun i => by
      rw [Function.extend_def]; split; exacts [rows _, ⟨(ch.smul (1 - θ)).is, Cv.zero.is⟩]⟩
  have hφ p : X.val n₀ p φ ≤ f.1 p := (le_max_right ..).trans (k.fibre p).ge
  have := inherits.space
  obtain ⟨p⟩ := nonempty_limit (C := L) (D := D) (a := a) (b := (a · + w + R • f)) (η := 12 * ((I + 1) * (ζ * m))) spans
    (Y'.sec_le (ew ▸ le_add_of_nonneg_right gap)) (fun i => (congrArg Subtype.val (by abel)).le) (k.le_unit (R := R)) inherits.dim <| good.mono fun q good => by
      have := nonempty_matched (I := I) (C := C) (φ := φ) (B := B q) off odd (base · - deg (C, C * R)) deg
        (fun q => ed q ▸ add_nonneg (nsmul_nonneg (show 0 ≤ w.1 from ew ▸ add_nonneg big.2 gap) q.1) (nsmul_nonneg f0 q.2)) L away D (node := node)
        (fun i => (Fin.is_lt _).le.trans nodes) (fun j => by rw [eb, eb, ← fits.eq]; abel) (eR ▸ Nat.le_self_pow (by positivity) 2) m0 ζ0 lt.1.le εζ (by linarith) hC
        ⟨links.trans Kℓ, by grw [links, mul_one_div, ℓζ]⟩ (cd _) (fun q l => (row (all _) (sm l.2) (sm (by simp)) rfl).elim (thin nice).size)
        (fun i _ q δ l s mem u => (thin nice).loss (row (all _) (sm (le_self_add.trans l)) (sm (by simp)) rfl) (step (sm (le_add_self.trans l))) mem u (by rw [map_add, add_assoc]))
        (by simpa [ed] using hφ) (by simpa only [ed, one_smul, zero_smul, add_zero] using good)
      rwa [show (fun i => base (node i) - deg (C, C * R) + deg (C, C * R)) = a by simp [eb],
        show (fun i => base (node i) - deg (C, C * R) + deg (C + 1, C * R + R)) = (a · + w + R • f) from funext fun i => by simp only [eb, ed]; module] at this
  replace nice := nice.inherits L' inherits
  have le : ε * ζ / 2 * m ≤ 12 * ((I + 1) * (ζ * m)) := by nlinarith
  have r₀ i := row (b := a i) (rows i) s₀ s₀ (by abel)
  have r₁ i := row (b := (N : ℝ)⁻¹ • Q + a i) (rows i) s₁ s₀ (by abel)
  have vol := big.pos
  obtain ⟨Y'', E', J, 𝒱, L'', G, like, rank⟩ := p.exists_narrow (r := m / (ζ * X.vol ((N : ℝ)⁻¹ • Q).1)) (η := η * m) fits nice k.big big (k.le_unit (R := R))
    (fun i => gap.trans_eq (congrArg Subtype.val (by rw [← ew]; abel))) (r₀ · |>.1) (fun i => ⟨(r₀ i).elim (thin nice).size, (r₁ i).elim (thin nice).size⟩)
    (fun i s mem u => ((thin nice).loss (r₀ i) (step s₁) mem u (add_comm ..)).trans le)
    (fun i => ((thin nice).loss (v := R • f) (r₁ i) (step (sm' 0 0 R (by simp) (by module))) (Y'.all.one (nsmul_nonneg f0 R)) isUnit_one rfl).trans le)
    (fun i => ((thin nice).loss (row (rows i) (sm' 1 0 R (by simp) rfl) s₀ (by module)) (step (sm' 0 1 0 (by simp) (by module))) (Y'.all.one gap) isUnit_one
      (v := (n : ℝ)⁻¹ • γ) (by rw [← ew]; abel)).trans le) (by positivity) (by positivity) (by
        rw [div_mul_eq_mul_div, mul_div_mul_right _ _ vol.ne']; field_simp; nlinarith [I.cast_nonneg (α := ℝ)]) (by nlinarith)
  refine ⟨Y'', E', J, 𝒱, L'', G, like, le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) m0.le)⟩
  have := k.pos
  rw [rank, Submodule.coe_smul, X.vol_smul cQ τ0.le]; field_simp

end FormsAsCovers.Summit.Products.Roofs

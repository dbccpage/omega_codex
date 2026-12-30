import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.Global.SaturatedBoxRanks

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda.Plane
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Model Model.Over RamanujanBound Matrix NearSectionPair
open FormsAsCovers.Summit.Products (xs relLength_triangle₂ relLength_mono₂)
open Fintype (card)

variable {F Ω P ι κ β γ : Type} [OpField F] [OpField Ω] [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} [Consts Y.C F] {M : Y.Mod H} [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ] [Fintype β] [Fintype γ] {S : Exchange Y.C F} {T : NearSectionPair H S} {L : Flat fun _ => M} {φ : F →ₒ Ω} (W : Plane S φ T.reserved) {𝒪 : Order Y.C F} {a : ι → Deg H}
  {b : κ → Deg H} {k : ι → ℕ} {l : κ → ℕ} {ε μ : ℝ} (C : Reduction (Up W.E)) (A : ∀ i, T.Frame L 𝒪 (a i) (k i)) {B : ∀ j, T.Frame L 𝒪 (b j) (l j)}

structure Side (𝒦 : T.Rays L a) : Prop where
  mem (i e r) : up W.j ((A i).G e r) ∈ C.ring
  exact (i) (e : T.Letter M (a i)) : e.IsExact L
  size : Tendsto (fun v => xs ⊤ (𝒦 v) / area v) atTop (𝓝 (∑ i, Mx.rk (A i).P))
  pure {θ : ℝ × ℝ} {y : Up Ω} {z : Up F} : W.Scalar θ y z → 𝒦.IsPure θ z
  spans (Θ : ℝ) {ε : ℝ} : 0 < ε → ∃ (n : ℕ) (e : ∀ i, Fin n → T.Letter M (a i)), ∑ i, Mx.rk (A i).P ≤ ∑ i, Mx.rk (of fun r g => C.ρ ⟨_, mem i (e i g) r⟩) + ε ∧
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ ⦃θ y z⦄, θ.2 ∈ Set.Ioo 0 Θ → W.Scalar θ y z → ∀ {γ : Type} [Fintype γ] (E : ∀ i, γ → _), (∀ i g, ∃ c, E i c = e i g) →
      Mean θ (fun w => xs ⊤ ((W.cover L E (w - (t, t)) w).range ⊔ (T.times L a z (w - θ) w).range)) ε

variable {W C A} {𝒦 𝒩 : T.Rays L a} {𝒦' : T.Rays L b} [Serves Y.C F] {R : T.Room} {U : Set Site}

omit [Fintype ι] [DecidableEq ι] [Serves Y.C F] in
theorem Vectors.exists_more (p : W.Vectors M a) (e : ∀ i, γ → T.Letter M (a i)) : ∃ (q : W.Vectors M a) (g : γ → q.γ), (fun i t => q.e i (g t)) = e ∧ Mx.img (q.val A) = Mx.img (p.val A) ∧
    ∀ u v, (q.lin L u v).range = (p.lin L u v).range := by
  obtain ⟨q, g, eq, _⟩ : ∃ (q : W.Vectors M a) (g : γ → q.γ), (fun i t => q.e i (g t)) = e ∧ IsEmpty q.β := ⟨⟨γ, Empty, e, 0, fun _ _ => zero_mem _⟩, id, rfl, inferInstanceAs (IsEmpty Empty)⟩
  refine ⟨p.add q, .inr ∘ g, eq, (p.img_add A q).trans (sup_eq_left.2 ?_), fun u v => (p.range_add q).trans (sup_eq_left.2 ?_)⟩ <;>
    exact fun _ ⟨x, k⟩ => by rw [← k, Subsingleton.elim x 0, LinearMap.map_zero]; exact Submodule.zero_mem _

omit [Serves Y.C F] in
theorem π_zero {a} (e : T.Letter M a) (w) : e.π L w 0 = 0 := (congrArg (e.f.lim L w) (by simpa using T.π_smul L e.good (S.O w).zero_mem 0)).trans (LinearMap.map_zero _)

omit [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
theorem Scalar.push {θ y z v} (h : W.Scalar θ y z) {s : κ → ι → _} (fresh : ∀ j i, R.Fresh (a i) (b j) (s j i)) (x) :
    T.times L b z (v - θ) v (NearSectionPair.push L (fresh · · |>.free.maps M) _ x) = NearSectionPair.push L (fresh · · |>.free.maps M) v (T.times L a z _ v x) := funext fun j => by
  simp only [NearSectionPair.times, LinearMap.coe_piMap, Pi.map_apply, push_apply, map_sum, (fresh j _).lim]
  exact Finset.sum_congr rfl fun i _ => ((fresh j i).add (T.deg (v - θ))).comm L (by simpa using T.poly_mem h.1 h.poly) ((up T.ι).lies_iff.2 (h.lies.mono R.le)) (by abel) _

omit [DecidableEq ι] [DecidableEq κ] [Serves Y.C F] in
theorem cover_pad {g v w} (margin : IsMargin g) (p : 0 ≤ v) (k : v + g = w) (f : ∀ j i, T.Maps M (a i) (b j)) (e : ∀ i, γ → T.Letter M (a i)) (e' : ∀ j, β → T.Letter M (b j)) (x j) :
    push L f w (W.cover L e v w x) j = W.cover L (fun j => Sum.elim (fun c : Σ _ : ι, γ => (e c.1 c.2).map (f j c.1)) (e' j)) v w
      (LinearMap.pi (R := (Up Y.C)ᵐᵒᵖ) (fun r : Σ _ : κ, (Σ _ : ι, γ) ⊕ β => r.2.elim (.proj (φ := fun _ => W.Γ v)) 0) x) j := by
  rw [push_apply, cover_apply margin p k]
  simp only [cover_apply margin p k, map_sum, Fintype.sum_sum_type, LinearMap.pi_apply, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, LinearMap.zero_apply, LinearMap.map_zero, π_zero,
    Finset.sum_const_zero, add_zero, Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => (Maps.lim_trans ..).symm

namespace Side
variable (h : W.Side C A 𝒦)

def coords (e : ∀ i, γ → T.Letter M (a i)) := blockDiagonal' fun i => of fun r g => (⟨_, h.mem i (e i g) r⟩ : C.ring)

omit [Fintype γ] [Serves Y.C F] in
theorem val_coords (e : ∀ i, γ → _) : (h.coords e).map C.ring.subtype = blockDiagonal' fun i => W.lift (mx (A i).G (e i)) := blockDiagonal'_map _ _ rfl

theorem exists_relations (c : T.Clears) {n} {e : ∀ i, γ → T.Letter M (a i)} (g : Fin n → γ) (large : ∑ i, Mx.rk (A i).P ≤ ∑ i, Mx.rk (of fun r t => C.ρ ⟨_, h.mem i (e i (g t)) r⟩) + ε) (p : 0 < ε) :
    ∃ z : Matrix (Σ _ : ι, γ) (Σ _ : ι, γ) (Up W.E), (h.coords e).map C.ring.subtype * z = 0 ∧ card (Σ _ : ι, γ) - Mx.rk z ≤ ∑ i, Mx.rk (A i).P + ε ∧
      card (Σ _ : ι, γ) ≤ Mx.rk ((h.coords e).map C.ρ) + Mx.rk z + 2 * ε ∧ ∀ᶠ u in atTop, (∀ a b, up W.ψ (z a b) ∈ W.wide u) ∧
        ∀ v ≥ u, ∀ x, (fun i => W.sum L (e i) v (W.block z u v x ⟨i, ·⟩)) = 0 := by
  obtain ⟨z, null, rank, k⟩ := (Presents.pi fun i => W.presents c (A i) (e i)).kills p
  simp only [rk_blocks, rk_hom] at rank
  grw [Finset.sum_le_sum (g := fun i => Mx.rk (A i).P) fun i _ => (congrArg Mx.rk (Matrix.ext fun r g => congrFun ((A i).fix (e i g)) r : (A i).one * mx (A i).G (e i) = mx (A i).G (e i))).ge.trans
    ((Mx.rk_mul_le_left ..).trans_eq (rk_hom ..))] at rank
  refine ⟨z, h.val_coords e ▸ null, by linarith, ?_, k⟩
  rw [coords, blockDiagonal'_map _ _ C.ρ.map_zero, rk_blocks]
  grw [← Finset.sum_le_sum (f := fun i => Mx.rk (of fun r t => C.ρ ⟨_, h.mem i (e i (g t)) r⟩)) fun i _ => Mx.rk_submatrix_le ((of fun r g => (⟨_, h.mem i (e i g) r⟩ : C.ring)).map C.ρ) id g]; linarith

include h in
set_option maxHeartbeats 1000000 in
theorem mean [Nonempty κ] (h' : W.Side C B 𝒦') (c : T.Clears) {s : κ → ι → _} (fresh : ∀ j i, R.Fresh (a i) (b j) (s j i))
    (keeps : ∀ v, 𝒦 v ≤ (𝒦' v).comap (push L (fresh · · |>.free.maps M) _)) {σ : Matrix _ _ C.ring} (val : σ.map C.ring.subtype = W.lift (pushMat A B (fresh · · |>.free.maps M)))
    {x : Matrix (Σ i, Fin (k i)) β C.ring} (full : Mx.rk (x.map C.ρ) = Mx.rk (x.map C.ring.subtype)) (pure : ∀ {θ y z}, W.Scalar θ y z → W.Commutes U θ z → 𝒩.IsPure θ z)
    (rate : Tendsto (fun v => xs (𝒩 v) (𝒦 v) / area v) atTop (𝓝 (Mx.rk (x.map C.ring.subtype)))) (near : ∀ ε > 0, ∃ p : W.Vectors M a,
      Close ε (Mx.img (x.map C.ring.subtype)) (Mx.img (p.val A)) ∧ ∀ᶠ u in atTop, ∀ᶠ v in atTop, xs (p.lin L u v).range (𝒩 (v + 1)) ≤ ε * area v) (μ0 : 0 < μ) (pos : 0 < ε) :
    ∀ᶠ t : ℝ × ℝ in 𝓝 (μ, 0), ∀ ⦃θ y z⦄, θ.2 = t.1 → W.Scalar θ y z → W.Commutes U θ z → W.MatchesCellLattice C y θ μ t.2 →
      Mean θ (fun v => |xs ((𝒩 v).map (push L (fresh · · |>.free.maps M) _)) (𝒦'.box θ z v) - μ * Mx.rk ((σ * x).map C.ρ) * v.1|) ε := by
  classical
  obtain ⟨η, η0, small⟩ := exists_pos_mul_lt pos (27 * μ + 3)
  obtain ⟨⟨n, e, large, gen⟩, n', e', large', gen'⟩ := And.intro (h.spans (μ + 1) η0) (h'.spans (μ + 1) η0)
  obtain ⟨p, g, rfl, close, near⟩ : ∃ (p : W.Vectors M a) (g : Fin n → p.γ), (fun i t => p.e i (g t)) = e ∧
      Close η (Mx.img (x.map C.ring.subtype)) (Mx.img (p.val A)) ∧ ∀ᶠ u in atTop, ∀ᶠ v in atTop, xs (p.lin L u v).range (𝒩 (v + 1)) ≤ η * area v := by
    obtain ⟨p, k⟩ := near η η0
    obtain ⟨q, g, eq, a, b⟩ := p.exists_more (A := A) e
    exact ⟨q, g, eq, by simpa only [a, b] using k⟩
  let E (j) : (Σ _ : ι, p.γ) ⊕ Fin n' → _ := Sum.elim ((p.map (fresh · · |>.free.maps M)).e j) (e' j)
  have ex (i g) := h.exact i (p.e i g)
  have ex' (j g) := h'.exact j (E j g)
  obtain ⟨⟨r, null, rank, cell, kills⟩, r', null', rank', cell', kills'⟩ := And.intro (h.exists_relations c g large η0) (h'.exists_relations c (e := E) .inr large' η0)
  let J : Matrix (Σ _ : κ, (Σ _ : ι, p.γ) ⊕ Fin n') (Σ _ : ι, p.γ) C.ring := padded κ (Fin n') 1
  have pad {β : Type} (y : Matrix (Σ _ : ι, p.γ) β (Up W.E)) : J.map C.ring.subtype * y = padded κ (Fin n') y := by ext ⟨_, _ | _⟩ <;> simp [J, mul_apply, one_apply, apply_ite]
  have vec {β : Type} (y : Matrix (Σ _ : ι, p.γ) β (Up W.E)) : (h.coords p.e).map C.ring.subtype * y = of fun r c => ∑ g, up W.j ((A r.1).G (p.e r.1 g) r.2) * y ⟨r.1, g⟩ c :=
    h.val_coords p.e ▸ Matrix.ext fun r c => blockDiagonal'_mulVec (fun i => W.lift (mx (A i).G (p.e i))) (y · c) r.1 r.2
  have square := C.square (G' := h'.coords E) (S := σ) (J := J) (J' := of fun g => Pi.single ⟨Classical.ofNonempty, .inl g⟩ 1) (y := p.y)
    (Matrix.map_injective C.ring.subtype_injective <| by
      simp only [Matrix.map_mul, val, val_coords]
      refine Matrix.ext fun ⟨j, r⟩ ⟨i, g⟩ => (blockDiagonal'_mulVec (fun j => W.lift (mx (B j).G (E j))) (J.map C.ring.subtype · ⟨i, g⟩) j r).trans ?_
      rw [mul_apply, Fintype.sum_sigma, Fintype.sum_eq_single i fun _ n => Finset.sum_eq_zero fun _ _ => by rw [blockDiagonal'_apply_ne _ _ _ n, mul_zero]]
      simp only [blockDiagonal'_apply_eq]
      exact .trans (by simp [mulVec, dotProduct, J, one_apply, apply_ite]; rfl) ((congrArg (up W.j) (congrFun (mat_G (A i) (B j) ((fresh j i).free.maps M) (p.e i g)) r).symm).trans
        ((up W.j).toRingHom.map_mulVec ..)))
    (by ext1; simp [mul_apply, Pi.single_apply, J]) null null' cell cell' full (vec p.y ▸ close)
  have lower : Mx.rk (x.map C.ring.subtype) - η ≤ xs (C.red (fromCols p.y r)) (C.red r) := by
    have t : mass _ ≤ _ + mass _ := relLength_triangle₂ (C.red (fromCols p.y r)) (C.red r) ⊥
    have m := (abs_le.1 close.abs_le).2
    rw [Vectors.val, ← vec, mass_img, mass_img] at m; rw [C.mass_red, C.mass_red] at t; linarith [rk_cols p.y null]
  rw [pad] at square
  have ring (i j) : r i j ∈ W.ring := kills.mono fun _ k => k.1 i j
  have both (i) : ∀ j, fromCols p.y r i j ∈ W.ring := Sum.rec (p.mem i) (ring i)
  obtain ⟨α, α', card₁, card₂⟩ : ∃ α α' : ℝ, card (Σ _ : ι, p.γ) = α ∧ card (Σ _ : κ, (Σ _ : ι, p.γ) ⊕ Fin n') = α' := ⟨_, _, rfl, rfl⟩
  filter_upwards [(continuous_fst.tendsto (μ, (0 : ℝ))).eventually_mem (Ioo_mem_nhds μ0 (lt_add_one μ)), (Continuous.tendsto' (f := fun t : ℝ × ℝ => (t.1 - μ) * (17 * η + Mx.rk (x.map C.ring.subtype) -
    ∑ i, Mx.rk (A i).P - ∑ j, Mx.rk (B j).P) + 2 * (α + α') * t.2) (by fun_prop) (μ, 0) 0 (by simp)).eventually_le_const (sub_pos.2 small)]
  rintro ⟨_, δ⟩ bound small θ y z ⟨⟩ scalar fit ties
  have θ0 : 0 < θ.2 := bound.1
  obtain ⟨t, ⟨gen, gen'⟩, le⟩ := ((gen.and gen').and (Ioc_mem_nhdsGT one_pos)).exists
  have margin : IsMargin (t, t) := ⟨t, le, rfl⟩
  generalize (t, t) = o at margin gen gen'
  have one := W.scalar_one (sub_nonneg.2 margin.mem.2)
  obtain ⟨u, ⟨⟨⟨mem, kills⟩, -, kills'⟩, near, wide⟩, tie, obj599⟩ := (((kills.and kills').and (near.and (eventually_all.2 fun i => eventually_all.2 (p.mem i)))).and ((ties _ r both ring).and
    (ties (padded κ (Fin n') (fromCols p.y r)) r' (by rintro ⟨_, _ | _⟩ _; exacts [both .., zero_mem _]) fun i j => kills'.mono fun _ k => k.1 i j))).exists
  obtain ⟨m, tie, obj599⟩ := (tie.and obj599).exists
  rw [card₁] at tie rank; rw [card₂] at obj599 rank'
  have out := scalar.mean_outside (m := m) (𝒦 := 𝒦) (x := fromCols p.y r) margin ex θ0 (pure scalar fit) (pure one (W.commutes_one one.1)) (fun i => Sum.rec (wide i) (mem i)) η0 both <|
    (near.and (eventually_ge_atTop u)).mono fun v k => (relLength_mono₂ (by
      rw [Vectors.lin, LinearMap.range_comp, show (W.block (fromCols p.y r) u v).range = (W.block p.y u v).range ⊔ (W.block r u v).range from range_blocks _, Submodule.map_sup]
      exact sup_le (LinearMap.range_comp ..).ge (by rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩; exact Set.mem_of_eq_of_mem (kills v k.2 t) (p.lin L u v).range.zero_mem)) le_rfl).trans k.1
  have D := mean_unseen (Z := W.reduced y θ m r u) θ0 (h.pure scalar) h.size (tie.mono fun _ k => k.mono fun _ => And.right) (gen bound scalar p.e fun _ c => ⟨g c, rfl⟩) η0
  have D' := mean_unseen (Z := W.reduced y θ m r' u) θ0 (h'.pure scalar) h'.size (obj599.mono fun _ k => k.mono fun _ => And.right) (gen' bound scalar E fun _ c => ⟨.inr c, rfl⟩) η0
  refine (((((((D'.add D).add out).add out).add (.difference θ0 (eventually_Icc rate η0))).add (.of_back θ0 o (a := α * δ - μ * xs (C.red (fromCols p.y r)) (C.red r))
    (f := fun v => -xs (W.reduced y θ m (fromCols p.y r) u v) (W.reduced y θ m r u v)) (tie.mono fun _ k => k.mono fun _ k => by linarith [(abs_le.1 k.1).1]))).add
    (.of_back θ0 o (a := α' * δ + μ * (7 * η) + η) (f := fun v => |xs (W.reduced y θ m (padded κ (Fin n') (fromCols p.y r)) u v) (W.reduced y θ m r' u v) - μ * Mx.rk ((σ * x).map C.ρ) * (v + o).1|) <|
      obj599.mono fun _ k => (k.and ((eventually_ge_atTop 0).and ((tendsto_id.const_mul_atTop η0).eventually_ge_atTop |μ * Mx.rk ((σ * x).map C.ρ) * o.1|))).mono fun t k => ?_)).mono θ0 ?_).le ?_
  · rw [Prod.fst_add, mul_add, ← sub_sub, add_mul]
    refine (abs_sub ..).trans (add_le_add ?_ k.2.2)
    grw [abs_sub_le, k.1.1, ← sub_mul, ← mul_sub, abs_mul, abs_mul, abs_sub_comm, square, abs_of_pos μ0, abs_of_nonneg k.2.1, add_mul]
  swap; · dsimp only at small ⊢; linear_combination small + μ * (rank + rank' + lower)
  filter_upwards [(tendsto_back o).eventually_ge_atTop θ, (tendsto_back o).eventually_ge_atTop u, eventually_ge_atTop θ] with v big high far
  have v0 := scalar.nonneg.trans big
  have layer := relLength_sup_range_le_sub (Submodule.map_le_iff_le_comap.2 (pure scalar fit (sub_nonneg.2 far) (sub_add_cancel ..)).ge) (𝒦 v)
  rw [h.pure scalar (sub_nonneg.2 far) (sub_add_cancel ..)] at layer; rw [sub_add_cancel v o]
  refine (abs_sub_le ..).trans (add_le_add ((square_le (Z₁ := W.reduced y θ m (fromCols p.y r) u (v - o)) (scalar.relations_le margin ex (h.pure scalar) (h.pure one) kills big high)
    (scalar.relations_le margin ex' (h'.pure scalar) (h'.pure one) kills' big high) (sup_le ((keeps v).trans (Submodule.comap_mono le_sup_left)) ?_) ?_).trans
      (add_le_add (add_le_add le_rfl layer) le_rfl)) le_rfl)
  · rintro _ ⟨w, rfl⟩; exact Submodule.mem_sup_right ⟨_, scalar.push fresh w⟩
  rw [scalar.reduced_pad _ v0, Submodule.map_sup, sup_assoc, ← Submodule.map_comp, ← Submodule.map_comp]
  refine congrArg₂ _ (congrArg (Submodule.map · _) (LinearMap.ext fun w => funext fun j => ?_)) (right_eq_sup.2 ?_)
  · exact cover_pad margin v0 (sub_add_cancel v o) (fresh · · |>.free.maps M) p.e e' w j
  rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩; exact Submodule.mem_sup_right ⟨_, (scalar.cover margin ex' (sub_nonneg.2 big) (by abel) (sub_add_cancel ..) (sub_add_cancel ..) w).symm⟩

end FormsAsCovers.Summit.Prime.Yoneda.Plane.Side

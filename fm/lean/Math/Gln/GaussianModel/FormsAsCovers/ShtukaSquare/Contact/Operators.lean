import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Contact.Limit
import Gln.GaussianModel.QuaternionForms.ValuedFieldLimits.Rescaling.Main

noncomputable section

namespace FormsAsCovers.Blur.Contact

open Grand GaussianFoundations.Galois GaussianFoundations.Laurent Filter Topology Matrix Function
open GaussianFoundations hiding red
open QuaternionForms hiding red ulim
open GaussianFoundations.Laurent.Converse (line mem_line line_le)

variable {k L : Lin} [Sited k] [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {ι R R' E F : Type} [Finite ι] [VField E] [VField F] [OpField R] [OpField R']
  {θ : Far.Pos} {ε : ℝ}

theorem linEmb_line (φ : R →ₒ R') (a : ι → R) : linEmb φ (line a) = line fun j => φ (a j) := by
  have h {R : Type} [OpField R] (a : ι → R) : line a = (column fun j => (toOp R (a j)).graph).map .snd := by
    rw [column_graph]; exact eq_of_forall_ge_iff (by simp [Lin.Sub.map_le_iff])
  rw [h, h]; simp [column]

theorem exists_projection [Fintype ι] (X : (lin R).Sub ι) : ∃ e : Matrix ι ι R, (∀ j, (e · j) ∈ X) ∧ ∀ x ∈ X, e *ᵥ x = x := by
  classical
  obtain ⟨p, h⟩ := Converse.exists_proj (Converse.fg_mod X)
  refine ⟨.of fun i j => p ((1 : Matrix ι ι R) · j) i, fun j => h.map_mem _, fun x m => Eq.trans ?_ (h.map_id x m)⟩
  conv_rhs => rw [← one_mulVec x, mulVec_eq_sum, map_sum]
  rw [mulVec_eq_sum]; exact Finset.sum_congr rfl fun j _ => (p.map_smul ..).symm

theorem isProj_linEmb [Fintype ι] (φ : R →ₒ E) {X : (lin R).Sub ι} {e : Matrix ι ι R} (int : ∀ i j, 0 ≤ v (φ (e i j))) (mem : ∀ j, (e · j) ∈ X)
    (fix : ∀ x ∈ X, e *ᵥ x = x) : IsProj (linEmb φ X) (e.map φ) := by
  refine ⟨Mx.le_v.2 int, mulVec_mem fun j => mem_linEmb φ (mem j), ?_⟩
  obtain ⟨s, a, rfl⟩ := Converse.exists_lines X
  rw [Hom.map_finsetSup]
  refine Finset.sup_induction (p := fun Y : (lin E).Sub ι => ∀ {x}, x ∈ Y → e.map φ *ᵥ x = x) (by simp) (fun _ h _ k _ m => ?_) fun i m x l => ?_
  · obtain ⟨x, p, y, q, rfl⟩ := Lin.Sub.mem_sup.1 m; rw [mulVec_add, h p, k q]
  · obtain ⟨c, l⟩ := mem_line.1 (linEmb_line φ (a i) ▸ l)
    ext j; rw [← l, ← congrFun (fix _ (line_le.1 (Finset.le_sup (f := fun i => line (a i)) m))) j]; simp [mulVec, dotProduct, ← l, Finset.sum_mul, mul_assoc]

theorem lat_mono {X Y : (lin E).Sub ι} (l : X ≤ Y) : lat X ≤ lat Y := fun x m => by rw [mem_lat] at m ⊢; exact l m

theorem lat_linEmb_sup {φ : R →ₒ E} (int : ∀ a, 0 ≤ v (φ a)) (X Y : (lin R).Sub ι) : lat (linEmb φ (X ⊔ Y)) = lat (linEmb φ X) ⊔ lat (linEmb φ Y) := by
  have := Fintype.ofFinite ι
  obtain ⟨e, mem, fix⟩ := exists_projection (X ⊔ Y)
  have h := isProj_linEmb φ (fun _ _ => int _) mem fix
  choose a p b q sum using fun j => Lin.Sub.mem_sup.1 (mem j)
  have part {Z : (lin R).Sub ι} {a : ι → ι → R} (p : ∀ j, a j ∈ Z) (x : ι → 𝒪 E) : ∃ y ∈ lat (linEmb φ Z), ∀ i, (y i : E) = ∑ j, φ (a j i) * x j := by
    refine ⟨fun i => .mk (∑ j, φ (a j i) * x j) (le_v_sum fun j _ => v_mul_nonneg (int _) (x j).v_nonneg), ?_, fun _ => rfl⟩
    rw [mem_lat]; exact mulVec_mem (e := .of fun i j => φ (a j i)) (fun j => mem_linEmb φ (p j)) fun j => x j
  refine le_antisymm (fun x m => ?_) (sup_le (lat_mono ((linEmb φ).mono le_sup_left)) (lat_mono ((linEmb φ).mono le_sup_right)))
  obtain ⟨y, p, r⟩ := part p x
  obtain ⟨z, q, s⟩ := part q x
  rw [mem_lat] at m
  rw [Submodule.mem_sup]; refine ⟨y, p, z, q, funext fun i => 𝒪.ext (.trans ?_ (congrFun (h.fix m) i))⟩
  simp [r, s, mulVec, dotProduct, ← fun j => congrFun (sum j) i, add_mul, Finset.sum_add_distrib]

theorem exact_linEmb {φ : R →ₒ E} (int : ∀ a, 0 ≤ v (φ a)) : Exact (linEmb φ) := fun θ ι _ X Y => by
  have k := excess_reduction_eq_len (θ := θ) (linEmb φ (X ⊔ Y)) (linEmb φ Y)
  rw [lat_linEmb_sup int, Len.sup_left, Len.eq_zero (show lat (linEmb φ Y) ≤ lat (linEmb φ X) ⊔ (mulϖ θ.1 ⊤ ⊔ lat (linEmb φ Y)) from
    le_sup_of_le_right le_sup_right), add_zero, ← excess_reduction_eq_len,
    ENNReal.ofReal_eq_ofReal_iff (mul_nonneg θ.2.le (exc_nonneg ..)) (mul_nonneg θ.2.le (exc_nonneg ..)), mul_right_inj' θ.2.ne'] at k
  rw [← k, excess_of_ge₂ ((red θ).mono ((linEmb φ).mono le_sup_right))]; simp only [Spec.rk_eq, Emb.rk_eq]; rfl

theorem exc_red_linEmb_of_scales {c : Far.Pos} {φ : E →ₒ F} (s : Scales c φ) (X Y : (lin E).Sub ι) :
    exc (red θ (linEmb φ X)) (red θ (linEmb φ Y)) = exc (red (c⁻¹ * θ) X) (red (c⁻¹ * θ) Y) := by
  classical
  have := Fintype.ofFinite ι
  have map {X : (lin E).Sub ι} {e} (h : IsProj X e) : IsProj (linEmb φ X) (e.map φ) :=
    isProj_linEmb φ (fun i j => s.v_nonneg_iff.2 (Mx.le_v.1 h.int i j)) (fun j => by simpa using! h.mem (Pi.single j 1)) fun _ => h.fix
  obtain ⟨e, h⟩ := exists_isProj X
  obtain ⟨f, k⟩ := exists_isProj Y
  rw [h.excess_reduction_eq_card_sub k, (map h).excess_reduction_eq_card_sub (map k)]
  lift e to Matrix ι ι (𝒪 E) using h.int
  lift f to Matrix ι ι (𝒪 E) using k.int
  have : (Mx.val e).map φ - (Mx.val f).map φ * (Mx.val e).map φ = (Mx.val (e - f * e)).map φ := by rw [Mx.val_sub, Mx.val_mul]; ext; simp [Matrix.mul_apply]
  rw [this, show Mx.lenTo θ ((Mx.val _).map φ) = _ from Mx.lenTo_depth s.int s.depth_int c.2 θ _]
  rw [Positive.val_mul, Positive.coe_inv, inv_mul_eq_div]; simp [div_div_eq_mul_div, mul_comm c.1]

protected theorem IsContact.flow {y x : SitedFieldEmbedding (Sht (matrices L) n) (lin E)} (h : IsContact y x) (ξ : ℝ) {φ : E →ₒ F} (s : Scales ξ.exp⁻¹ φ) :
    IsContact ((linEmb φ).comp (y.comp (Sht.flow _ n ξ))) ((linEmb φ).comp (x.comp (Sht.flow _ n ξ))) := by
  have e θ {ι : Type} [Finite ι] := exc_red_linEmb_of_scales (ι := ι) (θ := θ) (c := (Far.Pos.exp ξ)⁻¹) s
  refine ⟨fun θ _ _ X Y => (e ..).trans (h.left.comp (Sht.flow _ n ξ) _ X Y), fun θ _ _ X Y => (e ..).trans (h.right.comp (Sht.flow _ n ξ) _ X Y), by simp [h.const],
    fun z => by simp [Sht.flow_leg₁ z, h.leg₁ (legField_frob z ξ)], fun z => by simp [Sht.flow_leg₂ z, h.leg₂ (legField_frob z ξ)], fun θ _ _ X => ?_⟩
  simp only [dist_eq_excess_add_excess, SitedFieldEmbedding.comp_apply, e]
  rw [← dist_eq_excess_add_excess, inv_inv]; exact (h.dist_le ..).trans_eq (modulus_flow X ξ)

theorem mul_exc_red_eq_len_of_ker {Y : (lin E).Sub ι} {q : (ι → 𝒪 E) →ₗ[(𝒪 E)ᵐᵒᵖ] 𝒪 E} (o : Surjective q) (h : q.ker = lat Y) (X) :
    .ofReal (θ * exc (red θ X) (red θ Y)) = Len ((lat X).map q) (mulϖ θ ⊤) := by rw [excess_reduction_eq_len, Len.map_left, Levels.comap_mulϖ_top o, h]

theorem mem_lat_graph {a : E} {x} : x ∈ lat (toOp E a).graph ↔ a * x (.inl ()) = x (.inr ()) := by
  rw [mem_lat, show (toOp E a).graph = _ from Converse.graph_mulLeft]; simp [mem_line, Unique.forall_iff]

theorem excess_reduction_graph (a b : 𝒪 E) : θ * exc (red θ (toOp E a).graph) (red θ (toOp E b).graph) = θ - lenTo θ (a - b : E) := by
  obtain ⟨q, val⟩ : ∃ q : (Unit ⊕ Unit → 𝒪 E) →ₗ[(𝒪 E)ᵐᵒᵖ] 𝒪 E, ∀ x, q x = x (.inr ()) - b * x (.inl ()) := ⟨.proj (.inr ()) - b • .proj (.inl ()), fun _ => rfl⟩
  have h := mul_exc_red_eq_len_of_ker (θ := θ) (Y := (toOp E b).graph) (q := q) (fun c => ⟨Sum.elim 0 fun _ => c, by simp [val]⟩)
    (by ext; simp only [mem_lat_graph, LinearMap.mem_ker, val, sub_eq_zero]; rw [eq_comm, ← 𝒪.coe_inj]; rfl) (toOp E a).graph
  have : (lat (toOp E a).graph).map q = img (a - b) := le_antisymm (by rintro _ ⟨x, m, rfl⟩; exact mem_img.2 ⟨x (.inl ()), by ext; simp [val, sub_mul, mem_lat_graph.1 m]⟩)
    (img_le.2 ⟨Sum.elim 1 fun _ => a, mem_lat_graph.2 (by simp), by simp [val]⟩)
  rwa [this, Len_img_mulϖ, poleAt_eq_sub_lenTo (𝒪.v_nonneg _), ENNReal.ofReal_eq_ofReal_iff (mul_nonneg θ.2.le (exc_nonneg ..)) (sub_nonneg.2 (lenTo_le θ.2.le _))] at h

theorem rks_sub_le_dist (a b : 𝒪 E) : rks (θ / 2) (a - b : E) ≤ dist (red θ (toOp E a).graph) (red θ (toOp E b).graph) := by
  have p := (half_pos θ.2).le
  have h := excess_reduction_graph (θ := θ) b a
  rw [← neg_sub (a : E), lenTo_neg] at h
  rw [← mul_le_mul_iff_right₀ θ.2, dist_eq_excess_add_excess]
  linarith [excess_reduction_graph (θ := θ) a b, lenTo_sub_le p (half_le_self θ.2.le) (a - b : E), lenTo_le p (a - b : E)]

def value (y : SitedFieldEmbedding k (lin E)) : Op k →+* E := (ofOp E).toRingHom.comp (Op.mapHom y.toHom)

theorem graph_value (y : SitedFieldEmbedding k (lin E)) (a : Op k) : (toOp E (value y a)).graph = y a.graph := by simp [value]

theorem Exact.v_nonneg {y : SitedFieldEmbedding k (lin E)} (h : Exact y) (a : Op k) : 0 ≤ v (value y a) := by
  obtain ⟨b, d, p, q, e⟩ := Valued.LengthLaw.exists_inverse_int (value y a)
  have k := mul_exc_red_eq_len_of_ker (θ := 1) (Y := y (.ker .fst)) (q := .proj (.inl () : Unit ⊕ Unit)) (LinearMap.proj_surjective _)
    (by ext; simp [mem_lat, funext_iff, Unique.forall_iff, ← 𝒪.coe_inj]) (y a.graph)
  have one : exc a.graph (.ker .fst) = 1 := by
    have := rk_exact .fst a.graph
    rw [(Op.exists_graph.1 ⟨a, rfl⟩).1] at this; rw [excess_eq_rank_sub_rank_inf₂, ← this]; simp
  rw [h, one, ← graph_value] at k
  have l := k.trans_le (Len.mono_left (X' := img (𝒪.mk d q)) (by
    rintro _ ⟨x, m, rfl⟩
    exact mem_img.2 ⟨x (.inr ()) + .mk b p * x (.inl ()), by ext; simp [← mem_lat_graph.1 m, ← add_mul, ← mul_assoc, mul_eq_one_symm e]⟩))
  rw [Len_img_mulϖ, poleAt_eq_sub_lenTo (𝒪.v_nonneg _)] at l
  have r : rks 0 d = 1 := (rks_eq_one_iff_lenTo le_rfl one_pos).2 (by rw [lenTo_of_nonpos le_rfl]; exact le_antisymm (by simpa using l) (lenTo_nonneg ..))
  have w := ((within_iff_rks (s := 0)).2 ⟨q, r⟩).inv
  rw [Valued.Basic.inverse_eq (mul_eq_one_symm e), neg_zero] at w
  simpa using le_v_sub w p

theorem Exact.within {y : SitedFieldEmbedding k (lin E)} (h : Exact y) (a : (Op k)ˣ) : Within 0 0 (value y a) :=
  within_of_mul_eq_one (b := value y a⁻¹.1) (by simp [← map_mul]) (h.v_nonneg _) (by simpa using h.v_nonneg _)

theorem matrix_congruence (a : Op (Sht (matrices L) n)) (p : 0 < ε) : ∃ θ > 0, ∀ (E : Type) [VField E] (y x : SitedFieldEmbedding (Sht (matrices L) n) (lin E)),
    IsContact y x → rks θ (value y a - value x a) < ε := by
  obtain ⟨θ, l⟩ := (eventually_modulus_lt a.graph p).exists
  refine ⟨_, half_pos θ.2, fun E _ y x h => (rks_sub_le_dist (.mk _ (h.left.v_nonneg a)) (.mk _ (h.right.v_nonneg a))).trans_lt ?_⟩
  simpa only [𝒪.coe_mk, graph_value] using (h.dist_le θ _).trans_lt l

end FormsAsCovers.Blur.Contact

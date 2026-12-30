import Gln.GaussianModel.SteinbergRankThree.Generation.Defs
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.SubadditiveMeasures
import Gln.GaussianModel.SteinbergRankThree.Surface.Extension

noncomputable section

namespace SteinbergRankThree.CoordinateGeneration
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Divisor Filter Topology

variable {Ω : Lin} [Tensor Ω] {G : HaarGroup} {P ι κ : Type} [MulAction G P] [Finite ι] [Finite κ]

theorem excess_relImage_le₃ {R : Ω.Sub (ι ⊕ κ)} {K K' Z} (h : rk (K ⊓ R.map .fst) = rk (K' ⊓ R.map .fst))
    (l : rk (K' ⊓ (R ⊓ Z.comap .snd).map .fst) ≤ rk (K ⊓ (R ⊓ Z.comap .snd).map .fst)) : exc (R.relImage K) Z ≤ exc (R.relImage K') Z := by
  have a (K) : R.relImage K ⊓ Z = (R ⊓ Z.comap .snd).relImage K := by ext; simp [Lin.Sub.Rel]; grind
  have b : (R ⊓ Z.comap .snd).comap .inl = R.comap .inl := by ext; simpa using fun _ => zero_mem Z
  simp only [excess_eq_rank_sub_rank_inf₂, a, GaussianFoundations.rk_relImage, b]; linarith

variable [Complete Ω] [IsRich Ω] {S : Surface Ω G P} (v : S.Var) {T T' : Frame Ω G P} {B : Ω.Sub Unit} {α : Profile G}

theorem rank_mul_excess_sub_deficit_le_excess_sections (m : T ∈ v.frames) (b : v.dom T B) (g) {Z} (o : On T.sitesᶜ Z) :
    rk T.space * (exc (v.act g B) Z - v.deficit T B) ≤ exc (v.Γ T B) Z := by
  obtain ⟨Ω', _, _, _, P', _, S', e, v', c, f, -⟩ := S.exists_var
  have const {ι : Type} [Finite ι] (X : Ω.Sub ι) : v'.const (e.emb X) := c ▸ ⟨X, trivial, rfl⟩
  have mem {T} (m : T ∈ v.frames) : e.frame T ∈ v'.frames := f ▸ e.mem (v.subset m)
  obtain ⟨σ, sc, sk⟩ : ∃ σ : PartialFieldEmb v.field Ω', (∀ {ι : Type} [Finite ι] {X : Ω.Sub ι}, v.const X → σ X = e.emb X) ∧
      ∀ T ∈ v.frames, ∀ ψ, σ (T.K v.pt ψ) = (e.frame T).K v'.pt ((1 : Scaling G).app ψ) :=
    v.exists_hom v' { e.toHom v.toGround with const _ := const _, mem := mem }
  simp only [Scaling.one_app] at sk
  have block {n} {L : Fin n → Frame Ω G P} (l : ∀ i, L i ∈ v.frames) ψ : σ (Frame.block L ψ v.pt) = Frame.block (fun i => e.frame (L i)) ψ v'.pt := by
    simp only [Frame.block, σ.map_pi fun i => v.field_K (l i) (ψ i), sk _ (l _)]
  have semi : exc (v.act g B) Z ≤ exc (σ B) (e.emb Z) := le_of_forall_pos_le_add fun ε p => by
    obtain ⟨Y, y, -⟩ := v.exists_values b.1 b.2
    obtain ⟨n, L, ψ, R, l, r, near, -⟩ := v.exists_expr_values y (half_pos p)
    have k := v.field_block (fun i => (l i).1) ψ
    have r' := v.const_le r; have a : v.field (R.relImage (Frame.block L ψ v.pt)) := Class.relImage _ r' k
    have s := block (fun i => (l i).1) ψ
    have t : v.act g (Frame.block L ψ v.pt) = Frame.block L ψ (g • v.pt) := by
      simp only [Frame.block, (v.act g).map_pi fun i => v.field_K (l i).1 (ψ i), v.act_K g (l _).1]
    have le : exc (v.act g (R.relImage (Frame.block L ψ v.pt))) Z ≤ exc (σ (R.relImage (Frame.block L ψ v.pt))) (e.emb Z) := by
      rw [← e.emb.excess_hom_eq, σ.map_relImage r' k, (v.act g).map_relImage r' k, sc r, v.act_const g r, e.emb.map_relImage]
      refine excess_relImage_le₃ ?_ ?_
      · have d : v.const (R.map .fst) := Class.map _ r
        have i := Class.inf _ k (v.const_le d)
        have x := σ.rk_eq i; have y := (v.act g).rk_eq i
        rw [σ.map_inf k (v.const_le d), sc d] at x
        rw [(v.act g).map_inf k (v.const_le d), v.act_const g d] at y
        rw [← Hom.map_map, ← Hom.map_inf, e.emb.rk_eq, x, y]
      · have := Surface.Ground.generic_iff.1 v'.generic n (fun i => e.frame (L i)) ψ _ (fun i => ⟨mem (l i).1, e.fits (l i).2⟩)
          (const ((R ⊓ Z.comap .snd).map .fst)) (e.pt (g • v.pt))
        rw [e.block_eq fun i => (l i).2.mem, ← s, ← t, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, σ.rk_eq k, e.emb.rk_eq, (v.act g).rk_eq k, sub_le_sub_iff_left] at this
        simpa only [Hom.map_map, Hom.map_inf, Hom.map_comap] using this
    generalize R.relImage _ = A at *
    linarith [excess_triangle₄ (v.act g B) (v.act g A) Z, excess_triangle₄ (σ A) (σ B) (e.emb Z), σ.exc_apply_apply a b.1, (v.act g).exc_apply_apply b.1 a,
      dist_eq_excess_add_excess B A]
  have m' := v.subset m; have sp := v.const_space m; have γ := v.const_Γ T B
  have b' : v'.dom (e.frame T) (σ B) := ⟨(v'.field.closed _).closure_subset <| Metric.mem_closure_iff.2 fun ε p => by
    obtain ⟨n, L, ψ, R, l, r, near⟩ := v.exists_expr b.1 p
    have k := v.field_block l ψ; have r' := v.const_le r
    refine ⟨_, ?_, (σ.dist_eq b.1 (Class.relImage _ r' k)).trans_lt near⟩
    rw [σ.map_relImage r' k, sc r, block l]
    exact Class.relImage _ (v'.const_le (const R)) (v'.field_block (fun i => mem (l i)) ψ), e.sites_eq m' ▸ σ.on b.1 b.2⟩
  have z : v'.dom (e.frame T) (e.emb Z) := ⟨v'.const_le (const Z), e.sites_eq m' ▸ e.emb.on o⟩
  have sec : e.emb (v.Γ T B) ≤ v'.Γ (e.frame T) (σ B) := Surface.Var.IsSection.le_Γ
    ⟨const _, by simpa [e.space_eq m'] using v.Γ_le T B, fun p => ((v.isSection_Γ m b).thin p).mono fun α h => by
      have k := v.field_K m α; have i := Class.inf _ b.1 (v.const_le sp)
      simp only [Frame.mark, pow_unit] at h ⊢
      rwa [← σ.exc_apply_apply (v.const_le γ) (Class.sup _ k i), σ.map_sup k i, σ.map_inf b.1 (v.const_le sp), sc γ, sc sp, sk T m, ← e.space_eq m'] at h⟩
  have le := v'.rk_Γ_le (mem m) (Class.inf _ b' z)
  rw [v'.Γ_inf (mem m) b' z, v'.Γ_const (mem m) (const Z) z.2, inf_comm (e.emb Z), ← inf_assoc, inf_eq_left.2 (v'.Γ_le _ (σ B)), e.space_eq m'] at le
  grw [← sec, ← Hom.map_inf, e.emb.rk_eq, e.emb.rk_eq] at le
  have p : 0 < rk T.space := T.rk_space ▸ mul_pos T.unit_pos (pow_pos T.width_pos 2)
  grw [semi, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, σ.rk_eq b.1, Surface.Var.deficit, le]
  exact le_of_eq (by field_simp; ring)

theorem exists_equation (f : S.Fits T α) (f' : S.Fits T' α) (m : T ∈ v.frames) (m' : T' ∈ v.frames) (d : Disjoint T.sites T'.sites) (n : α ≠ 0)
    {R : Set Site} (r : R.Countable) (sub : T.sites ∪ T'.sites ⊆ R) (o : On Rᶜ B) {g} {c δ w : ℝ} (wd : T'.width = T.width) (l : w ≤ T.width)
    (far : 8 * c ≤ dist B (v.act g B)) (deg : (v.degreeGauge w).IsBoundedOnFrames B (T.width * (δ / 2))) (slow : (v.jetGauge w α).IsBoundedOnFrames B c) :
    ∃ Y, v.const Y ∧ On Rᶜ Y ∧
      exc (T.space ⊓ T'.space) (v.Γ T B ⊓ T'.space ⊔ T.space ⊓ v.Γ T' B ⊔ T.space ⊓ T'.space ⊓ Y) ≤ δ * (rk T.space * rk T'.space) ∧
        rk B + rk Y + exc (v.Γ T B) (T.K v.pt α ⊔ T.space ⊓ B) / (T.unit * α.area) +
          exc (v.Γ T' B) (T'.K v.pt α ⊔ T'.space ⊓ B) / (T'.unit * α.area) ≤ 1 - 2 * c := by
  have fb := deg.1
  have gb : v.field (v.act g B) := v.act.mem g fb
  have og := (v.act g).on fb o
  obtain ⟨Y, y, off, compl⟩ := v.rich.exists_isCompl_off (v.field_le_overfield_const (Class.sup _ fb gb)) r (Class.sup _ o og)
  refine ⟨Y, y, off, ?_⟩
  replace o := On.mono o (Set.compl_subset_compl.2 sub); have oy := On.mono off (Set.compl_subset_compl.2 sub)
  clear! R
  have t := T.on_space; have t' := T'.on_space
  have x : On T'.sitesᶜ (v.Γ T B) := by have := v.on_Γ T o; sites
  have x' : On T.sitesᶜ (v.Γ T' B) := by have := v.on_Γ T' o; sites
  have le (T) : v.Γ T B ≤ T.space := by simpa using v.Γ_le T B
  have jets {T} (m : T ∈ v.frames) (f : S.Fits T α) (l : w ≤ T.width) (o : On T.sitesᶜ B) :
      exc (v.Γ T B) (T.K v.pt α ⊔ T.space ⊓ B) / (T.unit * α.area) ≤ c := by
    refine le_trans (div_le_div_of_nonneg_right ?_ (mul_pos T.unit_pos (area_pos.2 n)).le) (slow.2 T ⟨m, f, l⟩ o)
    grw [← excess_le_dist₂]; exact excess_mono₃ (v.Γ_le_jets m f ⟨fb, o⟩) (by simp [Frame.mark, inf_comm])
  constructor
  · have h := deg.cut (v.const_space m') (On.indep_compl t' (by sites)).symm
    rw [pow_unit] at h
    have dom : v.dom T (B ⊓ T'.space) := ⟨h.1, by sites⟩
    have p : v.deficit T (B ⊓ T'.space) ≤ rk T'.space * (δ / 2) :=
      le_of_mul_le_mul_left ((h.2 T ⟨m, l⟩ dom.2).trans_eq (mul_left_comm ..)) T.width_pos
    have q : v.deficit T' B ≤ δ / 2 := le_of_mul_le_mul_left ((deg.2 T' ⟨m', wd ▸ l⟩ (by sites)).trans_eq (by rw [wd])) T'.width_pos
    have first := rank_mul_excess_sub_deficit_le_excess_sections v m dom 1 (Z := v.Γ T' B ⊔ T'.space ⊓ Y) (by sites)
    have second := rank_mul_excess_sub_deficit_le_excess_sections v m' ⟨fb, by sites⟩ g (Z := B ⊔ Y) (by sites)
    have ot : On T.sitesᶜ T'.space := by sites
    rw [v.act.one_apply dom.1, v.Γ_inf m ⟨fb, by sites⟩ ⟨v.const_le (v.const_space m'), ot⟩, v.Γ_const m (v.const_space m') ot, pow_unit,
      inf_comm T'.space T.space, ← inf_assoc, inf_eq_left.2 (le T)] at first
    have i : T'.space ⊓ Y ≤ T'.space := inf_le_left
    have rank {R} {A C : Ω.Sub Unit} (a : On R A) (c : On Rᶜ C) : rk (A ⊓ C) = rk A * rk C := by simpa using rk_inf_pow (On.indep_compl a c)
    have r₁ : exc (v.act g B) (B ⊔ Y) = 1 - rk (B ⊔ Y) := by rw [exc, ← sup_assoc, sup_comm _ B, compl.sup_eq_top]; simp
    have r₂ : rk T'.space * rk (B ⊔ Y) + exc (v.Γ T' B) (B ⊔ Y) ≤ rk (B ⊓ T'.space ⊔ (v.Γ T' B ⊔ T'.space ⊓ Y)) := by
      have e : T'.space ⊓ (B ⊔ Y) = B ⊓ T'.space ⊔ T'.space ⊓ Y := by
        rw [(On.indep_compl t' (by sites)).inf_sup (On.indep_compl t' (by sites)), inf_comm]
      grw [← rank t' (by sites), excess_mono₃ le_rfl (inf_le_right (a := T'.space) (b := B ⊔ Y)), exc, add_sub_cancel, e, sup_left_comm]
    have lz := sup_le (le T') i
    have oz : On T.sitesᶜ (v.Γ T' B ⊔ T'.space ⊓ Y) := by sites
    rw [sup_assoc, inf_assoc T.space T'.space, ← (On.indep_compl t x').inf_sup (On.indep_compl t (by sites))]
    generalize v.Γ T' B ⊔ T'.space ⊓ Y = Z at *
    grw [excess_mono₃ (le_refl (v.Γ T B ⊓ T'.space)) (inf_le_right (a := T.space) (b := Z)), p, exc, exc, rank t oz, ← r₂, ← second, q, r₁] at first
    · rw [excess_of_ge₂ (sup_le (inf_le_inf_right _ (le T)) (inf_le_inf_left _ lz)), rank t ot]; linarith
    all_goals exact rk_nonneg _
  · have := rk_sup_add_inf (B ⊔ v.act g B) Y
    rw [compl.sup_eq_top, compl.inf_eq_bot] at this; simp at this
    linarith [jets m f l (by sites), jets m' f' (wd ▸ l) (by sites), dist_eq_rk B (v.act g B), rk_sup_add_inf B (v.act g B), (v.act g).rk_eq fb]

end SteinbergRankThree.CoordinateGeneration

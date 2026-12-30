import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.RationalValues
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.ThetaHodgeClass
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Density.Square
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.DirectImage.Product

noncomputable section
namespace FormsAsCovers.Blur.True
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass Grand Grand.Variety Filter Topology
open Grand.Volume (tail)
open scoped Pointwise Grand.Volume

section
variable {K F G : Type} [OpField K] [OpField F] [OpField G] [Consts K F] {Λ : ℝ}
theorem tail_single_le (p : 0 < Λ) (z : F) (c : K) : Λ * tail K Λ {z} ≤ 1 - ‖c‖ + Λ * ‖z * Variety.emb K F c‖ := by
  have : Volume.corank K {z} (ideal K (z * Variety.emb K F c)) ≤ 1 - ‖c‖ := ENNReal.toReal_le_of_le_ofReal (sub_nonneg.2 (Laurent.rank_le_one c)) <| by
    simpa [QuaternionForms.Mx.rk_unit, Volume.sp] using Rk_le_of_relations (V := fun _ : Unit => z) (Y := ideal K (z * Variety.emb K F c)) (c := .of fun _ _ => c) (by simp)
  grw [Volume.tail_le p _ (z * Variety.emb K F c), this, mul_add, mul_div_cancel₀ _ p.ne']

theorem isSquare_of [Consts K G] [Consts F G] [Serves K F] {y : F →ₒ G} (ye : ∀ a, y (Variety.emb K F a) = Variety.emb K G a)
    (xe : ∀ a, Variety.emb F G (Variety.emb K F a) = Variety.emb K G a) (h : ∀ Λ > 0, ∀ z c, Λ * tail K Λ {z} ≤ 1 - ‖c‖ + Λ * ‖y z * Variety.emb F G c‖) : IsSquare K y := by
  refine ⟨ye, xe, fun S f Λ p => ?_⟩
  lift S to Finset F using f
  obtain rfl | ⟨o, m⟩ := S.eq_empty_or_nonempty
  · simp [excess_eq_zero]
  lift o to S using m
  have : Nonempty S := ⟨o⟩
  have one (z : F) : tail K Λ {z} ≤ tail F Λ {y z} := Volume.le_tail p fun w => le_of_forall_pos_le_add fun ε q => by
    obtain ⟨c, l, d⟩ := exists_relations (K := F) (V := fun _ : Unit => y z) (Y := ideal F w) (t := Volume.corank F {y z} (ideal F w) + Λ * ε) <| by
      rw [Set.range_const, ← Finset.coe_singleton]; exact (ENNReal.lt_ofReal_iff_toReal_lt Volume.Rk_finsetSpan_ne_top).2 (lt_add_of_pos_right _ (mul_pos p q))
    obtain ⟨u, e⟩ : w ∣ y z * Variety.emb F G (c () ()) := by simpa using d ()
    have := h Λ p z (c () ())
    grw [e, rank_mul_le_left] at this
    replace l : 1 - (Volume.corank F {y z} (ideal F w) + Λ * ε) < ‖c () ()‖ := by simpa [QuaternionForms.Mx.rk_unit] using l
    field_simp; linarith
  obtain ⟨e, mul, pos, apart⟩ : ∃ e : S → S → K, (∀ i j k l, e i j * e k l = if j = k then e i l else 0) ∧ 0 < ‖e o o‖ ∧ ∀ s ∈ S, s ⫫ Variety.emb K F (e o o) := by
    obtain ⟨e, mul, -, r⟩ := Laurent.exists_matrix_units K S
    obtain ⟨g, a⟩ := Volume.exists_sep {Variety.emb K F (e o o)} S
    exact ⟨g • e, by simp [← smul_mul', mul], by rw [Pi.smul_apply, Pi.smul_apply, rank_smul, r]; positivity, fun s m => a.symm s m _ (by simp)⟩
  have sep : Volume.Sep S {Variety.emb K F (e o o)} := by simpa [Volume.Sep]
  have sm {K F : Type} [OpField K] [OpField F] [Consts K F] (a : K) (s : F) : MulOpposite.op a • s = s * Variety.emb K F a := rfl
  have comm (s : S) := (apart s s.2).commute.eq
  refine le_of_mul_le_mul_left ((Volume.le_tail_smul p sep.symm).trans <| (Volume.tail_mono (Volume.finsetSpan_le.2 ?_)).trans <| (one (∑ s : S, s * Variety.emb K F (e o s))).trans <|
    (Volume.tail_mono (Volume.finsetSpan_le.2 ?_)).trans <| (Volume.tail_const_le (S := S.image y) (e := Variety.emb K F (e o o)) p (by simpa [xe, ye] using Powers.sep_image y sep)).trans_eq
      (by simp [tail])) (by simpa using pos)
  · refine Finset.forall_mem_image.2 fun s m => ?_
    rw [Volume.sp, Finset.coe_singleton]
    exact Submodule.mem_span_singleton.2 ⟨.op (e ⟨s, m⟩ o), by
      simp only [sm, Finset.sum_mul, mul_assoc, ← map_mul, mul]; simp [apply_ite, comm ⟨s, m⟩]⟩
  simp only [Finset.mem_singleton, forall_eq, map_sum]
  refine Submodule.sum_mem _ fun s _ => ?_
  convert Submodule.smul_mem (Volume.sp F _) (.op (Variety.emb K F (e o s))) (Submodule.subset_span (Finset.smul_mem_smul_finset (a := Variety.emb F G (Variety.emb K F (e o o)))
    (Finset.mem_image_of_mem y s.2))) using 1
  simp only [sm, smul_eq_mul, xe, ← ye, ← map_mul y]; rw [← comm, mul_assoc, ← map_mul, mul, ite_eq_left rfl]

theorem exists_fixed_best {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] (k : SubField Ω) [Volume.Exact k] (x : Op Ω →ₒ G) (z : G) (p : 0 ≤ Λ) : ∃ Z : Ω.Sub Unit,
    (∀ b c, b.range = Z → 1 - ‖b‖ + Λ * ‖z * x b‖ ≤ 1 - ‖c‖ + Λ * ‖z * x c‖) ∧ ∀ σ : SitedFieldEmbedding Ω Ω, (∀ c, ‖z * x (OpHom.ofFEmb σ c)‖ = ‖z * x c‖) → σ Z = Z := by
  obtain ⟨ψ, e⟩ := OpHom.ofFEmb_bijective.2 ((toOp G).comp x)
  let f (Z : Ω.Sub Unit) := GaussianFoundations.rk Z - Λ * exc (ψ Z) (toOp G z).ker
  have val (c : Op Ω) : f c.range = ‖c‖ - Λ * ‖z * x c‖ := by
    simp only [f, ← range_ofFEmb, Volume.exc_range_ker_eq_norm_mul, e, OpHom.comp_apply, ← map_mul]; exact congrArg₂ (· - Λ * ·) rfl (norm_hom (toOp G).toRingHom _)
  let S : Super (Ω.Sub Unit) := ⟨fun _ => True, f, ⟨⊥, trivial⟩, by simp, by simp, fun {a b} _ _ => by
    have := Hulls.excess_submodular₄ (ψ a) (toOp G z).ker (ψ b) (toOp G z).ker
    rw [sup_idem, inf_idem, show ψ a ⊔ ψ b = ψ (a ⊔ b) by simp, show ψ a ⊓ ψ b = ψ (a ⊓ b) by simp] at this
    simp only [f]; nlinarith [rk_sup_add_inf a b], ⟨1, fun Z _ => (sub_le_self _ (mul_nonneg p (exc_nonneg ..))).trans (by simpa using GaussianFoundations.rk_mono (le_top (a := Z)))⟩,
    fun b => by 
      have c : Continuous fun Z : (lin G).Sub Unit => exc Z (toOp G z).ker := by fun_prop
      have r : Continuous fun Z : Ω.Sub Unit => GaussianFoundations.rk Z := by fun_prop
      simpa only [true_and] using isClosed_le (continuous_const (y := b)) (g := f) (r.sub (continuous_const.mul (c.comp ψ.isometry.continuous)))⟩
  have eq := S.H_eq 0
  have d (Z) : S.d Z = f Z := rfl
  refine ⟨S.best 0, fun b c e => by rw [← e] at eq; linarith [S.le_H (x := c.range) trivial 0, d c.range, d b.range, val b, val c], fun σ h =>
    eq_of_le_of_rk_le (S.le_best trivial ?_) (σ.rk_eq _).ge⟩
  have : Volume.Exact (⊤ : SubField Ω) := ⟨(Volume.Exact.packings (k := k)).mono le_top, (Volume.Exact.exchanges (k := k)).mono le_top le_rfl⟩
  obtain ⟨c, e⟩ : ∃ c : Op Ω, c.range = S.best 0 := ⟨_, (Volume.exists_range ⊤ trivial).choose_spec⟩
  rw [Super.gap, eq, d, d, ← e, ← range_ofFEmb, val, val, h]; simp
end

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝓖 : Setting L n} {𝔾 : Subgroup (GL (Fin n) 𝔸)} {V : Submodule ℚ (Grand.Test (Fin n) ℝ)}
  {stable : ∀ (g : 𝔾) (v : V), g.1 • v.1 ∈ V} {A : Set (Op (Sht (matrices L) n))} (M : HodgeModel (ground 𝓖) 𝓖 𝔾 V stable A)
local notation "𝔽" => Op (Sht (matrices L) n)

structure HodgeSquare where
  F : Type
  [field : OpField F]
  [consts : Consts (Op (ground 𝓖).k.lin) F]
  [consts' : Consts M.X.F F]
  [serves : Serves (Op (ground 𝓖).k.lin) F]
  y : M.X.F →ₒ F
  isSquare : IsSquare (Op (ground 𝓖).k.lin) y
  ext {φ ψ : F →ₒ F} : (∀ s, φ (y s) = ψ (y s)) → (∀ s, φ (Variety.emb M.X.F F s) = ψ (Variety.emb M.X.F F s)) → φ = ψ
  swap : ∃ φ : F →ₒ F, (∀ s, φ (y s) = Variety.emb M.X.F F s) ∧ ∀ s, φ (Variety.emb M.X.F F s) = y s
  act (g : 𝔾 × 𝔾) : ∃ φ : F →ₒ F, (∀ s, φ (y s) = y (M.acts.hom g.1 s)) ∧ ∀ s, φ (Variety.emb M.X.F F s) = Variety.emb M.X.F F (M.acts.hom g.2 s)
  root (c : {c : ℚ // 0 < c}) : ∃ φ : F →ₒ F, (∀ s, φ (y s) = y (M.root c s)) ∧ ∀ s, φ (Variety.emb M.X.F F s) = Variety.emb M.X.F F (M.root c s)
attribute [instance] HodgeSquare.field HodgeSquare.consts HodgeSquare.consts' HodgeSquare.serves

open Blur.Dense Blur.Dense.SquareField in
theorem consts_le_sq : (genericPair L n).B.consts L ≤ SquareField.field L n := by
  rintro _ _ _ ⟨C, -, rfl⟩; exact SubField.sup_left ⟨Sht.const _ n C, trivial, (genericPair L n).x.emb_const C⟩

instance : Products (Dense.SquareField L n) := (Volume.Exact.hasProducts _ consts_le_sq).lin

open Blur.Dense Blur.Dense.SquareField OpHom in
theorem serves_sq : letI : Consts (Op (ground 𝓖).k.lin) (Op (SquareField L n)) := ⟨(ofFEmb (snd L n)).comp (Variety.emb _ 𝔽)⟩; Serves (Op (ground 𝓖).k.lin) (Op (SquareField L n)) := by
  let _ : Consts (Op (ground 𝓖).k.lin) (Op (SquareField L n)) := ⟨(ofFEmb (snd L n)).comp (Variety.emb _ 𝔽)⟩
  refine ⟨fun g T s c f => ?_⟩
  obtain ⟨θ, u, l, e⟩ := Serves.out (K := Op ((genericPair L n).B.consts L).lin) g T (fun i => ofFEmb (SquareField.field L n).incl (s i)) c f
  obtain ⟨C, -, k⟩ := (Volume.const_iff ((genericPair L n).B.consts L)).2 ⟨θ, rfl⟩
  obtain ⟨b, eq⟩ := (range_graph_iff (genericPair L n).x.emb (y := Variety.emb _ _ θ)).1 ⟨Sht.const _ n C, trivial, ((genericPair L n).x.emb_const C).trans k⟩
  obtain ⟨a, rfl⟩ := (Volume.const_iff (ground 𝓖).k (x := b)).1 <| (ground 𝓖).const ⟨C, trivial, (genericPair L n).x.emb.isometry.injective <|
    (((genericPair L n).x.emb_const C).trans k).trans (by rw [← eq, graph_ofFEmb])⟩
  replace eq : ofFEmb (SquareField.field L n).incl (Variety.emb _ (Op (SquareField L n)) a) = Variety.emb _ _ θ :=
    .trans (Op.graph_inj.1 ((graph_ofFEmb ..).trans ((congrArg _ (graph_ofFEmb (snd L n) _)).trans ((incl_snd _).trans (graph_ofFEmb ..).symm)))) eq
  exact ⟨a, isUnit_iff_rank.2 (by simpa [isUnit_iff_rank.1 u] using congrArg norm eq),
    (Variety.emb _ (Op (SquareField L n))).lies_iff.1 ((ofFEmb (SquareField.field L n).incl).lies_iff.1 (eq ▸ (OpHom.lies_iff _).2 l)),
    fun i => (ofFEmb (SquareField.field L n).incl).injective (by
      change ofFEmb _ (Variety.emb _ (Op (SquareField L n)) a * _) = ofFEmb _ (_ * Variety.emb _ (Op (SquareField L n)) a)
      rw [map_mul, map_mul, map_smul, eq]; exact e i)⟩

open Blur.Dense Blur.Dense.SquareField OpHom in
set_option maxHeartbeats 1600000 in
theorem nonempty_hodgeSquare (le : 𝔾 ≤ special n) : Nonempty (HodgeSquare M) := by
  have := M.countable
  let _ := algebraAlong ℚ (Variety.emb (Sht.Ground L n) 𝔽)
  let _ := algebraAlong ℚ (ofFEmb (snd L n))
  let _ : Consts (Op (ground 𝓖).k.lin) (Op (SquareField L n)) := ⟨(ofFEmb (snd L n)).comp (Variety.emb _ 𝔽)⟩
  have : Serves (Op (ground 𝓖).k.lin) (Op (SquareField L n)) := serves_sq
  obtain ⟨C⟩ := nonempty_cone (Op (ground 𝓖).k.lin) (Op (SquareField L n)) (V × V)
  let Over (y : M.X.F →ₒ C.G) (σ : SitedFieldEmbedding (Sht (matrices L) n) (SquareField L n)) (f : V → V × V) :=
    (∀ a, y (Variety.emb 𝔽 _ a) = Variety.emb _ C.G (ofFEmb σ a)) ∧ ∀ v, y (M.x v) = C.x (f v)
  obtain ⟨y, hy⟩ : ∃ y, Over y (fst L n) (·, 0) := M.cone.exists_hom (C.out.isFree.comp (ofFEmb (fst L n)) (f := .inl V V) (Prod.mk_left_injective 0))
  obtain ⟨x, hx⟩ : ∃ x, Over x (snd L n) (0, ·) := M.cone.exists_hom (C.out.isFree.comp (ofFEmb (snd L n)) (f := .inr V V) (Prod.mk_right_injective 0))
  have lift {y' x' σ σ'} (s : Dense.IsSquare σ σ') (f : V × V →+ V × V) (inj : Function.Injective f) (a : Over y' σ fun v => f (v, 0)) (b : Over x' σ' fun v => f (0, v)) :
      ∃ φ : C.G →ₒ C.G, (∀ s, φ (y s) = y' s) ∧ ∀ s, φ (x s) = x' s := by
    obtain ⟨τ, rfl, rfl⟩ := SquareField.exists_lift s
    obtain ⟨φ, e, k⟩ := C.out.exists_hom (C.out.isFree.comp (ofFEmb τ) inj)
    have one {y y' σ g} (h : Over y σ g) (h' : Over y' (τ.comp σ) fun v => f (g v)) : φ.comp y = y' :=
      M.cone.ext (fun a => by simp only [OpHom.comp_apply, h.1, h'.1, e, ofFEmb_comp]) fun v => by rw [OpHom.comp_apply, h.2, h'.2, k]; rfl
    exact ⟨φ, fun s => DFunLike.congr_fun (one hy a) s, fun s => DFunLike.congr_fun (one hx b) s⟩
  have comp {y σ f} (h : Over y σ f) {γ : M.X.F →ₒ M.X.F} {τ} {g : V → V} (a : ∀ a, γ (Variety.emb 𝔽 _ a) = Variety.emb 𝔽 _ (ofFEmb τ a)) (b : ∀ v, γ (M.x v) = M.x (g v)) :
      Over (y.comp γ) (σ.comp τ) fun v => f (g v) := ⟨fun s => by simp only [OpHom.comp_apply, a, h.1, ofFEmb_comp], fun v => by rw [OpHom.comp_apply, b, h.2]⟩
  have xe (a) : x (Variety.emb (Op (ground 𝓖).k.lin) _ a) = Variety.emb (Op (ground 𝓖).k.lin) C.G a := by rw [← M.adjoins.tower, hx.1, ← C.out.adjoins.tower]; rfl
  have ye (a) : y (Variety.emb (Op (ground 𝓖).k.lin) _ a) = Variety.emb (Op (ground 𝓖).k.lin) C.G a := by
    rw [← xe, ← M.adjoins.tower, hx.1, hy.1]
    exact congrArg _ (Op.graph_inj.1 (by simpa only [graph_ofFEmb] using SquareField.isSquare.same ((Volume.const_iff (ground 𝓖).k).2 ⟨a, rfl⟩)))
  let _ : Consts M.X.F C.G := ⟨x⟩
  refine ⟨C.G, y, isSquare_of ye xe fun Λ p z c => ?_, fun {φ ψ} a (b : ∀ s, φ (x s) = ψ (x s)) => C.out.ext (fun s => ?_) fun v => ?_,
    lift SquareField.isSquare.symm (AddEquiv.prodComm : V × V ≃+ V × V) Prod.swap_injective hx hy, fun ⟨g, g'⟩ => ?_, fun c => ?_⟩
  · obtain ⟨b, norm, lim⟩ := M.cone.exists_values C.out hy.1 hx.1 (π := .fst V V) (π' := .snd V V) (fun _ _ => Prod.ext) (fun v => ⟨_, hy.2 v, rfl, rfl⟩) (fun v => ⟨_, hx.2 v, rfl, rfl⟩) c
    obtain ⟨Z, best, fix⟩ := exists_fixed_best (ground 𝓖).k (x.comp (Variety.emb 𝔽 _)) (y z) p.le
    obtain ⟨a, e⟩ := Volume.exists_range (ground 𝓖).k (N := Z) <| legFunctions_iff.2 fun γ => fix _ fun c => by
      obtain ⟨ψ, a, b⟩ := M.cone.exists_hom (M.cone.isFree.comp (ofFEmb (Sht.act _ (resGL n (RamanujanBound.Cusp.global γ)))) (f := .id V) Function.injective_id)
      have same (γ) : SameFibre (L := L) (.id _) (Sht.act _ (resGL n (RamanujanBound.Cusp.global γ))) := fun _ _ _ m => (legFunctions_iff.1 m γ).symm
      obtain ⟨φ, i, j⟩ := lift (SquareField.isSquare.comp (τ := .id _) rfl (by ext; simp) (same γ) (same γ⁻¹) fun m => ⟨m, m⟩) (.id _) Function.injective_id hy (comp hx a b)
      rw [← norm_hom φ.toRingHom (y z * x.comp _ c)]
      exact congrArg _ (.symm ((map_mul φ ..).trans (congrArg₂ _ (i z) ((j _).trans (congrArg x (a c))))))
    refine ge_of_tendsto' ((norm.const_sub 1).add ((lim z).const_mul Λ)) fun i => (tail_single_le p z a).trans (le_of_eq_of_le ?_ (best _ (b i) e))
    rw [OpHom.comp_apply, M.adjoins.tower, xe, ← ye, ← map_mul]; simp [-map_mul]
  · have ext (φ : C.G →ₒ C.G) := OpHom.ofFEmb_bijective.2 ((toOp C.G).comp (φ.comp (Variety.emb (Op (SquareField L n)) C.G)))
    choose f e using ext
    have one {y σ g} (h : Over y σ g) (a : ∀ s, φ (y s) = ψ (y s)) : (f φ).comp σ = (f ψ).comp σ :=
      ofFEmb_bijective.1 (OpHom.ext fun s => by simp only [ofFEmb_comp, e, OpHom.comp_apply, ← h.1, a])
    exact (toOp C.G).injective (DFunLike.congr_fun ((e φ).symm.trans ((congrArg ofFEmb (SquareField.hom_ext (one hy a) (one hx b))).trans (e ψ))) s)
  · rw [← v.fst_add_snd, C.x.map_add_eq_mul, ← hy.2, ← hx.2, map_mul, map_mul, a, b]
  · let τ (g : 𝔾) : V →+ V := .mk' (fun v => ⟨_, stable g v⟩) fun _ _ => Subtype.ext (smul_add ..)
    have inj (g) : Function.Injective (τ g) := fun _ _ e => Subtype.ext (MulAction.injective g.1 (congrArg Subtype.val e))
    obtain ⟨h, d, e⟩ := le g.2; obtain ⟨h', d', e'⟩ := le g'.2
    exact lift (e ▸ e' ▸ SquareField.isSquare.act (Eq.trans d (.symm d'))) ((τ g).prodMap (τ g')) ((inj g).prodMap (inj g'))
      (by simpa only [AddMonoidHom.coe_prodMap, Prod.map_apply, map_zero] using! comp hy (M.hom_emb g) (M.hom_x g))
      (by simpa only [AddMonoidHom.coe_prodMap, Prod.map_apply, map_zero] using! comp hx (M.hom_emb g') (M.hom_x g'))
      (y' := y.comp (M.acts.hom g)) (x' := x.comp (M.acts.hom g')) (σ := (fst L n).comp (Sht.act _ g.1)) (σ' := (snd L n).comp (Sht.act _ g'.1))
  exact lift (y' := y.comp (M.root c)) (x' := x.comp (M.root c)) (SquareField.isSquare.flow (Real.log (c.1⁻¹ : ℚ))) (DistribSMul.toAddMonoidHom _ c.1⁻¹) (smul_right_injective _ (inv_ne_zero c.2.ne'))
    (by simpa only [DistribSMul.toAddMonoidHom_apply, Prod.smul_mk, smul_zero] using! comp hy (M.root_emb c) (M.root_x c))
    (by simpa only [DistribSMul.toAddMonoidHom_apply, Prod.smul_mk, smul_zero] using! comp hx (M.root_emb c) (M.root_x c))

end FormsAsCovers.Blur.True
